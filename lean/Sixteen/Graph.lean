import Sixteen.Defs
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Combinatorial properties of the symmetric incidence graph

Formalizes Sections 1–2 and the conclusion of Theorem 1 (lines 298–306) of
*The Turán number of the one-subdivision of K_{3,t} for t ≥ 16*:
- part-swap automorphism and vertex/edge counts of `incGraph`,
- equivalence between possible centres and admissible solutions (including cleared form),
- reduction from an admissibility bound of `15` to `K'_{3,t}`-freeness for `t ≥ 16`,
- characteristic `7` and nonsquareness of `-1` and `-2` in `𝔽_{7^{2m+1}}`,
- isolated-vertex padding and the asymptotic lower bound on `ex(n, K'_{3,t})`.
-/

namespace Sixteen

/-! ### Part-swap symmetry and vertex/edge counts -/

/-- Interchanging the two parts `Sum.inl ↔ Sum.inr` is an automorphism of `incGraph R`. -/
def incGraph_swap (R : Type*) [CommRing R] : incGraph R ≃g incGraph R where
  toEquiv := Equiv.sumComm (R × R × R) (R × R × R)
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> simp [incGraph, incRel_symm]

@[simp]
theorem incGraph_swap_inl {R : Type*} [CommRing R] (u : R × R × R) :
    incGraph_swap R (Sum.inl u) = Sum.inr u := rfl

@[simp]
theorem incGraph_swap_inr {R : Type*} [CommRing R] (v : R × R × R) :
    incGraph_swap R (Sum.inr v) = Sum.inl v := rfl

/-- The incidence graph over a finite commutative ring `K` has `2 |K|³` vertices. -/
theorem incGraph_card_verts (K : Type*) [CommRing K] [Fintype K] :
    Fintype.card (IncVert K) = 2 * (Fintype.card K) ^ 3 := by
  simp only [IncVert, Fintype.card_sum, Fintype.card_prod]
  ring

/-- The incidence graph over a finite commutative ring `K` has `|K|⁴` edges. -/
theorem incGraph_card_edges (K : Type*) [CommRing K] [Fintype K] [DecidableEq K] :
    (incGraph K).edgeSet.ncard = (Fintype.card K) ^ 4 := by
  let f : (K × K × K) × K → (incGraph K).edgeSet := fun p =>
    ⟨s(Sum.inl p.1, Sum.inr (p.2, p.1.1 * p.2 - p.1.2.1, Fpoly p.1.1 p.2 - p.1.2.2)), by
      simp [incGraph, incRel]⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨u, t⟩ ⟨u', t'⟩ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases h1
      cases h2
      rfl
    · cases h1
  have mk_eq : ∀ {u v : K × K × K}, incRel u v →
      (v.1, u.1 * v.1 - u.2.1, Fpoly u.1 v.1 - u.2.2) = v := by
    rintro u ⟨v1, v2, v3⟩ ⟨hb, hc⟩
    exact Prod.ext rfl (Prod.ext (eq_sub_of_add_eq' hb).symm (eq_sub_of_add_eq' hc).symm)
  have hf_surj : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with u | v <;> rcases y with w | z
      · simp [incGraph] at he
      · refine ⟨(u, z.1), Subtype.ext ?_⟩
        exact congrArg (fun q => s(Sum.inl u, Sum.inr q)) (mk_eq he)
      · refine ⟨(w, v.1), Subtype.ext ?_⟩
        exact (congrArg (fun q => s(Sum.inl w, Sum.inr q)) (mk_eq he)).trans Sym2.eq_swap
      · simp [incGraph] at he
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hcard
  rw [hcard]
  simp only [Fintype.card_prod]
  ring

/-! ### Possible centres and part symmetry -/

private theorem isPossibleCentre_swap_mp {R : Type*} [CommRing R] {A₁ A₂ A₃ X : IncVert R}
    (h : IsPossibleCentre A₁ A₂ A₃ X) :
    IsPossibleCentre (incGraph_swap R A₁) (incGraph_swap R A₂)
      (incGraph_swap R A₃) (incGraph_swap R X) := by
  rcases h with ⟨h1, h2, h3, M₁, M₂, M₃, h12, h13, h23, a1, x1, a2, x2, a3, x3⟩
  let e := incGraph_swap R
  exact ⟨e.injective.ne h1, e.injective.ne h2, e.injective.ne h3,
    e M₁, e M₂, e M₃, e.injective.ne h12, e.injective.ne h13, e.injective.ne h23,
    e.map_rel_iff.mpr a1, e.map_rel_iff.mpr x1,
    e.map_rel_iff.mpr a2, e.map_rel_iff.mpr x2,
    e.map_rel_iff.mpr a3, e.map_rel_iff.mpr x3⟩

/-- Possible centres are preserved under swapping the two parts of `incGraph R`. -/
theorem isPossibleCentre_swap {R : Type*} [CommRing R] (A₁ A₂ A₃ X : R × R × R) :
    IsPossibleCentre (Sum.inr A₁) (Sum.inr A₂) (Sum.inr A₃) (Sum.inr X) ↔
      IsPossibleCentre (Sum.inl A₁) (Sum.inl A₂) (Sum.inl A₃) (Sum.inl X) :=
  ⟨fun h => isPossibleCentre_swap_mp h, fun h => isPossibleCentre_swap_mp h⟩

/-- Any possible centre for three vertices in the left part lies in the left part. -/
theorem eq_inl_of_isPossibleCentre_inl {R : Type*} [CommRing R]
    {A₁ A₂ A₃ : R × R × R} {X : IncVert R}
    (h : IsPossibleCentre (Sum.inl A₁) (Sum.inl A₂) (Sum.inl A₃) X) :
    ∃ u, X = Sum.inl u := by
  rcases h with ⟨_, _, _, M₁, _, _, _, _, _, a1, x1, _⟩
  rcases M₁ with _ | _
  · exact False.elim a1
  · rcases X with u | _
    · exact ⟨u, rfl⟩
    · exact False.elim x1

/-- Any possible centre for three vertices in the right part lies in the right part. -/
theorem eq_inr_of_isPossibleCentre_inr {R : Type*} [CommRing R]
    {A₁ A₂ A₃ : R × R × R} {X : IncVert R}
    (h : IsPossibleCentre (Sum.inr A₁) (Sum.inr A₂) (Sum.inr A₃) X) :
    ∃ u, X = Sum.inr u := by
  rcases h with ⟨_, _, _, M₁, _, _, _, _, _, a1, x1, _⟩
  rcases M₁ with _ | _
  · rcases X with _ | u
    · exact False.elim x1
    · exact ⟨u, rfl⟩
  · exact False.elim a1

/-! ### Explicit and cleared-denominator centre equations -/

/-- Explicit expanded formula (2) for `Zval A x y` when `x ≠ A.1`. -/
theorem Zval_eq {K : Type*} [Field K] (A : K × K × K) (x y : K) (hx : x ≠ A.1) :
    Zval A x y =
      A.2.2 + (x ^ 2 + A.1 * x + A.1 ^ 2) * (y - A.2.1) +
        (x + A.1) / (x - A.1) * (y - A.2.1) ^ 2 +
        (y - A.2.1) ^ 3 / (x - A.1) ^ 2 := by
  have h : x - A.1 ≠ 0 := sub_ne_zero.mpr hx
  simp only [Zval, Fpoly, slope]
  field_simp
  ring

/-- Away from `x = A.1`, the cleared-denominator polynomial vanishes iff `z = Zval A x y`. -/
theorem clearedEval_eq_zero_iff {K : Type*} [Field K] (A p : K × K × K) (hx : p.1 ≠ A.1) :
    clearedEval A p = 0 ↔ p.2.2 = Zval A p.1 p.2.1 := by
  have h : p.1 - A.1 ≠ 0 := sub_ne_zero.mpr hx
  have hmul : clearedEval A p = (p.1 - A.1) ^ 2 * (p.2.2 - Zval A p.1 p.2.1) := by
    rw [Zval_eq A p.1 p.2.1 hx]
    simp only [clearedEval]
    field_simp
    ring
  rw [hmul, mul_eq_zero, sq_eq_zero_iff, or_iff_right h, sub_eq_zero]

/-- Admissibility is equivalent to `OpenCond` together with the three cleared equations. -/
theorem isAdmissible_iff_cleared {K : Type*} [Field K] (A₁ A₂ A₃ p : K × K × K) :
    IsAdmissible A₁ A₂ A₃ p ↔
      OpenCond A₁ A₂ A₃ p ∧
        clearedEval A₁ p = 0 ∧ clearedEval A₂ p = 0 ∧ clearedEval A₃ p = 0 := by
  simp only [IsAdmissible, OpenCond, slope]
  constructor
  · rintro ⟨hx1, hx2, hx3, hz1, hz2, hz3, hs12, hs13, hs23⟩
    have d1 := sub_ne_zero.mpr hx1
    have d2 := sub_ne_zero.mpr hx2
    have d3 := sub_ne_zero.mpr hx3
    exact ⟨⟨hx1, hx2, hx3,
        (div_eq_div_iff d1 d2).not.mp hs12,
        (div_eq_div_iff d1 d3).not.mp hs13,
        (div_eq_div_iff d2 d3).not.mp hs23⟩,
      (clearedEval_eq_zero_iff A₁ p hx1).mpr hz1,
      (clearedEval_eq_zero_iff A₂ p hx2).mpr hz2,
      (clearedEval_eq_zero_iff A₃ p hx3).mpr hz3⟩
  · rintro ⟨⟨hx1, hx2, hx3, hs12, hs13, hs23⟩, hc1, hc2, hc3⟩
    have d1 := sub_ne_zero.mpr hx1
    have d2 := sub_ne_zero.mpr hx2
    have d3 := sub_ne_zero.mpr hx3
    exact ⟨hx1, hx2, hx3,
      (clearedEval_eq_zero_iff A₁ p hx1).mp hc1,
      (clearedEval_eq_zero_iff A₂ p hx2).mp hc2,
      (clearedEval_eq_zero_iff A₃ p hx3).mp hc3,
      (div_eq_div_iff d1 d2).not.mpr hs12,
      (div_eq_div_iff d1 d3).not.mpr hs13,
      (div_eq_div_iff d2 d3).not.mpr hs23⟩

/-! ### Equivalence between possible centres and admissible triples -/

private theorem common_nbr_inl {K : Type*} [Field K] {A X : K × K × K} {M : IncVert K}
    (hXA : Sum.inl X ≠ (Sum.inl A : IncVert K))
    (hAM : (incGraph K).Adj (Sum.inl A) M) (hXM : (incGraph K).Adj (Sum.inl X) M) :
    X.1 ≠ A.1 ∧ X.2.2 = Zval A X.1 X.2.1 ∧
      M = Sum.inr (slope A X.1 X.2.1,
        X.1 * slope A X.1 X.2.1 - X.2.1,
        Fpoly X.1 (slope A X.1 X.2.1) - X.2.2) := by
  rcases M with _ | ⟨t, p, r⟩
  · exact False.elim hAM
  · rcases hAM with ⟨hab, hac⟩
    rcases hXM with ⟨hxb, hxc⟩
    dsimp only at hab hac hxb hxc
    have hx : X.1 ≠ A.1 := by
      intro heq
      apply hXA
      apply congrArg Sum.inl
      rcases A with ⟨a, b, c⟩
      rcases X with ⟨x, y, z⟩
      dsimp only at heq hab hac hxb hxc
      subst heq
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · exact add_right_cancel (hxb.trans hab.symm)
      · exact add_right_cancel (hxc.trans hac.symm)
    have ht : t = slope A X.1 X.2.1 := by
      have hd : X.1 - A.1 ≠ 0 := sub_ne_zero.mpr hx
      simp only [slope]
      rw [eq_div_iff hd]
      linear_combination hab - hxb
    have hz : X.2.2 = Zval A X.1 X.2.1 := by
      simp only [Zval, ← ht]
      linear_combination hxc - hac
    refine ⟨hx, hz, congrArg Sum.inr ?_⟩
    refine Prod.ext ht (Prod.ext ?_ ?_)
    · rw [← ht]; linear_combination hxb
    · rw [← ht]; linear_combination hxc

private theorem mk_common_nbr_inl {K : Type*} [Field K] {A X : K × K × K}
    (hx : X.1 ≠ A.1) (hz : X.2.2 = Zval A X.1 X.2.1) :
    (incGraph K).Adj (Sum.inl A)
      (Sum.inr (slope A X.1 X.2.1,
        X.1 * slope A X.1 X.2.1 - X.2.1,
        Fpoly X.1 (slope A X.1 X.2.1) - X.2.2)) ∧
    (incGraph K).Adj (Sum.inl X)
      (Sum.inr (slope A X.1 X.2.1,
        X.1 * slope A X.1 X.2.1 - X.2.1,
        Fpoly X.1 (slope A X.1 X.2.1) - X.2.2)) := by
  have hd : X.1 - A.1 ≠ 0 := sub_ne_zero.mpr hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only
    simp only [slope]
    field_simp
    ring
  · dsimp only
    rw [hz]
    simp only [Zval]
    ring
  · simp [incGraph, incRel]

/-- Over a field `K`, `Sum.inl X` is a possible centre for `Sum.inl A₁, Sum.inl A₂, Sum.inl A₃`
    iff `X` satisfies `IsAdmissible A₁ A₂ A₃ X`. -/
theorem isPossibleCentre_iff_admissible {K : Type*} [Field K] (A₁ A₂ A₃ X : K × K × K) :
    IsPossibleCentre (Sum.inl A₁) (Sum.inl A₂) (Sum.inl A₃) (Sum.inl X) ↔
      IsAdmissible A₁ A₂ A₃ X := by
  constructor
  · rintro ⟨h1, h2, h3, M₁, M₂, M₃, h12, h13, h23, a1, x1, a2, x2, a3, x3⟩
    obtain ⟨hx1, hz1, rfl⟩ := common_nbr_inl h1 a1 x1
    obtain ⟨hx2, hz2, rfl⟩ := common_nbr_inl h2 a2 x2
    obtain ⟨hx3, hz3, rfl⟩ := common_nbr_inl h3 a3 x3
    exact ⟨hx1, hx2, hx3, hz1, hz2, hz3,
      fun hs => h12 (by rw [hs]),
      fun hs => h13 (by rw [hs]),
      fun hs => h23 (by rw [hs])⟩
  · rintro ⟨hx1, hx2, hx3, hz1, hz2, hz3, hs12, hs13, hs23⟩
    obtain ⟨a1, x1⟩ := mk_common_nbr_inl hx1 hz1
    obtain ⟨a2, x2⟩ := mk_common_nbr_inl hx2 hz2
    obtain ⟨a3, x3⟩ := mk_common_nbr_inl hx3 hz3
    refine ⟨fun h => hx1 (congrArg Prod.fst (Sum.inl.inj h)),
      fun h => hx2 (congrArg Prod.fst (Sum.inl.inj h)),
      fun h => hx3 (congrArg Prod.fst (Sum.inl.inj h)),
      _, _, _,
      fun h => hs12 (congrArg Prod.fst (Sum.inr.inj h)),
      fun h => hs13 (congrArg Prod.fst (Sum.inr.inj h)),
      fun h => hs23 (congrArg Prod.fst (Sum.inr.inj h)),
      a1, x1, a2, x2, a3, x3⟩

/-! ### Centre bound on both parts and `K'_{3,t}`-freeness -/

private theorem isPossibleCentre_card_le_inl {K : Type*} [Field K]
    (hbound : ∀ A₁ A₂ A₃ : K × K × K, A₁ ≠ A₂ → A₁ ≠ A₃ → A₂ ≠ A₃ →
      ∀ S : Finset (K × K × K), (∀ p ∈ S, IsAdmissible A₁ A₂ A₃ p) → S.card ≤ 15)
    {a₁ a₂ a₃ : K × K × K} (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (S : Finset (IncVert K))
    (hS : ∀ X ∈ S, IsPossibleCentre (Sum.inl a₁) (Sum.inl a₂) (Sum.inl a₃) X) :
    S.card ≤ 15 := by
  let T : Finset (K × K × K) := S.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
  have hST : S = T.map Function.Embedding.inl := by
    ext X
    simp only [Finset.mem_map, Function.Embedding.inl_apply]
    constructor
    · intro hX
      obtain ⟨u, rfl⟩ := eq_inl_of_isPossibleCentre_inl (hS X hX)
      exact ⟨u, Finset.mem_preimage.mpr hX, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact Finset.mem_preimage.mp hu
  rw [hST, Finset.card_map]
  refine hbound a₁ a₂ a₃ h₁₂ h₁₃ h₂₃ T fun p hp => ?_
  exact (isPossibleCentre_iff_admissible a₁ a₂ a₃ p).mp (hS (Sum.inl p) (Finset.mem_preimage.mp hp))

private theorem isPossibleCentre_same_part {R : Type*} [CommRing R] {A₁ A₂ A₃ X : IncVert R}
    (h : IsPossibleCentre A₁ A₂ A₃ X) :
    (A₁.isLeft = A₂.isLeft) ∧ (A₁.isLeft = A₃.isLeft) := by
  rcases h with ⟨_, _, _, M₁, M₂, M₃, _, _, _, a1, x1, a2, x2, a3, x3⟩
  rcases X with _ | _
  · rcases M₁ with _ | _
    · exact False.elim x1
    · rcases M₂ with _ | _
      · exact False.elim x2
      · rcases M₃ with _ | _
        · exact False.elim x3
        · rcases A₁ with _ | _ <;> rcases A₂ with _ | _ <;> rcases A₃ with _ | _ <;>
            first | exact ⟨rfl, rfl⟩ | exact False.elim a1 | exact False.elim a2 | exact False.elim a3
  · rcases M₁ with _ | _
    · rcases M₂ with _ | _
      · rcases M₃ with _ | _
        · rcases A₁ with _ | _ <;> rcases A₂ with _ | _ <;> rcases A₃ with _ | _ <;>
            first | exact ⟨rfl, rfl⟩ | exact False.elim a1 | exact False.elim a2 | exact False.elim a3
        · exact False.elim x3
      · exact False.elim x2
    · exact False.elim x1

/-- Finset version of the `≤ 15` centre bound for any three pairwise distinct vertices of
    `incGraph K` (in either part, or mixed parts where no possible centre exists). -/
theorem centre_bound_both_parts_finset {K : Type*} [Field K]
    (hbound : ∀ A₁ A₂ A₃ : K × K × K, A₁ ≠ A₂ → A₁ ≠ A₃ → A₂ ≠ A₃ →
      ∀ S : Finset (K × K × K), (∀ p ∈ S, IsAdmissible A₁ A₂ A₃ p) → S.card ≤ 15)
    {A₁ A₂ A₃ : IncVert K} (h₁₂ : A₁ ≠ A₂) (h₁₃ : A₁ ≠ A₃) (h₂₃ : A₂ ≠ A₃)
    (S : Finset (IncVert K)) (hS : ∀ X ∈ S, IsPossibleCentre A₁ A₂ A₃ X) :
    S.card ≤ 15 := by
  by_cases hne : S.Nonempty
  · obtain ⟨X₀, hX₀⟩ := hne
    have ⟨hp12, hp13⟩ := isPossibleCentre_same_part (hS X₀ hX₀)
    rcases A₁ with a₁ | a₁ <;> rcases A₂ with a₂ | a₂ <;> rcases A₃ with a₃ | a₃ <;>
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, Bool.false_eq_true] at hp12 hp13
    · exact isPossibleCentre_card_le_inl hbound
        (fun h => h₁₂ (congrArg Sum.inl h))
        (fun h => h₁₃ (congrArg Sum.inl h))
        (fun h => h₂₃ (congrArg Sum.inl h)) S hS
    · rw [← Finset.card_map (incGraph_swap K).toEquiv.toEmbedding]
      refine isPossibleCentre_card_le_inl hbound
        (fun h => h₁₂ (congrArg Sum.inr h))
        (fun h => h₁₃ (congrArg Sum.inr h))
        (fun h => h₂₃ (congrArg Sum.inr h)) _ ?_
      intro Y hY
      obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hY
      exact isPossibleCentre_swap_mp (hS X hX)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Every triple of pairwise distinct vertices in `incGraph K` has at most `15` possible centres. -/
theorem centre_bound_both_parts {K : Type*} [Field K]
    (hbound : ∀ A₁ A₂ A₃ : K × K × K, A₁ ≠ A₂ → A₁ ≠ A₃ → A₂ ≠ A₃ →
      ∀ S : Finset (K × K × K), (∀ p ∈ S, IsAdmissible A₁ A₂ A₃ p) → S.card ≤ 15)
    {A₁ A₂ A₃ : IncVert K} (h₁₂ : A₁ ≠ A₂) (h₁₃ : A₁ ≠ A₃) (h₂₃ : A₂ ≠ A₃) :
    { X : IncVert K | IsPossibleCentre A₁ A₂ A₃ X }.ncard ≤ 15 := by
  by_cases hfin : { X : IncVert K | IsPossibleCentre A₁ A₂ A₃ X }.Finite
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact centre_bound_both_parts_finset hbound h₁₂ h₁₃ h₂₃ hfin.toFinset
      (fun _ hX => (hfin.mem_toFinset).mp hX)
  · obtain ⟨S, hSub, hcard⟩ := Set.Infinite.exists_subset_card_eq hfin 16
    have := centre_bound_both_parts_finset hbound h₁₂ h₁₃ h₂₃ S (fun _ hX => hSub hX)
    omega

/-- If every triple of distinct bases in `K³` has at most `15` admissible triples, then
    `incGraph K` is `K'_{3,t}`-free for every `t ≥ 16`. -/
theorem incGraph_free_subdivK {K : Type*} [Field K] (t : ℕ)
    (hbound : ∀ A₁ A₂ A₃ : K × K × K, A₁ ≠ A₂ → A₁ ≠ A₃ → A₂ ≠ A₃ →
      ∀ S : Finset (K × K × K), (∀ p ∈ S, IsAdmissible A₁ A₂ A₃ p) → S.card ≤ 15)
    (ht : 16 ≤ t) :
    IsHFree (SubdivK 3 t) (incGraph K) := by
  classical
  refine ⟨fun φ => ?_⟩
  let f : Fin t → IncVert K := fun j => φ (Sum.inr (Sum.inl j))
  have hf_inj : Function.Injective f := fun j₁ j₂ h =>
    Sum.inl.inj (Sum.inr.inj (φ.injective h))
  let S : Finset (IncVert K) := Finset.univ.image f
  have hcard : S.card = t := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hle : S.card ≤ 15 := by
    refine centre_bound_both_parts_finset hbound
      (A₁ := φ (Sum.inl 0)) (A₂ := φ (Sum.inl 1)) (A₃ := φ (Sum.inl 2))
      (φ.injective.ne (by simp))
      (φ.injective.ne (by simp))
      (φ.injective.ne (by simp)) S ?_
    intro X hX
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨φ.injective.ne (by simp), φ.injective.ne (by simp), φ.injective.ne (by simp),
      φ (Sum.inr (Sum.inr (0, j))), φ (Sum.inr (Sum.inr (1, j))), φ (Sum.inr (Sum.inr (2, j))),
      φ.injective.ne (by simp), φ.injective.ne (by simp), φ.injective.ne (by simp),
      φ.toHom.map_rel (by rfl), φ.toHom.map_rel (by rfl),
      φ.toHom.map_rel (by rfl), φ.toHom.map_rel (by rfl),
      φ.toHom.map_rel (by rfl), φ.toHom.map_rel (by rfl)⟩
  omega

/-! ### Arithmetic of `𝔽_{7^{2m+1}}` -/

/-- Any finite field of order `7^{2m+1}` has characteristic `7`. -/
theorem charP_seven_of_card_pow {k : Type*} [Field k] [Fintype k] {m : ℕ}
    (hk : Fintype.card k = 7 ^ (2 * m + 1)) : CharP k 7 := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' k
  have hdvd : p ∣ 7 ^ (2 * m + 1) := by
    rw [← hk, hcard]
    exact dvd_pow_self p n.ne_zero
  have hp7 : p = 7 :=
    (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hdvd)
  exact hp7 ▸ hchar

/-- `-1` is not a square in a finite field of order `7^{2m+1}`. -/
theorem nonsquare_neg_one_of_odd_pow_seven {k : Type*} [Field k] [Fintype k] {m : ℕ}
    (hk : Fintype.card k = 7 ^ (2 * m + 1)) : ¬ IsSquare (-1 : k) := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hmod_all : ∀ j : ℕ, 7 ^ (2 * j + 1) % 4 = 3 := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, pow_add, Nat.mul_mod, ih]
      decide
  have hmod := hmod_all m
  have hcard : Fintype.card k - 1 = 2 * (2 * (7 ^ (2 * m + 1) / 4) + 1) := by omega
  have hpow := FiniteField.pow_card_sub_one_eq_one r hr0
  rw [hcard, pow_mul, sq, ← hr, Odd.neg_one_pow ⟨_, rfl⟩] at hpow
  have : CharP k 7 := charP_seven_of_card_pow hk
  have h2 : ((2 : ℕ) : k) = 0 := by
    push_cast
    linear_combination -hpow
  have : 7 ∣ 2 := (CharP.cast_eq_zero_iff k 7 2).mp h2
  omega

/-- `-2` is not a square in a finite field of order `7^{2m+1}`. -/
theorem nonsquare_neg_two_of_odd_pow_seven {k : Type*} [Field k] [Fintype k] {m : ℕ}
    (hk : Fintype.card k = 7 ^ (2 * m + 1)) : ¬ IsSquare (-2 : k) := by
  rintro ⟨r, hr⟩
  apply nonsquare_neg_one_of_odd_pow_seven hk
  refine ⟨r ^ 3, ?_⟩
  have : CharP k 7 := charP_seven_of_card_pow hk
  have h7 : (7 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 7
  calc
    (-1 : k) = (-2 : k) ^ 3 := by linear_combination h7
    _ = (r * r) ^ 3 := by rw [hr]
    _ = r ^ 3 * r ^ 3 := by ring

/-! ### Padding and lower bound on `extremalNumber` -/

/-- For `s, t > 0`, the one-subdivision `SubdivK s t` has no isolated vertices. -/
theorem subdivK_no_isolated {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    ∀ w : SubdivKVert s t, ∃ w' : SubdivKVert s t, (SubdivK s t).Adj w w'
  | Sum.inl i => ⟨Sum.inr (Sum.inr (i, ⟨0, ht⟩)), rfl⟩
  | Sum.inr (Sum.inl j) => ⟨Sum.inr (Sum.inr (⟨0, hs⟩, j)), rfl⟩
  | Sum.inr (Sum.inr (i, _)) => ⟨Sum.inl i, rfl⟩

/-- Any `H`-free finite graph on at most `n` vertices yields a lower bound on `extremalNumber n H`,
    provided `H` has no isolated vertices (so padding with isolated vertices preserves
    `H`-freeness). -/
theorem extremalNumber_ge_of_free {V W : Type*} [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {n : ℕ}
    (hnoiso : ∀ w : W, ∃ w' : W, H.Adj w w')
    (hcard : Fintype.card V ≤ n) (hfree : IsHFree H G) :
    G.edgeSet.ncard ≤ extremalNumber n H := by
  let e : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hcard)
  let G' : SimpleGraph (Fin n) := {
    Adj := fun x y => ∃ u v, e u = x ∧ e v = y ∧ G.Adj u v
    symm := ⟨fun _ _ ⟨u, v, hu, hv, h⟩ => ⟨v, u, hv, hu, h.symm⟩⟩
    loopless := ⟨fun _ ⟨u, v, hu, hv, h⟩ => by
      have : u = v := e.injective (hu.trans hv.symm)
      subst this
      exact G.loopless.irrefl u h⟩
  }
  have hfree' : IsHFree H G' := by
    refine ⟨fun φ => ?_⟩
    have hmem : ∀ w : W, ∃ u : V, e u = φ w := by
      intro w
      obtain ⟨w', hw'⟩ := hnoiso w
      obtain ⟨u, _, hu, _⟩ := φ.toHom.map_rel hw'
      exact ⟨u, hu⟩
    choose ψ hψ using hmem
    have hψ_inj : Function.Injective ψ := fun w₁ w₂ h =>
      φ.injective ((hψ w₁).symm.trans ((congrArg e h).trans (hψ w₂)))
    have hψ_adj : ∀ {w₁ w₂ : W}, H.Adj w₁ w₂ → G.Adj (ψ w₁) (ψ w₂) := by
      intro w₁ w₂ hw
      obtain ⟨u, v, hu, hv, huv⟩ := φ.toHom.map_rel hw
      rw [e.injective ((hψ w₁).trans hu.symm), e.injective ((hψ w₂).trans hv.symm)]
      exact huv
    exact hfree.false ⟨⟨ψ, hψ_adj⟩, hψ_inj⟩
  have hedges : G'.edgeSet = Sym2.map e '' G.edgeSet := by
    ext s
    induction s using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_image, G']
      constructor
      · rintro ⟨u, v, rfl, rfl, h⟩
        exact ⟨s(u, v), h, rfl⟩
      · rintro ⟨t, ht, hte⟩
        induction t using Sym2.ind with
        | _ u v =>
          change s(e u, e v) = s(x, y) at hte
          rcases Sym2.eq_iff.mp hte with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨u, v, hu, hv, ht⟩
          · exact ⟨v, u, hv, hu, ht.symm⟩
  have hbdd : BddAbove { m : ℕ | ∃ F : SimpleGraph (Fin n), IsHFree H F ∧ F.edgeSet.ncard = m } := by
    refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro m ⟨F, _, rfl⟩
    calc
      F.edgeSet.ncard ≤ (Set.univ : Set (Sym2 (Fin n))).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
      _ = Fintype.card (Sym2 (Fin n)) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  refine le_csSup hbdd ⟨G', hfree', ?_⟩
  rw [hedges, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- For every `n ≥ 686`, there exists `m : ℕ` with `q = 7^{2m+1}` satisfying `2 q³ ≤ n` and
    `n < 2 (49 q)³`, recorded in fourth-power form `n⁴ < 2⁴ · 49¹² · (q⁴)³`. -/
theorem exists_odd_pow_seven_scale {n : ℕ} (hn : 686 ≤ n) :
    ∃ m : ℕ, 2 * (7 ^ (2 * m + 1)) ^ 3 ≤ n ∧
      n ^ 4 < 2 ^ 4 * 49 ^ 12 * ((7 ^ (2 * m + 1)) ^ 4) ^ 3 := by
  classical
  have hex : ∃ k : ℕ, n < 2 * (7 ^ (2 * k + 1)) ^ 3 := by
    refine ⟨n, ?_⟩
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 7 ^ (2 * n + 1) :=
      (Nat.pow_le_pow_left (by decide) n).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 7 ^ (2 * n + 1) ≤ (7 ^ (2 * n + 1)) ^ 3 :=
      Nat.le_self_pow (by decide) _
    omega
  let k := Nat.find hex
  have hk_lt : n < 2 * (7 ^ (2 * k + 1)) ^ 3 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_lt
    norm_num at hk_lt
    omega
  refine ⟨k - 1, ?_, ?_⟩
  · have hnot := Nat.find_min hex (show k - 1 < k by omega)
    omega
  · set q := 7 ^ (2 * (k - 1) + 1)
    have hstep : 7 ^ (2 * k + 1) = 49 * q := by
      have hk1 : 2 * k + 1 = (2 * (k - 1) + 1) + 2 := by omega
      rw [hk1, pow_add]
      ring
    rw [hstep] at hk_lt
    calc
      n ^ 4 < (2 * (49 * q) ^ 3) ^ 4 := Nat.pow_lt_pow_left hk_lt (by decide)
      _ = 2 ^ 4 * 49 ^ 12 * (q ^ 4) ^ 3 := by ring

/-- Exact integer form of the `Ω(n^{4/3})` lower bound on `extremalNumber n (SubdivK 3 t)`. -/
theorem extremalNumber_lower_nat [Fact (Nat.Prime 7)] (t : ℕ) (ht : 16 ≤ t)
    (h_free : ∀ m : ℕ, IsHFree (SubdivK 3 t) (incGraph (GaloisField 7 (2 * m + 1))))
    {n : ℕ} (hn : 686 ≤ n) :
    n ^ 4 < 2 ^ 4 * 49 ^ 12 * (extremalNumber n (SubdivK 3 t)) ^ 3 := by
  classical
  obtain ⟨m, hle, hlt⟩ := exists_odd_pow_seven_scale hn
  let _ : Fintype (GaloisField 7 (2 * m + 1)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 7 (2 * m + 1)) = 7 ^ (2 * m + 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 7 (2 * m + 1) (by omega)]
  have hverts : Fintype.card (IncVert (GaloisField 7 (2 * m + 1))) ≤ n := by
    rw [incGraph_card_verts, hcard]
    exact hle
  have hedges : (7 ^ (2 * m + 1)) ^ 4 ≤ extremalNumber n (SubdivK 3 t) := by
    rw [← hcard, ← incGraph_card_edges (GaloisField 7 (2 * m + 1))]
    exact extremalNumber_ge_of_free (subdivK_no_isolated (by omega) (by omega)) hverts (h_free m)
  exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hedges 3))

/-- Real-valued lower bound `49⁻⁴ · 2⁻⁴/³ · n⁴/³ < ex(n, K'_{3,t})` for all `t ≥ 16` and
    `n ≥ 686`. -/
theorem extremalNumber_lower_real [Fact (Nat.Prime 7)] (t : ℕ) (ht : 16 ≤ t)
    (h_free : ∀ m : ℕ, IsHFree (SubdivK 3 t) (incGraph (GaloisField 7 (2 * m + 1))))
    {n : ℕ} (hn : 686 ≤ n) :
    (49 : ℝ) ^ (-4 : ℤ) * (2 : ℝ) ^ (-(4 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) <
      (extremalNumber n (SubdivK 3 t) : ℝ) := by
  have hnat : ((n : ℝ)) ^ 4 <
      (2 : ℝ) ^ 4 * (49 : ℝ) ^ 12 * (extremalNumber n (SubdivK 3 t) : ℝ) ^ 3 := by
    exact_mod_cast extremalNumber_lower_nat t ht h_free hn
  refine lt_of_pow_lt_pow_left₀ 3 (Nat.cast_nonneg _) ?_
  have h49 : ((49 : ℝ) ^ (-4 : ℤ)) ^ 3 = ((49 : ℝ) ^ 12)⁻¹ := by norm_num
  have h2 : ((2 : ℝ) ^ (-(4 : ℝ) / 3)) ^ 3 = ((2 : ℝ) ^ 4)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hn3 : ((n : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 = (n : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rw [mul_pow, mul_pow, h49, h2, hn3]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 4 * (49 : ℝ) ^ 12 := by norm_num
  calc
    ((49 : ℝ) ^ 12)⁻¹ * ((2 : ℝ) ^ 4)⁻¹ * (n : ℝ) ^ 4
        = (n : ℝ) ^ 4 / ((2 : ℝ) ^ 4 * (49 : ℝ) ^ 12) := by ring
    _ < (extremalNumber n (SubdivK 3 t) : ℝ) ^ 3 := (div_lt_iff₀ hpos).mpr (by linarith)

end Sixteen
