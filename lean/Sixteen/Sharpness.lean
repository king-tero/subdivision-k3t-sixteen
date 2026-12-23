import Sixteen.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Sharpness and field-restriction results for the `K'_{3,16}`-free incidence graph

Formalizes Sections 5 and 6 of *The Turán number of the one-subdivision of K_{3,t} for t ≥ 16*:
1. `split_quadratic` (Proposition 4): whenever `k` is a finite field of odd order in which `-1`
   is a square, `incGraph k` contains a one-subdivision of the complete graph on `k`, and hence
   contains `K'_{3, |k| - 3}` for `|k| ≥ 6` (`split_quadratic_subdivK`).
2. `certF`, `certF_irreducible`, `cert_copy_adjoinRoot`, `attainment_all_mul`, and
   `attainment_odd_mul`: the explicit degree-15 polynomial over `𝔽₇` and Frobenius-orbit
   certificate showing that `incGraph k` contains `K'_{3, 15}` whenever `|k| = 7^(15 * h)` with
   `h ≥ 1` (in particular for all odd `h`).
3. `incGraph_f67_contains_17`: the negative control over `𝔽₆₇` showing that `-1` being a
   nonsquare alone does not prevent `K'_{3, 17}` (since `-2` is a square in `𝔽₆₇`).
-/

namespace Sixteen

open Polynomial

/-! ### Part 1: Lifting copies along injective ring homomorphisms and subdividing cliques -/

private theorem Fpoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a t : R) :
    Fpoly (f a) (f t) = f (Fpoly a t) := by
  simp only [Fpoly, map_add, map_mul, map_pow]

private theorem incRel_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {u v : R × R × R} (h : incRel u v) : incRel (mapTriple f u) (mapTriple f v) := by
  rcases h with ⟨h1, h2⟩
  exact ⟨by simp only [mapTriple, ← map_add, ← map_mul, h1],
         by simp only [mapTriple, ← map_add, Fpoly_map, h2]⟩

private def mkCopy {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : V → W) (hrel : ∀ {a b}, H.Adj a b → G.Adj (f a) (f b))
    (hinj : Function.Injective f) : H.Copy G :=
  ⟨⟨f, hrel⟩, hinj⟩

private def incGraphCopyOfRingHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) : (incGraph R).Copy (incGraph S) :=
  mkCopy (Sum.map (mapTriple f) (mapTriple f))
    (by
      rintro (u | u) (v | v) h
      · exact h
      · exact incRel_map f h
      · exact incRel_map f h
      · exact h)
    (by
      have hm : Function.Injective (mapTriple f) := by
        rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
        simp only [mapTriple, Prod.mk.injEq] at h
        exact Prod.ext (hf h.1) (Prod.ext (hf h.2.1) (hf h.2.2))
      exact Sum.map_injective.mpr ⟨hm, hm⟩)

private noncomputable def subdivKCopySubdivClique {α : Type*} [Fintype α] {s t : ℕ}
    (hst : s + t ≤ Fintype.card α) : (SubdivK s t).Copy (SubdivClique α) :=
  let e := (Fintype.equivFin α).symm
  let leftV (i : Fin s) : α := e ⟨i.val, by omega⟩
  let rightV (j : Fin t) : α := e ⟨s + j.val, by omega⟩
  have hlr : ∀ i j, leftV i ≠ rightV j := by
    intro i j h
    have := congrArg Fin.val (e.injective h)
    dsimp at this
    omega
  mkCopy
    (fun
      | Sum.inl i => Sum.inl (leftV i)
      | Sum.inr (Sum.inl j) => Sum.inl (rightV j)
      | Sum.inr (Sum.inr (i, j)) =>
          Sum.inr ⟨s(leftV i, rightV j), by rw [Sym2.mk_isDiag_iff]; exact hlr i j⟩)
    (by
      rintro (i | j | ⟨i, j⟩) (i' | j' | ⟨i', j'⟩) h <;> simp only [SubdivK] at h
      · subst h; simp [SubdivClique]
      · subst h; simp [SubdivClique]
      · subst h; simp [SubdivClique]
      · subst h; simp [SubdivClique])
    (by
      rintro (i | j | ⟨i, j⟩) (i' | j' | ⟨i', j'⟩) h
      · simp only [Sum.inl.injEq] at h
        have hv : i.val = i'.val := congrArg (fun x : Fin (Fintype.card α) => x.val) (e.injective h)
        exact congrArg Sum.inl (Fin.ext hv)
      · simp only [Sum.inl.injEq] at h; exact absurd h (hlr i j')
      · exact nomatch h
      · simp only [Sum.inl.injEq] at h; exact absurd h.symm (hlr i' j)
      · simp only [Sum.inl.injEq] at h
        have hv : s + j.val = s + j'.val :=
          congrArg (fun x : Fin (Fintype.card α) => x.val) (e.injective h)
        exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (Nat.add_left_cancel hv))
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · simp only [Sum.inr.injEq, Subtype.mk.injEq, Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hi : i.val = i'.val :=
            congrArg (fun x : Fin (Fintype.card α) => x.val) (e.injective h1)
          have hj : s + j.val = s + j'.val :=
            congrArg (fun x : Fin (Fintype.card α) => x.val) (e.injective h2)
          exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext (Fin.ext hi) (Fin.ext (Nat.add_left_cancel hj)))
        · exact absurd h1 (hlr i j'))

/-- Over any field `k` with `2 ≠ 0` in which `-1` is a square, `1 + 2v + 2v²` has a root. -/
theorem exists_root_quad_of_isSquare_neg_one {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) (hi : IsSquare (-1 : k)) :
    ∃ β : k, 1 + 2 * β + 2 * β ^ 2 = 0 := by
  rcases hi with ⟨r, hr⟩
  refine ⟨(r - 1) / 2, ?_⟩
  field_simp [h2]
  linear_combination -hr

private theorem two_ne_zero_of_odd_card {k : Type*} [Field k] [Fintype k]
    (hodd : Odd (Fintype.card k)) : (2 : k) ≠ 0 := by
  intro h2
  have hord : addOrderOf (1 : k) = 2 := by
    apply addOrderOf_eq_prime
    · simpa [two_nsmul, two_mul] using h2
    · exact one_ne_zero
  have hdvd : 2 ∣ Fintype.card k := hord ▸ addOrderOf_dvd_card (x := (1 : k))
  rcases hodd with ⟨m, hm⟩
  omega

/-- Explicit-root form of Proposition 4: for any field `k` and any root `β` of `1 + 2v + 2v²`,
    `incGraph k` contains a one-subdivision of the complete graph on `k`. -/
theorem split_quadratic_of_root {k : Type*} [Field k]
    (β : k) (hβ : 1 + 2 * β + 2 * β ^ 2 = 0) :
    Nonempty ((SubdivClique k).Copy (incGraph k)) := by
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h] at hβ
    norm_num at hβ
  let M : k → k → k × k × k := fun a x =>
    (β * (a + x), β * (a * x), Fpoly a (β * (a + x)) - (β + β ^ 2 + β ^ 3) * a ^ 4)
  let U : k → k × k × k := fun a =>
    (a, β * a ^ 2, (β + β ^ 2 + β ^ 3) * a ^ 4)
  have hMsym : ∀ a x : k, M a x = M x a := by
    intro a x
    refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
    dsimp [M, Fpoly]
    linear_combination -β * x * a * (x ^ 2 - a ^ 2) * hβ
  have hMadj : ∀ a x : k, incRel (U a) (M a x) := fun _ _ => ⟨by ring, by ring⟩
  refine ⟨mkCopy
    (fun
      | Sum.inl a => Sum.inl (U a)
      | Sum.inr e => Sum.inr (Sym2.lift ⟨M, hMsym⟩ e.1))
    (by
      rintro (a | ⟨e, he⟩) (a' | ⟨e', he'⟩) h
      · exact h
      · simp only [SubdivClique] at h
        induction e' using Sym2.ind with
        | _ u v =>
          simp only [Sym2.mem_iff] at h
          rcases h with rfl | rfl
          · exact hMadj a v
          · change incRel (U a) (M u a)
            rw [hMsym u a]
            exact hMadj a u
      · simp only [SubdivClique] at h
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.mem_iff] at h
          rcases h with rfl | rfl
          · exact hMadj a' v
          · change incRel (U a') (M u a')
            rw [hMsym u a']
            exact hMadj a' u
      · exact h)
    (by
      rintro (a | ⟨e₁, he₁⟩) (a' | ⟨e₂, he₂⟩) h
      · simp only [Sum.inl.injEq, U, Prod.mk.injEq] at h
        exact congrArg Sum.inl h.1
      · exact nomatch h
      · exact nomatch h
      · simp only [Sum.inr.injEq] at h
        refine congrArg Sum.inr (Subtype.ext ?_)
        induction e₁ using Sym2.ind with
        | _ a x =>
          induction e₂ using Sym2.ind with
          | _ b y =>
            simp only [Sym2.lift_mk, M, Prod.mk.injEq] at h
            have hS : a + x = b + y := mul_left_cancel₀ hβ0 h.1
            have hP : a * x = b * y := mul_left_cancel₀ hβ0 h.2.1
            have hprod : (a - b) * (a - y) = 0 := by linear_combination a * hS - hP
            rcases mul_eq_zero.mp hprod with hab | hay
            · have ha : a = b := sub_eq_zero.mp hab
              have hx : x = y := by linear_combination hS - ha
              simp only [ha, hx]
            · have ha : a = y := sub_eq_zero.mp hay
              have hx : x = b := by linear_combination hS - ha
              simp only [ha, hx, Sym2.eq_swap])⟩

/-- Field-characteristic form of Proposition 4 (without finiteness). -/
theorem split_quadratic_of_ringChar (k : Type*) [Field k]
    (hchar : ringChar k ≠ 2) (hi : IsSquare (-1 : k)) :
    Nonempty ((SubdivClique k).Copy (incGraph k)) := by
  have h2 : (2 : k) ≠ 0 := by
    intro h
    have hdvd : ringChar k ∣ 2 := ringChar.dvd (by simpa using h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact absurd h1 CharP.ringChar_ne_one
    · exact hchar h2'
  rcases exists_root_quad_of_isSquare_neg_one h2 hi with ⟨β, hβ⟩
  exact split_quadratic_of_root β hβ

/-- Proposition 4: for every finite field `k` of odd order in which `-1` is a square,
    `incGraph k` contains the one-subdivision of the complete graph on `k`. -/
theorem split_quadratic (k : Type*) [Field k] [Fintype k]
    (hodd : Odd (Fintype.card k)) (hi : IsSquare (-1 : k)) :
    Nonempty ((SubdivClique k).Copy (incGraph k)) := by
  rcases exists_root_quad_of_isSquare_neg_one (two_ne_zero_of_odd_card hodd) hi with ⟨β, hβ⟩
  exact split_quadratic_of_root β hβ

/-- Corollary of Proposition 4: for `|k| ≥ 6`, `incGraph k` contains `K'_{3, |k| - 3}`. -/
theorem split_quadratic_subdivK (k : Type*) [Field k] [Fintype k]
    (hodd : Odd (Fintype.card k)) (hi : IsSquare (-1 : k)) (hq : Fintype.card k ≥ 6) :
    Nonempty ((SubdivK 3 (Fintype.card k - 3)).Copy (incGraph k)) := by
  rcases split_quadratic k hodd hi with ⟨c⟩
  exact ⟨c.comp (subdivKCopySubdivClique (by omega))⟩

/-! ### Part 2: The explicit degree-15 certificate over `𝔽₇` (Section 5) -/

section Cert7

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The monic degree-15 certificate polynomial `f = 1650063442505111` (ascending degree order)
    over `𝔽₇`. -/
noncomputable def certF : Polynomial (ZMod 7) :=
  1 + C 6 * X + C 5 * X ^ 2 + C 6 * X ^ 5 + C 3 * X ^ 6 + C 4 * X ^ 7 +
  C 4 * X ^ 8 + C 2 * X ^ 9 + C 5 * X ^ 10 + C 5 * X ^ 12 +
  X ^ 13 + X ^ 14 + X ^ 15

private theorem certF_monic : certF.Monic := by
  rw [certF]; monicity!

private theorem certF_natDegree : certF.natDegree = 15 := by
  rw [certF]; compute_degree!

private theorem certF_degree : certF.degree = 15 := by
  rw [degree_eq_natDegree certF_monic.ne_zero, certF_natDegree]; rfl

private theorem certF_eval_ne_zero (a : ZMod 7) : certF.eval a ≠ 0 := by
  simp only [certF, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one]
  fin_cases a <;> decide

private theorem adjoinRoot_certF_charP : CharP (AdjoinRoot certF) 7 := by
  have hinj : Function.Injective (AdjoinRoot.of certF) := by
    intro a b hab
    have hsub : AdjoinRoot.mk certF (C (a - b)) = 0 := by
      rw [map_sub, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_C, hab, sub_self]
    have hdvd : certF ∣ C (a - b) := AdjoinRoot.mk_eq_zero.mp hsub
    have hdeg : (C (a - b)).degree < certF.degree := by
      rw [certF_degree]
      exact lt_of_le_of_lt degree_C_le (by decide)
    exact sub_eq_zero.mp (C_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd hdeg))
  exact charP_of_injective_ringHom hinj 7

/-- Compact 15-tuple of natural numbers for fast kernel-checked arithmetic in `𝔽₇[T]/(certF)`. -/
private structure V15 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ
  c11 : ℕ
  c12 : ℕ
  c13 : ℕ
  c14 : ℕ

namespace V15

private def const (c : ℕ) : V15 :=
  ⟨c % 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def add : V15 → V15 → V15
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩,
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ =>
    ⟨(a0 + b0) % 7, (a1 + b1) % 7, (a2 + b2) % 7, (a3 + b3) % 7, (a4 + b4) % 7,
     (a5 + b5) % 7, (a6 + b6) % 7, (a7 + b7) % 7, (a8 + b8) % 7, (a9 + b9) % 7,
     (a10 + b10) % 7, (a11 + b11) % 7, (a12 + b12) % 7, (a13 + b13) % 7, (a14 + b14) % 7⟩

private def scale (c : ℕ) : V15 → V15
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ =>
    ⟨(c * a0) % 7, (c * a1) % 7, (c * a2) % 7, (c * a3) % 7, (c * a4) % 7,
     (c * a5) % 7, (c * a6) % 7, (c * a7) % 7, (c * a8) % 7, (c * a9) % 7,
     (c * a10) % 7, (c * a11) % 7, (c * a12) % 7, (c * a13) % 7, (c * a14) % 7⟩

/-- Fused Horner step `X * acc + c * v (mod certF)`, using
    `X¹⁵ ≡ 6 + X + 2X² + X⁵ + 4X⁶ + 3X⁷ + 3X⁸ + 5X⁹ + 2X¹⁰ + 2X¹² + 6X¹³ + 6X¹⁴ (mod 7)`. -/
private def step (c : ℕ) : V15 → V15 → V15
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩,
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ =>
    ⟨(6 * a14 + c * b0) % 7, (a0 + a14 + c * b1) % 7, (a1 + 2 * a14 + c * b2) % 7,
     (a2 + c * b3) % 7, (a3 + c * b4) % 7, (a4 + a14 + c * b5) % 7,
     (a5 + 4 * a14 + c * b6) % 7, (a6 + 3 * a14 + c * b7) % 7, (a7 + 3 * a14 + c * b8) % 7,
     (a8 + 5 * a14 + c * b9) % 7, (a9 + 2 * a14 + c * b10) % 7, (a10 + c * b11) % 7,
     (a11 + 2 * a14 + c * b12) % 7, (a12 + 6 * a14 + c * b13) % 7, (a13 + 6 * a14 + c * b14) % 7⟩

private def mul (u v : V15) : V15 :=
  let s := scale u.c14 v
  let s := step u.c13 s v
  let s := step u.c12 s v
  let s := step u.c11 s v
  let s := step u.c10 s v
  let s := step u.c9 s v
  let s := step u.c8 s v
  let s := step u.c7 s v
  let s := step u.c6 s v
  let s := step u.c5 s v
  let s := step u.c4 s v
  let s := step u.c3 s v
  let s := step u.c2 s v
  let s := step u.c1 s v
  step u.c0 s v

/-- Columns `F_j = T^(7j) mod certF` for `j = 1, …, 14`. -/
private def F1  : V15 := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
private def F2  : V15 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
private def F3  : V15 := ⟨4, 6, 1, 0, 0, 3, 0, 5, 6, 3, 5, 3, 5, 4, 2⟩
private def F4  : V15 := ⟨5, 1, 1, 2, 4, 2, 4, 3, 4, 1, 4, 5, 3, 4, 0⟩
private def F5  : V15 := ⟨2, 5, 6, 2, 4, 4, 1, 4, 6, 3, 2, 1, 4, 3, 3⟩
private def F6  : V15 := ⟨0, 4, 1, 2, 2, 6, 2, 5, 6, 4, 3, 2, 4, 5, 2⟩
private def F7  : V15 := ⟨0, 4, 4, 1, 3, 4, 2, 5, 3, 1, 4, 5, 3, 5, 5⟩
private def F8  : V15 := ⟨5, 1, 2, 2, 4, 6, 0, 4, 3, 1, 6, 0, 1, 6, 5⟩
private def F9  : V15 := ⟨6, 6, 5, 3, 3, 2, 6, 1, 2, 5, 6, 4, 0, 3, 2⟩
private def F10 : V15 := ⟨1, 0, 3, 3, 1, 1, 2, 4, 4, 2, 4, 5, 5, 5, 3⟩
private def F11 : V15 := ⟨0, 0, 1, 4, 0, 2, 6, 0, 4, 1, 1, 6, 6, 0, 0⟩
private def F12 : V15 := ⟨2, 1, 5, 3, 5, 4, 1, 5, 0, 1, 1, 1, 6, 4, 0⟩
private def F13 : V15 := ⟨5, 4, 4, 6, 3, 4, 0, 6, 2, 6, 2, 5, 4, 0, 4⟩
private def F14 : V15 := ⟨4, 6, 5, 0, 5, 2, 2, 3, 3, 4, 0, 5, 3, 2, 2⟩

/-- Depth-1 linear Frobenius map `u ↦ u^7 mod certF` using the precomputed columns `F0..F14`. -/
private def frob : V15 → V15
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ =>
    ⟨(a0 + 4*a3 + 5*a4 + 2*a5 + 5*a8 + 6*a9 + a10 + 2*a12 + 5*a13 + 4*a14) % 7,
     (6*a3 + a4 + 5*a5 + 4*a6 + 4*a7 + a8 + 6*a9 + a12 + 4*a13 + 6*a14) % 7,
     (a3 + a4 + 6*a5 + a6 + 4*a7 + 2*a8 + 5*a9 + 3*a10 + a11 + 5*a12 + 4*a13 + 5*a14) % 7,
     (2*a4 + 2*a5 + 2*a6 + a7 + 2*a8 + 3*a9 + 3*a10 + 4*a11 + 3*a12 + 6*a13) % 7,
     (4*a4 + 4*a5 + 2*a6 + 3*a7 + 4*a8 + 3*a9 + a10 + 5*a12 + 3*a13 + 5*a14) % 7,
     (3*a3 + 2*a4 + 4*a5 + 6*a6 + 4*a7 + 6*a8 + 2*a9 + a10 + 2*a11 + 4*a12 + 4*a13 + 2*a14) % 7,
     (4*a4 + a5 + 2*a6 + 2*a7 + 6*a9 + 2*a10 + 6*a11 + a12 + 2*a14) % 7,
     (a1 + 5*a3 + 3*a4 + 4*a5 + 5*a6 + 5*a7 + 4*a8 + a9 + 4*a10 + 5*a12 + 6*a13 + 3*a14) % 7,
     (6*a3 + 4*a4 + 6*a5 + 6*a6 + 3*a7 + 3*a8 + 2*a9 + 4*a10 + 4*a11 + 2*a13 + 3*a14) % 7,
     (3*a3 + a4 + 3*a5 + 4*a6 + a7 + a8 + 5*a9 + 2*a10 + a11 + a12 + 6*a13 + 4*a14) % 7,
     (5*a3 + 4*a4 + 2*a5 + 3*a6 + 4*a7 + 6*a8 + 6*a9 + 4*a10 + a11 + a12 + 2*a13) % 7,
     (3*a3 + 5*a4 + a5 + 2*a6 + 5*a7 + 4*a9 + 5*a10 + 6*a11 + a12 + 5*a13 + 5*a14) % 7,
     (5*a3 + 3*a4 + 4*a5 + 4*a6 + 3*a7 + a8 + 5*a10 + 6*a11 + 6*a12 + 4*a13 + 3*a14) % 7,
     (4*a3 + 4*a4 + 3*a5 + 5*a6 + 5*a7 + 6*a8 + 3*a9 + 5*a10 + 4*a12 + 2*a14) % 7,
     (a2 + 2*a3 + 3*a5 + 2*a6 + 5*a7 + 5*a8 + 2*a9 + 3*a10 + 4*a13 + 2*a14) % 7⟩

private def frobN : ℕ → V15 → V15
  | 0, u => u
  | n + 1, u => frobN n (frob u)

private def fpoly (a t : V15) : V15 :=
  let at_ := mul a t
  mul at_ (add (mul a a) (add at_ (mul t t)))

private def normEq : V15 → V15 → Bool
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩,
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ =>
    (a0 % 7 == b0 % 7) && (a1 % 7 == b1 % 7) && (a2 % 7 == b2 % 7) &&
    (a3 % 7 == b3 % 7) && (a4 % 7 == b4 % 7) && (a5 % 7 == b5 % 7) &&
    (a6 % 7 == b6 % 7) && (a7 % 7 == b7 % 7) && (a8 % 7 == b8 % 7) &&
    (a9 % 7 == b9 % 7) && (a10 % 7 == b10 % 7) && (a11 % 7 == b11 % 7) &&
    (a12 % 7 == b12 % 7) && (a13 % 7 == b13 % 7) && (a14 % 7 == b14 % 7)

private def notInOrbit (a : V15) : ℕ → V15 → Bool
  | 0, _ => true
  | n + 1, u => !normEq a u && notInOrbit a n (frob u)

private def notInOrbit2 (a b : V15) : ℕ → V15 → Bool
  | 0, _ => true
  | n + 1, u => !normEq a u && !normEq b u && notInOrbit2 a b n (frob u)

private noncomputable def toPoly (v : V15) : Polynomial (ZMod 7) :=
  C (v.c0 : ZMod 7) + C (v.c1 : ZMod 7) * X + C (v.c2 : ZMod 7) * X ^ 2 +
  C (v.c3 : ZMod 7) * X ^ 3 + C (v.c4 : ZMod 7) * X ^ 4 + C (v.c5 : ZMod 7) * X ^ 5 +
  C (v.c6 : ZMod 7) * X ^ 6 + C (v.c7 : ZMod 7) * X ^ 7 + C (v.c8 : ZMod 7) * X ^ 8 +
  C (v.c9 : ZMod 7) * X ^ 9 + C (v.c10 : ZMod 7) * X ^ 10 + C (v.c11 : ZMod 7) * X ^ 11 +
  C (v.c12 : ZMod 7) * X ^ 12 + C (v.c13 : ZMod 7) * X ^ 13 + C (v.c14 : ZMod 7) * X ^ 14

private noncomputable def toR (v : V15) : AdjoinRoot certF :=
  AdjoinRoot.mk certF v.toPoly

private noncomputable abbrev ξ : AdjoinRoot certF := AdjoinRoot.root certF

private theorem toR_def (v : V15) :
    v.toR = (v.c0 : AdjoinRoot certF) + (v.c1 : AdjoinRoot certF) * ξ +
      (v.c2 : AdjoinRoot certF) * ξ ^ 2 + (v.c3 : AdjoinRoot certF) * ξ ^ 3 +
      (v.c4 : AdjoinRoot certF) * ξ ^ 4 + (v.c5 : AdjoinRoot certF) * ξ ^ 5 +
      (v.c6 : AdjoinRoot certF) * ξ ^ 6 + (v.c7 : AdjoinRoot certF) * ξ ^ 7 +
      (v.c8 : AdjoinRoot certF) * ξ ^ 8 + (v.c9 : AdjoinRoot certF) * ξ ^ 9 +
      (v.c10 : AdjoinRoot certF) * ξ ^ 10 + (v.c11 : AdjoinRoot certF) * ξ ^ 11 +
      (v.c12 : AdjoinRoot certF) * ξ ^ 12 + (v.c13 : AdjoinRoot certF) * ξ ^ 13 +
      (v.c14 : AdjoinRoot certF) * ξ ^ 14 := by
  simp only [toR, toPoly, ξ, AdjoinRoot.mk_X, map_add, map_mul, map_pow, map_natCast]

private theorem ξ_pow_15 :
    ξ ^ 15 = 6 + ξ + 2 * ξ ^ 2 + ξ ^ 5 + 4 * ξ ^ 6 + 3 * ξ ^ 7 + 3 * ξ ^ 8 +
      5 * ξ ^ 9 + 2 * ξ ^ 10 + 2 * ξ ^ 12 + 6 * ξ ^ 13 + 6 * ξ ^ 14 := by
  have h0 : eval₂ (AdjoinRoot.of certF) ξ
      (1 + C 6 * X + C 5 * X ^ 2 + C 6 * X ^ 5 + C 3 * X ^ 6 + C 4 * X ^ 7 +
        C 4 * X ^ 8 + C 2 * X ^ 9 + C 5 * X ^ 10 + C 5 * X ^ 12 +
        X ^ 13 + X ^ 14 + X ^ 15) = 0 := AdjoinRoot.eval₂_root certF
  have h7 : (7 : AdjoinRoot certF) = 0 := by
    have : CharP (AdjoinRoot certF) 7 := adjoinRoot_certF_charP
    exact_mod_cast CharP.cast_eq_zero (AdjoinRoot certF) 7
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, eval₂_one] at h0
  simp only [map_ofNat] at h0
  linear_combination h0 -
    (1 + ξ + ξ ^ 2 + ξ ^ 5 + ξ ^ 6 + ξ ^ 7 + ξ ^ 8 + ξ ^ 9 + ξ ^ 10 + ξ ^ 12 + ξ ^ 13 + ξ ^ 14) * h7

private theorem natCast_mod_eq (n : ℕ) :
    ((n % 7 : ℕ) : AdjoinRoot certF) = (n : AdjoinRoot certF) := by
  have h := congrArg (AdjoinRoot.of certF) (ZMod.natCast_mod n 7)
  simpa only [map_natCast] using h

private theorem toR_const (c : ℕ) : (const c).toR = (c : AdjoinRoot certF) := by
  simp only [toR_def, const, natCast_mod_eq, Nat.cast_zero, zero_mul, add_zero]

private theorem toR_add (u v : V15) : (add u v).toR = u.toR + v.toR := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩
  rcases v with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩
  simp only [toR_def, add, natCast_mod_eq, Nat.cast_add]; ring

private theorem toR_scale (c : ℕ) (v : V15) : (scale c v).toR = (c : AdjoinRoot certF) * v.toR := by
  rcases v with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩
  simp only [toR_def, scale, natCast_mod_eq, Nat.cast_mul]; ring

private theorem toR_step (c : ℕ) (u v : V15) :
    (step c u v).toR = ξ * u.toR + (c : AdjoinRoot certF) * v.toR := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩
  rcases v with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩
  simp only [toR_def, step, natCast_mod_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination -(u14 : AdjoinRoot certF) * ξ_pow_15

private theorem toR_mul (u v : V15) : (mul u v).toR = u.toR * v.toR := by
  simp only [mul, toR_step, toR_scale]
  rw [toR_def u]; ring

private theorem toR_eq_of_normEq_true {u v : V15} (h : normEq u v = true) :
    u.toR = v.toR := by
  have cEq : ∀ a b : ℕ, (a % 7 == b % 7) = true → (a : AdjoinRoot certF) = (b : AdjoinRoot certF) := by
    intro a b hab
    rw [← natCast_mod_eq a, ← natCast_mod_eq b, beq_iff_eq.mp hab]
  simp only [normEq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  simp only [toR_def, cEq _ _ h0, cEq _ _ h1, cEq _ _ h2, cEq _ _ h3, cEq _ _ h4, cEq _ _ h5,
    cEq _ _ h6, cEq _ _ h7, cEq _ _ h8, cEq _ _ h9, cEq _ _ h10, cEq _ _ h11, cEq _ _ h12,
    cEq _ _ h13, cEq _ _ h14]

private theorem toPoly_degree_lt (v : V15) : v.toPoly.degree < 15 := by
  have hle : v.toPoly.degree ≤ 14 := by rw [toPoly]; compute_degree!
  exact lt_of_le_of_lt hle (by decide)

private theorem toR_ne_of_normEq_false {u v : V15} (h : normEq u v = false) :
    u.toR ≠ v.toR := by
  intro heq
  have hdvd : certF ∣ u.toPoly - v.toPoly :=
    AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, sub_eq_zero]; exact heq)
  have hdeg : (u.toPoly - v.toPoly).degree < certF.degree := by
    rw [certF_degree]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt u.toPoly_degree_lt v.toPoly_degree_lt)
  have hpeq : u.toPoly = v.toPoly := sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd hdeg)
  have hcoeff : ∀ i : ℕ, u.toPoly.coeff i = v.toPoly.coeff i := fun i => congrArg (·.coeff i) hpeq
  have cEq : ∀ a b : ℕ, (a : ZMod 7) = (b : ZMod 7) → (a % 7 == b % 7) = true := fun a b hab =>
    beq_iff_eq.mpr ((ZMod.natCast_eq_natCast_iff' a b 7).mp hab)
  have h0  := cEq _ _ (by simpa [toPoly] using hcoeff 0)
  have h1  := cEq _ _ (by simpa [toPoly] using hcoeff 1)
  have h2  := cEq _ _ (by simpa [toPoly] using hcoeff 2)
  have h3  := cEq _ _ (by simpa [toPoly] using hcoeff 3)
  have h4  := cEq _ _ (by simpa [toPoly] using hcoeff 4)
  have h5  := cEq _ _ (by simpa [toPoly] using hcoeff 5)
  have h6  := cEq _ _ (by simpa [toPoly] using hcoeff 6)
  have h7  := cEq _ _ (by simpa [toPoly] using hcoeff 7)
  have h8  := cEq _ _ (by simpa [toPoly] using hcoeff 8)
  have h9  := cEq _ _ (by simpa [toPoly] using hcoeff 9)
  have h10 := cEq _ _ (by simpa [toPoly] using hcoeff 10)
  have h11 := cEq _ _ (by simpa [toPoly] using hcoeff 11)
  have h12 := cEq _ _ (by simpa [toPoly] using hcoeff 12)
  have h13 := cEq _ _ (by simpa [toPoly] using hcoeff 13)
  have h14 := cEq _ _ (by simpa [toPoly] using hcoeff 14)
  simp only [normEq, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    Bool.and_self] at h
  exact Bool.noConfusion h

private theorem hF1 : F1.toR = ξ ^ 7 := by simp [toR_def, F1]
private theorem hF2 : F2.toR = (ξ ^ 7) ^ 2 := by simp [toR_def, F2]; ring

private theorem hF_step {A B : V15} {k : ℕ} (hA : A.toR = (ξ ^ 7) ^ k)
    (hchk : normEq (mul F1 A) B = true) : B.toR = (ξ ^ 7) ^ (k + 1) := by
  have h := toR_eq_of_normEq_true hchk
  rw [toR_mul, hF1, hA] at h
  exact h.symm.trans (pow_succ' (ξ ^ 7) k).symm

private theorem hF3  : F3.toR  = (ξ ^ 7) ^ 3  := hF_step hF2  rfl
private theorem hF4  : F4.toR  = (ξ ^ 7) ^ 4  := hF_step hF3  rfl
private theorem hF5  : F5.toR  = (ξ ^ 7) ^ 5  := hF_step hF4  rfl
private theorem hF6  : F6.toR  = (ξ ^ 7) ^ 6  := hF_step hF5  rfl
private theorem hF7  : F7.toR  = (ξ ^ 7) ^ 7  := hF_step hF6  rfl
private theorem hF8  : F8.toR  = (ξ ^ 7) ^ 8  := hF_step hF7  rfl
private theorem hF9  : F9.toR  = (ξ ^ 7) ^ 9  := hF_step hF8  rfl
private theorem hF10 : F10.toR = (ξ ^ 7) ^ 10 := hF_step hF9  rfl
private theorem hF11 : F11.toR = (ξ ^ 7) ^ 11 := hF_step hF10 rfl
private theorem hF12 : F12.toR = (ξ ^ 7) ^ 12 := hF_step hF11 rfl
private theorem hF13 : F13.toR = (ξ ^ 7) ^ 13 := hF_step hF12 rfl
private theorem hF14 : F14.toR = (ξ ^ 7) ^ 14 := hF_step hF13 rfl

private theorem toR_frob (u : V15) : (frob u).toR = u.toR ^ 7 := by
  have : CharP (AdjoinRoot certF) 7 := adjoinRoot_certF_charP
  let φ := frobenius (AdjoinRoot certF) 7
  have hpow : u.toR ^ 7 = (u.c0 : AdjoinRoot certF) + (u.c1 : AdjoinRoot certF) * ξ ^ 7 +
      (u.c2 : AdjoinRoot certF) * (ξ ^ 7) ^ 2 + (u.c3 : AdjoinRoot certF) * (ξ ^ 7) ^ 3 +
      (u.c4 : AdjoinRoot certF) * (ξ ^ 7) ^ 4 + (u.c5 : AdjoinRoot certF) * (ξ ^ 7) ^ 5 +
      (u.c6 : AdjoinRoot certF) * (ξ ^ 7) ^ 6 + (u.c7 : AdjoinRoot certF) * (ξ ^ 7) ^ 7 +
      (u.c8 : AdjoinRoot certF) * (ξ ^ 7) ^ 8 + (u.c9 : AdjoinRoot certF) * (ξ ^ 7) ^ 9 +
      (u.c10 : AdjoinRoot certF) * (ξ ^ 7) ^ 10 + (u.c11 : AdjoinRoot certF) * (ξ ^ 7) ^ 11 +
      (u.c12 : AdjoinRoot certF) * (ξ ^ 7) ^ 12 + (u.c13 : AdjoinRoot certF) * (ξ ^ 7) ^ 13 +
      (u.c14 : AdjoinRoot certF) * (ξ ^ 7) ^ 14 := by
    rw [toR_def u]
    change φ _ = _
    simp only [map_add, map_mul, map_pow, map_natCast, φ, frobenius_def]
  rw [hpow, ← hF14, ← hF13, ← hF12, ← hF11, ← hF10, ← hF9, ← hF8, ← hF7, ← hF6, ← hF5,
      ← hF4, ← hF3, ← hF2, ← hF1]
  clear hpow φ
  rcases u with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
  simp only [toR_def, frob, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14,
    natCast_mod_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem toR_frobN (n : ℕ) (u : V15) : (frobN n u).toR = u.toR ^ (7 ^ n) := by
  induction n generalizing u with
  | zero => simp [frobN]
  | succ n ih =>
    rw [frobN, ih, toR_frob, ← pow_mul, ← pow_succ']

private theorem toR_fpoly (a t : V15) : (fpoly a t).toR = Fpoly a.toR t.toR := by
  simp only [fpoly, toR_mul, toR_add, Fpoly]; ring

private theorem toR_ne_of_notInOrbit {a : V15} {n : ℕ} {u : V15}
    (h : notInOrbit a n u = true) : ∀ j < n, a.toR ≠ u.toR ^ (7 ^ j) := by
  induction n generalizing u with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [notInOrbit, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro j hj
    cases j with
    | zero => simpa using toR_ne_of_normEq_false h.1
    | succ j =>
      have h' := ih h.2 j (by omega)
      rw [toR_frob, ← pow_mul, ← pow_succ'] at h'
      exact h'

private theorem toR_ne_of_notInOrbit2 {a b : V15} {n : ℕ} {u : V15}
    (h : notInOrbit2 a b n u = true) :
    ∀ j < n, a.toR ≠ u.toR ^ (7 ^ j) ∧ b.toR ≠ u.toR ^ (7 ^ j) := by
  induction n generalizing u with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [notInOrbit2, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro j hj
    cases j with
    | zero =>
      exact ⟨by simpa using toR_ne_of_normEq_false h.1.1,
             by simpa using toR_ne_of_normEq_false h.1.2⟩
    | succ j =>
      have h' := ih h.2 j (by omega)
      rw [toR_frob, ← pow_mul, ← pow_succ'] at h'
      exact h'

/- Exact certificate vectors from `sixteen.tex` lines 318–323. -/
private def vx  : V15 := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def vy  : V15 := ⟨1, 1, 4, 4, 1, 1, 3, 1, 2, 6, 3, 6, 2, 1, 1⟩
private def vz  : V15 := ⟨2, 1, 0, 2, 2, 3, 5, 3, 5, 2, 4, 0, 6, 6, 4⟩
private def vt1 : V15 := ⟨3, 1, 2, 3, 4, 3, 2, 0, 1, 3, 1, 4, 5, 4, 2⟩
private def vt2 : V15 := ⟨6, 5, 5, 6, 2, 2, 6, 4, 0, 0, 2, 4, 4, 1, 4⟩
private def vt3 : V15 := ⟨0, 5, 5, 3, 6, 2, 1, 3, 6, 5, 1, 6, 0, 3, 5⟩

private theorem vx_toR : vx.toR = AdjoinRoot.root certF := by
  simp [toR_def, vx, ξ]

private theorem check_x_frob15 : normEq (frobN 15 vx) vx = true := rfl
private theorem check_x_frob3  : normEq (frobN 3 vx) vx = false := rfl
private theorem check_x_frob5  : normEq (frobN 5 vx) vx = false := rfl

private theorem check_eq_y1 :
    normEq (add vy (scale 4 vt1)) (add (mul vx vt1) (const 1)) = true := rfl
private theorem check_eq_y2 :
    normEq (add vy (scale 6 vt2)) (add (mul vx vt2) (const 6)) = true := rfl
private theorem check_eq_y3 :
    normEq (add vy (scale 5 vt3)) (add (mul vx vt3) (const 6)) = true := rfl

private theorem check_eq_z1 :
    normEq (add vz (fpoly (const 4) vt1)) (add (fpoly vx vt1) (const 1)) = true := rfl
private theorem check_eq_z2 :
    normEq (add vz (fpoly (const 6) vt2)) (add (fpoly vx vt2) (const 3)) = true := rfl
private theorem check_eq_z3 :
    normEq (add vz (fpoly (const 5) vt3)) (add (fpoly vx vt3) (const 6)) = true := rfl

private theorem check_t1_frob3 : normEq (frobN 3 vt1) vt1 = false := rfl
private theorem check_t1_frob5 : normEq (frobN 5 vt1) vt1 = false := rfl
private theorem check_t2_frob3 : normEq (frobN 3 vt2) vt2 = false := rfl
private theorem check_t2_frob5 : normEq (frobN 5 vt2) vt2 = false := rfl
private theorem check_t3_frob3 : normEq (frobN 3 vt3) vt3 = false := rfl
private theorem check_t3_frob5 : normEq (frobN 5 vt3) vt3 = false := rfl

private theorem check_t1_orbit_t2  : notInOrbit vt1 15 vt2 = true := rfl
private theorem check_t12_orbit_t3 : notInOrbit2 vt1 vt2 15 vt3 = true := rfl

private theorem check_x_ne_const4 : normEq (const 4) vx = false := rfl
private theorem check_x_ne_const6 : normEq (const 6) vx = false := rfl
private theorem check_x_ne_const5 : normEq (const 5) vx = false := rfl

end V15

private theorem certF_dvd_X_pow_sub_X_15 : certF ∣ X ^ (7 ^ 15) - X := by
  have h := V15.toR_eq_of_normEq_true V15.check_x_frob15
  rw [V15.toR_frobN, V15.vx_toR] at h
  apply AdjoinRoot.mk_eq_zero.mp
  simp only [map_sub, map_pow, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr h

private theorem certF_not_dvd_X_pow_sub_X {n : ℕ}
    (h : V15.normEq (V15.frobN n V15.vx) V15.vx = false) :
    ¬ certF ∣ X ^ (7 ^ n) - X := by
  intro hdvd
  have h0 := AdjoinRoot.mk_eq_zero.mpr hdvd
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] at h0
  have hne := V15.toR_ne_of_normEq_false h
  rw [V15.toR_frobN, V15.vx_toR] at hne
  exact hne h0

private theorem adjoinRoot_pow_card_eq_self (g : Polynomial (ZMod 7)) (hg : Irreducible g) :
    g ∣ X ^ (7 ^ g.natDegree) - X := by
  have : Fact (Irreducible g) := ⟨hg⟩
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  have : Module.Finite (ZMod 7) (AdjoinRoot g) := pb.finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 7)
  let _ : Fintype (AdjoinRoot g) := Fintype.ofFinite (AdjoinRoot g)
  have hcard : Fintype.card (AdjoinRoot g) = 7 ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card, pb.finrank,
      AdjoinRoot.powerBasis_dim hg.ne_zero]
  have hr : (AdjoinRoot.root g) ^ (7 ^ g.natDegree) = AdjoinRoot.root g := by
    rw [← hcard]
    exact FiniteField.pow_card (AdjoinRoot.root g)
  apply AdjoinRoot.mk_eq_zero.mp
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
  exact hr

private theorem zmod7_pow_seven_pow (c : ZMod 7) : ∀ n : ℕ, c ^ (7 ^ n) = c
  | 0 => by simp
  | n + 1 => by
    have hc7 : ∀ a : ZMod 7, a ^ 7 = a := by decide
    rw [pow_succ, pow_mul, zmod7_pow_seven_pow c n, hc7]

private theorem adjoinRoot_pow_eq_self_of_root_fixed {g : Polynomial (ZMod 7)}
    (hg : Irreducible g) (n : ℕ)
    (hr : (AdjoinRoot.root g) ^ (7 ^ n) = AdjoinRoot.root g) (u : AdjoinRoot g) :
    u ^ (7 ^ n) = u := by
  have : Fact (Irreducible g) := ⟨hg⟩
  have : CharP (AdjoinRoot g) 7 :=
    charP_of_injective_ringHom (AdjoinRoot.of g).injective 7
  induction u using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add]
      rw [add_pow_char_pow _ _ 7, ihp, ihq]
    | monomial m c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        mul_pow, ← pow_mul, mul_comm m (7 ^ n), pow_mul, hr, ← map_pow, zmod7_pow_seven_pow]

private theorem nat_sub_one_dvd_pow_sub_one (q : ℕ) (hq : 1 ≤ q) : ∀ h : ℕ, q - 1 ∣ q ^ h - 1
  | 0 => by simp
  | h + 1 => by
    have hqh : 1 ≤ q ^ h := Nat.one_le_pow h q hq
    have hle : q ≤ q * q ^ h := Nat.le_mul_of_pos_right q hqh
    have h1 : q ^ (h + 1) - 1 = q * (q ^ h - 1) + (q - 1) := by
      rw [pow_succ', Nat.mul_sub, mul_one]; omega
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_right (nat_sub_one_dvd_pow_sub_one q hq h) q) dvd_rfl

private theorem dvd_of_pow_sub_one_dvd {b d n : ℕ} (hb : 2 ≤ b) (hd : 0 < d)
    (h : b ^ d - 1 ∣ b ^ n - 1) : d ∣ n := by
  apply Nat.dvd_of_mod_eq_zero
  set r := n % d
  set q := n / d
  have h1b : 1 ≤ b := by omega
  have hbr : 1 ≤ b ^ r := Nat.one_le_pow r b h1b
  have hbdq : 1 ≤ b ^ (d * q) := Nat.one_le_pow (d * q) b h1b
  have hle : b ^ r ≤ b ^ r * b ^ (d * q) := Nat.le_mul_of_pos_right (b ^ r) hbdq
  have hsplit : b ^ n - 1 = b ^ r * (b ^ (d * q) - 1) + (b ^ r - 1) := by
    have hn : n = r + d * q := by rw [add_comm]; exact (Nat.div_add_mod n d).symm
    rw [hn, pow_add, Nat.mul_sub, mul_one]; omega
  have hd1 : b ^ d - 1 ∣ b ^ (d * q) - 1 := by
    rw [pow_mul]
    exact nat_sub_one_dvd_pow_sub_one (b ^ d) (Nat.one_le_pow d b h1b) q
  have hdr : b ^ d - 1 ∣ b ^ r - 1 := by
    rw [hsplit] at h
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hd1 (b ^ r))).mp h
  have hlt : b ^ r - 1 < b ^ d - 1 := by
    have hp : b ^ r < b ^ d := Nat.pow_lt_pow_right hb (Nat.mod_lt n hd)
    omega
  have hr0 : b ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdr hlt
  have hbr1 : b ^ r ≤ 1 := by omega
  by_contra hne
  have : b ≤ b ^ r := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ r := Nat.pow_le_pow_right h1b (by omega)
  omega

private theorem factor_natDegree_dvd_15 {g : Polynomial (ZMod 7)}
    (hg : Irreducible g) (hdvd : g ∣ certF) :
    g.natDegree = 3 ∨ g.natDegree = 5 ∨ g.natDegree = 15 := by
  have : Fact (Irreducible g) := ⟨hg⟩
  have hle : g.natDegree ≤ 15 := by
    rw [← certF_natDegree]
    exact natDegree_le_of_dvd hdvd certF_monic.ne_zero
  have hpos : 0 < g.natDegree := hg.natDegree_pos
  have hne1 : g.natDegree ≠ 1 := by
    intro h1
    rcases exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hg.ne_zero, h1]; rfl) with ⟨a, ha⟩
    exact certF_eval_ne_zero a (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd ha)
  have hr : (AdjoinRoot.root g) ^ (7 ^ 15) = AdjoinRoot.root g := by
    have h0 := AdjoinRoot.mk_eq_zero.mpr (hdvd.trans certF_dvd_X_pow_sub_X_15)
    rw [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] at h0
    exact h0
  have hall : ∀ u : AdjoinRoot g, u ^ (7 ^ 15) = u :=
    adjoinRoot_pow_eq_self_of_root_fixed hg 15 hr
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  have : Module.Finite (ZMod 7) (AdjoinRoot g) := pb.finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 7)
  let _ : Fintype (AdjoinRoot g) := Fintype.ofFinite (AdjoinRoot g)
  have hcard : Fintype.card (AdjoinRoot g) = 7 ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card, pb.finrank,
      AdjoinRoot.powerBasis_dim hg.ne_zero]
  rcases IsCyclic.exists_generator (α := (AdjoinRoot g)ˣ) with ⟨ζ, hζ⟩
  have hord : orderOf ζ = 7 ^ g.natDegree - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  have hζpow : ζ ^ (7 ^ 15 - 1) = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ (Units.ne_zero ζ)
    rw [← pow_succ, one_mul, Nat.sub_add_cancel (Nat.one_le_pow 15 7 (by decide))]
    exact hall (ζ : AdjoinRoot g)
  have hdvd_nat : 7 ^ g.natDegree - 1 ∣ 7 ^ 15 - 1 :=
    hord ▸ orderOf_dvd_of_pow_eq_one hζpow
  have hd15 : g.natDegree ∣ 15 := dvd_of_pow_sub_one_dvd (by decide) hpos hdvd_nat
  have hle15 := hle
  set d := g.natDegree
  interval_cases d <;> omega

private theorem separable_X_pow_sub_X (N : ℕ) (hN : (N : ZMod 7) = 0) :
    Separable ((X : Polynomial (ZMod 7)) ^ N - X) := by
  refine ⟨0, -1, ?_⟩
  have hderiv : derivative ((X : Polynomial (ZMod 7)) ^ N - X) = -1 := by
    simp only [derivative_sub, derivative_pow, derivative_X, mul_one, hN, C_0, zero_mul, zero_sub]
  rw [hderiv, zero_mul, zero_add, neg_mul_neg, one_mul]

private theorem certF_squarefree : Squarefree certF := by
  have h7 : ((7 ^ 15 : ℕ) : ZMod 7) = 0 := by
    rw [Nat.cast_pow, show ((7 : ℕ) : ZMod 7) = 0 from rfl, zero_pow (by decide)]
  exact ((separable_X_pow_sub_X (7 ^ 15) h7).of_dvd certF_dvd_X_pow_sub_X_15).squarefree

private theorem irred_isCoprime_of_not_dvd {g q : Polynomial (ZMod 7)}
    (hg : Irreducible g) (h : ¬ g ∣ q) : IsCoprime g q := by
  set d := EuclideanDomain.gcd g q
  have hdg : d ∣ g := EuclideanDomain.gcd_dvd_left g q
  have hdq : d ∣ q := EuclideanDomain.gcd_dvd_right g q
  rcases hdg with ⟨r, hr⟩
  have hdu : IsUnit d := by
    rcases hg.isUnit_or_isUnit hr with hu | hru
    · exact hu
    · have hgd : g ∣ d := ⟨(hru.unit⁻¹ : (Polynomial (ZMod 7))ˣ), by
        rw [hr, mul_assoc, hru.mul_val_inv, mul_one]⟩
      exact absurd (dvd_trans hgd hdq) h
  rcases hdu with ⟨u, hu⟩
  refine ⟨(u⁻¹ : (Polynomial (ZMod 7))ˣ) * EuclideanDomain.gcdA g q,
          (u⁻¹ : (Polynomial (ZMod 7))ˣ) * EuclideanDomain.gcdB g q, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab g q
  change (u : Polynomial (ZMod 7)) = d at hu
  calc ((u⁻¹ : (Polynomial (ZMod 7))ˣ) * EuclideanDomain.gcdA g q) * g +
       ((u⁻¹ : (Polynomial (ZMod 7))ˣ) * EuclideanDomain.gcdB g q) * q
      = (u⁻¹ : (Polynomial (ZMod 7))ˣ) * (g * EuclideanDomain.gcdA g q + q * EuclideanDomain.gcdB g q) := by ring
    _ = (u⁻¹ : (Polynomial (ZMod 7))ˣ) * (u : Polynomial (ZMod 7)) := by rw [← hbez, hu]
    _ = 1 := Units.inv_mul u

/-- The certificate polynomial `certF` is irreducible over `𝔽₇`. -/
theorem certF_irreducible : Irreducible certF := by
  by_cases hex : ∃ g : Polynomial (ZMod 7), Irreducible g ∧ g ∣ certF ∧ g.natDegree = 15
  · rcases hex with ⟨g, hg, ⟨q, hq⟩, hg15⟩
    have hq0 : q ≠ 0 := fun h => certF_monic.ne_zero (by simp [hq, h])
    have hqdeg : q.natDegree = 0 := by
      have h15 := certF_natDegree
      rw [hq, natDegree_mul hg.ne_zero hq0, hg15] at h15
      omega
    have hqu : IsUnit q := isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0, hqdeg]; rfl)
    rw [hq]
    exact Associated.irreducible ⟨hqu.unit, by simp⟩ hg
  · have hdecomp : ∀ n : ℕ, ∀ p : Polynomial (ZMod 7),
        p.natDegree ≤ n → p ∣ certF →
        ∃ a b : ℕ, ∃ p3 p5 : Polynomial (ZMod 7),
          p = p3 * p5 ∧ p3.natDegree = 3 * a ∧ p5.natDegree = 5 * b ∧
          p3 ∣ X ^ (7 ^ 3) - X ∧ p5 ∣ X ^ (7 ^ 5) - X := by
      intro n
      induction n with
      | zero =>
        intro p hpn hpdvd
        have hp0 : p ≠ 0 := ne_zero_of_dvd_ne_zero certF_monic.ne_zero hpdvd
        have hpu : IsUnit p := isUnit_iff_degree_eq_zero.mpr
          (by rw [degree_eq_natDegree hp0, Nat.eq_zero_of_le_zero hpn]; rfl)
        exact ⟨0, 0, p, 1, (mul_one p).symm, by omega, by simp, hpu.dvd, one_dvd _⟩
      | succ n ih =>
        intro p hpn hpdvd
        have hp0 : p ≠ 0 := ne_zero_of_dvd_ne_zero certF_monic.ne_zero hpdvd
        by_cases hpu : IsUnit p
        · exact ⟨0, 0, p, 1, (mul_one p).symm, by simp [natDegree_eq_zero_of_isUnit hpu], by simp,
            hpu.dvd, one_dvd _⟩
        · rcases WfDvdMonoid.exists_irreducible_factor hpu hp0 with ⟨g, hg, q, rfl⟩
          have hgdvd : g ∣ certF := dvd_trans ⟨q, rfl⟩ hpdvd
          have hq0 : q ≠ 0 := right_ne_zero_of_mul hp0
          have hgdeg := factor_natDegree_dvd_15 hg hgdvd
          have hlt : q.natDegree ≤ n := by
            rw [natDegree_mul hg.ne_zero hq0] at hpn
            have := hg.natDegree_pos
            omega
          have hnot : ¬ g ∣ q := by
            intro hgq
            rcases hgq with ⟨r, rfl⟩
            exact hg.not_isUnit (certF_squarefree g (dvd_trans ⟨r, by ring⟩ hpdvd))
          rcases ih q hlt (dvd_trans ⟨g, mul_comm g q⟩ hpdvd) with
            ⟨a, b, q3, q5, hqeq, h3d, h5d, h3dvd, h5dvd⟩
          rcases hgdeg with h3 | h5 | h15
          · have hcop : IsCoprime g q3 :=
              irred_isCoprime_of_not_dvd hg (fun h => hnot (hqeq ▸ dvd_mul_of_dvd_left h q5))
            have hgd : g ∣ X ^ (7 ^ 3) - X := h3 ▸ adjoinRoot_pow_card_eq_self g hg
            refine ⟨a + 1, b, g * q3, q5, by rw [hqeq, mul_assoc], ?_, h5d,
              hcop.mul_dvd hgd h3dvd, h5dvd⟩
            rw [natDegree_mul hg.ne_zero (left_ne_zero_of_mul (hqeq ▸ hq0)), h3, h3d]; ring
          · have hcop : IsCoprime g q5 :=
              irred_isCoprime_of_not_dvd hg (fun h => hnot (hqeq ▸ dvd_mul_of_dvd_right h q3))
            have hgd : g ∣ X ^ (7 ^ 5) - X := h5 ▸ adjoinRoot_pow_card_eq_self g hg
            refine ⟨a, b + 1, q3, g * q5, by rw [hqeq]; ring, h3d, ?_,
              h3dvd, hcop.mul_dvd hgd h5dvd⟩
            rw [natDegree_mul hg.ne_zero (right_ne_zero_of_mul (hqeq ▸ hq0)), h5, h5d]; ring
          · exact absurd ⟨g, hg, hgdvd, h15⟩ hex
    rcases hdecomp 15 certF (le_of_eq certF_natDegree) dvd_rfl with
      ⟨a, b, p3, p5, hpeq, h3d, h5d, h3dvd, h5dvd⟩
    have hp30 : p3 ≠ 0 := left_ne_zero_of_mul (hpeq ▸ certF_monic.ne_zero)
    have hp50 : p5 ≠ 0 := right_ne_zero_of_mul (hpeq ▸ certF_monic.ne_zero)
    have hsum : 15 = 3 * a + 5 * b := by
      have := certF_natDegree
      rw [hpeq, natDegree_mul hp30 hp50, h3d, h5d] at this
      omega
    have hab : b = 0 ∨ a = 0 := by omega
    rcases hab with rfl | rfl
    · have hu5 : IsUnit p5 := isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hp50, h5d]; rfl)
      exact absurd (hpeq ▸ hu5.mul_right_dvd.mpr h3dvd) (certF_not_dvd_X_pow_sub_X V15.check_x_frob3)
    · have hu3 : IsUnit p3 := isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hp30, h3d]; rfl)
      exact absurd (hpeq ▸ hu3.mul_left_dvd.mpr h5dvd) (certF_not_dvd_X_pow_sub_X V15.check_x_frob5)

private theorem iterate_fixed_gcd {α : Type*} (f : α → α) (u : α) :
    ∀ a b : ℕ, f^[a] u = u → f^[b] u = u → f^[Nat.gcd a b] u = u := by
  intro a b ha hb
  induction a, b using Nat.gcd.induction generalizing u with
  | H0 b => simpa using hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    apply ih u _ ha
    have hmod : f^[a * (b / a) + b % a] u = u := by rwa [Nat.div_add_mod]
    have hmul : ∀ m : ℕ, f^[a * m] u = u := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihm, ha]
    rwa [add_comm, Function.iterate_add_apply, hmul (b / a)] at hmod

private theorem orbit15_ne_of_frob3_frob5 {K : Type*} [Field K] [CharP K 7]
    (h15 : ∀ u : K, u ^ (7 ^ 15) = u) {u : K}
    (h3 : u ^ (7 ^ 3) ≠ u) (h5 : u ^ (7 ^ 5) ≠ u)
    {j₁ j₂ : Fin 15} (h : u ^ (7 ^ j₁.val) = u ^ (7 ^ j₂.val)) : j₁ = j₂ := by
  let φ := frobenius K 7
  have hφ_iter : ∀ n : ℕ, ∀ w : K, φ^[n] w = w ^ (7 ^ n) := by
    intro n w
    induction n generalizing w with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih]
      change (w ^ 7) ^ (7 ^ n) = _
      rw [← pow_mul, ← pow_succ']
  have hshift : ∀ a b : ℕ, a < b → b < 15 → φ^[a] u = φ^[b] u → False := by
    intro a b hab hb15 heq
    have hd : φ^[b - a] u = u := by
      apply φ.injective.iterate a
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le, heq]
    have h15u : φ^[15] u = u := by rw [hφ_iter]; exact h15 u
    have hgcd := iterate_fixed_gcd φ u (b - a) 15 hd h15u
    have hdiv : Nat.gcd (b - a) 15 ∣ 15 := Nat.gcd_dvd_right _ _
    have hgle : Nat.gcd (b - a) 15 ≤ b - a := Nat.gcd_le_left 15 (by omega)
    have hg35 : Nat.gcd (b - a) 15 ∣ 3 ∨ Nat.gcd (b - a) 15 ∣ 5 := by
      set g := Nat.gcd (b - a) 15
      have hg14 : g ≤ 14 := by omega
      interval_cases g <;> omega
    rcases hg35 with ⟨k, hk⟩ | ⟨k, hk⟩
    · apply h3
      rw [← hφ_iter, hk]
      clear hk
      induction k with
      | zero => simp
      | succ k ihk => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihk, hgcd]
    · apply h5
      rw [← hφ_iter, hk]
      clear hk
      induction k with
      | zero => simp
      | succ k ihk => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihk, hgcd]
  rw [← hφ_iter, ← hφ_iter] at h
  rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
  · exact absurd h (hshift j₁.val j₂.val hlt j₂.isLt)
  · exact Fin.ext heq
  · exact absurd h.symm (hshift j₂.val j₁.val hgt j₁.isLt)

/-- Section 5: `incGraph (AdjoinRoot certF)` contains a copy of `K'_{3, 15}` with all 45
    subdividing vertices distinct. -/
theorem cert_copy_adjoinRoot :
    Nonempty ((SubdivK 3 15).Copy (incGraph (AdjoinRoot certF))) := by
  have : Fact (Irreducible certF) := ⟨certF_irreducible⟩
  have : CharP (AdjoinRoot certF) 7 := adjoinRoot_certF_charP
  have h15x : (AdjoinRoot.root certF) ^ (7 ^ 15) = AdjoinRoot.root certF := by
    have := V15.toR_eq_of_normEq_true V15.check_x_frob15
    rwa [V15.toR_frobN, V15.vx_toR] at this
  have h15 : ∀ u : AdjoinRoot certF, u ^ (7 ^ 15) = u :=
    adjoinRoot_pow_eq_self_of_root_fixed certF_irreducible 15 h15x
  let φ : AdjoinRoot certF →+* AdjoinRoot certF := frobenius (AdjoinRoot certF) 7
  have hφ_iter : ∀ n : ℕ, ∀ u : AdjoinRoot certF, φ^[n] u = u ^ (7 ^ n) := by
    intro n u
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih]
      change (u ^ 7) ^ (7 ^ n) = _
      rw [← pow_mul, ← pow_succ']
  let φpow : ℕ → AdjoinRoot certF →+* AdjoinRoot certF :=
    Nat.rec (RingHom.id _) (fun _ f => f.comp φ)
  have hφpow_apply : ∀ n : ℕ, ∀ u : AdjoinRoot certF, φpow n u = u ^ (7 ^ n) := by
    intro n
    induction n with
    | zero => intro u; simp [φpow]
    | succ n ih =>
      intro u
      change φpow n (φ u) = _
      rw [ih]
      change (u ^ 7) ^ (7 ^ n) = _
      rw [← pow_mul, ← pow_succ']
  let B : Fin 3 → AdjoinRoot certF × AdjoinRoot certF × AdjoinRoot certF :=
    ![(4, 1, 1), (6, 6, 3), (5, 6, 6)]
  let x : AdjoinRoot certF := V15.vx.toR
  let y : AdjoinRoot certF := V15.vy.toR
  let z : AdjoinRoot certF := V15.vz.toR
  let t : Fin 3 → AdjoinRoot certF := ![V15.vt1.toR, V15.vt2.toR, V15.vt3.toR]
  let M0 : Fin 3 → AdjoinRoot certF × AdjoinRoot certF × AdjoinRoot certF := fun i =>
    (t i, (B i).1 * t i - (B i).2.1, Fpoly (B i).1 (t i) - (B i).2.2)
  have hB_fix : ∀ n : ℕ, ∀ i : Fin 3, mapTriple (φpow n) (B i) = B i := by
    intro n i
    fin_cases i <;> simp [B, mapTriple, map_ofNat, map_one]
  have hBM : ∀ i : Fin 3, incRel (B i) (M0 i) := fun _ => ⟨by ring, by ring⟩
  have hCM : ∀ i : Fin 3, incRel (x, y, z) (M0 i) := by
    intro i
    fin_cases i
    · have hy := V15.toR_eq_of_normEq_true V15.check_eq_y1
      have hz := V15.toR_eq_of_normEq_true V15.check_eq_z1
      simp only [V15.toR_add, V15.toR_scale, V15.toR_mul, V15.toR_const, V15.toR_fpoly,
        Nat.cast_ofNat, Nat.cast_one] at hy hz
      exact ⟨by dsimp [B, M0, t, x, y]; linear_combination hy,
             by dsimp [B, M0, t, x, z]; linear_combination hz⟩
    · have hy := V15.toR_eq_of_normEq_true V15.check_eq_y2
      have hz := V15.toR_eq_of_normEq_true V15.check_eq_z2
      simp only [V15.toR_add, V15.toR_scale, V15.toR_mul, V15.toR_const, V15.toR_fpoly,
        Nat.cast_ofNat] at hy hz
      exact ⟨by dsimp [B, M0, t, x, y]; linear_combination hy,
             by dsimp [B, M0, t, x, z]; linear_combination hz⟩
    · have hy := V15.toR_eq_of_normEq_true V15.check_eq_y3
      have hz := V15.toR_eq_of_normEq_true V15.check_eq_z3
      simp only [V15.toR_add, V15.toR_scale, V15.toR_mul, V15.toR_const, V15.toR_fpoly,
        Nat.cast_ofNat] at hy hz
      exact ⟨by dsimp [B, M0, t, x, y]; linear_combination hy,
             by dsimp [B, M0, t, x, z]; linear_combination hz⟩
  have hcast_ne : ∀ a b : ℕ, a % 7 ≠ b % 7 → (a : AdjoinRoot certF) ≠ (b : AdjoinRoot certF) := by
    intro a b hab h
    exact hab ((ZMod.natCast_eq_natCast_iff' a b 7).mp
      ((AdjoinRoot.of certF).injective (by simpa [map_natCast] using h)))
  have hB_ne_x : ∀ i : Fin 3, (B i).1 ≠ x := by
    intro i
    fin_cases i
    · simpa [B, x, V15.toR_const] using V15.toR_ne_of_normEq_false V15.check_x_ne_const4
    · simpa [B, x, V15.toR_const] using V15.toR_ne_of_normEq_false V15.check_x_ne_const6
    · simpa [B, x, V15.toR_const] using V15.toR_ne_of_normEq_false V15.check_x_ne_const5
  have hdisj_orbit : ∀ u v : AdjoinRoot certF, (∀ r < 15, u ≠ v ^ (7 ^ r)) →
      ∀ j₁ j₂ : Fin 15, u ^ (7 ^ j₁.val) ≠ v ^ (7 ^ j₂.val) := by
    intro u v huv j₁ j₂ heq
    have hpow := congrArg (· ^ (7 ^ (15 - j₁.val))) heq
    simp only [← pow_mul, ← pow_add] at hpow
    rw [Nat.add_sub_cancel' j₁.isLt.le, h15 u] at hpow
    set m := j₂.val + (15 - j₁.val)
    have hmod : v ^ (7 ^ m) = v ^ (7 ^ (m % 15)) := by
      rw [← hφ_iter, ← hφ_iter]
      conv_lhs => rw [← Nat.div_add_mod m 15, add_comm, Function.iterate_add_apply]
      congr 1
      generalize m / 15 = q
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hφ_iter, h15 v]
    exact huv (m % 15) (Nat.mod_lt m (by omega)) (hpow.trans hmod)
  have ht_inj : ∀ (i₁ i₂ : Fin 3) (j₁ j₂ : Fin 15),
      t i₁ ^ (7 ^ j₁.val) = t i₂ ^ (7 ^ j₂.val) → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ i₂ j₁ j₂ heq
    fin_cases i₁ <;> fin_cases i₂
    · refine ⟨rfl, orbit15_ne_of_frob3_frob5 h15 ?_ ?_ heq⟩
      · change V15.vt1.toR ^ (7 ^ 3) ≠ V15.vt1.toR
        rw [← V15.toR_frobN]; exact V15.toR_ne_of_normEq_false V15.check_t1_frob3
      · change V15.vt1.toR ^ (7 ^ 5) ≠ V15.vt1.toR
        rw [← V15.toR_frobN]; exact V15.toR_ne_of_normEq_false V15.check_t1_frob5
    · exact absurd heq (hdisj_orbit _ _ (V15.toR_ne_of_notInOrbit V15.check_t1_orbit_t2) j₁ j₂)
    · exact absurd heq (hdisj_orbit _ _
        (fun r hr => (V15.toR_ne_of_notInOrbit2 V15.check_t12_orbit_t3 r hr).1) j₁ j₂)
    · exact absurd heq.symm (hdisj_orbit _ _ (V15.toR_ne_of_notInOrbit V15.check_t1_orbit_t2) j₂ j₁)
    · refine ⟨rfl, orbit15_ne_of_frob3_frob5 h15 ?_ ?_ heq⟩
      · change V15.vt2.toR ^ (7 ^ 3) ≠ V15.vt2.toR
        rw [← V15.toR_frobN]; exact V15.toR_ne_of_normEq_false V15.check_t2_frob3
      · change V15.vt2.toR ^ (7 ^ 5) ≠ V15.vt2.toR
        rw [← V15.toR_frobN]; exact V15.toR_ne_of_normEq_false V15.check_t2_frob5
    · exact absurd heq (hdisj_orbit _ _
        (fun r hr => (V15.toR_ne_of_notInOrbit2 V15.check_t12_orbit_t3 r hr).2) j₁ j₂)
    · exact absurd heq.symm (hdisj_orbit _ _
        (fun r hr => (V15.toR_ne_of_notInOrbit2 V15.check_t12_orbit_t3 r hr).1) j₂ j₁)
    · exact absurd heq.symm (hdisj_orbit _ _
        (fun r hr => (V15.toR_ne_of_notInOrbit2 V15.check_t12_orbit_t3 r hr).2) j₂ j₁)
    · refine ⟨rfl, orbit15_ne_of_frob3_frob5 h15 ?_ ?_ heq⟩
      · change V15.vt3.toR ^ (7 ^ 3) ≠ V15.vt3.toR
        rw [← V15.toR_frobN]; exact V15.toR_ne_of_normEq_false V15.check_t3_frob3
      · change V15.vt3.toR ^ (7 ^ 5) ≠ V15.vt3.toR
        rw [← V15.toR_frobN]; exact V15.toR_ne_of_normEq_false V15.check_t3_frob5
  refine ⟨mkCopy
    (fun
      | Sum.inl i => Sum.inl (B i)
      | Sum.inr (Sum.inl j) => Sum.inl (mapTriple (φpow j.val) (x, y, z))
      | Sum.inr (Sum.inr (i, j)) => Sum.inr (mapTriple (φpow j.val) (M0 i)))
    (by
      rintro (i | j | ⟨i, j⟩) (i' | j' | ⟨i', j'⟩) h <;> simp only [SubdivK] at h
      · change incRel (B i) (mapTriple (φpow j'.val) (M0 i'))
        rw [h, ← hB_fix j'.val i']
        exact incRel_map (φpow j'.val) (hBM i')
      · change incRel (mapTriple (φpow j.val) (x, y, z)) (mapTriple (φpow j'.val) (M0 i'))
        rw [h]; exact incRel_map (φpow j'.val) (hCM i')
      · change incRel (B i') (mapTriple (φpow j.val) (M0 i))
        rw [h, ← hB_fix j.val i]
        exact incRel_map (φpow j.val) (hBM i)
      · change incRel (mapTriple (φpow j'.val) (x, y, z)) (mapTriple (φpow j.val) (M0 i))
        rw [h]; exact incRel_map (φpow j.val) (hCM i))
    (by
      rintro (i | j | ⟨i, j⟩) (i' | j' | ⟨i', j'⟩) h
      · simp only [Sum.inl.injEq] at h
        have h1 := congrArg Prod.fst h
        fin_cases i <;> fin_cases i' <;> first | rfl | exact absurd h1 (hcast_ne _ _ (by decide))
      · simp only [Sum.inl.injEq] at h
        rw [← hB_fix j'.val i] at h
        exact absurd ((φpow j'.val).injective (congrArg Prod.fst h)) (hB_ne_x i)
      · exact nomatch h
      · simp only [Sum.inl.injEq] at h
        rw [← hB_fix j.val i'] at h
        exact absurd ((φpow j.val).injective (congrArg Prod.fst h.symm)) (hB_ne_x i')
      · simp only [Sum.inl.injEq] at h
        have h1 : x ^ (7 ^ j.val) = x ^ (7 ^ j'.val) := by
          simpa only [mapTriple, hφpow_apply] using congrArg Prod.fst h
        have hj : j = j' := orbit15_ne_of_frob3_frob5 h15
          (by change V15.vx.toR ^ (7 ^ 3) ≠ V15.vx.toR
              rw [← V15.toR_frobN]; exact V15.toR_ne_of_normEq_false V15.check_x_frob3)
          (by change V15.vx.toR ^ (7 ^ 5) ≠ V15.vx.toR
              rw [← V15.toR_frobN]; exact V15.toR_ne_of_normEq_false V15.check_x_frob5) h1
        exact congrArg (Sum.inr ∘ Sum.inl) hj
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · simp only [Sum.inr.injEq] at h
        have h1 : t i ^ (7 ^ j.val) = t i' ^ (7 ^ j'.val) := by
          simpa only [mapTriple, M0, hφpow_apply] using congrArg Prod.fst h
        rcases ht_inj i i' j j' h1 with ⟨rfl, rfl⟩
        rfl)⟩

private theorem X_pow_sub_X_dvd_X_pow_pow_sub_X (q h : ℕ) (hq : 1 ≤ q) :
    (X : Polynomial (ZMod 7)) ^ q - X ∣ X ^ (q ^ h) - X := by
  rcases nat_sub_one_dvd_pow_sub_one q hq h with ⟨m, hm⟩
  have h1 : (X : Polynomial (ZMod 7)) ^ (q - 1) - 1 ∣ X ^ (q ^ h - 1) - 1 := by
    rw [hm, pow_mul]
    simpa only [one_pow] using sub_dvd_pow_sub_pow ((X : Polynomial (ZMod 7)) ^ (q - 1)) 1 m
  rcases h1 with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  have hqh : 1 ≤ q ^ h := Nat.one_le_pow h q hq
  calc (X : Polynomial (ZMod 7)) ^ (q ^ h) - X
      = X * (X ^ (q ^ h - 1) - 1) := by
          rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hqh]
    _ = X * ((X ^ (q - 1) - 1) * r) := by rw [hr]
    _ = (X ^ q - X) * r := by
          rw [← mul_assoc, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hq]

/-- For every finite field `k` of order `7^(15 * h)` with `h ≥ 1`, `incGraph k` contains a copy
    of `K'_{3, 15}`. -/
theorem attainment_all_mul (k : Type*) [Field k] [Fintype k] (h : ℕ) (hh : 1 ≤ h)
    (hk : Fintype.card k = 7 ^ (15 * h)) :
    Nonempty ((SubdivK 3 15).Copy (incGraph k)) := by
  have : 1 ≤ h := hh
  have : CharP k 7 := by
    let p := ringChar k
    have : CharP k p := ringChar.charP k
    have hp0 : p ≠ 0 := CharP.ringChar_ne_zero_of_finite k
    have hp : Nat.Prime p := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    rcases FiniteField.card k p with ⟨n, _, hn⟩
    have heq : p ^ (n : ℕ) = 7 ^ (15 * h) := by
      rw [← hn, hk]
    have hpdvd : p ∣ 7 ^ (15 * h) := heq ▸ dvd_pow_self p n.2.ne'
    have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hpdvd)
    rwa [← hp7]
  let ι : ZMod 7 →+* k := ZMod.castHom (dvd_refl 7) k
  have hdvd1 : certF ∣ X ^ (7 ^ (15 * h)) - X := by
    have hpow : (X : Polynomial (ZMod 7)) ^ (7 ^ (15 * h)) - X = X ^ ((7 ^ 15) ^ h) - X := by
      rw [pow_mul]
    rw [hpow]
    exact dvd_trans certF_dvd_X_pow_sub_X_15
      (X_pow_sub_X_dvd_X_pow_pow_sub_X (7 ^ 15) h (Nat.one_le_pow 15 7 (by decide)))
  have hdvd2 : certF.map ι ∣ X ^ Fintype.card k - X := by
    have hm := Polynomial.map_dvd ι hdvd1
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, ← hk] at hm
    exact hm
  have hne : (X : Polynomial k) ^ Fintype.card k - X ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card
  have hsplits_all : Splits ((X : Polynomial k) ^ Fintype.card k - X) := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]
    simp
  have hsplits_f : Splits (certF.map ι) := hsplits_all.of_dvd hne hdvd2
  have hdeg_f : (certF.map ι).degree ≠ 0 := by
    rw [degree_eq_natDegree (certF_monic.map ι).ne_zero, natDegree_map ι, certF_natDegree]
    decide
  rcases hsplits_f.exists_eval_eq_zero hdeg_f with ⟨r, hr⟩
  let ψ : AdjoinRoot certF →+* k := AdjoinRoot.lift ι r (by simpa [eval_map] using hr)
  have : Fact (Irreducible certF) := ⟨certF_irreducible⟩
  rcases cert_copy_adjoinRoot with ⟨c⟩
  exact ⟨(incGraphCopyOfRingHom ψ ψ.injective).comp c⟩

/-- Corollary: `incGraph k` contains `K'_{3, 15}` whenever `|k| = 7^(15 * h)` with `h` odd. -/
theorem attainment_odd_mul (k : Type*) [Field k] [Fintype k] (h : ℕ) (hh : Odd h)
    (hk : Fintype.card k = 7 ^ (15 * h)) :
    Nonempty ((SubdivK 3 15).Copy (incGraph k)) :=
  attainment_all_mul k h hh.pos hk

end Cert7

/-! ### Part 3: Negative control over `𝔽₆₇` (Section 6) -/

private def f67B : Fin 3 → ℕ := ![1, 29, 37]
private def f67C : Fin 3 → ℕ := ![20, 3, 44]
private def f67X : Fin 17 → ℕ :=
  ![1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 18, 19, 20, 21, 22]
private def f67Xinv : Fin 17 → ℕ :=
  ![1, 34, 45, 17, 27, 56, 48, 15, 47, 61, 24, 9, 41, 60, 57, 16, 64]

/-- Section 6 negative control: over `𝔽₆₇`, `-1` is a nonsquare while `-2` is a square, and
    `incGraph (ZMod 67)` contains a copy of `K'_{3, 17}`. -/
theorem incGraph_f67_contains_17 :
    Nonempty ((SubdivK 3 17).Copy (incGraph (ZMod 67))) := by
  let C : ZMod 67 := 20
  let w : ZMod 67 := 60
  let B : Fin 3 → ZMod 67 × ZMod 67 × ZMod 67 := fun i => (0, (f67B i : ZMod 67), (f67C i : ZMod 67))
  let Xv : Fin 17 → ZMod 67 := fun j => (f67X j : ZMod 67)
  let Xinv : Fin 17 → ZMod 67 := fun j => (f67Xinv j : ZMod 67)
  let Ctr : Fin 17 → ZMod 67 × ZMod 67 × ZMod 67 := fun j =>
    (Xv j, w * Xv j ^ 2, (w + w ^ 2 + w ^ 3) * Xv j ^ 4 - Xinv j ^ 2)
  let Mid : Fin 3 → Fin 17 → ZMod 67 × ZMod 67 × ZMod 67 := fun i j =>
    (w * Xv j - (B i).2.1 * Xinv j, -(B i).2.1, -(B i).2.2)
  have hXne : ∀ j : Fin 17, Xv j ≠ 0 := by decide
  have hXinj : Function.Injective Xv := by decide
  have hBinj : Function.Injective (fun i : Fin 3 => (B i).2.1) := by decide
  have hBcub : ∀ i : Fin 3, (B i).2.1 ^ 3 = 1 := by decide
  have hBc : ∀ i : Fin 3, (B i).2.2 = C * (B i).2.1 ^ 2 := by decide
  have hXmul : ∀ j : Fin 17, Xv j * Xinv j = 1 := by decide
  have hCw : C = -(1 + 3 * w) := by decide
  have hwQ : 3 * w ^ 2 + 2 * w + 1 = 0 := by decide
  have hMinj : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 17, (Mid i j₁).1 = (Mid i j₂).1 → j₁ = j₂ := by
    have hnat : ∀ i : Fin 3, ∀ j₁ j₂ : Fin 17,
        (60 * f67X j₁ + (67 - f67B i) * f67Xinv j₁) % 67 =
        (60 * f67X j₂ + (67 - f67B i) * f67Xinv j₂) % 67 → j₁ = j₂ := by decide
    have hBle : ∀ i : Fin 3, f67B i ≤ 67 := by decide
    have hcast : ∀ i : Fin 3, ∀ j : Fin 17,
        ((60 * f67X j + (67 - f67B i) * f67Xinv j : ℕ) : ZMod 67) = (Mid i j).1 := by
      intro i j
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (hBle i),
        Mid, B, Xv, Xinv, w]
      rw [show (67 : ZMod 67) = 0 from rfl]
      ring
    intro i j₁ j₂ h
    apply hnat i j₁ j₂
    exact (ZMod.natCast_eq_natCast_iff' _ _ 67).mp (by rw [hcast, hcast, h])
  have hCM : ∀ i : Fin 3, ∀ j : Fin 17, incRel (Ctr j) (Mid i j) := by
    intro i j
    have hxi := hXmul j
    refine ⟨by dsimp [Ctr, Mid]; linear_combination (B i).2.1 * hxi, ?_⟩
    dsimp [Ctr, Mid, Fpoly]
    rw [hBc i, hCw]
    linear_combination
      ((B i).2.1 ^ 3 * Xinv j ^ 2 - (1 + 3 * w) * (B i).2.1 ^ 2 * (Xv j * Xinv j + 1)) * hxi
      + (B i).2.1 * Xv j ^ 3 * Xinv j * hwQ
      + Xinv j ^ 2 * hBcub i
  refine ⟨mkCopy
    (fun
      | Sum.inl i => Sum.inl (B i)
      | Sum.inr (Sum.inl j) => Sum.inl (Ctr j)
      | Sum.inr (Sum.inr (i, j)) => Sum.inr (Mid i j))
    (by
      rintro (i | j | ⟨i, j⟩) (i' | j' | ⟨i', j'⟩) h <;> simp only [SubdivK] at h
      · change incRel (B i) (Mid i' j'); rw [h]; exact ⟨by dsimp [B, Mid]; ring, by dsimp [B, Mid, Fpoly]; ring⟩
      · change incRel (Ctr j) (Mid i' j'); rw [h]; exact hCM i' j'
      · change incRel (B i') (Mid i j); rw [h]; exact ⟨by dsimp [B, Mid]; ring, by dsimp [B, Mid, Fpoly]; ring⟩
      · change incRel (Ctr j') (Mid i j); rw [h]; exact hCM i j)
    (by
      rintro (i | j | ⟨i, j⟩) (i' | j' | ⟨i', j'⟩) h
      · simp only [Sum.inl.injEq, B, Prod.mk.injEq] at h
        exact congrArg Sum.inl (hBinj h.2.1)
      · simp only [Sum.inl.injEq, B, Ctr, Prod.mk.injEq] at h
        exact absurd h.1.symm (hXne j')
      · exact nomatch h
      · simp only [Sum.inl.injEq, B, Ctr, Prod.mk.injEq] at h
        exact absurd h.1 (hXne j)
      · simp only [Sum.inl.injEq, Ctr, Prod.mk.injEq] at h
        exact congrArg (Sum.inr ∘ Sum.inl) (hXinj h.1)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · simp only [Sum.inr.injEq, Mid, Prod.mk.injEq] at h
        have hi : i = i' := hBinj (neg_inj.mp h.2.1)
        subst hi
        exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext rfl (hMinj i j j' h.1)))⟩

end Sixteen
