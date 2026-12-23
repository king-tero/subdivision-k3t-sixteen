import Sixteen.Defs
import Sixteen.Graph
import Sixteen.Sylvester
import Sixteen.Fifteen
import Sixteen.Sharpness

/-!
# Main theorem endpoints for *The Turán number of the one-subdivision of K_{3,t} for t ≥ 16*

Collects the top-level formalizations matching Propositions 2, 3, 4, the Section 5
sharpness certificate, the Section 6 `𝔽₆₇` example, and the explicit lower bound of
Theorem 1, with no unfinished proofs or compiler-trusted evaluation, and only the three
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

Notice that Proposition 3 (`proposition_fifteen`) is proved directly by an elementary
Sylvester-resultant elimination (see `Sixteen.Sylvester` and `Sixteen.Fifteen`),
avoiding any dependence on Bézout's theorem. The matching upper bound
`ex(n, K'_{3,t}) = O_t(n^{4/3})` in Theorem 1 is cited externally from
Conlon–Lee–Janzer (`[CJL, Theorem 1.8]`).
-/

namespace Sixteen

/-- **Proposition 2 (finiteness over the algebraic closure).**
For any finite field `k` of order `7^(2m+1)` and any three distinct bases in the first
part, the admissible solutions over `AlgebraicClosure k` form a finite set. -/
theorem proposition_isolation_finite
    {k : Type*} [Field k] [Fintype k] {m : ℕ} (hk : Fintype.card k = 7 ^ (2 * m + 1))
    (A₁ A₂ A₃ : k × k × k) (h12 : A₁ ≠ A₂) (h13 : A₁ ≠ A₃) (h23 : A₂ ≠ A₃) :
    { p : AlgebraicClosure k × AlgebraicClosure k × AlgebraicClosure k |
        IsAdmissible (mapTriple (algebraMap k (AlgebraicClosure k)) A₁)
          (mapTriple (algebraMap k (AlgebraicClosure k)) A₂)
          (mapTriple (algebraMap k (AlgebraicClosure k)) A₃) p }.Finite := by
  have : CharP k 7 := charP_seven_of_card_pow hk
  exact admissible_finite_algClosure (nonsquare_neg_one_of_odd_pow_seven hk) A₁ A₂ A₃ h12 h13 h23

/-- **Proposition 2 (isolation in the cleared-denominator system).**
Every admissible solution over `AlgebraicClosure k` is Zariski-isolated among the zeros
of the cleared-denominator polynomials `P₁, P₂, P₃` of equation (7). -/
theorem proposition_isolation_zariski
    {k : Type*} [Field k] [Fintype k] {m : ℕ} (hk : Fintype.card k = 7 ^ (2 * m + 1))
    (A₁ A₂ A₃ : k × k × k) (h12 : A₁ ≠ A₂) (h13 : A₁ ≠ A₃) (h23 : A₂ ≠ A₃)
    (p : AlgebraicClosure k × AlgebraicClosure k × AlgebraicClosure k)
    (hp : IsAdmissible (mapTriple (algebraMap k (AlgebraicClosure k)) A₁)
      (mapTriple (algebraMap k (AlgebraicClosure k)) A₂)
      (mapTriple (algebraMap k (AlgebraicClosure k)) A₃) p) :
    let K := AlgebraicClosure k
    ∃ P : MvPolynomial (Fin 3) K,
      MvPolynomial.eval ![p.1, p.2.1, p.2.2] P ≠ 0 ∧
      ∀ q : K × K × K,
        clearedEval (mapTriple (algebraMap k K) A₁) q = 0 →
        clearedEval (mapTriple (algebraMap k K) A₂) q = 0 →
        clearedEval (mapTriple (algebraMap k K) A₃) q = 0 →
        MvPolynomial.eval ![q.1, q.2.1, q.2.2] P ≠ 0 → q = p := by
  have : CharP k 7 := charP_seven_of_card_pow hk
  exact admissible_isolated_algClosure (nonsquare_neg_one_of_odd_pow_seven hk)
    A₁ A₂ A₃ h12 h13 h23 p hp

/-- **Proposition 2 (combined finiteness and isolation).** -/
theorem proposition_isolation
    {k : Type*} [Field k] [Fintype k] {m : ℕ} (hk : Fintype.card k = 7 ^ (2 * m + 1))
    (A₁ A₂ A₃ : k × k × k) (h12 : A₁ ≠ A₂) (h13 : A₁ ≠ A₃) (h23 : A₂ ≠ A₃) :
    let K := AlgebraicClosure k
    let ι := algebraMap k K
    { p : K × K × K | IsAdmissible (mapTriple ι A₁) (mapTriple ι A₂) (mapTriple ι A₃) p }.Finite ∧
    ∀ p : K × K × K,
      IsAdmissible (mapTriple ι A₁) (mapTriple ι A₂) (mapTriple ι A₃) p →
      ∃ P : MvPolynomial (Fin 3) K,
        MvPolynomial.eval ![p.1, p.2.1, p.2.2] P ≠ 0 ∧
        ∀ q : K × K × K,
          clearedEval (mapTriple ι A₁) q = 0 →
          clearedEval (mapTriple ι A₂) q = 0 →
          clearedEval (mapTriple ι A₃) q = 0 →
          MvPolynomial.eval ![q.1, q.2.1, q.2.2] P ≠ 0 → q = p :=
  ⟨proposition_isolation_finite hk A₁ A₂ A₃ h12 h13 h23,
   proposition_isolation_zariski hk A₁ A₂ A₃ h12 h13 h23⟩

/-- **Proposition 3 (centre bound, `ncard` form).**
Over any finite field `k` of order `7^(2m+1)`, every triple of distinct bases in either
part (indeed any three distinct vertices) of `incGraph k` has at most 15 possible centres. -/
theorem proposition_fifteen
    {k : Type*} [Field k] [Fintype k] {m : ℕ} (hk : Fintype.card k = 7 ^ (2 * m + 1))
    {A₁ A₂ A₃ : IncVert k} (h12 : A₁ ≠ A₂) (h13 : A₁ ≠ A₃) (h23 : A₂ ≠ A₃) :
    { X : IncVert k | IsPossibleCentre A₁ A₂ A₃ X }.ncard ≤ 15 := by
  have : CharP k 7 := charP_seven_of_card_pow hk
  exact centre_bound_both_parts
    (admissible_card_le_fifteen_ground (nonsquare_neg_one_of_odd_pow_seven hk)) h12 h13 h23

/-- **Proposition 3 (centre bound, `Finset` form).** -/
theorem proposition_fifteen_finset
    {k : Type*} [Field k] [Fintype k] {m : ℕ} (hk : Fintype.card k = 7 ^ (2 * m + 1))
    {A₁ A₂ A₃ : IncVert k} (h12 : A₁ ≠ A₂) (h13 : A₁ ≠ A₃) (h23 : A₂ ≠ A₃)
    (S : Finset (IncVert k)) (hS : ∀ X ∈ S, IsPossibleCentre A₁ A₂ A₃ X) :
    S.card ≤ 15 := by
  have : CharP k 7 := charP_seven_of_card_pow hk
  exact centre_bound_both_parts_finset
    (admissible_card_le_fifteen_ground (nonsquare_neg_one_of_odd_pow_seven hk)) h12 h13 h23 S hS

/-- For any finite field `k` of order `7^(2m+1)` and any `t ≥ 16`, the incidence graph
`incGraph k` is `K'_{3,t}`-free. -/
theorem incGraph_free_subdivK_odd_pow_seven
    {k : Type*} [Field k] [Fintype k] {m : ℕ} (hk : Fintype.card k = 7 ^ (2 * m + 1))
    {t : ℕ} (ht : 16 ≤ t) :
    IsHFree (SubdivK 3 t) (incGraph k) := by
  have : CharP k 7 := charP_seven_of_card_pow hk
  exact incGraph_free_subdivK t
    (admissible_card_le_fifteen_ground (nonsquare_neg_one_of_odd_pow_seven hk)) ht

private theorem galoisField_seven_free [Fact (Nat.Prime 7)] (m t : ℕ) (ht : 16 ≤ t) :
    IsHFree (SubdivK 3 t) (incGraph (GaloisField 7 (2 * m + 1))) := by
  let : Fintype (GaloisField 7 (2 * m + 1)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 7 (2 * m + 1)) = 7 ^ (2 * m + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 7 (2 * m + 1) (by omega)
  exact incGraph_free_subdivK_odd_pow_seven hcard ht

/-- **Theorem 1 (explicit lower bound, integer form).**
For all `t ≥ 16` and `n ≥ 686`, `2⁴ · 49¹² · ex(n, K'_{3,t})³ > n⁴`. -/
theorem theorem_main_lower_nat {t n : ℕ} (ht : 16 ≤ t) (hn : 686 ≤ n) :
    n ^ 4 < 2 ^ 4 * 49 ^ 12 * (extremalNumber n (SubdivK 3 t)) ^ 3 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact extremalNumber_lower_nat t ht (fun m => galoisField_seven_free m t ht) hn

/-- **Theorem 1 (explicit lower bound, real form).**
For all `t ≥ 16` and `n ≥ 686`, `ex(n, K'_{3,t}) > 49⁻⁴ · 2⁻⁴/³ · n⁴/³`. -/
theorem theorem_main_lower {t n : ℕ} (ht : 16 ≤ t) (hn : 686 ≤ n) :
    (49 : ℝ) ^ (-4 : ℤ) * (2 : ℝ) ^ (-(4 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) <
      (extremalNumber n (SubdivK 3 t) : ℝ) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact extremalNumber_lower_real t ht (fun m => galoisField_seven_free m t ht) hn

/-- **Section 5 (sharpness attainment).**
For every finite field `k` of order `7^(15h)` with `h` odd, `incGraph k` contains a copy
of `K'_{3,15}` (15 distinct centres with all 45 intermediate vertices distinct). -/
theorem theorem_attainment
    {k : Type*} [Field k] [Fintype k] {h : ℕ} (hh : Odd h)
    (hk : Fintype.card k = 7 ^ (15 * h)) :
    Nonempty ((SubdivK 3 15).Copy (incGraph k)) :=
  attainment_odd_mul k h hh hk

/-- **Proposition 4 (subdivided clique when `-1` is a square).**
Over any finite field `k` of odd order where `-1` is a square, `incGraph k` contains
a one-subdivision of the complete graph on `k`. -/
theorem proposition_clique
    {k : Type*} [Field k] [Fintype k] (hodd : Odd (Fintype.card k))
    (hsq : IsSquare (-1 : k)) :
    Nonempty ((SubdivClique k).Copy (incGraph k)) :=
  split_quadratic k hodd hsq

/-- **Proposition 4 (consequence for `K'_{3, q-3}`).** -/
theorem proposition_clique_subdivK
    {k : Type*} [Field k] [Fintype k] (hodd : Odd (Fintype.card k))
    (hsq : IsSquare (-1 : k)) (hq : 6 ≤ Fintype.card k) :
    Nonempty ((SubdivK 3 (Fintype.card k - 3)).Copy (incGraph k)) :=
  split_quadratic_subdivK k hodd hsq hq

/-- **Section 6 (`𝔽₆₇` negative control).**
Over `𝔽₆₇` (where `-1` is a nonsquare but `-2` is a square), `incGraph (ZMod 67)`
contains a copy of `K'_{3,17}`. -/
theorem example_f67_seventeen :
    Nonempty ((SubdivK 3 17).Copy (incGraph (ZMod 67))) :=
  incGraph_f67_contains_17

end Sixteen
