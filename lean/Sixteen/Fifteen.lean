import Sixteen.Defs
import Sixteen.Sylvester
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Finiteness, isolation, and the `≤ 15` bound on admissible centres

Formalizes Propositions 2 and 3 of
*The Turán number of the one-subdivision of K_{3,t} for t ≥ 16*
using the elementary Sylvester resultant and weighted specialization at infinity
from `Sixteen.Sylvester`.
-/

open scoped Polynomial
open Polynomial

namespace Sixteen

/-! ### Auxiliary characteristic-7 and polynomial-coprimality lemmas -/

private theorem two_ne_zero_seven {R : Type*} [DivisionRing R] [CharP R 7] : (2 : R) ≠ 0 := by
  have h := CharP.cast_eq_zero_iff R 7 2
  norm_num at h
  exact h

private theorem three_ne_zero_seven {R : Type*} [DivisionRing R] [CharP R 7] : (3 : R) ≠ 0 := by
  have h := CharP.cast_eq_zero_iff R 7 3
  norm_num at h
  exact h

private theorem not_isSquare_neg_two {k : Type*} [Field k] [CharP k 7]
    (h : ¬ IsSquare (-1 : k)) : ¬ IsSquare (-2 : k) := by
  rintro ⟨r, hr⟩
  have h7 : (7 : k) = 0 := CharP.cast_eq_zero k 7
  have h3 : (3 : k) ≠ 0 := three_ne_zero_seven
  refine h ⟨r / 3, ?_⟩
  field_simp
  linear_combination hr - h7

private theorem Q_eval_ne_zero {k : Type*} [Field k] [CharP k 7]
    (h : ¬ IsSquare (-1 : k)) (b : k) : 1 + 2 * b + 2 * b ^ 2 ≠ 0 := by
  intro h0
  refine h ⟨2 * b + 1, ?_⟩
  linear_combination -2 * h0

private theorem R_eval_ne_zero {k : Type*} [Field k] [CharP k 7]
    (h : ¬ IsSquare (-1 : k)) (w : k) : 1 + 2 * w + 3 * w ^ 2 ≠ 0 := by
  intro h0
  refine not_isSquare_neg_two h ⟨3 * w + 1, ?_⟩
  linear_combination -3 * h0

private noncomputable def Qpoly (K : Type*) [CommRing K] : K[X] :=
  1 + C 2 * X + C 2 * X ^ 2

private noncomputable def Rpoly (K : Type*) [CommRing K] : K[X] :=
  1 + C 2 * X + C 3 * X ^ 2

private theorem isCoprime_Qpoly_Rpoly (K : Type*) [CommRing K] :
    IsCoprime (Qpoly K) (Rpoly K) :=
  ⟨-(1 + C 6 * X), C 2 + C 4 * X, by simp only [Qpoly, Rpoly, map_ofNat]; ring⟩

private theorem isCoprime_X_Rpoly (K : Type*) [CommRing K] :
    IsCoprime (X : K[X]) (Rpoly K) :=
  ⟨-(C 2 + C 3 * X), 1, by simp only [Rpoly, map_ofNat]; ring⟩

private theorem isCoprime_X_sub_C_of_ne {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) :=
  ⟨C (b - a)⁻¹, -C (b - a)⁻¹, by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have : C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b) =
        C ((b - a)⁻¹ * (b - a)) := by rw [map_mul, map_sub]; ring
    rw [this, inv_mul_cancel₀ hne, map_one]⟩

private theorem isCoprime_X_sub_C_zero {K : Type*} [Field K] {b : K} (hb : b ≠ 0) :
    IsCoprime (X : K[X]) (X - C b) := by
  simpa using isCoprime_X_sub_C_of_ne hb.symm

private theorem isCoprime_Qpoly_X_sub_C {K : Type*} [Field K] {b : K}
    (hb : 1 + 2 * b + 2 * b ^ 2 ≠ 0) : IsCoprime (Qpoly K) (X - C b) := by
  refine ⟨C (1 + 2 * b + 2 * b ^ 2)⁻¹,
    -(C (1 + 2 * b + 2 * b ^ 2)⁻¹ * (C 2 * X + C (2 + 2 * b))), ?_⟩
  have hid : Qpoly K - (C 2 * X + C (2 + 2 * b)) * (X - C b) = C (1 + 2 * b + 2 * b ^ 2) := by
    simp only [Qpoly, map_add, map_mul, map_pow, map_one, map_ofNat]
    ring
  calc
    C (1 + 2 * b + 2 * b ^ 2)⁻¹ * Qpoly K +
        -(C (1 + 2 * b + 2 * b ^ 2)⁻¹ * (C 2 * X + C (2 + 2 * b))) * (X - C b)
        = C (1 + 2 * b + 2 * b ^ 2)⁻¹ *
            (Qpoly K - (C 2 * X + C (2 + 2 * b)) * (X - C b)) := by ring
    _ = 1 := by rw [hid, ← map_mul, inv_mul_cancel₀ hb, map_one]

private theorem isCoprime_C_mul_left {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {p q : K[X]}
    (h : IsCoprime p q) : IsCoprime (C c * p) q := by
  rcases h with ⟨u, v, huv⟩
  refine ⟨C c⁻¹ * u, v, ?_⟩
  calc
    C c⁻¹ * u * (C c * p) + v * q = (C c⁻¹ * C c) * (u * p) + v * q := by ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, huv]

private theorem isCoprime_C_mul_right {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {p q : K[X]}
    (h : IsCoprime p q) : IsCoprime p (C c * q) :=
  (isCoprime_C_mul_left hc h.symm).symm

/-! ### Degree-and-leading-coefficient helper `HasLead` and cubic builder -/

private def HasLead {R : Type*} [Semiring R] (p : R[X]) (d : ℕ) (r : R) : Prop :=
  p.natDegree ≤ d ∧ p.coeff d = r

private theorem hasLead_C_mul_X_pow {R : Type*} [Semiring R] (d : ℕ) (r : R) :
    HasLead (C r * X ^ d) d r :=
  ⟨(natDegree_C_mul_le _ _).trans (natDegree_X_pow_le d), by simp⟩

private theorem hasLead_X_pow {R : Type*} [Semiring R] (d : ℕ) :
    HasLead (X ^ d : R[X]) d 1 := by
  simpa using hasLead_C_mul_X_pow d (1 : R)

private theorem hasLead_C {R : Type*} [Semiring R] (r : R) : HasLead (C r) 0 r := by
  simpa using hasLead_C_mul_X_pow 0 r

private theorem HasLead.lift {R : Type*} [Semiring R] {p : R[X]} {d₁ d₂ : ℕ} {r : R}
    (hp : HasLead p d₁ r) (hlt : d₁ < d₂) : HasLead p d₂ 0 :=
  ⟨by have := hp.1; omega, coeff_eq_zero_of_natDegree_lt (by have := hp.1; omega)⟩

private theorem HasLead.add {R : Type*} [Semiring R] {p q : R[X]} {d : ℕ} {r s : R}
    (hp : HasLead p d r) (hq : HasLead q d s) : HasLead (p + q) d (r + s) :=
  ⟨(natDegree_add_le _ _).trans (max_le hp.1 hq.1), by rw [coeff_add, hp.2, hq.2]⟩

private theorem HasLead.sub {R : Type*} [Ring R] {p q : R[X]} {d : ℕ} {r s : R}
    (hp : HasLead p d r) (hq : HasLead q d s) : HasLead (p - q) d (r - s) :=
  ⟨(natDegree_sub_le _ _).trans (max_le hp.1 hq.1), by rw [coeff_sub, hp.2, hq.2]⟩

private theorem HasLead.C_mul {R : Type*} [Semiring R] {p : R[X]} {d : ℕ} {r : R}
    (c : R) (hp : HasLead p d r) : HasLead (C c * p) d (c * r) :=
  ⟨(natDegree_C_mul_le _ _).trans hp.1, by rw [coeff_C_mul, hp.2]⟩

private theorem HasLead.add_low {R : Type*} [Semiring R] {p q : R[X]} {d : ℕ} {r : R}
    (hp : HasLead p d r) (hq : q.natDegree < d) : HasLead (p + q) d r := by
  simpa using hp.add ⟨Nat.le_of_lt hq, coeff_eq_zero_of_natDegree_lt hq⟩

private theorem HasLead.congr_r {R : Type*} [Semiring R] {p : R[X]} {d : ℕ} {r s : R}
    (hp : HasLead p d r) (hrs : r = s) : HasLead p d s := hrs ▸ hp

private theorem HasLead.congr_p {R : Type*} [Semiring R] {p q : R[X]} {d : ℕ} {r : R}
    (hp : HasLead p d r) (hpq : p = q) : HasLead q d r := hpq ▸ hp

private theorem HasLead.mul {R : Type*} [Semiring R] {p q : R[X]} {d₁ d₂ : ℕ} {r s : R}
    (hp : HasLead p d₁ r) (hq : HasLead q d₂ s) : HasLead (p * q) (d₁ + d₂) (r * s) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  rw [coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · rw [hp.2, hq.2]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    have hcases : d₁ < x.1 ∨ d₂ < x.2 := by
      by_contra h
      apply hne
      exact Prod.ext (by omega) (by omega)
    rcases hcases with h1 | h2
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < x.1 by have := hp.1; omega), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < x.2 by have := hq.1; omega), mul_zero]
  · intro hni
    exact absurd (show (d₁, d₂) ∈ Finset.antidiagonal (d₁ + d₂) from
      Finset.mem_antidiagonal.mpr rfl) hni

private theorem HasLead.pow {R : Type*} [Semiring R] {p : R[X]} {d : ℕ} {r : R}
    (hp : HasLead p d r) (n : ℕ) : HasLead (p ^ n) (n * d) (r ^ n) := by
  induction n with
  | zero => simpa using hasLead_C (1 : R)
  | succ k ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul hp

private theorem hasLead_linear {R : Type*} [Semiring R] (a b : R) :
    HasLead (C a * X + C b) 1 a :=
  (by simpa using hasLead_C_mul_X_pow 1 a : HasLead (C a * X) 1 a).add_low (by simp)

private theorem hasLead_X_sub_C {R : Type*} [Ring R] (a : R) :
    HasLead (X - C a) 1 1 :=
  (hasLead_linear 1 (-a)).congr_p (by simp [sub_eq_add_neg])

private theorem hasLead_quad {R : Type*} [Semiring R] (a b c : R) :
    HasLead (C a * X ^ 2 + C b * X + C c) 2 a :=
  ((hasLead_C_mul_X_pow 2 a).add_low
    ((natDegree_C_mul_le b X).trans_lt (by have := natDegree_X_le (R := R); omega))).add_low
    ((natDegree_C c).trans_lt (by omega))

private theorem hasLead_poly4 {R : Type*} [Semiring R] (c4 c3 c2 c1 c0 : R) :
    HasLead (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) 4 c4 :=
  ((((hasLead_C_mul_X_pow 4 c4).add_low
    ((hasLead_C_mul_X_pow 3 c3).1.trans_lt (by omega))).add_low
    ((hasLead_C_mul_X_pow 2 c2).1.trans_lt (by omega))).add_low
    ((by simpa using hasLead_C_mul_X_pow 1 c1 : HasLead (C c1 * X) 1 c1).1.trans_lt
      (by omega))).add_low (by simp)

private noncomputable def mkCubic {R : Type*} [Semiring R] (c0 c1 c2 c3 : R) : R[X] :=
  C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3

@[simp] private theorem mkCubic_coeff_0 {R : Type*} [Semiring R] (c0 c1 c2 c3 : R) :
    (mkCubic c0 c1 c2 c3).coeff 0 = c0 := by
  simp [mkCubic]

@[simp] private theorem mkCubic_coeff_1 {R : Type*} [Semiring R] (c0 c1 c2 c3 : R) :
    (mkCubic c0 c1 c2 c3).coeff 1 = c1 := by
  simp [mkCubic]

@[simp] private theorem mkCubic_coeff_2 {R : Type*} [Semiring R] (c0 c1 c2 c3 : R) :
    (mkCubic c0 c1 c2 c3).coeff 2 = c2 := by
  simp [mkCubic]

@[simp] private theorem mkCubic_coeff_3 {R : Type*} [Semiring R] (c0 c1 c2 c3 : R) :
    (mkCubic c0 c1 c2 c3).coeff 3 = c3 := by
  simp [mkCubic]

private theorem mkCubic_coeff_ge4 {R : Type*} [Semiring R] (c0 c1 c2 c3 : R) {j : ℕ}
    (hj : 4 ≤ j) : (mkCubic c0 c1 c2 c3).coeff j = 0 := by
  simp only [mkCubic, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
  have h0 : j ≠ 0 := by omega
  have h1 : 1 ≠ j := by omega
  have h2 : j ≠ 2 := by omega
  have h3 : j ≠ 3 := by omega
  simp [h0, h1, h2, h3]

private theorem mkCubic_natDegree_le {R : Type*} [Semiring R] (c0 c1 c2 c3 : R) :
    (mkCubic c0 c1 c2 c3).natDegree ≤ 3 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hj => mkCubic_coeff_ge4 _ _ _ _ hj

private theorem mkCubic_natDegree_le_two {R : Type*} [Semiring R] (c0 c1 c2 : R) :
    (mkCubic c0 c1 c2 0).natDegree ≤ 2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | h4
    · simp
    · exact mkCubic_coeff_ge4 _ _ _ _ h4

private theorem evalXY_mkCubic {R : Type*} [CommRing R] (x y : R) (c0 c1 c2 c3 : R[X]) :
    evalXY x y (mkCubic c0 c1 c2 c3) =
      c0.eval x + c1.eval x * y + c2.eval x * y ^ 2 + c3.eval x * y ^ 3 := by
  simp [mkCubic]

private theorem hasWeightedDeg_of_le3 {R : Type*} [Semiring R] {w : ℕ} {f : R[X][X]}
    (hf : f.natDegree ≤ 3)
    (h0 : (f.coeff 0).natDegree ≤ w)
    (h1 : f.coeff 1 = 0 ∨ (f.coeff 1).natDegree + 2 ≤ w)
    (h2 : f.coeff 2 = 0 ∨ (f.coeff 2).natDegree + 4 ≤ w)
    (h3 : f.coeff 3 = 0 ∨ (f.coeff 3).natDegree + 6 ≤ w) :
    HasWeightedDeg f w := by
  intro j hj
  match j with
  | 0 => simpa using h0
  | 1 => simpa using h1.resolve_left hj
  | 2 => simpa using h2.resolve_left hj
  | 3 => simpa using h3.resolve_left hj
  | k + 4 => exact absurd (coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by omega))) hj

private theorem wrev_map_eq_mkCubic {R : Type*} [CommRing R] {w : ℕ} {f : R[X][X]}
    (hf : f.natDegree ≤ 3) {r0 r1 r2 r3 : R}
    (h0 : (f.coeff 0).coeff w = r0)
    (h1 : (if 2 ≤ w then (f.coeff 1).coeff (w - 2) else 0) = r1)
    (h2 : (if 4 ≤ w then (f.coeff 2).coeff (w - 4) else 0) = r2)
    (h3 : (if 6 ≤ w then (f.coeff 3).coeff (w - 6) else 0) = r3) :
    (wrev w f).map (evalRingHom 0) = mkCubic r0 r1 r2 r3 := by
  ext j
  rw [wrev_map_eval_zero_coeff]
  match j with
  | 0 => simpa using h0
  | 1 => simpa using h1
  | 2 => simpa using h2
  | 3 => simpa using h3
  | k + 4 =>
    rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by omega)),
      mkCubic_coeff_ge4 _ _ _ _ (by omega)]
    simp

private theorem card_fibre_le_of_cubic {K : Type*} [Field K] [DecidableEq K]
    (T : Finset (K × K)) (x₀ : K) (d : ℕ) (p : K[X]) (hp0 : p ≠ 0) (hpdeg : p.natDegree ≤ d)
    (hvan : ∀ y, (x₀, y) ∈ T → p.eval y = 0) :
    (T.filter (fun q => q.1 = x₀)).card ≤ d := by
  classical
  let S : Finset K := (T.filter (fun q => q.1 = x₀)).image Prod.snd
  have hcard : S.card = (T.filter (fun q => q.1 = x₀)).card := by
    refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h => ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    exact Prod.ext (hq₁.2.trans hq₂.2.symm) h
  have hsub : S.val ⊆ p.roots := by
    intro y hy
    rw [Polynomial.mem_roots hp0]
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    simp only [Finset.mem_filter] at hq
    exact hvan q.2 (by rw [← hq.2]; exact hq.1)
  have hnodup : S.val.Nodup := S.nodup
  have hle : S.card ≤ p.roots.card := Multiset.card_le_card (Multiset.le_iff_subset hnodup |>.mpr hsub)
  exact (hcard ▸ hle).trans ((Polynomial.card_roots' p).trans hpdeg)

/-! ### Cleared centre equations `h_i(X) = (X - a_i)^2` and `N_i(X, Y)` -/

private noncomputable def hPoly {R : Type*} [CommRing R] (a : R) : R[X] :=
  (X - C a) ^ 2

private noncomputable def Npoly {R : Type*} [CommRing R] (a b c : R) : R[X][X] :=
  mkCubic
    (C (-b) * X ^ 4 + C (a * b) * X ^ 3 + C (b ^ 2 + c) * X ^ 2 +
      C (a ^ 3 * b - 2 * a * c) * X + C (a ^ 2 * c - a ^ 4 * b - a ^ 2 * b ^ 2 - b ^ 3))
    (X ^ 4 + C (-a) * X ^ 3 + C (-2 * b) * X ^ 2 + C (-a ^ 3) * X +
      C (a ^ 4 + 2 * a ^ 2 * b + 3 * b ^ 2))
    (X ^ 2 + C (-a ^ 2 - 3 * b))
    1

private theorem hPoly_hasLead {R : Type*} [CommRing R] (a : R) : HasLead (hPoly a) 2 1 := by
  simpa [hPoly] using (hasLead_X_sub_C a).pow 2

private theorem evalXY_Npoly_eq {R : Type*} [CommRing R] (A : R × R × R) (x y z : R) :
    (hPoly A.1).eval x * z - evalXY x y (Npoly A.1 A.2.1 A.2.2) = clearedEval A (x, y, z) := by
  simp only [hPoly, Npoly, evalXY_mkCubic, clearedEval, eval_add, eval_sub, eval_mul, eval_pow,
    eval_X, eval_C, eval_one]
  ring

private theorem clearedEval_eq_zero_iff_Zval {K : Type*} [Field K] (A : K × K × K)
    {x y z : K} (hx : x ≠ A.1) :
    clearedEval A (x, y, z) = 0 ↔ z = Zval A x y := by
  have hxa : x - A.1 ≠ 0 := sub_ne_zero.mpr hx
  have hid : (x - A.1) ^ 2 *
      (z - (A.2.2 + (x ^ 3 * ((y - A.2.1) / (x - A.1)) +
        x ^ 2 * ((y - A.2.1) / (x - A.1)) ^ 2 + x * ((y - A.2.1) / (x - A.1)) ^ 3) -
        (A.1 ^ 3 * ((y - A.2.1) / (x - A.1)) +
        A.1 ^ 2 * ((y - A.2.1) / (x - A.1)) ^ 2 + A.1 * ((y - A.2.1) / (x - A.1)) ^ 3))) =
      (x - A.1) ^ 2 * (z - A.2.2) - (x - A.1) ^ 2 * (x ^ 2 + A.1 * x + A.1 ^ 2) * (y - A.2.1) -
        (x ^ 2 - A.1 ^ 2) * (y - A.2.1) ^ 2 - (y - A.2.1) ^ 3 := by
    field_simp
    ring
  simp only [clearedEval, Zval, slope, Fpoly]
  constructor
  · intro h0
    rw [h0] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hxa))
  · intro hz
    rw [hz] at hid ⊢
    rw [sub_self, mul_zero] at hid
    exact hid.symm

private theorem openCond_iff_slopes {K : Type*} [Field K] (A₁ A₂ A₃ p : K × K × K)
    (h1 : p.1 ≠ A₁.1) (h2 : p.1 ≠ A₂.1) (h3 : p.1 ≠ A₃.1) :
    OpenCond A₁ A₂ A₃ p ↔
      slope A₁ p.1 p.2.1 ≠ slope A₂ p.1 p.2.1 ∧
      slope A₁ p.1 p.2.1 ≠ slope A₃ p.1 p.2.1 ∧
      slope A₂ p.1 p.2.1 ≠ slope A₃ p.1 p.2.1 := by
  have hd1 : p.1 - A₁.1 ≠ 0 := sub_ne_zero.mpr h1
  have hd2 : p.1 - A₂.1 ≠ 0 := sub_ne_zero.mpr h2
  have hd3 : p.1 - A₃.1 ≠ 0 := sub_ne_zero.mpr h3
  simp only [OpenCond, slope, h1, h2, h3, ne_eq, not_false_eq_true, true_and,
    div_eq_div_iff hd1 hd2, div_eq_div_iff hd1 hd3, div_eq_div_iff hd2 hd3]

private theorem isAdmissible_iff_cleared {K : Type*} [Field K] (A₁ A₂ A₃ p : K × K × K) :
    IsAdmissible A₁ A₂ A₃ p ↔
      OpenCond A₁ A₂ A₃ p ∧
      clearedEval A₁ p = 0 ∧ clearedEval A₂ p = 0 ∧ clearedEval A₃ p = 0 := by
  constructor
  · rintro ⟨h1, h2, h3, hz1, hz2, hz3, hs12, hs13, hs23⟩
    exact ⟨(openCond_iff_slopes A₁ A₂ A₃ p h1 h2 h3).mpr ⟨hs12, hs13, hs23⟩,
      (clearedEval_eq_zero_iff_Zval A₁ h1).mpr hz1,
      (clearedEval_eq_zero_iff_Zval A₂ h2).mpr hz2,
      (clearedEval_eq_zero_iff_Zval A₃ h3).mpr hz3⟩
  · rintro ⟨ho, hc1, hc2, hc3⟩
    have h1 := ho.1; have h2 := ho.2.1; have h3 := ho.2.2.1
    obtain ⟨hs12, hs13, hs23⟩ := (openCond_iff_slopes A₁ A₂ A₃ p h1 h2 h3).mp ho
    exact ⟨h1, h2, h3,
      (clearedEval_eq_zero_iff_Zval A₁ h1).mp hc1,
      (clearedEval_eq_zero_iff_Zval A₂ h2).mp hc2,
      (clearedEval_eq_zero_iff_Zval A₃ h3).mp hc3,
      hs12, hs13, hs23⟩

private theorem isAdmissible_proj_card {K : Type*} [Field K] [DecidableEq K] (A₁ A₂ A₃ : K × K × K)
    (T : Finset (K × K × K)) (hT : ∀ p ∈ T, IsAdmissible A₁ A₂ A₃ p) :
    (T.image (fun p => (p.1, p.2.1))).card = T.card := by
  refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
  simp only [Prod.mk.injEq] at hpq
  have hpA := hT p hp
  have hqA := hT q hq
  exact Prod.ext hpq.1 (Prod.ext hpq.2 (by rw [hpA.2.2.2.1, hqA.2.2.2.1, hpq.1, hpq.2]))

private theorem isAdmissible_elim_pair {K : Type*} [Field K] (A B : K × K × K) {x y z : K}
    (hA : clearedEval A (x, y, z) = 0) (hB : clearedEval B (x, y, z) = 0) :
    (hPoly B.1).eval x * evalXY x y (Npoly A.1 A.2.1 A.2.2) -
      (hPoly A.1).eval x * evalXY x y (Npoly B.1 B.2.1 B.2.2) = 0 := by
  have eA := (evalXY_Npoly_eq A x y z).trans hA
  have eB := (evalXY_Npoly_eq B x y z).trans hB
  linear_combination (hPoly A.1).eval x * eB - (hPoly B.1).eval x * eA

private theorem no_admissible_of_same_ab {K : Type*} [Field K] {A B : K × K × K}
    (hAB : A ≠ B) (ha : A.1 = B.1) (hb : A.2.1 = B.2.1) {x y z : K}
    (hx : x ≠ A.1) (hA : clearedEval A (x, y, z) = 0) (hB : clearedEval B (x, y, z) = 0) :
    False := by
  have hc : A.2.2 ≠ B.2.2 := fun h => hAB (Prod.ext ha (Prod.ext hb h))
  rw [clearedEval_eq_zero_iff_Zval A hx] at hA
  rw [clearedEval_eq_zero_iff_Zval B (ha ▸ hx)] at hB
  simp only [Zval, slope, ha, hb] at hA hB
  exact hc (by linear_combination hB - hA)

/-! ### Pairwise and triple elimination polynomials -/

private noncomputable def Fpair {R : Type*} [CommRing R] (A B : R × R × R) : R[X][X] :=
  C (hPoly B.1) * Npoly A.1 A.2.1 A.2.2 - C (hPoly A.1) * Npoly B.1 B.2.1 B.2.2

private noncomputable def Ftriple {R : Type*} [CommRing R] (A₁ A₂ A₃ : R × R × R) : R[X][X] :=
  C (C (A₁.1 - A₃.1) * hPoly A₃.1) * Fpair A₁ A₂ -
    C (C (A₁.1 - A₂.1) * hPoly A₂.1) * Fpair A₁ A₃

private theorem evalXY_Fpair {K : Type*} [Field K] {A B : K × K × K} {x y z : K}
    (hA : clearedEval A (x, y, z) = 0) (hB : clearedEval B (x, y, z) = 0) :
    evalXY x y (Fpair A B) = 0 := by
  simp only [Fpair, evalXY_sub, evalXY_mul, evalXY_C]
  exact isAdmissible_elim_pair A B hA hB

private theorem evalXY_Ftriple {K : Type*} [Field K] {A₁ A₂ A₃ : K × K × K} {x y z : K}
    (h1 : clearedEval A₁ (x, y, z) = 0) (h2 : clearedEval A₂ (x, y, z) = 0)
    (h3 : clearedEval A₃ (x, y, z) = 0) :
    evalXY x y (Ftriple A₁ A₂ A₃) = 0 := by
  simp only [Ftriple, evalXY_sub, evalXY_mul, evalXY_C, evalXY_Fpair h1 h2, evalXY_Fpair h1 h3,
    mul_zero, sub_self]

private theorem Fpair_coeff {R : Type*} [CommRing R] (A B : R × R × R) (j : ℕ) :
    (Fpair A B).coeff j =
      hPoly B.1 * (Npoly A.1 A.2.1 A.2.2).coeff j -
        hPoly A.1 * (Npoly B.1 B.2.1 B.2.2).coeff j := by
  simp [Fpair]

private theorem Ftriple_coeff {R : Type*} [CommRing R] (A₁ A₂ A₃ : R × R × R) (j : ℕ) :
    (Ftriple A₁ A₂ A₃).coeff j =
      C (A₁.1 - A₃.1) * hPoly A₃.1 * (Fpair A₁ A₂).coeff j -
        C (A₁.1 - A₂.1) * hPoly A₂.1 * (Fpair A₁ A₃).coeff j := by
  simp only [Ftriple, coeff_sub, coeff_C_mul]

private theorem Fpair_natDegree_le {R : Type*} [CommRing R] (A B : R × R × R) :
    (Fpair A B).natDegree ≤ 3 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [Fpair_coeff, Npoly, Npoly, mkCubic_coeff_ge4 _ _ _ _ hj, mkCubic_coeff_ge4 _ _ _ _ hj]
    simp

private theorem Ftriple_natDegree_le {R : Type*} [CommRing R] (A₁ A₂ A₃ : R × R × R) :
    (Ftriple A₁ A₂ A₃).natDegree ≤ 3 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [Ftriple_coeff, coeff_eq_zero_of_natDegree_lt ((Fpair_natDegree_le A₁ A₂).trans_lt hj),
      coeff_eq_zero_of_natDegree_lt ((Fpair_natDegree_le A₁ A₃).trans_lt hj)]
    simp

private theorem Fpair_top0 {R : Type*} [CommRing R] (A B : R × R × R) :
    HasLead ((Fpair A B).coeff 0) 6 (B.2.1 - A.2.1) := by
  rw [Fpair_coeff, Npoly, Npoly, mkCubic_coeff_0, mkCubic_coeff_0]
  exact ((hPoly_hasLead B.1).mul (hasLead_poly4 (-A.2.1) _ _ _ _)).sub
    ((hPoly_hasLead A.1).mul (hasLead_poly4 (-B.2.1) _ _ _ _)) |>.congr_r (by ring)

/-- Exact two-term top decomposition of `(X - a₂)^2 * p₁ - (X - a₁)^2 * p₂` when
    `pᵢ = X^4 - aᵢ X^3 - 2 bᵢ X^2 + lowᵢ` (`deg lowᵢ ≤ 1`). -/
private theorem Fpair_decomp1 {R : Type*} [CommRing R] (A B : R × R × R) :
    ∃ r : R[X], r.natDegree ≤ 3 ∧
      (Fpair A B).coeff 1 =
        C (A.1 - B.1) * X ^ 5 + C (B.1 ^ 2 - A.1 ^ 2 + 2 * (B.2.1 - A.2.1)) * X ^ 4 + r := by
  set a1 := A.1; set b1 := A.2.1
  set a2 := B.1; set b2 := B.2.1
  let low1 : R[X] := C (-a1 ^ 3) * X + C (a1 ^ 4 + 2 * a1 ^ 2 * b1 + 3 * b1 ^ 2)
  let low2 : R[X] := C (-a2 ^ 3) * X + C (a2 ^ 4 + 2 * a2 ^ 2 * b2 + 3 * b2 ^ 2)
  let mid : R[X] :=
    C (-a2 ^ 2 * a1 + a1 ^ 2 * a2 + 4 * a2 * b1 - 4 * a1 * b2) * X ^ 3 +
      C (-2 * a2 ^ 2 * b1 + 2 * a1 ^ 2 * b2) * X ^ 2
  refine ⟨mid + (hPoly a2 * low1 - hPoly a1 * low2), ?_, ?_⟩
  · have hm : mid.natDegree ≤ 3 :=
      (natDegree_add_le _ _).trans
        (max_le (hasLead_C_mul_X_pow 3 _).1 ((hasLead_C_mul_X_pow 2 _).1.trans (by omega)))
    have hl1 : (hPoly a2 * low1).natDegree ≤ 3 :=
      natDegree_mul_le.trans (Nat.add_le_add (hPoly_hasLead a2).1 (hasLead_linear _ _).1)
    have hl2 : (hPoly a1 * low2).natDegree ≤ 3 :=
      natDegree_mul_le.trans (Nat.add_le_add (hPoly_hasLead a1).1 (hasLead_linear _ _).1)
    exact (natDegree_add_le _ _).trans (max_le hm ((natDegree_sub_le _ _).trans (max_le hl1 hl2)))
  · rw [Fpair_coeff, Npoly, Npoly, mkCubic_coeff_1, mkCubic_coeff_1]
    simp only [hPoly, mid, low1, low2, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring

private theorem Fpair_decomp2 {R : Type*} [CommRing R] (A B : R × R × R) :
    ∃ r : R[X], r.natDegree ≤ 1 ∧
      (Fpair A B).coeff 2 =
        C (2 * (A.1 - B.1)) * X ^ 3 +
          C (2 * (B.1 ^ 2 - A.1 ^ 2) + 3 * (B.2.1 - A.2.1)) * X ^ 2 + r := by
  set a1 := A.1; set b1 := A.2.1
  set a2 := B.1; set b2 := B.2.1
  refine ⟨C (2 * a2 * (a1 ^ 2 + 3 * b1) - 2 * a1 * (a2 ^ 2 + 3 * b2)) * X +
      C (-a2 ^ 2 * (a1 ^ 2 + 3 * b1) + a1 ^ 2 * (a2 ^ 2 + 3 * b2)),
    (hasLead_linear _ _).1, ?_⟩
  rw [Fpair_coeff, Npoly, Npoly, mkCubic_coeff_2, mkCubic_coeff_2]
  simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring

private theorem Fpair_coeff3_eq {R : Type*} [CommRing R] (A B : R × R × R) :
    (Fpair A B).coeff 3 = C (2 * (A.1 - B.1)) * X + C (B.1 ^ 2 - A.1 ^ 2) := by
  rw [Fpair_coeff, Npoly, Npoly, mkCubic_coeff_3, mkCubic_coeff_3]
  simp only [hPoly, map_sub, map_mul, map_pow, map_ofNat, mul_one]
  ring

private theorem Fpair_top1 {R : Type*} [CommRing R] (A B : R × R × R) :
    HasLead ((Fpair A B).coeff 1) 5 (A.1 - B.1) := by
  rcases Fpair_decomp1 A B with ⟨r, hr, heq⟩
  rw [heq]
  exact ((hasLead_C_mul_X_pow 5 _).add_low
    ((hasLead_C_mul_X_pow 4 _).1.trans_lt (by omega))).add_low (by omega)

private theorem Fpair_top2 {R : Type*} [CommRing R] (A B : R × R × R) :
    HasLead ((Fpair A B).coeff 2) 3 (2 * (A.1 - B.1)) := by
  rcases Fpair_decomp2 A B with ⟨r, hr, heq⟩
  rw [heq]
  exact ((hasLead_C_mul_X_pow 3 _).add_low
    ((hasLead_C_mul_X_pow 2 _).1.trans_lt (by omega))).add_low (by omega)

private theorem Fpair_top3 {R : Type*} [CommRing R] (A B : R × R × R) :
    HasLead ((Fpair A B).coeff 3) 1 (2 * (A.1 - B.1)) := by
  rw [Fpair_coeff3_eq]; exact hasLead_linear _ _

private theorem Fpair_wdeg {R : Type*} [CommRing R] (A B : R × R × R) :
    HasWeightedDeg (Fpair A B) 7 :=
  hasWeightedDeg_of_le3 (Fpair_natDegree_le A B)
    ((Fpair_top0 A B).1.trans (by omega))
    (Or.inr (by have := (Fpair_top1 A B).1; omega))
    (Or.inr (by have := (Fpair_top2 A B).1; omega))
    (Or.inr (by have := (Fpair_top3 A B).1; omega))

private theorem Fpair_wrev_eval_zero {R : Type*} [CommRing R] (A B : R × R × R) :
    (wrev 7 (Fpair A B)).map (evalRingHom 0) = C (A.1 - B.1) * (X * Qpoly R) := by
  rw [wrev_map_eq_mkCubic (Fpair_natDegree_le A B)
    (r0 := 0) (r1 := A.1 - B.1) (r2 := 2 * (A.1 - B.1)) (r3 := 2 * (A.1 - B.1))
    (coeff_eq_zero_of_natDegree_lt ((Fpair_top0 A B).1.trans_lt (by omega)))
    (by simp [(Fpair_top1 A B).2])
    (by simp [(Fpair_top2 A B).2])
    (by simp [(Fpair_top3 A B).2])]
  simp only [mkCubic, Qpoly, map_mul, map_ofNat, map_zero]
  ring

private theorem cancel_top_comb {R : Type*} [CommRing R] (d : ℕ)
    (a1 a2 a3 u12 u13 s : R) (r12 r13 : R[X]) (hr12 : r12.natDegree + 2 < d)
    (hr13 : r13.natDegree + 2 < d) :
    HasLead
      (C (a1 - a3) * hPoly a3 * (C (s * (a1 - a2)) * X ^ (d - 1) + C u12 * X ^ (d - 2) + r12) -
        C (a1 - a2) * hPoly a2 * (C (s * (a1 - a3)) * X ^ (d - 1) + C u13 * X ^ (d - 2) + r13))
      d (2 * s * (a1 - a2) * (a1 - a3) * (a2 - a3) + (a1 - a3) * u12 - (a1 - a2) * u13) := by
  -- Only used for `d = 6` and `d = 4` (so `2 ≤ d`!).
  by_cases hd : 2 ≤ d
  · have hm : ∃ m : R[X], m.natDegree < d ∧
        C (a1 - a3) * hPoly a3 * (C (s * (a1 - a2)) * X ^ (d - 1) + C u12 * X ^ (d - 2)) -
          C (a1 - a2) * hPoly a2 * (C (s * (a1 - a3)) * X ^ (d - 1) + C u13 * X ^ (d - 2)) =
        C (2 * s * (a1 - a2) * (a1 - a3) * (a2 - a3) + (a1 - a3) * u12 - (a1 - a2) * u13) *
          X ^ d + m := by
      refine ⟨(C (s * (a1 - a2) * (a1 - a3) * (a3 ^ 2 - a2 ^ 2) -
            2 * a3 * (a1 - a3) * u12 + 2 * a2 * (a1 - a2) * u13) * X +
          C (a3 ^ 2 * (a1 - a3) * u12 - a2 ^ 2 * (a1 - a2) * u13)) * X ^ (d - 2), ?_, ?_⟩
      · have hlin := (hasLead_linear
          (s * (a1 - a2) * (a1 - a3) * (a3 ^ 2 - a2 ^ 2) -
            2 * a3 * (a1 - a3) * u12 + 2 * a2 * (a1 - a2) * u13)
          (a3 ^ 2 * (a1 - a3) * u12 - a2 ^ 2 * (a1 - a2) * u13)).1
        exact (natDegree_mul_le.trans (Nat.add_le_add hlin (hasLead_X_pow (d - 2)).1)).trans_lt
          (by omega)
      · have hX1 : (X : R[X]) ^ (d - 1) = X * X ^ (d - 2) := by
          rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
        have hX0 : (X : R[X]) ^ d = X ^ 2 * X ^ (d - 2) := by
          rw [← pow_add, show 2 + (d - 2) = d by omega]
        rw [hX1, hX0]
        simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
    rcases hm with ⟨m, hm_deg, hm_eq⟩
    have hrem : (C (a1 - a3) * hPoly a3 * r12 - C (a1 - a2) * hPoly a2 * r13).natDegree < d := by
      have h1 : (C (a1 - a3) * hPoly a3 * r12).natDegree < d :=
        (natDegree_mul_le.trans
          (Nat.add_le_add ((hPoly_hasLead a3).C_mul _).1 le_rfl)).trans_lt (by omega)
      have h2 : (C (a1 - a2) * hPoly a2 * r13).natDegree < d :=
        (natDegree_mul_le.trans
          (Nat.add_le_add ((hPoly_hasLead a2).C_mul _).1 le_rfl)).trans_lt (by omega)
      exact (natDegree_sub_le _ _).trans_lt (max_lt h1 h2)
    exact ((hasLead_C_mul_X_pow d _).add_low hm_deg).add_low hrem |>.congr_p (by
      rw [← hm_eq]; ring)
  · omega

private theorem Ftriple_top_all {R : Type*} [CommRing R] (A₁ A₂ A₃ : R × R × R) :
    let V := (A₁.1 - A₂.1) * (A₁.1 - A₃.1) * (A₂.1 - A₃.1)
    let Δb := A₁.1 * A₂.2.1 - A₁.1 * A₃.2.1 - A₂.1 * A₁.2.1 +
      A₂.1 * A₃.2.1 + A₃.1 * A₁.2.1 - A₃.1 * A₂.2.1
    HasLead ((Ftriple A₁ A₂ A₃).coeff 0) 8 Δb ∧
    HasLead ((Ftriple A₁ A₂ A₃).coeff 1) 6 (V + 2 * Δb) ∧
    HasLead ((Ftriple A₁ A₂ A₃).coeff 2) 4 (2 * V + 3 * Δb) ∧
    HasLead ((Ftriple A₁ A₂ A₃).coeff 3) 2 (3 * V) := by
  intro V Δb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ftriple_coeff]
    have h1 := ((hPoly_hasLead A₃.1).C_mul (A₁.1 - A₃.1)).mul (Fpair_top0 A₁ A₂)
    have h2 := ((hPoly_hasLead A₂.1).C_mul (A₁.1 - A₂.1)).mul (Fpair_top0 A₁ A₃)
    exact (h1.sub h2).congr_r (by dsimp [Δb]; ring)
  · rw [Ftriple_coeff]
    rcases Fpair_decomp1 A₁ A₂ with ⟨r12, hr12, h12⟩
    rcases Fpair_decomp1 A₁ A₃ with ⟨r13, hr13, h13⟩
    rw [h12, h13]
    have hc := cancel_top_comb 6 A₁.1 A₂.1 A₃.1
      (A₂.1 ^ 2 - A₁.1 ^ 2 + 2 * (A₂.2.1 - A₁.2.1))
      (A₃.1 ^ 2 - A₁.1 ^ 2 + 2 * (A₃.2.1 - A₁.2.1)) 1 r12 r13 (by omega) (by omega)
    simpa [one_mul] using hc.congr_r (by dsimp [V, Δb]; ring)
  · rw [Ftriple_coeff]
    rcases Fpair_decomp2 A₁ A₂ with ⟨r12, hr12, h12⟩
    rcases Fpair_decomp2 A₁ A₃ with ⟨r13, hr13, h13⟩
    rw [h12, h13]
    have hc := cancel_top_comb 4 A₁.1 A₂.1 A₃.1
      (2 * (A₂.1 ^ 2 - A₁.1 ^ 2) + 3 * (A₂.2.1 - A₁.2.1))
      (2 * (A₃.1 ^ 2 - A₁.1 ^ 2) + 3 * (A₃.2.1 - A₁.2.1)) 2 r12 r13 (by omega) (by omega)
    simpa using hc.congr_r (by dsimp [V, Δb]; ring)
  · rw [Ftriple_coeff, Fpair_coeff3_eq, Fpair_coeff3_eq]
    refine (hasLead_quad (3 * V)
      (-2 * V * (A₁.1 + A₂.1 + A₃.1))
      (V * (A₁.1 * A₂.1 + A₁.1 * A₃.1 + A₂.1 * A₃.1))).congr_p ?_
    simp only [V, hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring

private theorem Ftriple_wdeg {R : Type*} [CommRing R] (A₁ A₂ A₃ : R × R × R) :
    HasWeightedDeg (Ftriple A₁ A₂ A₃) 8 := by
  obtain ⟨h0, h1, h2, h3⟩ := Ftriple_top_all A₁ A₂ A₃
  exact hasWeightedDeg_of_le3 (Ftriple_natDegree_le A₁ A₂ A₃) h0.1
    (Or.inr (by have := h1.1; omega))
    (Or.inr (by have := h2.1; omega))
    (Or.inr (by have := h3.1; omega))

private theorem Ftriple_wrev_eval_zero {R : Type*} [CommRing R] (A₁ A₂ A₃ : R × R × R) :
    let V := (A₁.1 - A₂.1) * (A₁.1 - A₃.1) * (A₂.1 - A₃.1)
    let Δb := A₁.1 * A₂.2.1 - A₁.1 * A₃.2.1 - A₂.1 * A₁.2.1 +
      A₂.1 * A₃.2.1 + A₃.1 * A₁.2.1 - A₃.1 * A₂.2.1
    (wrev 8 (Ftriple A₁ A₂ A₃)).map (evalRingHom 0) =
      (C V * X + C Δb) * Rpoly R := by
  intro V Δb
  obtain ⟨h0, h1, h2, h3⟩ := Ftriple_top_all A₁ A₂ A₃
  rw [wrev_map_eq_mkCubic (Ftriple_natDegree_le A₁ A₂ A₃)
    (r0 := Δb) (r1 := V + 2 * Δb) (r2 := 2 * V + 3 * Δb) (r3 := 3 * V)
    h0.2 (by simpa using h1.2) (by simpa using h2.2) (by simpa using h3.2)]
  simp only [mkCubic, Rpoly, map_add, map_mul, map_ofNat]
  ring

private theorem Ftriple_dvd_h1 {R : Type*} [CommRing R] (A₁ A₂ A₃ : R × R × R) (j : ℕ) :
    hPoly A₁.1 ∣ (Ftriple A₁ A₂ A₃).coeff j -
      (C (A₂.1 - A₃.1) * hPoly A₃.1) * (Fpair A₁ A₂).coeff j := by
  refine ⟨C (A₁.1 - A₂.1) * (Fpair A₃ A₂).coeff j, ?_⟩
  rw [Ftriple_coeff, Fpair_coeff, Fpair_coeff, Fpair_coeff]
  simp only [map_sub]
  ring

private theorem Ftriple_dvd_h2 {R : Type*} [CommRing R] (A₁ A₂ A₃ : R × R × R) (j : ℕ) :
    hPoly A₂.1 ∣ (Ftriple A₁ A₂ A₃).coeff j -
      (C (A₁.1 - A₃.1) * hPoly A₃.1) * (Fpair A₁ A₂).coeff j := by
  refine ⟨-(C (A₁.1 - A₂.1) * (Fpair A₁ A₃).coeff j), ?_⟩
  rw [Ftriple_coeff]
  ring

/-! ### Shifted polynomials for the collinear case `bᵢ = u aᵢ + l` (Subcases 1b and 1c) -/

private noncomputable def Qshift1 {R : Type*} [CommRing R] (a1 a2 u : R) : R[X][X] :=
  mkCubic
    (C (a1 - a2) * (X - C a1) ^ 2 * (X - C a2) ^ 2 * (X + C (a1 + a2 + 2 * u)))
    (C (a1 - a2) * (X - C a1) * (X - C a2) * (C 2 * X + C (3 * u)))
    (C (a1 - a2) * (C 2 * X + C (-(a1 + a2))))
    0

private noncomputable def Qshift2 {R : Type*} [CommRing R] (a1 a2 a3 u : R) : R[X][X] :=
  C (C (a1 - a3) * hPoly a3) * Qshift1 a1 a2 u -
    C (C (a1 - a2) * hPoly a2) * Qshift1 a1 a3 u

private noncomputable def Fshift1 {R : Type*} [CommRing R] (a1 a2 d1 d2 u : R) : R[X][X] :=
  C (C (d1 - d2) * hPoly a1 * hPoly a2) + X * Qshift1 a1 a2 u

private noncomputable def Fshift2 {R : Type*} [CommRing R] (a1 a2 a3 d1 d2 d3 u : R) : R[X][X] :=
  C (C (a1 - a3) * hPoly a3) * Fshift1 a1 a2 d1 d2 u -
    C (C (a1 - a2) * hPoly a2) * Fshift1 a1 a3 d1 d3 u

private theorem evalXY_Fshift1 {R : Type*} [CommRing R] (a1 a2 d1 d2 u l x e : R) :
    evalXY x e (Fshift1 a1 a2 d1 d2 u) =
      evalXY x (u * x + l + e)
        (Fpair (a1, u * a1 + l, Fpoly a1 u + d1) (a2, u * a2 + l, Fpoly a2 u + d2)) := by
  simp only [Fshift1, Qshift1, Fpair, Npoly, hPoly, Fpoly, evalXY_add, evalXY_sub, evalXY_mul,
    evalXY_C, evalXY_X, evalXY_mkCubic, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
    eval_one, eval_zero]
  ring

private theorem evalXY_Fshift2 {R : Type*} [CommRing R] (a1 a2 a3 d1 d2 d3 u l x e : R) :
    evalXY x e (Fshift2 a1 a2 a3 d1 d2 d3 u) =
      evalXY x (u * x + l + e)
        (Ftriple (a1, u * a1 + l, Fpoly a1 u + d1) (a2, u * a2 + l, Fpoly a2 u + d2)
          (a3, u * a3 + l, Fpoly a3 u + d3)) := by
  simp only [Fshift2, Ftriple, evalXY_sub, evalXY_mul, evalXY_C,
    evalXY_Fshift1 _ _ _ _ _ l]

private theorem Qshift2_coeffs {R : Type*} [CommRing R] (a1 a2 a3 u : R) :
    let V := (a1 - a2) * (a1 - a3) * (a2 - a3)
    Qshift2 a1 a2 a3 u = mkCubic
      (C V * hPoly a1 * hPoly a2 * hPoly a3)
      (C V * (X - C a1) * (X - C a2) * (X - C a3) * (C 2 * X + C (3 * u)))
      (C V * (C 3 * X ^ 2 + C (-2 * (a1 + a2 + a3)) * X + C (a1 * a2 + a1 * a3 + a2 * a3)))
      0 := by
  intro V
  apply Polynomial.ext
  intro j
  simp only [Qshift2, Qshift1, coeff_sub, coeff_C_mul]
  match j with
  | 0 => simp only [mkCubic_coeff_0, hPoly, V, map_add, map_sub, map_mul, map_ofNat]; ring
  | 1 => simp only [mkCubic_coeff_1, hPoly, V, map_add, map_sub, map_mul]; ring
  | 2 => simp only [mkCubic_coeff_2, hPoly, V, map_add, map_sub, map_mul, map_neg, map_ofNat]; ring
  | 3 => simp only [mkCubic_coeff_3, mul_zero, sub_self]
  | k + 4 => simp only [mkCubic_coeff_ge4 _ _ _ _ (by omega : 4 ≤ k + 4), mul_zero, sub_self]

private theorem Qshift2_dvd_h1 {R : Type*} [CommRing R] (a1 a2 a3 u : R) (j : ℕ) :
    hPoly a1 ∣ (Qshift2 a1 a2 a3 u).coeff j -
      (C (a2 - a3) * hPoly a3) * (Qshift1 a1 a2 u).coeff j := by
  refine ⟨C (a1 - a2) * (Qshift1 a3 a2 u).coeff j, ?_⟩
  simp only [Qshift2, coeff_sub, coeff_C_mul]
  match j with
  | 0 => simp only [Qshift1, mkCubic_coeff_0, hPoly, map_add, map_sub, map_mul, map_ofNat]; ring
  | 1 => simp only [Qshift1, mkCubic_coeff_1, hPoly, map_sub, map_mul]; ring
  | 2 => simp only [Qshift1, mkCubic_coeff_2, hPoly, map_add, map_sub, map_mul, map_neg, map_ofNat]; ring
  | 3 => simp [Qshift1]
  | k + 4 => simp [Qshift1, mkCubic_coeff_ge4 _ _ _ _ (by omega : 4 ≤ k + 4)]

private theorem Qshift2_dvd_h2 {R : Type*} [CommRing R] (a1 a2 a3 u : R) (j : ℕ) :
    hPoly a2 ∣ (Qshift2 a1 a2 a3 u).coeff j -
      (C (a1 - a3) * hPoly a3) * (Qshift1 a1 a2 u).coeff j := by
  refine ⟨-(C (a1 - a2) * (Qshift1 a1 a3 u).coeff j), ?_⟩
  simp only [Qshift2, coeff_sub, coeff_C_mul]; ring

private theorem Fshift2_eq {R : Type*} [CommRing R] (a1 a2 a3 d1 d2 d3 u : R) :
    let Δd := a1 * d2 - a1 * d3 - a2 * d1 + a2 * d3 + a3 * d1 - a3 * d2
    Fshift2 a1 a2 a3 d1 d2 d3 u =
      C (C (-Δd) * hPoly a1 * hPoly a2 * hPoly a3) + X * Qshift2 a1 a2 a3 u := by
  intro Δd
  have h0 : C (a1 - a3) * hPoly a3 * (C (d1 - d2) * hPoly a1 * hPoly a2) -
      C (a1 - a2) * hPoly a2 * (C (d1 - d3) * hPoly a1 * hPoly a3) =
      C (-Δd) * hPoly a1 * hPoly a2 * hPoly a3 := by
    simp only [Δd, map_add, map_sub, map_mul, map_neg]; ring
  simp only [Fshift2, Fshift1, Qshift2]
  calc
    C (C (a1 - a3) * hPoly a3) * (C (C (d1 - d2) * hPoly a1 * hPoly a2) + X * Qshift1 a1 a2 u) -
        C (C (a1 - a2) * hPoly a2) *
          (C (C (d1 - d3) * hPoly a1 * hPoly a3) + X * Qshift1 a1 a3 u)
        = C (C (a1 - a3) * hPoly a3 * (C (d1 - d2) * hPoly a1 * hPoly a2) -
            C (a1 - a2) * hPoly a2 * (C (d1 - d3) * hPoly a1 * hPoly a3)) +
          X * (C (C (a1 - a3) * hPoly a3) * Qshift1 a1 a2 u -
            C (C (a1 - a2) * hPoly a2) * Qshift1 a1 a3 u) := by
          simp only [map_sub, map_mul]; ring
    _ = _ := by rw [h0]

private theorem Qshift1_top {R : Type*} [CommRing R] (a1 a2 u : R) :
    HasLead ((Qshift1 a1 a2 u).coeff 0) 5 (a1 - a2) ∧
    HasLead ((Qshift1 a1 a2 u).coeff 1) 3 (2 * (a1 - a2)) ∧
    HasLead ((Qshift1 a1 a2 u).coeff 2) 1 (2 * (a1 - a2)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Qshift1, mkCubic_coeff_0]
    have h1 := ((hPoly_hasLead a1).C_mul (a1 - a2)).mul (hPoly_hasLead a2)
    have h2 : HasLead (X + C (a1 + a2 + 2 * u)) 1 1 :=
      (hasLead_linear 1 (a1 + a2 + 2 * u)).congr_p (by simp)
    simpa [hPoly] using (h1.mul h2).congr_r (by ring)
  · simp only [Qshift1, mkCubic_coeff_1]
    have h1 := ((hasLead_X_sub_C a1).C_mul (a1 - a2)).mul (hasLead_X_sub_C a2)
    simpa using (h1.mul (hasLead_linear 2 (3 * u))).congr_r (by ring)
  · simp only [Qshift1, mkCubic_coeff_2]
    exact ((hasLead_linear 2 (-(a1 + a2))).C_mul (a1 - a2)).congr_r (by ring)

private theorem Qshift2_top {R : Type*} [CommRing R] (a1 a2 a3 u : R) :
    let V := (a1 - a2) * (a1 - a3) * (a2 - a3)
    HasLead ((Qshift2 a1 a2 a3 u).coeff 0) 6 V ∧
    HasLead ((Qshift2 a1 a2 a3 u).coeff 1) 4 (2 * V) ∧
    HasLead ((Qshift2 a1 a2 a3 u).coeff 2) 2 (3 * V) := by
  intro V
  rw [Qshift2_coeffs]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mkCubic_coeff_0]
    exact ((((hPoly_hasLead a1).C_mul V).mul (hPoly_hasLead a2)).mul
      (hPoly_hasLead a3)).congr_r (by ring)
  · simp only [mkCubic_coeff_1]
    exact (((((hasLead_X_sub_C a1).C_mul V).mul (hasLead_X_sub_C a2)).mul
      (hasLead_X_sub_C a3)).mul (hasLead_linear 2 (3 * u))).congr_r (by ring)
  · simp only [mkCubic_coeff_2]
    exact ((hasLead_quad 3 _ _).C_mul V).congr_r (by ring)

private theorem Qshift1_natDegree_le {R : Type*} [CommRing R] (a1 a2 u : R) :
    (Qshift1 a1 a2 u).natDegree ≤ 2 := mkCubic_natDegree_le_two _ _ _

private theorem Qshift2_natDegree_le {R : Type*} [CommRing R] (a1 a2 a3 u : R) :
    (Qshift2 a1 a2 a3 u).natDegree ≤ 2 := by
  rw [Qshift2_coeffs]; exact mkCubic_natDegree_le_two _ _ _

private theorem Qshift1_wdeg {R : Type*} [CommRing R] (a1 a2 u : R) :
    HasWeightedDeg (Qshift1 a1 a2 u) 5 := by
  obtain ⟨h0, h1, h2⟩ := Qshift1_top a1 a2 u
  exact hasWeightedDeg_of_le3 ((Qshift1_natDegree_le a1 a2 u).trans (by omega)) h0.1
    (Or.inr (by have := h1.1; omega))
    (Or.inr (by have := h2.1; omega))
    (Or.inl (by simp [Qshift1]))

private theorem Qshift2_wdeg {R : Type*} [CommRing R] (a1 a2 a3 u : R) :
    HasWeightedDeg (Qshift2 a1 a2 a3 u) 6 := by
  obtain ⟨h0, h1, h2⟩ := Qshift2_top a1 a2 a3 u
  exact hasWeightedDeg_of_le3 ((Qshift2_natDegree_le a1 a2 a3 u).trans (by omega)) h0.1
    (Or.inr (by have := h1.1; omega))
    (Or.inr (by have := h2.1; omega))
    (Or.inl (coeff_eq_zero_of_natDegree_lt ((Qshift2_natDegree_le a1 a2 a3 u).trans_lt (by omega))))

private theorem Fshift1_natDegree_le {R : Type*} [CommRing R] (a1 a2 d1 d2 u : R) :
    (Fshift1 a1 a2 d1 d2 u).natDegree ≤ 3 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    simp only [Fshift1, coeff_add, coeff_C, show j ≠ 0 by omega, ↓reduceIte, zero_add]
    rw [show j = (j - 1) + 1 by omega, coeff_X_mul]
    exact coeff_eq_zero_of_natDegree_lt ((Qshift1_natDegree_le a1 a2 u).trans_lt (by omega))

private theorem Fshift2_natDegree_le {R : Type*} [CommRing R] (a1 a2 a3 d1 d2 d3 u : R) :
    (Fshift2 a1 a2 a3 d1 d2 d3 u).natDegree ≤ 3 := by
  rw [Fshift2_eq]
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  simp only [coeff_add, coeff_C, show j ≠ 0 by omega, ↓reduceIte, zero_add]
  rw [show j = (j - 1) + 1 by omega, coeff_X_mul]
  exact coeff_eq_zero_of_natDegree_lt ((Qshift2_natDegree_le a1 a2 a3 u).trans_lt (by omega))

private theorem Fshift1_wdeg {R : Type*} [CommRing R] (a1 a2 d1 d2 u : R) :
    HasWeightedDeg (Fshift1 a1 a2 d1 d2 u) 7 := by
  have h0 : HasLead (C (d1 - d2) * hPoly a1 * hPoly a2) 4 (d1 - d2) :=
    (((hPoly_hasLead a1).C_mul (d1 - d2)).mul (hPoly_hasLead a2)).congr_r (by ring)
  exact (hasWeightedDeg_C (h0.1.trans (by omega))).add
    ((hasWeightedDeg_X le_rfl).mul (Qshift1_wdeg a1 a2 u))

private theorem Fshift2_wdeg {R : Type*} [CommRing R] (a1 a2 a3 d1 d2 d3 u : R) :
    HasWeightedDeg (Fshift2 a1 a2 a3 d1 d2 d3 u) 8 := by
  rw [Fshift2_eq]
  have h0 : (C (-(a1 * d2 - a1 * d3 - a2 * d1 + a2 * d3 + a3 * d1 - a3 * d2)) *
      hPoly a1 * hPoly a2 * hPoly a3).natDegree ≤ 6 :=
    ((((hPoly_hasLead a1).C_mul _).mul (hPoly_hasLead a2)).mul (hPoly_hasLead a3)).1
  exact (hasWeightedDeg_C (h0.trans (by omega))).add
    ((hasWeightedDeg_X le_rfl).mul (Qshift2_wdeg a1 a2 a3 u))

private theorem Fshift_dvd_h1_h2 {R : Type*} [CommRing R] (a1 a2 a3 d1 d2 d3 u : R) :
    (∀ j, hPoly a1 ∣ (Fshift2 a1 a2 a3 d1 d2 d3 u).coeff j -
        (C (a2 - a3) * hPoly a3) * (Fshift1 a1 a2 d1 d2 u).coeff j) ∧
    (∀ j, hPoly a2 ∣ (Fshift2 a1 a2 a3 d1 d2 d3 u).coeff j -
        (C (a1 - a3) * hPoly a3) * (Fshift1 a1 a2 d1 d2 u).coeff j) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rcases Qshift2_dvd_h1 a1 a2 a3 u (j - 1) with ⟨q, hq⟩
    rw [Fshift2_eq]
    cases j with
    | zero =>
      refine ⟨C (-(a1 * d2 - a1 * d3 - a2 * d1 + a2 * d3 + a3 * d1 - a3 * d2)) *
        hPoly a2 * hPoly a3 - C (a2 - a3) * hPoly a3 * (C (d1 - d2) * hPoly a2), ?_⟩
      simp only [Fshift1, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]; ring
    | succ k =>
      refine ⟨q, ?_⟩
      simp only [Fshift1, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
      simpa using hq
  · refine ⟨-(C (a1 - a2) * (Fshift1 a1 a3 d1 d3 u).coeff j), ?_⟩
    simp only [Fshift2, coeff_sub, coeff_C_mul]; ring

/-! ### Helper for Case 1b: excluding a common factor when `bᵢ = u aᵢ + l` and `dᵢ` not all equal -/

private theorem X_pow_dvd_of_mul_dvd {K : Type*} [Field K] {n : ℕ} {p q : K[X]}
    (hq : q.eval 0 ≠ 0) (hdvd : X ^ n ∣ p * q) : X ^ n ∣ p := by
  have hcop : IsCoprime (X : K[X]) q := by
    refine (irreducible_X).coprime_iff_not_dvd.mpr ?_
    rwa [Polynomial.X_dvd_iff, coeff_zero_eq_eval_zero]
  exact hcop.pow_left.dvd_of_dvd_mul_right hdvd

private theorem Fshift_isCoprime_of_d_ne {K : Type*} [Field K] [CharP K 7]
    (a1 a2 a3 d1 d2 d3 u : K) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (hd : ¬ (d1 = d2 ∧ d1 = d3)) :
    IsCoprime
      ((wrev 7 (Fshift1 a1 a2 d1 d2 u)).map (algebraMap K[X] (FractionRing K[X])))
      ((wrev 8 (Fshift2 a1 a2 a3 d1 d2 d3 u)).map (algebraMap K[X] (FractionRing K[X]))) := by
  set W1 := wrev 7 (Fshift1 a1 a2 d1 d2 u)
  set W2 := wrev 8 (Fshift2 a1 a2 a3 d1 d2 d3 u)
  set V := (a1 - a2) * (a1 - a3) * (a2 - a3)
  set Δd := a1 * d2 - a1 * d3 - a2 * d1 + a2 * d3 + a3 * d1 - a3 * d2
  have h12' : a1 - a2 ≠ 0 := sub_ne_zero.mpr h12
  have hV' : V ≠ 0 := mul_ne_zero (mul_ne_zero h12' (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h23)
  have h2' : (2 : K) ≠ 0 := two_ne_zero_seven
  obtain ⟨q10, q11, q12⟩ := Qshift1_top a1 a2 u
  obtain ⟨q20, q21, q22⟩ := Qshift2_top a1 a2 a3 u
  have hW1_deg : W1.natDegree ≤ 3 := wrev_natDegree_le 7 3 (Fshift1_natDegree_le _ _ _ _ _)
  have hW2_deg : W2.natDegree ≤ 3 := wrev_natDegree_le 8 3 (Fshift2_natDegree_le _ _ _ _ _ _ _)
  have hW1_c1 : (W1.coeff 1).eval 0 = a1 - a2 := by
    rw [wrev_coeff_eval_zero]
    simpa [Fshift1] using q10.2
  have hW1_c3 : (W1.coeff 3).eval 0 = 2 * (a1 - a2) := by
    rw [wrev_coeff_eval_zero]
    simpa [Fshift1] using q12.2
  have hW2_c1 : (W2.coeff 1).eval 0 = V := by
    rw [wrev_coeff_eval_zero, Fshift2_eq]
    simpa using q20.2
  have hW1_0 : W1.map (evalRingHom 0) = C (a1 - a2) * (X * Qpoly K) := by
    have hc0 : (C (d1 - d2) * hPoly a1 * hPoly a2).natDegree ≤ 4 :=
      (((hPoly_hasLead a1).C_mul _).mul (hPoly_hasLead a2)).1
    rw [wrev_map_eq_mkCubic (Fshift1_natDegree_le _ _ _ _ _)
      (r0 := 0) (r1 := a1 - a2) (r2 := 2 * (a1 - a2)) (r3 := 2 * (a1 - a2))
      (by simp only [Fshift1, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
          exact coeff_eq_zero_of_natDegree_lt (hc0.trans_lt (by omega)))
      (by simp [Fshift1, q10.2])
      (by simp [Fshift1, q11.2])
      (by simp [Fshift1, q12.2])]
    simp only [mkCubic, Qpoly, map_mul, map_ofNat, map_zero]
    ring
  have hW2_0 : W2.map (evalRingHom 0) = C V * (X * Rpoly K) := by
    have hc0 : (C (-Δd) * hPoly a1 * hPoly a2 * hPoly a3).natDegree ≤ 6 :=
      ((((hPoly_hasLead a1).C_mul _).mul (hPoly_hasLead a2)).mul (hPoly_hasLead a3)).1
    rw [wrev_map_eq_mkCubic (Fshift2_natDegree_le _ _ _ _ _ _ _)
      (r0 := 0) (r1 := V) (r2 := 2 * V) (r3 := 3 * V)
      (by simp only [Fshift2_eq, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
          exact coeff_eq_zero_of_natDegree_lt (hc0.trans_lt (by omega)))
      (by simp [Fshift2_eq]; exact q20.2)
      (by simp [Fshift2_eq]; exact q21.2)
      (by simp [Fshift2_eq]; exact q22.2)]
    simp only [mkCubic, Rpoly, map_mul, map_ofNat, map_zero]
    ring
  by_contra hnc
  rcases exists_common_dvd_of_not_isCoprime_frac hW1_deg
    (by rw [hW1_c3]; exact mul_ne_zero h2' h12') hnc with ⟨d, hd_deg, hdlc, hdW1, hdW2⟩
  set d0 := d.map (evalRingHom 0)
  have hd0_deg : d0.natDegree = d.natDegree :=
    le_antisymm natDegree_map_le (le_natDegree_of_ne_zero (by rw [coeff_map]; exact hdlc))
  have hd0_1 : d0 ∣ X * Qpoly K := by
    have := Polynomial.map_dvd (evalRingHom 0) hdW1
    rw [hW1_0] at this
    exact this.trans ⟨C (a1 - a2)⁻¹, by rw [mul_comm (C _), mul_assoc, ← map_mul,
      mul_inv_cancel₀ h12', map_one, mul_one]⟩
  have hd0_2 : d0 ∣ X * Rpoly K := by
    have := Polynomial.map_dvd (evalRingHom 0) hdW2
    rw [hW2_0] at this
    exact this.trans ⟨C V⁻¹, by rw [mul_comm (C _), mul_assoc, ← map_mul,
      mul_inv_cancel₀ hV', map_one, mul_one]⟩
  -- Hence `d0 ∣ X` since `Qpoly` and `Rpoly` are coprime.
  rcases isCoprime_Qpoly_Rpoly K with ⟨uQ, uR, huQR⟩
  have hd0_X : d0 ∣ X := by
    have : X = uQ * (X * Qpoly K) + uR * (X * Rpoly K) := by
      calc X = X * (uQ * Qpoly K + uR * Rpoly K) := by rw [huQR, mul_one]
        _ = uQ * (X * Qpoly K) + uR * (X * Rpoly K) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hd0_1 _) (dvd_mul_of_dvd_right hd0_2 _)
  have hd0_le1 : d0.natDegree ≤ 1 := (natDegree_le_of_dvd hd0_X X_ne_zero).trans (by simp)
  have hd_eq1 : d.natDegree = 1 := by omega
  set α : K[X] := d.coeff 1
  set β : K[X] := -(d.coeff 0)
  have hα0 : α.eval 0 ≠ 0 := by
    change (d.coeff 1).eval 0 ≠ 0; rwa [← hd_eq1]
  have hα_ne : α ≠ 0 := fun h => hα0 (by simp [h])
  have hβ0 : β.eval 0 = 0 := by
    have hd0_eq1 : d0.natDegree = 1 := by omega
    rcases hd0_X with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; exact X_ne_zero hc
    have hc_deg : c.natDegree = 0 := by
      have hd0_ne : d0 ≠ 0 := fun h => by rw [h, zero_mul] at hc; exact X_ne_zero hc
      have := congr_arg natDegree hc
      rw [natDegree_X, natDegree_mul hd0_ne hc_ne, hd0_eq1] at this
      omega
    have hc0 : X.coeff 0 = d0.coeff 0 * c.coeff 0 := by
      rw [hc, mul_coeff_zero]
    have hcc : c.coeff 0 ≠ 0 := fun h => hc_ne (by rw [eq_C_of_natDegree_eq_zero hc_deg, h, map_zero])
    have hd00 : d0.coeff 0 = 0 := (mul_eq_zero.mp (by simpa using hc0.symm)).resolve_right hcc
    simp only [d0, coeff_map, coe_evalRingHom] at hd00
    simp [β, hd00]
  have hd_eq : d = C α * X - C β := by
    have := eq_X_add_C_of_natDegree_le_one (le_of_eq hd_eq1)
    rw [this]; simp [α, β, sub_eq_add_neg]
  rw [hd_eq] at hdW1 hdW2
  have heq1 := homog3_eq_zero_of_linear_dvd hα_ne hW1_deg hdW1
  have heq2 := homog3_eq_zero_of_linear_dvd hα_ne hW2_deg hdW2
  have hW1_c0_dvd : X ^ 3 ∣ W1.coeff 0 := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [wrev_coeff]
    simp only [mul_zero, Nat.sub_zero, Nat.zero_le, ↓reduceIte, revPoly_coeff,
      show k ≤ 7 by omega, Fshift1, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
    have hc0 : (C (d1 - d2) * hPoly a1 * hPoly a2).natDegree ≤ 4 :=
      (((hPoly_hasLead a1).C_mul _).mul (hPoly_hasLead a2)).1
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hβ_dvd3 : X ^ 3 ∣ β := by
    refine X_pow_dvd_of_mul_dvd (q := W1.coeff 1 * α ^ 2 + W1.coeff 2 * α * β + W1.coeff 3 * β ^ 2)
      ?_ ?_
    · simp only [eval_add, eval_mul, eval_pow, hW1_c1, hβ0, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact mul_ne_zero h12' (pow_ne_zero 2 hα0)
    · have : β * (W1.coeff 1 * α ^ 2 + W1.coeff 2 * α * β + W1.coeff 3 * β ^ 2) =
          -(W1.coeff 0 * α ^ 3) := by linear_combination heq1
      rw [this]
      exact (dvd_mul_of_dvd_left hW1_c0_dvd _).neg_right
  have hW2_c0_low : ∀ k < 2, (W2.coeff 0).coeff k = 0 := by
    intro k hk
    rw [wrev_coeff]
    simp only [mul_zero, Nat.sub_zero, Nat.zero_le, ↓reduceIte, revPoly_coeff,
      show k ≤ 8 by omega, Fshift2_eq, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
    have hc0 : (C (-Δd) * hPoly a1 * hPoly a2 * hPoly a3).natDegree ≤ 6 :=
      ((((hPoly_hasLead a1).C_mul _).mul (hPoly_hasLead a2)).mul (hPoly_hasLead a3)).1
    change (C (-Δd) * hPoly a1 * hPoly a2 * hPoly a3).coeff (8 - k) = 0
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hW2_c0_2 : (W2.coeff 0).coeff 2 = -Δd := by
    rw [wrev_coeff]
    simp only [mul_zero, Nat.sub_zero, Nat.zero_le, ↓reduceIte, revPoly_coeff,
      show (2 : ℕ) ≤ 8 by omega, show (8 : ℕ) - 2 = 6 by omega, Fshift2_eq, coeff_add,
      coeff_C_zero, coeff_X_mul_zero, add_zero]
    exact ((((hPoly_hasLead a1).C_mul (-Δd)).mul (hPoly_hasLead a2)).mul
      (hPoly_hasLead a3)).congr_r (by ring) |>.2
  have hΔd0 : Δd = 0 := by
    have hdvd : X ^ 3 ∣ W2.coeff 0 * α ^ 3 := by
      have : W2.coeff 0 * α ^ 3 =
          -(β * (W2.coeff 1 * α ^ 2 + W2.coeff 2 * α * β + W2.coeff 3 * β ^ 2)) := by
        linear_combination heq2
      rw [this]
      exact (dvd_mul_of_dvd_left hβ_dvd3 _).neg_right
    have hc2 := Polynomial.X_pow_dvd_iff.mp hdvd 2 (by omega)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      show Finset.antidiagonal (0 : ℕ) = {(0, 0)} from rfl, Finset.sum_singleton] at hc2
    change (W2.coeff 0).coeff 0 * (α ^ 3).coeff 2 +
        ((W2.coeff 0).coeff 1 * (α ^ 3).coeff 1 + (W2.coeff 0).coeff 2 * (α ^ 3).coeff 0) = 0 at hc2
    rw [hW2_c0_low 0 (by omega), hW2_c0_low 1 (by omega), hW2_c0_2,
      coeff_zero_eq_eval_zero, eval_pow] at hc2
    have : Δd * (α.eval 0) ^ 3 = 0 := by linear_combination -hc2
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 hα0)
  have hW2_c0_zero : W2.coeff 0 = 0 := by
    have hF0 : (Fshift2 a1 a2 a3 d1 d2 d3 u).coeff 0 = 0 := by
      rw [Fshift2_eq]
      change (C (C (-Δd) * hPoly a1 * hPoly a2 * hPoly a3) + X * Qshift2 a1 a2 a3 u).coeff 0 = 0
      simp [hΔd0]
    rw [wrev_coeff]
    simp only [mul_zero, Nat.sub_zero, Nat.zero_le, ↓reduceIte, hF0, revPoly_zero]
  have hβ_zero : β = 0 := by
    have hfac : β * (W2.coeff 1 * α ^ 2 + W2.coeff 2 * α * β + W2.coeff 3 * β ^ 2) = 0 := by
      rw [hW2_c0_zero, zero_mul, zero_add] at heq2
      linear_combination heq2
    refine (mul_eq_zero.mp hfac).resolve_right fun hq0 => ?_
    have := congr_arg (eval 0) hq0
    simp only [eval_add, eval_mul, eval_pow, eval_zero, hW2_c1, hβ0, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero] at this
    exact mul_ne_zero hV' (pow_ne_zero 2 hα0) this
  have hW1_c0_zero : W1.coeff 0 = 0 := by
    rw [hβ_zero] at heq1
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at heq1
    exact (mul_eq_zero.mp heq1).resolve_right (pow_ne_zero 3 hα_ne)
  have hd12 : d1 = d2 := by
    have h3 := congr_arg (fun p : K[X] => p.coeff 3) hW1_c0_zero
    rw [wrev_coeff] at h3
    simp only [mul_zero, Nat.sub_zero, Nat.zero_le, ↓reduceIte, revPoly_coeff,
      show (3 : ℕ) ≤ 7 by omega, show (7 : ℕ) - 3 = 4 by omega, Fshift1, coeff_add,
      coeff_C_zero, coeff_X_mul_zero, add_zero, coeff_zero] at h3
    have hlead : (C (d1 - d2) * hPoly a1 * hPoly a2).coeff 4 = d1 - d2 :=
      (((hPoly_hasLead a1).C_mul (d1 - d2)).mul (hPoly_hasLead a2)).congr_r (by ring) |>.2
    exact sub_eq_zero.mp (hlead.symm.trans h3)
  have hd13 : d1 = d3 := by
    have : (a1 - a2) * (d1 - d3) = Δd := by dsimp [Δd]; rw [hd12]; ring
    rw [hΔd0] at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h12')
  exact hd ⟨hd12, hd13⟩

/-! ### Case 1: pairwise distinct first coordinates `a₁, a₂, a₃` -/

private theorem card_le_case1 {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP k 7]
    (h_ns : ¬ IsSquare (-1 : k))
    (A₁ A₂ A₃ : k × k × k) (h12 : A₁.1 ≠ A₂.1) (h13 : A₁.1 ≠ A₃.1) (h23 : A₂.1 ≠ A₃.1)
    (T : Finset (K × K × K))
    (hT : ∀ p ∈ T, IsAdmissible (mapTriple (algebraMap k K) A₁)
      (mapTriple (algebraMap k K) A₂) (mapTriple (algebraMap k K) A₃) p) :
    T.card ≤ 15 := by
  classical
  let ι := algebraMap k K
  have hι : Function.Injective ι := RingHom.injective ι
  have : CharP K 7 := charP_of_injective_algebraMap hι 7
  have h2' : (2 : K) ≠ 0 := two_ne_zero_seven
  set P₁ := mapTriple ι A₁
  set P₂ := mapTriple ι A₂
  set P₃ := mapTriple ι A₃
  have hp12 : P₁.1 ≠ P₂.1 := fun h => h12 (hι h)
  have hp13 : P₁.1 ≠ P₃.1 := fun h => h13 (hι h)
  have hp23 : P₂.1 ≠ P₃.1 := fun h => h23 (hι h)
  set Txy : Finset (K × K) := T.image (fun p => (p.1, p.2.1))
  have hTxy_card : Txy.card = T.card := isAdmissible_proj_card P₁ P₂ P₃ T hT
  have hTxy_mem : ∀ q ∈ Txy, ∃ z : K, IsAdmissible P₁ P₂ P₃ (q.1, q.2, z) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact ⟨p.2.2, hT p hp⟩
  have hfibre3 : ∀ x₀ : K, (Txy.filter (fun q => q.1 = x₀)).card ≤ 3 := by
    intro x₀
    by_cases h1 : (2 * (P₁.1 - P₂.1)) * x₀ + (P₂.1 ^ 2 - P₁.1 ^ 2) ≠ 0
    · refine card_fibre_le_of_cubic Txy x₀ 3 ((Fpair P₁ P₂).map (evalRingHom x₀)) ?_
        (natDegree_map_le.trans (Fpair_natDegree_le P₁ P₂)) fun y hy => ?_
      · intro h0
        have := congr_arg (fun p : K[X] => p.coeff 3) h0
        rw [coeff_map, coe_evalRingHom, Fpair_coeff3_eq] at this
        simpa using h1 (by simpa [eval_add, eval_mul, eval_C, eval_X] using this)
      · rcases hTxy_mem (x₀, y) hy with ⟨z, hz⟩
        obtain ⟨_, hc1, hc2, _⟩ := (isAdmissible_iff_cleared P₁ P₂ P₃ _).mp hz
        rw [← evalXY_eq_eval_map]
        exact evalXY_Fpair hc1 hc2
    · push Not at h1
      have h2 : (2 * (P₁.1 - P₃.1)) * x₀ + (P₃.1 ^ 2 - P₁.1 ^ 2) ≠ 0 := by
        intro h2
        have e1 : 2 * x₀ = P₁.1 + P₂.1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (show (P₁.1 - P₂.1) * (2 * x₀ - (P₁.1 + P₂.1)) = 0 by
            linear_combination h1)).resolve_left (sub_ne_zero.mpr hp12))
        have e2 : 2 * x₀ = P₁.1 + P₃.1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (show (P₁.1 - P₃.1) * (2 * x₀ - (P₁.1 + P₃.1)) = 0 by
            linear_combination h2)).resolve_left (sub_ne_zero.mpr hp13))
        exact hp23 (by linear_combination e2 - e1)
      refine card_fibre_le_of_cubic Txy x₀ 3 ((Fpair P₁ P₃).map (evalRingHom x₀)) ?_
        (natDegree_map_le.trans (Fpair_natDegree_le P₁ P₃)) fun y hy => ?_
      · intro h0
        have := congr_arg (fun p : K[X] => p.coeff 3) h0
        rw [coeff_map, coe_evalRingHom, Fpair_coeff3_eq] at this
        exact h2 (by simpa [eval_add, eval_mul, eval_C, eval_X] using this)
      · rcases hTxy_mem (x₀, y) hy with ⟨z, hz⟩
        obtain ⟨_, hc1, _, hc3⟩ := (isAdmissible_iff_cleared P₁ P₂ P₃ _).mp hz
        rw [← evalXY_eq_eval_map]
        exact evalXY_Fpair hc1 hc3
  have hcop_h : IsCoprime (hPoly P₁.1) (hPoly P₂.1) :=
    (isCoprime_X_sub_C_of_ne hp12).pow
  -- Check collinearity of `(aᵢ, bᵢ)` over `k`.
  set Δbk : k := A₁.1 * A₂.2.1 - A₁.1 * A₃.2.1 - A₂.1 * A₁.2.1 +
    A₂.1 * A₃.2.1 + A₃.1 * A₁.2.1 - A₃.1 * A₂.2.1
  by_cases hΔb : Δbk ≠ 0
  · -- Subcase 1a: non-collinear `(aᵢ, bᵢ)`.
    set Vk : k := (A₁.1 - A₂.1) * (A₁.1 - A₃.1) * (A₂.1 - A₃.1)
    have hVk : Vk ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h23)
    set Bk : k := -Δbk / Vk
    have hBk0 : Bk ≠ 0 := div_ne_zero (neg_ne_zero.mpr hΔb) hVk
    set F₁ := Fpair P₁ P₂
    set F₂ := Ftriple P₁ P₂ P₃
    have hF₁_deg3 : F₁.natDegree = 3 :=
      le_antisymm (Fpair_natDegree_le P₁ P₂) (le_natDegree_of_ne_zero fun h0 =>
        mul_ne_zero h2' (sub_ne_zero.mpr hp12) (by
          have := (Fpair_top3 P₁ P₂).2; rw [h0, coeff_zero] at this; exact this.symm))
    have hF₁_ne : F₁ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hF₁_deg3; omega
    have hcop_zero : IsCoprime ((wrev 7 F₁).map (evalRingHom 0))
        ((wrev 8 F₂).map (evalRingHom 0)) := by
      rw [Fpair_wrev_eval_zero, Ftriple_wrev_eval_zero]
      have hlin : C ((P₁.1 - P₂.1) * (P₁.1 - P₃.1) * (P₂.1 - P₃.1)) * X +
          C (P₁.1 * P₂.2.1 - P₁.1 * P₃.2.1 - P₂.1 * P₁.2.1 +
            P₂.1 * P₃.2.1 + P₃.1 * P₁.2.1 - P₃.1 * P₂.2.1) =
          C (ι Vk) * (X - C (ι Bk)) := by
        have hVeq : (P₁.1 - P₂.1) * (P₁.1 - P₃.1) * (P₂.1 - P₃.1) = ι Vk := by
          simp only [P₁, P₂, P₃, mapTriple, Vk, map_mul, map_sub]
        have hDeq : P₁.1 * P₂.2.1 - P₁.1 * P₃.2.1 - P₂.1 * P₁.2.1 +
            P₂.1 * P₃.2.1 + P₃.1 * P₁.2.1 - P₃.1 * P₂.2.1 = -(ι Vk * ι Bk) := by
          have hk : Vk * Bk = -Δbk := mul_div_cancel₀ (-Δbk) hVk
          rw [← map_mul, hk, map_neg, neg_neg]
          simp only [P₁, P₂, P₃, mapTriple, Δbk, map_add, map_sub, map_mul]
        rw [hVeq, hDeq, map_neg, mul_sub]
        rw [← map_mul (f := C)]
        ring
      rw [hlin, mul_assoc]
      refine isCoprime_C_mul_left (sub_ne_zero.mpr hp12)
        (isCoprime_C_mul_right (fun h => hVk ((map_eq_zero_iff ι hι).mp h)) ?_)
      have hB_K : ι Bk ≠ 0 := fun h => hBk0 ((map_eq_zero_iff ι hι).mp h)
      have hQB : 1 + 2 * ι Bk + 2 * (ι Bk) ^ 2 ≠ 0 := by
        have := Q_eval_ne_zero h_ns Bk
        intro h0
        exact this ((map_eq_zero_iff ι hι).mp (by
          simpa only [map_add, map_mul, map_pow, map_one, map_ofNat] using h0))
      exact ((isCoprime_X_sub_C_zero hB_K).mul_right (isCoprime_X_Rpoly K)).mul_left
        ((isCoprime_Qpoly_X_sub_C hQB).mul_right (isCoprime_Qpoly_Rpoly K))
    have hcop_frac := isCoprime_frac_of_wrev (Fpair_wdeg P₁ P₂) (Ftriple_wdeg P₁ P₂ P₃)
      (isCoprime_frac_of_isCoprime_eval_zero (m := 3) (wrev_natDegree_le 7 3 (Fpair_natDegree_le P₁ P₂))
        (by rw [wrev_coeff_eval_zero]
            simp [(Fpair_top3 P₁ P₂).2, h2', sub_ne_zero.mpr hp12])
        hcop_zero)
    have hres_ne : sylvesterRes 3 3 F₁ F₂ ≠ 0 :=
      sylvesterRes_ne_zero_of_isCoprime_frac hF₁_ne hF₁_deg3 (Ftriple_natDegree_le P₁ P₂ P₃) hcop_frac
    have hD_dvd : hPoly P₁.1 ^ 3 * hPoly P₂.1 ^ 3 ∣ sylvesterRes 3 3 F₁ F₂ :=
      hcop_h.pow.mul_dvd (pow_dvd_sylvesterRes_of_sub_mul _ _ (Ftriple_dvd_h1 P₁ P₂ P₃))
        (pow_dvd_sylvesterRes_of_sub_mul _ _ (Ftriple_dvd_h2 P₁ P₂ P₃))
    have hres_deg : (sylvesterRes 3 3 F₁ F₂).natDegree ≤ 27 :=
      sylvesterRes_natDegree_le (Fpair_wdeg P₁ P₂) (Ftriple_wdeg P₁ P₂ P₃)
    have hD_deg : (hPoly P₁.1 ^ 3 * hPoly P₂.1 ^ 3).natDegree = 12 := by
      have hm1 : (hPoly P₁.1 ^ 3).Monic := ((monic_X_sub_C P₁.1).pow 2).pow 3
      have hm2 : (hPoly P₂.1 ^ 3).Monic := ((monic_X_sub_C P₂.1).pow 2).pow 3
      rw [hm1.natDegree_mul hm2, natDegree_pow, natDegree_pow, hPoly, hPoly,
        natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]
    have hbound : Txy.card ≤ (sylvesterRes 3 3 F₁ F₂).natDegree -
        (hPoly P₁.1 ^ 3 * hPoly P₂.1 ^ 3).natDegree :=
      card_common_roots_le (Fpair_natDegree_le P₁ P₂) (Ftriple_natDegree_le P₁ P₂ P₃)
        hres_ne (hPoly P₁.1 ^ 3 * hPoly P₂.1 ^ 3) hD_dvd Txy
      (fun q hq => by
        rcases hTxy_mem q hq with ⟨z, hz⟩
        obtain ⟨_, hc1, hc2, hc3⟩ := (isAdmissible_iff_cleared P₁ P₂ P₃ _).mp hz
        exact ⟨evalXY_Fpair hc1 hc2, evalXY_Ftriple hc1 hc2 hc3⟩)
      (fun q hq => by
        rcases hTxy_mem q hq with ⟨z, hz⟩
        simp only [eval_mul, eval_pow, hPoly, eval_sub, eval_X, eval_C]
        exact mul_ne_zero (pow_ne_zero 3 (pow_ne_zero 2 (sub_ne_zero.mpr hz.1)))
          (pow_ne_zero 3 (pow_ne_zero 2 (sub_ne_zero.mpr hz.2.1))))
      (fun x₀ => (hfibre3 x₀).trans (by omega))
    omega
  · -- Collinear `(aᵢ, bᵢ)`: write `bᵢ = u aᵢ + l` and `cᵢ = Fpoly aᵢ u + dᵢ`.
    push Not at hΔb
    set uk : k := (A₁.2.1 - A₂.2.1) / (A₁.1 - A₂.1)
    set lk : k := A₁.2.1 - uk * A₁.1
    set d1k : k := A₁.2.2 - Fpoly A₁.1 uk
    set d2k : k := A₂.2.2 - Fpoly A₂.1 uk
    set d3k : k := A₃.2.2 - Fpoly A₃.1 uk
    have hb1 : A₁.2.1 = uk * A₁.1 + lk := by simp [lk]
    have hb2 : A₂.2.1 = uk * A₂.1 + lk := by
      have hne : A₁.1 - A₂.1 ≠ 0 := sub_ne_zero.mpr h12
      dsimp only [uk, lk]
      apply mul_left_cancel₀ hne
      have : (A₁.1 - A₂.1) * ((A₁.2.1 - A₂.2.1) / (A₁.1 - A₂.1)) = A₁.2.1 - A₂.2.1 :=
        mul_div_cancel₀ _ hne
      linear_combination (A₂.1 - A₁.1) * this.symm
    have hb3 : A₃.2.1 = uk * A₃.1 + lk := by
      have hne : A₁.1 - A₂.1 ≠ 0 := sub_ne_zero.mpr h12
      dsimp only [uk, lk]
      apply mul_left_cancel₀ hne
      have : (A₁.1 - A₂.1) * ((A₁.2.1 - A₂.2.1) / (A₁.1 - A₂.1)) = A₁.2.1 - A₂.2.1 :=
        mul_div_cancel₀ _ hne
      linear_combination (A₃.1 - A₁.1) * this.symm - hΔb
    set u := ι uk; set l := ι lk; set d1 := ι d1k; set d2 := ι d2k; set d3 := ι d3k
    have hP1 : P₁ = (P₁.1, u * P₁.1 + l, Fpoly P₁.1 u + d1) := by
      ext
      · rfl
      · change ι A₁.2.1 = u * ι A₁.1 + l; rw [hb1]; simp [u, l]
      · change ι A₁.2.2 = Fpoly (ι A₁.1) u + ι (A₁.2.2 - Fpoly A₁.1 uk)
        simp [Fpoly, u]
    have hP2 : P₂ = (P₂.1, u * P₂.1 + l, Fpoly P₂.1 u + d2) := by
      ext
      · rfl
      · change ι A₂.2.1 = u * ι A₂.1 + l; rw [hb2]; simp [u, l]
      · change ι A₂.2.2 = Fpoly (ι A₂.1) u + ι (A₂.2.2 - Fpoly A₂.1 uk)
        simp [Fpoly, u]
    have hP3 : P₃ = (P₃.1, u * P₃.1 + l, Fpoly P₃.1 u + d3) := by
      ext
      · rfl
      · change ι A₃.2.1 = u * ι A₃.1 + l; rw [hb3]; simp [u, l]
      · change ι A₃.2.2 = Fpoly (ι A₃.1) u + ι (A₃.2.2 - Fpoly A₃.1 uk)
        simp [Fpoly, u]
    let shift : K × K → K × K := fun q => (q.1, q.2 - (u * q.1 + l))
    have hshift_inj : Function.Injective shift := fun q₁ q₂ h => by
      simp only [shift, Prod.mk.injEq] at h
      exact Prod.ext h.1 (by linear_combination h.2 + u * h.1)
    set Te : Finset (K × K) := Txy.image shift
    have hTe_card : Te.card = T.card := by
      rw [Finset.card_image_of_injective _ hshift_inj, hTxy_card]
    have hTe_fib : ∀ x₀ : K, (Te.filter (fun q => q.1 = x₀)).card ≤ 3 := by
      intro x₀
      have hle : (Te.filter (fun q => q.1 = x₀)).card ≤ (Txy.filter (fun q => q.1 = x₀)).card := by
        refine Finset.card_le_card_of_injOn (fun q => (q.1, u * q.1 + l + q.2)) ?_ ?_
        · intro q hq
          simp only [Finset.mem_coe, Finset.mem_filter, Te, Finset.mem_image] at hq ⊢
          rcases hq.1 with ⟨p, hp, rfl⟩
          refine ⟨?_, hq.2⟩
          simpa [shift] using hp
        · intro q₁ _ q₂ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (by linear_combination h.2 - u * h.1)
      exact hle.trans (hfibre3 x₀)
    have hTe_van : ∀ q ∈ Te,
        evalXY q.1 q.2 (Fshift1 P₁.1 P₂.1 d1 d2 u) = 0 ∧
        evalXY q.1 q.2 (Fshift2 P₁.1 P₂.1 P₃.1 d1 d2 d3 u) = 0 ∧
        q.1 ≠ P₁.1 ∧ q.1 ≠ P₂.1 ∧ q.2 ≠ 0 := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases hTxy_mem p hp with ⟨z, hz⟩
      obtain ⟨_, hc1, hc2, hc3⟩ := (isAdmissible_iff_cleared P₁ P₂ P₃ _).mp hz
      have hy : u * p.1 + l + (p.2 - (u * p.1 + l)) = p.2 := by ring
      have he1 : evalXY p.1 (p.2 - (u * p.1 + l)) (Fshift1 P₁.1 P₂.1 d1 d2 u) = 0 := by
        rw [evalXY_Fshift1 _ _ _ _ _ l, hy, ← hP1, ← hP2]; exact evalXY_Fpair hc1 hc2
      have he2 : evalXY p.1 (p.2 - (u * p.1 + l)) (Fshift2 P₁.1 P₂.1 P₃.1 d1 d2 d3 u) = 0 := by
        rw [evalXY_Fshift2 _ _ _ _ _ _ _ l, hy, ← hP1, ← hP2, ← hP3]
        exact evalXY_Ftriple hc1 hc2 hc3
      have hne0 : p.2 - (u * p.1 + l) ≠ 0 := by
        intro h0
        have hp2 : p.2 = u * p.1 + l := sub_eq_zero.mp h0
        apply hz.2.2.2.2.2.2.1
        have hd1 : p.1 - P₁.1 ≠ 0 := sub_ne_zero.mpr hz.1
        have hd2 : p.1 - P₂.1 ≠ 0 := sub_ne_zero.mpr hz.2.1
        have hs1 : slope P₁ p.1 p.2 = u := by
          conv_lhs => rw [hP1]
          simp only [slope, hp2]; field_simp; ring
        have hs2 : slope P₂ p.1 p.2 = u := by
          conv_lhs => rw [hP2]
          simp only [slope, hp2]; field_simp; ring
        exact hs1.trans hs2.symm
      exact ⟨he1, he2, hz.1, hz.2.1, hne0⟩
    by_cases hd : d1 = d2 ∧ d1 = d3
    · -- Subcase 1c: `d1 = d2 = d3`; factor out `E = y - (u x + l)`.
      set Q₁ := Qshift1 P₁.1 P₂.1 u
      set Q₂ := Qshift2 P₁.1 P₂.1 P₃.1 u
      obtain ⟨q10, q11, q12⟩ := Qshift1_top P₁.1 P₂.1 u
      obtain ⟨q20, q21, q22⟩ := Qshift2_top P₁.1 P₂.1 P₃.1 u
      set V := (P₁.1 - P₂.1) * (P₁.1 - P₃.1) * (P₂.1 - P₃.1)
      have hV : V ≠ 0 :=
        mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp12) (sub_ne_zero.mpr hp13)) (sub_ne_zero.mpr hp23)
      have hQ1_deg2 : Q₁.natDegree = 2 :=
        le_antisymm (Qshift1_natDegree_le _ _ _) (le_natDegree_of_ne_zero fun h0 =>
          mul_ne_zero h2' (sub_ne_zero.mpr hp12) (by
            have := q12.2; rw [h0, coeff_zero] at this; exact this.symm))
      have hQ1_ne : Q₁ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hQ1_deg2; omega
      have hQ1_0 : (wrev 5 Q₁).map (evalRingHom 0) = C (P₁.1 - P₂.1) * Qpoly K := by
        rw [wrev_map_eq_mkCubic ((Qshift1_natDegree_le _ _ _).trans (by omega))
          (r0 := P₁.1 - P₂.1) (r1 := 2 * (P₁.1 - P₂.1)) (r2 := 2 * (P₁.1 - P₂.1)) (r3 := 0)
          q10.2 (by simpa [Q₁] using q11.2) (by simpa [Q₁] using q12.2) (by simp)]
        simp only [mkCubic, Qpoly, map_mul, map_ofNat, map_zero]
        ring
      have hQ2_0 : (wrev 6 Q₂).map (evalRingHom 0) = C V * Rpoly K := by
        rw [wrev_map_eq_mkCubic ((Qshift2_natDegree_le _ _ _ _).trans (by omega))
          (r0 := V) (r1 := 2 * V) (r2 := 3 * V) (r3 := 0)
          q20.2 (by simpa [Q₂] using q21.2) (by simpa [Q₂] using q22.2)
          (by simp [Qshift2_coeffs])]
        simp only [mkCubic, Rpoly, map_mul, map_ofNat, map_zero]
        ring
      have hcop_zero : IsCoprime ((wrev 5 Q₁).map (evalRingHom 0))
          ((wrev 6 Q₂).map (evalRingHom 0)) := by
        rw [hQ1_0, hQ2_0]
        exact isCoprime_C_mul_left (sub_ne_zero.mpr hp12)
          (isCoprime_C_mul_right hV (isCoprime_Qpoly_Rpoly K))
      have hcop_frac := isCoprime_frac_of_wrev (Qshift1_wdeg P₁.1 P₂.1 u)
        (Qshift2_wdeg P₁.1 P₂.1 P₃.1 u)
        (isCoprime_frac_of_isCoprime_eval_zero (m := 2) (wrev_natDegree_le 5 2 (Qshift1_natDegree_le _ _ _))
          (by rw [wrev_coeff_eval_zero]
              simp [q12.2, h2', sub_ne_zero.mpr hp12])
          hcop_zero)
      have hres_ne : sylvesterRes 2 2 Q₁ Q₂ ≠ 0 :=
        sylvesterRes_ne_zero_of_isCoprime_frac hQ1_ne hQ1_deg2 (Qshift2_natDegree_le _ _ _ _) hcop_frac
      have hD_dvd : hPoly P₁.1 ^ 2 * hPoly P₂.1 ^ 2 ∣ sylvesterRes 2 2 Q₁ Q₂ :=
        hcop_h.pow.mul_dvd (pow_dvd_sylvesterRes_of_sub_mul _ _ (Qshift2_dvd_h1 P₁.1 P₂.1 P₃.1 u))
          (pow_dvd_sylvesterRes_of_sub_mul _ _ (Qshift2_dvd_h2 P₁.1 P₂.1 P₃.1 u))
      have hres_deg : (sylvesterRes 2 2 Q₁ Q₂).natDegree ≤ 14 :=
        sylvesterRes_natDegree_le (Qshift1_wdeg P₁.1 P₂.1 u) (Qshift2_wdeg P₁.1 P₂.1 P₃.1 u)
      have hD_deg : (hPoly P₁.1 ^ 2 * hPoly P₂.1 ^ 2).natDegree = 8 := by
        have hm1 : (hPoly P₁.1 ^ 2).Monic := ((monic_X_sub_C P₁.1).pow 2).pow 2
        have hm2 : (hPoly P₂.1 ^ 2).Monic := ((monic_X_sub_C P₂.1).pow 2).pow 2
        rw [hm1.natDegree_mul hm2, natDegree_pow, natDegree_pow, hPoly, hPoly,
          natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]
      have hbound : Te.card ≤ (sylvesterRes 2 2 Q₁ Q₂).natDegree -
          (hPoly P₁.1 ^ 2 * hPoly P₂.1 ^ 2).natDegree :=
        card_common_roots_le (Qshift1_natDegree_le _ _ _) (Qshift2_natDegree_le _ _ _ _)
          hres_ne (hPoly P₁.1 ^ 2 * hPoly P₂.1 ^ 2) hD_dvd Te
        (fun q hq => by
          obtain ⟨he1, he2, _, _, hq2⟩ := hTe_van q hq
          have hΔ0 : P₁.1 * d2 - P₁.1 * d3 - P₂.1 * d1 + P₂.1 * d3 + P₃.1 * d1 - P₃.1 * d2 = 0 := by
            rw [← hd.1, ← hd.2]; ring
          rw [Fshift1, hd.1, sub_self, map_zero, zero_mul, zero_mul, map_zero, zero_add,
            evalXY_mul, evalXY_X] at he1
          rw [Fshift2_eq, hΔ0, neg_zero, map_zero, zero_mul, zero_mul, zero_mul, map_zero, zero_add,
            evalXY_mul, evalXY_X] at he2
          exact ⟨(mul_eq_zero.mp he1).resolve_left hq2, (mul_eq_zero.mp he2).resolve_left hq2⟩)
        (fun q hq => by
          obtain ⟨_, _, hq1, hq2, _⟩ := hTe_van q hq
          simp only [eval_mul, eval_pow, hPoly, eval_sub, eval_X, eval_C]
          exact mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 (sub_ne_zero.mpr hq1)))
            (pow_ne_zero 2 (pow_ne_zero 2 (sub_ne_zero.mpr hq2))))
        (fun x₀ => (hTe_fib x₀).trans (by omega))
      omega
    · -- Subcase 1b: collinear `(aᵢ, bᵢ)`, `dᵢ` not all equal.
      set S₁ := Fshift1 P₁.1 P₂.1 d1 d2 u
      set S₂ := Fshift2 P₁.1 P₂.1 P₃.1 d1 d2 d3 u
      obtain ⟨_, _, q12⟩ := Qshift1_top P₁.1 P₂.1 u
      have hS1_deg3 : S₁.natDegree = 3 :=
        le_antisymm (Fshift1_natDegree_le _ _ _ _ _) (le_natDegree_of_ne_zero fun h0 =>
          mul_ne_zero h2' (sub_ne_zero.mpr hp12) (by
            have h := congr_arg (fun p : K[X] => p.coeff 1) h0
            simp only [S₁, Fshift1, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, coeff_zero] at h
            exact q12.2.symm.trans h))
      have hS1_ne : S₁ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hS1_deg3; omega
      have hcop_frac := isCoprime_frac_of_wrev (Fshift1_wdeg P₁.1 P₂.1 d1 d2 u)
        (Fshift2_wdeg P₁.1 P₂.1 P₃.1 d1 d2 d3 u)
        (Fshift_isCoprime_of_d_ne P₁.1 P₂.1 P₃.1 d1 d2 d3 u hp12 hp13 hp23 hd)
      have hres_ne : sylvesterRes 3 3 S₁ S₂ ≠ 0 :=
        sylvesterRes_ne_zero_of_isCoprime_frac hS1_ne hS1_deg3
          (Fshift2_natDegree_le _ _ _ _ _ _ _) hcop_frac
      obtain ⟨hd1, hd2⟩ := Fshift_dvd_h1_h2 P₁.1 P₂.1 P₃.1 d1 d2 d3 u
      have hD_dvd : hPoly P₁.1 ^ 3 * hPoly P₂.1 ^ 3 ∣ sylvesterRes 3 3 S₁ S₂ :=
        hcop_h.pow.mul_dvd (pow_dvd_sylvesterRes_of_sub_mul _ _ hd1)
          (pow_dvd_sylvesterRes_of_sub_mul _ _ hd2)
      have hres_deg : (sylvesterRes 3 3 S₁ S₂).natDegree ≤ 27 :=
        sylvesterRes_natDegree_le (Fshift1_wdeg P₁.1 P₂.1 d1 d2 u)
          (Fshift2_wdeg P₁.1 P₂.1 P₃.1 d1 d2 d3 u)
      have hD_deg : (hPoly P₁.1 ^ 3 * hPoly P₂.1 ^ 3).natDegree = 12 := by
        have hm1 : (hPoly P₁.1 ^ 3).Monic := ((monic_X_sub_C P₁.1).pow 2).pow 3
        have hm2 : (hPoly P₂.1 ^ 3).Monic := ((monic_X_sub_C P₂.1).pow 2).pow 3
        rw [hm1.natDegree_mul hm2, natDegree_pow, natDegree_pow, hPoly, hPoly,
          natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]
      have hbound : Te.card ≤ (sylvesterRes 3 3 S₁ S₂).natDegree -
          (hPoly P₁.1 ^ 3 * hPoly P₂.1 ^ 3).natDegree :=
        card_common_roots_le (Fshift1_natDegree_le _ _ _ _ _)
          (Fshift2_natDegree_le _ _ _ _ _ _ _) hres_ne
        (hPoly P₁.1 ^ 3 * hPoly P₂.1 ^ 3) hD_dvd Te
        (fun q hq => ⟨(hTe_van q hq).1, (hTe_van q hq).2.1⟩)
        (fun q hq => by
          obtain ⟨_, _, hq1, hq2, _⟩ := hTe_van q hq
          simp only [eval_mul, eval_pow, hPoly, eval_sub, eval_X, eval_C]
          exact mul_ne_zero (pow_ne_zero 3 (pow_ne_zero 2 (sub_ne_zero.mpr hq1)))
            (pow_ne_zero 3 (pow_ne_zero 2 (sub_ne_zero.mpr hq2))))
        (fun x₀ => (hTe_fib x₀).trans (by omega))
      omega

/-! ### Case 2: two equal first coordinates `a₁ = a₂ ≠ a₃` -/

private theorem card_le_case2 {K : Type*} [Field K] [CharP K 7]
    (P₁ P₂ P₃ : K × K × K) (ha12 : P₁.1 = P₂.1) (hb12 : P₁.2.1 ≠ P₂.2.1) (ha13 : P₁.1 ≠ P₃.1)
    (T : Finset (K × K × K)) (hT : ∀ p ∈ T, IsAdmissible P₁ P₂ P₃ p) :
    T.card ≤ 15 := by
  classical
  have h3' : (3 : K) ≠ 0 := three_ne_zero_seven
  have hb' : P₁.2.1 - P₂.2.1 ≠ 0 := sub_ne_zero.mpr hb12
  have ha' : P₁.1 - P₃.1 ≠ 0 := sub_ne_zero.mpr ha13
  set a := P₁.1; set b1 := P₁.2.1; set c1 := P₁.2.2; set b2 := P₂.2.1; set c2 := P₂.2.2
  set G₁ : K[X][X] := Npoly a b1 c1 - Npoly a b2 c2
  set G₂ : K[X][X] := Fpair P₁ P₃
  have hG₁_eq : G₁ = mkCubic
      (C (-(b1 - b2)) * X ^ 4 + C (a * (b1 - b2)) * X ^ 3 +
        C (b1 ^ 2 - b2 ^ 2 + (c1 - c2)) * X ^ 2 +
        C (a ^ 3 * (b1 - b2) - 2 * a * (c1 - c2)) * X +
        C (a ^ 2 * (c1 - c2) - a ^ 4 * (b1 - b2) - a ^ 2 * (b1 ^ 2 - b2 ^ 2) - (b1 ^ 3 - b2 ^ 3)))
      (C (-(2 * (b1 - b2))) * X ^ 2 +
        C (-(b1 - b2) * (-2 * a ^ 2 - 3 * b1 - 3 * b2)))
      (C (-(3 * (b1 - b2))))
      0 := by
    apply Polynomial.ext
    intro j
    simp only [G₁, Npoly, coeff_sub]
    match j with
    | 0 => simp only [mkCubic_coeff_0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
    | 1 => simp only [mkCubic_coeff_1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
    | 2 => simp only [mkCubic_coeff_2, map_sub, map_mul, map_neg, map_ofNat]; ring
    | 3 => simp only [mkCubic_coeff_3, sub_self]
    | k + 4 => simp [mkCubic_coeff_ge4 _ _ _ _ (by omega : 4 ≤ k + 4)]
  have hG₁_deg2 : G₁.natDegree ≤ 2 := by rw [hG₁_eq]; exact mkCubic_natDegree_le_two _ _ _
  have hG₁_c0 : HasLead (G₁.coeff 0) 4 (-(b1 - b2)) := by
    rw [hG₁_eq, mkCubic_coeff_0]; exact hasLead_poly4 _ _ _ _ _
  have hG₁_c1 : HasLead (G₁.coeff 1) 2 (-(2 * (b1 - b2))) := by
    rw [hG₁_eq, mkCubic_coeff_1]
    exact (hasLead_C_mul_X_pow 2 _).add_low ((hasLead_C _).1.trans_lt (by omega))
  have hG₁_c2 : HasLead (G₁.coeff 2) 0 (-(3 * (b1 - b2))) := by
    rw [hG₁_eq, mkCubic_coeff_2]; exact hasLead_C _
  have hG₁_wdeg : HasWeightedDeg G₁ 4 :=
    hasWeightedDeg_of_le3 (hG₁_deg2.trans (by omega)) hG₁_c0.1
      (Or.inr (by have := hG₁_c1.1; omega))
      (Or.inr (by have := hG₁_c2.1; omega))
      (Or.inl (by rw [hG₁_eq, mkCubic_coeff_3]))
  have hG₁_deg_eq : G₁.natDegree = 2 :=
    le_antisymm hG₁_deg2 (le_natDegree_of_ne_zero fun h0 =>
      neg_ne_zero.mpr (mul_ne_zero h3' hb') (by
        have := hG₁_c2.2; rw [h0, coeff_zero] at this; exact this.symm))
  have hG₁_ne : G₁ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hG₁_deg_eq; omega
  have hG₁_0 : (wrev 4 G₁).map (evalRingHom 0) = C (-(b1 - b2)) * Rpoly K := by
    rw [wrev_map_eq_mkCubic (hG₁_deg2.trans (by omega))
      (r0 := -(b1 - b2)) (r1 := -(2 * (b1 - b2))) (r2 := -(3 * (b1 - b2))) (r3 := 0)
      hG₁_c0.2 (by simpa using hG₁_c1.2) (by simpa using hG₁_c2.2) (by simp)]
    simp only [mkCubic, Rpoly, map_mul, map_neg, map_ofNat, map_zero]
    ring
  have hcop_zero : IsCoprime ((wrev 4 G₁).map (evalRingHom 0))
      ((wrev 7 G₂).map (evalRingHom 0)) := by
    rw [hG₁_0, Fpair_wrev_eval_zero]
    exact isCoprime_C_mul_left (neg_ne_zero.mpr hb')
      (isCoprime_C_mul_right ha'
        ((isCoprime_X_Rpoly K).symm.mul_right (isCoprime_Qpoly_Rpoly K).symm))
  have hcop_frac := isCoprime_frac_of_wrev hG₁_wdeg (Fpair_wdeg P₁ P₃)
    (isCoprime_frac_of_isCoprime_eval_zero (m := 2) (wrev_natDegree_le 4 2 hG₁_deg2)
      (by rw [wrev_coeff_eval_zero]
          simp [hG₁_c2.2, h3', hb'])
      hcop_zero)
  have hres_ne : sylvesterRes 2 3 G₁ G₂ ≠ 0 :=
    sylvesterRes_ne_zero_of_isCoprime_frac hG₁_ne hG₁_deg_eq (Fpair_natDegree_le P₁ P₃) hcop_frac
  have hres_deg : (sylvesterRes 2 3 G₁ G₂).natDegree ≤ 14 :=
    sylvesterRes_natDegree_le hG₁_wdeg (Fpair_wdeg P₁ P₃)
  set Txy : Finset (K × K) := T.image (fun p => (p.1, p.2.1))
  have hTxy_card : Txy.card = T.card := isAdmissible_proj_card P₁ P₂ P₃ T hT
  have hG₁_van : ∀ q ∈ Txy, evalXY q.1 q.2 G₁ = 0 ∧ evalXY q.1 q.2 G₂ = 0 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    obtain ⟨ho, hc1, hc2, hc3⟩ := (isAdmissible_iff_cleared P₁ P₂ P₃ p).mp (hT p hp)
    have h12 := evalXY_Fpair hc1 hc2
    simp only [Fpair, evalXY_sub, evalXY_mul, evalXY_C, ← ha12] at h12
    have hha : (hPoly P₁.1).eval p.1 ≠ 0 := by
      simp only [hPoly, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero 2 (sub_ne_zero.mpr ho.1)
    exact ⟨(mul_eq_zero.mp (by simpa [G₁, a, b1, c1, b2, c2] using
        (by linear_combination h12 :
          (hPoly P₁.1).eval p.1 *
            (evalXY p.1 p.2.1 (Npoly P₁.1 P₁.2.1 P₁.2.2) -
              evalXY p.1 p.2.1 (Npoly P₁.1 P₂.2.1 P₂.2.2)) = 0))).resolve_left hha,
      evalXY_Fpair hc1 hc3⟩
  have hbound : Txy.card ≤ (sylvesterRes 2 3 G₁ G₂).natDegree - (1 : K[X]).natDegree :=
    card_common_roots_le hG₁_deg2 (Fpair_natDegree_le P₁ P₃) hres_ne 1 (one_dvd _) Txy
    hG₁_van (fun _ _ => by simp) fun x₀ =>
      (card_fibre_le_of_cubic Txy x₀ 2 (G₁.map (evalRingHom x₀))
        (fun h0 => neg_ne_zero.mpr (mul_ne_zero h3' hb') (by
          have := congr_arg (fun p : K[X] => p.coeff 2) h0
          rw [coeff_map, coe_evalRingHom, hG₁_eq, mkCubic_coeff_2, eval_C, coeff_zero] at this
          exact this))
        (natDegree_map_le.trans hG₁_deg2)
        (fun y hy => by rw [← evalXY_eq_eval_map]; exact (hG₁_van (x₀, y) hy).1)).trans (by omega)
  simp only [natDegree_one, Nat.sub_zero] at hbound
  omega

/-! ### Case 3: all three first coordinates equal `a₁ = a₂ = a₃ = a` -/

private theorem card_le_case3 {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP k 7]
    (h_ns : ¬ IsSquare (-1 : k))
    (A₁ A₂ A₃ : k × k × k) (ha12 : A₁.1 = A₂.1) (ha13 : A₁.1 = A₃.1)
    (hb12 : A₁.2.1 ≠ A₂.2.1) (hb13 : A₁.2.1 ≠ A₃.2.1) (hb23 : A₂.2.1 ≠ A₃.2.1)
    (T : Finset (K × K × K))
    (hT : ∀ p ∈ T, IsAdmissible (mapTriple (algebraMap k K) A₁)
      (mapTriple (algebraMap k K) A₂) (mapTriple (algebraMap k K) A₃) p) :
    T.card ≤ 15 := by
  classical
  let ι := algebraMap k K
  have hι : Function.Injective ι := RingHom.injective ι
  have : CharP K 7 := charP_of_injective_algebraMap hι 7
  have h3K : (3 : K) ≠ 0 := three_ne_zero_seven
  set ak := A₁.1; set b1k := A₁.2.1; set c1k := A₁.2.2
  set b2k := A₂.2.1; set c2k := A₂.2.2; set b3k := A₃.2.1; set c3k := A₃.2.2
  set Ck : k := ((c1k - c2k) / (b1k - b2k) - (c1k - c3k) / (b1k - b3k)) / (b2k - b3k)
  set Dk : k := (c1k - c2k) / (b1k - b2k)
  set sigk : k := b1k + b2k + b3k
  set wk : k := -(Ck + 1) / 3
  set a := ι ak; set b1 := ι b1k; set b2 := ι b2k; set sig := ι sigk
  set CC := ι Ck; set DD := ι Dk
  let yPoly : K[X] := C (3 : K)⁻¹ * (C sig - C CC * hPoly a - (X ^ 2 - C (a ^ 2)))
  let qPoly : K[X] :=
    C DD * hPoly a - hPoly a * (X ^ 2 + C a * X + C (a ^ 2)) -
      (X ^ 2 - C (a ^ 2)) * (C 2 * yPoly - C (b1 + b2)) -
      (C 3 * yPoly ^ 2 - C (3 * (b1 + b2)) * yPoly + C (b1 ^ 2 + b1 * b2 + b2 ^ 2))
  have hy_lead : HasLead yPoly 2 (ι wk) := by
    refine (hasLead_quad (ι wk)
      ((3 : K)⁻¹ * (2 * CC * a))
      ((3 : K)⁻¹ * (sig - CC * a ^ 2 + a ^ 2))).congr_p ?_
    have hwk : ι wk = (3 : K)⁻¹ * -(CC + 1) := by
      rw [show wk = (3 : k)⁻¹ * -(Ck + 1) by simp [wk, div_eq_inv_mul]]
      simp only [CC, map_mul, map_inv₀, map_neg, map_add, map_one, map_ofNat]
    rw [hwk]
    simp only [yPoly, hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
    ring
  have hq_lead : HasLead qPoly 4 (-(ι (1 + 2 * wk + 3 * wk ^ 2))) := by
    have ht1 : (C DD * hPoly a).natDegree < 4 :=
      ((hPoly_hasLead a).C_mul DD).1.trans_lt (by omega)
    have ht2 : HasLead (hPoly a * (X ^ 2 + C a * X + C (a ^ 2))) 4 1 :=
      (((hPoly_hasLead a).mul (hasLead_quad 1 a (a ^ 2))).congr_p (by simp)).congr_r (one_mul 1)
    have ht3 : HasLead ((X ^ 2 - C (a ^ 2)) * (C 2 * yPoly - C (b1 + b2))) 4 (2 * ι wk) := by
      have ha2 : HasLead (X ^ 2 - C (a ^ 2)) 2 1 :=
        ((hasLead_X_pow 2).sub ((hasLead_C (a ^ 2)).lift (by omega))).congr_r (sub_zero 1)
      have hb2 : HasLead (C 2 * yPoly - C (b1 + b2)) 2 (2 * ι wk) :=
        ((hy_lead.C_mul 2).sub ((hasLead_C (b1 + b2)).lift (by omega))).congr_r (sub_zero _)
      exact (ha2.mul hb2).congr_r (one_mul _)
    have ht4 : HasLead (C 3 * yPoly ^ 2 - C (3 * (b1 + b2)) * yPoly +
        C (b1 ^ 2 + b1 * b2 + b2 ^ 2)) 4 (3 * ι wk ^ 2) := by
      have hp2 : HasLead (C 3 * yPoly ^ 2) 4 (3 * ι wk ^ 2) := (hy_lead.pow 2).C_mul 3
      exact ((hp2.sub ((hy_lead.C_mul _).lift (by omega))).add
        ((hasLead_C _).lift (by omega))).congr_r (by ring)
    have h0 : HasLead (C DD * hPoly a) 4 0 := ⟨Nat.le_of_lt ht1, coeff_eq_zero_of_natDegree_lt ht1⟩
    exact (((h0.sub ht2).sub ht3).sub ht4).congr_r (by
      simp only [map_add, map_mul, map_pow, map_one, map_ofNat]; ring)
  have hq_ne : qPoly ≠ 0 := by
    intro h0
    have hlc := hq_lead.2
    rw [h0, coeff_zero] at hlc
    exact R_eval_ne_zero h_ns wk ((map_eq_zero_iff ι hι).mp (neg_eq_zero.mp hlc.symm))
  have hP_eq : ∀ p ∈ T, p.2.1 = yPoly.eval p.1 ∧ qPoly.eval p.1 = 0 := by
    intro p hp
    set P₁ := mapTriple ι A₁; set P₂ := mapTriple ι A₂; set P₃ := mapTriple ι A₃
    obtain ⟨_, hc1, hc2, hc3⟩ := (isAdmissible_iff_cleared P₁ P₂ P₃ p).mp (hT p hp)
    have hdiff : ∀ (B₁ B₂ : K × K × K), B₁.1 = a → B₂.1 = a → B₁.2.1 ≠ B₂.2.1 →
        clearedEval B₁ p = 0 → clearedEval B₂ p = 0 →
        (B₁.2.2 - B₂.2.2) / (B₁.2.1 - B₂.2.1) * (p.1 - a) ^ 2 -
          (p.1 - a) ^ 2 * (p.1 ^ 2 + a * p.1 + a ^ 2) -
          (p.1 ^ 2 - a ^ 2) * (2 * p.2.1 - (B₁.2.1 + B₂.2.1)) -
          (3 * p.2.1 ^ 2 - 3 * (B₁.2.1 + B₂.2.1) * p.2.1 +
            (B₁.2.1 ^ 2 + B₁.2.1 * B₂.2.1 + B₂.2.1 ^ 2)) = 0 := by
      intro B₁ B₂ hB1 hB2 hBne h1 h2
      simp only [clearedEval, hB1, hB2] at h1 h2
      have hne : B₁.2.1 - B₂.2.1 ≠ 0 := sub_ne_zero.mpr hBne
      apply mul_left_cancel₀ hne
      field_simp
      linear_combination h2 - h1
    have hp12 : P₁.2.1 ≠ P₂.2.1 := fun h => hb12 (hι h)
    have hp13 : P₁.2.1 ≠ P₃.2.1 := fun h => hb13 (hι h)
    have hp23 : P₂.2.1 ≠ P₃.2.1 := fun h => hb23 (hι h)
    have hd12 := hdiff P₁ P₂ rfl (by simp [P₂, mapTriple, a, ak, ha12]) hp12 hc1 hc2
    have hd13 := hdiff P₁ P₃ rfl (by simp [P₃, mapTriple, a, ak, ha13]) hp13 hc1 hc3
    have hDD : (P₁.2.2 - P₂.2.2) / (P₁.2.1 - P₂.2.1) = DD := by
      simp only [P₁, P₂, mapTriple, DD, Dk, c1k, c2k, b1k, b2k, map_div₀, map_sub]
    have hCC : ((P₁.2.2 - P₂.2.2) / (P₁.2.1 - P₂.2.1) -
        (P₁.2.2 - P₃.2.2) / (P₁.2.1 - P₃.2.1)) / (P₂.2.1 - P₃.2.1) = CC := by
      simp only [P₁, P₂, P₃, mapTriple, CC, Ck, c1k, c2k, c3k, b1k, b2k, b3k, map_div₀, map_sub]
    have hlin : CC * (p.1 - a) ^ 2 + (p.1 ^ 2 - a ^ 2) + (3 * p.2.1 - sig) = 0 := by
      have hne : P₂.2.1 - P₃.2.1 ≠ 0 := sub_ne_zero.mpr hp23
      have hCCmul : (P₂.2.1 - P₃.2.1) * CC =
          (P₁.2.2 - P₂.2.2) / (P₁.2.1 - P₂.2.1) - (P₁.2.2 - P₃.2.2) / (P₁.2.1 - P₃.2.1) := by
        rw [← hCC, mul_div_cancel₀ _ hne]
      have hsig : sig = P₁.2.1 + P₂.2.1 + P₃.2.1 := by
        simp [sig, sigk, b1k, b2k, b3k, P₁, P₂, P₃, mapTriple]
      apply mul_left_cancel₀ hne
      rw [mul_zero, hsig]
      linear_combination (p.1 - a) ^ 2 * hCCmul + (hd12 - hd13)
    have hy_eq : p.2.1 = yPoly.eval p.1 := by
      simp only [yPoly, hPoly, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      apply mul_left_cancel₀ h3K
      have h3inv : (3 : K) * (3 : K)⁻¹ = 1 := mul_inv_cancel₀ h3K
      linear_combination hlin - (sig - CC * (p.1 - a) ^ 2 - (p.1 ^ 2 - a ^ 2)) * h3inv
    refine ⟨hy_eq, ?_⟩
    simp only [qPoly, hPoly, ← hy_eq, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    rw [hDD] at hd12
    simpa [P₁, P₂, mapTriple, b1, b2, b1k, b2k] using hd12
  have hinj : Set.InjOn Prod.fst (T : Set (K × K × K)) := by
    intro p hp q hq hx
    have hy : p.2.1 = q.2.1 := by rw [(hP_eq p hp).1, (hP_eq q hq).1, hx]
    have hz : p.2.2 = q.2.2 := by
      rw [(hT p hp).2.2.2.1, (hT q hq).2.2.2.1, hx, hy]
    exact Prod.ext hx (Prod.ext hy hz)
  set Tx : Finset K := T.image Prod.fst
  have hsub : Tx.val ⊆ qPoly.roots := by
    intro x hx
    rw [Polynomial.mem_roots hq_ne]
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact (hP_eq p hp).2
  have hle : Tx.card ≤ 4 :=
    (Multiset.card_le_card ((Multiset.le_iff_subset Tx.nodup).mpr hsub)).trans
      ((Polynomial.card_roots' qPoly).trans hq_lead.1)
  have hcard : Tx.card = T.card := Finset.card_image_of_injOn hinj
  omega

/-! ### Symmetry permutations of `IsAdmissible` and main theorems -/

private theorem isAdmissible_swap12 {K : Type*} [Field K] {A₁ A₂ A₃ p : K × K × K}
    (h : IsAdmissible A₁ A₂ A₃ p) : IsAdmissible A₂ A₁ A₃ p := by
  rcases h with ⟨h1, h2, h3, z1, z2, z3, s12, s13, s23⟩
  exact ⟨h2, h1, h3, z2, z1, z3, s12.symm, s23, s13⟩

private theorem isAdmissible_swap23 {K : Type*} [Field K] {A₁ A₂ A₃ p : K × K × K}
    (h : IsAdmissible A₁ A₂ A₃ p) : IsAdmissible A₁ A₃ A₂ p := by
  rcases h with ⟨h1, h2, h3, z1, z2, z3, s12, s13, s23⟩
  exact ⟨h1, h3, h2, z1, z3, z2, s13, s12, s23.symm⟩

private theorem isAdmissible_rot {K : Type*} [Field K] {A₁ A₂ A₃ p : K × K × K}
    (h : IsAdmissible A₁ A₂ A₃ p) : IsAdmissible A₂ A₃ A₁ p :=
  isAdmissible_swap23 (isAdmissible_swap12 h)

/-- **Uniform `≤ 15` bound** over any extension field `K` of a characteristic-7 field `k`
    in which `-1` is a nonsquare. -/
theorem admissible_finset_card_le_fifteen {k K : Type*} [Field k] [Field K] [Algebra k K]
    [CharP k 7] (h_ns : ¬ IsSquare (-1 : k))
    (A₁ A₂ A₃ : k × k × k) (h₁₂ : A₁ ≠ A₂) (h₁₃ : A₁ ≠ A₃) (h₂₃ : A₂ ≠ A₃)
    (T : Finset (K × K × K))
    (hT : ∀ p ∈ T, IsAdmissible (mapTriple (algebraMap k K) A₁)
      (mapTriple (algebraMap k K) A₂) (mapTriple (algebraMap k K) A₃) p) :
    T.card ≤ 15 := by
  let ι := algebraMap k K
  have hι : Function.Injective ι := RingHom.injective ι
  have : CharP K 7 := charP_of_injective_algebraMap hι 7
  have hmt_inj : Function.Injective (mapTriple ι) := fun X Y h => by
    simp only [mapTriple, Prod.mk.injEq] at h
    exact Prod.ext (hι h.1) (Prod.ext (hι h.2.1) (hι h.2.2))
  rcases T.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  obtain ⟨ho₀, hc₁, hc₂, hc₃⟩ := (isAdmissible_iff_cleared _ _ _ p₀).mp (hT p₀ hp₀)
  have hne_ab12 : A₁.1 = A₂.1 → A₁.2.1 ≠ A₂.2.1 := fun ha hb =>
    no_admissible_of_same_ab (fun h => h₁₂ (hmt_inj h))
      (congr_arg ι ha) (congr_arg ι hb) ho₀.1 hc₁ hc₂
  have hne_ab13 : A₁.1 = A₃.1 → A₁.2.1 ≠ A₃.2.1 := fun ha hb =>
    no_admissible_of_same_ab (fun h => h₁₃ (hmt_inj h))
      (congr_arg ι ha) (congr_arg ι hb) ho₀.1 hc₁ hc₃
  have hne_ab23 : A₂.1 = A₃.1 → A₂.2.1 ≠ A₃.2.1 := fun ha hb =>
    no_admissible_of_same_ab (fun h => h₂₃ (hmt_inj h))
      (congr_arg ι ha) (congr_arg ι hb) ho₀.2.1 hc₂ hc₃
  by_cases ha12 : A₁.1 = A₂.1
  · by_cases ha13 : A₁.1 = A₃.1
    · exact card_le_case3 h_ns A₁ A₂ A₃ ha12 ha13 (hne_ab12 ha12) (hne_ab13 ha13)
        (hne_ab23 (ha12.symm.trans ha13)) T hT
    · exact card_le_case2 (mapTriple ι A₁) (mapTriple ι A₂) (mapTriple ι A₃)
        (congr_arg ι ha12) (fun h => hne_ab12 ha12 (hι h)) (fun h => ha13 (hι h)) T hT
  · by_cases ha13 : A₁.1 = A₃.1
    · exact card_le_case2 (mapTriple ι A₁) (mapTriple ι A₃) (mapTriple ι A₂)
        (congr_arg ι ha13) (fun h => hne_ab13 ha13 (hι h)) (fun h => ha12 (hι h)) T
        fun p hp => isAdmissible_swap23 (hT p hp)
    · by_cases ha23 : A₂.1 = A₃.1
      · exact card_le_case2 (mapTriple ι A₂) (mapTriple ι A₃) (mapTriple ι A₁)
          (congr_arg ι ha23) (fun h => hne_ab23 ha23 (hι h)) (fun h => ha12 (hι h.symm)) T
          fun p hp => isAdmissible_rot (hT p hp)
      · exact card_le_case1 h_ns A₁ A₂ A₃ ha12 ha13 ha23 T hT

/-- **Proposition 2 (finiteness):** over `AlgebraicClosure k`, the set of admissible centres
    for any three distinct bases is finite. -/
theorem admissible_finite_algClosure {k : Type*} [Field k] [CharP k 7]
    (h_ns : ¬ IsSquare (-1 : k))
    (A₁ A₂ A₃ : k × k × k) (h₁₂ : A₁ ≠ A₂) (h₁₃ : A₁ ≠ A₃) (h₂₃ : A₂ ≠ A₃) :
    { p : AlgebraicClosure k × AlgebraicClosure k × AlgebraicClosure k |
      IsAdmissible (mapTriple (algebraMap k (AlgebraicClosure k)) A₁)
        (mapTriple (algebraMap k (AlgebraicClosure k)) A₂)
        (mapTriple (algebraMap k (AlgebraicClosure k)) A₃) p }.Finite := by
  by_contra hinf
  rcases Set.Infinite.exists_subset_card_eq hinf 16 with ⟨T, hTsub, hTcard⟩
  have hle := admissible_finset_card_le_fifteen h_ns A₁ A₂ A₃ h₁₂ h₁₃ h₂₃ T
    fun p hp => hTsub hp
  omega

/-- **Proposition 2 (Zariski isolation):** every admissible solution `p` over `AlgebraicClosure k`
    is cut out inside the cleared-denominator system by a single nonvanishing polynomial `P`. -/
theorem admissible_isolated_algClosure {k : Type*} [Field k] [CharP k 7]
    (h_ns : ¬ IsSquare (-1 : k))
    (A₁ A₂ A₃ : k × k × k) (h₁₂ : A₁ ≠ A₂) (h₁₃ : A₁ ≠ A₃) (h₂₃ : A₂ ≠ A₃)
    (p : AlgebraicClosure k × AlgebraicClosure k × AlgebraicClosure k)
    (hp : IsAdmissible (mapTriple (algebraMap k (AlgebraicClosure k)) A₁)
      (mapTriple (algebraMap k (AlgebraicClosure k)) A₂)
      (mapTriple (algebraMap k (AlgebraicClosure k)) A₃) p) :
    let K := AlgebraicClosure k
    let P₁ := mapTriple (algebraMap k K) A₁
    let P₂ := mapTriple (algebraMap k K) A₂
    let P₃ := mapTriple (algebraMap k K) A₃
    ∃ P : MvPolynomial (Fin 3) K,
      MvPolynomial.eval ![p.1, p.2.1, p.2.2] P ≠ 0 ∧
      ∀ q : K × K × K,
        clearedEval P₁ q = 0 → clearedEval P₂ q = 0 → clearedEval P₃ q = 0 →
        MvPolynomial.eval ![q.1, q.2.1, q.2.2] P ≠ 0 → q = p := by
  classical
  intro K P₁ P₂ P₃
  have hfin := admissible_finite_algClosure h_ns A₁ A₂ A₃ h₁₂ h₁₃ h₂₃
  let S : Finset (K × K × K) := hfin.toFinset
  let ev : K × K × K → MvPolynomial (Fin 3) K →+* K :=
    fun q => MvPolynomial.eval ![q.1, q.2.1, q.2.2]
  let X0 : MvPolynomial (Fin 3) K := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 3) K := MvPolynomial.X 1
  let X2 : MvPolynomial (Fin 3) K := MvPolynomial.X 2
  let Popen : MvPolynomial (Fin 3) K :=
    (X0 - MvPolynomial.C P₁.1) * (X0 - MvPolynomial.C P₂.1) * (X0 - MvPolynomial.C P₃.1) *
    ((X1 - MvPolynomial.C P₁.2.1) * (X0 - MvPolynomial.C P₂.1) -
      (X1 - MvPolynomial.C P₂.2.1) * (X0 - MvPolynomial.C P₁.1)) *
    ((X1 - MvPolynomial.C P₁.2.1) * (X0 - MvPolynomial.C P₃.1) -
      (X1 - MvPolynomial.C P₃.2.1) * (X0 - MvPolynomial.C P₁.1)) *
    ((X1 - MvPolynomial.C P₂.2.1) * (X0 - MvPolynomial.C P₃.1) -
      (X1 - MvPolynomial.C P₃.2.1) * (X0 - MvPolynomial.C P₂.1))
  have hPopen : ∀ q : K × K × K, ev q Popen ≠ 0 ↔ OpenCond P₁ P₂ P₃ q := by
    intro q
    simp only [ev, Popen, X0, X1, OpenCond, map_mul, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_ne_zero_iff, sub_ne_zero]
    tauto
  let sep : K × K × K → MvPolynomial (Fin 3) K := fun q' =>
    if q'.1 ≠ p.1 then X0 - MvPolynomial.C q'.1
    else if q'.2.1 ≠ p.2.1 then X1 - MvPolynomial.C q'.2.1
    else X2 - MvPolynomial.C q'.2.2
  refine ⟨Popen * ∏ q' ∈ S.erase p, sep q', ?_, ?_⟩
  · change ev p (Popen * ∏ q' ∈ S.erase p, sep q') ≠ 0
    rw [map_mul, map_prod]
    refine mul_ne_zero ((hPopen p).mpr ((isAdmissible_iff_cleared P₁ P₂ P₃ p).mp hp).1)
      (Finset.prod_ne_zero_iff.mpr fun q' hq' => ?_)
    have hne : q' ≠ p := (Finset.mem_erase.mp hq').1
    dsimp only [sep]
    split_ifs with h1 h2
    · simp [ev, X0, sub_ne_zero, Ne.symm h1]
    · simp [ev, X1, sub_ne_zero, Ne.symm h2]
    · push Not at h1 h2
      have h3 : p.2.2 ≠ q'.2.2 := fun h => hne (Prod.ext h1 (Prod.ext h2 h.symm))
      simp [ev, X2, sub_ne_zero, h3]
  · intro q hc1 hc2 hc3 hPq
    change ev q (Popen * ∏ q' ∈ S.erase p, sep q') ≠ 0 at hPq
    rw [map_mul, map_prod] at hPq
    have hq_adm : IsAdmissible P₁ P₂ P₃ q :=
      (isAdmissible_iff_cleared P₁ P₂ P₃ q).mpr
        ⟨(hPopen q).mp (left_ne_zero_of_mul hPq), hc1, hc2, hc3⟩
    by_contra hqp
    have hq_mem : q ∈ S.erase p :=
      Finset.mem_erase.mpr ⟨hqp, hfin.mem_toFinset.mpr hq_adm⟩
    have hsep0 : ev q (sep q) = 0 := by
      dsimp only [sep]; split_ifs <;> simp [ev, X0, X1, X2]
    exact right_ne_zero_of_mul hPq (Finset.prod_eq_zero hq_mem hsep0)

/-- **Proposition 3 (ground field):** any three distinct bases over a characteristic-7 field `k`
    with `-1` nonsquare admit at most `15` admissible centres over `k`. -/
theorem admissible_card_le_fifteen_ground {k : Type*} [Field k] [CharP k 7]
    (h_ns : ¬ IsSquare (-1 : k))
    (A₁ A₂ A₃ : k × k × k) (h₁₂ : A₁ ≠ A₂) (h₁₃ : A₁ ≠ A₃) (h₂₃ : A₂ ≠ A₃)
    (T : Finset (k × k × k))
    (hT : ∀ p ∈ T, IsAdmissible A₁ A₂ A₃ p) :
    T.card ≤ 15 :=
  admissible_finset_card_le_fifteen (K := k) h_ns A₁ A₂ A₃ h₁₂ h₁₃ h₂₃ T fun p hp => by
    simpa [mapTriple] using hT p hp

end Sixteen
