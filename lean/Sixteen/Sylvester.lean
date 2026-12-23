import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

/-!
# Elementary Sylvester resultants and weighted specialization at infinity

Self-contained bivariate polynomial tools over `K[X][Y]` used to prove finiteness,
isolation, and the sharp `≤ 15` bound on admissible centres without Bézout's theorem.
-/

open scoped Polynomial Matrix
open Polynomial

namespace Sixteen

/-- Evaluate `f ∈ K[X][Y]` at `(x, y) ∈ K × K`. -/
noncomputable def evalXY {R : Type*} [CommRing R] (x y : R) (f : R[X][X]) : R :=
  f.eval₂ (evalRingHom x) y

@[simp] theorem evalXY_zero {R : Type*} [CommRing R] (x y : R) : evalXY x y 0 = 0 := by
  simp [evalXY]

@[simp] theorem evalXY_C {R : Type*} [CommRing R] (x y : R) (p : R[X]) :
    evalXY x y (C p) = p.eval x := by
  simp [evalXY]

@[simp] theorem evalXY_X {R : Type*} [CommRing R] (x y : R) : evalXY x y X = y := by
  simp [evalXY]

@[simp] theorem evalXY_add {R : Type*} [CommRing R] (x y : R) (f g : R[X][X]) :
    evalXY x y (f + g) = evalXY x y f + evalXY x y g := by
  simp [evalXY]

@[simp] theorem evalXY_sub {R : Type*} [CommRing R] (x y : R) (f g : R[X][X]) :
    evalXY x y (f - g) = evalXY x y f - evalXY x y g := by
  simp [evalXY]

@[simp] theorem evalXY_neg {R : Type*} [CommRing R] (x y : R) (f : R[X][X]) :
    evalXY x y (-f) = -evalXY x y f := by
  simp [evalXY]

@[simp] theorem evalXY_mul {R : Type*} [CommRing R] (x y : R) (f g : R[X][X]) :
    evalXY x y (f * g) = evalXY x y f * evalXY x y g := by
  simp [evalXY]

@[simp] theorem evalXY_pow {R : Type*} [CommRing R] (x y : R) (f : R[X][X]) (n : ℕ) :
    evalXY x y (f ^ n) = (evalXY x y f) ^ n := by
  exact map_pow (eval₂RingHom (evalRingHom x) y) f n

theorem evalXY_eq_eval_map {R : Type*} [CommRing R] (x y : R) (f : R[X][X]) :
    evalXY x y f = (f.map (evalRingHom x)).eval y := by
  simp [evalXY, eval_map]

theorem eval_eval_C {R : Type*} [CommRing R] (x y : R) (f : R[X][X]) :
    (f.eval (C y)).eval x = evalXY x y f := by
  change evalRingHom x (f.eval₂ (RingHom.id _) (C y)) = f.eval₂ (evalRingHom x) y
  rw [hom_eval₂]
  simp

/-- The `(m + n) × (m + n)` Sylvester matrix of `f` (deg `≤ m`) and `g` (deg `≤ n`),
    with ascending rows `Y^i f` (`i < n`) followed by `Y^r g` (`r < m`). -/
def sylvesterMat {R : Type*} [Semiring R] (m n : ℕ) (f g : R[X]) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.of fun i j =>
    if i.1 < n then
      if i.1 ≤ j.1 then f.coeff (j.1 - i.1) else 0
    else
      if i.1 - n ≤ j.1 then g.coeff (j.1 - (i.1 - n)) else 0

/-- The `(m, n)` Sylvester resultant `det (sylvesterMat m n f g)`. -/
def sylvesterRes {R : Type*} [CommRing R] (m n : ℕ) (f g : R[X]) : R :=
  (sylvesterMat m n f g).det

theorem sylvesterMat_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (m n : ℕ) (f g : R[X]) :
    (sylvesterMat m n f g).map φ = sylvesterMat m n (f.map φ) (g.map φ) := by
  ext i j
  simp only [Matrix.map_apply, sylvesterMat, Matrix.of_apply]
  split_ifs <;> simp

private theorem sum_shift_coeff_mul_pow {R : Type*} [CommSemiring R]
    (f : R[X]) (y : R) (r N : ℕ) (h : f.natDegree + r < N) :
    ∑ j : Fin N, (if r ≤ j.1 then f.coeff (j.1 - r) else 0) * y ^ j.1 =
      y ^ r * f.eval y := by
  rw [eval_eq_sum_range' (n := N - r) (by omega), Finset.mul_sum]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun j : Fin N => r ≤ j.1)]
  refine Finset.sum_nbij (fun j : Fin N => j.1 - r) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    dsimp only at hEq
    ext; omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨⟨k + r, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · dsimp; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have : r + (j.1 - r) = j.1 := by omega
    rw [show y ^ r * (f.coeff (j.1 - r) * y ^ (j.1 - r)) =
      f.coeff (j.1 - r) * (y ^ r * y ^ (j.1 - r)) by ring, ← pow_add, this]

private theorem sum_shift_coeff_mul_pow_le {R : Type*} [CommSemiring R]
    (f : R[X]) (y : R) (m r N : ℕ) (hf : f.natDegree ≤ m) (h : m + r < N) :
    ∑ j : Fin N, (if r ≤ j.1 then f.coeff (j.1 - r) else 0) * y ^ j.1 =
      y ^ r * f.eval y :=
  sum_shift_coeff_mul_pow f y r N (by omega)

theorem sylvesterMat_mulVec_pow {R : Type*} [CommSemiring R] {m n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (y : R) (i : Fin (m + n)) :
    (sylvesterMat m n f g).mulVec (fun j => y ^ j.1) i =
      if i.1 < n then y ^ i.1 * f.eval y else y ^ (i.1 - n) * g.eval y := by
  simp only [Matrix.mulVec, dotProduct, sylvesterMat, Matrix.of_apply]
  split_ifs with hi
  · exact sum_shift_coeff_mul_pow_le f y m i.1 (m + n) hf (by omega)
  · exact sum_shift_coeff_mul_pow_le g y n (i.1 - n) (m + n) hg (by omega)

theorem pow_card_dvd_det_of_dvd_cols {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (I : Finset ι) (d : R)
    (hd : ∀ i, ∀ j ∈ I, d ∣ M i j) : d ^ I.card ∣ M.det := by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  have hprod : d ^ I.card ∣ ∏ j : ι, M (σ j) j := by
    have hsub : (∏ j ∈ I, M (σ j) j) ∣ ∏ j : ι, M (σ j) j :=
      Finset.prod_dvd_prod_of_subset I Finset.univ (fun j => M (σ j) j) (Finset.subset_univ I)
    refine dvd_trans ?_ hsub
    rw [← Finset.prod_const d]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j hj => hd (σ j) j hj
  rw [Units.smul_def, zsmul_eq_mul]
  exact dvd_mul_of_dvd_right hprod _

theorem pow_card_dvd_det_of_dvd_rows {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (I : Finset ι) (d : R)
    (hd : ∀ i ∈ I, ∀ j, d ∣ M i j) : d ^ I.card ∣ M.det := by
  rw [← Matrix.det_transpose]
  exact pow_card_dvd_det_of_dvd_cols Mᵀ I d fun i j hj => hd j hj i

/-- If `S` consists of at most `m + n` common `Y`-roots of `f(x₀, ·)` and `g(x₀, ·)`,
    then `(X - C x₀) ^ S.card` divides `sylvesterRes m n f g`. -/
theorem pow_card_dvd_sylvesterRes {K : Type*} [Field K] [DecidableEq K]
    {m n : ℕ} {f g : K[X][X]} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (x₀ : K) (S : Finset K) (hS : S.card ≤ m + n)
    (hroots : ∀ y ∈ S, evalXY x₀ y f = 0 ∧ evalXY x₀ y g = 0) :
    (X - C x₀) ^ S.card ∣ sylvesterRes m n f g := by
  classical
  set k := S.card
  set N := m + n
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let ys : Fin k → K := fun r => (e r).1
  have hys_inj : Function.Injective ys := Subtype.val_injective.comp e.injective
  let v : Fin k → (Fin N → K) := fun r j => ys r ^ j.1
  have hv_lin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvm : (Matrix.vandermonde ys)ᵀ.mulVec c = 0 := by
      ext j
      have hj := congr_fun hc (j.castLE hS)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        Fin.val_castLE] at hj
      simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde, mul_comm] using hj
    have hdet : (Matrix.vandermonde ys)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      simp only [Finset.mem_Ioi] at hj
      exact sub_ne_zero.mpr fun h => hj.ne (hys_inj h).symm
    exact fun r => congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hdet hvm) r
  have hv_on : LinearIndepOn K id (Set.range v) := by
    change LinearIndependent K ((↑) : Set.range v → Fin N → K)
    have heq : ((↑) : Set.range v → Fin N → K) = v ∘ (Equiv.ofInjective v hv_lin.injective).symm := by
      funext x
      rcases x with ⟨_, r, rfl⟩
      exact (congr_arg Subtype.val
        (Equiv.apply_symm_apply (Equiv.ofInjective v hv_lin.injective) ⟨v r, r, rfl⟩)).symm
    rw [heq]
    exact hv_lin.comp _ (Equiv.ofInjective v hv_lin.injective).symm.injective
  let b := Module.Basis.extend hv_on
  let sExt := hv_on.extend (Set.subset_univ (Set.range v))
  have : Finite sExt := Module.Finite.finite_basis b
  let : Fintype sExt := Fintype.ofFinite sExt
  have hcard : Fintype.card sExt = N := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let φ : Fin N ≃ sExt := (Fintype.equivFinOfCardEq hcard).symm
  let b' : Module.Basis (Fin N) K (Fin N → K) := b.reindex φ.symm
  let P : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => b (φ j) i
  have hP_col : ∀ j i, P i j = b (φ j) i := fun _ _ => rfl
  have hP_det : P.det ≠ 0 := by
    let Q : Matrix (Fin N) (Fin N) K := Matrix.toLin'.symm b'.equivFun.toLinearMap
    have hmul : Q * P = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro c
      have hPc : P.toLin' c = b'.equivFun.symm c := by
        ext i
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, P, Matrix.of_apply,
          Module.Basis.equivFun_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b',
          Module.Basis.coe_reindex, Function.comp_apply, Equiv.symm_symm, mul_comm]
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
        hPc, Q, LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe]
    intro h0
    have := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at this
    exact zero_ne_one this
  let emb : Fin k → Fin N := fun r =>
    φ.symm ⟨v r, hv_on.subset_extend (Set.subset_univ _) ⟨r, rfl⟩⟩
  have hemb_inj : Function.Injective emb := by
    intro r₁ r₂ hr
    have := congr_arg (fun t => (φ t).1) hr
    simp only [emb, Equiv.apply_symm_apply] at this
    exact hv_lin.injective this
  let I : Finset (Fin N) := Finset.univ.image emb
  have hI_card : I.card = k := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
  have hP_emb : ∀ r i, P i (emb r) = ys r ^ i.1 := by
    intro r i
    rw [hP_col]
    simp only [emb, Equiv.apply_symm_apply, b, Module.Basis.coe_extend, v]
  let P' : Matrix (Fin N) (Fin N) K[X] := P.map C
  have hP'_det : P'.det = C P.det := by
    simpa [P'] using (C.map_det P).symm
  have hdvd : (X - C x₀) ^ I.card ∣ (sylvesterMat m n f g * P').det := by
    refine pow_card_dvd_det_of_dvd_cols _ I (X - C x₀) fun i j hj => ?_
    rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    have hentry : (sylvesterMat m n f g * P') i (emb r) =
        (sylvesterMat m n f g).mulVec (fun l => C (ys r) ^ l.1) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P', Matrix.map_apply,
        hP_emb, map_pow]
    rw [hentry, sylvesterMat_mulVec_pow hf hg (C (ys r)) i]
    have hmem : ys r ∈ S := (e r).2
    split_ifs <;> simp [eval_mul, eval_pow, eval_eval_C, (hroots (ys r) hmem).1,
      (hroots (ys r) hmem).2]
  rw [hI_card, Matrix.det_mul, hP'_det] at hdvd
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q * C P.det⁻¹, ?_⟩
  rw [sylvesterRes]
  calc
    (sylvesterMat m n f g).det
        = (sylvesterMat m n f g).det * C P.det * C P.det⁻¹ := by
            rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hP_det, map_one, mul_one]
    _ = (X - C x₀) ^ k * (q * C P.det⁻¹) := by rw [hq, mul_assoc]

/-- Bound on common roots of `f` and `g` avoiding the roots of a divisor `D ∣ sylvesterRes m n f g`. -/
theorem card_common_roots_le {K : Type*} [Field K] [DecidableEq K]
    {m n : ℕ} {f g : K[X][X]} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hR : sylvesterRes m n f g ≠ 0) (D : K[X]) (hD : D ∣ sylvesterRes m n f g)
    (T : Finset (K × K))
    (hroots : ∀ p ∈ T, evalXY p.1 p.2 f = 0 ∧ evalXY p.1 p.2 g = 0)
    (havoid : ∀ p ∈ T, D.eval p.1 ≠ 0)
    (hfibre : ∀ x₀, (T.filter (fun p => p.1 = x₀)).card ≤ m + n) :
    T.card ≤ (sylvesterRes m n f g).natDegree - D.natDegree := by
  classical
  rcases hD with ⟨Q, hQ⟩
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ; exact hR hQ
  have hD0 : D ≠ 0 := by rintro rfl; simp at hQ; exact hR hQ
  have hdeg : (sylvesterRes m n f g).natDegree = D.natDegree + Q.natDegree := by
    rw [hQ, natDegree_mul hD0 hQ0]
  set xs : Finset K := T.image Prod.fst
  let fib : K → Finset K := fun x₀ => (T.filter (fun p => p.1 = x₀)).image Prod.snd
  have hfib_card : ∀ x₀, (fib x₀).card = (T.filter (fun p => p.1 = x₀)).card := by
    intro x₀
    refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  have hT_card : T.card = ∑ x₀ ∈ xs, (fib x₀).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := xs)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    exact Finset.sum_congr rfl fun x₀ _ => (hfib_card x₀).symm
  have hdvd_each : ∀ x₀ ∈ xs, (X - C x₀) ^ (fib x₀).card ∣ Q := by
    intro x₀ hx₀
    have hdvdR : (X - C x₀) ^ (fib x₀).card ∣ D * Q := by
      rw [← hQ]
      refine pow_card_dvd_sylvesterRes hf hg x₀ (fib x₀)
        (by rw [hfib_card]; exact hfibre x₀) ?_
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      simp only [Finset.mem_filter] at hp
      rw [← hp.2]
      exact hroots p hp.1
    rcases Finset.mem_image.mp hx₀ with ⟨p, hp, rfl⟩
    have hcop1 : IsCoprime (X - C p.1) D := by
      refine (irreducible_X_sub_C p.1).coprime_iff_not_dvd.mpr ?_
      rw [Polynomial.dvd_iff_isRoot]
      exact havoid p hp
    exact (hcop1.pow_left).dvd_of_dvd_mul_left hdvdR
  have hcop_pair : Set.Pairwise (xs : Set K)
      (fun a b => IsCoprime ((X - C a) ^ (fib a).card) ((X - C b) ^ (fib b).card)) := by
    intro a _ b _ hab
    refine IsCoprime.pow_right (IsCoprime.pow_left ?_)
    refine (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr hab
  have hprod_dvd : (∏ x₀ ∈ xs, (X - C x₀) ^ (fib x₀).card) ∣ Q :=
    Finset.prod_dvd_of_coprime hcop_pair hdvd_each
  have hprod_deg : (∏ x₀ ∈ xs, (X - C x₀) ^ (fib x₀).card).natDegree =
      ∑ x₀ ∈ xs, (fib x₀).card := by
    rw [natDegree_prod_of_monic _ _ (fun x₀ _ => (monic_X_sub_C x₀).pow _)]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hle : (∏ x₀ ∈ xs, (X - C x₀) ^ (fib x₀).card).natDegree ≤ Q.natDegree :=
    natDegree_le_of_dvd hprod_dvd hQ0
  omega

/-- Subtracting `c` times the top block of rows from the bottom block shows that
    `h ^ m ∣ sylvesterRes m m f g` whenever `h ∣ g - c * f` coefficientwise. -/
theorem pow_dvd_sylvesterRes_of_sub_mul {R : Type*} [CommRing R] {m : ℕ}
    {f g : R[X]} (h c : R) (hd : ∀ j, h ∣ g.coeff j - c * f.coeff j) :
    h ^ m ∣ sylvesterRes m m f g := by
  classical
  let E : Matrix (Fin (m + m)) (Fin (m + m)) R :=
    Matrix.of fun i k =>
      if i = k then 1 else if m ≤ i.1 ∧ k.1 + m = i.1 then -c else 0
  have hE_tri : E.BlockTriangular OrderDual.toDual := by
    intro i k hik
    simp only [OrderDual.toDual_lt_toDual] at hik
    simp only [E, Matrix.of_apply, show i ≠ k from hik.ne, ↓reduceIte]
    split_ifs with hmk
    · omega
    · rfl
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    simp [E]
  let I : Finset (Fin (m + m)) := Finset.univ.filter (fun i : Fin (m + m) => m ≤ i.1)
  have hI_card : I.card = m := by
    refine (Finset.card_nbij (t := (Finset.univ : Finset (Fin m)))
      (fun i => ⟨i.1 - m, by omega⟩) ?_ ?_ ?_).trans (Finset.card_fin m)
    · intro i _; exact Finset.mem_univ _
    · intro i hi j hj hij
      simp only [Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have := congr_arg Fin.val hij
      dsimp at this
      ext; omega
    · intro r _
      refine ⟨⟨r.1 + m, by omega⟩, ?_, ?_⟩
      · simp [I]
      · ext; dsimp; omega
  have hdvd : h ^ I.card ∣ (E * sylvesterMat m m f g).det := by
    refine pow_card_dvd_det_of_dvd_rows _ I h fun i hi j => ?_
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let i' : Fin (m + m) := ⟨i.1 - m, by omega⟩
    have hii' : i ≠ i' := by
      intro heq
      have := congr_arg Fin.val heq
      dsimp [i'] at this
      omega
    have hmul : (E * sylvesterMat m m f g) i j =
        sylvesterMat m m f g i j - c * sylvesterMat m m f g i' j := by
      rw [Matrix.mul_apply, Finset.sum_eq_add i i' hii']
      · simp only [E, Matrix.of_apply, ↓reduceIte, hii', one_mul]
        have hcond : m ≤ i.1 ∧ i'.1 + m = i.1 := ⟨hi, by dsimp [i']; omega⟩
        simp only [hcond, and_self, ↓reduceIte]
        ring
      · intro k _ hk1
        simp only [E, Matrix.of_apply, show i ≠ k from hk1.1.symm, ↓reduceIte]
        split_ifs with hmk
        · exfalso; apply hk1.2; ext; dsimp [i']; omega
        · simp
      · intro hni; exact absurd (Finset.mem_univ i) hni
      · intro hni'; exact absurd (Finset.mem_univ i') hni'
    rw [hmul]
    simp only [sylvesterMat, Matrix.of_apply, show ¬ i.1 < m by omega, ↓reduceIte,
      show i'.1 < m by dsimp [i']; omega]
    change h ∣ (if i.1 - m ≤ j.1 then g.coeff (j.1 - (i.1 - m)) else 0) -
      c * (if i.1 - m ≤ j.1 then f.coeff (j.1 - (i.1 - m)) else 0)
    split_ifs
    · exact hd _
    · simp
  rw [hI_card, Matrix.det_mul, hE_det, one_mul] at hdvd
  exact hdvd

/-- `f ∈ R[X][Y]` has weighted degree `≤ w` under `wt(X) = 1, wt(Y) = 2`. -/
def HasWeightedDeg {R : Type*} [Semiring R] (f : R[X][X]) (w : ℕ) : Prop :=
  ∀ j, f.coeff j ≠ 0 → (f.coeff j).natDegree + 2 * j ≤ w

theorem HasWeightedDeg.mono {R : Type*} [Semiring R] {f : R[X][X]} {w₁ w₂ : ℕ}
    (h : HasWeightedDeg f w₁) (hle : w₁ ≤ w₂) : HasWeightedDeg f w₂ :=
  fun j hj => (h j hj).trans hle

theorem hasWeightedDeg_zero {R : Type*} [Semiring R] (w : ℕ) : HasWeightedDeg (0 : R[X][X]) w :=
  fun _ h => absurd (coeff_zero _) h

theorem HasWeightedDeg.add {R : Type*} [Semiring R] {f g : R[X][X]} {w : ℕ}
    (hf : HasWeightedDeg f w) (hg : HasWeightedDeg g w) : HasWeightedDeg (f + g) w := by
  intro j hj
  rw [coeff_add] at hj ⊢
  by_cases hfj : f.coeff j = 0
  · rw [hfj, zero_add] at hj ⊢; exact hg j hj
  · by_cases hgj : g.coeff j = 0
    · rw [hgj, add_zero] at hj ⊢; exact hf j hj
    · have := natDegree_add_le (f.coeff j) (g.coeff j)
      have := hf j hfj; have := hg j hgj; omega

theorem HasWeightedDeg.neg {R : Type*} [Ring R] {f : R[X][X]} {w : ℕ}
    (hf : HasWeightedDeg f w) : HasWeightedDeg (-f) w := by
  intro j hj
  rw [coeff_neg, neg_ne_zero] at hj
  rw [coeff_neg, natDegree_neg]
  exact hf j hj

theorem HasWeightedDeg.sub {R : Type*} [Ring R] {f g : R[X][X]} {w : ℕ}
    (hf : HasWeightedDeg f w) (hg : HasWeightedDeg g w) : HasWeightedDeg (f - g) w := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem hasWeightedDeg_C {R : Type*} [Semiring R] {p : R[X]} {w : ℕ}
    (hp : p.natDegree ≤ w) : HasWeightedDeg (C p) w := by
  intro j hj
  cases j with
  | zero => simpa using hp
  | succ k => simp at hj

theorem hasWeightedDeg_X {R : Type*} [Semiring R] {w : ℕ} (hw : 2 ≤ w) :
    HasWeightedDeg (X : R[X][X]) w := by
  intro j hj
  rcases j with _ | _ | k
  · simp at hj
  · simp; omega
  · simp [coeff_X] at hj

theorem HasWeightedDeg.mul {R : Type*} [Semiring R] {f g : R[X][X]} {wf wg : ℕ}
    (hf : HasWeightedDeg f wf) (hg : HasWeightedDeg g wg) :
    HasWeightedDeg (f * g) (wf + wg) := by
  intro j hj
  rw [coeff_mul] at hj ⊢
  rcases Finset.exists_ne_zero_of_sum_ne_zero hj with ⟨b, hb, hb0⟩
  have hb1 := hf b.1 (left_ne_zero_of_mul hb0)
  have hb2 := hg b.2 (right_ne_zero_of_mul hb0)
  rw [Finset.mem_antidiagonal] at hb
  have hsum : (∑ a ∈ Finset.antidiagonal j, f.coeff a.1 * g.coeff a.2).natDegree ≤
      wf + wg - 2 * j := by
    refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
    by_cases ha0 : f.coeff a.1 * g.coeff a.2 = 0
    · simp [ha0]
    · have h1 := hf a.1 (left_ne_zero_of_mul ha0)
      have h2 := hg a.2 (right_ne_zero_of_mul ha0)
      have hm := natDegree_mul_le (p := f.coeff a.1) (q := g.coeff a.2)
      rw [Finset.mem_antidiagonal] at ha
      omega
  omega

theorem HasWeightedDeg.pow {R : Type*} [Semiring R] {f : R[X][X]} {w : ℕ}
    (hf : HasWeightedDeg f w) (n : ℕ) : HasWeightedDeg (f ^ n) (n * w) := by
  induction n with
  | zero => simpa using hasWeightedDeg_C (p := (1 : R[X])) (by simp)
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hf

theorem HasWeightedDeg.C_mul {R : Type*} [Semiring R] {p : R[X]} {f : R[X][X]} {wp wf : ℕ}
    (hp : p.natDegree ≤ wp) (hf : HasWeightedDeg f wf) :
    HasWeightedDeg (C p * f) (wp + wf) :=
  (hasWeightedDeg_C hp).mul hf

/-- Weighted degree bound on the Sylvester resultant under `wt(X) = 1, wt(Y) = 2`. -/
theorem sylvesterRes_natDegree_le {R : Type*} [CommRing R] {m n wf wg : ℕ}
    {f g : R[X][X]} (hf : HasWeightedDeg f wf) (hg : HasWeightedDeg g wg) :
    (sylvesterRes m n f g).natDegree ≤ n * wf + m * wg - 2 * m * n := by
  classical
  rw [sylvesterRes, ← Matrix.det_transpose, Matrix.det_apply]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
  set M := sylvesterMat m n f g
  dsimp only [Function.comp_apply, Matrix.transpose_apply]
  calc
    (Equiv.Perm.sign σ • ∏ i : Fin (m + n), M i (σ i)).natDegree
        ≤ (∏ i : Fin (m + n), M i (σ i)).natDegree := by
          rw [Units.smul_def]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    _ ≤ n * wf + m * wg - 2 * m * n := by
      by_cases hzero : ∏ i : Fin (m + n), M i (σ i) = 0
      · simp [hzero]
      have hentry : ∀ i : Fin (m + n), M i (σ i) ≠ 0 := by
        intro i hi
        exact hzero (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hterm : ∀ i : Fin (m + n),
          (M i (σ i)).natDegree + 2 * (σ i).1 ≤
            (if i.1 < n then wf else wg) + 2 * (if i.1 < n then i.1 else i.1 - n) := by
        intro i
        have hi0 := hentry i
        simp only [M, sylvesterMat, Matrix.of_apply] at hi0 ⊢
        by_cases h1 : i.1 < n
        · simp only [h1, ↓reduceIte] at hi0 ⊢
          by_cases h2 : i.1 ≤ (σ i).1
          · simp only [h2, ↓reduceIte] at hi0 ⊢
            have := hf ((σ i).1 - i.1) hi0; omega
          · simp only [h2, ↓reduceIte] at hi0
            exact absurd rfl hi0
        · simp only [h1, ↓reduceIte] at hi0 ⊢
          by_cases h2 : i.1 - n ≤ (σ i).1
          · simp only [h2, ↓reduceIte] at hi0 ⊢
            have := hg ((σ i).1 - (i.1 - n)) hi0; omega
          · simp only [h2, ↓reduceIte] at hi0
            exact absurd rfl hi0
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum
      have hperm : ∑ i : Fin (m + n), (σ i).1 = ∑ i : Fin (m + n), i.1 :=
        Equiv.sum_comp σ (fun i : Fin (m + n) => i.1)
      have hcnt_lt : (Finset.univ.filter (fun i : Fin (m + n) => i.1 < n)).card = n := by
        refine (Finset.card_nbij (t := Finset.range n) (fun i : Fin (m + n) => i.1)
          ?_ ?_ ?_).trans (Finset.card_range n)
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
        · intro a _ b _ h; exact Fin.ext h
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_range] at hr
          exact ⟨⟨r, by omega⟩,
            by simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hr,
            rfl⟩
      have hcnt_ge : (Finset.univ.filter (fun i : Fin (m + n) => ¬ i.1 < n)).card = m := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + n))))
          (p := fun i => i.1 < n)
        simp only [Finset.card_fin, hcnt_lt] at this
        omega
      have hsum_w : ∑ i : Fin (m + n), (if i.1 < n then wf else wg) = n * wf + m * wg := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcnt_lt, hcnt_ge,
          smul_eq_mul, smul_eq_mul]
      have hsum_i : ∑ i : Fin (m + n), i.1 =
          ∑ i : Fin (m + n), (if i.1 < n then i.1 else i.1 - n) + m * n := by
        have hstep : ∑ i : Fin (m + n), i.1 =
            ∑ i : Fin (m + n), ((if i.1 < n then i.1 else i.1 - n) +
              (if i.1 < n then 0 else n)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> omega
        have htail : ∑ i : Fin (m + n), (if i.1 < n then 0 else n) = m * n := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, hcnt_ge,
            smul_eq_mul]
        rw [hstep, Finset.sum_add_distrib, htail]
      have hprod_le : (∏ i : Fin (m + n), M i (σ i)).natDegree ≤
          ∑ i : Fin (m + n), (M i (σ i)).natDegree := natDegree_prod_le _ _
      rw [hperm, hsum_w, hsum_i] at hsum
      have : 2 * m * n = 2 * (m * n) := by ring
      omega

/-- If `f` has exact `Y`-degree `m`, `g` has `Y`-degree `≤ n`, and `f, g` are coprime over
    `FractionRing K[X]`, then `sylvesterRes m n f g ≠ 0`. -/
theorem sylvesterRes_ne_zero_of_isCoprime_frac {K : Type*} [Field K]
    {m n : ℕ} {f g : K[X][X]} (hf0 : f ≠ 0) (hf : f.natDegree = m) (hg : g.natDegree ≤ n)
    (hcop : IsCoprime (f.map (algebraMap K[X] (FractionRing K[X])))
      (g.map (algebraMap K[X] (FractionRing K[X])))) :
    sylvesterRes m n f g ≠ 0 := by
  classical
  set L := FractionRing K[X]
  set ι : K[X] →+* L := algebraMap K[X] L
  have hι : Function.Injective ι := IsFractionRing.injective K[X] L
  intro hres
  set fL : L[X] := f.map ι
  set gL : L[X] := g.map ι
  set M : Matrix (Fin (m + n)) (Fin (m + n)) L := (sylvesterMat m n f g).map ι
  have hMdet : Mᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    change (ι.mapMatrix (sylvesterMat m n f g)).det = 0
    rw [← RingHom.map_det, ← sylvesterRes, hres, map_zero]
  have hker : ∃ w : Fin (m + n) → L, w ≠ 0 ∧ Mᵀ.mulVec w = 0 := by
    by_contra hall
    have hinj : Function.Injective Mᵀ.toLin' := by
      intro v₁ v₂ hv
      by_contra hne
      refine hall ⟨v₁ - v₂, sub_ne_zero.mpr hne, ?_⟩
      change Mᵀ.toLin' (v₁ - v₂) = 0
      rw [map_sub, hv, sub_self]
    have hsurj : Function.Surjective Mᵀ.toLin' :=
      LinearMap.injective_iff_surjective.mp hinj
    let eqv := LinearEquiv.ofBijective Mᵀ.toLin' ⟨hinj, hsurj⟩
    let N : Matrix (Fin (m + n)) (Fin (m + n)) L := Matrix.toLin'.symm eqv.symm.toLinearMap
    have hmul : Mᵀ * N = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro u
      ext i
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply, N,
        LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe]
      change eqv (eqv.symm u) i = u i
      simp
    have hdet := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, hMdet, zero_mul] at hdet
    exact zero_ne_one hdet
  rcases hker with ⟨w, hw0, hMw⟩
  let S₁ : Finset (Fin (m + n)) := Finset.univ.filter (fun i => i.1 < n)
  let S₂ : Finset (Fin (m + n)) := Finset.univ.filter (fun i => ¬ i.1 < n)
  let U : L[X] := ∑ i ∈ S₁, C (w i) * X ^ i.1
  let V : L[X] := ∑ i ∈ S₂, C (w i) * X ^ (i.1 - n)
  have hU_coeff : ∀ i : Fin (m + n), i.1 < n → U.coeff i.1 = w i := by
    intro i hi
    simp only [U, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
      simp [this]
    · intro hni; exact absurd (by simp [S₁, hi]) hni
  have hV_coeff : ∀ i : Fin (m + n), ¬ i.1 < n → V.coeff (i.1 - n) = w i := by
    intro i hi
    simp only [V, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k hk hki
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have : i.1 - n ≠ k.1 - n := fun h => hki (Fin.ext (by omega))
      simp [this]
    · intro hni
      exact absurd (show i ∈ S₂ by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi) hni
  have hV_lt : ∀ j, m ≤ j → V.coeff j = 0 := by
    intro j hj
    simp only [V, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : ¬ i.1 < n := (Finset.mem_filter.mp hi).2
    have : j ≠ i.1 - n := by omega
    simp [this]
  have hcomb : U * fL + V * gL = 0 := by
    ext j
    simp only [coeff_add, coeff_zero, U, V, Finset.sum_mul, finsetSum_coeff, mul_assoc,
      coeff_C_mul, coeff_X_pow_mul']
    by_cases hj : j < m + n
    · have hrow := congr_fun hMw ⟨j, hj⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, M,
        Matrix.map_apply, sylvesterMat, Matrix.of_apply] at hrow
      refine (Eq.trans ?_ hrow)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (m + n) => i.1 < n)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i.1 < n := (Finset.mem_filter.mp hi).2
        simp only [hi', ↓reduceIte, fL, coeff_map]
        split_ifs
        · ring
        · simp
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : ¬ i.1 < n := (Finset.mem_filter.mp hi).2
        simp only [hi', ↓reduceIte, gL, coeff_map]
        split_ifs
        · ring
        · simp
    · have h1 : ∑ i ∈ S₁, w i * (if i.1 ≤ j then fL.coeff (j - i.1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i.1 < n := (Finset.mem_filter.mp hi).2
        split_ifs
        · rw [show fL.coeff (j - i.1) = 0 by
            rw [coeff_map, coeff_eq_zero_of_natDegree_lt (show f.natDegree < j - i.1 by omega),
              map_zero], mul_zero]
        · rw [mul_zero]
      have h2 : ∑ i ∈ S₂, w i * (if i.1 - n ≤ j then gL.coeff (j - (i.1 - n)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : ¬ i.1 < n := (Finset.mem_filter.mp hi).2
        split_ifs
        · rw [show gL.coeff (j - (i.1 - n)) = 0 by
            rw [coeff_map,
              coeff_eq_zero_of_natDegree_lt (show g.natDegree < j - (i.1 - n) by omega),
              map_zero], mul_zero]
        · rw [mul_zero]
      rw [h1, h2, add_zero]
  have hdvdVg : fL ∣ V * gL :=
    ⟨-U, by rw [eq_neg_of_add_eq_zero_right hcomb, mul_comm U fL, ← mul_neg]⟩
  have hdvdV : fL ∣ V := hcop.dvd_of_dvd_mul_right hdvdVg
  have hfL0 : fL ≠ 0 := by
    intro h0; exact hf0 ((Polynomial.map_eq_zero_iff hι).mp h0)
  have hfL_deg : fL.natDegree = m := by
    rw [natDegree_map_eq_of_injective hι, hf]
  have hV0 : V = 0 := by
    by_contra hVne
    have hle : m ≤ V.natDegree := by rw [← hfL_deg]; exact natDegree_le_of_dvd hdvdV hVne
    exact leadingCoeff_ne_zero.mpr hVne (hV_lt V.natDegree hle)
  have hU0 : U = 0 := by
    rw [hV0, zero_mul, add_zero] at hcomb
    exact (mul_eq_zero.mp hcomb).resolve_right hfL0
  have hex : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw0
  rcases hex with ⟨i, hi⟩
  by_cases hlt : i.1 < n
  · exact hi (by rw [← hU_coeff i hlt, hU0, coeff_zero])
  · exact hi (by rw [← hV_coeff i hlt, hV0, coeff_zero])

/-- Gauss's lemma specialization: if `f, g ∈ K[X][Y]` are not coprime over `FractionRing K[X]`
    and `f.leadingCoeff` does not vanish at `0`, then `f` and `g` share a nonconstant common
    divisor `d ∈ K[X][Y]` whose leading coefficient does not vanish at `0`. -/
theorem exists_common_dvd_of_not_isCoprime_frac {K : Type*} [Field K]
    {m : ℕ} {f g : K[X][X]} (hf : f.natDegree ≤ m) (hfm : (f.coeff m).eval 0 ≠ 0)
    (hnc : ¬ IsCoprime (f.map (algebraMap K[X] (FractionRing K[X])))
      (g.map (algebraMap K[X] (FractionRing K[X])))) :
    ∃ d : K[X][X], 1 ≤ d.natDegree ∧ d.leadingCoeff.eval 0 ≠ 0 ∧ d ∣ f ∧ d ∣ g := by
  classical
  set L := FractionRing K[X]
  set ι : K[X] →+* L := algebraMap K[X] L
  have hι : Function.Injective ι := IsFractionRing.injective K[X] L
  have hf_deg : f.natDegree = m := by
    refine le_antisymm hf (le_natDegree_of_ne_zero fun h0 => hfm (by simp [h0]))
  have hf0 : f ≠ 0 := by rintro rfl; simp at hfm
  set fL := f.map ι
  set gL := g.map ι
  have hfL0 : fL ≠ 0 := fun h0 => hf0 ((Polynomial.map_eq_zero_iff hι).mp h0)
  set dL := EuclideanDomain.gcd fL gL
  have hdL0 : dL ≠ 0 := fun h0 => hfL0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left fL gL))
  have hdL_nu : ¬ IsUnit dL := by
    intro hu
    rcases hu with ⟨u, hu⟩
    have hbez : fL * (EuclideanDomain.gcdA fL gL * C (u⁻¹.val.coeff 0)) +
        gL * (EuclideanDomain.gcdB fL gL * C (u⁻¹.val.coeff 0)) = 1 := by
      have hg := EuclideanDomain.gcd_eq_gcd_ab fL gL
      have h1 : (fL * EuclideanDomain.gcdA fL gL + gL * EuclideanDomain.gcdB fL gL) *
          u⁻¹.val = 1 := by
        rw [← hg]; change dL * u⁻¹.val = 1; rw [← hu, Units.mul_inv]
      have hu_deg : u⁻¹.val.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u⁻¹.isUnit
      have hu_eq : C (u⁻¹.val.coeff 0) = u⁻¹.val := (Polynomial.eq_C_of_natDegree_eq_zero hu_deg).symm
      rw [hu_eq, ← mul_assoc, ← mul_assoc, ← add_mul, h1]
    exact hnc ⟨EuclideanDomain.gcdA fL gL * C (u⁻¹.val.coeff 0),
      EuclideanDomain.gcdB fL gL * C (u⁻¹.val.coeff 0),
      by rw [mul_comm _ fL, mul_comm _ gL]; exact hbez⟩
  have hdL_deg : 1 ≤ dL.natDegree := by
    by_contra hlt
    have h0 : dL.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hdL0 hdL_nu
    exact hdL_nu ((isUnit_iff_ne_zero.mpr (fun hc => hdL0 (by simp [hc]))).map C)
  have hrep : ∀ a : L, ∃ p q : K[X], q ≠ 0 ∧ a * ι q = ι p := by
    intro a
    rcases IsLocalization.mk'_surjective (nonZeroDivisors K[X]) a with ⟨⟨p, q⟩, rfl⟩
    exact ⟨p, q.1, mem_nonZeroDivisors_iff_ne_zero.mp q.2,
      by
        dsimp only
        rw [IsFractionRing.mk'_eq_div, div_mul_cancel₀ _ (by
          intro h0; exact mem_nonZeroDivisors_iff_ne_zero.mp q.2 ((map_eq_zero_iff ι hι).mp h0))]⟩
  choose num den hden_ne hden_eq using fun j : ℕ => hrep (dL.coeff j)
  let D : K[X] := ∏ j ∈ dL.support, den j
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  have hιD0 : ι D ≠ 0 := fun h0 => hD0 ((map_eq_zero_iff ι hι).mp h0)
  let num' : ℕ → K[X] := fun j => num j * ∏ k ∈ dL.support.erase j, den k
  let q : K[X][X] := ∑ j ∈ dL.support, C (num' j) * X ^ j
  have hq_map : q.map ι = C (ι D) * dL := by
    ext j
    simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hj : j ∈ dL.support
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one, num', map_mul]
        rw [← hden_eq j, mul_assoc, ← map_mul]
        have hmul : den j * ∏ k ∈ dL.support.erase j, den k = D :=
          Finset.mul_prod_erase dL.support den hj
        rw [hmul, mul_comm]
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hnj; exact absurd hj hnj
    · rw [Polynomial.notMem_support_iff.mp hj, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hjk : j ≠ k := fun h => hj (h ▸ hk)
      simp [hjk]
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hq_map
    exact (mul_ne_zero (by simp [hιD0]) hdL0) hq_map.symm
  let d : K[X][X] := q.primPart
  have hd_prim : d.IsPrimitive := q.isPrimitive_primPart
  have hq_eq : C q.content * d = q := (eq_C_content_mul_primPart q).symm
  have hc0 : q.content ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hq_eq; exact hq0 hq_eq.symm
  have hd0 : d ≠ 0 := hd_prim.ne_zero
  have hd_map : d.map ι = C ((ι q.content)⁻¹ * ι D) * dL := by
    have h1 := congr_arg (Polynomial.map ι) hq_eq
    rw [Polynomial.map_mul, Polynomial.map_C, hq_map] at h1
    have hιc0 : ι q.content ≠ 0 := fun h0 => hc0 ((map_eq_zero_iff ι hι).mp h0)
    calc
      d.map ι = C (ι q.content)⁻¹ * (C (ι q.content) * d.map ι) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hιc0, map_one, one_mul]
      _ = C ((ι q.content)⁻¹ * ι D) * dL := by rw [h1, ← mul_assoc, ← map_mul]
  have hd_dvd_dL : d.map ι ∣ dL := by
    refine ⟨C ((ι D)⁻¹ * ι q.content), ?_⟩
    rw [hd_map, mul_comm (C _ * dL), ← mul_assoc, ← map_mul]
    have hιc0 : ι q.content ≠ 0 := fun h0 => hc0 ((map_eq_zero_iff ι hι).mp h0)
    have : (ι D)⁻¹ * ι q.content * ((ι q.content)⁻¹ * ι D) = 1 := by
      calc
        (ι D)⁻¹ * ι q.content * ((ι q.content)⁻¹ * ι D)
            = (ι D)⁻¹ * (ι q.content * (ι q.content)⁻¹) * ι D := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hιc0, mul_one, inv_mul_cancel₀ hιD0]
    rw [this, map_one, one_mul]
  have hd_dvd_fL : d.map ι ∣ f.map ι := hd_dvd_dL.trans (EuclideanDomain.gcd_dvd_left fL gL)
  have hd_dvd_gL : d.map ι ∣ g.map ι := hd_dvd_dL.trans (EuclideanDomain.gcd_dvd_right fL gL)
  have hd_dvd_f : d ∣ f := hd_prim.dvd_of_fraction_map_dvd_fraction_map hd_dvd_fL
  have hd_dvd_g : d ∣ g := hd_prim.dvd_of_fraction_map_dvd_fraction_map hd_dvd_gL
  have hd_deg : 1 ≤ d.natDegree := by
    have : dL.natDegree ≤ (d.map ι).natDegree := by
      refine natDegree_le_of_dvd ⟨C ((ι q.content)⁻¹ * ι D), by rw [hd_map, mul_comm]⟩ ?_
      intro h0; exact hd0 ((Polynomial.map_eq_zero_iff hι).mp h0)
    rw [natDegree_map_eq_of_injective hι] at this
    omega
  rcases hd_dvd_f with ⟨e, he⟩
  have hlc : d.leadingCoeff.eval 0 ≠ 0 := by
    intro h0
    have hfle : f.leadingCoeff = d.leadingCoeff * e.leadingCoeff := by
      rw [he, leadingCoeff_mul]
    have : (f.coeff m).eval 0 = 0 := by
      rw [← hf_deg, ← leadingCoeff, hfle, eval_mul, h0, zero_mul]
    exact hfm this
  exact ⟨d, hd_deg, hlc, ⟨e, he⟩, hd_dvd_g⟩

/-- If `f.map (eval 0)` and `g.map (eval 0)` are coprime and `f` keeps its degree `m` at `0`,
    then `f` and `g` are coprime over `FractionRing K[X]`. -/
theorem isCoprime_frac_of_isCoprime_eval_zero {K : Type*} [Field K]
    {m : ℕ} {f g : K[X][X]} (hf : f.natDegree ≤ m) (hfm : (f.coeff m).eval 0 ≠ 0)
    (hcop : IsCoprime (f.map (evalRingHom 0)) (g.map (evalRingHom 0))) :
    IsCoprime (f.map (algebraMap K[X] (FractionRing K[X])))
      (g.map (algebraMap K[X] (FractionRing K[X]))) := by
  by_contra hnc
  rcases exists_common_dvd_of_not_isCoprime_frac hf hfm hnc with ⟨d, hd_deg, hlc, hdf, hdg⟩
  set d₀ := d.map (evalRingHom 0)
  have hd₀_f : d₀ ∣ f.map (evalRingHom 0) := Polynomial.map_dvd (evalRingHom 0) hdf
  have hd₀_g : d₀ ∣ g.map (evalRingHom 0) := Polynomial.map_dvd (evalRingHom 0) hdg
  have hu : IsUnit d₀ := hcop.isUnit_of_dvd' hd₀_f hd₀_g
  have hd₀_deg : d₀.natDegree = d.natDegree :=
    le_antisymm natDegree_map_le
      (le_natDegree_of_ne_zero (by rw [coeff_map]; exact hlc))
  have := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega

/-- Reversal `s^d p(1/s)` of a univariate polynomial `p` at degree `d`. -/
noncomputable def revPoly {R : Type*} [Semiring R] (d : ℕ) (p : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i)

@[simp] theorem revPoly_zero {R : Type*} [Semiring R] (d : ℕ) : revPoly d (0 : R[X]) = 0 := by
  simp [revPoly]

theorem revPoly_coeff {R : Type*} [Semiring R] (d : ℕ) (p : R[X]) (k : ℕ) :
    (revPoly d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  simp only [revPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (d - k)]
    · have : d - (d - k) = k := by omega
      simp [this]
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      have : k ≠ d - i := by omega
      simp [this]
    · intro hni; simp only [Finset.mem_range] at hni; omega
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : k ≠ d - i := by omega
    simp [this]

theorem revPoly_eval_zero {R : Type*} [Semiring R] (d : ℕ) (p : R[X]) :
    (revPoly d p).eval 0 = p.coeff d := by
  rw [← coeff_zero_eq_eval_zero, revPoly_coeff]
  simp

/-- Weighted reversal `s^w f(1/s, v/s^2)` of `f ∈ R[X][Y]` at weight `w`. -/
noncomputable def wrev {R : Type*} [Semiring R] (w : ℕ) (f : R[X][X]) : R[X][X] :=
  ∑ j ∈ Finset.range (w / 2 + 1), C (revPoly (w - 2 * j) (f.coeff j)) * X ^ j

theorem wrev_coeff {R : Type*} [Semiring R] (w : ℕ) (f : R[X][X]) (j : ℕ) :
    (wrev w f).coeff j = if 2 * j ≤ w then revPoly (w - 2 * j) (f.coeff j) else 0 := by
  simp only [wrev, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hnj; simp only [Finset.mem_range] at hnj; omega
  · refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have : j ≠ k := by omega
    simp [this]

theorem wrev_natDegree_le {R : Type*} [Semiring R] (w m : ℕ) {f : R[X][X]}
    (hf : f.natDegree ≤ m) : (wrev w f).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [wrev_coeff]
  split_ifs
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), revPoly_zero]
  · rfl

theorem wrev_map_eval_zero_coeff {R : Type*} [CommRing R] (w : ℕ) (f : R[X][X]) (j : ℕ) :
    ((wrev w f).map (evalRingHom 0)).coeff j =
      if 2 * j ≤ w then (f.coeff j).coeff (w - 2 * j) else 0 := by
  rw [coeff_map, wrev_coeff]
  split_ifs
  · exact revPoly_eval_zero _ _
  · simp

theorem wrev_coeff_eval_zero {R : Type*} [CommRing R] (w : ℕ) (f : R[X][X]) (j : ℕ) :
    ((wrev w f).coeff j).eval 0 =
      if 2 * j ≤ w then (f.coeff j).coeff (w - 2 * j) else 0 := by
  rw [wrev_coeff]
  split_ifs
  · exact revPoly_eval_zero _ _
  · simp

/-- Coprimality of weighted reversals over `FractionRing K[X]` implies coprimality of `f, g`. -/
theorem isCoprime_frac_of_wrev {K : Type*} [Field K] {wf wg : ℕ} {f g : K[X][X]}
    (hf : HasWeightedDeg f wf) (hg : HasWeightedDeg g wg)
    (hcop : IsCoprime ((wrev wf f).map (algebraMap K[X] (FractionRing K[X])))
      ((wrev wg g).map (algebraMap K[X] (FractionRing K[X])))) :
    IsCoprime (f.map (algebraMap K[X] (FractionRing K[X])))
      (g.map (algebraMap K[X] (FractionRing K[X]))) := by
  classical
  set L := FractionRing K[X]
  set ι : K[X] →+* L := algebraMap K[X] L
  have hι : Function.Injective ι := IsFractionRing.injective K[X] L
  have hX0 : ι X ≠ 0 := fun h0 => Polynomial.X_ne_zero ((map_eq_zero_iff ι hι).mp h0)
  let Φ : K[X] →+* L := eval₂RingHom (ι.comp C) (ι X)⁻¹
  have hΦ_rev : ∀ (d : ℕ) (p : K[X]), p.natDegree ≤ d →
      ι X ^ d * Φ p = ι (revPoly d p) := by
    intro d p hp
    simp only [Φ, revPoly, coe_eval₂RingHom, map_sum, map_mul, map_pow]
    rw [eval₂_eq_sum_range' (f := ι.comp C) (x := (ι X)⁻¹) (n := d + 1) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    simp only [RingHom.coe_comp, Function.comp_apply]
    have hpow : ι X ^ d * ((ι X)⁻¹) ^ i = ι X ^ (d - i) := by
      have : d = d - i + i := by omega
      conv_lhs => rw [this, pow_add]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hX0, one_pow, mul_one]
    calc
      ι X ^ d * (ι (C (p.coeff i)) * (ι X)⁻¹ ^ i)
          = ι (C (p.coeff i)) * (ι X ^ d * (ι X)⁻¹ ^ i) := by ring
      _ = ι (C (p.coeff i)) * ι X ^ (d - i) := by rw [hpow]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hrev : ι (revPoly p.natDegree p) = 0 := by
      rw [← hΦ_rev p.natDegree p le_rfl, hp, mul_zero]
    have hrev0 : revPoly p.natDegree p = 0 := (map_eq_zero_iff ι hι).mp hrev
    ext i
    rw [coeff_zero]
    by_cases hi : i ≤ p.natDegree
    · have := congr_arg (fun q : K[X] => q.coeff (p.natDegree - i)) hrev0
      rw [revPoly_coeff] at this
      simp only [show p.natDegree - i ≤ p.natDegree by omega, ↓reduceIte,
        show p.natDegree - (p.natDegree - i) = i by omega, coeff_zero] at this
      exact this
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  let ΦL : L →+* L := IsFractionRing.lift hΦ_inj
  have hΦL_ι : ∀ p : K[X], ΦL (ι p) = Φ p := IsFractionRing.lift_algebraMap hΦ_inj
  set s : L := (ι X)⁻¹
  have hs0 : s ≠ 0 := inv_ne_zero hX0
  let Ψ : L[X] →+* L[X] := eval₂RingHom (C.comp ΦL) (C (s ^ 2) * X)
  have hΨ_coeff : ∀ (q : L[X]) (j : ℕ), (Ψ q).coeff j = ΦL (q.coeff j) * (s ^ 2) ^ j := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      intro j; simp [hp j, hq j, add_mul]
    | monomial n a =>
      intro j
      simp only [Ψ, coe_eval₂RingHom, eval₂_monomial, RingHom.coe_comp, Function.comp_apply,
        mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
      split_ifs with h1 <;> simp_all
  have hΨ_wrev : ∀ (w : ℕ) (h : K[X][X]), HasWeightedDeg h w →
      C (ι X ^ w) * Ψ (h.map ι) = (wrev w h).map ι := by
    intro w h hh
    ext j
    rw [coeff_C_mul, hΨ_coeff, coeff_map, hΦL_ι, coeff_map, wrev_coeff]
    by_cases h0 : h.coeff j = 0
    · simp [h0]
    · have hw := hh j h0
      simp only [show 2 * j ≤ w by omega, ↓reduceIte]
      rw [← hΦ_rev (w - 2 * j) (h.coeff j) (by omega)]
      have hpow : ι X ^ w * (s ^ 2) ^ j = ι X ^ (w - 2 * j) := by
        rw [← pow_mul]
        have : w = w - 2 * j + 2 * j := by omega
        conv_lhs => rw [this, pow_add]
        rw [mul_assoc, ← mul_pow, show ι X * s = 1 from mul_inv_cancel₀ hX0, one_pow, mul_one]
      calc
        ι X ^ w * (Φ (h.coeff j) * (s ^ 2) ^ j)
            = ι X ^ w * (s ^ 2) ^ j * Φ (h.coeff j) := by ring
        _ = ι X ^ (w - 2 * j) * Φ (h.coeff j) := by rw [hpow]
  by_cases hf0 : f.map ι = 0
  · have hwf0 : (wrev wf f).map ι = 0 := by rw [← hΨ_wrev wf f hf, hf0, map_zero, mul_zero]
    rw [hf0, isCoprime_zero_left]
    rw [hwf0, isCoprime_zero_left] at hcop
    have hgu : IsUnit (Ψ (g.map ι)) := by
      rw [← hΨ_wrev wg g hg] at hcop
      exact isUnit_of_mul_isUnit_right hcop
    have hg_deg : (Ψ (g.map ι)).natDegree = 0 := natDegree_eq_zero_of_isUnit hgu
    have hg_nz : g.map ι ≠ 0 := by
      intro h0; rw [h0, map_zero] at hgu; exact not_isUnit_zero hgu
    have hgc : ∀ j, 0 < j → (g.map ι).coeff j = 0 := by
      intro j hj
      have := coeff_eq_zero_of_natDegree_lt (show (Ψ (g.map ι)).natDegree < j by omega)
      rw [hΨ_coeff] at this
      exact (map_eq_zero ΦL).mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero _ (pow_ne_zero _ hs0)))
    have hg_eq : g.map ι = C ((g.map ι).coeff 0) := Polynomial.ext fun j => by
      cases j with
      | zero => simp
      | succ k => simp [hgc _ (Nat.succ_pos k)]
    rw [hg_eq] at hg_nz ⊢
    exact (isUnit_iff_ne_zero.mpr (fun hc => hg_nz (by simp [hc]))).map C
  · by_contra hnc
    set d := EuclideanDomain.gcd (f.map ι) (g.map ι)
    have hd0 : d ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hd_nu : ¬ IsUnit d := by
      intro hu
      rcases hu with ⟨u, hu⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (f.map ι) (g.map ι)
      refine hnc ⟨EuclideanDomain.gcdA (f.map ι) (g.map ι) * u⁻¹.val,
        EuclideanDomain.gcdB (f.map ι) (g.map ι) * u⁻¹.val, ?_⟩
      calc
        EuclideanDomain.gcdA _ _ * u⁻¹.val * f.map ι +
            EuclideanDomain.gcdB _ _ * u⁻¹.val * g.map ι
            = (f.map ι * EuclideanDomain.gcdA _ _ + g.map ι * EuclideanDomain.gcdB _ _) *
              u⁻¹.val := by ring
        _ = 1 := by rw [← hbez]; change d * u⁻¹.val = 1; rw [← hu, Units.mul_inv]
    have hd_deg : 1 ≤ d.natDegree := by
      by_contra hlt
      have h0 : d.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hd0 hd_nu
      exact hd_nu ((isUnit_iff_ne_zero.mpr (fun hc => hd0 (by simp [hc]))).map C)
    have hΨd_f : Ψ d ∣ (wrev wf f).map ι := by
      rw [← hΨ_wrev wf f hf]
      exact dvd_mul_of_dvd_right (map_dvd Ψ (EuclideanDomain.gcd_dvd_left _ _)) _
    have hΨd_g : Ψ d ∣ (wrev wg g).map ι := by
      rw [← hΨ_wrev wg g hg]
      exact dvd_mul_of_dvd_right (map_dvd Ψ (EuclideanDomain.gcd_dvd_right _ _)) _
    have hΨd_u : IsUnit (Ψ d) := hcop.isUnit_of_dvd' hΨd_f hΨd_g
    have hΨd_deg : (Ψ d).natDegree = 0 := natDegree_eq_zero_of_isUnit hΨd_u
    have hlc0 : (Ψ d).coeff d.natDegree = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hΨ_coeff] at hlc0
    have hdlc : d.coeff d.natDegree = 0 :=
      (map_eq_zero ΦL).mp ((mul_eq_zero.mp hlc0).resolve_right (pow_ne_zero _ (pow_ne_zero _ hs0)))
    exact leadingCoeff_ne_zero.mpr hd0 hdlc

/-- If `C α * X - C β` (`α ≠ 0`) divides a polynomial `P` of degree `≤ 3` over a domain `R`,
    then evaluating homogeneously at `(β, α)` yields `0` in `R`. -/
theorem homog3_eq_zero_of_linear_dvd {R : Type*} [CommRing R] [IsDomain R]
    {α β : R} (hα : α ≠ 0) {P : R[X]} (hP : P.natDegree ≤ 3) (hdvd : C α * X - C β ∣ P) :
    P.coeff 0 * α ^ 3 + P.coeff 1 * α ^ 2 * β + P.coeff 2 * α * β ^ 2 + P.coeff 3 * β ^ 3 = 0 := by
  rcases hdvd with ⟨Q, hQ⟩
  have hL_deg : (C α * X - C β).natDegree = 1 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by simp [hα]))
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hL0 : C α * X - C β ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hL_deg; omega
  have hQ3 : Q.coeff 3 = 0 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hmul : P.natDegree = 1 + Q.natDegree := by
        rw [hQ, natDegree_mul hL0 hQ0, hL_deg]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hc : ∀ k, P.coeff k =
      (if k = 0 then 0 else α * Q.coeff (k - 1)) - β * Q.coeff k := by
    intro k
    have := congr_arg (fun f : R[X] => f.coeff k) hQ
    rw [this, sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_C_mul]
    cases k with
    | zero => simp
    | succ n => simp
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  simp only [↓reduceIte, one_ne_zero, Nat.succ_ne_zero,
    Nat.add_one_sub_one, hQ3, mul_zero, sub_zero, zero_sub] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  ring

end Sixteen
