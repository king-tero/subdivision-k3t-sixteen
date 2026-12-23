import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Core definitions for the symmetric incidence graph avoiding `K'_{3,16}`

Faithful formalization of the graph, one-subdivisions, extremal number, and
centre equations from *The Turán number of the one-subdivision of K_{3,t} for t ≥ 16*.
-/

namespace Sixteen

/-- The symmetric quartic form `F(a, t) = a³ t + a² t² + a t³`. -/
def Fpoly {R : Type*} [CommRing R] (a t : R) : R :=
  a ^ 3 * t + a ^ 2 * t ^ 2 + a * t ^ 3

theorem Fpoly_symm {R : Type*} [CommRing R] (a t : R) : Fpoly a t = Fpoly t a := by
  simp only [Fpoly]; ring

/-- Incidence relation between `(a, b, c)` in the first part and `(t, p, r)` in the second. -/
def incRel {R : Type*} [CommRing R] (u v : R × R × R) : Prop :=
  u.2.1 + v.2.1 = u.1 * v.1 ∧ u.2.2 + v.2.2 = Fpoly u.1 v.1

theorem incRel_symm {R : Type*} [CommRing R] {u v : R × R × R} :
    incRel u v ↔ incRel v u := by
  simp only [incRel, add_comm, mul_comm, Fpoly_symm]

/-- Vertex set of the bipartite incidence graph over `R`: two copies of `R³`. -/
abbrev IncVert (R : Type*) := (R × R × R) ⊕ (R × R × R)

/-- The symmetric bipartite incidence graph over `R` of Section 2. -/
def incGraph (R : Type*) [CommRing R] : SimpleGraph (IncVert R) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr v => incRel u v
    | Sum.inr v, Sum.inl u => incRel u v
    | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u) h <;> exact h⟩

/-- Vertex set of the one-subdivision `K'_{s,t}` of `K_{s,t}`:
    `s` bases, `t` centres, and `s * t` distinct subdividing vertices. -/
abbrev SubdivKVert (s t : ℕ) := Fin s ⊕ Fin t ⊕ (Fin s × Fin t)

/-- The one-subdivision `K'_{s,t}` of `K_{s,t}`. -/
def SubdivK (s t : ℕ) : SimpleGraph (SubdivKVert s t) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inr (Sum.inr (i', _)) => i = i'
    | Sum.inr (Sum.inr (i', _)), Sum.inl i => i = i'
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (_, j')) => j = j'
    | Sum.inr (Sum.inr (_, j')), Sum.inr (Sum.inl j) => j = j'
    | _, _ => False
  symm := ⟨by rintro (i | j | ⟨i, j⟩) (i' | j' | ⟨i', j'⟩) h <;> exact h⟩
  loopless := ⟨by rintro (i | j | ⟨i, j⟩) h <;> exact h⟩

/-- Vertex set of the one-subdivision `K'_α` of the complete graph on `α`:
    branch vertices `α` and one subdividing vertex per unordered pair `{u, v}` with `u ≠ v`. -/
abbrev SubdivCliqueVert (α : Type*) := α ⊕ { e : Sym2 α // ¬ e.IsDiag }

/-- The one-subdivision of the complete graph on `α`. -/
def SubdivClique (α : Type*) : SimpleGraph (SubdivCliqueVert α) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inr e => a ∈ e.1
    | Sum.inr e, Sum.inl a => a ∈ e.1
    | _, _ => False
  symm := ⟨by rintro (a | e) (a' | e') h <;> exact h⟩
  loopless := ⟨by rintro (a | e) h <;> exact h⟩

/-- A graph `G` is `H`-free if it contains no injective (not necessarily induced) subgraph copy
    of `H`. -/
def IsHFree {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  IsEmpty (H.Copy G)

/-- The Turán (extremal) number `ex(n, H)`: the maximum number of edges in a simple graph
    on `Fin n` containing no subgraph copy of `H`. -/
noncomputable def extremalNumber {W : Type*} (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree H G ∧ G.edgeSet.ncard = m }

/-- A vertex `X` in `incGraph R` is a possible centre for three vertices `A₁, A₂, A₃`
    (all in the first part, or all in the second part) if `X` is distinct from each `Aᵢ`
    and there exist three pairwise distinct vertices `M₁, M₂, M₃` with `Aᵢ ~ Mᵢ ~ X`. -/
def IsPossibleCentre {R : Type*} [CommRing R] (A₁ A₂ A₃ X : IncVert R) : Prop :=
  X ≠ A₁ ∧ X ≠ A₂ ∧ X ≠ A₃ ∧
  ∃ M₁ M₂ M₃ : IncVert R,
    M₁ ≠ M₂ ∧ M₁ ≠ M₃ ∧ M₂ ≠ M₃ ∧
    (incGraph R).Adj A₁ M₁ ∧ (incGraph R).Adj X M₁ ∧
    (incGraph R).Adj A₂ M₂ ∧ (incGraph R).Adj X M₂ ∧
    (incGraph R).Adj A₃ M₃ ∧ (incGraph R).Adj X M₃

/-- The slope `t_A(x, y) = (y - b) / (x - a)` of Section 2. -/
def slope {K : Type*} [Field K] (A : K × K × K) (x y : K) : K :=
  (y - A.2.1) / (x - A.1)

/-- The rational function `Z_A(x, y) = c + F(x, t) - F(a, t)` with `t = (y - b) / (x - a)`. -/
def Zval {K : Type*} [Field K] (A : K × K × K) (x y : K) : K :=
  A.2.2 + Fpoly x (slope A x y) - Fpoly A.1 (slope A x y)

/-- Admissible solution `(x, y, z)` of the centre equations over a field `K` (Section 3):
    `x ≠ aᵢ`, `z = Zᵢ(x, y)`, and the three slopes `tᵢ` are pairwise distinct. -/
def IsAdmissible {K : Type*} [Field K] (A₁ A₂ A₃ : K × K × K) (p : K × K × K) : Prop :=
  p.1 ≠ A₁.1 ∧ p.1 ≠ A₂.1 ∧ p.1 ≠ A₃.1 ∧
  p.2.2 = Zval A₁ p.1 p.2.1 ∧
  p.2.2 = Zval A₂ p.1 p.2.1 ∧
  p.2.2 = Zval A₃ p.1 p.2.1 ∧
  slope A₁ p.1 p.2.1 ≠ slope A₂ p.1 p.2.1 ∧
  slope A₁ p.1 p.2.1 ≠ slope A₃ p.1 p.2.1 ∧
  slope A₂ p.1 p.2.1 ≠ slope A₃ p.1 p.2.1

/-- The cleared-denominator polynomial `P_A(x, y, z)` of equation (7). -/
def clearedEval {R : Type*} [CommRing R] (A : R × R × R) (p : R × R × R) : R :=
  let a := A.1; let b := A.2.1; let c := A.2.2
  let x := p.1; let y := p.2.1; let z := p.2.2
  (x - a) ^ 2 * (z - c)
    - (x - a) ^ 2 * (x ^ 2 + a * x + a ^ 2) * (y - b)
    - (x ^ 2 - a ^ 2) * (y - b) ^ 2
    - (y - b) ^ 3

/-- The open-set nonvanishing condition for admissibility in the cleared system:
    `x ≠ aᵢ` and `(y - bᵢ)(x - aⱼ) ≠ (y - bⱼ)(x - aᵢ)`. -/
def OpenCond {R : Type*} [CommRing R] (A₁ A₂ A₃ : R × R × R) (p : R × R × R) : Prop :=
  p.1 ≠ A₁.1 ∧ p.1 ≠ A₂.1 ∧ p.1 ≠ A₃.1 ∧
  (p.2.1 - A₁.2.1) * (p.1 - A₂.1) ≠ (p.2.1 - A₂.2.1) * (p.1 - A₁.1) ∧
  (p.2.1 - A₁.2.1) * (p.1 - A₃.1) ≠ (p.2.1 - A₃.2.1) * (p.1 - A₁.1) ∧
  (p.2.1 - A₂.2.1) * (p.1 - A₃.1) ≠ (p.2.1 - A₃.2.1) * (p.1 - A₂.1)

/-- Embed a triple of coordinates along a ring homomorphism `f`. -/
def mapTriple {R S : Type*} (f : R → S) (A : R × R × R) : S × S × S :=
  (f A.1, f A.2.1, f A.2.2)

end Sixteen
