module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lau, Filippo Pecci, Jesse D.
   Jenkins, "A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling to
   Generate Alternatives", arXiv:2510.26029, https://arxiv.org/abs/2510.26029v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.Benders.PolyhedralMasterAttainment
public import PaperLib.Optimization.IntegerProgramming.Basic

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Problem Formulations, Subproblem Duality, and Equivalent MGA Reformulation

Formalizes the least-cost capacity expansion linear program, monolithic MGA
problem (`\label{eq:MMGA}`, Equation (3)), operational Benders cut-generating subproblems and
Lagrangian cuts, and the decomposed
MGA master reformulation (`\label{eq:master}`, Equation (8), Theorem 1) with general polyhedral
and compact attainment from Section 2 of Michael Lau, Filippo Pecci, and Jesse D. Jenkins,
*A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling to Generate
Alternatives* (`arXiv:2510.26029v1`, `Sections/Section2.tex`).

## Main declarations

- **Polyhedral attainment**: `isConvexPolyhedron_halfspacePolyhedron`,
  `isConvexPolyhedron_iff_exists_halfspacePolyhedron`,
  `exists_isMinOn_dotProduct_of_isConvexPolyhedron`,
  `exists_isMinOn_prod_dotProduct_of_isConvexPolyhedron`.
- **Least-cost & monolithic MGA**: `leastCostObj`, `IsLeastCostFeasible`, `IsLeastCostOptimal`,
  `leastCostOptimalValue`, `exists_isLeastCostOptimal_of_{isConvexPolyhedron,isCompact}`,
  `mgaObj`, `IsMonolithicMGAFeasible`, `IsMonolithicMGAOptimal`, `monolithicMGAOptimalValue`,
  `exists_isMonolithicMGAOptimal_of_{isConvexPolyhedron,isCompact}`, `mgaBudget`.
- **Operational subproblems & cuts**: `IsSubproblemFeasible`, `IsSubproblemOptimal`,
  `subproblemCost`, `convexOn_subproblemCost`, `exists_isSubproblemOptimal_of_polyhedron`,
  `IsSubproblemLagrangeMultiplier`, `bendersAffineCut`, `bendersAffineCut_le_subproblemCost`,
  `exists_isSubproblemLagrangeMultiplier_of_polyhedron`.
- **Decomposed MGA & Theorem 1 equivalence**: `decomposedMGACost`, `decomposedMGABudget`,
  `IsDecomposedMGAFeasible`, `IsDecomposedMGAOptimal`, `decomposedMGAOptimalValue`,
  `exists_isMonolithicMGAFeasible_iff_isDecomposedMGAFeasible`,
  `isDecomposedMGAOptimal_of_isMonolithicMGAOptimal`,
  `isMonolithicMGAOptimal_of_isDecomposedMGAOptimal`,
  `monolithicMGAOptimalValue_eq_decomposedMGAOptimalValue`,
  `exists_isDecomposedMGAOptimal_of_{isConvexPolyhedron,isCompact}`,
  `exists_twoPeriod_mga_equivalence_witness`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_26029

open Optimization

/-! ### 1. Polyhedral LP attainment and half-space characterization on `m → ℝ` -/

section PolyhedralAttainment

/-- Every finite-row matrix half-space system `D.halfspacePolyhedron e` in `m → ℝ` is a convex
polyhedron in the sense of `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_halfspacePolyhedron {r m : Type*} [Finite r] [Fintype m]
    (D : Matrix r m ℝ) (e : r → ℝ) :
    TauCeti.IsConvexPolyhedron (D.halfspacePolyhedron e) := by
  let g (i : r) : (m → ℝ) →ᴬ[ℝ] ℝ :=
    ((LinearMap.proj i ∘ₗ D.mulVecLin).toContinuousLinearMap).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (m → ℝ) (e i)
  have hEq : D.halfspacePolyhedron e = {y : m → ℝ | ∀ i, g i y ≤ 0} := by
    ext y; simp [g, Matrix.halfspacePolyhedron_def, Pi.le_def]
  exact hEq ▸ TauCeti.isConvexPolyhedron_setOf_forall g

/-- On a finite-dimensional coordinate space `m → ℝ`, a set `S` satisfies
`TauCeti.IsConvexPolyhedron S` if and only if it is cut out by a finite matrix half-space system
`D.halfspacePolyhedron e` for some `q : ℕ`, `D : Matrix (Fin q) m ℝ`, and `e : Fin q → ℝ`. -/
theorem isConvexPolyhedron_iff_exists_halfspacePolyhedron {m : Type*} [Fintype m]
    {S : Set (m → ℝ)} :
    TauCeti.IsConvexPolyhedron S ↔
      ∃ (q : ℕ) (D : Matrix (Fin q) m ℝ) (e : Fin q → ℝ), S = D.halfspacePolyhedron e :=
  Optimization.isConvexPolyhedron_iff_exists_halfspacePolyhedron

/-- Every nonempty finite-row half-space polyhedron `D.halfspacePolyhedron e` in `m → ℝ` on which
the linear objective `d₀ ⬝ᵥ ·` is bounded below attains a minimum of `d₀ ⬝ᵥ ·`. -/
theorem exists_isMinOn_dotProduct_halfspacePolyhedron {r m : Type*} [Finite r] [Fintype m]
    {D : Matrix r m ℝ} {e : r → ℝ} {d₀ : m → ℝ}
    (hNe : (D.halfspacePolyhedron e).Nonempty)
    (hBdd : BddBelow ((d₀ ⬝ᵥ ·) '' D.halfspacePolyhedron e)) :
    ∃ y ∈ D.halfspacePolyhedron e, IsMinOn (d₀ ⬝ᵥ ·) (D.halfspacePolyhedron e) y :=
  Optimization.exists_isMinOn_dotProduct_halfspacePolyhedron hNe hBdd

/-- Every nonempty convex polyhedron `S` in `m → ℝ` on which `d₀ ⬝ᵥ ·` is bounded below attains a
minimum of `d₀ ⬝ᵥ ·`. -/
theorem exists_isMinOn_dotProduct_of_isConvexPolyhedron {m : Type*} [Fintype m]
    {S : Set (m → ℝ)} (hS : TauCeti.IsConvexPolyhedron S) {d₀ : m → ℝ}
    (hNe : S.Nonempty) (hBdd : BddBelow ((d₀ ⬝ᵥ ·) '' S)) :
    ∃ y ∈ S, IsMinOn (d₀ ⬝ᵥ ·) S y :=
  Optimization.exists_isMinOn_dotProduct_of_isConvexPolyhedron hS hNe hBdd

/-- Every nonempty subset `S` of `(n → ℝ) × (P → ℝ)` cut out by a convex polyhedron `X` on the
first factor together with finitely many joint affine inequalities `a k ⬝ᵥ x + β k ⬝ᵥ θ ≤ rhs k`
attains a minimum of any joint linear objective `u ⬝ᵥ x + v ⬝ᵥ θ` bounded below on `S`. -/
theorem exists_isMinOn_prod_dotProduct_of_isConvexPolyhedron {P n κ : Type*}
    [Fintype P] [Fintype n] [Finite κ]
    {X : Set (n → ℝ)} (hPolyX : TauCeti.IsConvexPolyhedron X)
    (a : κ → n → ℝ) (β : κ → P → ℝ) (rhs : κ → ℝ) (u : n → ℝ) (v : P → ℝ)
    (hNe : ({xθ : (n → ℝ) × (P → ℝ) |
      xθ.1 ∈ X ∧ ∀ k : κ, a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k}).Nonempty)
    (hBdd : BddBelow ((fun xθ : (n → ℝ) × (P → ℝ) ↦ u ⬝ᵥ xθ.1 + v ⬝ᵥ xθ.2) ''
      {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : κ, a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k})) :
    ∃ xθ ∈ {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : κ, a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k},
      IsMinOn (fun xθ : (n → ℝ) × (P → ℝ) ↦ u ⬝ᵥ xθ.1 + v ⬝ᵥ xθ.2)
        {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : κ, a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k} xθ :=
  Optimization.exists_isMinOn_prod_dotProduct_of_isConvexPolyhedron hPolyX a β rhs u v hNe hBdd

end PolyhedralAttainment

/-! ### 2. Least-cost capacity expansion planning problem -/

section LeastCostObj
variable {P n m : Type*} [Fintype P] [Fintype n] [Fintype m]

/-- Total system cost objective `c ⬝ᵥ x + ∑ p, d p ⬝ᵥ y p` combining fixed planning costs and
summed period operational costs. -/
def leastCostObj (c : n → ℝ) (d : P → m → ℝ) (x : n → ℝ) (y : P → m → ℝ) : ℝ :=
  c ⬝ᵥ x + ∑ p : P, d p ⬝ᵥ y p

lemma leastCostObj_def (c : n → ℝ) (d : P → m → ℝ) (x : n → ℝ) (y : P → m → ℝ) :
    leastCostObj c d x y = c ⬝ᵥ x + ∑ p : P, d p ⬝ᵥ y p := rfl
@[simp, grind =] lemma leastCostObj_apply (c : n → ℝ) (d : P → m → ℝ) (x : n → ℝ)
    (y : P → m → ℝ) : leastCostObj c d x y = c ⬝ᵥ x + ∑ p : P, d p ⬝ᵥ y p := rfl

end LeastCostObj

section LeastCostFeasible
variable {P n m r : Type*} [Fintype n] [Fintype m]

/-- Joint feasibility of planning decisions `x` and period operational decisions `y` in the
least-cost capacity expansion problem: `x ∈ X` together with `y p ∈ Y p` and the coupling
constraints `A p *ᵥ x + B p *ᵥ y p ≤ b p` for every period `p : P`. -/
def IsLeastCostFeasible (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (x : n → ℝ) (y : P → m → ℝ) : Prop :=
  x ∈ X ∧ ∀ p : P, y p ∈ Y p ∧ A p *ᵥ x + B p *ᵥ y p ≤ b p

lemma isLeastCostFeasible_def (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (x : n → ℝ) (y : P → m → ℝ) :
    IsLeastCostFeasible A B b X Y x y =
      (x ∈ X ∧ ∀ p : P, y p ∈ Y p ∧ A p *ᵥ x + B p *ᵥ y p ≤ b p) := rfl

variable {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ} {b : P → r → ℝ}
  {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {x : n → ℝ} {y : P → m → ℝ}

@[simp, grind =] lemma isLeastCostFeasible_iff :
    IsLeastCostFeasible A B b X Y x y ↔
      x ∈ X ∧ ∀ p : P, y p ∈ Y p ∧ A p *ᵥ x + B p *ᵥ y p ≤ b p := Iff.rfl
/-- Planning-domain membership of a least-cost feasible pair `(x, y)`. -/
theorem IsLeastCostFeasible.mem_plan (h : IsLeastCostFeasible A B b X Y x y) : x ∈ X := h.1
/-- Period operational-domain membership of a least-cost feasible pair `(x, y)`. -/
theorem IsLeastCostFeasible.mem_oper (h : IsLeastCostFeasible A B b X Y x y) (p : P) :
    y p ∈ Y p := (h.2 p).1
/-- Period coupling inequality satisfied by a least-cost feasible pair `(x, y)`. -/
theorem IsLeastCostFeasible.coupling_le (h : IsLeastCostFeasible A B b X Y x y) (p : P) :
    A p *ᵥ x + B p *ᵥ y p ≤ b p := (h.2 p).2

/-- Joint feasible set of the least-cost planning problem in `(n → ℝ) × (P → m → ℝ)`. -/
def leastCostFeasibleSet (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) : Set ((n → ℝ) × (P → m → ℝ)) :=
  {xy | IsLeastCostFeasible A B b X Y xy.1 xy.2}

lemma leastCostFeasibleSet_def (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) :
    leastCostFeasibleSet A B b X Y = {xy | IsLeastCostFeasible A B b X Y xy.1 xy.2} := rfl
@[simp, grind =] lemma mem_leastCostFeasibleSet_iff {xy : (n → ℝ) × (P → m → ℝ)} :
    xy ∈ leastCostFeasibleSet A B b X Y ↔ IsLeastCostFeasible A B b X Y xy.1 xy.2 := Iff.rfl

/-- If the planning set `X` and every operational set `Y p` are convex, then
`leastCostFeasibleSet A B b X Y` is convex. -/
theorem convex_leastCostFeasibleSet (hX : Convex ℝ X) (hY : ∀ p : P, Convex ℝ (Y p)) :
    Convex ℝ (leastCostFeasibleSet A B b X Y) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ α β hα hβ hαβ
  rw [mem_leastCostFeasibleSet_iff, isLeastCostFeasible_iff] at h₁ h₂ ⊢
  refine ⟨hX h₁.1 h₂.1 hα hβ hαβ, fun p ↦ ⟨hY p (h₁.2 p).1 (h₂.2 p).1 hα hβ hαβ, fun i ↦ ?_⟩⟩
  change (A p *ᵥ (α • x₁ + β • x₂) + B p *ᵥ (α • y₁ p + β • y₂ p)) i ≤ b p i
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (A p *ᵥ x₁) i + (B p *ᵥ y₁ p) i ≤ b p i := (h₁.2 p).2 i
  have h2 : (A p *ᵥ x₂) i + (B p *ᵥ y₂ p) i ≤ b p i := (h₂.2 p).2 i
  calc
    α * (A p *ᵥ x₁) i + β * (A p *ᵥ x₂) i + (α * (B p *ᵥ y₁ p) i + β * (B p *ᵥ y₂ p) i) =
        α * ((A p *ᵥ x₁) i + (B p *ᵥ y₁ p) i) + β * ((A p *ᵥ x₂) i + (B p *ᵥ y₂ p) i) := by ring
    _ ≤ α * b p i + β * b p i :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)
    _ = (α + β) * b p i := by ring
    _ = b p i := by rw [hαβ, one_mul]

end LeastCostFeasible

section LeastCostOptimal
variable {P n m r : Type*} [Fintype P] [Fintype n] [Fintype m]

/-- Optimality of `(x, y)` for the least-cost planning problem: `(x, y)` is feasible and achieves
the minimum of `leastCostObj c d` over all least-cost feasible pairs. -/
def IsLeastCostOptimal (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (x : n → ℝ) (y : P → m → ℝ) : Prop :=
  IsLeastCostFeasible A B b X Y x y ∧
    ∀ x' y', IsLeastCostFeasible A B b X Y x' y' → leastCostObj c d x y ≤ leastCostObj c d x' y'

lemma isLeastCostOptimal_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (x : n → ℝ) (y : P → m → ℝ) :
    IsLeastCostOptimal c d A B b X Y x y =
      (IsLeastCostFeasible A B b X Y x y ∧
        ∀ x' y', IsLeastCostFeasible A B b X Y x' y' →
          leastCostObj c d x y ≤ leastCostObj c d x' y') := rfl

variable {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {x x' : n → ℝ} {y y' : P → m → ℝ}

@[simp, grind =] lemma isLeastCostOptimal_iff :
    IsLeastCostOptimal c d A B b X Y x y ↔
      IsLeastCostFeasible A B b X Y x y ∧
        ∀ x' y', IsLeastCostFeasible A B b X Y x' y' →
          leastCostObj c d x y ≤ leastCostObj c d x' y' := Iff.rfl
/-- Every least-cost optimal pair is least-cost feasible. -/
theorem IsLeastCostOptimal.isLeastCostFeasible (h : IsLeastCostOptimal c d A B b X Y x y) :
    IsLeastCostFeasible A B b X Y x y := h.1
/-- Objective bound of a least-cost optimal pair against any least-cost feasible competitor. -/
theorem IsLeastCostOptimal.leastCostObj_le (h : IsLeastCostOptimal c d A B b X Y x y)
    (h' : IsLeastCostFeasible A B b X Y x' y') :
    leastCostObj c d x y ≤ leastCostObj c d x' y' := h.2 x' y' h'

/-- Infimal total system cost over `leastCostFeasibleSet A B b X Y`. -/
noncomputable def leastCostOptimalValue (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) : ℝ :=
  sInf ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y)

lemma leastCostOptimalValue_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) :
    leastCostOptimalValue c d A B b X Y =
      sInf ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y) := rfl
@[simp, grind =] lemma leastCostOptimalValue_apply (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) :
    leastCostOptimalValue c d A B b X Y =
      sInf ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y) := rfl

/-- Any least-cost optimal solution `(x, y)` achieves `leastCostOptimalValue c d A B b X Y`. -/
theorem IsLeastCostOptimal.leastCostObj_eq_leastCostOptimalValue
    (hOpt : IsLeastCostOptimal c d A B b X Y x y) :
    leastCostObj c d x y = leastCostOptimalValue c d A B b X Y := by
  rw [leastCostOptimalValue_apply]
  exact (sInf_eq_value_of_isMinOn (S := leastCostFeasibleSet A B b X Y)
    (f := fun xy ↦ leastCostObj c d xy.1 xy.2) (x := (x, y))
    (fun xy hxy ↦ hOpt.2 xy.1 xy.2 hxy) hOpt.1).symm

private theorem exists_isMinOn_leastCost_constrained [Finite r]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (a₀ : n → ℝ) (β₀ : P → m → ℝ) (rhs₀ : ℝ) (u : n → ℝ) (v : P → m → ℝ)
    {S : Set ((n → ℝ) × (P → m → ℝ))} (hNe : S.Nonempty)
    (hS : ∀ xy, xy ∈ S ↔
      IsLeastCostFeasible A B b X Y xy.1 xy.2 ∧ a₀ ⬝ᵥ xy.1 + ∑ p, β₀ p ⬝ᵥ xy.2 p ≤ rhs₀)
    (hBdd : BddBelow ((fun xy : (n → ℝ) × (P → m → ℝ) ↦ u ⬝ᵥ xy.1 + ∑ p, v p ⬝ᵥ xy.2 p) '' S)) :
    ∃ x y, (x, y) ∈ S ∧ ∀ x' y', (x', y') ∈ S →
      u ⬝ᵥ x + ∑ p, v p ⬝ᵥ y p ≤ u ⬝ᵥ x' + ∑ p, v p ⬝ᵥ y' p := by
  classical
  choose q DY eY hYEq using fun p : P ↦
    Optimization.isConvexPolyhedron_iff_exists_halfspacePolyhedron.mp (hPolyY p)
  have hEq (x) (θ) : (x ∈ X ∧ ∀ idx : ((Σ p, Fin (q p)) ⊕ (P × r)) ⊕ Unit,
      Sum.elim (Sum.elim (fun _ ↦ (0 : n → ℝ)) fun pk ↦ A pk.1 pk.2) (fun _ ↦ a₀) idx ⬝ᵥ x +
      Sum.elim (Sum.elim (fun pi (pm : P × m) ↦ if pm.1 = pi.1 then DY pi.1 pi.2 pm.2 else 0)
        fun pk (pm : P × m) ↦ if pm.1 = pk.1 then B pk.1 pk.2 pm.2 else 0)
        (fun _ ↦ Function.uncurry β₀) idx ⬝ᵥ θ ≤
      Sum.elim (Sum.elim (fun pi ↦ eY pi.1 pi.2) fun pk ↦ b pk.1 pk.2) (fun _ ↦ rhs₀) idx) ↔
      (x, Function.curry θ) ∈ S := by
    rw [hS, isLeastCostFeasible_iff]
    simp [hYEq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sigma.forall, forall_and,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; tauto
  have hObj (x) (θ) : u ⬝ᵥ x + Function.uncurry v ⬝ᵥ θ = u ⬝ᵥ x + ∑ p, v p ⬝ᵥ Function.curry θ p :=
    by simp [dotProduct, Fintype.sum_prod_type]
  obtain ⟨⟨x₀, y₀⟩, h₀⟩ := hNe; obtain ⟨δ, hδ⟩ := hBdd
  obtain ⟨⟨xStar, θStar⟩, hMem, hMin⟩ :=
    Optimization.exists_isMinOn_prod_dotProduct_of_isConvexPolyhedron
      hPolyX _ _ _ u (Function.uncurry v) ⟨(x₀, Function.uncurry y₀), (hEq x₀ _).mpr h₀⟩
      ⟨δ, by rintro _ ⟨⟨x, θ⟩, h, rfl⟩; dsimp; rw [hObj]; exact hδ ⟨_, (hEq x θ).mp h, rfl⟩⟩
  refine ⟨xStar, Function.curry θStar, (hEq xStar θStar).mp hMem, fun x' y' hF' ↦ ?_⟩
  have hLe := hMin (show (x', Function.uncurry y') ∈ _ from (hEq x' (Function.uncurry y')).mpr hF')
  change u ⬝ᵥ xStar + Function.uncurry v ⬝ᵥ θStar ≤ u ⬝ᵥ x' + Function.uncurry v ⬝ᵥ _ at hLe
  rwa [hObj, hObj] at hLe

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    exact hEq ▸ (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_leastCostObj (c : n → ℝ) (d : P → m → ℝ) :
    Continuous (fun xy : (n → ℝ) × (P → m → ℝ) ↦ leastCostObj c d xy.1 xy.2) :=
  (continuous_finset_sum_real Finset.univ _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp continuous_fst)).add
    (continuous_finset_sum_real Finset.univ _ fun p _ ↦ continuous_finset_sum_real Finset.univ _
      fun j _ ↦ continuous_const.mul
        ((continuous_apply j).comp ((continuous_apply p).comp continuous_snd)))

private lemma isCompact_leastCostFeasibleSet {P' : Type*}
    {A : P' → Matrix r n ℝ} {B : P' → Matrix r m ℝ} {b : P' → r → ℝ}
    {Y : P' → Set (m → ℝ)} (hCompactX : IsCompact X) (hCompactY : ∀ p : P', IsCompact (Y p)) :
    IsCompact (leastCostFeasibleSet A B b X Y) := by
  have hEq : leastCostFeasibleSet A B b X Y =
      (X ×ˢ Set.univ.pi Y) ∩ ⋂ (p : P') (i : r),
        {xy : (n → ℝ) × (P' → m → ℝ) | (A p *ᵥ xy.1 + B p *ᵥ xy.2 p) i ≤ b p i} := by
    ext ⟨x, y⟩; simp [Pi.le_def, forall_and, and_assoc]
  refine hEq ▸ (hCompactX.prod (isCompact_univ_pi hCompactY)).inter_right
    (isClosed_iInter fun p ↦ isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const)
  exact (continuous_finset_sum_real Finset.univ _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp continuous_fst)).add
    (continuous_finset_sum_real Finset.univ _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp ((continuous_apply p).comp continuous_snd)))

/-- General polyhedral attainment for the least-cost capacity expansion problem. -/
theorem exists_isLeastCostOptimal_of_isConvexPolyhedron [Finite r]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hNe : (leastCostFeasibleSet A B b X Y).Nonempty)
    (hBdd : BddBelow ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y)) :
    ∃ x y, IsLeastCostOptimal c d A B b X Y x y :=
  exists_isMinOn_leastCost_constrained (A := A) (B := B) (b := b) hPolyX hPolyY 0 0 0 c d hNe
    (fun xy ↦ by simp) hBdd

/-- Compact attainment for the least-cost capacity expansion problem: if `X` and every `Y p` are
compact and the joint feasible set is nonempty, then a least-cost optimal pair `(x, y)` exists. -/
theorem exists_isLeastCostOptimal_of_isCompact
    (hCompactX : IsCompact X) (hCompactY : ∀ p : P, IsCompact (Y p))
    (hNe : (leastCostFeasibleSet A B b X Y).Nonempty) :
    ∃ x y, IsLeastCostOptimal c d A B b X Y x y := by
  obtain ⟨⟨x, y⟩, hMem, hMin⟩ :=
    (isCompact_leastCostFeasibleSet hCompactX hCompactY).exists_isMinOn hNe
      (continuous_leastCostObj c d).continuousOn
  exact ⟨x, y, hMem, fun x' y' h' ↦ hMin (show (x', y') ∈ leastCostFeasibleSet A B b X Y from h')⟩

/-- Bounded convex polyhedral attainment for the least-cost capacity expansion problem without a
separate boundedness-below hypothesis. -/
theorem exists_isLeastCostOptimal_of_isBounded_isConvexPolyhedron
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hBddY : ∀ p : P, Bornology.IsBounded (Y p))
    (hNe : (leastCostFeasibleSet A B b X Y).Nonempty) :
    ∃ x y, IsLeastCostOptimal c d A B b X Y x y :=
  exists_isLeastCostOptimal_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX)
    (fun p ↦ Metric.isCompact_of_isClosed_isBounded (hPolyY p).isClosed (hBddY p)) hNe

end LeastCostOptimal

/-! ### 3. Monolithic Modelling to Generate Alternatives (MGA) problem -/

section MGAObj
variable {n : Type*} [Fintype n]

/-- Linear MGA exploration objective `w ⬝ᵥ x` on planning variables `x : n → ℝ`. -/
def mgaObj (w x : n → ℝ) : ℝ := w ⬝ᵥ x

lemma mgaObj_def (w x : n → ℝ) : mgaObj w x = w ⬝ᵥ x := rfl
@[simp, grind =] lemma mgaObj_apply (w x : n → ℝ) : mgaObj w x = w ⬝ᵥ x := rfl

end MGAObj

section MonolithicMGA
variable {P n m r : Type*} [Fintype P] [Fintype n] [Fintype m]

/-- Feasibility in the monolithic MGA problem with total system cost budget `ε`: `(x, y)` satisfies
`leastCostObj c d x y ≤ ε` and `IsLeastCostFeasible A B b X Y x y`. -/
def IsMonolithicMGAFeasible (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (ε : ℝ) (x : n → ℝ) (y : P → m → ℝ) : Prop :=
  leastCostObj c d x y ≤ ε ∧ IsLeastCostFeasible A B b X Y x y

lemma isMonolithicMGAFeasible_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (ε : ℝ) (x : n → ℝ) (y : P → m → ℝ) :
    IsMonolithicMGAFeasible c d A B b X Y ε x y =
      (leastCostObj c d x y ≤ ε ∧ IsLeastCostFeasible A B b X Y x y) := rfl

variable {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {w : n → ℝ} {ε : ℝ} {x x' : n → ℝ} {y y' : P → m → ℝ}

@[simp, grind =] lemma isMonolithicMGAFeasible_iff :
    IsMonolithicMGAFeasible c d A B b X Y ε x y ↔
      leastCostObj c d x y ≤ ε ∧ IsLeastCostFeasible A B b X Y x y := Iff.rfl
/-- Total system cost bound of a monolithic MGA feasible pair. -/
theorem IsMonolithicMGAFeasible.leastCostObj_le
    (h : IsMonolithicMGAFeasible c d A B b X Y ε x y) : leastCostObj c d x y ≤ ε := h.1
/-- Every monolithic MGA feasible pair is feasible for the underlying least-cost problem. -/
theorem IsMonolithicMGAFeasible.isLeastCostFeasible
    (h : IsMonolithicMGAFeasible c d A B b X Y ε x y) : IsLeastCostFeasible A B b X Y x y := h.2

/-- Feasible set of the monolithic MGA problem in `(n → ℝ) × (P → m → ℝ)`. -/
def monolithicMGAFeasibleSet (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (ε : ℝ) : Set ((n → ℝ) × (P → m → ℝ)) :=
  {xy | IsMonolithicMGAFeasible c d A B b X Y ε xy.1 xy.2}

lemma monolithicMGAFeasibleSet_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (ε : ℝ) :
    monolithicMGAFeasibleSet c d A B b X Y ε =
      {xy | IsMonolithicMGAFeasible c d A B b X Y ε xy.1 xy.2} := rfl
@[simp, grind =] lemma mem_monolithicMGAFeasibleSet_iff {xy : (n → ℝ) × (P → m → ℝ)} :
    xy ∈ monolithicMGAFeasibleSet c d A B b X Y ε ↔
      IsMonolithicMGAFeasible c d A B b X Y ε xy.1 xy.2 := Iff.rfl

/-- If `X` and every `Y p` are convex, then `monolithicMGAFeasibleSet c d A B b X Y ε` is
convex. -/
theorem convex_monolithicMGAFeasibleSet (hX : Convex ℝ X) (hY : ∀ p : P, Convex ℝ (Y p)) :
    Convex ℝ (monolithicMGAFeasibleSet c d A B b X Y ε) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ α β hα hβ hαβ
  rw [mem_monolithicMGAFeasibleSet_iff, isMonolithicMGAFeasible_iff] at h₁ h₂ ⊢
  refine ⟨?_, convex_leastCostFeasibleSet hX hY h₁.2 h₂.2 hα hβ hαβ⟩
  change leastCostObj c d (α • x₁ + β • x₂) (α • y₁ + β • y₂) ≤ ε
  have hLin : leastCostObj c d (α • x₁ + β • x₂) (α • y₁ + β • y₂) =
      α * leastCostObj c d x₁ y₁ + β * leastCostObj c d x₂ y₂ := by
    simp only [leastCostObj_apply, dotProduct_add, dotProduct_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hLin]
  calc
    α * leastCostObj c d x₁ y₁ + β * leastCostObj c d x₂ y₂ ≤ α * ε + β * ε :=
      add_le_add (mul_le_mul_of_nonneg_left h₁.1 hα) (mul_le_mul_of_nonneg_left h₂.1 hβ)
    _ = (α + β) * ε := by ring
    _ = ε := by rw [hαβ, one_mul]

/-- Optimality of `(x, y)` for the monolithic MGA problem with weight `w` and budget `ε`. -/
def IsMonolithicMGAOptimal (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (w : n → ℝ) (ε : ℝ)
    (x : n → ℝ) (y : P → m → ℝ) : Prop :=
  IsMonolithicMGAFeasible c d A B b X Y ε x y ∧
    ∀ x' y', IsMonolithicMGAFeasible c d A B b X Y ε x' y' → mgaObj w x ≤ mgaObj w x'

lemma isMonolithicMGAOptimal_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (w : n → ℝ) (ε : ℝ)
    (x : n → ℝ) (y : P → m → ℝ) :
    IsMonolithicMGAOptimal c d A B b X Y w ε x y =
      (IsMonolithicMGAFeasible c d A B b X Y ε x y ∧
        ∀ x' y', IsMonolithicMGAFeasible c d A B b X Y ε x' y' →
          mgaObj w x ≤ mgaObj w x') := rfl
@[simp, grind =] lemma isMonolithicMGAOptimal_iff :
    IsMonolithicMGAOptimal c d A B b X Y w ε x y ↔
      IsMonolithicMGAFeasible c d A B b X Y ε x y ∧
        ∀ x' y', IsMonolithicMGAFeasible c d A B b X Y ε x' y' →
          mgaObj w x ≤ mgaObj w x' := Iff.rfl
/-- Every monolithic MGA optimal solution is monolithic MGA feasible. -/
theorem IsMonolithicMGAOptimal.isMonolithicMGAFeasible
    (h : IsMonolithicMGAOptimal c d A B b X Y w ε x y) :
    IsMonolithicMGAFeasible c d A B b X Y ε x y := h.1
/-- Objective bound of a monolithic MGA optimal solution against any feasible competitor. -/
theorem IsMonolithicMGAOptimal.mgaObj_le
    (h : IsMonolithicMGAOptimal c d A B b X Y w ε x y)
    (h' : IsMonolithicMGAFeasible c d A B b X Y ε x' y') :
    mgaObj w x ≤ mgaObj w x' := h.2 x' y' h'

/-- Infimal objective value of the monolithic MGA problem over `monolithicMGAFeasibleSet`. -/
noncomputable def monolithicMGAOptimalValue (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (w : n → ℝ) (ε : ℝ) : ℝ :=
  sInf ((fun xy ↦ mgaObj w xy.1) '' monolithicMGAFeasibleSet c d A B b X Y ε)

lemma monolithicMGAOptimalValue_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (w : n → ℝ) (ε : ℝ) :
    monolithicMGAOptimalValue c d A B b X Y w ε =
      sInf ((fun xy ↦ mgaObj w xy.1) '' monolithicMGAFeasibleSet c d A B b X Y ε) := rfl
@[simp, grind =] lemma monolithicMGAOptimalValue_apply (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (w : n → ℝ) (ε : ℝ) :
    monolithicMGAOptimalValue c d A B b X Y w ε =
      sInf ((fun xy ↦ mgaObj w xy.1) '' monolithicMGAFeasibleSet c d A B b X Y ε) := rfl

/-- Any monolithic MGA optimal solution `(x, y)` achieves `monolithicMGAOptimalValue`. -/
theorem IsMonolithicMGAOptimal.mgaObj_eq_monolithicMGAOptimalValue
    (hOpt : IsMonolithicMGAOptimal c d A B b X Y w ε x y) :
    mgaObj w x = monolithicMGAOptimalValue c d A B b X Y w ε := by
  rw [monolithicMGAOptimalValue_apply]
  exact (sInf_eq_value_of_isMinOn (S := monolithicMGAFeasibleSet c d A B b X Y ε)
    (f := fun xy ↦ mgaObj w xy.1) (x := (x, y))
    (fun xy hxy ↦ hOpt.2 xy.1 xy.2 hxy) hOpt.1).symm

/-- General polyhedral attainment for the monolithic MGA problem. -/
theorem exists_isMonolithicMGAOptimal_of_isConvexPolyhedron [Finite r]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hNe : (monolithicMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hBdd : BddBelow ((fun xy ↦ mgaObj w xy.1) '' monolithicMGAFeasibleSet c d A B b X Y ε)) :
    ∃ x y, IsMonolithicMGAOptimal c d A B b X Y w ε x y := by
  simpa [IsMonolithicMGAOptimal, mgaObj] using exists_isMinOn_leastCost_constrained (A := A)
    (B := B) (b := b) hPolyX hPolyY c d ε w 0 hNe
    (fun xy ↦ by simp [IsMonolithicMGAFeasible, leastCostObj,
      and_comm]) (by simpa [mgaObj] using hBdd)

/-- Compact attainment for the monolithic MGA problem: if `X` and every `Y p` are compact and the
monolithic MGA feasible set is nonempty, then a monolithic MGA optimal pair `(x, y)` exists. -/
theorem exists_isMonolithicMGAOptimal_of_isCompact
    (hCompactX : IsCompact X) (hCompactY : ∀ p : P, IsCompact (Y p))
    (hNe : (monolithicMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ x y, IsMonolithicMGAOptimal c d A B b X Y w ε x y := by
  have hEq : monolithicMGAFeasibleSet c d A B b X Y ε =
      leastCostFeasibleSet A B b X Y ∩ {xy | leastCostObj c d xy.1 xy.2 ≤ ε} := by
    ext ⟨x, y⟩; simp [and_comm]
  have hComp : IsCompact (monolithicMGAFeasibleSet c d A B b X Y ε) :=
    hEq ▸ (isCompact_leastCostFeasibleSet hCompactX hCompactY).inter_right
      (isClosed_le (continuous_leastCostObj c d) continuous_const)
  have hContObj : Continuous (fun xy : (n → ℝ) × (P → m → ℝ) ↦ mgaObj w xy.1) :=
    continuous_finset_sum_real Finset.univ _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_fst)
  obtain ⟨⟨x, y⟩, hMem, hMin⟩ := hComp.exists_isMinOn hNe hContObj.continuousOn
  exact ⟨x, y, hMem, fun x' y' h' ↦
    hMin (show (x', y') ∈ monolithicMGAFeasibleSet c d A B b X Y ε from h')⟩

/-- Bounded convex polyhedral attainment for the monolithic MGA problem without a separate
boundedness-below hypothesis. -/
theorem exists_isMonolithicMGAOptimal_of_isBounded_isConvexPolyhedron
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hBddY : ∀ p : P, Bornology.IsBounded (Y p))
    (hNe : (monolithicMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ x y, IsMonolithicMGAOptimal c d A B b X Y w ε x y :=
  exists_isMonolithicMGAOptimal_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX)
    (fun p ↦ Metric.isCompact_of_isClosed_isBounded (hPolyY p).isClosed (hBddY p)) hNe

end MonolithicMGA

section MGABudget
variable {P n m : Type*} [Fintype P] [Fintype n] [Fintype m]

/-- Relative MGA cost budget `(1 + β) * leastCostObj c d xStar yStar` defined from a reference
least-cost solution `(xStar, yStar)` and slack parameter `β`. -/
def mgaBudget (c : n → ℝ) (d : P → m → ℝ) (β : ℝ) (xStar : n → ℝ) (yStar : P → m → ℝ) : ℝ :=
  (1 + β) * leastCostObj c d xStar yStar

lemma mgaBudget_def (c : n → ℝ) (d : P → m → ℝ) (β : ℝ) (xStar : n → ℝ) (yStar : P → m → ℝ) :
    mgaBudget c d β xStar yStar = (1 + β) * leastCostObj c d xStar yStar := rfl
@[simp, grind =] lemma mgaBudget_apply (c : n → ℝ) (d : P → m → ℝ) (β : ℝ) (xStar : n → ℝ)
    (yStar : P → m → ℝ) : mgaBudget c d β xStar yStar = (1 + β) * leastCostObj c d xStar yStar :=
  rfl

/-- Any least-cost feasible solution `(xStar, yStar)` with nonnegative total system cost is
monolithic MGA feasible at budget `mgaBudget c d β xStar yStar` for every nonnegative slack
`0 ≤ β`. -/
theorem isMonolithicMGAFeasible_mgaBudget {r : Type*}
    {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
    {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
    {β : ℝ} {xStar : n → ℝ} {yStar : P → m → ℝ}
    (hFeas : IsLeastCostFeasible A B b X Y xStar yStar)
    (hβ : 0 ≤ β) (hCost : 0 ≤ leastCostObj c d xStar yStar) :
    IsMonolithicMGAFeasible c d A B b X Y (mgaBudget c d β xStar yStar) xStar yStar :=
  ⟨by rw [mgaBudget_apply]; nlinarith, hFeas⟩

end MGABudget

/-! ### 4. Operational subproblems, recourse convexity, and Lagrangian Benders cuts -/

section OperationalSubproblems
variable {P n m r : Type*} [Fintype n] [Fintype m]

/-- Feasibility of operational decisions `y_p : m → ℝ` in period `p` for fixed planning decisions
`x : n → ℝ`: `y_p ∈ Y p` and `A p *ᵥ x + B p *ᵥ y_p ≤ b p`. -/
def IsSubproblemFeasible (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) (y_p : m → ℝ) : Prop :=
  y_p ∈ Y p ∧ A p *ᵥ x + B p *ᵥ y_p ≤ b p

lemma isSubproblemFeasible_def (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) (y_p : m → ℝ) :
    IsSubproblemFeasible A B b Y p x y_p =
      (y_p ∈ Y p ∧ A p *ᵥ x + B p *ᵥ y_p ≤ b p) := rfl

variable {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ} {b : P → r → ℝ}
  {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {p : P} {x x₀ lam : n → ℝ} {y_p y' : m → ℝ}

@[simp, grind =] lemma isSubproblemFeasible_iff :
    IsSubproblemFeasible A B b Y p x y_p ↔
      y_p ∈ Y p ∧ A p *ᵥ x + B p *ᵥ y_p ≤ b p := Iff.rfl
/-- Operational-domain membership of a subproblem-feasible vector `y_p`. -/
theorem IsSubproblemFeasible.mem_oper (h : IsSubproblemFeasible A B b Y p x y_p) :
    y_p ∈ Y p := h.1
/-- Coupling inequality satisfied by a subproblem-feasible vector `y_p`. -/
theorem IsSubproblemFeasible.coupling_le (h : IsSubproblemFeasible A B b Y p x y_p) :
    A p *ᵥ x + B p *ᵥ y_p ≤ b p := h.2

/-- Joint least-cost feasibility is equivalent to `x ∈ X` together with periodwise subproblem
feasibility of `y p` for every `p : P`. -/
theorem isLeastCostFeasible_iff_forall_isSubproblemFeasible {y : P → m → ℝ} :
    IsLeastCostFeasible A B b X Y x y ↔
      x ∈ X ∧ ∀ p : P, IsSubproblemFeasible A B b Y p x (y p) := Iff.rfl

/-- Feasible set `{y_p | IsSubproblemFeasible A B b Y p x y_p}` of the operational subproblem in
period `p` at planning vector `x`. -/
def subproblemFeasibleSet (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) : Set (m → ℝ) :=
  {y_p | IsSubproblemFeasible A B b Y p x y_p}

lemma subproblemFeasibleSet_def (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) :
    subproblemFeasibleSet A B b Y p x = {y_p | IsSubproblemFeasible A B b Y p x y_p} := rfl
@[simp, grind =] lemma mem_subproblemFeasibleSet_iff :
    y_p ∈ subproblemFeasibleSet A B b Y p x ↔ IsSubproblemFeasible A B b Y p x y_p := Iff.rfl

/-- Representation of `subproblemFeasibleSet A B b Y p x` as the intersection of `Y p` with the
half-space polyhedron `(B p).halfspacePolyhedron (b p - A p *ᵥ x)`. -/
theorem subproblemFeasibleSet_eq_inter_halfspacePolyhedron
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) :
    subproblemFeasibleSet A B b Y p x = Y p ∩ (B p).halfspacePolyhedron (b p - A p *ᵥ x) := by
  ext y_p
  rw [mem_subproblemFeasibleSet_iff, isSubproblemFeasible_iff, Set.mem_inter_iff,
    Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.le_def]
  refine and_congr_right' (forall_congr' fun i ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  constructor <;> intro h <;> linarith

/-- Convexity of `subproblemFeasibleSet A B b Y p x` whenever `Y p` is convex. -/
theorem convex_subproblemFeasibleSet (hYp : Convex ℝ (Y p)) (x : n → ℝ) :
    Convex ℝ (subproblemFeasibleSet A B b Y p x) := by
  rw [subproblemFeasibleSet_eq_inter_halfspacePolyhedron]
  exact hYp.inter ((B p).convex_halfspacePolyhedron (b p - A p *ᵥ x))

/-- Polyhedrality preservation: if `Y p` is a convex polyhedron and the coupling row index `r` is
finite, then `subproblemFeasibleSet A B b Y p x` is a convex polyhedron for every `x : n → ℝ`. -/
theorem isConvexPolyhedron_subproblemFeasibleSet [Finite r]
    (hYp : TauCeti.IsConvexPolyhedron (Y p)) (x : n → ℝ) :
    TauCeti.IsConvexPolyhedron (subproblemFeasibleSet A B b Y p x) := by
  rw [subproblemFeasibleSet_eq_inter_halfspacePolyhedron]
  exact hYp.inter (isConvexPolyhedron_halfspacePolyhedron (B p) (b p - A p *ᵥ x))

/-- Optimality of `y_p` for the operational subproblem in period `p` at planning vector `x`. -/
def IsSubproblemOptimal (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) (y_p : m → ℝ) : Prop :=
  IsSubproblemFeasible A B b Y p x y_p ∧
    ∀ y', IsSubproblemFeasible A B b Y p x y' → d p ⬝ᵥ y_p ≤ d p ⬝ᵥ y'

lemma isSubproblemOptimal_def (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) (y_p : m → ℝ) :
    IsSubproblemOptimal d A B b Y p x y_p =
      (IsSubproblemFeasible A B b Y p x y_p ∧
        ∀ y', IsSubproblemFeasible A B b Y p x y' → d p ⬝ᵥ y_p ≤ d p ⬝ᵥ y') := rfl
@[simp, grind =] lemma isSubproblemOptimal_iff :
    IsSubproblemOptimal d A B b Y p x y_p ↔
      IsSubproblemFeasible A B b Y p x y_p ∧
        ∀ y', IsSubproblemFeasible A B b Y p x y' → d p ⬝ᵥ y_p ≤ d p ⬝ᵥ y' := Iff.rfl
/-- Every subproblem-optimal vector is subproblem-feasible. -/
theorem IsSubproblemOptimal.isSubproblemFeasible
    (h : IsSubproblemOptimal d A B b Y p x y_p) : IsSubproblemFeasible A B b Y p x y_p := h.1
/-- Operational cost bound of a subproblem-optimal vector against any feasible competitor. -/
theorem IsSubproblemOptimal.dotProduct_le
    (h : IsSubproblemOptimal d A B b Y p x y_p) (h' : IsSubproblemFeasible A B b Y p x y') :
    d p ⬝ᵥ y_p ≤ d p ⬝ᵥ y' := h.2 y' h'
/-- Characterization of `IsSubproblemOptimal` via `IsMinOn` over `subproblemFeasibleSet`. -/
theorem isSubproblemOptimal_iff_isMinOn :
    IsSubproblemOptimal d A B b Y p x y_p ↔
      y_p ∈ subproblemFeasibleSet A B b Y p x ∧
        IsMinOn (d p ⬝ᵥ ·) (subproblemFeasibleSet A B b Y p x) y_p := Iff.rfl

/-- Infimal operational cost $f_p(x) = \inf \{ d_p^\top y_p \mid y_p \in Y_p,\; A_p x + B_p y_p
\le b_p \}$ in period `p` as a function of the planning vector `x : n → ℝ`. -/
noncomputable def subproblemCost (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) : ℝ :=
  sInf ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x)

lemma subproblemCost_def (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) :
    subproblemCost d A B b Y p x = sInf ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x) := rfl
@[simp, grind =] lemma subproblemCost_apply (d : P → m → ℝ) (A : P → Matrix r n ℝ)
    (B : P → Matrix r m ℝ) (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) :
    subproblemCost d A B b Y p x = sInf ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x) := rfl

/-- Bridge expressing `subproblemCost` as `Optimization.infimalValue` over the joint period
coupling graph `{xy | IsSubproblemFeasible A B b Y p xy.1 xy.2}`. -/
theorem subproblemCost_eq_infimalValue
    (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x : n → ℝ) :
    subproblemCost d A B b Y p x =
      infimalValue {xy : (n → ℝ) × (m → ℝ) | IsSubproblemFeasible A B b Y p xy.1 xy.2}
        (fun xy ↦ d p ⬝ᵥ xy.2) x := by
  rw [subproblemCost_apply, infimalValue_apply]; rfl

/-- When the period operational objective is bounded below at `x`, `subproblemCost` underestimates
`d p ⬝ᵥ y_p` for every subproblem-feasible `y_p`. -/
theorem subproblemCost_le_of_isSubproblemFeasible
    (hBdd : BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hFeas : IsSubproblemFeasible A B b Y p x y_p) :
    subproblemCost d A B b Y p x ≤ d p ⬝ᵥ y_p :=
  csInf_le hBdd ⟨y_p, hFeas, rfl⟩

/-- Greatest-lower-bound property of `subproblemCost` when `subproblemFeasibleSet` is nonempty. -/
theorem le_subproblemCost {v : ℝ}
    (hNe : (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hLe : ∀ y_p, IsSubproblemFeasible A B b Y p x y_p → v ≤ d p ⬝ᵥ y_p) :
    v ≤ subproblemCost d A B b Y p x :=
  le_csInf (hNe.image _) (by rintro _ ⟨y_p, hy_p, rfl⟩; exact hLe y_p hy_p)

/-- Any subproblem-optimal decision `y_p` achieves `d p ⬝ᵥ y_p = subproblemCost d A B b Y p x`. -/
theorem IsSubproblemOptimal.dotProduct_eq_subproblemCost
    (hOpt : IsSubproblemOptimal d A B b Y p x y_p) :
    d p ⬝ᵥ y_p = subproblemCost d A B b Y p x := by
  rw [subproblemCost_apply]
  exact (sInf_eq_value_of_isMinOn (S := subproblemFeasibleSet A B b Y p x)
    (f := (d p ⬝ᵥ ·)) (x := y_p) (fun z hz ↦ hOpt.2 z hz) hOpt.1).symm

/-- Convexity of the operational recourse function `subproblemCost d A B b Y p` on any convex
planning domain `S` where `Y p` is convex and the period `p` subproblem is nonempty and bounded
below. -/
theorem convexOn_subproblemCost {S : Set (n → ℝ)}
    (hS : Convex ℝ S) (hYp : Convex ℝ (Y p))
    (hNe : ∀ x ∈ S, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBdd : ∀ x ∈ S, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x)) :
    ConvexOn ℝ S (subproblemCost d A B b Y p) := by
  let C : Set ((n → ℝ) × (m → ℝ)) :=
    {xy | xy.1 ∈ S ∧ IsSubproblemFeasible A B b Y p xy.1 xy.2}
  have hC : Convex ℝ C := by
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ α β hα hβ hαβ
    refine ⟨hS hx₁ hx₂ hα hβ hαβ, hYp hy₁.1 hy₂.1 hα hβ hαβ, fun i ↦ ?_⟩
    change (A p *ᵥ (α • x₁ + β • x₂) + B p *ᵥ (α • y₁ + β • y₂)) i ≤ b p i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (A p *ᵥ x₁) i + (B p *ᵥ y₁) i ≤ b p i := hy₁.2 i
    have h2 : (A p *ᵥ x₂) i + (B p *ᵥ y₂) i ≤ b p i := hy₂.2 i
    calc
      α * (A p *ᵥ x₁) i + β * (A p *ᵥ x₂) i + (α * (B p *ᵥ y₁) i + β * (B p *ᵥ y₂) i) =
          α * ((A p *ᵥ x₁) i + (B p *ᵥ y₁) i) + β * ((A p *ᵥ x₂) i + (B p *ᵥ y₂) i) := by ring
      _ ≤ α * b p i + β * b p i :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)
      _ = (α + β) * b p i := by ring
      _ = b p i := by rw [hαβ, one_mul]
  have hProj : Prod.fst '' C = S := by
    ext x'
    refine ⟨by rintro ⟨⟨x'', _⟩, ⟨hx'', _⟩, rfl⟩; exact hx'', fun hx' ↦ ?_⟩
    obtain ⟨y'', hy''⟩ := hNe x' hx'
    exact ⟨(x', y''), ⟨hx', hy''⟩, rfl⟩
  have hf : ConvexOn ℝ C (fun xy : (n → ℝ) × (m → ℝ) ↦ d p ⬝ᵥ xy.2) := by
    refine ⟨hC, fun z₁ _ z₂ _ α β _ _ _ ↦ ?_⟩
    simp only [Prod.smul_snd, Prod.snd_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact le_rfl
  have hBddC : ∀ x' ∈ Prod.fst '' C,
      BddBelow ((fun y'' ↦ d p ⬝ᵥ y'') '' {y'' | (x', y'') ∈ C}) := by
    rw [hProj]
    intro x' hx'
    have hFib : {y'' : m → ℝ | (x', y'') ∈ C} = subproblemFeasibleSet A B b Y p x' := by
      ext y''; simp [C, hx']
    rw [hFib]; exact hBdd x' hx'
  have hInfConv := convexOn_infimalValue hC hf hBddC
  rw [hProj] at hInfConv
  refine hInfConv.congr fun x' hx' ↦ ?_
  have hFib : {y'' : m → ℝ | (x', y'') ∈ C} = subproblemFeasibleSet A B b Y p x' := by
    ext y''; simp [C, hx']
  rw [subproblemCost_apply, infimalValue_apply, hFib]

/-- Existence of a least-cost optimal solution `(xLS, yLS)` together with operational recourse in
every period at `x ∈ X` implies that every period subproblem at `x` is bounded below. -/
theorem bddBelow_subproblem_of_isLeastCostOptimal [Fintype P]
    {c : n → ℝ} {xLS : n → ℝ} {yLS : P → m → ℝ}
    (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS)
    (hx : x ∈ X) (hRec : ∀ q : P, (subproblemFeasibleSet A B b Y q x).Nonempty) (p : P) :
    BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x) := by
  classical
  choose yBase hyBase using hRec
  refine ⟨leastCostObj c d xLS yLS - c ⬝ᵥ x - ∑ q ∈ Finset.univ.erase p, d q ⬝ᵥ yBase q, ?_⟩
  rintro _ ⟨y_p, hy_p, rfl⟩
  let yMod : P → m → ℝ := Function.update yBase p y_p
  have hFeasMod : IsLeastCostFeasible A B b X Y x yMod := by
    refine ⟨hx, fun q ↦ ?_⟩
    by_cases hqp : q = p
    · subst hqp; simpa [yMod] using hy_p
    · simpa [yMod, hqp] using hyBase q
  have hLe := hLS.leastCostObj_le hFeasMod
  have hSum : ∑ q : P, d q ⬝ᵥ yMod q =
      d p ⬝ᵥ y_p + ∑ q ∈ Finset.univ.erase p, d q ⬝ᵥ yBase q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    simp only [yMod, Function.update_self, add_right_inj]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [leastCostObj_apply c d x yMod, hSum] at hLe
  change leastCostObj c d xLS yLS - c ⬝ᵥ x - ∑ q ∈ Finset.univ.erase p, d q ⬝ᵥ yBase q ≤
    d p ⬝ᵥ y_p
  linarith

/-- Polyhedral subproblem attainment: if `Y p` is a convex polyhedron and the period `p`
subproblem at `x` is nonempty and bounded below, then there exists an optimal operational decision
`y_p` satisfying `IsSubproblemOptimal d A B b Y p x y_p`. -/
theorem exists_isSubproblemOptimal_of_polyhedron [Finite r]
    (hPoly : TauCeti.IsConvexPolyhedron (Y p))
    (hNe : (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBdd : BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x)) :
    ∃ y_p : m → ℝ, IsSubproblemOptimal d A B b Y p x y_p := by
  obtain ⟨y_p, hyMem, hyMin⟩ :=
    Optimization.exists_isMinOn_dotProduct_of_isConvexPolyhedron
      (isConvexPolyhedron_subproblemFeasibleSet hPoly x) hNe hBdd
  exact ⟨y_p, isSubproblemOptimal_iff_isMinOn.mpr ⟨hyMem, hyMin⟩⟩

/-- A vector `lam : n → ℝ` is a Lagrangian multiplier for the copy constraint `x = x₀` in the
period `p` operational subproblem if `subproblemCost d A B b Y p x₀ ≤ d p ⬝ᵥ y_p + (x₀ - x) ⬝ᵥ lam`
holds for every `(x, y_p)` satisfying `IsSubproblemFeasible A B b Y p x y_p`. -/
def IsSubproblemLagrangeMultiplier
    (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x₀ lam : n → ℝ) : Prop :=
  ∀ (x : n → ℝ) (y_p : m → ℝ),
    IsSubproblemFeasible A B b Y p x y_p →
      subproblemCost d A B b Y p x₀ ≤ d p ⬝ᵥ y_p + (x₀ - x) ⬝ᵥ lam

lemma isSubproblemLagrangeMultiplier_def
    (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x₀ lam : n → ℝ) :
    IsSubproblemLagrangeMultiplier d A B b Y p x₀ lam =
      (∀ (x : n → ℝ) (y_p : m → ℝ),
        IsSubproblemFeasible A B b Y p x y_p →
          subproblemCost d A B b Y p x₀ ≤ d p ⬝ᵥ y_p + (x₀ - x) ⬝ᵥ lam) := rfl
@[simp, grind =] lemma isSubproblemLagrangeMultiplier_iff :
    IsSubproblemLagrangeMultiplier d A B b Y p x₀ lam ↔
      ∀ (x : n → ℝ) (y_p : m → ℝ),
        IsSubproblemFeasible A B b Y p x y_p →
          subproblemCost d A B b Y p x₀ ≤ d p ⬝ᵥ y_p + (x₀ - x) ⬝ᵥ lam := Iff.rfl

/-- Single Benders affine cut functional `x ↦ v₀ + (x - x₀) ⬝ᵥ lam` anchored at `(x₀, v₀)` with
subgradient `lam`. -/
def bendersAffineCut (x₀ lam : n → ℝ) (v₀ : ℝ) (x : n → ℝ) : ℝ := v₀ + (x - x₀) ⬝ᵥ lam

lemma bendersAffineCut_def (x₀ lam : n → ℝ) (v₀ : ℝ) (x : n → ℝ) :
    bendersAffineCut x₀ lam v₀ x = v₀ + (x - x₀) ⬝ᵥ lam := rfl
@[simp, grind =] lemma bendersAffineCut_apply (x₀ lam : n → ℝ) (v₀ : ℝ) (x : n → ℝ) :
    bendersAffineCut x₀ lam v₀ x = v₀ + (x - x₀) ⬝ᵥ lam := rfl
/-- Anchor Tightness: `bendersAffineCut x₀ lam v₀` evaluates to `v₀` at `x₀`. -/
theorem bendersAffineCut_self (x₀ lam : n → ℝ) (v₀ : ℝ) :
    bendersAffineCut x₀ lam v₀ x₀ = v₀ := by simp [bendersAffineCut_apply]

/-- Single-cut validity: for any subproblem Lagrangian multiplier `lam` at `x₀` and any `x` with
nonempty operational recourse in period `p`, `bendersAffineCut` underestimates `subproblemCost`. -/
theorem bendersAffineCut_le_subproblemCost
    (hLam : IsSubproblemLagrangeMultiplier d A B b Y p x₀ lam)
    (hNe : (subproblemFeasibleSet A B b Y p x).Nonempty) :
    bendersAffineCut x₀ lam (subproblemCost d A B b Y p x₀) x ≤
      subproblemCost d A B b Y p x := by
  refine le_subproblemCost hNe fun y_p hy_p ↦ ?_
  have h := hLam x y_p hy_p
  have hSub : (x - x₀) ⬝ᵥ lam = -((x₀ - x) ⬝ᵥ lam) := by rw [← neg_sub x₀ x, neg_dotProduct]
  rw [bendersAffineCut_apply, hSub]; linarith

/-- Any subproblem Lagrangian multiplier `lam` at `x₀` induces a valid `Optimization.IsBendersCut`
for `subproblemCost d A B b Y p` on `X` whenever operational recourse is nonempty on `X`. -/
theorem isBendersCut_bendersAffineCut
    (hLam : IsSubproblemLagrangeMultiplier d A B b Y p x₀ lam)
    (hRec : ∀ x ∈ X, (subproblemFeasibleSet A B b Y p x).Nonempty) :
    IsBendersCut X (subproblemCost d A B b Y p)
      (bendersAffineCut x₀ lam (subproblemCost d A B b Y p x₀)) := by
  rw [isBendersCut_iff]
  exact fun x hx ↦ bendersAffineCut_le_subproblemCost hLam (hRec x hx)

/-- Strong-duality existence of subproblem Lagrangian multipliers: if `Y p` is a convex polyhedron
and the period `p` operational subproblem at `x₀` is nonempty and bounded below, then there exists
`lam : n → ℝ` satisfying `IsSubproblemLagrangeMultiplier d A B b Y p x₀ lam`. -/
theorem exists_isSubproblemLagrangeMultiplier_of_polyhedron [Finite r]
    (hPoly : TauCeti.IsConvexPolyhedron (Y p))
    (hNe : (subproblemFeasibleSet A B b Y p x₀).Nonempty)
    (hBdd : BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x₀)) :
    ∃ lam : n → ℝ, IsSubproblemLagrangeMultiplier d A B b Y p x₀ lam := by
  classical
  let _ : Fintype r := Fintype.ofFinite r
  obtain ⟨q, D, e, hYpEq⟩ := Optimization.isConvexPolyhedron_iff_exists_halfspacePolyhedron.mp hPoly
  let M : Matrix (Fin q ⊕ r) m ℝ := Matrix.of fun row j ↦
    match row with | .inl i => D i j | .inr k => B p k j
  let rhs₀ : Fin q ⊕ r → ℝ := Sum.elim e (b p - A p *ᵥ x₀)
  let v₀ : ℝ := subproblemCost d A B b Y p x₀
  have hMemIff (x' : n → ℝ) (y' : m → ℝ) :
      IsSubproblemFeasible A B b Y p x' y' ↔ D *ᵥ y' ≤ e ∧ B p *ᵥ y' ≤ b p - A p *ᵥ x' := by
    have hSet := Set.ext_iff.mp (subproblemFeasibleSet_eq_inter_halfspacePolyhedron A B b Y p x') y'
    rw [mem_subproblemFeasibleSet_iff, hYpEq, Set.mem_inter_iff,
      Matrix.mem_halfspacePolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff] at hSet
    exact hSet
  have hMIff (y' : m → ℝ) : M *ᵥ y' ≤ rhs₀ ↔ IsSubproblemFeasible A B b Y p x₀ y' := by
    rw [hMemIff, Pi.le_def, Sum.forall, Pi.le_def, Pi.le_def]
    refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun k ↦ ?_) <;>
      simp [M, rhs₀, Matrix.mulVec, dotProduct]
  have hMNe : ∃ y' : m → ℝ, M *ᵥ y' ≤ rhs₀ :=
    let ⟨y₀, hy₀⟩ := hNe; ⟨y₀, (hMIff y₀).mpr hy₀⟩
  have hMVal : ∀ y' : m → ℝ, M *ᵥ y' ≤ rhs₀ → (-d p) ⬝ᵥ y' ≤ -v₀ := fun y' hyM ↦ by
    rw [neg_dotProduct, neg_le_neg_iff]
    exact subproblemCost_le_of_isSubproblemFeasible hBdd ((hMIff y').mp hyM)
  obtain ⟨u, hu0, hMu, huRhs⟩ := (M.farkas_affine hMNe (-d p) (-v₀)).mp hMVal
  let ν : Fin q → ℝ := fun i ↦ u (.inl i)
  let μ : r → ℝ := fun k ↦ u (.inr k)
  refine ⟨(A p)ᵀ *ᵥ μ, fun x' y' hFeas ↦ ?_⟩
  obtain ⟨hDy, hBy⟩ := (hMemIff x' y').mp hFeas
  have hDualEq : Dᵀ *ᵥ ν + (B p)ᵀ *ᵥ μ = -d p := by
    ext j; simpa [M, ν, μ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hMu j
  have hCostSplit : d p ⬝ᵥ y' = -((Dᵀ *ᵥ ν) ⬝ᵥ y' + ((B p)ᵀ *ᵥ μ) ⬝ᵥ y') := by
    have hdp : d p = -(Dᵀ *ᵥ ν + (B p)ᵀ *ᵥ μ) := by rw [hDualEq, neg_neg]
    rw [hdp, neg_dotProduct, add_dotProduct]
  have hNuBound : (Dᵀ *ᵥ ν) ⬝ᵥ y' ≤ ν ⬝ᵥ e := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hDy i) (hu0 (.inl i))
  have hMuBound : ((B p)ᵀ *ᵥ μ) ⬝ᵥ y' ≤ μ ⬝ᵥ (b p - A p *ᵥ x') := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hBy k) (hu0 (.inr k))
  have hRhsSplit : ν ⬝ᵥ e + μ ⬝ᵥ (b p - A p *ᵥ x₀) ≤ -v₀ := by
    simpa [rhs₀, ν, μ, dotProduct, Fintype.sum_sum_type] using huRhs
  have hShift :
      μ ⬝ᵥ (b p - A p *ᵥ x') - μ ⬝ᵥ (b p - A p *ᵥ x₀) = (x₀ - x') ⬝ᵥ ((A p)ᵀ *ᵥ μ) := by
    have hPair : μ ⬝ᵥ (A p *ᵥ (x₀ - x')) = (x₀ - x') ⬝ᵥ ((A p)ᵀ *ᵥ μ) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [dotProduct_sub, dotProduct_sub, ← hPair, Matrix.mulVec_sub, dotProduct_sub]; ring
  change v₀ ≤ d p ⬝ᵥ y' + (x₀ - x') ⬝ᵥ ((A p)ᵀ *ᵥ μ)
  linarith

end OperationalSubproblems

/-! ### 5. Decomposed MGA problem, budget agreement, and equivalence -/

section DecomposedMGA
variable {P n m r : Type*} [Fintype P] [Fintype n] [Fintype m]

/-- Total system cost in the decomposed planning space:
`c ⬝ᵥ x + ∑ p, subproblemCost d A B b Y p x`. -/
noncomputable def decomposedMGACost (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (x : n → ℝ) : ℝ :=
  c ⬝ᵥ x + ∑ p : P, subproblemCost d A B b Y p x

lemma decomposedMGACost_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (x : n → ℝ) :
    decomposedMGACost c d A B b Y x = c ⬝ᵥ x + ∑ p : P, subproblemCost d A B b Y p x := rfl
@[simp, grind =] lemma decomposedMGACost_apply (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (x : n → ℝ) :
    decomposedMGACost c d A B b Y x = c ⬝ᵥ x + ∑ p : P, subproblemCost d A B b Y p x := rfl

variable {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {w : n → ℝ} {ε β : ℝ} {x x' xLS xStar xHat : n → ℝ} {y yLS yStar yHat : P → m → ℝ}

/-- When every period subproblem at `x` is bounded below, `decomposedMGACost` underestimates
`leastCostObj c d x y` for any periodwise subproblem-feasible family `y`. -/
theorem decomposedMGACost_le_leastCostObj
    (hFeas : ∀ p : P, IsSubproblemFeasible A B b Y p x (y p))
    (hBdd : ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x)) :
    decomposedMGACost c d A B b Y x ≤ leastCostObj c d x y := by
  rw [decomposedMGACost_apply, leastCostObj_apply]
  exact add_le_add_right
    (Finset.sum_le_sum fun p _ ↦ subproblemCost_le_of_isSubproblemFeasible (hBdd p) (hFeas p))
    (c ⬝ᵥ x)

/-- If `y p` is subproblem-optimal at `x` for every `p : P`, then `decomposedMGACost` equals
`leastCostObj c d x y`. -/
theorem decomposedMGACost_eq_leastCostObj_of_forall_isSubproblemOptimal
    (hSub : ∀ p : P, IsSubproblemOptimal d A B b Y p x (y p)) :
    decomposedMGACost c d A B b Y x = leastCostObj c d x y := by
  rw [decomposedMGACost_apply, leastCostObj_apply]
  exact congrArg (c ⬝ᵥ x + ·)
    (Finset.sum_congr rfl fun p _ ↦ ((hSub p).dotProduct_eq_subproblemCost).symm)

/-- Convexity of `decomposedMGACost` on any convex planning set `X` where every `Y p` is convex and
every period subproblem is nonempty and bounded below. -/
theorem convexOn_decomposedMGACost
    (hX : Convex ℝ X) (hY : ∀ p : P, Convex ℝ (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x)) :
    ConvexOn ℝ X (decomposedMGACost c d A B b Y) := by
  have hLin : ConvexOn ℝ X (fun x : n → ℝ ↦ c ⬝ᵥ x) :=
    ⟨hX, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; exact le_rfl⟩
  have hSum : ConvexOn ℝ X (fun x : n → ℝ ↦ ∑ p : P, subproblemCost d A B b Y p x) :=
    (convexOn_weightedRecourse (Ω := P) (w := fun _ ↦ (1 : ℝ))
      (q := fun p x ↦ subproblemCost d A B b Y p x) hX (fun _ ↦ zero_le_one)
      (fun p ↦ convexOn_subproblemCost hX (hY p) (fun x hx ↦ hRec x hx p)
        (fun x hx ↦ hBdd x hx p))).congr fun _ _ ↦ by simp [weightedRecourse_apply]
  exact (hLin.add hSum).congr fun _ _ ↦ rfl

/-- Relative MGA cost budget `(1 + β) * decomposedMGACost c d A B b Y xLS` defined in the
decomposed planning space from a least-cost planning vector `xLS`. -/
noncomputable def decomposedMGABudget (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (β : ℝ) (xLS : n → ℝ) : ℝ :=
  (1 + β) * decomposedMGACost c d A B b Y xLS

lemma decomposedMGABudget_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (β : ℝ) (xLS : n → ℝ) :
    decomposedMGABudget c d A B b Y β xLS = (1 + β) * decomposedMGACost c d A B b Y xLS := rfl
@[simp, grind =] lemma decomposedMGABudget_apply (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (Y : P → Set (m → ℝ)) (β : ℝ) (xLS : n → ℝ) :
    decomposedMGABudget c d A B b Y β xLS = (1 + β) * decomposedMGACost c d A B b Y xLS := rfl

/-- At any least-cost optimal solution `(xLS, yLS)`, the period operational decision `yLS p` is
subproblem-optimal at `xLS` for every operational period `p : P`. -/
theorem IsLeastCostOptimal.isSubproblemOptimal
    (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS) (p : P) :
    IsSubproblemOptimal d A B b Y p xLS (yLS p) := by
  classical
  refine ⟨hLS.isLeastCostFeasible.2 p, fun y' hy' ↦ ?_⟩
  let yMod : P → m → ℝ := Function.update yLS p y'
  have hFeasMod : IsLeastCostFeasible A B b X Y xLS yMod := by
    refine ⟨hLS.isLeastCostFeasible.mem_plan, fun q ↦ ?_⟩
    by_cases hqp : q = p
    · subst hqp; simpa [yMod] using hy'
    · simpa [yMod, hqp] using hLS.isLeastCostFeasible.2 q
  have hLe := hLS.leastCostObj_le hFeasMod
  have hSumLS := (Finset.add_sum_erase Finset.univ (fun q ↦ d q ⬝ᵥ yLS q) (Finset.mem_univ p)).symm
  have hSumMod : ∑ q : P, d q ⬝ᵥ yMod q =
      d p ⬝ᵥ y' + ∑ q ∈ Finset.univ.erase p, d q ⬝ᵥ yLS q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    simp only [yMod, Function.update_self, add_right_inj]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [leastCostObj_apply c d xLS yLS, leastCostObj_apply c d xLS yMod, hSumLS, hSumMod] at hLe
  linarith

/-- At any least-cost optimal solution `(xLS, yLS)`, `decomposedMGACost` evaluated at `xLS` equals
`leastCostObj c d xLS yLS`. -/
theorem IsLeastCostOptimal.decomposedMGACost_eq_leastCostObj
    (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS) :
    decomposedMGACost c d A B b Y xLS = leastCostObj c d xLS yLS :=
  decomposedMGACost_eq_leastCostObj_of_forall_isSubproblemOptimal hLS.isSubproblemOptimal

/-- At any least-cost optimal solution `(xLS, yLS)`, the decomposed MGA budget
`decomposedMGABudget c d A B b Y β xLS` coincides with the monolithic MGA budget
`mgaBudget c d β xLS yLS`. -/
theorem decomposedMGABudget_eq_mgaBudget
    (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS) :
    decomposedMGABudget c d A B b Y β xLS = mgaBudget c d β xLS yLS := by
  rw [decomposedMGABudget_apply, mgaBudget_apply, hLS.decomposedMGACost_eq_leastCostObj]

/-- Feasibility of a planning vector `x : n → ℝ` in the decomposed MGA master problem with budget
`ε`: `decomposedMGACost c d A B b Y x ≤ ε` and `x ∈ X`. -/
def IsDecomposedMGAFeasible (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (ε : ℝ) (x : n → ℝ) : Prop :=
  decomposedMGACost c d A B b Y x ≤ ε ∧ x ∈ X

lemma isDecomposedMGAFeasible_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (ε : ℝ) (x : n → ℝ) :
    IsDecomposedMGAFeasible c d A B b X Y ε x =
      (decomposedMGACost c d A B b Y x ≤ ε ∧ x ∈ X) := rfl
@[simp, grind =] lemma isDecomposedMGAFeasible_iff :
    IsDecomposedMGAFeasible c d A B b X Y ε x ↔
      decomposedMGACost c d A B b Y x ≤ ε ∧ x ∈ X := Iff.rfl
/-- Decomposed cost budget bound of a decomposed MGA feasible vector. -/
theorem IsDecomposedMGAFeasible.decomposedMGACost_le
    (h : IsDecomposedMGAFeasible c d A B b X Y ε x) : decomposedMGACost c d A B b Y x ≤ ε := h.1
/-- Planning-domain membership of a decomposed MGA feasible vector. -/
theorem IsDecomposedMGAFeasible.mem_plan
    (h : IsDecomposedMGAFeasible c d A B b X Y ε x) : x ∈ X := h.2

/-- Feasible set `{x | IsDecomposedMGAFeasible c d A B b X Y ε x}` of the decomposed MGA master
problem. -/
def decomposedMGAFeasibleSet (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (ε : ℝ) : Set (n → ℝ) :=
  {x | IsDecomposedMGAFeasible c d A B b X Y ε x}

lemma decomposedMGAFeasibleSet_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (ε : ℝ) :
    decomposedMGAFeasibleSet c d A B b X Y ε =
      {x | IsDecomposedMGAFeasible c d A B b X Y ε x} := rfl
@[simp, grind =] lemma mem_decomposedMGAFeasibleSet_iff :
    x ∈ decomposedMGAFeasibleSet c d A B b X Y ε ↔
      IsDecomposedMGAFeasible c d A B b X Y ε x := Iff.rfl

/-- Convexity of `decomposedMGAFeasibleSet` when `X` and every `Y p` are convex and every period
subproblem on `X` is nonempty and bounded below. -/
theorem convex_decomposedMGAFeasibleSet
    (hX : Convex ℝ X) (hY : ∀ p : P, Convex ℝ (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x)) :
    Convex ℝ (decomposedMGAFeasibleSet c d A B b X Y ε) := by
  have hConv := convexOn_decomposedMGACost (c := c) hX hY hRec hBdd
  intro x₁ hx₁ x₂ hx₂ a₁ a₂ ha₁ ha₂ ha₁₂
  rw [mem_decomposedMGAFeasibleSet_iff, isDecomposedMGAFeasible_iff] at hx₁ hx₂ ⊢
  refine ⟨?_, hX hx₁.2 hx₂.2 ha₁ ha₂ ha₁₂⟩
  have hIneq := hConv.2 hx₁.2 hx₂.2 ha₁ ha₂ ha₁₂
  simp only [smul_eq_mul] at hIneq
  calc
    decomposedMGACost c d A B b Y (a₁ • x₁ + a₂ • x₂) ≤
        a₁ * decomposedMGACost c d A B b Y x₁ + a₂ * decomposedMGACost c d A B b Y x₂ := hIneq
    _ ≤ a₁ * ε + a₂ * ε :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁.1 ha₁) (mul_le_mul_of_nonneg_left hx₂.1 ha₂)
    _ = (a₁ + a₂) * ε := by ring
    _ = ε := by rw [ha₁₂, one_mul]

/-- Optimality of `x` for the decomposed MGA master problem with weight `w` and budget `ε`. -/
def IsDecomposedMGAOptimal (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (w : n → ℝ) (ε : ℝ) (x : n → ℝ) : Prop :=
  IsDecomposedMGAFeasible c d A B b X Y ε x ∧
    ∀ x', IsDecomposedMGAFeasible c d A B b X Y ε x' → mgaObj w x ≤ mgaObj w x'

lemma isDecomposedMGAOptimal_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (w : n → ℝ) (ε : ℝ) (x : n → ℝ) :
    IsDecomposedMGAOptimal c d A B b X Y w ε x =
      (IsDecomposedMGAFeasible c d A B b X Y ε x ∧
        ∀ x', IsDecomposedMGAFeasible c d A B b X Y ε x' → mgaObj w x ≤ mgaObj w x') := rfl
@[simp, grind =] lemma isDecomposedMGAOptimal_iff :
    IsDecomposedMGAOptimal c d A B b X Y w ε x ↔
      IsDecomposedMGAFeasible c d A B b X Y ε x ∧
        ∀ x', IsDecomposedMGAFeasible c d A B b X Y ε x' → mgaObj w x ≤ mgaObj w x' := Iff.rfl
/-- Every decomposed MGA optimal vector is decomposed MGA feasible. -/
theorem IsDecomposedMGAOptimal.isDecomposedMGAFeasible
    (h : IsDecomposedMGAOptimal c d A B b X Y w ε x) :
    IsDecomposedMGAFeasible c d A B b X Y ε x := h.1
/-- Objective bound of a decomposed MGA optimal vector against any feasible competitor. -/
theorem IsDecomposedMGAOptimal.mgaObj_le
    (h : IsDecomposedMGAOptimal c d A B b X Y w ε x)
    (h' : IsDecomposedMGAFeasible c d A B b X Y ε x') : mgaObj w x ≤ mgaObj w x' := h.2 x' h'

/-- Infimal objective value of the decomposed MGA master problem over `decomposedMGAFeasibleSet`. -/
noncomputable def decomposedMGAOptimalValue (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (w : n → ℝ) (ε : ℝ) : ℝ :=
  sInf (mgaObj w '' decomposedMGAFeasibleSet c d A B b X Y ε)

lemma decomposedMGAOptimalValue_def (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (w : n → ℝ) (ε : ℝ) :
    decomposedMGAOptimalValue c d A B b X Y w ε =
      sInf (mgaObj w '' decomposedMGAFeasibleSet c d A B b X Y ε) := rfl
@[simp, grind =] lemma decomposedMGAOptimalValue_apply (c : n → ℝ) (d : P → m → ℝ)
    (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
    (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (w : n → ℝ) (ε : ℝ) :
    decomposedMGAOptimalValue c d A B b X Y w ε =
      sInf (mgaObj w '' decomposedMGAFeasibleSet c d A B b X Y ε) := rfl

/-- Any decomposed MGA optimal solution `x` achieves `decomposedMGAOptimalValue`. -/
theorem IsDecomposedMGAOptimal.mgaObj_eq_decomposedMGAOptimalValue
    (hOpt : IsDecomposedMGAOptimal c d A B b X Y w ε x) :
    mgaObj w x = decomposedMGAOptimalValue c d A B b X Y w ε := by
  rw [decomposedMGAOptimalValue_apply]
  exact (sInf_eq_value_of_isMinOn (S := decomposedMGAFeasibleSet c d A B b X Y ε)
    (f := mgaObj w) (x := x) (fun z hz ↦ hOpt.2 z hz) hOpt.1).symm

/-- Projection of monolithic MGA feasibility to decomposed MGA feasibility whenever every period
subproblem at `x` is bounded below. -/
theorem isDecomposedMGAFeasible_of_isMonolithicMGAFeasible
    (hFeas : IsMonolithicMGAFeasible c d A B b X Y ε x y)
    (hBdd : ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x)) :
    IsDecomposedMGAFeasible c d A B b X Y ε x :=
  ⟨(decomposedMGACost_le_leastCostObj hFeas.isLeastCostFeasible.2 hBdd).trans
      hFeas.leastCostObj_le, hFeas.isLeastCostFeasible.mem_plan⟩

/-- Lifting of decomposed MGA feasibility to monolithic MGA feasibility using any family `y` of
periodwise subproblem-optimal operational decisions at `x`. -/
theorem isMonolithicMGAFeasible_of_isDecomposedMGAFeasible
    (hFeas : IsDecomposedMGAFeasible c d A B b X Y ε x)
    (hSub : ∀ p : P, IsSubproblemOptimal d A B b Y p x (y p)) :
    IsMonolithicMGAFeasible c d A B b X Y ε x y :=
  ⟨(decomposedMGACost_eq_leastCostObj_of_forall_isSubproblemOptimal hSub).symm.trans_le
      hFeas.decomposedMGACost_le, hFeas.mem_plan, fun p ↦ (hSub p).isSubproblemFeasible⟩

/-- Exact projection equivalence between monolithic and decomposed MGA feasibility: when every
`Y p` is a convex polyhedron and every period subproblem on `X` is nonempty and bounded below, `x`
admits an operational completion `y` with `IsMonolithicMGAFeasible c d A B b X Y ε x y` if and only
if `IsDecomposedMGAFeasible c d A B b X Y ε x`. -/
theorem exists_isMonolithicMGAFeasible_iff_isDecomposedMGAFeasible [Finite r]
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hBdd : ∀ x' ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x')) :
    (∃ y : P → m → ℝ, IsMonolithicMGAFeasible c d A B b X Y ε x y) ↔
      IsDecomposedMGAFeasible c d A B b X Y ε x := by
  refine ⟨fun ⟨y, hy⟩ ↦ isDecomposedMGAFeasible_of_isMonolithicMGAFeasible hy
    (hBdd x hy.isLeastCostFeasible.mem_plan), fun hx ↦ ?_⟩
  choose y hy using fun p : P ↦
    exists_isSubproblemOptimal_of_polyhedron (hPoly p) (hRec x hx.mem_plan p)
      (hBdd x hx.mem_plan p)
  exact ⟨y, isMonolithicMGAFeasible_of_isDecomposedMGAFeasible hx hy⟩

/-- If `(xStar, yStar)` is optimal for the monolithic MGA problem, every `Y p` is a convex
polyhedron, and every period subproblem on `X` is nonempty and bounded below, then `xStar` is
optimal for the decomposed MGA master problem. -/
theorem isDecomposedMGAOptimal_of_isMonolithicMGAOptimal [Finite r]
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hOpt : IsMonolithicMGAOptimal c d A B b X Y w ε xStar yStar) :
    IsDecomposedMGAOptimal c d A B b X Y w ε xStar := by
  refine ⟨isDecomposedMGAFeasible_of_isMonolithicMGAFeasible hOpt.isMonolithicMGAFeasible
    (hBdd xStar hOpt.isMonolithicMGAFeasible.isLeastCostFeasible.mem_plan), fun x' hx' ↦ ?_⟩
  obtain ⟨y', hy'⟩ :=
    (exists_isMonolithicMGAFeasible_iff_isDecomposedMGAFeasible hPoly hRec hBdd).mpr hx'
  exact hOpt.mgaObj_le hy'

/-- Monolithic-to-decomposed MGA optimality transfer deriving subproblem boundedness below from the
existence of a least-cost optimal solution. -/
theorem isDecomposedMGAOptimal_of_isMonolithicMGAOptimal_and_leastCost [Finite r]
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hLS : ∃ x₀ y₀, IsLeastCostOptimal c d A B b X Y x₀ y₀)
    (hOpt : IsMonolithicMGAOptimal c d A B b X Y w ε xStar yStar) :
    IsDecomposedMGAOptimal c d A B b X Y w ε xStar := by
  obtain ⟨x₀, y₀, hLS₀⟩ := hLS
  exact isDecomposedMGAOptimal_of_isMonolithicMGAOptimal hPoly hRec
    (fun x hx p ↦ bddBelow_subproblem_of_isLeastCostOptimal hLS₀ hx (hRec x hx) p) hOpt

/-- If `xHat` is optimal for the decomposed MGA master problem, `yHat p` is subproblem-optimal at
`xHat` for every `p : P`, and every period subproblem on `X` is bounded below, then `(xHat, yHat)`
is optimal for the monolithic MGA problem. -/
theorem isMonolithicMGAOptimal_of_isDecomposedMGAOptimal
    (hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hOpt : IsDecomposedMGAOptimal c d A B b X Y w ε xHat)
    (hSub : ∀ p : P, IsSubproblemOptimal d A B b Y p xHat (yHat p)) :
    IsMonolithicMGAOptimal c d A B b X Y w ε xHat yHat :=
  ⟨isMonolithicMGAFeasible_of_isDecomposedMGAFeasible hOpt.isDecomposedMGAFeasible hSub,
    fun x' _ hFeas' ↦ hOpt.mgaObj_le (isDecomposedMGAFeasible_of_isMonolithicMGAFeasible hFeas'
      (hBdd x' hFeas'.isLeastCostFeasible.mem_plan))⟩

/-- Decomposed-to-monolithic MGA optimality transfer deriving subproblem boundedness below from
operational recourse on `X` and the existence of a least-cost optimal solution. -/
theorem isMonolithicMGAOptimal_of_isDecomposedMGAOptimal_and_leastCost
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hLS : ∃ x₀ y₀, IsLeastCostOptimal c d A B b X Y x₀ y₀)
    (hOpt : IsDecomposedMGAOptimal c d A B b X Y w ε xHat)
    (hSub : ∀ p : P, IsSubproblemOptimal d A B b Y p xHat (yHat p)) :
    IsMonolithicMGAOptimal c d A B b X Y w ε xHat yHat := by
  obtain ⟨x₀, y₀, hLS₀⟩ := hLS
  exact isMonolithicMGAOptimal_of_isDecomposedMGAOptimal
    (fun x hx p ↦ bddBelow_subproblem_of_isLeastCostOptimal hLS₀ hx (hRec x hx) p) hOpt hSub

/-- Existence of a monolithic MGA optimal completion `(xHat, yHat)` from any decomposed MGA optimal
solution `xHat` when every `Y p` is a convex polyhedron and every period subproblem on `X` is
nonempty and bounded below. -/
theorem exists_isMonolithicMGAOptimal_of_isDecomposedMGAOptimal [Finite r]
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hOpt : IsDecomposedMGAOptimal c d A B b X Y w ε xHat) :
    ∃ yHat : P → m → ℝ,
      (∀ p : P, IsSubproblemOptimal d A B b Y p xHat (yHat p)) ∧
        IsMonolithicMGAOptimal c d A B b X Y w ε xHat yHat := by
  have hxHat : xHat ∈ X := hOpt.isDecomposedMGAFeasible.mem_plan
  choose yHat hyHat using fun p : P ↦
    exists_isSubproblemOptimal_of_polyhedron (hPoly p) (hRec xHat hxHat p) (hBdd xHat hxHat p)
  exact ⟨yHat, hyHat, isMonolithicMGAOptimal_of_isDecomposedMGAOptimal hBdd hOpt hyHat⟩

/-- Existence of a monolithic MGA optimal completion `(xHat, yHat)` from any decomposed MGA optimal
solution `xHat`, deriving subproblem boundedness below from operational recourse on `X` and the
existence of a least-cost optimal solution. -/
theorem exists_isMonolithicMGAOptimal_of_isDecomposedMGAOptimal_and_leastCost [Finite r]
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hLS : ∃ x₀ y₀, IsLeastCostOptimal c d A B b X Y x₀ y₀)
    (hOpt : IsDecomposedMGAOptimal c d A B b X Y w ε xHat) :
    ∃ yHat : P → m → ℝ,
      (∀ p : P, IsSubproblemOptimal d A B b Y p xHat (yHat p)) ∧
        IsMonolithicMGAOptimal c d A B b X Y w ε xHat yHat := by
  obtain ⟨x₀, y₀, hLS₀⟩ := hLS
  exact exists_isMonolithicMGAOptimal_of_isDecomposedMGAOptimal hPoly hRec
    (fun x hx p ↦ bddBelow_subproblem_of_isLeastCostOptimal hLS₀ hx (hRec x hx) p) hOpt

/-- Equality of the sets of attainable MGA objective values in the monolithic and decomposed MGA
formulations when every `Y p` is a convex polyhedron and every period subproblem on `X` is
nonempty and bounded below. -/
theorem image_mgaObj_monolithicMGAFeasibleSet_eq [Finite r]
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (w : n → ℝ) (ε : ℝ) :
    ((fun xy ↦ mgaObj w xy.1) '' monolithicMGAFeasibleSet c d A B b X Y ε) =
      mgaObj w '' decomposedMGAFeasibleSet c d A B b X Y ε := by
  ext z
  simp only [Set.mem_image, Prod.exists, mem_monolithicMGAFeasibleSet_iff,
    mem_decomposedMGAFeasibleSet_iff]
  refine ⟨fun ⟨x, y, hFeas, hEq⟩ ↦
      ⟨x, (exists_isMonolithicMGAFeasible_iff_isDecomposedMGAFeasible hPoly hRec hBdd).mp
        ⟨y, hFeas⟩, hEq⟩,
    fun ⟨x, hFeas, hEq⟩ ↦ let ⟨y, hy⟩ :=
      (exists_isMonolithicMGAFeasible_iff_isDecomposedMGAFeasible hPoly hRec hBdd).mpr hFeas
      ⟨x, y, hy, hEq⟩⟩

/-- Optimal-value equality between the monolithic MGA problem and the decomposed MGA master problem
when every `Y p` is a convex polyhedron and every period subproblem on `X` is nonempty and bounded
below. -/
theorem monolithicMGAOptimalValue_eq_decomposedMGAOptimalValue [Finite r]
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBdd : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (w : n → ℝ) (ε : ℝ) :
    monolithicMGAOptimalValue c d A B b X Y w ε =
      decomposedMGAOptimalValue c d A B b X Y w ε := by
  rw [monolithicMGAOptimalValue_apply, decomposedMGAOptimalValue_apply,
    image_mgaObj_monolithicMGAFeasibleSet_eq hPoly hRec hBdd]

/-- General polyhedral attainment for the decomposed MGA master problem. -/
theorem exists_isDecomposedMGAOptimal_of_isConvexPolyhedron [Finite r]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hBdd : BddBelow (mgaObj w '' decomposedMGAFeasibleSet c d A B b X Y ε)) :
    ∃ x, IsDecomposedMGAOptimal c d A B b X Y w ε x := by
  obtain ⟨x₀, hx₀⟩ := hNe; obtain ⟨y₀, hy₀⟩ :=
    (exists_isMonolithicMGAFeasible_iff_isDecomposedMGAFeasible hPolyY hRec hBddSub).mpr hx₀
  obtain ⟨xStar, _, hOpt⟩ := exists_isMonolithicMGAOptimal_of_isConvexPolyhedron hPolyX hPolyY
    ⟨(x₀, y₀), hy₀⟩ (image_mgaObj_monolithicMGAFeasibleSet_eq hPolyY hRec hBddSub w ε ▸ hBdd)
  exact ⟨xStar, isDecomposedMGAOptimal_of_isMonolithicMGAOptimal hPolyY hRec hBddSub hOpt⟩

/-- Compact attainment for the decomposed MGA master problem: if `X` and every `Y p` are compact,
every period subproblem on `X` is nonempty, and the decomposed MGA feasible set is nonempty, then
a decomposed MGA optimal planning vector `x` exists. -/
theorem exists_isDecomposedMGAOptimal_of_isCompact
    (hCompactX : IsCompact X) (hCompactY : ∀ p : P, IsCompact (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ x, IsDecomposedMGAOptimal c d A B b X Y w ε x := by
  have hSubOpt : ∀ x ∈ X, ∀ p : P, ∃ y_p : m → ℝ, IsSubproblemOptimal d A B b Y p x y_p := by
    intro x hx p
    have hEq : subproblemFeasibleSet A B b Y p x =
        Y p ∩ ⋂ i : r, {y_p : m → ℝ | (A p *ᵥ x + B p *ᵥ y_p) i ≤ b p i} := by
      ext y_p; simp [Pi.le_def]
    have hCompSub : IsCompact (subproblemFeasibleSet A B b Y p x) :=
      hEq ▸ (hCompactY p).inter_right (isClosed_iInter fun i ↦ isClosed_le
        (continuous_const.add (continuous_finset_sum_real Finset.univ _ fun j _ ↦
          continuous_const.mul (continuous_apply j))) continuous_const)
    obtain ⟨y_p, hyMem, hyMin⟩ := hCompSub.exists_isMinOn (hRec x hx p)
      (continuous_finset_sum_real Finset.univ _ fun j _ ↦
        continuous_const.mul (continuous_apply j)).continuousOn
    exact ⟨y_p, isSubproblemOptimal_iff_isMinOn.mpr ⟨hyMem, hyMin⟩⟩
  have hBddSub : ∀ x ∈ X, ∀ p : P,
      BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x) := fun x hx p ↦
    let ⟨y_p, hyOpt⟩ := hSubOpt x hx p
    ⟨d p ⬝ᵥ y_p, by rintro _ ⟨y', hy', rfl⟩; exact hyOpt.dotProduct_le hy'⟩
  obtain ⟨x₀, hx₀⟩ := hNe; choose y₀ hy₀ using hSubOpt x₀ hx₀.mem_plan
  obtain ⟨xStar, _, hOpt⟩ := exists_isMonolithicMGAOptimal_of_isCompact (w := w) hCompactX hCompactY
    ⟨(x₀, y₀), isMonolithicMGAFeasible_of_isDecomposedMGAFeasible hx₀ hy₀⟩
  refine ⟨xStar, isDecomposedMGAFeasible_of_isMonolithicMGAFeasible hOpt.isMonolithicMGAFeasible
    (hBddSub xStar hOpt.isMonolithicMGAFeasible.isLeastCostFeasible.mem_plan), fun x' hx' ↦ ?_⟩
  choose y' hy' using hSubOpt x' hx'.mem_plan
  exact hOpt.mgaObj_le (isMonolithicMGAFeasible_of_isDecomposedMGAFeasible hx' hy')

/-- Bounded convex polyhedral attainment for the decomposed MGA master problem without a separate
master-objective boundedness-below hypothesis. -/
theorem exists_isDecomposedMGAOptimal_of_isBounded_isConvexPolyhedron [Finite r]
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ x, IsDecomposedMGAOptimal c d A B b X Y w ε x :=
  exists_isDecomposedMGAOptimal_of_isConvexPolyhedron hPolyX hPolyY hRec hBddSub hNe
    (((Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX).image
      (continuous_finset_sum_real Finset.univ _ fun j _ ↦
        continuous_const.mul (continuous_apply j))).bddBelow.mono
          (Set.image_mono fun _ hx ↦ hx.mem_plan))

end DecomposedMGA

/-! ### 6. Two-period, two-technology capacity expansion witness -/

section Witness

/-- Non-vacuity and non-degeneracy witness on a two-period (`P = Fin 2`), two-technology
(`n = m = r = Fin 2`) capacity expansion and dispatch problem: both the planning domain `X` and
every operational domain `Y p` are convex polyhedra, operational recourse is nonempty on `X`, a
least-cost optimum `(xLS, yLS)` exists, and at relative slack `β = 1 / 3` the MGA problem explores
a distinct optimal investment portfolio `xStar ≠ xLS` satisfying both monolithic and decomposed MGA
optimality with matching optimal values. -/
theorem exists_twoPeriod_mga_equivalence_witness :
    ∃ (c : Fin 2 → ℝ) (d : Fin 2 → Fin 2 → ℝ)
      (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → Fin 2 → ℝ)
      (X : Set (Fin 2 → ℝ)) (Y : Fin 2 → Set (Fin 2 → ℝ))
      (w xLS xStar : Fin 2 → ℝ) (yLS yStar : Fin 2 → Fin 2 → ℝ) (β ε : ℝ),
      0 < β ∧ β ≤ 1 ∧
      TauCeti.IsConvexPolyhedron X ∧
      (∀ p, TauCeti.IsConvexPolyhedron (Y p)) ∧
      (∀ x ∈ X, ∀ p, (subproblemFeasibleSet A B b Y p x).Nonempty) ∧
      IsLeastCostOptimal c d A B b X Y xLS yLS ∧
      ε = decomposedMGABudget c d A B b Y β xLS ∧
      ε = mgaBudget c d β xLS yLS ∧
      IsMonolithicMGAOptimal c d A B b X Y w ε xStar yStar ∧
      IsDecomposedMGAOptimal c d A B b X Y w ε xStar ∧
      monolithicMGAOptimalValue c d A B b X Y w ε =
        decomposedMGAOptimalValue c d A B b X Y w ε ∧
      xStar ≠ xLS := by
  let DY : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then -1 else if i = 1 then (if j = 0 then -1 else 0) else (if j = 1 then -1 else 0)
  let eY : Fin 3 → ℝ := fun i ↦ if i = 0 then -1 else 0
  let S : Set (Fin 2 → ℝ) := DY.halfspacePolyhedron eY
  have hSMem (v : Fin 2 → ℝ) : v ∈ S ↔ 1 ≤ v 0 + v 1 ∧ 0 ≤ v 0 ∧ 0 ≤ v 1 := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    refine ⟨fun hv ↦ ?_, fun ⟨hSum, hv0, hv1⟩ i ↦ ?_⟩
    · have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
      simp only [DY, eY, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1 h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · fin_cases i <;>
        simp only [DY, eY, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
        linarith
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
  let d : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ -1
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let X : Set (Fin 2 → ℝ) := S; let Y : Fin 2 → Set (Fin 2 → ℝ) := fun _ ↦ S
  let w : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else -1
  let xLS : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let yLS : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
  let xStar : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
  let yStar : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 0 else 1
  let β : ℝ := 1 / 3
  have hPolyX : TauCeti.IsConvexPolyhedron X := isConvexPolyhedron_halfspacePolyhedron DY eY
  have hPoly : ∀ p : Fin 2, TauCeti.IsConvexPolyhedron (Y p) :=
    fun _ ↦ isConvexPolyhedron_halfspacePolyhedron DY eY
  have hRec : ∀ x ∈ X, ∀ p : Fin 2, (subproblemFeasibleSet A B b Y p x).Nonempty := by
    intro x hx _
    obtain ⟨hxSum, hx0, _⟩ := (hSMem x).mp hx
    let yCand : Fin 2 → ℝ := fun j ↦ if j = 0 then min (x 0) 1 else 1 - min (x 0) 1
    refine ⟨yCand, (hSMem yCand).mpr ?_, ?_⟩
    · simp only [yCand, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      exact ⟨by linarith, le_min hx0 zero_le_one, sub_nonneg.mpr (min_le_right (x 0) 1)⟩
    · rw [Pi.le_def, Fin.forall_fin_two]
      simp only [A, B, b, yCand, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.neg_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      refine ⟨by linarith [min_le_left (x 0) 1], ?_⟩
      by_cases hle : x 0 ≤ 1
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right (le_of_not_ge hle)]; linarith
  have hLS : IsLeastCostOptimal c d A B b X Y xLS yLS := by
    refine ⟨⟨(hSMem xLS).mpr (by norm_num [xLS]), fun p ↦ ⟨(hSMem (yLS p)).mpr (by norm_num [yLS]),
      by rw [Pi.le_def, Fin.forall_fin_two]
         norm_num [A, B, b, xLS, yLS, Matrix.neg_mulVec, Matrix.one_mulVec]⟩⟩,
      fun x' y' hFeas' ↦ ?_⟩
    obtain ⟨hx'Sum, _, hx'1⟩ := (hSMem x').mp hFeas'.1
    obtain ⟨hy0Sum, _, _⟩ := (hSMem (y' 0)).mp (hFeas'.2 0).1
    obtain ⟨hy1Sum, _, _⟩ := (hSMem (y' 1)).mp (hFeas'.2 1).1
    simp only [leastCostObj_apply, c, d, xLS, yLS, dotProduct, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, one_mul]; linarith
  have hBudgetVal : mgaBudget c d β xLS yLS = 4 := by
    norm_num [mgaBudget_apply, leastCostObj_apply, c, d, β, xLS, yLS, dotProduct, Fin.sum_univ_two]
  have hMGAOpt : IsMonolithicMGAOptimal c d A B b X Y w (mgaBudget c d β xLS yLS) xStar yStar := by
    rw [hBudgetVal]
    refine ⟨⟨by norm_num [leastCostObj_apply, c, d, xStar, yStar, dotProduct, Fin.sum_univ_two],
      ⟨(hSMem xStar).mpr (by norm_num [xStar]), fun p ↦
        ⟨(hSMem (yStar p)).mpr (by norm_num [yStar]),
        by rw [Pi.le_def, Fin.forall_fin_two]
           norm_num [A, B, b, xStar, yStar, Matrix.neg_mulVec, Matrix.one_mulVec]⟩⟩⟩,
      fun x' y' ⟨hCost', hx'Mem, hy'All⟩ ↦ ?_⟩
    obtain ⟨_, hx'0, _⟩ := (hSMem x').mp hx'Mem
    obtain ⟨hy0Sum, _, _⟩ := (hSMem (y' 0)).mp (hy'All 0).1
    obtain ⟨hy1Sum, _, _⟩ := (hSMem (y' 1)).mp (hy'All 1).1
    simp only [leastCostObj_apply, c, d, dotProduct, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, one_mul] at hCost'
    simp only [mgaObj_apply, w, xStar, dotProduct, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, zero_mul, neg_mul, one_mul, zero_add]; linarith
  have hDecompOpt := isDecomposedMGAOptimal_of_isMonolithicMGAOptimal_and_leastCost
    hPoly hRec ⟨xLS, yLS, hLS⟩ hMGAOpt
  have hBdd : ∀ x ∈ X, ∀ p : Fin 2,
      BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x) :=
    fun x hx p ↦ bddBelow_subproblem_of_isLeastCostOptimal hLS hx (hRec x hx) p
  refine ⟨c, d, A, B, b, X, Y, w, xLS, xStar, yLS, yStar, β, mgaBudget c d β xLS yLS,
    by norm_num [β], by norm_num [β], hPolyX, hPoly, hRec, hLS,
    (decomposedMGABudget_eq_mgaBudget hLS).symm, rfl, hMGAOpt, hDecompOpt,
    monolithicMGAOptimalValue_eq_decomposedMGAOptimalValue hPoly hRec hBdd w _, fun hEq ↦ ?_⟩
  have h0 := congrFun hEq 0; norm_num [xStar, xLS] at h0

end Witness

end Papers.arxiv_2510_26029
