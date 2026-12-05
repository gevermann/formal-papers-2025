module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Dahye Han, Yang Wang,
   "Extreme Strong Branching for QCQPs", arXiv:2510.20650 (v1), https://arxiv.org/abs/2510.20650v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Inv
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

import Mathlib.Topology.Instances.Matrix

/-!
# Convex Relaxations, Spatial Branching Half-Spaces, and Bound Reduction

This module formalizes under standard Lean axioms the foundational optimization structures and
theorems of Section 2 of Santanu S. Dey, Dahye Han, and Yang Wang, *"Extreme Strong Branching for
QCQPs"* (`arXiv:2510.20650v1`):

1. **Extended-real minimization (`minVal`)**: Infimum of a real-valued objective `f : X → ℝ` over a
   feasible set `S : Set X` in `EReal`, assigning `⊤` ($+\infty$) to infeasible subproblems
   (`S = ∅`), together with order-reversal under feasible-set inclusion, binary union splitting,
   image transport, and Weierstrass compact attainment (`exists_isMinOn_and_minVal_eq_of_isCompact`,
   `coe_lt_minVal_iff_of_isCompact`).
2. **Node linear subproblems and epigraph reformulation**: Linear objective
   `linearObj c x = c ⬝ᵥ x`, the relaxation dual bound
   `P_k ⊆ R_k → minVal (linearObj c) R_k ≤ minVal (linearObj c) P_k`, and the exact epigraph
   lifting (`epigraphLift`, `epigraphCost`, `convex_epigraphLift`, `minVal_epigraphLift_eq`)
   reducing an arbitrary nonlinear objective `f : (Fin n → ℝ) → ℝ` on `S ⊆ ℝⁿ` to a linear
   objective on `ℝⁿ⁺¹`.
3. **Spatial branching half-spaces and child objective monotonicity**: Coordinate half-spaces
   `leftHalfspace i α = {x | x i ≤ α}` and `rightHalfspace i α = {x | α ≤ x i}`, branch-splitting
   identities, compatibility with epigraph lifting, and child relaxation value functions `objL` and
   `objR` together with `antitone_objL`, `monotone_objR`, `antitone_objL_inter`, and
   `monotone_objR_inter`.
4. **Feasibility- and optimality-based bound reduction**: Coordinate bound tightening when a left or
   right child relaxation is empty or its optimal value strictly exceeds a tree upper bound
   (`lt_coord_of_left_branch_pruned`, `remark_bound_tighten_left`,
   `remark_bound_tighten_left_of_isMinOn`, and symmetric right-branch theorems).
5. **Product branching score**: Real and extended-real strong branching product scores
   `branchingScoreReal` and `branchingScore` with stability floor `ε > 0`, symmetry, positivity,
   monotonicity in both child bounds, and infinite-score propagation when either child relaxation is
   infeasible (`⊤`).

## Main declarations

* `Papers.arxiv_2510_20650.minVal`: extended-real infimum of `f` over `S`.
* `Papers.arxiv_2510_20650.exists_isMinOn_and_minVal_eq_of_isCompact`: attainment of `minVal` on
  nonempty compact sets under `ContinuousOn`.
* `Papers.arxiv_2510_20650.linearObj`, `Papers.arxiv_2510_20650.relaxation_dual_bound`:
  Euclidean linear objective and relaxation lower-bound inequality.
* `Papers.arxiv_2510_20650.epigraphLift`, `Papers.arxiv_2510_20650.minVal_epigraphLift_eq`:
  epigraph reformulation of nonlinear objectives into linear-objective form.
* `Papers.arxiv_2510_20650.leftHalfspace`, `Papers.arxiv_2510_20650.rightHalfspace`,
  `Papers.arxiv_2510_20650.objL`, `Papers.arxiv_2510_20650.objR`: spatial branching half-spaces
  and parameterized child relaxation objectives.
* `Papers.arxiv_2510_20650.remark_bound_tighten_left`,
  `Papers.arxiv_2510_20650.remark_bound_tighten_right`: variable bound reduction from pruned left
  and right child relaxations.
* `Papers.arxiv_2510_20650.branchingScoreReal`, `Papers.arxiv_2510_20650.branchingScore`:
  product strong branching score on `ℝ` and `EReal`.

## Source correspondence

* Section 2 preamble (`main_arxiv.tex`, lines 97–112):
  `minVal`, `linearObj`, `relaxation_dual_bound`, `epigraphLift`, `epigraphCost`,
  `convex_epigraphLift`, `minVal_epigraphLift_eq`, `leftHalfspace`, `rightHalfspace`.
* Section 2.1 (`\label{section:binary_search}`, lines 114–125):
  `objL`, `objR`, `antitone_objL`, `monotone_objR`, `antitone_objL_inter`, `monotone_objR_inter`.
* Section 2.2 (`\label{section:bound_reduction}`, lines 164–180):
  `lt_coord_of_left_relaxation_empty`, `lt_coord_of_left_branch_pruned`,
  `remark_bound_tighten_left`, `remark_bound_tighten_left_of_isMinOn`,
  `coord_lt_of_right_relaxation_empty`, `coord_lt_of_right_branch_pruned`,
  `remark_bound_tighten_right`, `remark_bound_tighten_right_of_isMinOn`.
* Section 2.3 (`\label{section:branching_score}`, lines 199–206):
  `branchingScoreReal`, `branchingScore`, `branchingScore_coe`, `coe_sq_le_branchingScore`,
  `branchingScore_mono`, `branchingScore_top_left`, `branchingScore_top_right`.

## Formalization Notes

* In `arXiv:2510.20650v1`, Section 2.1 (`\label{section:binary_search}`, `main_arxiv.tex` line 122),
  the right-child relaxed subproblem is displayed with `R_k(x_i ≤ α)` instead of `R_k(x_i ≥ α)`
  immediately before stating that `obj_R(α)` is monotonically non-decreasing in `α`. With
  `R_k(x_i ≤ α)`, the objective value is monotonically non-increasing rather than non-decreasing, as
  witnessed on the unit interval with feasible child subproblems by
  `not_monotoneOn_objL_unitInterval`. Consistent with line 109, Algorithm 1, Section 2.2 (line
  177), and Algorithm 3, `monotone_objR` and `monotone_objR_inter` formalize the
  right-child objective for antitone right-branch relaxations such as
  `α ↦ R_k ∩ rightHalfspace i α`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20650

/-! ### Extended-real minimization -/

/-- Extended-real infimum of a real-valued objective `f : X → ℝ` over a feasible subset `S : Set X`.
When `S = ∅`, `minVal f ∅ = ⊤`, matching the optimization convention that an infeasible
minimization problem has objective value $+\infty$. -/
noncomputable def minVal {X : Type*} (f : X → ℝ) (S : Set X) : EReal :=
  sInf ((fun x ↦ (f x : EReal)) '' S)

/-- Unfolding equation for `minVal`. -/
theorem minVal_def {X : Type*} (f : X → ℝ) (S : Set X) :
    minVal f S = sInf ((fun x ↦ (f x : EReal)) '' S) :=
  rfl

/-- Minimizing over the empty feasible region yields `⊤` ($+\infty$). -/
@[simp, grind =]
theorem minVal_empty {X : Type*} (f : X → ℝ) : minVal f ∅ = ⊤ := by
  simp [minVal]

/-- Minimizing over a singleton `{x}` evaluates `f` at `x`. -/
@[simp, grind =]
theorem minVal_singleton {X : Type*} (f : X → ℝ) (x : X) :
    minVal f {x} = (f x : EReal) := by
  simp [minVal]

/-- Every feasible point `x ∈ S` provides an upper bound `(f x : EReal)` on `minVal f S`. -/
theorem minVal_le_of_mem {X : Type*} {f : X → ℝ} {S : Set X} {x : X} (hx : x ∈ S) :
    minVal f S ≤ (f x : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

/-- Greatest-lower-bound characterization of `minVal f S`: `b ≤ minVal f S` holds if and only if
`b ≤ (f x : EReal)` for every feasible point `x ∈ S`. -/
theorem le_minVal_iff {X : Type*} {f : X → ℝ} {S : Set X} {b : EReal} :
    b ≤ minVal f S ↔ ∀ x ∈ S, b ≤ (f x : EReal) := by
  rw [minVal, le_sInf_iff]
  simp

/-- Strict upper-bound characterization of `minVal f S`: `minVal f S < b` holds if and only if some
feasible point `x ∈ S` satisfies `(f x : EReal) < b`. -/
theorem minVal_lt_iff {X : Type*} {f : X → ℝ} {S : Set X} {b : EReal} :
    minVal f S < b ↔ ∃ x ∈ S, (f x : EReal) < b := by
  rw [minVal, sInf_lt_iff]
  simp

/-- If a real threshold `ub` is strictly below `minVal f S`, then `ub < f x` for every `x ∈ S`. -/
theorem lt_of_lt_minVal {X : Type*} {f : X → ℝ} {S : Set X} {ub : ℝ}
    (h : (ub : EReal) < minVal f S) : ∀ x ∈ S, ub < f x := fun _ hx ↦
  EReal.coe_lt_coe_iff.mp (h.trans_le (minVal_le_of_mem hx))

/-- Expanding the feasible set cannot increase `minVal`: if `S₁ ⊆ S₂`, then
`minVal f S₂ ≤ minVal f S₁`. -/
theorem minVal_anti {X : Type*} {f : X → ℝ} {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    minVal f S₂ ≤ minVal f S₁ :=
  sInf_le_sInf (Set.image_mono h)

/-- Pointwise dominance of objectives on `S` is preserved by `minVal`. -/
theorem minVal_mono_fun {X : Type*} {f g : X → ℝ} {S : Set X}
    (h : ∀ x ∈ S, f x ≤ g x) : minVal f S ≤ minVal g S :=
  le_minVal_iff.mpr fun x hx ↦
    (minVal_le_of_mem hx).trans (EReal.coe_le_coe_iff.mpr (h x hx))

/-- `minVal` depends only on the values of the objective on the feasible set `S`. -/
theorem minVal_congr {X : Type*} {f g : X → ℝ} {S : Set X} (h : Set.EqOn f g S) :
    minVal f S = minVal g S :=
  le_antisymm (minVal_mono_fun fun _ hx ↦ (h hx).le) (minVal_mono_fun fun _ hx ↦ (h hx).ge)

/-- Minimizing over a binary union takes the minimum of the two branch values. -/
theorem minVal_union {X : Type*} (f : X → ℝ) (S₁ S₂ : Set X) :
    minVal f (S₁ ∪ S₂) = min (minVal f S₁) (minVal f S₂) := by
  rw [minVal, Set.image_union, sInf_union]
  rfl

/-- Minimizing `f` over an image `g '' T` coincides with minimizing `f ∘ g` over `T`. -/
theorem minVal_image {X Y : Type*} (f : Y → ℝ) (g : X → Y) (T : Set X) :
    minVal f (g '' T) = minVal (f ∘ g) T := by
  rw [minVal, ← Set.image_comp]
  rfl

/-- `minVal f S` equals `⊤` if and only if the feasible set `S` is empty. -/
theorem minVal_eq_top_iff {X : Type*} {f : X → ℝ} {S : Set X} :
    minVal f S = ⊤ ↔ S = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun h ↦ h ▸ minVal_empty f⟩
  have hle := minVal_le_of_mem (f := f) hx
  rw [h] at hle
  exact (EReal.coe_lt_top (f x)).not_ge hle

/-- `minVal f S` is strictly less than `⊤` if and only if `S` is nonempty. -/
theorem minVal_lt_top_iff_nonempty {X : Type*} {f : X → ℝ} {S : Set X} :
    minVal f S < ⊤ ↔ S.Nonempty := by
  rw [lt_top_iff_ne_top, ne_eq, minVal_eq_top_iff, Set.nonempty_iff_ne_empty]

/-- If `x ∈ S` minimizes `f` on `S`, then `minVal f S = (f x : EReal)`. -/
theorem minVal_eq_coe_of_isMinOn {X : Type*} {f : X → ℝ} {S : Set X} {x : X}
    (hx : x ∈ S) (hmin : IsMinOn f S x) : minVal f S = (f x : EReal) :=
  le_antisymm (minVal_le_of_mem hx)
    (le_minVal_iff.mpr fun _ hy ↦ EReal.coe_le_coe_iff.mpr (hmin hy))

/-- Any `x` attaining `minVal f S = (f x : EReal)` satisfies `IsMinOn f S x`. -/
theorem isMinOn_of_minVal_eq_coe {X : Type*} {f : X → ℝ} {S : Set X} {x : X}
    (hval : minVal f S = (f x : EReal)) : IsMinOn f S x := fun y hy ↦ by
  have hle : (f x : EReal) ≤ (f y : EReal) := hval ▸ minVal_le_of_mem hy
  exact EReal.coe_le_coe_iff.mp hle

/-- Weierstrass extreme-value theorem for `minVal`: a continuous real-valued objective on a
nonempty compact set `S` attains a minimizer `x ∈ S` with `minVal f S = (f x : EReal)`. -/
theorem exists_isMinOn_and_minVal_eq_of_isCompact {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S : Set X} (hK : IsCompact S) (hne : S.Nonempty) (hf : ContinuousOn f S) :
    ∃ x ∈ S, IsMinOn f S x ∧ minVal f S = (f x : EReal) := by
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf
  exact ⟨x, hx, hmin, minVal_eq_coe_of_isMinOn hx hmin⟩

/-- On a compact set `S`, a continuous real-valued objective cannot have `minVal f S = ⊥`. -/
theorem minVal_ne_bot_of_isCompact {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S : Set X} (hK : IsCompact S) (hf : ContinuousOn f S) :
    minVal f S ≠ ⊥ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨x, _, _, hval⟩ := exists_isMinOn_and_minVal_eq_of_isCompact hK hne hf
    rw [hval]
    exact EReal.coe_ne_bot (f x)

/-- On any compact set `S` (covering both `S = ∅` and `S.Nonempty`) on which `f` is continuous,
`(ub : EReal) < minVal f S` holds if and only if `ub < f x` for all `x ∈ S`. -/
theorem coe_lt_minVal_iff_of_isCompact {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S : Set X} {ub : ℝ} (hK : IsCompact S) (hf : ContinuousOn f S) :
    (ub : EReal) < minVal f S ↔ ∀ x ∈ S, ub < f x := by
  refine ⟨lt_of_lt_minVal, fun h ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [minVal_empty]
    exact EReal.coe_lt_top ub
  · obtain ⟨x, hx, _, hval⟩ := exists_isMinOn_and_minVal_eq_of_isCompact hK hne hf
    rw [hval]
    exact EReal.coe_lt_coe_iff.mpr (h x hx)

/-! ### Node linear subproblems and epigraph reformulation -/

/-- Standard Euclidean linear objective `x ↦ c ⬝ᵥ x` on `Fin n → ℝ`. -/
def linearObj {n : ℕ} (c x : Fin n → ℝ) : ℝ :=
  c ⬝ᵥ x

/-- Unfolding equation for `linearObj`. -/
theorem linearObj_def {n : ℕ} (c x : Fin n → ℝ) : linearObj c x = c ⬝ᵥ x :=
  rfl

/-- Pointwise evaluation of `linearObj` as a dot product. -/
@[simp, grind =]
theorem linearObj_apply {n : ℕ} (c x : Fin n → ℝ) : linearObj c x = c ⬝ᵥ x :=
  rfl

/-- Evaluating `linearObj` with the zero cost vector yields `0`. -/
@[grind =]
theorem linearObj_zero_left {n : ℕ} (x : Fin n → ℝ) : linearObj 0 x = 0 := by
  simp

/-- Evaluating `linearObj c` at the origin yields `0`. -/
@[grind =]
theorem linearObj_zero_right {n : ℕ} (c : Fin n → ℝ) : linearObj c 0 = 0 := by
  simp

/-- Additivity of `linearObj` in the cost vector. -/
theorem linearObj_add_left {n : ℕ} (c₁ c₂ x : Fin n → ℝ) :
    linearObj (c₁ + c₂) x = linearObj c₁ x + linearObj c₂ x :=
  add_dotProduct c₁ c₂ x

/-- Additivity of `linearObj c` in the decision vector. -/
theorem linearObj_add_right {n : ℕ} (c x y : Fin n → ℝ) :
    linearObj c (x + y) = linearObj c x + linearObj c y :=
  dotProduct_add c x y

/-- Homogeneity of `linearObj` in the cost vector. -/
theorem linearObj_smul_left {n : ℕ} (a : ℝ) (c x : Fin n → ℝ) :
    linearObj (a • c) x = a * linearObj c x := by
  simp [linearObj, smul_dotProduct]

/-- Homogeneity of `linearObj c` in the decision vector. -/
theorem linearObj_smul_right {n : ℕ} (a : ℝ) (c x : Fin n → ℝ) :
    linearObj c (a • x) = a * linearObj c x := by
  simp [linearObj, dotProduct_smul]

/-- Subtraction preservation of `linearObj c` in the decision vector. -/
theorem linearObj_sub_right {n : ℕ} (c x y : Fin n → ℝ) :
    linearObj c (x - y) = linearObj c x - linearObj c y :=
  dotProduct_sub c x y

/-- Continuity of the linear objective `linearObj c : (Fin n → ℝ) → ℝ`. -/
theorem continuous_linearObj {n : ℕ} (c : Fin n → ℝ) : Continuous (linearObj c) := by
  unfold linearObj
  exact continuous_const.dotProduct continuous_id

/-- Convexity of `linearObj c` on any convex set `S ⊆ (Fin n → ℝ)`. -/
theorem convexOn_linearObj {n : ℕ} (c : Fin n → ℝ) {S : Set (Fin n → ℝ)} (hS : Convex ℝ S) :
    ConvexOn ℝ S (linearObj c) := by
  refine ⟨hS, fun x _ y _ a b _ _ _ ↦ ?_⟩
  rw [linearObj_add_right, linearObj_smul_right, linearObj_smul_right]
  simp [smul_eq_mul]

/-- Dual-bound inequality for a relaxation `R_k` of node feasible region `P_k`: whenever
`P_k ⊆ R_k`, minimizing `linearObj c` over `R_k` yields a valid lower bound on minimizing
`linearObj c` over `P_k`. -/
theorem relaxation_dual_bound {n : ℕ} {c : Fin n → ℝ} {P_k R_k : Set (Fin n → ℝ)}
    (hRelax : P_k ⊆ R_k) : minVal (linearObj c) R_k ≤ minVal (linearObj c) P_k :=
  minVal_anti hRelax

/-- Epigraph lift of a feasible set `S ⊆ (Fin n → ℝ)` under a general nonlinear objective
`f : (Fin n → ℝ) → ℝ`, embedding `(x, t) ∈ ℝⁿ × ℝ` into `Fin (n + 1) → ℝ` via `Fin.castSucc`
for the original coordinates and `Fin.last n` for the epigraph variable `t ≥ f(x)`. -/
def epigraphLift {n : ℕ} (f : (Fin n → ℝ) → ℝ) (S : Set (Fin n → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  {xt | (xt ∘ Fin.castSucc) ∈ S ∧ f (xt ∘ Fin.castSucc) ≤ xt (Fin.last n)}

/-- Unfolding equation for `epigraphLift`. -/
theorem epigraphLift_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (S : Set (Fin n → ℝ)) :
    epigraphLift f S =
      {xt | (xt ∘ Fin.castSucc) ∈ S ∧ f (xt ∘ Fin.castSucc) ≤ xt (Fin.last n)} :=
  rfl

/-- Membership characterization for `epigraphLift f S`. -/
@[simp, grind =]
theorem mem_epigraphLift_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    {xt : Fin (n + 1) → ℝ} :
    xt ∈ epigraphLift f S ↔
      (xt ∘ Fin.castSucc) ∈ S ∧ f (xt ∘ Fin.castSucc) ≤ xt (Fin.last n) :=
  Iff.rfl

/-- Unit coordinate vector selecting the auxiliary epigraph coordinate `Fin.last n`. -/
def epigraphCost (n : ℕ) : Fin (n + 1) → ℝ :=
  Pi.single (Fin.last n) 1

/-- Unfolding equation for `epigraphCost`. -/
theorem epigraphCost_def (n : ℕ) : epigraphCost n = Pi.single (Fin.last n) 1 :=
  rfl

/-- Evaluating `linearObj (epigraphCost n)` extracts the epigraph coordinate `xt (Fin.last n)`. -/
theorem linearObj_epigraphCost {n : ℕ} (xt : Fin (n + 1) → ℝ) :
    linearObj (epigraphCost n) xt = xt (Fin.last n) := by
  simp [linearObj, epigraphCost]

/-- Monotonicity of `epigraphLift f` with respect to the base feasible region `S`. -/
theorem epigraphLift_mono {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h : S₁ ⊆ S₂) : epigraphLift f S₁ ⊆ epigraphLift f S₂ := fun _ hxt ↦
  ⟨h hxt.1, hxt.2⟩

/-- If `S` is convex and `f` is convex on `S`, then `epigraphLift f S` is a convex subset of
`Fin (n + 1) → ℝ`. -/
theorem convex_epigraphLift {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    (hS : Convex ℝ S) (hf : ConvexOn ℝ S f) : Convex ℝ (epigraphLift f S) := by
  intro x hx y hy a b ha hb hab
  have hcomp : ((a • x + b • y) ∘ Fin.castSucc) = a • (x ∘ Fin.castSucc) + b • (y ∘ Fin.castSucc) :=
    rfl
  refine ⟨hcomp ▸ hS hx.1 hy.1 ha hb hab, ?_⟩
  rw [hcomp]
  calc
    f (a • (x ∘ Fin.castSucc) + b • (y ∘ Fin.castSucc))
        ≤ a • f (x ∘ Fin.castSucc) + b • f (y ∘ Fin.castSucc) := hf.2 hx.1 hy.1 ha hb hab
    _ = a * f (x ∘ Fin.castSucc) + b * f (y ∘ Fin.castSucc) := by simp [smul_eq_mul]
    _ ≤ a * x (Fin.last n) + b * y (Fin.last n) :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = (a • x + b • y) (Fin.last n) := by simp [smul_eq_mul]

/-- Exact objective preservation of epigraph reformulation: minimizing any (possibly nonconvex)
function `f : (Fin n → ℝ) → ℝ` over `S` has the exact same extended-real optimal value as
minimizing the linear objective `linearObj (epigraphCost n)` over `epigraphLift f S`. -/
theorem minVal_epigraphLift_eq {n : ℕ} (f : (Fin n → ℝ) → ℝ) (S : Set (Fin n → ℝ)) :
    minVal (linearObj (epigraphCost n)) (epigraphLift f S) = minVal f S := by
  apply le_antisymm
  · rw [le_minVal_iff]
    intro x hx
    let xt : Fin (n + 1) → ℝ := Fin.snoc x (f x)
    have hproj : xt ∘ Fin.castSucc = x := by
      ext i
      simp [xt]
    have hlast : xt (Fin.last n) = f x := by
      simp [xt]
    have hmem : xt ∈ epigraphLift f S := by
      rw [mem_epigraphLift_iff, hproj, hlast]
      exact ⟨hx, le_rfl⟩
    calc
      minVal (linearObj (epigraphCost n)) (epigraphLift f S)
          ≤ (linearObj (epigraphCost n) xt : EReal) := minVal_le_of_mem hmem
      _ = (f x : EReal) := by rw [linearObj_epigraphCost, hlast]
  · rw [le_minVal_iff]
    intro xt hxt
    calc
      minVal f S ≤ (f (xt ∘ Fin.castSucc) : EReal) := minVal_le_of_mem hxt.1
      _ ≤ (xt (Fin.last n) : EReal) := EReal.coe_le_coe_iff.mpr hxt.2
      _ = (linearObj (epigraphCost n) xt : EReal) := by rw [linearObj_epigraphCost]

/-! ### Spatial branching half-spaces and child objective monotonicity -/

/-- Closed left coordinate half-space `{x | x i ≤ α}` for spatial branching on coordinate `i` at
threshold `α`. -/
def leftHalfspace {n : ℕ} (i : Fin n) (α : ℝ) : Set (Fin n → ℝ) :=
  {x | x i ≤ α}

/-- Closed right coordinate half-space `{x | α ≤ x i}` for spatial branching on coordinate `i` at
threshold `α`. -/
def rightHalfspace {n : ℕ} (i : Fin n) (α : ℝ) : Set (Fin n → ℝ) :=
  {x | α ≤ x i}

/-- Unfolding equation for `leftHalfspace`. -/
theorem leftHalfspace_def {n : ℕ} (i : Fin n) (α : ℝ) :
    leftHalfspace i α = {x | x i ≤ α} :=
  rfl

/-- Unfolding equation for `rightHalfspace`. -/
theorem rightHalfspace_def {n : ℕ} (i : Fin n) (α : ℝ) :
    rightHalfspace i α = {x | α ≤ x i} :=
  rfl

/-- Membership characterization for `leftHalfspace i α`. -/
@[simp, grind =]
theorem mem_leftHalfspace_iff {n : ℕ} {i : Fin n} {α : ℝ} {x : Fin n → ℝ} :
    x ∈ leftHalfspace i α ↔ x i ≤ α :=
  Iff.rfl

/-- Membership characterization for `rightHalfspace i α`. -/
@[simp, grind =]
theorem mem_rightHalfspace_iff {n : ℕ} {i : Fin n} {α : ℝ} {x : Fin n → ℝ} :
    x ∈ rightHalfspace i α ↔ α ≤ x i :=
  Iff.rfl

/-- `leftHalfspace i α` is convex. -/
theorem convex_leftHalfspace {n : ℕ} (i : Fin n) (α : ℝ) :
    Convex ℝ (leftHalfspace i α) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_leftHalfspace_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  calc
    a * x i + b * y i ≤ a * α + b * α :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * α := (add_mul a b α).symm
    _ = α := by rw [hab, one_mul]

/-- `rightHalfspace i α` is convex. -/
theorem convex_rightHalfspace {n : ℕ} (i : Fin n) (α : ℝ) :
    Convex ℝ (rightHalfspace i α) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_rightHalfspace_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  calc
    α = (a + b) * α := by rw [hab, one_mul]
    _ = a * α + b * α := add_mul a b α
    _ ≤ a * x i + b * y i :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- `leftHalfspace i α` is topologically closed. -/
theorem isClosed_leftHalfspace {n : ℕ} (i : Fin n) (α : ℝ) :
    IsClosed (leftHalfspace i α) :=
  isClosed_le (continuous_apply i) continuous_const

/-- `rightHalfspace i α` is topologically closed. -/
theorem isClosed_rightHalfspace {n : ℕ} (i : Fin n) (α : ℝ) :
    IsClosed (rightHalfspace i α) :=
  isClosed_le continuous_const (continuous_apply i)

/-- `leftHalfspace i α` expands monotonically as the branching threshold `α` increases. -/
theorem monotone_leftHalfspace {n : ℕ} (i : Fin n) : Monotone (leftHalfspace i) :=
  fun _ _ hαβ _ hx ↦ le_trans hx hαβ

/-- `rightHalfspace i α` shrinks monotonically as the branching threshold `α` increases. -/
theorem antitone_rightHalfspace {n : ℕ} (i : Fin n) : Antitone (rightHalfspace i) :=
  fun _ _ hαβ _ hx ↦ le_trans hαβ hx

/-- The left and right branching half-spaces cover the entire ambient space. -/
@[simp, grind =]
theorem leftHalfspace_union_rightHalfspace {n : ℕ} (i : Fin n) (α : ℝ) :
    leftHalfspace i α ∪ rightHalfspace i α = Set.univ := by
  ext x
  simp [le_total]

/-- Spatial branching partitions any feasible region `S` into its left and right child regions. -/
theorem inter_leftHalfspace_union_inter_rightHalfspace {n : ℕ} (S : Set (Fin n → ℝ))
    (i : Fin n) (α : ℝ) :
    (S ∩ leftHalfspace i α) ∪ (S ∩ rightHalfspace i α) = S := by
  rw [← Set.inter_union_distrib_left, leftHalfspace_union_rightHalfspace, Set.inter_univ]

/-- Spatial branching preserves the optimal value across the two child subproblems. -/
theorem minVal_split_branch {n : ℕ} (f : (Fin n → ℝ) → ℝ) (S : Set (Fin n → ℝ))
    (i : Fin n) (α : ℝ) :
    minVal f S = min (minVal f (S ∩ leftHalfspace i α)) (minVal f (S ∩ rightHalfspace i α)) := by
  rw [← minVal_union, inter_leftHalfspace_union_inter_rightHalfspace]

/-- Epigraph lifting commutes with intersecting the base region with `leftHalfspace i α`. -/
@[grind =]
theorem epigraphLift_inter_leftHalfspace {n : ℕ} (f : (Fin n → ℝ) → ℝ) (S : Set (Fin n → ℝ))
    (i : Fin n) (α : ℝ) :
    epigraphLift f (S ∩ leftHalfspace i α) =
      epigraphLift f S ∩ leftHalfspace i.castSucc α := by
  ext xt
  simp only [mem_epigraphLift_iff, Set.mem_inter_iff, mem_leftHalfspace_iff, Function.comp_apply]
  tauto

/-- Epigraph lifting commutes with intersecting the base region with `rightHalfspace i α`. -/
@[grind =]
theorem epigraphLift_inter_rightHalfspace {n : ℕ} (f : (Fin n → ℝ) → ℝ) (S : Set (Fin n → ℝ))
    (i : Fin n) (α : ℝ) :
    epigraphLift f (S ∩ rightHalfspace i α) =
      epigraphLift f S ∩ rightHalfspace i.castSucc α := by
  ext xt
  simp only [mem_epigraphLift_iff, Set.mem_inter_iff, mem_rightHalfspace_iff, Function.comp_apply]
  tauto

/-- Optimal objective value of a parameterized family of left-child relaxations `R_L α`. -/
noncomputable def objL {n : ℕ} (R_L : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (α : ℝ) : EReal :=
  minVal (linearObj c) (R_L α)

/-- Optimal objective value of a parameterized family of right-child relaxations `R_R α`. -/
noncomputable def objR {n : ℕ} (R_R : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (α : ℝ) : EReal :=
  minVal (linearObj c) (R_R α)

/-- Unfolding equation for `objL`. -/
theorem objL_def {n : ℕ} (R_L : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (α : ℝ) :
    objL R_L c α = minVal (linearObj c) (R_L α) :=
  rfl

/-- Unfolding equation for `objR`. -/
theorem objR_def {n : ℕ} (R_R : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (α : ℝ) :
    objR R_R c α = minVal (linearObj c) (R_R α) :=
  rfl

/-- Pointwise evaluation of `objL`. -/
@[simp, grind =]
theorem objL_apply {n : ℕ} (R_L : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (α : ℝ) :
    objL R_L c α = minVal (linearObj c) (R_L α) :=
  rfl

/-- Pointwise evaluation of `objR`. -/
@[simp, grind =]
theorem objR_apply {n : ℕ} (R_R : ℝ → Set (Fin n → ℝ)) (c : Fin n → ℝ) (α : ℝ) :
    objR R_R c α = minVal (linearObj c) (R_R α) :=
  rfl

/-- When the left-child relaxation `R_L α` expands monotonically with `α`, its optimal objective
value `objL R_L c α` is monotonically non-increasing in `α`. -/
theorem antitone_objL {n : ℕ} {R_L : ℝ → Set (Fin n → ℝ)} (hR : Monotone R_L)
    (c : Fin n → ℝ) : Antitone (objL R_L c) :=
  fun _ _ hαβ ↦ minVal_anti (hR hαβ)

/-- When the right-child relaxation `R_R α` shrinks monotonically with `α`, its optimal objective
value `objR R_R c α` is monotonically non-decreasing in `α`. -/
theorem monotone_objR {n : ℕ} {R_R : ℝ → Set (Fin n → ℝ)} (hR : Antitone R_R)
    (c : Fin n → ℝ) : Monotone (objR R_R c) :=
  fun _ _ hαβ ↦ minVal_anti (hR hαβ)

/-- Unconditional monotonicity of the canonical left-child objective
`α ↦ minVal (linearObj c) (R_k ∩ leftHalfspace i α)`. -/
theorem antitone_objL_inter {n : ℕ} (R_k : Set (Fin n → ℝ)) (i : Fin n) (c : Fin n → ℝ) :
    Antitone (objL (fun α ↦ R_k ∩ leftHalfspace i α) c) :=
  antitone_objL (fun _ _ h ↦ Set.inter_subset_inter_right R_k (monotone_leftHalfspace i h)) c

/-- Unconditional monotonicity of the canonical right-child objective
`α ↦ minVal (linearObj c) (R_k ∩ rightHalfspace i α)`. -/
theorem monotone_objR_inter {n : ℕ} (R_k : Set (Fin n → ℝ)) (i : Fin n) (c : Fin n → ℝ) :
    Monotone (objR (fun α ↦ R_k ∩ rightHalfspace i α) c) :=
  monotone_objR (fun _ _ h ↦ Set.inter_subset_inter_right R_k (antitone_rightHalfspace i h)) c

/-- Whenever a left-child relaxation satisfies `R_L α ⊆ R_k`, the parent relaxation value is at
most `objL R_L c α`. -/
theorem minVal_le_objL_of_subset {n : ℕ} {R_k : Set (Fin n → ℝ)}
    {R_L : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {α : ℝ} (hSub : R_L α ⊆ R_k) :
    minVal (linearObj c) R_k ≤ objL R_L c α :=
  minVal_anti hSub

/-- Whenever a right-child relaxation satisfies `R_R α ⊆ R_k`, the parent relaxation value is at
most `objR R_R c α`. -/
theorem minVal_le_objR_of_subset {n : ℕ} {R_k : Set (Fin n → ℝ)}
    {R_R : ℝ → Set (Fin n → ℝ)} {c : Fin n → ℝ} {α : ℝ} (hSub : R_R α ⊆ R_k) :
    minVal (linearObj c) R_k ≤ objR R_R c α :=
  minVal_anti hSub

/-- On the nonempty compact convex unit interval `R_k = {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}` with
linear objective `c = fun _ ↦ -1`, every threshold `α ∈ Set.Icc 0 1` yields a nonempty compact
convex left-branch region `R_k ∩ leftHalfspace 0 α`, yet the left-half-space minimum is strictly
decreasing rather than monotonically non-decreasing on `Set.Icc 0 1`. -/
theorem not_monotoneOn_objL_unitInterval :
    let R_k : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let c : Fin 1 → ℝ := fun _ ↦ -1
    (∀ α ∈ Set.Icc (0 : ℝ) 1, (R_k ∩ leftHalfspace 0 α).Nonempty) ∧
      ¬ MonotoneOn (fun α ↦ minVal (linearObj c) (R_k ∩ leftHalfspace 0 α)) (Set.Icc 0 1) := by
  intro R_k c
  refine ⟨fun α hα ↦ ⟨0, ⟨le_rfl, by norm_num⟩, hα.1⟩, fun hmono ↦ ?_⟩
  have h14 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h34 : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hle : minVal (linearObj c) (R_k ∩ leftHalfspace 0 (1 / 4)) ≤
      minVal (linearObj c) (R_k ∩ leftHalfspace 0 (3 / 4)) :=
    hmono h14 h34 (by norm_num)
  have hlow : ((-1 / 4 : ℝ) : EReal) ≤ minVal (linearObj c) (R_k ∩ leftHalfspace 0 (1 / 4)) := by
    rw [le_minVal_iff]
    intro x hx
    have hval : linearObj c x = -x 0 := by simp [linearObj, dotProduct, c]
    have hxle : x 0 ≤ 1 / 4 := mem_leftHalfspace_iff.mp hx.2
    rw [hval, EReal.coe_le_coe_iff]
    linarith
  have hx34 : (fun _ : Fin 1 ↦ (3 / 4 : ℝ)) ∈ R_k ∩ leftHalfspace 0 (3 / 4) := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    simp
  have hupp : minVal (linearObj c) (R_k ∩ leftHalfspace 0 (3 / 4)) ≤ ((-3 / 4 : ℝ) : EReal) := by
    calc
      minVal (linearObj c) (R_k ∩ leftHalfspace 0 (3 / 4))
          ≤ (linearObj c (fun _ : Fin 1 ↦ (3 / 4 : ℝ)) : EReal) := minVal_le_of_mem hx34
      _ = ((-3 / 4 : ℝ) : EReal) := by
          congr 1
          simp [linearObj, dotProduct, c]
          ring
  have hcontra : (-1 / 4 : ℝ) ≤ -3 / 4 :=
    EReal.coe_le_coe_iff.mp ((hlow.trans hle).trans hupp)
  linarith

/-! ### Feasibility- and optimality-based bound reduction -/

/-- Strict feasibility-based lower-bound tightening: if `R_L` relaxes `P_k ∩ leftHalfspace i α` and
`R_L` is empty, then every feasible point `x ∈ P_k` satisfies `α < x i`. -/
theorem lt_coord_of_left_relaxation_empty {n : ℕ} {P_k R_L : Set (Fin n → ℝ)}
    {i : Fin n} {α : ℝ} (hRelax : P_k ∩ leftHalfspace i α ⊆ R_L) (hEmpty : R_L = ∅) :
    ∀ x ∈ P_k, α < x i := by
  intro x hx
  by_contra hle
  push Not at hle
  have hmem : x ∈ R_L := hRelax ⟨hx, hle⟩
  rw [hEmpty] at hmem
  exact hmem

/-- Non-strict feasibility-based lower-bound tightening from an infeasible left relaxation. -/
theorem le_coord_of_left_relaxation_empty {n : ℕ} {P_k R_L : Set (Fin n → ℝ)}
    {i : Fin n} {α : ℝ} (hRelax : P_k ∩ leftHalfspace i α ⊆ R_L) (hEmpty : R_L = ∅) :
    ∀ x ∈ P_k, α ≤ x i :=
  fun x hx ↦ (lt_coord_of_left_relaxation_empty hRelax hEmpty x hx).le

/-- Because `minVal (linearObj c) ∅ = ⊤ > (objUb : EReal)`, the disjunction of left-branch
infeasibility and objective-bound pruning is equivalent to the single extended-real strict
inequality `(objUb : EReal) < minVal (linearObj c) R_L`. -/
theorem left_prune_disj_iff_lt_minVal {n : ℕ} {R_L : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {objUb : ℝ} :
    (R_L = ∅ ∨ (objUb : EReal) < minVal (linearObj c) R_L) ↔
      (objUb : EReal) < minVal (linearObj c) R_L := by
  refine ⟨fun h ↦ ?_, Or.inr⟩
  rcases h with rfl | hlt
  · simp
  · exact hlt

/-- Strict lower-bound tightening from left-branch pruning: if `R_L` relaxes
`P_k ∩ leftHalfspace i α` and either `R_L = ∅` or `minVal (linearObj c) R_L > objUb`, then every
feasible point `x ∈ P_k` with objective value `linearObj c x ≤ objUb` satisfies `α < x i`. -/
theorem lt_coord_of_left_branch_pruned {n : ℕ} {P_k R_L : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {i : Fin n} {α objUb : ℝ} {x : Fin n → ℝ}
    (hRelax : P_k ∩ leftHalfspace i α ⊆ R_L)
    (hPrune : R_L = ∅ ∨ (objUb : EReal) < minVal (linearObj c) R_L)
    (hx : x ∈ P_k) (hub : linearObj c x ≤ objUb) :
    α < x i := by
  have hlt := left_prune_disj_iff_lt_minVal.mp hPrune
  by_contra hle
  push Not at hle
  exact not_lt_of_ge hub (lt_of_lt_minVal hlt x (hRelax ⟨hx, hle⟩))

/-- Lower-bound tightening from left-branch pruning: if the left child relaxation `R_L` of
`P_k ∩ leftHalfspace i α` is infeasible or has optimal objective value strictly exceeding the upper
bound `objUb`, then every `x ∈ P_k` with `linearObj c x ≤ objUb` satisfies `α ≤ x i`. -/
theorem remark_bound_tighten_left {n : ℕ} {P_k R_L : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {i : Fin n} {α objUb : ℝ} {x : Fin n → ℝ}
    (hRelax : P_k ∩ leftHalfspace i α ⊆ R_L)
    (hPrune : R_L = ∅ ∨ (objUb : EReal) < minVal (linearObj c) R_L)
    (hx : x ∈ P_k) (hub : linearObj c x ≤ objUb) :
    α ≤ x i :=
  (lt_coord_of_left_branch_pruned hRelax hPrune hx hub).le

/-- Strict lower-bound tightening for a global minimizer `xStar ∈ P_k` when `objUb` upper-bounds an
incumbent point in `P` and `(objUb : EReal) < minVal (linearObj c) R_L`. -/
theorem lt_coord_of_left_branch_pruned_of_isMinOn {n : ℕ} {P P_k R_L : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {i : Fin n} {α objUb : ℝ} {xStar : Fin n → ℝ}
    (hRelax : P_k ∩ leftHalfspace i α ⊆ R_L)
    (hPrune : (objUb : EReal) < minVal (linearObj c) R_L)
    (hInc : ∃ xInc ∈ P, linearObj c xInc ≤ objUb)
    (hxStar : xStar ∈ P_k)
    (hMin : IsMinOn (linearObj c) P xStar) :
    α < xStar i := by
  obtain ⟨xInc, hxInc, hIncUb⟩ := hInc
  exact lt_coord_of_left_branch_pruned hRelax (Or.inr hPrune) hxStar ((hMin hxInc).trans hIncUb)

/-- Global-minimizer lower-bound tightening: if `R_L` relaxes `P_k ∩ leftHalfspace i α`,
`(objUb : EReal) < minVal (linearObj c) R_L`, `objUb` upper-bounds a feasible incumbent in `P`, and
`xStar ∈ P_k` minimizes `linearObj c` over `P`, then `α ≤ xStar i`. -/
theorem remark_bound_tighten_left_of_isMinOn {n : ℕ} {P P_k R_L : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {i : Fin n} {α objUb : ℝ} {xStar : Fin n → ℝ}
    (hRelax : P_k ∩ leftHalfspace i α ⊆ R_L)
    (hPrune : (objUb : EReal) < minVal (linearObj c) R_L)
    (hInc : ∃ xInc ∈ P, linearObj c xInc ≤ objUb)
    (hxStar : xStar ∈ P_k)
    (hMin : IsMinOn (linearObj c) P xStar) :
    α ≤ xStar i :=
  (lt_coord_of_left_branch_pruned_of_isMinOn hRelax hPrune hInc hxStar hMin).le

/-- Strict feasibility-based upper-bound tightening: if `R_R` relaxes `P_k ∩ rightHalfspace i α`
and `R_R` is empty, then every feasible point `x ∈ P_k` satisfies `x i < α`. -/
theorem coord_lt_of_right_relaxation_empty {n : ℕ} {P_k R_R : Set (Fin n → ℝ)}
    {i : Fin n} {α : ℝ} (hRelax : P_k ∩ rightHalfspace i α ⊆ R_R) (hEmpty : R_R = ∅) :
    ∀ x ∈ P_k, x i < α := by
  intro x hx
  by_contra hge
  push Not at hge
  have hmem : x ∈ R_R := hRelax ⟨hx, hge⟩
  rw [hEmpty] at hmem
  exact hmem

/-- Non-strict feasibility-based upper-bound tightening from an infeasible right relaxation. -/
theorem coord_le_of_right_relaxation_empty {n : ℕ} {P_k R_R : Set (Fin n → ℝ)}
    {i : Fin n} {α : ℝ} (hRelax : P_k ∩ rightHalfspace i α ⊆ R_R) (hEmpty : R_R = ∅) :
    ∀ x ∈ P_k, x i ≤ α :=
  fun x hx ↦ (coord_lt_of_right_relaxation_empty hRelax hEmpty x hx).le

/-- Equivalence of the right-branch infeasibility/bound-pruning disjunction with
`(objUb : EReal) < minVal (linearObj c) R_R`. -/
theorem right_prune_disj_iff_lt_minVal {n : ℕ} {R_R : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {objUb : ℝ} :
    (R_R = ∅ ∨ (objUb : EReal) < minVal (linearObj c) R_R) ↔
      (objUb : EReal) < minVal (linearObj c) R_R :=
  left_prune_disj_iff_lt_minVal

/-- Strict upper-bound tightening from right-branch pruning: if `R_R` relaxes
`P_k ∩ rightHalfspace i α` and either `R_R = ∅` or `minVal (linearObj c) R_R > objUb`, then every
feasible point `x ∈ P_k` with objective value `linearObj c x ≤ objUb` satisfies `x i < α`. -/
theorem coord_lt_of_right_branch_pruned {n : ℕ} {P_k R_R : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {i : Fin n} {α objUb : ℝ} {x : Fin n → ℝ}
    (hRelax : P_k ∩ rightHalfspace i α ⊆ R_R)
    (hPrune : R_R = ∅ ∨ (objUb : EReal) < minVal (linearObj c) R_R)
    (hx : x ∈ P_k) (hub : linearObj c x ≤ objUb) :
    x i < α := by
  have hlt := right_prune_disj_iff_lt_minVal.mp hPrune
  by_contra hge
  push Not at hge
  exact not_lt_of_ge hub (lt_of_lt_minVal hlt x (hRelax ⟨hx, hge⟩))

/-- Upper-bound tightening from right-branch pruning: if the right child relaxation `R_R` of
`P_k ∩ rightHalfspace i α` is infeasible or has optimal objective value strictly exceeding the
upper bound `objUb`, then every `x ∈ P_k` with `linearObj c x ≤ objUb` satisfies `x i ≤ α`. -/
theorem remark_bound_tighten_right {n : ℕ} {P_k R_R : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {i : Fin n} {α objUb : ℝ} {x : Fin n → ℝ}
    (hRelax : P_k ∩ rightHalfspace i α ⊆ R_R)
    (hPrune : R_R = ∅ ∨ (objUb : EReal) < minVal (linearObj c) R_R)
    (hx : x ∈ P_k) (hub : linearObj c x ≤ objUb) :
    x i ≤ α :=
  (coord_lt_of_right_branch_pruned hRelax hPrune hx hub).le

/-- Strict upper-bound tightening for a global minimizer `xStar ∈ P_k` when `objUb` upper-bounds an
incumbent point in `P` and `(objUb : EReal) < minVal (linearObj c) R_R`. -/
theorem coord_lt_of_right_branch_pruned_of_isMinOn {n : ℕ} {P P_k R_R : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {i : Fin n} {α objUb : ℝ} {xStar : Fin n → ℝ}
    (hRelax : P_k ∩ rightHalfspace i α ⊆ R_R)
    (hPrune : (objUb : EReal) < minVal (linearObj c) R_R)
    (hInc : ∃ xInc ∈ P, linearObj c xInc ≤ objUb)
    (hxStar : xStar ∈ P_k)
    (hMin : IsMinOn (linearObj c) P xStar) :
    xStar i < α := by
  obtain ⟨xInc, hxInc, hIncUb⟩ := hInc
  exact coord_lt_of_right_branch_pruned hRelax (Or.inr hPrune) hxStar ((hMin hxInc).trans hIncUb)

/-- Global-minimizer upper-bound tightening: if `R_R` relaxes `P_k ∩ rightHalfspace i α`,
`(objUb : EReal) < minVal (linearObj c) R_R`, `objUb` upper-bounds a feasible incumbent in `P`, and
`xStar ∈ P_k` minimizes `linearObj c` over `P`, then `xStar i ≤ α`. -/
theorem remark_bound_tighten_right_of_isMinOn {n : ℕ} {P P_k R_R : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} {i : Fin n} {α objUb : ℝ} {xStar : Fin n → ℝ}
    (hRelax : P_k ∩ rightHalfspace i α ⊆ R_R)
    (hPrune : (objUb : EReal) < minVal (linearObj c) R_R)
    (hInc : ∃ xInc ∈ P, linearObj c xInc ≤ objUb)
    (hxStar : xStar ∈ P_k)
    (hMin : IsMinOn (linearObj c) P xStar) :
    xStar i ≤ α :=
  (coord_lt_of_right_branch_pruned_of_isMinOn hRelax hPrune hInc hxStar hMin).le

/-! ### Strong branching product score -/

/-- Real-valued strong branching product score
`max (vL - objp) ε * max (vR - objp) ε` measuring the dual-bound gains of left and right child
relaxations over parent bound `objp` with stability floor `ε`. -/
def branchingScoreReal (objp ε vL vR : ℝ) : ℝ :=
  max (vL - objp) ε * max (vR - objp) ε

/-- Extended-real strong branching product score
`max (vL - objp) ε * max (vR - objp) ε`, seamlessly handling both finite child bounds and `⊤`
($+\infty$) when a child relaxation is infeasible. -/
noncomputable def branchingScore (objp ε : ℝ) (vL vR : EReal) : EReal :=
  max (vL - (objp : EReal)) (ε : EReal) * max (vR - (objp : EReal)) (ε : EReal)

/-- Unfolding equation for `branchingScoreReal`. -/
theorem branchingScoreReal_def (objp ε vL vR : ℝ) :
    branchingScoreReal objp ε vL vR = max (vL - objp) ε * max (vR - objp) ε :=
  rfl

/-- Unfolding equation for `branchingScore`. -/
theorem branchingScore_def (objp ε : ℝ) (vL vR : EReal) :
    branchingScore objp ε vL vR =
      max (vL - (objp : EReal)) (ε : EReal) * max (vR - (objp : EReal)) (ε : EReal) :=
  rfl

/-- On finite real child bounds, `branchingScore` agrees with the coercion of
`branchingScoreReal`. -/
@[simp, grind =]
theorem branchingScore_coe (objp ε vL vR : ℝ) :
    branchingScore objp ε (vL : EReal) (vR : EReal) =
      ((branchingScoreReal objp ε vL vR : ℝ) : EReal) := by
  unfold branchingScore branchingScoreReal
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_strictMono.monotone.map_max,
    ← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_mul]

/-- Symmetry of `branchingScoreReal` between the left and right child values. -/
theorem branchingScoreReal_comm (objp ε vL vR : ℝ) :
    branchingScoreReal objp ε vL vR = branchingScoreReal objp ε vR vL :=
  mul_comm _ _

/-- Symmetry of `branchingScore` between the left and right child values. -/
theorem branchingScore_comm (objp ε : ℝ) (vL vR : EReal) :
    branchingScore objp ε vL vR = branchingScore objp ε vR vL :=
  mul_comm _ _

/-- For `0 ≤ ε`, `branchingScoreReal objp ε vL vR` is bounded below by `ε ^ 2`. -/
theorem sq_le_branchingScoreReal {objp ε vL vR : ℝ} (hε : 0 ≤ ε) :
    ε ^ 2 ≤ branchingScoreReal objp ε vL vR := by
  unfold branchingScoreReal
  rw [sq]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hε (hε.trans (le_max_right _ _))

/-- For `0 < ε`, `branchingScoreReal objp ε vL vR` is strictly positive. -/
theorem branchingScoreReal_pos {objp ε vL vR : ℝ} (hε : 0 < ε) :
    0 < branchingScoreReal objp ε vL vR :=
  (pow_pos hε 2).trans_le (sq_le_branchingScoreReal hε.le)

/-- For `0 < ε`, `branchingScore objp ε vL vR` is bounded below by `((ε ^ 2 : ℝ) : EReal)`. -/
theorem coe_sq_le_branchingScore {objp ε : ℝ} (hε : 0 < ε) (vL vR : EReal) :
    ((ε ^ 2 : ℝ) : EReal) ≤ branchingScore objp ε vL vR := by
  unfold branchingScore
  have hε0 : (0 : EReal) ≤ (ε : EReal) := EReal.coe_nonneg.mpr hε.le
  calc
    ((ε ^ 2 : ℝ) : EReal) = (ε : EReal) * (ε : EReal) := by rw [sq, EReal.coe_mul]
    _ ≤ max (vL - (objp : EReal)) (ε : EReal) * max (vR - (objp : EReal)) (ε : EReal) :=
        mul_le_mul (le_max_right _ _) (le_max_right _ _) hε0 (hε0.trans (le_max_right _ _))

/-- For `0 < ε`, `branchingScore objp ε vL vR` is strictly greater than `⊥` ($-\infty$), so it
strictly beats the initial sentinel `score* = -∞` in candidate selection. -/
theorem bot_lt_branchingScore {objp ε : ℝ} (hε : 0 < ε) (vL vR : EReal) :
    (⊥ : EReal) < branchingScore objp ε vL vR :=
  (EReal.bot_lt_coe (ε ^ 2)).trans_le (coe_sq_le_branchingScore hε vL vR)

/-- For `0 < ε`, `branchingScore objp ε vL vR` is strictly positive in `EReal`. -/
theorem branchingScore_pos {objp ε : ℝ} (hε : 0 < ε) (vL vR : EReal) :
    (0 : EReal) < branchingScore objp ε vL vR :=
  (EReal.coe_pos.mpr (pow_pos hε 2)).trans_le (coe_sq_le_branchingScore hε vL vR)

/-- Monotonicity of `branchingScoreReal` in both child objective bounds when `0 ≤ ε`. -/
theorem branchingScoreReal_mono {objp ε vL₁ vL₂ vR₁ vR₂ : ℝ} (hε : 0 ≤ ε)
    (hL : vL₁ ≤ vL₂) (hR : vR₁ ≤ vR₂) :
    branchingScoreReal objp ε vL₁ vR₁ ≤ branchingScoreReal objp ε vL₂ vR₂ := by
  unfold branchingScoreReal
  exact mul_le_mul
    (max_le_max_right ε (sub_le_sub_right hL objp))
    (max_le_max_right ε (sub_le_sub_right hR objp))
    (hε.trans (le_max_right _ _))
    (hε.trans (le_max_right _ _))

/-- Monotonicity of `branchingScore` in both extended-real child objective bounds when `0 < ε`. -/
theorem branchingScore_mono {objp ε : ℝ} {vL₁ vL₂ vR₁ vR₂ : EReal} (hε : 0 < ε)
    (hL : vL₁ ≤ vL₂) (hR : vR₁ ≤ vR₂) :
    branchingScore objp ε vL₁ vR₁ ≤ branchingScore objp ε vL₂ vR₂ := by
  unfold branchingScore
  have hε0 : (0 : EReal) ≤ (ε : EReal) := EReal.coe_nonneg.mpr hε.le
  exact mul_le_mul
    (max_le_max_right (ε : EReal) (EReal.sub_le_sub hL le_rfl))
    (max_le_max_right (ε : EReal) (EReal.sub_le_sub hR le_rfl))
    (hε0.trans (le_max_right _ _))
    (hε0.trans (le_max_right _ _))

/-- When the left child relaxation is infeasible (`vL = ⊤`) and `0 < ε`, the branching score is
`⊤` ($+\infty$). -/
theorem branchingScore_top_left {objp ε : ℝ} (hε : 0 < ε) (vR : EReal) :
    branchingScore objp ε ⊤ vR = ⊤ := by
  unfold branchingScore
  rw [EReal.top_sub_coe, top_sup_eq]
  exact EReal.top_mul_of_pos ((EReal.coe_pos.mpr hε).trans_le (le_max_right _ _))

/-- When the right child relaxation is infeasible (`vR = ⊤`) and `0 < ε`, the branching score is
`⊤` ($+\infty$). -/
theorem branchingScore_top_right {objp ε : ℝ} (hε : 0 < ε) (vL : EReal) :
    branchingScore objp ε vL ⊤ = ⊤ := by
  rw [branchingScore_comm, branchingScore_top_left hε]

end Papers.arxiv_2510_20650
