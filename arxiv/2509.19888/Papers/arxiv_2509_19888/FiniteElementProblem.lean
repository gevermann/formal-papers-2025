module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Sven Leyffer, Dominic
   Yang, "An Alternating Direction Method of Multipliers for Topology Optimization",
   arXiv:2509.19888 (v2), https://arxiv.org/abs/2509.19888v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.PlanarTriangle
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2509_19888.ContinuousProblem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Finite Element Discretization, Reduced Compliance, and Planar $P_1$ SIMP FEM

Finite-dimensional control carriers, discrete total variation, discretized elliptic state
equation `A(v) u + f = 0`, reduced compliance, planar $P_1$ finite element stiffness matrices
`K(v)`, discrete elliptic operators `A(v) = -K(v)`, linear (`p = 1`) compliance convexity, and
SIMP (`2 ≤ p`) compliance nonconvexity from Harsh Choudhary, Sven Leyffer, and Dominic Yang,
*"An Alternating Direction Method of Multipliers for Topology Optimization"*
(`arXiv:2509.19888v2`). Copy-split equivalence, augmented Lagrangians, and ADMM subproblems live
in `Papers.arxiv_2509_19888.ADMMSubproblems`.

## Main declarations

- **Controls and feasible sets**: `IsBinaryControl`, `IsRelaxedControl`, `IsVolumeFeasible`,
  `discreteFeasibleSet`, `relaxedFeasibleSet`, `discreteFeasibleSet_subset_relaxedFeasibleSet`,
  `finite_discreteFeasibleSet`, `convex_relaxedFeasibleSet`, `isCompact_relaxedFeasibleSet`,
  `one_le_norm_sub_sq_of_isBinaryControl_ne`,
  `one_le_norm_sub_sq_of_mem_discreteFeasibleSet_ne`, `not_convex_discreteFeasibleSet`.
- **Discrete total variation**: `IsGridEdgeWeight`, `discreteTV`, `discreteTV_nonneg`,
  `convexOn_discreteTV`, `discreteTVLipConst`, `lipschitzWith_discreteTV`,
  `continuous_discreteTV`, `exists_not_differentiableAt_discreteTV`.
- **State equation, planar $P_1$ FEM, and reduced compliance**: `IsStateSol`, `reducedState`,
  `isStateSol_iff_eq_reducedState`, `reducedCompliance`, `reducedCompliance_nonneg_of_neg_posDef`,
  `reducedCompliance_pos_of_neg_posDef`, `continuousOn_reducedCompliance`, `simpConductivityNat`,
  `simpConductivityNat_eq_simpConductivity`, `zeroDirichletLift`, `p1DirichletStiffnessMatrix`,
  `simpStiffnessMatrix`, `isSymm_p1DirichletStiffnessMatrix`,
  `dotProduct_p1DirichletStiffnessMatrix_mulVec`, `posSemidef_p1DirichletStiffnessMatrix`,
  `unitSquareVertexCoords`, `unitSquareTwoTriIncidence`, `unitSquareTwoTriMesh`,
  `unitSquareSouthEastNode`, `posDef_simpStiffnessMatrix_unitSquareTwoTri`,
  `p1DirichletEllipticOp`, `simpEllipticOperator`,
  `neg_simpEllipticOperator_posDef_unitSquareTwoTri`,
  `isUnit_simpEllipticOperator_unitSquareTwoTri`, `convexOn_reducedCompliance_scalarLinear`,
  `convexOn_reducedCompliance_unitSquareTwoTri_linear`,
  `not_convexOn_reducedCompliance_scalarSIMP`, `not_convexOn_reducedCompliance_unitSquareTwoTri`.

## Source correspondence

Anchored to `sn-article.tex` (v2):
- Section 1:
  `IsBinaryControl`, `IsVolumeFeasible`, `discreteFeasibleSet`, `discreteTV`, `IsStateSol`,
  `not_convex_discreteFeasibleSet`, `exists_not_differentiableAt_discreteTV`,
  `convexOn_reducedCompliance_scalarLinear`, `convexOn_reducedCompliance_unitSquareTwoTri_linear`,
  `not_convexOn_reducedCompliance_scalarSIMP`, `not_convexOn_reducedCompliance_unitSquareTwoTri`.
- Section 2: `IsRelaxedControl`,
  `relaxedFeasibleSet`, `simpConductivityNat`, `IsGridEdgeWeight`.
- Section 3 (unit-square mesh $h = 1/32$ and west-north Dirichlet BC):
  `p1DirichletStiffnessMatrix`, `simpStiffnessMatrix`,
  `p1DirichletEllipticOp`, `simpEllipticOperator`, `unitSquareTwoTriMesh`,
  `posDef_simpStiffnessMatrix_unitSquareTwoTri`,
  `neg_simpEllipticOperator_posDef_unitSquareTwoTri`,
  `isUnit_simpEllipticOperator_unitSquareTwoTri`.
- Appendix (`\label{s:app}`, reduced compliance $\phi$ and $\mathcal{F}$): `reducedState`,
  `reducedCompliance`, `reducedCompliance_nonneg_of_neg_posDef`,
  `reducedCompliance_pos_of_neg_posDef`, `one_le_norm_sub_sq_of_mem_discreteFeasibleSet_ne`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19888

open Optimization Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Euclidean Control Carriers, Binary and Relaxed Controls, and Feasible Sets -/

section ControlCarriers

private lemma euclidean_norm_sq_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (x i)

private lemma abs_apply_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

section PointwiseControls
variable {E : Type*}

/-- Elementwise binary design control `w ∈ {0, 1}^E` on `EuclideanSpace ℝ E`. -/
def IsBinaryControl (w : EuclideanSpace ℝ E) : Prop := IsBinaryVec w.ofLp
lemma isBinaryControl_def (w : EuclideanSpace ℝ E) : IsBinaryControl w = IsBinaryVec w.ofLp := rfl
lemma isBinaryControl_iff_isBinaryVec {w : EuclideanSpace ℝ E} :
    IsBinaryControl w ↔ IsBinaryVec w.ofLp := Iff.rfl
@[simp, grind =] lemma isBinaryControl_iff {w : EuclideanSpace ℝ E} :
    IsBinaryControl w ↔ ∀ e : E, IsBinary (w e) := isBinaryVec_iff

/-- The zero control is binary. -/
theorem isBinaryControl_zero : IsBinaryControl (0 : EuclideanSpace ℝ E) := isBinaryVec_zero

/-- Elementwise relaxed design control `v ∈ [0, 1]^E` on `EuclideanSpace ℝ E`. -/
def IsRelaxedControl (v : EuclideanSpace ℝ E) : Prop := IsUnitIntervalVec v.ofLp
lemma isRelaxedControl_def (v : EuclideanSpace ℝ E) :
    IsRelaxedControl v = IsUnitIntervalVec v.ofLp := rfl
lemma isRelaxedControl_iff_isUnitIntervalVec {v : EuclideanSpace ℝ E} :
    IsRelaxedControl v ↔ IsUnitIntervalVec v.ofLp := Iff.rfl
@[simp, grind =] lemma isRelaxedControl_iff {v : EuclideanSpace ℝ E} :
    IsRelaxedControl v ↔ ∀ e : E, 0 ≤ v e ∧ v e ≤ 1 := isUnitIntervalVec_iff

/-- Every binary control belongs to the continuous unit-box relaxation `[0, 1]^E`. -/
theorem IsBinaryControl.isRelaxedControl {w : EuclideanSpace ℝ E} (hw : IsBinaryControl w) :
    IsRelaxedControl w := IsBinaryVec.isUnitIntervalVec hw

/-- The zero control belongs to `[0, 1]^E`. -/
theorem isRelaxedControl_zero : IsRelaxedControl (0 : EuclideanSpace ℝ E) :=
  isBinaryControl_zero.isRelaxedControl

/-- On a finite element set, the set of all binary controls in `EuclideanSpace ℝ E` is finite. -/
theorem finite_isBinaryControl [Finite E] :
    {w : EuclideanSpace ℝ E | IsBinaryControl w}.Finite := by
  let encode : (E → Bool) → EuclideanSpace ℝ E :=
    fun b ↦ WithLp.toLp 2 (fun e ↦ if b e then (1 : ℝ) else 0)
  refine (Set.finite_range encode).subset fun w hw ↦ ?_
  classical
  rw [mem_ofPred_eq, isBinaryControl_iff] at hw
  refine ⟨fun e ↦ decide (w e = 1), ?_⟩
  ext e
  rcases hw e with h0 | h1
  · simp [encode, h0]
  · simp [encode, h1]

end PointwiseControls

section FeasibleSets
variable {E : Type*} [Fintype E]

/-- Discretized volume-fraction constraint `∑ e, w e ≤ vMax * |E|`. -/
def IsVolumeFeasible (vMax : ℝ) (w : EuclideanSpace ℝ E) : Prop :=
  ∑ e : E, w e ≤ vMax * (Fintype.card E : ℝ)
lemma isVolumeFeasible_def (vMax : ℝ) (w : EuclideanSpace ℝ E) :
    IsVolumeFeasible vMax w = (∑ e : E, w e ≤ vMax * (Fintype.card E : ℝ)) := rfl
@[simp, grind =] lemma isVolumeFeasible_iff {vMax : ℝ} {w : EuclideanSpace ℝ E} :
    IsVolumeFeasible vMax w ↔ ∑ e : E, w e ≤ vMax * (Fintype.card E : ℝ) := Iff.rfl

/-- The zero control satisfies `IsVolumeFeasible vMax` whenever `0 ≤ vMax`. -/
theorem isVolumeFeasible_zero {vMax : ℝ} (hv : 0 ≤ vMax) :
    IsVolumeFeasible vMax (0 : EuclideanSpace ℝ E) := by
  rw [isVolumeFeasible_iff]; simp only [PiLp.zero_apply, Finset.sum_const_zero]
  exact mul_nonneg hv (Nat.cast_nonneg _)

/-- Discrete feasible set `ℱ = {w ∈ {0, 1}^|E| | ∑ e, w e ≤ vMax * |E|}`. -/
def discreteFeasibleSet (vMax : ℝ) : Set (EuclideanSpace ℝ E) :=
  {w | IsBinaryControl w ∧ IsVolumeFeasible vMax w}
lemma discreteFeasibleSet_def (vMax : ℝ) : (discreteFeasibleSet vMax : Set (EuclideanSpace ℝ E)) =
    {w | IsBinaryControl w ∧ IsVolumeFeasible vMax w} := rfl
@[simp, grind =] lemma mem_discreteFeasibleSet_iff {vMax : ℝ} {w : EuclideanSpace ℝ E} :
    w ∈ discreteFeasibleSet vMax ↔ IsBinaryControl w ∧ IsVolumeFeasible vMax w := Iff.rfl

/-- Continuous-relaxation feasible set `{v ∈ [0, 1]^|E| | ∑ e, v e ≤ vMax * |E|}`. -/
def relaxedFeasibleSet (vMax : ℝ) : Set (EuclideanSpace ℝ E) :=
  {v | IsRelaxedControl v ∧ IsVolumeFeasible vMax v}
lemma relaxedFeasibleSet_def (vMax : ℝ) : (relaxedFeasibleSet vMax : Set (EuclideanSpace ℝ E)) =
    {v | IsRelaxedControl v ∧ IsVolumeFeasible vMax v} := rfl
@[simp, grind =] lemma mem_relaxedFeasibleSet_iff {vMax : ℝ} {v : EuclideanSpace ℝ E} :
    v ∈ relaxedFeasibleSet vMax ↔ IsRelaxedControl v ∧ IsVolumeFeasible vMax v := Iff.rfl

/-- Every discrete-feasible control belongs to the continuous-relaxation feasible set. -/
theorem discreteFeasibleSet_subset_relaxedFeasibleSet (vMax : ℝ) :
    (discreteFeasibleSet vMax : Set (EuclideanSpace ℝ E)) ⊆ relaxedFeasibleSet vMax :=
  fun _ hw ↦ ⟨hw.1.isRelaxedControl, hw.2⟩

/-- The zero control belongs to `discreteFeasibleSet vMax` whenever `0 ≤ vMax`. -/
theorem zero_mem_discreteFeasibleSet {vMax : ℝ} (hv : 0 ≤ vMax) :
    (0 : EuclideanSpace ℝ E) ∈ discreteFeasibleSet vMax :=
  ⟨isBinaryControl_zero, isVolumeFeasible_zero hv⟩

/-- The zero control belongs to `relaxedFeasibleSet vMax` whenever `0 ≤ vMax`. -/
theorem zero_mem_relaxedFeasibleSet {vMax : ℝ} (hv : 0 ≤ vMax) :
    (0 : EuclideanSpace ℝ E) ∈ relaxedFeasibleSet vMax :=
  discreteFeasibleSet_subset_relaxedFeasibleSet vMax (zero_mem_discreteFeasibleSet hv)

/-- `discreteFeasibleSet vMax` is nonempty whenever `0 ≤ vMax`. -/
theorem discreteFeasibleSet_nonempty {vMax : ℝ} (hv : 0 ≤ vMax) :
    (discreteFeasibleSet vMax : Set (EuclideanSpace ℝ E)).Nonempty :=
  ⟨0, zero_mem_discreteFeasibleSet hv⟩

/-- `relaxedFeasibleSet vMax` is nonempty whenever `0 ≤ vMax`. -/
theorem relaxedFeasibleSet_nonempty {vMax : ℝ} (hv : 0 ≤ vMax) :
    (relaxedFeasibleSet vMax : Set (EuclideanSpace ℝ E)).Nonempty :=
  ⟨0, zero_mem_relaxedFeasibleSet hv⟩

/-- On a nonempty mesh, `relaxedFeasibleSet vMax` is empty whenever `vMax < 0`. -/
theorem relaxedFeasibleSet_eq_empty_of_neg [Nonempty E] {vMax : ℝ} (hv : vMax < 0) :
    (relaxedFeasibleSet vMax : Set (EuclideanSpace ℝ E)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro v ⟨hRel, hVol⟩
  rw [isRelaxedControl_iff] at hRel; rw [isVolumeFeasible_iff] at hVol
  have hNonneg : (0 : ℝ) ≤ ∑ e : E, v e := Finset.sum_nonneg fun e _ ↦ (hRel e).1
  linarith [mul_neg_of_neg_of_pos hv (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card E)]

/-- On a nonempty mesh, `discreteFeasibleSet vMax` is empty whenever `vMax < 0`. -/
theorem discreteFeasibleSet_eq_empty_of_neg [Nonempty E] {vMax : ℝ} (hv : vMax < 0) :
    (discreteFeasibleSet vMax : Set (EuclideanSpace ℝ E)) = ∅ :=
  eq_empty_of_subset (discreteFeasibleSet_subset_relaxedFeasibleSet vMax)
    (relaxedFeasibleSet_eq_empty_of_neg hv)

/-- The discrete feasible set `discreteFeasibleSet vMax` is finite for every `vMax : ℝ`. -/
theorem finite_discreteFeasibleSet (vMax : ℝ) :
    (discreteFeasibleSet vMax : Set (EuclideanSpace ℝ E)).Finite :=
  finite_isBinaryControl.subset fun _ hw ↦ hw.1

/-- The continuous-relaxation feasible set `relaxedFeasibleSet vMax` is convex. -/
theorem convex_relaxedFeasibleSet (vMax : ℝ) :
    Convex ℝ (relaxedFeasibleSet vMax : Set (EuclideanSpace ℝ E)) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [mem_relaxedFeasibleSet_iff, isRelaxedControl_iff, isVolumeFeasible_iff] at hv₁ hv₂ ⊢
  refine ⟨fun e ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (hv₁.1 e).1) (mul_nonneg hb (hv₂.1 e).1),
      by nlinarith [(hv₁.1 e).2, (hv₂.1 e).2]⟩
  · have hSum : (∑ e : E, (a • v₁ + b • v₂) e) = a * (∑ e : E, v₁ e) + b * (∑ e : E, v₂ e) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hSum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hv₁.2 ha)
      (mul_le_mul_of_nonneg_left hv₂.2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- The continuous-relaxation feasible set `relaxedFeasibleSet vMax` is closed. -/
theorem isClosed_relaxedFeasibleSet (vMax : ℝ) :
    IsClosed (relaxedFeasibleSet vMax : Set (EuclideanSpace ℝ E)) := by
  have hEq : (relaxedFeasibleSet vMax : Set (EuclideanSpace ℝ E)) =
      (⋂ e : E, {v : EuclideanSpace ℝ E | 0 ≤ v e} ∩ {v : EuclideanSpace ℝ E | v e ≤ 1}) ∩
        {v : EuclideanSpace ℝ E | ∑ e : E, v e ≤ vMax * (Fintype.card E : ℝ)} := by
    ext v; simp [mem_relaxedFeasibleSet_iff, isRelaxedControl_iff, isVolumeFeasible_iff]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun e ↦ ?_)
    (isClosed_le (continuous_finsetSum _ fun e _ ↦ PiLp.continuous_apply 2 _ e) continuous_const)
  exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ e)).inter
    (isClosed_le (PiLp.continuous_apply 2 _ e) continuous_const)

/-- Every control in `[0, 1]^|E|` has squared Euclidean norm at most `|E|`. -/
theorem norm_sq_le_card_of_isRelaxedControl {v : EuclideanSpace ℝ E} (hv : IsRelaxedControl v) :
    ‖v‖ ^ 2 ≤ (Fintype.card E : ℝ) := by
  rw [euclidean_norm_sq_eq]; rw [isRelaxedControl_iff] at hv
  exact (Finset.sum_le_sum fun e _ ↦
    (by nlinarith [(hv e).1, (hv e).2] : (v e) ^ 2 ≤ (1 : ℝ))).trans_eq (by simp)

/-- The continuous-relaxation feasible set `relaxedFeasibleSet vMax` is bounded. -/
theorem isBounded_relaxedFeasibleSet (vMax : ℝ) :
    Bornology.IsBounded (relaxedFeasibleSet vMax : Set (EuclideanSpace ℝ E)) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ E)).mpr
    ⟨(Fintype.card E : ℝ) + 1, fun v hv ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_sq_le_card_of_isRelaxedControl hv.1, Nat.cast_nonneg (α := ℝ) (Fintype.card E),
    norm_nonneg v]

/-- The continuous-relaxation feasible set `relaxedFeasibleSet vMax` is compact. -/
theorem isCompact_relaxedFeasibleSet (vMax : ℝ) :
    IsCompact (relaxedFeasibleSet vMax : Set (EuclideanSpace ℝ E)) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_relaxedFeasibleSet vMax)
    (isBounded_relaxedFeasibleSet vMax)

/-- Any two distinct binary controls satisfy `1 ≤ ‖w₁ - w₂‖ ^ 2`. -/
theorem one_le_norm_sub_sq_of_isBinaryControl_ne {w₁ w₂ : EuclideanSpace ℝ E}
    (hw₁ : IsBinaryControl w₁) (hw₂ : IsBinaryControl w₂) (hne : w₁ ≠ w₂) :
    1 ≤ ‖w₁ - w₂‖ ^ 2 := by
  have ⟨e₀, he₀⟩ : ∃ e : E, w₁ e ≠ w₂ e := by
    by_contra hAll; push Not at hAll; exact hne (by ext e; exact hAll e)
  rw [euclidean_norm_sq_eq]
  have hTerm : (w₁ e₀ - w₂ e₀) ^ 2 = 1 := by
    rcases isBinaryControl_iff.mp hw₁ e₀ with h1 | h1 <;>
      rcases isBinaryControl_iff.mp hw₂ e₀ with h2 | h2
    · exact absurd (h1.trans h2.symm) he₀
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (h1.trans h2.symm) he₀
  exact (by simpa [PiLp.sub_apply] using hTerm.symm : 1 = ((w₁ - w₂) e₀) ^ 2).trans_le
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e₀))

/-- Any two distinct controls in `discreteFeasibleSet vMax` satisfy `1 ≤ ‖w₁ - w₂‖ ^ 2`. -/
theorem one_le_norm_sub_sq_of_mem_discreteFeasibleSet_ne {vMax : ℝ}
    {w₁ w₂ : EuclideanSpace ℝ E} (hw₁ : w₁ ∈ discreteFeasibleSet vMax)
    (hw₂ : w₂ ∈ discreteFeasibleSet vMax) (hne : w₁ ≠ w₂) : 1 ≤ ‖w₁ - w₂‖ ^ 2 :=
  one_le_norm_sub_sq_of_isBinaryControl_ne hw₁.1 hw₂.1 hne

private lemma single_one_mem_discreteFeasibleSet [DecidableEq E] {vMax : ℝ}
    (hv : 1 ≤ vMax * (Fintype.card E : ℝ)) (e₀ : E) :
    EuclideanSpace.single e₀ (1 : ℝ) ∈ discreteFeasibleSet vMax := by
  refine ⟨isBinaryControl_iff.mpr fun e ↦ by by_cases h : e = e₀ <;> simp [h], ?_⟩
  rw [isVolumeFeasible_iff]
  rwa [show (∑ e : E, (EuclideanSpace.single e₀ (1 : ℝ) : EuclideanSpace ℝ E) e) = 1 by simp]

/-- Nonconvexity of `discreteFeasibleSet vMax` when `Nonempty E` and `1 ≤ vMax * |E|`. -/
theorem not_convex_discreteFeasibleSet [Nonempty E] {vMax : ℝ}
    (hv : 1 ≤ vMax * (Fintype.card E : ℝ)) :
    ¬ Convex ℝ (discreteFeasibleSet vMax : Set (EuclideanSpace ℝ E)) := by
  classical
  intro hConv; obtain ⟨e₀⟩ := ‹Nonempty E›
  have hvNonneg : 0 ≤ vMax := by
    nlinarith [show (0 : ℝ) < Fintype.card E from Nat.cast_pos.mpr Fintype.card_pos]
  have hMid := hConv (zero_mem_discreteFeasibleSet hvNonneg)
    (single_one_mem_discreteFeasibleSet hv e₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hBinMid := isBinaryControl_iff.mp hMid.1 e₀
  simp [isBinary_iff] at hBinMid

end FeasibleSets
end ControlCarriers

/-! ### 2. Discrete Weighted Total Variation Regularizer -/

section TotalVariation

section EdgeWeights
variable {E : Type*}

/-- Uniform-grid element-adjacency edge-weight condition `s e e' ∈ {1, √2}` for all `e' ∈ adj e`. -/
def IsGridEdgeWeight (adj : E → Finset E) (s : E → E → ℝ) : Prop :=
  ∀ e : E, ∀ e' ∈ adj e, s e e' = 1 ∨ s e e' = Real.sqrt 2
lemma isGridEdgeWeight_def (adj : E → Finset E) (s : E → E → ℝ) :
    IsGridEdgeWeight adj s = (∀ e : E, ∀ e' ∈ adj e, s e e' = 1 ∨ s e e' = Real.sqrt 2) := rfl
@[simp, grind =] lemma isGridEdgeWeight_iff {adj : E → Finset E} {s : E → E → ℝ} :
    IsGridEdgeWeight adj s ↔ ∀ e : E, ∀ e' ∈ adj e, s e e' = 1 ∨ s e e' = Real.sqrt 2 := Iff.rfl

/-- Grid edge weights in `{1, √2}` are strictly positive on every adjacent pair. -/
theorem IsGridEdgeWeight.pos {adj : E → Finset E} {s : E → E → ℝ} (hs : IsGridEdgeWeight adj s)
    (e : E) {e' : E} (he' : e' ∈ adj e) : 0 < s e e' := by
  rcases hs e e' he' with h1 | h2
  · rw [h1]; exact one_pos
  · rw [h2]; positivity

/-- Grid edge weights in `{1, √2}` are nonnegative on every adjacent pair. -/
theorem IsGridEdgeWeight.nonneg {adj : E → Finset E} {s : E → E → ℝ}
    (hs : IsGridEdgeWeight adj s) (e : E) {e' : E} (he' : e' ∈ adj e) : 0 ≤ s e e' :=
  (hs.pos e he').le

/-- Grid edge weights in `{1, √2}` are bounded above by `√2` on every adjacent pair. -/
theorem IsGridEdgeWeight.le_sqrt_two {adj : E → Finset E} {s : E → E → ℝ}
    (hs : IsGridEdgeWeight adj s) (e : E) {e' : E} (he' : e' ∈ adj e) : s e e' ≤ Real.sqrt 2 := by
  rcases hs e e' he' with h1 | h2
  · rw [h1]; simp
  · rw [h2]

end EdgeWeights

section DiscreteTV
variable {E : Type*} [Fintype E]

section ExplicitTV
variable (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ)

/-- Discrete weighted total variation `ψ(w) = α * ∑ e, ∑ e' ∈ adj e, |w e - w e'| * s e e'`. -/
noncomputable def discreteTV (w : EuclideanSpace ℝ E) : ℝ :=
  α * ∑ e : E, ∑ e' ∈ adj e, |w e - w e'| * s e e'
lemma discreteTV_def (w : EuclideanSpace ℝ E) :
    discreteTV α adj s w = α * ∑ e : E, ∑ e' ∈ adj e, |w e - w e'| * s e e' := rfl
@[simp, grind =] lemma discreteTV_apply (w : EuclideanSpace ℝ E) :
    discreteTV α adj s w = α * ∑ e : E, ∑ e' ∈ adj e, |w e - w e'| * s e e' := rfl
/-- The zero control has zero discrete total variation. -/
theorem discreteTV_zero : discreteTV α adj s (0 : EuclideanSpace ℝ E) = 0 := by simp

/-- Spatially constant controls have zero discrete total variation. -/
theorem discreteTV_const (c : ℝ) : discreteTV α adj s (WithLp.toLp 2 (fun _ : E ↦ c)) = 0 := by
  simp

/-- Negating a control leaves `discreteTV` unchanged. -/
theorem discreteTV_neg (w : EuclideanSpace ℝ E) :
    discreteTV α adj s (-w) = discreteTV α adj s w := by
  rw [discreteTV_def, discreteTV_def]
  refine congrArg (α * ·) (Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_)
  simp only [PiLp.neg_apply, show -w e - -w e' = -(w e - w e') by ring, abs_neg]

/-- Positive homogeneity of `discreteTV` for nonnegative scalars `0 ≤ c`. -/
theorem discreteTV_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (w : EuclideanSpace ℝ E) :
    discreteTV α adj s (c • w) = c * discreteTV α adj s w := by
  rw [discreteTV_def, discreteTV_def, mul_left_comm]
  refine congrArg (α * ·) ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e' _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]

/-- Explicit global Lipschitz constant `2 * |α| * ∑ e, ∑ e' ∈ adj e, |s e e'|` for `discreteTV`. -/
noncomputable def discreteTVLipConst : NNReal :=
  ⟨2 * |α| * ∑ e : E, ∑ e' ∈ adj e, |s e e'|, by positivity⟩
lemma discreteTVLipConst_def :
    (discreteTVLipConst α adj s : ℝ) = 2 * |α| * ∑ e : E, ∑ e' ∈ adj e, |s e e'| := rfl
@[simp, grind =] lemma coe_discreteTVLipConst :
    (discreteTVLipConst α adj s : ℝ) = 2 * |α| * ∑ e : E, ∑ e' ∈ adj e, |s e e'| := rfl

/-- Explicit Euclidean Lipschitz bound for `discreteTV`. -/
theorem abs_discreteTV_sub_le (w₁ w₂ : EuclideanSpace ℝ E) :
    |discreteTV α adj s w₁ - discreteTV α adj s w₂| ≤
      (discreteTVLipConst α adj s : ℝ) * ‖w₁ - w₂‖ := by
  rw [discreteTV_def, discreteTV_def, ← mul_sub, abs_mul, coe_discreteTVLipConst]
  have hSum :
      |(∑ e : E, ∑ e' ∈ adj e, |w₁ e - w₁ e'| * s e e') -
          ∑ e : E, ∑ e' ∈ adj e, |w₂ e - w₂ e'| * s e e'| ≤
        (2 * ∑ e : E, ∑ e' ∈ adj e, |s e e'|) * ‖w₁ - w₂‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e : E, |(∑ e' ∈ adj e, |w₁ e - w₁ e'| * s e e') -
            ∑ e' ∈ adj e, |w₂ e - w₂ e'| * s e e'|
        ≤ ∑ e : E, ∑ e' ∈ adj e, (2 * ‖w₁ - w₂‖) * |s e e'| := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e' _ ↦ ?_)
          rw [← sub_mul, abs_mul]
          refine mul_le_mul_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_)
            (abs_nonneg _)
          rw [show (w₁ e - w₁ e') - (w₂ e - w₂ e') = (w₁ - w₂) e - (w₁ - w₂) e' by
            simp only [PiLp.sub_apply]; ring]
          exact (abs_sub _ _).trans
            (by linarith [abs_apply_le_norm (w₁ - w₂) e, abs_apply_le_norm (w₁ - w₂) e'])
      _ = (2 * ∑ e : E, ∑ e' ∈ adj e, |s e e'|) * ‖w₁ - w₂‖ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (mul_le_mul_of_nonneg_left hSum (abs_nonneg α)).trans_eq (by ring)

/-- Global Lipschitz continuity of `discreteTV`. -/
theorem lipschitzWith_discreteTV :
    LipschitzWith (discreteTVLipConst α adj s) (discreteTV α adj s) :=
  LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_discreteTV_sub_le α adj s w₁ w₂

/-- Continuity of `discreteTV` on `EuclideanSpace ℝ E`. -/
theorem continuous_discreteTV : Continuous (discreteTV α adj s) :=
  (lipschitzWith_discreteTV α adj s).continuous

end ExplicitTV

/-- When the regularization weight `α = 0`, `discreteTV` vanishes identically. -/
theorem discreteTV_zero_alpha (adj : E → Finset E) (s : E → E → ℝ)
    (w : EuclideanSpace ℝ E) : discreteTV 0 adj s w = 0 := by simp

/-- `discreteTV` is nonnegative whenever `0 ≤ α` and all active edge weights are nonnegative. -/
theorem discreteTV_nonneg {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ} (hα : 0 ≤ α)
    (hs : ∀ e : E, ∀ e' ∈ adj e, 0 ≤ s e e') (w : EuclideanSpace ℝ E) :
    0 ≤ discreteTV α adj s w :=
  mul_nonneg hα <| Finset.sum_nonneg fun e _ ↦
    Finset.sum_nonneg fun e' he' ↦ mul_nonneg (abs_nonneg _) (hs e e' he')

/-- `discreteTV` is nonnegative for `0 ≤ α` and grid edge weights `IsGridEdgeWeight adj s`. -/
theorem discreteTV_nonneg_of_isGridEdgeWeight {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ}
    (hα : 0 ≤ α) (hs : IsGridEdgeWeight adj s) (w : EuclideanSpace ℝ E) :
    0 ≤ discreteTV α adj s w :=
  discreteTV_nonneg hα (fun e _ he' ↦ hs.nonneg e he') w

/-- Subadditivity of `discreteTV` for `0 ≤ α` and nonnegative edge weights. -/
theorem discreteTV_add_le {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ} (hα : 0 ≤ α)
    (hs : ∀ e : E, ∀ e' ∈ adj e, 0 ≤ s e e') (w₁ w₂ : EuclideanSpace ℝ E) :
    discreteTV α adj s (w₁ + w₂) ≤ discreteTV α adj s w₁ + discreteTV α adj s w₂ := by
  rw [discreteTV_def, discreteTV_def, discreteTV_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) hα
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun e' he' ↦ ?_
  rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (hs e e' he')
  rw [show (w₁ + w₂) e - (w₁ + w₂) e' = (w₁ e - w₁ e') + (w₂ e - w₂ e') by
    simp only [PiLp.add_apply]; ring]
  exact abs_add_le _ _

/-- Convexity of `discreteTV` on `EuclideanSpace ℝ E` when `0 ≤ α` and active weights are `≥ 0`. -/
theorem convexOn_discreteTV {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ} (hα : 0 ≤ α)
    (hs : ∀ e : E, ∀ e' ∈ adj e, 0 ≤ s e e') : ConvexOn ℝ univ (discreteTV α adj s) :=
  ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb _ ↦ (discreteTV_add_le hα hs _ _).trans_eq <| by
    rw [discreteTV_smul_of_nonneg α adj s ha, discreteTV_smul_of_nonneg α adj s hb,
      smul_eq_mul, smul_eq_mul]⟩

/-- Upper bound on `discreteTV` over `[0, 1]^|E|`. -/
theorem discreteTV_le_of_isRelaxedControl {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ}
    (hα : 0 ≤ α) (hs : ∀ e : E, ∀ e' ∈ adj e, 0 ≤ s e e')
    {w : EuclideanSpace ℝ E} (hw : IsRelaxedControl w) :
    discreteTV α adj s w ≤ α * ∑ e : E, ∑ e' ∈ adj e, s e e' := by
  rw [discreteTV_def]; rw [isRelaxedControl_iff] at hw
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun e' he' ↦ ?_) hα
  have hAbs : |w e - w e'| ≤ 1 := abs_le.mpr
    ⟨by linarith [(hw e).1, (hw e').2], by linarith [(hw e).2, (hw e').1]⟩
  simpa using mul_le_mul_of_nonneg_right hAbs (hs e e' he')

end DiscreteTV

/-- Nonsmoothness of the total variation regularizer: on a two-element mesh with a single
unit-weight edge and `0 < α`, `discreteTV` is not Fréchet differentiable at `0`. -/
theorem exists_not_differentiableAt_discreteTV {α : ℝ} (hα : 0 < α) :
    ∃ (adj : Fin 2 → Finset (Fin 2)) (s : Fin 2 → Fin 2 → ℝ),
      IsGridEdgeWeight adj s ∧
        ¬ DifferentiableAt ℝ (discreteTV α adj s) (0 : EuclideanSpace ℝ (Fin 2)) := by
  let adj : Fin 2 → Finset (Fin 2) := ![{1}, ∅]
  let s : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  refine ⟨adj, s, isGridEdgeWeight_iff.mpr fun _ _ _ ↦ Or.inl rfl, fun hDiff ↦ ?_⟩
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hDiff0 : DifferentiableAt ℝ (discreteTV α adj s) ((0 : ℝ) • d) := by simpa using hDiff
  have hLine : DifferentiableAt ℝ (fun t : ℝ ↦ discreteTV α adj s (t • d)) 0 :=
    DifferentiableAt.comp (g := discreteTV α adj s) (f := fun t : ℝ ↦ t • d) (0 : ℝ)
      hDiff0 (differentiableAt_id.smul_const d)
  have hSmul : DifferentiableAt ℝ (fun t : ℝ ↦ α⁻¹ • discreteTV α adj s (t • d)) 0 :=
    hLine.const_smul α⁻¹
  have hEq : (fun t : ℝ ↦ α⁻¹ • discreteTV α adj s (t • d)) = abs := by
    ext t; simp [adj, s, d, Fin.sum_univ_two, smul_eq_mul]; field_simp [hα.ne']
  exact not_differentiableAt_abs_zero (hEq ▸ hSmul)

end TotalVariation

/-! ### 3. Discretized PDE State Equation, Reduced Compliance, and Planar `P_1` SIMP FEM -/

section StateAndFEM

section ReducedSpace
variable {E N : Type*} [Fintype N]

/-- Discretized PDE state constraint `A(v) u + f = 0` (incorporating boundary conditions). -/
def IsStateSol (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N)
    (v : EuclideanSpace ℝ E) (u : EuclideanSpace ℝ N) : Prop := A v *ᵥ u.ofLp + f.ofLp = 0
lemma isStateSol_def (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N)
    (v : EuclideanSpace ℝ E) (u : EuclideanSpace ℝ N) :
    IsStateSol A f v u = (A v *ᵥ u.ofLp + f.ofLp = 0) := rfl
@[simp, grind =] lemma isStateSol_iff {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {v : EuclideanSpace ℝ E} {u : EuclideanSpace ℝ N} :
    IsStateSol A f v u ↔ A v *ᵥ u.ofLp + f.ofLp = 0 := Iff.rfl

/-- Equivalent form `A(v) u = -f` of the discretized state equation. -/
theorem isStateSol_iff_mulVec_eq_neg {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {v : EuclideanSpace ℝ E} {u : EuclideanSpace ℝ N} :
    IsStateSol A f v u ↔ A v *ᵥ u.ofLp = -f.ofLp := add_eq_zero_iff_eq_neg

section InvertibleState
variable [DecidableEq N]

/-- Reduced-space state solution `u(v) = -A(v)⁻¹ f` obtained by eliminating the state equation. -/
noncomputable def reducedState (A : EuclideanSpace ℝ E → Matrix N N ℝ)
    (f : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E) : EuclideanSpace ℝ N :=
  WithLp.toLp 2 (-((A v)⁻¹ *ᵥ f.ofLp))
lemma reducedState_def (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N)
    (v : EuclideanSpace ℝ E) : reducedState A f v = WithLp.toLp 2 (-((A v)⁻¹ *ᵥ f.ofLp)) := rfl
@[simp, grind =] lemma reducedState_ofLp (A : EuclideanSpace ℝ E → Matrix N N ℝ)
    (f : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E) :
    (reducedState A f v).ofLp = -((A v)⁻¹ *ᵥ f.ofLp) := rfl
@[simp] theorem reducedState_zero_load (A : EuclideanSpace ℝ E → Matrix N N ℝ)
    (v : EuclideanSpace ℝ E) : reducedState A 0 v = 0 := by ext i; simp [reducedState_def]

/-- Whenever `IsUnit (A v)`, `reducedState A f v` solves `IsStateSol`. -/
theorem isStateSol_reducedState {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {v : EuclideanSpace ℝ E} (hA : IsUnit (A v)) :
    IsStateSol A f v (reducedState A f v) := by
  rw [isStateSol_iff, reducedState_ofLp, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (A v)).mp hA),
    Matrix.one_mulVec, neg_add_cancel]

/-- Whenever `IsUnit (A v)`, `reducedState A f v` is the unique solution of `IsStateSol A f v`. -/
theorem isStateSol_iff_eq_reducedState {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {v : EuclideanSpace ℝ E} (hA : IsUnit (A v))
    {u : EuclideanSpace ℝ N} : IsStateSol A f v u ↔ u = reducedState A f v := by
  refine ⟨fun hu ↦ ?_, fun hEq ↦ hEq ▸ isStateSol_reducedState hA⟩
  have hMul := congrArg ((A v)⁻¹ *ᵥ ·) (isStateSol_iff_mulVec_eq_neg.mp hu)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (A v)).mp hA),
    Matrix.one_mulVec, Matrix.mulVec_neg] at hMul
  exact PiLp.ext (congrFun hMul)

/-- Unique solvability of the discretized state equation whenever `IsUnit (A v)`. -/
theorem existsUnique_isStateSol {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {v : EuclideanSpace ℝ E} (hA : IsUnit (A v)) :
    ∃! u : EuclideanSpace ℝ N, IsStateSol A f v u :=
  ⟨reducedState A f v, isStateSol_reducedState hA,
    fun _ hu ↦ (isStateSol_iff_eq_reducedState hA).mp hu⟩

/-- Whenever `(A v).PosDef`, `reducedState A f v` is the unique solution of `IsStateSol A f v`. -/
theorem isStateSol_iff_eq_reducedState_of_posDef {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {v : EuclideanSpace ℝ E} (hA : (A v).PosDef)
    {u : EuclideanSpace ℝ N} : IsStateSol A f v u ↔ u = reducedState A f v :=
  isStateSol_iff_eq_reducedState hA.isUnit

/-- Reduced compliance functional `φ(v) = fᵀ u(v) = ⟪f, reducedState A f v⟫_ℝ`. -/
noncomputable def reducedCompliance (A : EuclideanSpace ℝ E → Matrix N N ℝ)
    (f : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E) : ℝ := ⟪f, reducedState A f v⟫_ℝ
lemma reducedCompliance_def (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N)
    (v : EuclideanSpace ℝ E) : reducedCompliance A f v = ⟪f, reducedState A f v⟫_ℝ := rfl
@[simp] theorem reducedCompliance_zero_load (A : EuclideanSpace ℝ E → Matrix N N ℝ)
    (v : EuclideanSpace ℝ E) : reducedCompliance A 0 v = 0 := by simp [reducedCompliance_def]

/-- Whenever `IsUnit (A v)` and `IsStateSol A f v u`, `⟪f, u⟫_ℝ = reducedCompliance A f v`. -/
theorem inner_eq_reducedCompliance_of_isStateSol {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {v : EuclideanSpace ℝ E} (hA : IsUnit (A v))
    {u : EuclideanSpace ℝ N} (hu : IsStateSol A f v u) :
    ⟪f, u⟫_ℝ = reducedCompliance A f v := by
  rw [(isStateSol_iff_eq_reducedState hA).mp hu, reducedCompliance_def]

/-- Nonnegativity of reduced compliance: when `(-A v).PosDef`, `0 ≤ reducedCompliance A f v`. -/
theorem reducedCompliance_nonneg_of_neg_posDef {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {v : EuclideanSpace ℝ E} (hA : (-A v).PosDef) :
    0 ≤ reducedCompliance A f v := by
  let u := reducedState A f v
  have hSol : (-A v) *ᵥ u.ofLp = f.ofLp := by
    rw [Matrix.neg_mulVec, isStateSol_iff_mulVec_eq_neg.mp
      (isStateSol_reducedState (neg_neg (A v) ▸ hA.isUnit.neg)), neg_neg]
  rw [reducedCompliance_def, euclidean_inner_eq_dotProduct, ← hSol, dotProduct_comm]
  exact hA.posSemidef.dotProduct_mulVec_nonneg u.ofLp

/-- Strict positivity of reduced compliance for nonzero loads under `(-A v).PosDef`. -/
theorem reducedCompliance_pos_of_neg_posDef {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {v : EuclideanSpace ℝ E} (hA : (-A v).PosDef) (hf : f ≠ 0) :
    0 < reducedCompliance A f v := by
  let u := reducedState A f v
  have hSol : (-A v) *ᵥ u.ofLp = f.ofLp := by
    rw [Matrix.neg_mulVec, isStateSol_iff_mulVec_eq_neg.mp
      (isStateSol_reducedState (neg_neg (A v) ▸ hA.isUnit.neg)), neg_neg]
  have huNe : u.ofLp ≠ 0 := fun h0 ↦ hf <| PiLp.ext <| congrFun <| by simpa [h0] using hSol.symm
  rw [reducedCompliance_def, euclidean_inner_eq_dotProduct, ← hSol, dotProduct_comm]
  exact hA.dotProduct_mulVec_pos huNe

/-- Continuity of `reducedState A f` on any set `S` where `A` is continuous and nonsingular. -/
theorem continuousOn_reducedState {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    (f : EuclideanSpace ℝ N) {S : Set (EuclideanSpace ℝ E)}
    (hCont : ContinuousOn A S) (hUnit : ∀ v ∈ S, IsUnit (A v)) :
    ContinuousOn (reducedState A f) S := by
  have hInv : ContinuousOn (fun v ↦ (A v)⁻¹) S := fun v hv ↦ by
    have hRingInv : ContinuousAt Ring.inverse (A v).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det (A v)).mp (hUnit v hv)).ne_zero
    exact (continuousAt_matrix_inv (A v) hRingInv).comp_continuousWithinAt (hCont v hv)
  exact ((PiLp.continuous_toLp 2 (fun _ : N ↦ ℝ)).comp
    (continuous_id.matrix_mulVec continuous_const).neg).comp_continuousOn hInv

/-- Continuity of `reducedCompliance A f` on any set `S` where `A` is continuous and nonsingular. -/
theorem continuousOn_reducedCompliance {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    (f : EuclideanSpace ℝ N) {S : Set (EuclideanSpace ℝ E)}
    (hCont : ContinuousOn A S) (hUnit : ∀ v ∈ S, IsUnit (A v)) :
    ContinuousOn (reducedCompliance A f) S :=
  continuousOn_const.inner (continuousOn_reducedState f hCont hUnit)

end InvertibleState
end ReducedSpace

/-! #### Planar `P_1` Triangular FEM Assembly, SIMP Law, and Unit-Square Mesh -/

section PlanarFEM

/-- Natural-exponent SIMP conductivity `k(v) = δ + (1 - δ) * v ^ p`, agreeing with
`Papers.arxiv_2509_19888.simpConductivity δ (p : ℝ) v` for `0 ≤ v`. -/
def simpConductivityNat (δ : ℝ) (p : ℕ) (v : ℝ) : ℝ := δ + (1 - δ) * v ^ p
lemma simpConductivityNat_def (δ : ℝ) (p : ℕ) (v : ℝ) :
    simpConductivityNat δ p v = δ + (1 - δ) * v ^ p := rfl
@[simp, grind =] lemma simpConductivityNat_apply (δ : ℝ) (p : ℕ) (v : ℝ) :
    simpConductivityNat δ p v = δ + (1 - δ) * v ^ p := rfl

/-- On `0 ≤ v` (or arbitrary `v : ℝ` via `Real.rpow_natCast`), `simpConductivityNat δ p v` equals
`Papers.arxiv_2509_19888.simpConductivity δ (p : ℝ) v`. -/
theorem simpConductivityNat_eq_simpConductivity (δ : ℝ) (p : ℕ) (v : ℝ) :
    simpConductivityNat δ p v = simpConductivity δ (p : ℝ) v := by
  rw [simpConductivityNat_def, simpConductivity_def, Real.rpow_natCast]

/-- On binary `w ∈ {0, 1}` (`p ≠ 0`), `simpConductivityNat δ p w` agrees with
`twoMaterialConductivity δ 1 w`. -/
theorem simpConductivityNat_eq_twoMaterialConductivity {δ w : ℝ} {p : ℕ} (hp : p ≠ 0)
    (hw : IsBinary w) : simpConductivityNat δ p w = twoMaterialConductivity δ 1 w := by
  rw [simpConductivityNat_eq_simpConductivity]
  exact IsBinary.simpConductivity_eq_twoMaterialConductivity hw δ
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))

/-- Lower bound `δ ≤ simpConductivityNat δ p v` for `δ ≤ 1` and `0 ≤ v`. -/
theorem le_simpConductivityNat {δ v : ℝ} (hδ : δ ≤ 1) (hv : 0 ≤ v) (p : ℕ) :
    δ ≤ simpConductivityNat δ p v :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hδ) (pow_nonneg hv p))

/-- Strict positivity `0 < simpConductivityNat δ p v` for `0 < δ ≤ 1` and `0 ≤ v`. -/
theorem simpConductivityNat_pos {δ v : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hv : 0 ≤ v) (p : ℕ) :
    0 < simpConductivityNat δ p v := hδ₀.trans_le (le_simpConductivityNat hδ₁ hv p)

/-- Continuity of `v ↦ simpConductivityNat δ p v`. -/
theorem continuous_simpConductivityNat (δ : ℝ) (p : ℕ) : Continuous (simpConductivityNat δ p) :=
  continuous_const.add (continuous_const.mul (continuous_pow p))

/-- Extension of free-node values `u : N → ℝ` to `V` by zero on Dirichlet boundary nodes. -/
def zeroDirichletLift {V N : Type*} [Fintype N] [DecidableEq V]
    (freeNode : N → V) (u : N → ℝ) (v : V) : ℝ := ∑ i : N, if freeNode i = v then u i else 0
lemma zeroDirichletLift_def {V N : Type*} [Fintype N] [DecidableEq V]
    (freeNode : N → V) (u : N → ℝ) (v : V) :
    zeroDirichletLift freeNode u v = ∑ i : N, if freeNode i = v then u i else 0 := rfl
@[simp, grind =] lemma zeroDirichletLift_apply {V N : Type*} [Fintype N] [DecidableEq V]
    (freeNode : N → V) (u : N → ℝ) (v : V) :
    zeroDirichletLift freeNode u v = ∑ i : N, if freeNode i = v then u i else 0 := rfl

/-- When `freeNode` is injective, `zeroDirichletLift freeNode u` recovers `u i` at `freeNode i`. -/
theorem zeroDirichletLift_apply_freeNode {V N : Type*} [Fintype N] [DecidableEq V]
    {freeNode : N → V} (hInj : Function.Injective freeNode) (u : N → ℝ) (i : N) :
    zeroDirichletLift freeNode u (freeNode i) = u i := by
  classical
  rw [zeroDirichletLift_apply, show (∑ j : N, if freeNode j = freeNode i then u j else 0) =
    ∑ j : N, if j = i then u j else 0 from Finset.sum_congr rfl fun j _ ↦ by simp [hInj.eq_iff]]
  simp

/-- On Dirichlet boundary vertices `v ∉ range freeNode`, `zeroDirichletLift` vanishes. -/
theorem zeroDirichletLift_apply_of_notMem_range {V N : Type*} [Fintype N] [DecidableEq V]
    {freeNode : N → V} {v : V} (hv : v ∉ Set.range freeNode) (u : N → ℝ) :
    zeroDirichletLift freeNode u v = 0 := by
  rw [zeroDirichletLift_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [show freeNode i ≠ v from fun h ↦ hv ⟨i, h⟩]

/-- Planar `P_1` elliptic stiffness matrix restricted to free nodes `freeNode : N → V` with
elementwise isotropic scalar conductivities `κ : E → ℝ`. -/
noncomputable def p1DirichletStiffnessMatrix {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (κ : E → ℝ) : Matrix N N ℝ :=
  (FiniteElement.PlanarTriangle.ellipticStiffnessMatrix ι W
    (fun e ↦ κ e • (1 : Matrix (Fin 2) (Fin 2) ℝ))).submatrix freeNode freeNode
lemma p1DirichletStiffnessMatrix_def {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (κ : E → ℝ) :
    p1DirichletStiffnessMatrix ι W freeNode κ =
      (FiniteElement.PlanarTriangle.ellipticStiffnessMatrix ι W
        (fun e ↦ κ e • (1 : Matrix (Fin 2) (Fin 2) ℝ))).submatrix freeNode freeNode := rfl
@[simp, grind =] lemma p1DirichletStiffnessMatrix_apply {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (κ : E → ℝ) (i j : N) :
    p1DirichletStiffnessMatrix ι W freeNode κ i j =
      FiniteElement.PlanarTriangle.ellipticStiffnessMatrix ι W
        (fun e ↦ κ e • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (freeNode i) (freeNode j) := rfl

/-- SIMP-parameterized `P_1` Dirichlet stiffness matrix `v ↦ K(v)`. -/
noncomputable def simpStiffnessMatrix {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (δ : ℝ) (p : ℕ)
    (v : EuclideanSpace ℝ E) : Matrix N N ℝ :=
  p1DirichletStiffnessMatrix ι W freeNode (fun e ↦ simpConductivityNat δ p (v e))
lemma simpStiffnessMatrix_def {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (δ : ℝ) (p : ℕ)
    (v : EuclideanSpace ℝ E) : simpStiffnessMatrix ι W freeNode δ p v =
      p1DirichletStiffnessMatrix ι W freeNode (fun e ↦ simpConductivityNat δ p (v e)) := rfl

/-- Symmetry of `p1DirichletStiffnessMatrix` for arbitrary element conductivities `κ`. -/
theorem isSymm_p1DirichletStiffnessMatrix {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (κ : E → ℝ) :
    (p1DirichletStiffnessMatrix ι W freeNode κ).IsSymm := by
  have hGlob := FiniteElement.PlanarTriangle.isSymm_ellipticStiffnessMatrix (ι := ι) (W := W)
    fun e ↦ Matrix.isSymm_one.smul (κ e)
  ext i j; simpa [Matrix.transpose_apply, p1DirichletStiffnessMatrix_apply] using
    congrFun (congrFun hGlob (freeNode i)) (freeNode j)

private lemma sum_zeroDirichletLift_mul {V N : Type*} [Fintype V] [Fintype N] [DecidableEq V]
    (freeNode : N → V) (u : N → ℝ) (g : V → ℝ) :
    (∑ v : V, zeroDirichletLift freeNode u v * g v) = ∑ i : N, u i * g (freeNode i) := by
  simp only [zeroDirichletLift_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ite_mul]

private lemma submatrix_dotProduct_mulVec_eq_zeroDirichletLift {V N : Type*}
    [Fintype V] [Fintype N] [DecidableEq V] (M : Matrix V V ℝ) (freeNode : N → V) (u : N → ℝ) :
    u ⬝ᵥ (M.submatrix freeNode freeNode *ᵥ u) =
      zeroDirichletLift freeNode u ⬝ᵥ (M *ᵥ zeroDirichletLift freeNode u) := by
  symm; rw [dotProduct, sum_zeroDirichletLift_mul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (u i * ·) ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans <|
    (sum_zeroDirichletLift_mul freeNode u _).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Quadratic energy identity for `p1DirichletStiffnessMatrix`. -/
theorem dotProduct_p1DirichletStiffnessMatrix_mulVec {E V N : Type*}
    [Fintype E] [Finite V] [Fintype N] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (κ : E → ℝ) (u : N → ℝ) :
    u ⬝ᵥ (p1DirichletStiffnessMatrix ι W freeNode κ *ᵥ u) =
      ∑ e : E, (1 / 2) * FiniteElement.PlanarTriangle.signedArea (W e) * κ e *
        ((FiniteElement.PlanarTriangle.p1Grad (W e)
            (fun k ↦ zeroDirichletLift freeNode u (ι e k))).1 ^ 2 +
         (FiniteElement.PlanarTriangle.p1Grad (W e)
            (fun k ↦ zeroDirichletLift freeNode u (ι e k))).2 ^ 2) := by
  have := Fintype.ofFinite V
  rw [p1DirichletStiffnessMatrix_def, submatrix_dotProduct_mulVec_eq_zeroDirichletLift,
    FiniteElement.PlanarTriangle.dotProduct_ellipticStiffnessMatrix_mulVec]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [FiniteElement.PlanarTriangle.quadForm2_def]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]; ring

/-- Positive semidefiniteness of `p1DirichletStiffnessMatrix` when `signedArea ≥ 0` and `κ ≥ 0`. -/
theorem posSemidef_p1DirichletStiffnessMatrix {E V N : Type*}
    [Fintype E] [Finite V] [DecidableEq V]
    {ι : E → Fin 3 → V} {W : E → Fin 3 → ℝ × ℝ} (freeNode : N → V) {κ : E → ℝ}
    (hArea : ∀ e : E, 0 ≤ FiniteElement.PlanarTriangle.signedArea (W e))
    (hκ : ∀ e : E, 0 ≤ κ e) : (p1DirichletStiffnessMatrix ι W freeNode κ).PosSemidef :=
  (FiniteElement.PlanarTriangle.posSemidef_ellipticStiffnessMatrix hArea fun e ↦
    Matrix.PosSemidef.one.smul (hκ e)).submatrix freeNode

/-- Continuity of `v ↦ simpStiffnessMatrix ι W freeNode δ p v`. -/
theorem continuous_simpStiffnessMatrix {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (δ : ℝ) (p : ℕ) :
    Continuous (simpStiffnessMatrix ι W freeNode δ p) := by
  refine continuous_matrix fun r c ↦ ?_
  have hEntry : (fun v : EuclideanSpace ℝ E ↦ simpStiffnessMatrix ι W freeNode δ p v r c) =
      fun v ↦ ∑ e : E, ∑ i : Fin 3, ∑ j : Fin 3,
        if ι e i = freeNode r ∧ ι e j = freeNode c then simpConductivityNat δ p (v e) *
          FiniteElement.PlanarTriangle.localStiffnessEntry (W e) 1 i j else 0 := by
    ext v; simp only [simpStiffnessMatrix_def, p1DirichletStiffnessMatrix_apply,
      FiniteElement.PlanarTriangle.ellipticStiffnessMatrix_apply]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs
    · simp only [FiniteElement.PlanarTriangle.localStiffnessEntry_def,
        FiniteElement.PlanarTriangle.quadForm2_def, Matrix.smul_apply, smul_eq_mul]; ring
    · rfl
  rw [hEntry]
  refine continuous_finsetSum _ fun e _ ↦ continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ ?_
  by_cases h : ι e i = freeNode r ∧ ι e j = freeNode c
  · simp only [h, and_self, ↓reduceIte]
    exact ((continuous_simpConductivityNat δ p).comp (PiLp.continuous_apply 2 _ e)).mul
      continuous_const
  · simp only [h, ↓reduceIte]; exact continuous_const

/-! #### Concrete `2`-Element Right-Triangle Unit-Square Mesh (`Ω = [0, 1]²`) -/

/-- The four corner vertices `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)` of `[0, 1]²`. -/
def unitSquareVertexCoords : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]
lemma unitSquareVertexCoords_def : unitSquareVertexCoords = ![(0, 0), (1, 0), (1, 1), (0, 1)] := rfl

/-- Vertex incidence of the `2`-element diagonal-split triangulation of `[0, 1]²`. -/
def unitSquareTwoTriIncidence : Fin 2 → Fin 3 → Fin 4 := ![![0, 1, 2], ![0, 2, 3]]
lemma unitSquareTwoTriIncidence_def : unitSquareTwoTriIncidence = ![![0, 1, 2], ![0, 2, 3]] := rfl

/-- Planar triangle coordinate map for the `2`-element unit-square triangulation. -/
def unitSquareTwoTriMesh (e : Fin 2) (k : Fin 3) : ℝ × ℝ :=
  unitSquareVertexCoords (unitSquareTwoTriIncidence e k)
lemma unitSquareTwoTriMesh_def (e : Fin 2) (k : Fin 3) :
    unitSquareTwoTriMesh e k = unitSquareVertexCoords (unitSquareTwoTriIncidence e k) := rfl

/-- Single free node `(1, 0)` (vertex `1`) under west-north homogeneous Dirichlet BCs. -/
def unitSquareSouthEastNode : Fin 1 → Fin 4 := fun _ ↦ 1
lemma unitSquareSouthEastNode_def : unitSquareSouthEastNode = fun _ : Fin 1 ↦ (1 : Fin 4) := rfl

/-- Every vertex outside `range unitSquareSouthEastNode` lies on `x = 0 ∨ y = 1`. -/
theorem unitSquareSouthEastNode_boundary_partition :
    unitSquareVertexCoords (unitSquareSouthEastNode 0) = (1, 0) ∧
      ∀ v : Fin 4, v ∉ Set.range unitSquareSouthEastNode →
        (unitSquareVertexCoords v).1 = 0 ∨ (unitSquareVertexCoords v).2 = 1 := by
  refine ⟨rfl, fun v hv ↦ ?_⟩
  fin_cases v <;> [exact Or.inl rfl; exact False.elim (hv ⟨0, rfl⟩);
    exact Or.inr rfl; exact Or.inr rfl]

/-- Each triangle in `unitSquareTwoTriMesh` has signed area `1 / 2` and is positively oriented. -/
theorem signedArea_unitSquareTwoTriMesh (e : Fin 2) :
    FiniteElement.PlanarTriangle.signedArea (unitSquareTwoTriMesh e) = 1 / 2 ∧
      FiniteElement.PlanarTriangle.IsPositivelyOriented (unitSquareTwoTriMesh e) := by
  fin_cases e <;> simp [FiniteElement.PlanarTriangle.isPositivelyOriented_iff,
    FiniteElement.PlanarTriangle.signedArea_def, unitSquareTwoTriMesh_def,
    unitSquareTwoTriIncidence_def, unitSquareVertexCoords_def]

/-- Exact evaluation of `p1DirichletStiffnessMatrix` on `unitSquareTwoTriMesh`. -/
theorem p1DirichletStiffnessMatrix_unitSquareTwoTri_apply (κ : Fin 2 → ℝ) (i j : Fin 1) :
    p1DirichletStiffnessMatrix unitSquareTwoTriIncidence unitSquareTwoTriMesh
        unitSquareSouthEastNode κ i j = (1 / 2) * κ 0 := by
  fin_cases i; fin_cases j
  simp only [p1DirichletStiffnessMatrix_apply, unitSquareSouthEastNode_def,
    FiniteElement.PlanarTriangle.ellipticStiffnessMatrix_apply, Fin.sum_univ_two,
    Fin.sum_univ_three, unitSquareTwoTriIncidence_def]
  norm_num [FiniteElement.PlanarTriangle.localStiffnessEntry_def,
    FiniteElement.PlanarTriangle.p1GradBasis_def, FiniteElement.PlanarTriangle.oppositeEdge_apply,
    FiniteElement.PlanarTriangle.rot90_def, FiniteElement.PlanarTriangle.quadForm2_def,
    FiniteElement.PlanarTriangle.signedArea_def, unitSquareTwoTriMesh_def,
    unitSquareTwoTriIncidence_def, unitSquareVertexCoords_def]; ring

/-- Positive definiteness of the SIMP `P_1` stiffness matrix on `unitSquareTwoTriMesh` for every
`0 < δ ≤ 1`, `p : ℕ`, and `v ∈ relaxedFeasibleSet vMax`. -/
theorem posDef_simpStiffnessMatrix_unitSquareTwoTri {δ vMax : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (p : ℕ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ relaxedFeasibleSet vMax) :
    (simpStiffnessMatrix unitSquareTwoTriIncidence unitSquareTwoTriMesh
       unitSquareSouthEastNode δ p v).PosDef := by
  have hκPos : 0 < simpConductivityNat δ p (v 0) :=
    simpConductivityNat_pos hδ₀ hδ₁ (isRelaxedControl_iff.mp hv.1 0).1 p
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_p1DirichletStiffnessMatrix _ _ _ _
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    rw [star_trivial, show x ⬝ᵥ (simpStiffnessMatrix unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode δ p v *ᵥ x) = (1 / 2) * simpConductivityNat δ p (v 0) * (x 0) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, simpStiffnessMatrix_def,
        p1DirichletStiffnessMatrix_unitSquareTwoTri_apply]; ring]; positivity

/-- Planar `P_1` discrete elliptic operator `A = -K` restricted to free nodes `freeNode : N → V`
with elementwise isotropic conductivities `κ : E → ℝ`, matching `A u + f = 0`. -/
noncomputable def p1DirichletEllipticOp {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (κ : E → ℝ) : Matrix N N ℝ :=
  -p1DirichletStiffnessMatrix ι W freeNode κ
lemma p1DirichletEllipticOp_def {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (κ : E → ℝ) :
    p1DirichletEllipticOp ι W freeNode κ = -p1DirichletStiffnessMatrix ι W freeNode κ := rfl
@[simp, grind =] lemma p1DirichletEllipticOp_apply {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (κ : E → ℝ) (i j : N) :
    p1DirichletEllipticOp ι W freeNode κ i j =
      -FiniteElement.PlanarTriangle.ellipticStiffnessMatrix ι W
        (fun e ↦ κ e • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (freeNode i) (freeNode j) := rfl
@[simp] theorem neg_p1DirichletEllipticOp {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (κ : E → ℝ) :
    -p1DirichletEllipticOp ι W freeNode κ = p1DirichletStiffnessMatrix ι W freeNode κ := neg_neg _

/-- SIMP-parameterized `P_1` Dirichlet elliptic operator `A(v) = -K(v)` for `A(v) u + f = 0`. -/
noncomputable def simpEllipticOperator {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (δ : ℝ) (p : ℕ)
    (v : EuclideanSpace ℝ E) : Matrix N N ℝ := -simpStiffnessMatrix ι W freeNode δ p v
lemma simpEllipticOperator_def {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (δ : ℝ) (p : ℕ)
    (v : EuclideanSpace ℝ E) :
    simpEllipticOperator ι W freeNode δ p v = -simpStiffnessMatrix ι W freeNode δ p v := rfl
@[simp, grind =] lemma simpEllipticOperator_apply {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (δ : ℝ) (p : ℕ)
    (v : EuclideanSpace ℝ E) (i j : N) :
    simpEllipticOperator ι W freeNode δ p v i j = -simpStiffnessMatrix ι W freeNode δ p v i j := rfl
@[simp] theorem neg_simpEllipticOperator {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (δ : ℝ) (p : ℕ)
    (v : EuclideanSpace ℝ E) :
    -simpEllipticOperator ι W freeNode δ p v = simpStiffnessMatrix ι W freeNode δ p v := neg_neg _

/-- Continuity of `v ↦ simpEllipticOperator ι W freeNode δ p v`. -/
theorem continuous_simpEllipticOperator {E V N : Type*} [Fintype E] [DecidableEq V]
    (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ) (freeNode : N → V) (δ : ℝ) (p : ℕ) :
    Continuous (simpEllipticOperator ι W freeNode δ p) :=
  (continuous_simpStiffnessMatrix ι W freeNode δ p).neg

/-- On binary controls `w ∈ {0, 1}^E` (`p ≠ 0`), `simpEllipticOperator` with exponent `p` agrees
with the linear (`p = 1`) two-material elliptic operator. -/
theorem simpEllipticOperator_eq_linear_of_isBinaryControl {E V N : Type*}
    [Fintype E] [DecidableEq V] (ι : E → Fin 3 → V) (W : E → Fin 3 → ℝ × ℝ)
    (freeNode : N → V) (δ : ℝ) {p : ℕ} (hp : p ≠ 0) {w : EuclideanSpace ℝ E}
    (hw : IsBinaryControl w) :
    simpEllipticOperator ι W freeNode δ p w = simpEllipticOperator ι W freeNode δ 1 w := by
  have hCond : (fun e ↦ simpConductivityNat δ p (w e)) = fun e ↦ simpConductivityNat δ 1 (w e) := by
    ext e; have hwe := isBinaryControl_iff.mp hw e
    rw [simpConductivityNat_eq_twoMaterialConductivity hp hwe,
      simpConductivityNat_eq_twoMaterialConductivity one_ne_zero hwe]
  simp only [simpEllipticOperator_def, simpStiffnessMatrix_def, hCond]

/-- Positive definiteness of `-simpEllipticOperator` on `unitSquareTwoTriMesh` for every
`0 < δ ≤ 1`, `p : ℕ`, and `v ∈ relaxedFeasibleSet vMax`. -/
theorem neg_simpEllipticOperator_posDef_unitSquareTwoTri {δ vMax : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (p : ℕ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ relaxedFeasibleSet vMax) :
    (-simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
       unitSquareSouthEastNode δ p v).PosDef := by
  rw [neg_simpEllipticOperator]; exact posDef_simpStiffnessMatrix_unitSquareTwoTri hδ₀ hδ₁ p hv

/-- Nonsingularity of `simpEllipticOperator` on `unitSquareTwoTriMesh` for every
`0 < δ ≤ 1`, `p : ℕ`, and `v ∈ relaxedFeasibleSet vMax`. -/
theorem isUnit_simpEllipticOperator_unitSquareTwoTri {δ vMax : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (p : ℕ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ relaxedFeasibleSet vMax) :
    IsUnit (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode δ p v) :=
  neg_neg (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
    unitSquareSouthEastNode δ p v) ▸
      (neg_simpEllipticOperator_posDef_unitSquareTwoTri hδ₀ hδ₁ p hv).isUnit.neg

private lemma inv_smul_one_matrix {N : Type*} [Fintype N] [DecidableEq N] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix N N ℝ))⁻¹ = c⁻¹ • (1 : Matrix N N ℝ) :=
  Matrix.inv_eq_right_inv <| by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]

private lemma reducedCompliance_neg_smul_one {E N : Type*} [Fintype N] [DecidableEq N]
    {δ : ℝ} (p : ℕ) (e₀ : E) (f : EuclideanSpace ℝ N) {v : EuclideanSpace ℝ E}
    (hc : simpConductivityNat δ p (v e₀) ≠ 0) :
    reducedCompliance (fun v : EuclideanSpace ℝ E ↦
        -(simpConductivityNat δ p (v e₀) • (1 : Matrix N N ℝ))) f v =
      ‖f‖ ^ 2 / simpConductivityNat δ p (v e₀) := by
  rw [reducedCompliance_def, euclidean_inner_eq_dotProduct, reducedState_ofLp, ← neg_smul,
    inv_smul_one_matrix (neg_ne_zero.mpr hc), inv_neg, neg_smul, Matrix.neg_mulVec, neg_neg,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, euclidean_norm_sq_eq,
    show f.ofLp ⬝ᵥ f.ofLp = ∑ i : N, (f i) ^ 2 from Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma reducedCompliance_simpEllipticOperator_unitSquareTwoTri_eq
    {δ : ℝ} (p : ℕ) (f : EuclideanSpace ℝ (Fin 1)) {v : EuclideanSpace ℝ (Fin 2)}
    (hc : simpConductivityNat δ p (v 0) ≠ 0) :
    reducedCompliance (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
        unitSquareSouthEastNode δ p) f v =
      2 * reducedCompliance (fun v : EuclideanSpace ℝ (Fin 2) ↦
        -(simpConductivityNat δ p (v 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) f v := by
  have hMat : simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode δ p v =
        -((1 / 2 * simpConductivityNat δ p (v 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    rw [simpEllipticOperator_apply, simpStiffnessMatrix_def,
      p1DirichletStiffnessMatrix_unitSquareTwoTri_apply]; simp
  rw [reducedCompliance_neg_smul_one p 0 f hc, reducedCompliance_def, euclidean_inner_eq_dotProduct,
    reducedState_ofLp, hMat, ← neg_smul,
    inv_smul_one_matrix (N := Fin 1) (neg_ne_zero.mpr (by positivity :
      (1 / 2 : ℝ) * simpConductivityNat δ p (v 0) ≠ 0)),
    inv_neg, neg_smul, Matrix.neg_mulVec, neg_neg, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, euclidean_norm_sq_eq,
    show f.ofLp ⬝ᵥ f.ofLp = ∑ i : Fin 1, (f i) ^ 2 from Finset.sum_congr rfl fun _ _ ↦ by ring]
  field_simp [hc]

/-- Convexity of `reducedCompliance A f` on `relaxedFeasibleSet vMax` for the linear (`p = 1`)
negative-definite scalar operator `A(v) = -(simpConductivityNat δ 1 (v e₀) • 1)`. -/
theorem convexOn_reducedCompliance_scalarLinear {E N : Type*}
    [Fintype E] [Fintype N] [DecidableEq N]
    {δ vMax : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (e₀ : E) (f : EuclideanSpace ℝ N) :
    ConvexOn ℝ (relaxedFeasibleSet vMax)
      (reducedCompliance
        (fun v : EuclideanSpace ℝ E ↦
          -(simpConductivityNat δ 1 (v e₀) • (1 : Matrix N N ℝ))) f) := by
  refine ⟨convex_relaxedFeasibleSet vMax, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
  have hv := (convex_relaxedFeasibleSet vMax) hv₁ hv₂ ha hb hab
  set x := simpConductivityNat δ 1 (v₁ e₀); set y := simpConductivityNat δ 1 (v₂ e₀)
  have hx : 0 < x := simpConductivityNat_pos hδ₀ hδ₁ (isRelaxedControl_iff.mp hv₁.1 e₀).1 1
  have hy : 0 < y := simpConductivityNat_pos hδ₀ hδ₁ (isRelaxedControl_iff.mp hv₂.1 e₀).1 1
  have haxy : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | haPos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos haPos hx) (mul_nonneg hb hy.le)
  have hzEq : simpConductivityNat δ 1 ((a • v₁ + b • v₂) e₀) = a * x + b * y := by
    calc simpConductivityNat δ 1 ((a • v₁ + b • v₂) e₀)
        = (a + b) * δ + (1 - δ) * (a * v₁ e₀ + b * v₂ e₀) := by rw [hab, one_mul]; simp
      _ = a * x + b * y := by simp only [x, y, simpConductivityNat_def]; ring
  rw [reducedCompliance_neg_smul_one 1 e₀ f (v := v₁) hx.ne',
    reducedCompliance_neg_smul_one 1 e₀ f (v := v₂) hy.ne',
    reducedCompliance_neg_smul_one 1 e₀ f (v := a • v₁ + b • v₂) (hzEq ▸ haxy.ne'), hzEq]
  simp only [smul_eq_mul]
  have hDiff : 0 ≤ ‖f‖ ^ 2 * (a * b * (x - y) ^ 2) / (x * y * (a * x + b * y)) := by positivity
  have hId : a * (‖f‖ ^ 2 / x) + b * (‖f‖ ^ 2 / y) = ‖f‖ ^ 2 / (a * x + b * y) +
      ‖f‖ ^ 2 * (a * b * (x - y) ^ 2) / (x * y * (a * x + b * y)) := by
    field_simp [hx.ne', hy.ne', haxy.ne']; rw [mul_assoc]; congr 1
    calc (a * y + x * b) * (a * x + b * y)
        = (a * y + x * b) * (a * x + b * y) - (a + b) ^ 2 * (x * y) + x * y := by
            rw [hab, one_pow, one_mul]; ring
      _ = x * y + a * b * (x - y) ^ 2 := by ring
  linarith

/-- Convexity of `reducedCompliance` on `relaxedFeasibleSet vMax` for the genuine `2`-element
`P_1` elliptic operator `simpEllipticOperator` on `[0, 1]²` with linear conductivity `p = 1`. -/
theorem convexOn_reducedCompliance_unitSquareTwoTri_linear {δ vMax : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (f : EuclideanSpace ℝ (Fin 1)) :
    ConvexOn ℝ (relaxedFeasibleSet vMax)
      (reducedCompliance
        (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
          unitSquareSouthEastNode δ 1) f) :=
  ((convexOn_reducedCompliance_scalarLinear (E := Fin 2) (N := Fin 1) hδ₀ hδ₁ 0 f).smul
    (c := (2 : ℝ)) (by norm_num)).congr fun v hv ↦ by
      dsimp only [Pi.smul_apply, smul_eq_mul]
      exact (reducedCompliance_simpEllipticOperator_unitSquareTwoTri_eq 1 f
        (simpConductivityNat_pos hδ₀ hδ₁ (isRelaxedControl_iff.mp hv.1 0).1 1).ne').symm

/-- Nonconvexity of `reducedCompliance A f` on `relaxedFeasibleSet vMax` for the SIMP (`2 ≤ p`)
negative-definite scalar operator `A(v) = -(simpConductivityNat δ p (v e₀) • 1)` with
`0 < δ < 1`, `1 ≤ vMax * |E|`, and `f ≠ 0`. -/
theorem not_convexOn_reducedCompliance_scalarSIMP {E N : Type*}
    [Fintype E] [Fintype N] [DecidableEq N]
    {δ vMax : ℝ} {p : ℕ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hp : 2 ≤ p)
    (hvMax : 1 ≤ vMax * (Fintype.card E : ℝ)) (e₀ : E) {f : EuclideanSpace ℝ N} (hf : f ≠ 0) :
    ¬ ConvexOn ℝ (relaxedFeasibleSet vMax)
      (reducedCompliance
        (fun v : EuclideanSpace ℝ E ↦
          -(simpConductivityNat δ p (v e₀) • (1 : Matrix N N ℝ))) f) := by
  classical
  have : Nonempty E := ⟨e₀⟩
  intro hConv
  have hvNonneg : 0 ≤ vMax := by
    nlinarith [show (0 : ℝ) < Fintype.card E from Nat.cast_pos.mpr Fintype.card_pos]
  let v₀ : EuclideanSpace ℝ E := 0
  let v₁ : EuclideanSpace ℝ E := EuclideanSpace.single e₀ 1
  let t : ℝ := min (1 / 2) (δ / 2)
  have htPos : 0 < t := lt_min (by norm_num) (half_pos hδ₀)
  have htLtOne : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hIneq := hConv.2 (zero_mem_relaxedFeasibleSet hvNonneg)
    (discreteFeasibleSet_subset_relaxedFeasibleSet vMax
      (single_one_mem_discreteFeasibleSet hvMax e₀))
    (sub_nonneg.mpr htLtOne.le) htPos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hIneq
  have hv0Eq : simpConductivityNat δ p (v₀ e₀) = δ := by simp [v₀, zero_pow (by omega : p ≠ 0)]
  have hv1Eq : simpConductivityNat δ p (v₁ e₀) = 1 := by simp [v₁]
  have hvMidEq : simpConductivityNat δ p (((1 - t) • v₀ + t • v₁) e₀) = δ + (1 - δ) * t ^ p := by
    simp [v₀, v₁]
  set cMid := δ + (1 - δ) * t ^ p
  have hcMidPos : 0 < cMid := by positivity
  rw [reducedCompliance_neg_smul_one p e₀ f (v := v₀) (by rw [hv0Eq]; exact hδ₀.ne'),
    reducedCompliance_neg_smul_one p e₀ f (v := v₁) (by rw [hv1Eq]; exact one_ne_zero),
    reducedCompliance_neg_smul_one p e₀ f (v := (1 - t) • v₀ + t • v₁)
      (by rw [hvMidEq]; exact hcMidPos.ne'),
    hv0Eq, hv1Eq, hvMidEq] at hIneq
  have htPow : t ^ p ≤ (δ / 2) * t := by
    rw [show p = (p - 2) + 2 by omega, pow_add, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul (pow_le_one₀ htPos.le htLtOne.le) (min_le_right _ _)
        htPos.le zero_le_one).trans_eq (one_mul _)) htPos.le
  have hProd : (1 - t * (1 - δ)) * cMid < δ := by
    have h1 : (1 - t * (1 - δ)) * cMid =
        δ + (1 - δ) * (t ^ p - t * δ) - (1 - δ) ^ 2 * t * t ^ p := by dsimp [cMid]; ring
    have h2 : (1 - δ) * (t ^ p - t * δ) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hδ₁) (by nlinarith)
    have h3 : 0 ≤ (1 - δ) ^ 2 * t * t ^ p := by positivity
    linarith
  have hFrac : (1 - t) * (1 / δ) + t * (1 / 1) < 1 / cMid := by
    refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ δ * cMid)
    calc ((1 - t) * (1 / δ) + t * (1 / 1)) * (δ * cMid)
        = (1 - t * (1 - δ)) * cMid := by field_simp [hδ₀.ne']; ring
      _ < δ := hProd
      _ = (1 / cMid) * (δ * cMid) := by field_simp [hcMidPos.ne']
  have hStrict : (1 - t) * (‖f‖ ^ 2 / δ) + t * (‖f‖ ^ 2 / 1) < ‖f‖ ^ 2 / cMid := by
    calc (1 - t) * (‖f‖ ^ 2 / δ) + t * (‖f‖ ^ 2 / 1)
        = ‖f‖ ^ 2 * ((1 - t) * (1 / δ) + t * (1 / 1)) := by ring
      _ < ‖f‖ ^ 2 * (1 / cMid) := mul_lt_mul_of_pos_left hFrac (sq_pos_of_pos (norm_pos_iff.mpr hf))
      _ = ‖f‖ ^ 2 / cMid := by ring
  linarith

/-- Nonconvexity of `reducedCompliance` on `relaxedFeasibleSet vMax` for the genuine `2`-element
`P_1` SIMP elliptic operator `simpEllipticOperator` on `[0, 1]²` (`2 ≤ p`, `0 < δ < 1`,
`1 / 2 ≤ vMax`, `f ≠ 0`). -/
theorem not_convexOn_reducedCompliance_unitSquareTwoTri {δ vMax : ℝ} {p : ℕ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hp : 2 ≤ p) (hvMax : 1 / 2 ≤ vMax)
    {f : EuclideanSpace ℝ (Fin 1)} (hf : f ≠ 0) :
    ¬ ConvexOn ℝ (relaxedFeasibleSet vMax)
      (reducedCompliance
        (simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
          unitSquareSouthEastNode δ p) f) := by
  intro hConv
  have hvMaxCard : (1 : ℝ) ≤ vMax * (Fintype.card (Fin 2) : ℝ) := by simp; linarith
  refine not_convexOn_reducedCompliance_scalarSIMP hδ₀ hδ₁ hp hvMaxCard 0 hf
    ((hConv.smul (c := (1 / 2 : ℝ)) (by norm_num)).congr fun v hv ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [reducedCompliance_simpEllipticOperator_unitSquareTwoTri_eq p f
    (simpConductivityNat_pos hδ₀ hδ₁.le (isRelaxedControl_iff.mp hv.1 0).1 p).ne']; ring

end PlanarFEM
end StateAndFEM

end Papers.arxiv_2509_19888
