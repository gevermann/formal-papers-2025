module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, Walaa Moursi,
   Tyler Weames, Henry Wolkowicz, "A necessary condition for the guarantee of the
   superiorization method", arXiv:2502.03867, https://arxiv.org/abs/2502.03867. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BoundedRegularity
public import PaperLib.Optimization.FirstOrder.PerturbationResilience
public import PaperLib.Optimization.FirstOrder.StringProjection

import PaperLib.Optimization.FirstOrder.StringAveraging

/-!
# Constrained Minimum Sets and Superiorized Algorithmic Trajectories

This module formalizes the core constrained optimization set, normalized negative subgradient
direction, general superiorized feasibility-seeking process, superiorized Dynamic String-Averaging
Projection (DSAP) specialization, and constructive trajectory existence for Kay Barshad,
Yair Censor, Walaa Moursi, Tyler Weames, and Henry Wolkowicz, *A necessary condition for the
guarantee of the superiorization method* (`arXiv:2502.03867v1`):

- **Constrained minimum set** (`constrainedMinSet`): the set
  `C_min = {x ∈ C | ∀ y ∈ C, φ x ≤ φ y}` of constrained minimizers of `φ : X → ℝ` over `C : Set X`,
  its `IsMinOn` equivalence, subset inclusion, constant-value property across minimizers, strict
  objective gap off `C_min`, closedness and convexity inheritance, and exclusion of `0` from
  `Optimization.hilbertSubdiff φ z` whenever a strictly better point exists.
- **Normalized negative subgradient direction** (`subgradDirection`): the unit negative
  subgradient step `-(‖s‖⁻¹ • s)` when `0 ∉ Optimization.hilbertSubdiff φ z` and `0` otherwise,
  with universal norm bound `≤ 1`, exact unit norm for subgradients off global minimizers, and
  the normalized subgradient inner-product inequality.
- **Superiorized process trajectories** (`IsSuperiorizedProcess`): the eight-clause
  specification of the inner-loop subgradient perturbations and outer operator step `A k`, together
  with inner-loop telescoping, cumulative step-norm bounds, strict positivity and strict partial-sum
  bounds for the double step-size series, and reduction to a single outer bounded perturbation
  `(outerStepSize, outerDirection)`.
- **Superiorized DSAP specialization and constructive existence** (`IsSuperiorizedDSAP`,
  `exists_isSuperiorizedProcess`, `exists_isSuperiorizedDSAP`): specialization of
  `IsSuperiorizedProcess` to dynamic string-averaging projection operators
  `Optimization.stringAvgProj`, strong norm convergence to a feasible point in `⋂ i, Cfam i`
  under bounded regularity, and recursive construction of valid superiorized trajectories on
  complete real inner product spaces for any continuous convex objective `φ`.

## Main declarations

- `constrainedMinSet`, `constrainedMinSet_def`, `mem_constrainedMinSet_iff`,
  `constrainedMinSet_eq_setOf_isMinOn`, `constrainedMinSet_subset`,
  `le_of_mem_constrainedMinSet`, `apply_eq_of_mem_constrainedMinSet`,
  `lt_of_mem_constrainedMinSet_of_notMem`, `isClosed_constrainedMinSet`,
  `convex_constrainedMinSet`, `not_zero_mem_hilbertSubdiff_of_lt`.
- `subgradDirection`, `subgradDirection_def`, `subgradDirection_of_zero_mem`,
  `subgradDirection_of_zero_notMem`, `norm_subgradDirection_le_one`,
  `ne_zero_of_mem_hilbertSubdiff_of_zero_notMem`, `norm_subgradDirection_eq_one`,
  `mul_sub_le_inner_subgradDirection`.
- `IsSuperiorizedProcess`, `isSuperiorizedProcess_def`, `isSuperiorizedProcess_iff`,
  `IsSuperiorizedProcess.yInner_eq_add_sum`, `IsSuperiorizedProcess.norm_sum_step_le`,
  `IsSuperiorizedProcess.norm_yInner_sub_le`, `IsSuperiorizedProcess.sum_beta_pos`,
  `IsSuperiorizedProcess.sum_beta_lt_tsum`, `IsSuperiorizedProcess.sum_range_sum_beta_le_tsum`,
  `IsSuperiorizedProcess.sum_range_sum_beta_lt_tsum`, `IsSuperiorizedProcess.tsum_sum_beta_pos`,
  `outerStepSize`, `outerDirection`, `IsSuperiorizedProcess.isBoundedPerturbation_outer`,
  `IsSuperiorizedProcess.yInner_Nseq_eq_outer`, `IsSuperiorizedProcess.outer_succ_eq`.
- `IsSuperiorizedDSAP`, `isSuperiorizedDSAP_def`, `isSuperiorizedDSAP_iff`,
  `IsSuperiorizedDSAP.exists_mem_iInter_and_tendsto`, `exists_isSuperiorizedProcess`,
  `exists_isSuperiorizedDSAP`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.03867v1`):

- Subsection 3.1 (Algorithm 3.2, Eqs. (3.1)–(3.2)):
  `subgradDirection`, `IsSuperiorizedProcess`, `outerStepSize`, `outerDirection`,
  `exists_isSuperiorizedProcess`.
- Subsection 3.2 (Algorithm 3.3, Theorem 3.6):
  `constrainedMinSet`, `IsSuperiorizedDSAP`,
  `IsSuperiorizedDSAP.exists_mem_iInter_and_tendsto`, `exists_isSuperiorizedDSAP`.
-/

@[expose] public section

open Bornology Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2502_03867

open Optimization

/-! ### Constrained Minimum Set $C_{\min}$ -/

section ConstrainedMinSet

variable {X : Type*}

/-- The constrained minimum set `{x ∈ C | ∀ y ∈ C, φ x ≤ φ y}` of a real-valued objective
`φ : X → ℝ` over a constraint set `C : Set X`. -/
def constrainedMinSet (C : Set X) (φ : X → ℝ) : Set X :=
  {x ∈ C | ∀ y ∈ C, φ x ≤ φ y}

/-- Definitional equality for `constrainedMinSet`. -/
theorem constrainedMinSet_def (C : Set X) (φ : X → ℝ) :
    constrainedMinSet C φ = {x ∈ C | ∀ y ∈ C, φ x ≤ φ y} :=
  rfl

/-- Membership characterization for `constrainedMinSet`. -/
@[simp, grind =]
theorem mem_constrainedMinSet_iff {C : Set X} {φ : X → ℝ} {x : X} :
    x ∈ constrainedMinSet C φ ↔ x ∈ C ∧ ∀ y ∈ C, φ x ≤ φ y :=
  Iff.rfl

/-- Reformulation of `constrainedMinSet` via `IsMinOn`. -/
theorem constrainedMinSet_eq_setOf_isMinOn (C : Set X) (φ : X → ℝ) :
    constrainedMinSet C φ = {x ∈ C | IsMinOn φ C x} := by
  ext x
  simp [isMinOn_iff]

/-- Every constrained minimizer belongs to the constraint set `C`. -/
theorem constrainedMinSet_subset (C : Set X) (φ : X → ℝ) :
    constrainedMinSet C φ ⊆ C :=
  fun _ hx ↦ hx.1

/-- Any constrained minimizer `x ∈ constrainedMinSet C φ` has objective value at most `φ y` for
every feasible `y ∈ C`. -/
theorem le_of_mem_constrainedMinSet {C : Set X} {φ : X → ℝ} {x y : X}
    (hx : x ∈ constrainedMinSet C φ) (hy : y ∈ C) :
    φ x ≤ φ y :=
  hx.2 y hy

/-- Any two points in `constrainedMinSet C φ` attain the same objective value. -/
theorem apply_eq_of_mem_constrainedMinSet {C : Set X} {φ : X → ℝ} {x y : X}
    (hx : x ∈ constrainedMinSet C φ) (hy : y ∈ constrainedMinSet C φ) :
    φ x = φ y :=
  le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- Any constrained minimizer `x₀ ∈ constrainedMinSet C φ` has strictly smaller objective value
than any feasible point `y ∈ C` outside `constrainedMinSet C φ`. -/
theorem lt_of_mem_constrainedMinSet_of_notMem {C : Set X} {φ : X → ℝ} {x₀ y : X}
    (hx₀ : x₀ ∈ constrainedMinSet C φ) (hy : y ∈ C) (hy_not : y ∉ constrainedMinSet C φ) :
    φ x₀ < φ y := by
  by_contra hle
  push Not at hle
  exact hy_not ⟨hy, fun w hw ↦ hle.trans (hx₀.2 w hw)⟩

/-- When `C` is closed and `φ` is continuous on `X`, `constrainedMinSet C φ` is closed. -/
theorem isClosed_constrainedMinSet [TopologicalSpace X] {C : Set X} {φ : X → ℝ}
    (hC : IsClosed C) (hφ : Continuous φ) :
    IsClosed (constrainedMinSet C φ) := by
  have heq : constrainedMinSet C φ = C ∩ ⋂ y ∈ C, {x : X | φ x ≤ φ y} := by
    ext x
    simp
  rw [heq]
  exact hC.inter (isClosed_biInter fun _ _ ↦ isClosed_le hφ continuous_const)

/-- When `φ` is convex on `C`, the constrained minimum set `constrainedMinSet C φ` is convex. -/
theorem convex_constrainedMinSet [AddCommMonoid X] [Module ℝ X] {C : Set X} {φ : X → ℝ}
    (hφ : ConvexOn ℝ C φ) :
    Convex ℝ (constrainedMinSet C φ) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨hφ.1 hx₁.1 hx₂.1 ha hb hab, fun y hy ↦ ?_⟩
  calc φ (a • x₁ + b • x₂)
      ≤ a • φ x₁ + b • φ x₂ := hφ.2 hx₁.1 hx₂.1 ha hb hab
    _ ≤ a • φ y + b • φ y :=
        add_le_add (smul_le_smul_of_nonneg_left (hx₁.2 y hy) ha)
          (smul_le_smul_of_nonneg_left (hx₂.2 y hy) hb)
    _ = (a + b) • φ y := (add_smul a b (φ y)).symm
    _ = φ y := by rw [hab, one_smul]

end ConstrainedMinSet

/-- If `φ x₀ < φ z` for some `x₀ : X`, then `z` is not a global minimizer of `φ`, so
`0 ∉ hilbertSubdiff φ z`. -/
theorem not_zero_mem_hilbertSubdiff_of_lt {X : Type*} [SeminormedAddCommGroup X]
    [InnerProductSpace ℝ X] {φ : X → ℝ} {x₀ z : X} (hlt : φ x₀ < φ z) :
    (0 : X) ∉ hilbertSubdiff φ z := by
  rw [zero_mem_hilbertSubdiff_iff]
  intro hmin
  exact lt_irrefl _ (hlt.trans_le (hmin x₀))

/-! ### Normalized Negative Subgradient Direction -/

section SubgradDirection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The normalized negative subgradient direction associated with `φ : X → ℝ` at point `z : X` and
vector `s : X`: equal to `0` if `0 ∈ hilbertSubdiff φ z`, and `-((‖s‖)⁻¹ • s)` otherwise. -/
noncomputable def subgradDirection (φ : X → ℝ) (z s : X) : X := by
  classical
  exact if (0 : X) ∈ hilbertSubdiff φ z then 0 else -((‖s‖)⁻¹ • s)

/-- Definitional equality for `subgradDirection`. -/
theorem subgradDirection_def (φ : X → ℝ) (z s : X) :
    subgradDirection φ z s =
      by classical exact if (0 : X) ∈ hilbertSubdiff φ z then 0 else -((‖s‖)⁻¹ • s) :=
  rfl

/-- When `0 ∈ hilbertSubdiff φ z`, `subgradDirection φ z s` vanishes. -/
@[grind =]
theorem subgradDirection_of_zero_mem {φ : X → ℝ} {z : X} (h : (0 : X) ∈ hilbertSubdiff φ z)
    (s : X) :
    subgradDirection φ z s = 0 := by
  classical
  simp [subgradDirection_def, h]

/-- When `0 ∉ hilbertSubdiff φ z`, `subgradDirection φ z s` equals `-((‖s‖)⁻¹ • s)`. -/
@[grind =]
theorem subgradDirection_of_zero_notMem {φ : X → ℝ} {z : X} (h : (0 : X) ∉ hilbertSubdiff φ z)
    (s : X) :
    subgradDirection φ z s = -((‖s‖)⁻¹ • s) := by
  classical
  simp [subgradDirection_def, h]

/-- Universal unit-ball bound `‖subgradDirection φ z s‖ ≤ 1` for all `φ`, `z`, and `s`. -/
theorem norm_subgradDirection_le_one (φ : X → ℝ) (z s : X) :
    ‖subgradDirection φ z s‖ ≤ 1 := by
  by_cases h0 : (0 : X) ∈ hilbertSubdiff φ z
  · rw [subgradDirection_of_zero_mem h0]
    simp
  · rw [subgradDirection_of_zero_notMem h0, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm]
    by_cases hs : ‖s‖ = 0
    · rw [hs, inv_zero, zero_mul]
      exact zero_le_one
    · rw [inv_mul_cancel₀ hs]

/-- Any subgradient `s ∈ hilbertSubdiff φ z` at a point `z` with `0 ∉ hilbertSubdiff φ z` is
nonzero. -/
theorem ne_zero_of_mem_hilbertSubdiff_of_zero_notMem {φ : X → ℝ} {z s : X}
    (hs : s ∈ hilbertSubdiff φ z) (h0 : (0 : X) ∉ hilbertSubdiff φ z) :
    s ≠ 0 := by
  rintro rfl
  exact h0 hs

/-- When `s ∈ hilbertSubdiff φ z` and `0 ∉ hilbertSubdiff φ z`, `subgradDirection φ z s` has exact
unit norm `1`. -/
theorem norm_subgradDirection_eq_one {φ : X → ℝ} {z s : X}
    (hs : s ∈ hilbertSubdiff φ z) (h0 : (0 : X) ∉ hilbertSubdiff φ z) :
    ‖subgradDirection φ z s‖ = 1 := by
  have hs_ne : s ≠ 0 := ne_zero_of_mem_hilbertSubdiff_of_zero_notMem hs h0
  rw [subgradDirection_of_zero_notMem h0, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs_ne)]

/-- Normalized subgradient inequality: when `s ∈ hilbertSubdiff φ z` and
`0 ∉ hilbertSubdiff φ z`, `‖s‖⁻¹ * (φ z - φ x) ≤ ⟪subgradDirection φ z s, x - z⟫_ℝ` for all
`x : X`. -/
theorem mul_sub_le_inner_subgradDirection {φ : X → ℝ} {z s : X}
    (hs : s ∈ hilbertSubdiff φ z) (h0 : (0 : X) ∉ hilbertSubdiff φ z) (x : X) :
    ‖s‖⁻¹ * (φ z - φ x) ≤ ⟪subgradDirection φ z s, x - z⟫_ℝ := by
  have hs_le : φ z + ⟪s, x - z⟫_ℝ ≤ φ x := mem_hilbertSubdiff_iff.mp hs x
  rw [subgradDirection_of_zero_notMem h0, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  have hinv_nn : 0 ≤ ‖s‖⁻¹ := inv_nonneg.mpr (norm_nonneg s)
  have hdiff : φ z - φ x ≤ -⟪s, x - z⟫_ℝ := by linarith
  calc ‖s‖⁻¹ * (φ z - φ x)
      ≤ ‖s‖⁻¹ * (-⟪s, x - z⟫_ℝ) := mul_le_mul_of_nonneg_left hdiff hinv_nn
    _ = -(‖s‖⁻¹ * ⟪s, x - z⟫_ℝ) := mul_neg _ _

end SubgradDirection

/-! ### Superiorized Process Trajectory and Outer Perturbation Representation -/

/-- Effective outer perturbation step size `∑ n ∈ Finset.range (Nseq k), β k n` aggregating the
inner-loop step sizes at outer iteration `k`. -/
def outerStepSize (Nseq : ℕ → ℕ) (β : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (Nseq k), β k n

/-- Definitional equality for `outerStepSize`. -/
theorem outerStepSize_def (Nseq : ℕ → ℕ) (β : ℕ → ℕ → ℝ) :
    outerStepSize Nseq β = fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n :=
  rfl

/-- Pointwise evaluation of `outerStepSize`. -/
@[simp, grind =]
theorem outerStepSize_apply (Nseq : ℕ → ℕ) (β : ℕ → ℕ → ℝ) (k : ℕ) :
    outerStepSize Nseq β k = ∑ n ∈ Finset.range (Nseq k), β k n :=
  rfl

/-- Effective outer perturbation direction
`(outerStepSize Nseq β k)⁻¹ • ∑ n ∈ Finset.range (Nseq k), β k n • v k n` aggregating the
inner-loop perturbation vectors at outer iteration `k`. -/
noncomputable def outerDirection {X : Type*} [AddCommMonoid X] [Module ℝ X] (Nseq : ℕ → ℕ)
    (β : ℕ → ℕ → ℝ) (v : ℕ → ℕ → X) (k : ℕ) : X :=
  (outerStepSize Nseq β k)⁻¹ • ∑ n ∈ Finset.range (Nseq k), β k n • v k n

/-- Definitional equality for `outerDirection`. -/
theorem outerDirection_def {X : Type*} [AddCommMonoid X] [Module ℝ X] (Nseq : ℕ → ℕ)
    (β : ℕ → ℕ → ℝ) (v : ℕ → ℕ → X) :
    outerDirection Nseq β v =
      fun k ↦ (outerStepSize Nseq β k)⁻¹ • ∑ n ∈ Finset.range (Nseq k), β k n • v k n :=
  rfl

/-- Pointwise evaluation of `outerDirection`. -/
@[simp, grind =]
theorem outerDirection_apply {X : Type*} [AddCommMonoid X] [Module ℝ X] (Nseq : ℕ → ℕ)
    (β : ℕ → ℕ → ℝ) (v : ℕ → ℕ → X) (k : ℕ) :
    outerDirection Nseq β v k =
      (outerStepSize Nseq β k)⁻¹ • ∑ n ∈ Finset.range (Nseq k), β k n • v k n :=
  rfl

section SuperiorizedProcess

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Predicate characterizing a trajectory `(yInner, s, v, y)` of the superiorized version of a
step-dependent algorithmic operator `A : ℕ → X → X` with objective `φ : X → ℝ`, inner-loop upper
bound `N : ℕ`, inner-loop lengths `Nseq : ℕ → ℕ`, and step sizes `β : ℕ → ℕ → ℝ`. -/
def IsSuperiorizedProcess (φ : X → ℝ) (A : ℕ → X → X) (N : ℕ) (Nseq : ℕ → ℕ)
    (β : ℕ → ℕ → ℝ) (yInner s v : ℕ → ℕ → X) (y : ℕ → X) : Prop :=
  (∀ k, 1 ≤ Nseq k ∧ Nseq k ≤ N) ∧
    (∀ k, ∀ n < Nseq k, 0 < β k n ∧ β k n ≤ 1) ∧
    Summable (fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n) ∧
    (∀ k, yInner k 0 = y k) ∧
    (∀ k, ∀ n < Nseq k, s k n ∈ hilbertSubdiff φ (yInner k n)) ∧
    (∀ k, ∀ n < Nseq k, v k n = subgradDirection φ (yInner k n) (s k n)) ∧
    (∀ k, ∀ n < Nseq k, yInner k (n + 1) = yInner k n + β k n • v k n) ∧
    (∀ k, y (k + 1) = A k (yInner k (Nseq k)))

/-- Definitional equality for `IsSuperiorizedProcess`. -/
theorem isSuperiorizedProcess_def (φ : X → ℝ) (A : ℕ → X → X) (N : ℕ) (Nseq : ℕ → ℕ)
    (β : ℕ → ℕ → ℝ) (yInner s v : ℕ → ℕ → X) (y : ℕ → X) :
    IsSuperiorizedProcess φ A N Nseq β yInner s v y =
      ((∀ k, 1 ≤ Nseq k ∧ Nseq k ≤ N) ∧
        (∀ k, ∀ n < Nseq k, 0 < β k n ∧ β k n ≤ 1) ∧
        Summable (fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n) ∧
        (∀ k, yInner k 0 = y k) ∧
        (∀ k, ∀ n < Nseq k, s k n ∈ hilbertSubdiff φ (yInner k n)) ∧
        (∀ k, ∀ n < Nseq k, v k n = subgradDirection φ (yInner k n) (s k n)) ∧
        (∀ k, ∀ n < Nseq k, yInner k (n + 1) = yInner k n + β k n • v k n) ∧
        (∀ k, y (k + 1) = A k (yInner k (Nseq k)))) :=
  rfl

/-- Eight-clause characterization of `IsSuperiorizedProcess`. -/
@[simp, grind =]
theorem isSuperiorizedProcess_iff {φ : X → ℝ} {A : ℕ → X → X} {N : ℕ} {Nseq : ℕ → ℕ}
    {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X} :
    IsSuperiorizedProcess φ A N Nseq β yInner s v y ↔
      (∀ k, 1 ≤ Nseq k ∧ Nseq k ≤ N) ∧
        (∀ k, ∀ n < Nseq k, 0 < β k n ∧ β k n ≤ 1) ∧
        Summable (fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n) ∧
        (∀ k, yInner k 0 = y k) ∧
        (∀ k, ∀ n < Nseq k, s k n ∈ hilbertSubdiff φ (yInner k n)) ∧
        (∀ k, ∀ n < Nseq k, v k n = subgradDirection φ (yInner k n) (s k n)) ∧
        (∀ k, ∀ n < Nseq k, yInner k (n + 1) = yInner k n + β k n • v k n) ∧
        (∀ k, y (k + 1) = A k (yInner k (Nseq k))) :=
  Iff.rfl

section ProcessProjections

variable {φ : X → ℝ} {A : ℕ → X → X} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ}
  {yInner s v : ℕ → ℕ → X} {y : ℕ → X}

/-- Lower bound `1 ≤ Nseq k` on the inner-loop count at outer step `k`. -/
theorem IsSuperiorizedProcess.one_le_Nseq
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    1 ≤ Nseq k :=
  (h.1 k).1

/-- Strict positivity `0 < Nseq k` of the inner-loop count at outer step `k`. -/
theorem IsSuperiorizedProcess.Nseq_pos
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    0 < Nseq k :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (h.one_le_Nseq k)

/-- Upper bound `Nseq k ≤ N` on the inner-loop count at outer step `k`. -/
theorem IsSuperiorizedProcess.Nseq_le
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    Nseq k ≤ N :=
  (h.1 k).2

/-- Global inner-loop bound `1 ≤ N` forced by `1 ≤ Nseq 0 ≤ N`. -/
theorem IsSuperiorizedProcess.one_le_N
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) :
    1 ≤ N :=
  (h.one_le_Nseq 0).trans (h.Nseq_le 0)

/-- Strict positivity `0 < β k n` for active inner-loop indices `n < Nseq k`. -/
theorem IsSuperiorizedProcess.beta_pos
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {k n : ℕ} (hn : n < Nseq k) :
    0 < β k n :=
  (h.2.1 k n hn).1

/-- Unit upper bound `β k n ≤ 1` for active inner-loop indices `n < Nseq k`. -/
theorem IsSuperiorizedProcess.beta_le_one
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {k n : ℕ} (hn : n < Nseq k) :
    β k n ≤ 1 :=
  (h.2.1 k n hn).2

/-- Nonnegativity `0 ≤ β k n` for active inner-loop indices `n < Nseq k`. -/
theorem IsSuperiorizedProcess.beta_nonneg
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {k n : ℕ} (hn : n < Nseq k) :
    0 ≤ β k n :=
  (h.beta_pos hn).le

/-- Summability of the outer step-size sums `∑ n ∈ Finset.range (Nseq k), β k n`. -/
theorem IsSuperiorizedProcess.summable_sum_beta
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) :
    Summable (fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n) :=
  h.2.2.1

/-- Inner-loop initialization `yInner k 0 = y k` at outer step `k`. -/
theorem IsSuperiorizedProcess.yInner_zero
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    yInner k 0 = y k :=
  h.2.2.2.1 k

/-- Subdifferential membership `s k n ∈ hilbertSubdiff φ (yInner k n)` for `n < Nseq k`. -/
theorem IsSuperiorizedProcess.subgrad_mem
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {k n : ℕ} (hn : n < Nseq k) :
    s k n ∈ hilbertSubdiff φ (yInner k n) :=
  h.2.2.2.2.1 k n hn

/-- Normalized negative subgradient direction rule `v k n = subgradDirection φ (yInner k n) (s k n)`
for `n < Nseq k`. -/
theorem IsSuperiorizedProcess.dir_eq
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {k n : ℕ} (hn : n < Nseq k) :
    v k n = subgradDirection φ (yInner k n) (s k n) :=
  h.2.2.2.2.2.1 k n hn

/-- Unit norm bound `‖v k n‖ ≤ 1` on every active inner-loop direction `n < Nseq k`. -/
theorem IsSuperiorizedProcess.norm_dir_le_one
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {k n : ℕ} (hn : n < Nseq k) :
    ‖v k n‖ ≤ 1 := by
  rw [h.dir_eq hn]
  exact norm_subgradDirection_le_one φ (yInner k n) (s k n)

/-- Inner-loop update `yInner k (n + 1) = yInner k n + β k n • v k n` for `n < Nseq k`. -/
theorem IsSuperiorizedProcess.yInner_succ
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {k n : ℕ} (hn : n < Nseq k) :
    yInner k (n + 1) = yInner k n + β k n • v k n :=
  h.2.2.2.2.2.2.1 k n hn

/-- Outer algorithmic operator update `y (k + 1) = A k (yInner k (Nseq k))`. -/
theorem IsSuperiorizedProcess.outer_succ
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    y (k + 1) = A k (yInner k (Nseq k)) :=
  h.2.2.2.2.2.2.2 k

/-- Telescoped inner-loop representation: for every `n ≤ Nseq k`,
`yInner k n = y k + ∑ j ∈ Finset.range n, β k j • v k j`. -/
theorem IsSuperiorizedProcess.yInner_eq_add_sum
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {k n : ℕ} (hn : n ≤ Nseq k) :
    yInner k n = y k + ∑ j ∈ Finset.range n, β k j • v k j := by
  induction n with
  | zero => simp [h.yInner_zero k]
  | succ n ih =>
    have hn_lt : n < Nseq k := Nat.lt_of_succ_le hn
    rw [h.yInner_succ hn_lt, ih hn_lt.le, Finset.sum_range_succ, add_assoc]

/-- Norm bound on the cumulative inner-loop perturbation sum: for `n ≤ Nseq k`,
`‖∑ j ∈ Finset.range n, β k j • v k j‖ ≤ ∑ j ∈ Finset.range n, β k j`. -/
theorem IsSuperiorizedProcess.norm_sum_step_le
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {k n : ℕ} (hn : n ≤ Nseq k) :
    ‖∑ j ∈ Finset.range n, β k j • v k j‖ ≤ ∑ j ∈ Finset.range n, β k j := by
  calc ‖∑ j ∈ Finset.range n, β k j • v k j‖
      ≤ ∑ j ∈ Finset.range n, ‖β k j • v k j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, β k j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < Nseq k := (Finset.mem_range.mp hj).trans_le hn
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.beta_nonneg hj_lt)]
        exact mul_le_of_le_one_right (h.beta_nonneg hj_lt) (h.norm_dir_le_one hj_lt)

/-- Distance bound from the outer iterate `y k` to any inner iterate `yInner k n` (`n ≤ Nseq k`):
`‖yInner k n - y k‖ ≤ ∑ j ∈ Finset.range n, β k j`. -/
theorem IsSuperiorizedProcess.norm_yInner_sub_le
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {k n : ℕ} (hn : n ≤ Nseq k) :
    ‖yInner k n - y k‖ ≤ ∑ j ∈ Finset.range n, β k j := by
  rw [h.yInner_eq_add_sum hn, add_sub_cancel_left]
  exact h.norm_sum_step_le hn

/-- Strict positivity of the inner step-size sum `∑ n ∈ Finset.range (Nseq k), β k n` at every
outer step `k`. -/
theorem IsSuperiorizedProcess.sum_beta_pos
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    0 < ∑ n ∈ Finset.range (Nseq k), β k n := by
  have h0_lt : 0 < Nseq k := h.Nseq_pos k
  have h0_mem : 0 ∈ Finset.range (Nseq k) := Finset.mem_range.mpr h0_lt
  exact lt_of_lt_of_le (h.beta_pos h0_lt)
    (Finset.single_le_sum (fun n hn ↦ h.beta_nonneg (Finset.mem_range.mp hn)) h0_mem)

/-- Nonnegativity of the inner step-size sum `∑ n ∈ Finset.range (Nseq k), β k n` at every outer
step `k`. -/
theorem IsSuperiorizedProcess.sum_beta_nonneg
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    0 ≤ ∑ n ∈ Finset.range (Nseq k), β k n :=
  (h.sum_beta_pos k).le

/-- Every single outer step-size sum `∑ n ∈ Finset.range (Nseq k), β k n` is strictly smaller than
the full double series `∑' m, ∑ n ∈ Finset.range (Nseq m), β m n` (in particular for `k = 0`). -/
theorem IsSuperiorizedProcess.sum_beta_lt_tsum
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    ∑ n ∈ Finset.range (Nseq k), β k n < ∑' m, ∑ n ∈ Finset.range (Nseq m), β m n := by
  set f : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.range (Nseq m), β m n
  have hpair : ∑ m ∈ ({k, k + 1} : Finset ℕ), f m ≤ ∑' m, f m :=
    h.summable_sum_beta.sum_le_tsum ({k, k + 1} : Finset ℕ) fun m _ ↦ h.sum_beta_nonneg m
  rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self k))] at hpair
  linarith [h.sum_beta_pos (k + 1)]

/-- Every finite prefix `∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n` is bounded
above by the total step-size series `∑' l, ∑ n ∈ Finset.range (Nseq l), β l n`. -/
theorem IsSuperiorizedProcess.sum_range_sum_beta_le_tsum
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    ∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n ≤
      ∑' l, ∑ n ∈ Finset.range (Nseq l), β l n :=
  h.summable_sum_beta.sum_le_tsum (Finset.range k) fun l _ ↦ h.sum_beta_nonneg l

/-- Every finite prefix `∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n` is strictly
smaller than the total step-size series `∑' l, ∑ n ∈ Finset.range (Nseq l), β l n`. -/
theorem IsSuperiorizedProcess.sum_range_sum_beta_lt_tsum
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    ∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n <
      ∑' l, ∑ n ∈ Finset.range (Nseq l), β l n := by
  have hle := h.sum_range_sum_beta_le_tsum (k + 1)
  rw [Finset.sum_range_succ] at hle
  linarith [h.sum_beta_pos k]

/-- Strict positivity of the total step-size series `∑' k, ∑ n ∈ Finset.range (Nseq k), β k n`. -/
theorem IsSuperiorizedProcess.tsum_sum_beta_pos
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) :
    0 < ∑' k, ∑ n ∈ Finset.range (Nseq k), β k n :=
  (h.sum_beta_pos 0).trans (h.sum_beta_lt_tsum 0)

/-- Strict positivity of `outerStepSize Nseq β k` along any `IsSuperiorizedProcess`. -/
theorem IsSuperiorizedProcess.outerStepSize_pos
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    0 < outerStepSize Nseq β k :=
  h.sum_beta_pos k

/-- Universal unit-ball bound `‖outerDirection Nseq β v k‖ ≤ 1` along any
`IsSuperiorizedProcess`. -/
theorem IsSuperiorizedProcess.norm_outerDirection_le_one
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    ‖outerDirection Nseq β v k‖ ≤ 1 := by
  have hpos : 0 < outerStepSize Nseq β k := h.outerStepSize_pos k
  rw [outerDirection_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  calc (outerStepSize Nseq β k)⁻¹ * ‖∑ n ∈ Finset.range (Nseq k), β k n • v k n‖
      ≤ (outerStepSize Nseq β k)⁻¹ * outerStepSize Nseq β k :=
        mul_le_mul_of_nonneg_left (h.norm_sum_step_le le_rfl) (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- The aggregated outer step-size and direction pair
`(outerStepSize Nseq β, outerDirection Nseq β v)` forms a bounded perturbation
(`Optimization.IsBoundedPerturbation`). -/
theorem IsSuperiorizedProcess.isBoundedPerturbation_outer
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) :
    IsBoundedPerturbation (outerStepSize Nseq β) (outerDirection Nseq β v) := by
  refine ⟨fun k ↦ (h.outerStepSize_pos k).le, h.summable_sum_beta, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  exact ⟨1, by rintro _ ⟨k, rfl⟩; exact h.norm_outerDirection_le_one k⟩

/-- At the end of the `k`-th inner loop, `yInner k (Nseq k)` coincides with the single perturbed
point `y k + outerStepSize Nseq β k • outerDirection Nseq β v k`. -/
theorem IsSuperiorizedProcess.yInner_Nseq_eq_outer
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    yInner k (Nseq k) = y k + outerStepSize Nseq β k • outerDirection Nseq β v k := by
  rw [h.yInner_eq_add_sum le_rfl, outerDirection_apply, smul_smul,
    mul_inv_cancel₀ (h.outerStepSize_pos k).ne', one_smul]

/-- Single-step outer perturbed representation of `IsSuperiorizedProcess`:
`y (k + 1) = A k (y k + outerStepSize Nseq β k • outerDirection Nseq β v k)`. -/
theorem IsSuperiorizedProcess.outer_succ_eq
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (k : ℕ) :
    y (k + 1) = A k (y k + outerStepSize Nseq β k • outerDirection Nseq β v k) := by
  rw [h.outer_succ k, h.yInner_Nseq_eq_outer k]

end ProcessProjections

/-! ### Superiorized DSAP Specialization and Constructive Trajectory Existence -/

/-- Predicate characterizing a trajectory `(yInner, s, v, y)` of the superiorized Dynamic
String-Averaging Projection (DSAP) method over constraint sets `Cfam : ι → Set X` with dynamic
strings `Ω : ℕ → Finset (List ι)` and weights `w : ℕ → List ι → ℝ`. -/
def IsSuperiorizedDSAP {ι : Type*} (φ : X → ℝ) (Cfam : ι → Set X)
    (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ) (N : ℕ) (Nseq : ℕ → ℕ)
    (β : ℕ → ℕ → ℝ) (yInner s v : ℕ → ℕ → X) (y : ℕ → X) : Prop :=
  IsSuperiorizedProcess φ (fun k ↦ stringAvgProj Cfam (Ω k) (w k)) N Nseq β yInner s v y

/-- Definitional equality for `IsSuperiorizedDSAP`. -/
theorem isSuperiorizedDSAP_def {ι : Type*} (φ : X → ℝ) (Cfam : ι → Set X)
    (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ) (N : ℕ) (Nseq : ℕ → ℕ)
    (β : ℕ → ℕ → ℝ) (yInner s v : ℕ → ℕ → X) (y : ℕ → X) :
    IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y =
      IsSuperiorizedProcess φ (fun k ↦ stringAvgProj Cfam (Ω k) (w k)) N Nseq β yInner s v y :=
  rfl

/-- Characterization of `IsSuperiorizedDSAP` via
`IsSuperiorizedProcess`. -/
@[simp, grind =]
theorem isSuperiorizedDSAP_iff {ι : Type*} {φ : X → ℝ} {Cfam : ι → Set X}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ} {N : ℕ} {Nseq : ℕ → ℕ}
    {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X} :
    IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y ↔
      IsSuperiorizedProcess φ (fun k ↦ stringAvgProj Cfam (Ω k) (w k)) N Nseq β yInner s v y :=
  Iff.rfl

/-- View a superiorized DSAP trajectory as a general `IsSuperiorizedProcess`. -/
theorem IsSuperiorizedDSAP.isSuperiorizedProcess {ι : Type*} {φ : X → ℝ} {Cfam : ι → Set X}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ} {N : ℕ} {Nseq : ℕ → ℕ}
    {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (h : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y) :
    IsSuperiorizedProcess φ (fun k ↦ stringAvgProj Cfam (Ω k) (w k)) N Nseq β yInner s v y :=
  h

/-- Outer string-averaging projection step
`y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (yInner k (Nseq k))` for a superiorized DSAP
trajectory. -/
theorem IsSuperiorizedDSAP.outer_succ {ι : Type*} {φ : X → ℝ} {Cfam : ι → Set X}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ} {N : ℕ} {Nseq : ℕ → ℕ}
    {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (h : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y) (k : ℕ) :
    y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (yInner k (Nseq k)) :=
  h.isSuperiorizedProcess.outer_succ k

/-- Strong norm convergence of any superiorized DSAP trajectory to a feasible point
`yStar ∈ ⋂ i, Cfam i` on a complete real inner product space under bounded regularity and uniform
string-weight bounds. -/
theorem IsSuperiorizedDSAP.exists_mem_iInter_and_tendsto [CompleteSpace X]
    {ι : Type*} [Finite ι] [Nonempty ι] {φ : X → ℝ} {Cfam : ι → Set X}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ} {N : ℕ} {Nseq : ℕ → ℕ}
    {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (h : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) :=
  dsap_perturbed_tendsto hC_ne hC_closed hC_conv hInter hReg hΔ hMstar
    h.isSuperiorizedProcess.isBoundedPerturbation_outer
    h.isSuperiorizedProcess.outer_succ_eq

/-- Constructive existence of a valid `IsSuperiorizedProcess` trajectory from any initial point
`y₀ : X` on a complete real inner product space whenever `φ : X → ℝ` is convex and continuous and
the inner-loop counts `Nseq` and step sizes `β` satisfy the standing bounds and summability
condition. -/
theorem exists_isSuperiorizedProcess [CompleteSpace X] {φ : X → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ) (A : ℕ → X → X)
    {N : ℕ} {Nseq : ℕ → ℕ} (hN : ∀ k, 1 ≤ Nseq k ∧ Nseq k ≤ N)
    {β : ℕ → ℕ → ℝ} (hβ : ∀ k, ∀ n < Nseq k, 0 < β k n ∧ β k n ≤ 1)
    (hsum : Summable (fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n)) (y₀ : X) :
    ∃ yInner s v y, y 0 = y₀ ∧ IsSuperiorizedProcess φ A N Nseq β yInner s v y := by
  let sChoice : X → X :=
    fun z ↦ (nonempty_hilbertSubdiff_of_convexOn_continuous hφ_conv hφ_cont z).some
  let vChoice : X → X := fun z ↦ subgradDirection φ z (sChoice z)
  let innerLoop : ℕ → X → ℕ → X := fun k yk n ↦
    Nat.recOn n yk (fun m z ↦ z + β k m • vChoice z)
  let y : ℕ → X := fun k ↦
    Nat.recOn k y₀ (fun m ym ↦ A m (innerLoop m ym (Nseq m)))
  let yInner : ℕ → ℕ → X := fun k n ↦ innerLoop k (y k) n
  let s : ℕ → ℕ → X := fun k n ↦ sChoice (yInner k n)
  let v : ℕ → ℕ → X := fun k n ↦ vChoice (yInner k n)
  refine ⟨yInner, s, v, y, rfl, hN, hβ, hsum, fun _ ↦ rfl, ?_, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  intro k n _
  exact (nonempty_hilbertSubdiff_of_convexOn_continuous hφ_conv hφ_cont (yInner k n)).some_mem

/-- Constructive existence of a valid `IsSuperiorizedDSAP` trajectory from any initial point
`y₀ : X` on a complete real inner product space whenever `φ : X → ℝ` is convex and continuous and
the inner-loop counts `Nseq` and step sizes `β` satisfy the standing bounds and summability
condition. -/
theorem exists_isSuperiorizedDSAP [CompleteSpace X] {ι : Type*} {φ : X → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ) (Cfam : ι → Set X)
    (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ)
    {N : ℕ} {Nseq : ℕ → ℕ} (hN : ∀ k, 1 ≤ Nseq k ∧ Nseq k ≤ N)
    {β : ℕ → ℕ → ℝ} (hβ : ∀ k, ∀ n < Nseq k, 0 < β k n ∧ β k n ≤ 1)
    (hsum : Summable (fun k ↦ ∑ n ∈ Finset.range (Nseq k), β k n)) (y₀ : X) :
    ∃ yInner s v y, y 0 = y₀ ∧ IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y :=
  exists_isSuperiorizedProcess hφ_conv hφ_cont (fun k ↦ stringAvgProj Cfam (Ω k) (w k))
    hN hβ hsum y₀

end SuperiorizedProcess

end Papers.arxiv_2502_03867
