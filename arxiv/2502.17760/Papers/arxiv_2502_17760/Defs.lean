module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen, "Probabilistic Dual Frames
   and Minimization of Dual Frame Potentials", arXiv:2502.17760,
   https://arxiv.org/abs/2502.17760, DOI: https://doi.org/10.1007/s00041-025-10227-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.ProbabilisticFrame
public import TauCeti.Analysis.InnerProductSpace.Frame
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Probabilistic Dual Frames and Dual Frame Potentials

This module establishes the core definitions and foundational API for Dongwei Chen,
*Probabilistic Dual Frames and Minimization of Dual Frame Potentials* (`arXiv:2502.17760`),
built directly on the canonical shared carriers `MeasureTheory.HasProbFrameBounds`,
`MeasureTheory.IsProbFrame`, `MeasureTheory.IsTightProbFrame`, `MeasureTheory.probFrameOp`,
`TauCeti.IsCoupling`, `TauCeti.HasFiniteMoment`, `TauCeti.graphPlan`, `TauCeti.wassersteinEDist`,
and `TauCeti.frameOperator`.

## Main declarations

- `secondMoment`, `IsBesselProbMeasure`, `IsOptimalProbFrameBounds`, `IsContinuousFrame`.
- `crossRankOneOp`, `crossFrameOp`, `IsProbDualFrameWrt`, `IsProbDualFrame`.
- `canonicalDualOp`, `canonicalDualProbFrame`, `IsPushforwardProbDualFrame`.
- `probDualFramePotential`, `probDualFramePotentialENN`.
- `IsFiniteFrame`, `IsFiniteDualFrame`, `finiteDualFramePotential`.
- `hyperplaneProj`.

## Source correspondence

- Section 1 (`JFAA_25034FIN.tex:120-176`, `arXiv:2502.17760`): `secondMoment`,
  `IsBesselProbMeasure`, `isBesselProbMeasure_secondMoment`, `IsOptimalProbFrameBounds`,
  `IsContinuousFrame`.
- Section 2 (`JFAA_25034FIN.tex:205-213, 302-313`, `arXiv:2502.17760`): `crossRankOneOp`,
  `crossFrameOp`, `IsProbDualFrameWrt`, `IsProbDualFrame`, `canonicalDualOp`,
  `canonicalDualProbFrame`, `IsPushforwardProbDualFrame`, `hasProbFrameBounds_canonicalDual`.
- Section 3 (`JFAA_25034FIN.tex:408-447`, `arXiv:2502.17760`): `IsFiniteFrame`,
  `IsFiniteDualFrame`, `finiteDualFramePotential`, `probDualFramePotential`,
  `probDualFramePotentialENN`.
- Section 4 (`JFAA_25034FIN.tex:765-769`, `arXiv:2502.17760`): `hyperplaneProj`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17760

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

section SecondMoment

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The second moment $M_2(\mu) = \int_E \lVert x \rVert^2 \, d\mu(x)$ of a measure $\mu$. -/
def secondMoment (μ : Measure E) : ℝ :=
  ∫ x, ‖x‖ ^ 2 ∂μ

/-- Definitional equation for `secondMoment`. -/
theorem secondMoment_def (μ : Measure E) :
    secondMoment μ = ∫ x, ‖x‖ ^ 2 ∂μ := by
  rfl

/-- The second moment is nonnegative. -/
theorem secondMoment_nonneg (μ : Measure E) : 0 ≤ secondMoment μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Under `TauCeti.HasFiniteMoment 2 μ` on a finite measure $\mu$, `x ↦ ‖x‖ ^ 2` is integrable. -/
theorem integrable_norm_sq_of_hasFiniteMoment [OpensMeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  refine integrable_of_norm_le_one_add_dist_rpow hμ zero_le_two (by simp) (x₀ := 0)
    (C := 1) (continuous_norm.pow 2).aestronglyMeasurable fun y ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), dist_zero_right, Real.rpow_two, one_mul]
  linarith

end SecondMoment

section BesselAndOptimal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A measure $\mu$ on $E$ is a **Bessel probability measure** with bound $B \ge 0$ if
$\mu \in \mathcal{P}_2(E)$ and $\int_E \langle x, y \rangle^2 \, d\mu(y) \le B \lVert x \rVert^2$
for all $x \in E$. -/
def IsBesselProbMeasure (B : ℝ) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 ≤ B ∧
    ∀ x : E, Integrable (fun y : E ↦ ⟪x, y⟫_ℝ ^ 2) μ ∧ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ B * ‖x‖ ^ 2

/-- Definitional equation for `IsBesselProbMeasure`. -/
theorem isBesselProbMeasure_def (B : ℝ) (μ : Measure E) :
    IsBesselProbMeasure B μ =
      (IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 ≤ B ∧
        ∀ x : E, Integrable (fun y : E ↦ ⟪x, y⟫_ℝ ^ 2) μ ∧
          ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ B * ‖x‖ ^ 2) := by
  rfl

/-- Unfolding characterization of `IsBesselProbMeasure`. -/
@[simp]
theorem isBesselProbMeasure_iff (B : ℝ) (μ : Measure E) :
    IsBesselProbMeasure B μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 ≤ B ∧
        ∀ x : E, Integrable (fun y : E ↦ ⟪x, y⟫_ℝ ^ 2) μ ∧
          ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ B * ‖x‖ ^ 2 := by
  rfl

theorem IsBesselProbMeasure.isProbabilityMeasure {B : ℝ} {μ : Measure E}
    (h : IsBesselProbMeasure B μ) : IsProbabilityMeasure μ :=
  h.1

theorem IsBesselProbMeasure.hasFiniteMoment {B : ℝ} {μ : Measure E}
    (h : IsBesselProbMeasure B μ) : TauCeti.HasFiniteMoment 2 μ :=
  h.2.1

theorem IsBesselProbMeasure.bound_nonneg {B : ℝ} {μ : Measure E}
    (h : IsBesselProbMeasure B μ) : 0 ≤ B :=
  h.2.2.1

theorem IsBesselProbMeasure.integrable_inner_sq {B : ℝ} {μ : Measure E}
    (h : IsBesselProbMeasure B μ) (x : E) :
    Integrable (fun y : E ↦ ⟪x, y⟫_ℝ ^ 2) μ :=
  (h.2.2.2 x).1

theorem IsBesselProbMeasure.upper_bound {B : ℝ} {μ : Measure E}
    (h : IsBesselProbMeasure B μ) (x : E) :
    ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ B * ‖x‖ ^ 2 :=
  (h.2.2.2 x).2

theorem HasProbFrameBounds.isBesselProbMeasure {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : IsBesselProbMeasure B μ := by
  refine ⟨h.isProbabilityMeasure, h.hasFiniteMoment, h.upper_pos.le, fun x ↦ ⟨?_, h.upper_bound x⟩⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · refine Integrable.of_integral_ne_zero (ne_of_gt ?_)
    have hpos : 0 < A * ‖x‖ ^ 2 := mul_pos h.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
    exact hpos.trans_le (h.lower_bound x)

/-- Any probability measure with finite second moment satisfies the Bessel upper inequality
with bound $M_2(\mu)$. -/
theorem integral_inner_sq_le_secondMoment_mul [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (x : E) :
    ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ secondMoment μ * ‖x‖ ^ 2 := by
  have hint_norm : Integrable (fun y : E ↦ ‖y‖ ^ 2) μ :=
    integrable_norm_sq_of_hasFiniteMoment hμ
  have hle : ∀ y : E, ⟪x, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 * ‖x‖ ^ 2 := fun y ↦ by
    have hcs : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    have hsq : |⟪x, y⟫_ℝ| ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs] at hsq
    nlinarith
  calc
    ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ ∫ y, ‖y‖ ^ 2 * ‖x‖ ^ 2 ∂μ :=
      integral_mono (integrable_inner_sq hμ x) (hint_norm.mul_const _) hle
    _ = secondMoment μ * ‖x‖ ^ 2 := by
      rw [secondMoment_def, integral_mul_const]

/-- Every probability measure in $\mathcal{P}_2(E)$ is a Bessel probability measure with bound
$M_2(\mu)$. -/
theorem isBesselProbMeasure_secondMoment [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    IsBesselProbMeasure (secondMoment μ) μ :=
  ⟨inferInstance, hμ, secondMoment_nonneg μ,
    fun x ↦ ⟨integrable_inner_sq hμ x, integral_inner_sq_le_secondMoment_mul hμ x⟩⟩

/-- A pair $(A, B)$ consists of **optimal probabilistic frame bounds** for $\mu$ if $(A, B)$ are
frame bounds for $\mu$ and every other pair of frame bounds $(A', B')$ satisfies
$A' \le A$ and $B \le B'$. -/
def IsOptimalProbFrameBounds (A B : ℝ) (μ : Measure E) : Prop :=
  HasProbFrameBounds A B μ ∧
    ∀ A' B' : ℝ, HasProbFrameBounds A' B' μ → A' ≤ A ∧ B ≤ B'

/-- Definitional equation for `IsOptimalProbFrameBounds`. -/
theorem isOptimalProbFrameBounds_def (A B : ℝ) (μ : Measure E) :
    IsOptimalProbFrameBounds A B μ =
      (HasProbFrameBounds A B μ ∧
        ∀ A' B' : ℝ, HasProbFrameBounds A' B' μ → A' ≤ A ∧ B ≤ B') := by
  rfl

/-- Unfolding characterization of `IsOptimalProbFrameBounds`. -/
@[simp]
theorem isOptimalProbFrameBounds_iff (A B : ℝ) (μ : Measure E) :
    IsOptimalProbFrameBounds A B μ ↔
      HasProbFrameBounds A B μ ∧
        ∀ A' B' : ℝ, HasProbFrameBounds A' B' μ → A' ≤ A ∧ B ≤ B' := by
  rfl

/-- Under optimal frame bounds $(A, B)$, tightness is equivalent to $A = B$. -/
theorem isOptimalProbFrameBounds_tight_iff_eq {A B : ℝ} {μ : Measure E}
    (hopt : IsOptimalProbFrameBounds A B μ) :
    (∃ C : ℝ, IsTightProbFrame C μ) ↔ A = B := by
  constructor
  · rintro ⟨C, hC⟩
    have hle := hopt.2 C C hC.hasProbFrameBounds
    have hAB := hopt.1.lower_le_upper
    linarith
  · intro hAB
    refine ⟨A, ?_⟩
    rw [isTightProbFrame_iff_hasProbFrameBounds]
    simpa [hAB] using hopt.1

section FiniteDimBessel

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- In finite dimensions, `secondMoment μ` equals the trace of `probFrameOp μ`. -/
theorem secondMoment_eq_trace_probFrameOp {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    secondMoment μ = LinearMap.trace ℝ E (probFrameOp μ).toLinearMap :=
  integral_norm_sq_eq_trace_probFrameOp hμ

/-- A probabilistic frame on a nontrivial finite-dimensional space has strictly positive
second moment. -/
theorem secondMoment_pos_of_isProbFrame [Nontrivial E] {μ : Measure E} (hμ : IsProbFrame μ) :
    0 < secondMoment μ := by
  rcases hμ with ⟨A, B, hAB⟩
  have hfin : (0 : ℝ) < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  have hle : (Module.finrank ℝ E : ℝ) * A ≤ secondMoment μ := hAB.le_integral_norm_sq
  have hmul : 0 < (Module.finrank ℝ E : ℝ) * A := mul_pos hfin hAB.lower_pos
  linarith

/-- A Bessel probability measure with bound $B$ has $S_\mu \le B \cdot \mathrm{Id}$. -/
theorem IsBesselProbMeasure.probFrameOp_le_smul_one {B : ℝ} {μ : Measure E}
    (h : IsBesselProbMeasure B μ) :
    probFrameOp μ ≤ B • (1 : E →L[ℝ] E) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hpair := (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds
    (isSelfAdjoint_probFrameOp μ) 0 B).mpr ?_
  · exact hpair.2
  · rw [ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [RCLike.re_to_real, real_inner_comm, inner_probFrameOp_self h.hasFiniteMoment x, zero_mul]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    · rw [RCLike.re_to_real, real_inner_comm, inner_probFrameOp_self h.hasFiniteMoment x]
      exact h.upper_bound x

end FiniteDimBessel

end BesselAndOptimal

section ContinuousFrames

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A measurable map $\Psi : \Omega \to E$ is a **continuous frame** for $E$ with respect to
$(\Omega, \mu)$ with frame bounds $0 < A \le B$ if
$A \lVert f \rVert^2 \le \int_\Omega \langle f, \Psi(t) \rangle^2 \, d\mu(t)$ and
$\int_\Omega \langle f, \Psi(t) \rangle^2 \, d\mu(t) \le B \lVert f \rVert^2$
(with integrable integrand) for every $f \in E$. -/
def IsContinuousFrame [MeasurableSpace E] (A B : ℝ) (μ : Measure Ω) (Ψ : Ω → E) : Prop :=
  AEMeasurable Ψ μ ∧ 0 < A ∧ A ≤ B ∧
    ∀ f : E, Integrable (fun t ↦ ⟪f, Ψ t⟫_ℝ ^ 2) μ ∧
      A * ‖f‖ ^ 2 ≤ ∫ t, ⟪f, Ψ t⟫_ℝ ^ 2 ∂μ ∧ ∫ t, ⟪f, Ψ t⟫_ℝ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `IsContinuousFrame`. -/
theorem isContinuousFrame_def [MeasurableSpace E] (A B : ℝ) (μ : Measure Ω) (Ψ : Ω → E) :
    IsContinuousFrame A B μ Ψ =
      (AEMeasurable Ψ μ ∧ 0 < A ∧ A ≤ B ∧
        ∀ f : E, Integrable (fun t ↦ ⟪f, Ψ t⟫_ℝ ^ 2) μ ∧
          A * ‖f‖ ^ 2 ≤ ∫ t, ⟪f, Ψ t⟫_ℝ ^ 2 ∂μ ∧
            ∫ t, ⟪f, Ψ t⟫_ℝ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2) := by
  rfl

/-- Unfolding characterization of `IsContinuousFrame`. -/
@[simp]
theorem isContinuousFrame_iff [MeasurableSpace E] (A B : ℝ) (μ : Measure Ω) (Ψ : Ω → E) :
    IsContinuousFrame A B μ Ψ ↔
      AEMeasurable Ψ μ ∧ 0 < A ∧ A ≤ B ∧
        ∀ f : E, Integrable (fun t ↦ ⟪f, Ψ t⟫_ℝ ^ 2) μ ∧
          A * ‖f‖ ^ 2 ≤ ∫ t, ⟪f, Ψ t⟫_ℝ ^ 2 ∂μ ∧
            ∫ t, ⟪f, Ψ t⟫_ℝ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2 := by
  rfl

end ContinuousFrames

section CrossRankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rank-one cross operator $f \mapsto \langle y, f \rangle x$, representing the outer product
$x y^t$ in basis-independent operator form. -/
def crossRankOneOp (x y : E) : E →L[ℝ] E :=
  (innerSL ℝ y).smulRight x

/-- Definitional equation for `crossRankOneOp`. -/
theorem crossRankOneOp_def (x y : E) :
    crossRankOneOp x y = (innerSL ℝ y).smulRight x := by
  rfl

/-- Pointwise evaluation of `crossRankOneOp`. -/
@[simp]
theorem crossRankOneOp_apply (x y f : E) :
    crossRankOneOp x y f = ⟪y, f⟫_ℝ • x := by
  rfl

/-- Self cross rank-one operator equals `rankOneFrameOp`. -/
@[simp]
theorem crossRankOneOp_self (x : E) :
    crossRankOneOp x x = rankOneFrameOp x := by
  rfl

/-- Operator norm bound for `crossRankOneOp`. -/
theorem norm_crossRankOneOp_le (x y : E) :
    ‖crossRankOneOp x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg y))
    fun f ↦ ?_
  rw [crossRankOneOp_apply, norm_smul, Real.norm_eq_abs]
  have hcs : |⟪y, f⟫_ℝ| ≤ ‖y‖ * ‖f‖ := abs_real_inner_le_norm y f
  calc
    |⟪y, f⟫_ℝ| * ‖x‖ ≤ (‖y‖ * ‖f‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hcs (norm_nonneg x)
    _ = ‖x‖ * ‖y‖ * ‖f‖ := by ring

/-- Exact operator norm of `crossRankOneOp`. -/
theorem norm_crossRankOneOp (x y : E) :
    ‖crossRankOneOp x y‖ = ‖x‖ * ‖y‖ := by
  apply le_antisymm (norm_crossRankOneOp_le x y)
  by_cases hy : y = 0
  · subst hy; simp
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h1 := ContinuousLinearMap.le_opNorm (crossRankOneOp x y) y
    rw [crossRankOneOp_apply, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖y‖)] at h1
    nlinarith

/-- Continuity of `(x, y) ↦ crossRankOneOp x y`. -/
theorem continuous_crossRankOneOp :
    Continuous (fun p : E × E ↦ crossRankOneOp p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖x₀‖ + ‖y₀‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (div_pos hε (by positivity)), fun ⟨x, y⟩ hxy ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hxy
  have hx1 : ‖x - x₀‖ < 1 := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hxy.1 (min_le_left _ _)
  have hx2 : ‖x - x₀‖ < ε / (2 * M) := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hxy.1 (min_le_right _ _)
  have hy2 : ‖y - y₀‖ < ε / (2 * M) := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hxy.2 (min_le_right _ _)
  have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have := norm_sub_norm_le x x₀
    linarith
  have hdiff : crossRankOneOp x y - crossRankOneOp x₀ y₀ =
      crossRankOneOp x (y - y₀) + crossRankOneOp (x - x₀) y₀ := by
    ext f
    simp [crossRankOneOp_apply, inner_sub_left, sub_smul, smul_sub]
  rw [dist_eq_norm, hdiff]
  calc
    ‖crossRankOneOp x (y - y₀) + crossRankOneOp (x - x₀) y₀‖
        ≤ ‖crossRankOneOp x (y - y₀)‖ + ‖crossRankOneOp (x - x₀) y₀‖ := norm_add_le _ _
    _ ≤ ‖x‖ * ‖y - y₀‖ + ‖x - x₀‖ * ‖y₀‖ :=
      add_le_add (norm_crossRankOneOp_le _ _) (norm_crossRankOneOp_le _ _)
    _ ≤ (‖x₀‖ + 1) * ‖y - y₀‖ + ‖x - x₀‖ * ‖y₀‖ := by gcongr
    _ < (‖x₀‖ + 1) * (ε / (2 * M)) + (ε / (2 * M)) * ‖y₀‖ := by
      have h1 : (‖x₀‖ + 1) * ‖y - y₀‖ < (‖x₀‖ + 1) * (ε / (2 * M)) :=
        mul_lt_mul_of_pos_left hy2 (by positivity)
      have h2 : ‖x - x₀‖ * ‖y₀‖ ≤ (ε / (2 * M)) * ‖y₀‖ :=
        mul_le_mul_of_nonneg_right hx2.le (norm_nonneg _)
      linarith
    _ = M * (ε / (2 * M)) := by simp only [M]; ring
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

/-- Adjoint of `crossRankOneOp x y` is `crossRankOneOp y x`. -/
@[simp]
theorem adjoint_crossRankOneOp [FiniteDimensional ℝ E] (x y : E) :
    (crossRankOneOp x y).adjoint = crossRankOneOp y x := by
  ext f
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, crossRankOneOp_apply, crossRankOneOp_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm y g,
    real_inner_comm f x]
  ring

/-- Trace of `crossRankOneOp x y` equals `⟪x, y⟫_ℝ`. -/
theorem trace_crossRankOneOp [FiniteDimensional ℝ E] (x y : E) :
    LinearMap.trace ℝ E (crossRankOneOp x y).toLinearMap = ⟪x, y⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b]
  simp_rw [crossRankOneOp_apply, inner_smul_right]
  have h := b.sum_inner_mul_inner y x
  simpa [real_inner_comm] using h

end CrossRankOne

section CrossFrameOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The cross-frame operator $\int_{E \times E} x y^t \, d\gamma(x, y)$ of a measure $\gamma$
on $E \times E$. -/
def crossFrameOp (γ : Measure (E × E)) : E →L[ℝ] E :=
  ∫ p, crossRankOneOp p.1 p.2 ∂γ

/-- Definitional equation for `crossFrameOp`. -/
theorem crossFrameOp_def (γ : Measure (E × E)) :
    crossFrameOp γ = ∫ p, crossRankOneOp p.1 p.2 ∂γ := by
  rfl

section CrossFrameOpProperties

variable [BorelSpace E] [SecondCountableTopology E]

omit [InnerProductSpace ℝ E] in
/-- Integrability of `(x, y) ↦ ‖x‖ * ‖y‖` under a coupling of measures with finite second
moments. -/
theorem integrable_norm_mul_norm_of_isCoupling {μ ν : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hγ : TauCeti.IsCoupling γ μ ν) :
    Integrable (fun p : E × E ↦ ‖p.1‖ * ‖p.2‖) γ := by
  have : IsFiniteMeasure γ := by
    constructor
    have h1 := hγ.fst_eq
    have : γ Set.univ = μ Set.univ := by
      rw [← h1, Measure.fst_apply MeasurableSet.univ, Set.preimage_univ]
    rw [this]
    exact measure_lt_top μ Set.univ
  have hf1 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) γ := by
    have hsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := integrable_norm_sq_of_hasFiniteMoment hμ
    rw [← hγ.fst_eq] at hsq
    exact hsq.comp_measurable measurable_fst
  have hf2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) γ := by
    have hsq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := integrable_norm_sq_of_hasFiniteMoment hν
    rw [← hγ.snd_eq] at hsq
    exact hsq.comp_measurable measurable_snd
  have hsum : Integrable (fun p : E × E ↦ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) γ :=
    (hf1.add hf2).div_const 2
  refine hsum.mono'
    ((continuous_norm.comp continuous_fst).mul
      (continuous_norm.comp continuous_snd)).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]

/-- Integrability of `crossRankOneOp` under a coupling of measures with finite second moments. -/
theorem integrable_crossRankOneOp {μ ν : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hγ : TauCeti.IsCoupling γ μ ν) :
    Integrable (fun p : E × E ↦ crossRankOneOp p.1 p.2) γ := by
  refine (integrable_norm_mul_norm_of_isCoupling hμ hν hγ).mono'
    continuous_crossRankOneOp.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  exact norm_crossRankOneOp_le p.1 p.2

/-- Integrability of `(x, y) ↦ ⟪y, f⟫_ℝ • x` under a coupling of $\mathcal{P}_2$ measures. -/
theorem integrable_inner_smul_of_isCoupling {μ ν : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hγ : TauCeti.IsCoupling γ μ ν) (f : E) :
    Integrable (fun p : E × E ↦ ⟪p.2, f⟫_ℝ • p.1) γ :=
  (ContinuousLinearMap.apply ℝ E f).integrable_comp (integrable_crossRankOneOp hμ hν hγ)

/-- Integrability of `(x, y) ↦ ⟪x, g⟫_ℝ * ⟪y, f⟫_ℝ` under a coupling of $\mathcal{P}_2$
measures. -/
theorem integrable_inner_mul_inner_of_isCoupling {μ ν : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hγ : TauCeti.IsCoupling γ μ ν) (f g : E) :
    Integrable (fun p : E × E ↦ ⟪p.1, g⟫_ℝ * ⟪p.2, f⟫_ℝ) γ := by
  have hint := (innerSL ℝ g).integrable_comp (integrable_inner_smul_of_isCoupling hμ hν hγ f)
  refine hint.congr (ae_of_all _ fun p ↦ ?_)
  simp [real_inner_comm, mul_comm]

/-- Integrability of `(x, y) ↦ ⟪x, y⟫_ℝ` under a coupling of $\mathcal{P}_2$ measures. -/
theorem integrable_inner_of_isCoupling {μ ν : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hγ : TauCeti.IsCoupling γ μ ν) :
    Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ) γ := by
  refine (integrable_norm_mul_norm_of_isCoupling hμ hν hγ).mono'
    (continuous_inner.comp (continuous_fst.prodMk continuous_snd)).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_real_inner_le_norm p.1 p.2

/-- Pointwise evaluation of `crossFrameOp γ` on a vector `f`. -/
theorem crossFrameOp_apply {μ ν : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hγ : TauCeti.IsCoupling γ μ ν) (f : E) :
    crossFrameOp γ f = ∫ p, ⟪p.2, f⟫_ℝ • p.1 ∂γ := by
  rw [crossFrameOp_def]
  exact ContinuousLinearMap.integral_apply (integrable_crossRankOneOp hμ hν hγ) f

/-- Quadratic/bilinear pairing identity for `crossFrameOp γ`. -/
theorem inner_crossFrameOp_right [CompleteSpace E] {μ ν : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hγ : TauCeti.IsCoupling γ μ ν) (g f : E) :
    ⟪g, crossFrameOp γ f⟫_ℝ = ∫ p, ⟪p.1, g⟫_ℝ * ⟪p.2, f⟫_ℝ ∂γ := by
  rw [crossFrameOp_apply hμ hν hγ f, ← innerSL_apply_apply (𝕜 := ℝ) g]
  rw [← ContinuousLinearMap.integral_comp_comm _
    (integrable_inner_smul_of_isCoupling hμ hν hγ f)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp [real_inner_comm, mul_comm]

/-- Adjoint of `crossFrameOp γ` swaps the two coordinates. -/
theorem adjoint_crossFrameOp [FiniteDimensional ℝ E] {μ ν : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hγ : TauCeti.IsCoupling γ μ ν) :
    (crossFrameOp γ).adjoint = ∫ p, crossRankOneOp p.2 p.1 ∂γ := by
  have hint : Integrable (fun p : E × E ↦ crossRankOneOp p.2 p.1) γ := by
    have hsw : TauCeti.IsCoupling (γ.map Prod.swap) ν μ := hγ.swap
    have h1 := integrable_crossRankOneOp hν hμ hsw
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_swap.aemeasurable).mp h1
  ext f
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
    inner_crossFrameOp_right hμ hν hγ f g, ContinuousLinearMap.integral_apply hint f]
  have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ g)
    ((ContinuousLinearMap.apply ℝ E f).integrable_comp hint)
  dsimp only [ContinuousLinearMap.apply_apply] at hcomm
  rw [← innerSL_apply_apply (𝕜 := ℝ) g, ← hcomm]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp [crossRankOneOp_apply, real_inner_comm]

/-- Trace of `crossFrameOp γ` equals $\int_{E \times E} \langle x, y \rangle \, d\gamma(x, y)$. -/
theorem trace_crossFrameOp_eq_integral_inner [FiniteDimensional ℝ E] {μ ν : Measure E}
    {γ : Measure (E × E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hγ : TauCeti.IsCoupling γ μ ν) :
    LinearMap.trace ℝ E (crossFrameOp γ).toLinearMap = ∫ p, ⟪p.1, p.2⟫_ℝ ∂γ := by
  let b := stdOrthonormalBasis ℝ E
  rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b]
  simp_rw [inner_crossFrameOp_right hμ hν hγ]
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      Integrable (fun p : E × E ↦ ∑ i ∈ s, ⟪p.1, b i⟫_ℝ * ⟪p.2, b i⟫_ℝ) γ ∧
        ∑ i ∈ s, ∫ p : E × E, ⟪p.1, b i⟫_ℝ * ⟪p.2, b i⟫_ℝ ∂γ =
          ∫ p : E × E, ∑ i ∈ s, ⟪p.1, b i⟫_ℝ * ⟪p.2, b i⟫_ℝ ∂γ := by
    classical
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨by simp, by simp⟩
    · intro a t ha ih
      have ha_int := integrable_inner_mul_inner_of_isCoupling hμ hν hγ (b a) (b a)
      refine ⟨?_, ?_⟩
      · refine (ha_int.add ih.1).congr (ae_of_all _ fun p ↦ ?_)
        simp [Finset.sum_insert ha]
      · rw [Finset.sum_insert ha, ih.2]
        simp_rw [Finset.sum_insert ha]
        exact (integral_add ha_int ih.1).symm
  rw [(hsum Finset.univ).2]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simpa [real_inner_comm] using b.sum_inner_mul_inner p.1 p.2

/-- Integrability of `x ↦ crossRankOneOp x (T x)` under finite second moments of `μ` and
`μ.map T`. -/
theorem integrable_crossRankOneOp_pushforward {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {T : E → E} (hT : Measurable T)
    (hT2 : TauCeti.HasFiniteMoment 2 (μ.map T)) :
    Integrable (fun x : E ↦ crossRankOneOp x (T x)) μ := by
  have : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  have hc := integrable_crossRankOneOp hμ hT2 (TauCeti.isCoupling_graphPlan_map hT.aemeasurable)
  rw [TauCeti.graphPlan_def] at hc
  exact (integrable_map_measure hc.aestronglyMeasurable
    (measurable_id.prodMk hT).aemeasurable).mp hc

/-- Cross-frame operator of a graph plan equals the single integral over $\mu$. -/
theorem crossFrameOp_graphPlan {μ : Measure E} {T : E → E} (hT : AEMeasurable T μ) :
    crossFrameOp (TauCeti.graphPlan T μ) = ∫ x, crossRankOneOp x (T x) ∂μ := by
  rw [crossFrameOp_def]
  exact TauCeti.integral_graphPlan hT continuous_crossRankOneOp.aestronglyMeasurable

/-- Cross-frame operator of a linear graph plan `(id, A)_# μ` equals `S_μ ∘ A^*`. -/
theorem crossFrameOp_graphPlan_clm [FiniteDimensional ℝ E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (A : E →L[ℝ] E) :
    crossFrameOp (TauCeti.graphPlan A μ) = probFrameOp μ ∘L A.adjoint := by
  have hmap : TauCeti.HasFiniteMoment 2 (μ.map A) := hasFiniteMoment_map_clm hμ A
  have : IsFiniteMeasure (μ.map A) := Measure.isFiniteMeasure_map μ A
  have hγ : TauCeti.IsCoupling (TauCeti.graphPlan A μ) μ (μ.map A) :=
    TauCeti.isCoupling_graphPlan_map A.continuous.measurable.aemeasurable
  ext f
  apply ext_inner_left ℝ
  intro g
  rw [inner_crossFrameOp_right hμ hmap hγ g f, ContinuousLinearMap.comp_apply,
    inner_probFrameOp_right hμ g (A.adjoint f)]
  rw [TauCeti.integral_graphPlan A.continuous.measurable.aemeasurable
    ((continuous_inner.comp (continuous_fst.prodMk continuous_const)).mul
      (continuous_inner.comp (continuous_snd.prodMk continuous_const))).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm x g, ← ContinuousLinearMap.adjoint_inner_right, real_inner_comm x]

end CrossFrameOpProperties

end CrossFrameOp

section DualFrameDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A probability measure $\nu \in \mathcal{P}_2(E)$ is a **probabilistic dual frame** of a
probabilistic frame $\mu$ with respect to a coupling $\gamma \in \Gamma(\mu, \nu)$ if
$\int_{E \times E} x y^t \, d\gamma(x, y) = \mathrm{Id}$. -/
def IsProbDualFrameWrt (μ ν : Measure E) (γ : Measure (E × E)) : Prop :=
  IsProbFrame μ ∧ IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν ∧
    TauCeti.IsCoupling γ μ ν ∧ crossFrameOp γ = 1

/-- Definitional equation for `IsProbDualFrameWrt`. -/
theorem isProbDualFrameWrt_def (μ ν : Measure E) (γ : Measure (E × E)) :
    IsProbDualFrameWrt μ ν γ =
      (IsProbFrame μ ∧ IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν ∧
        TauCeti.IsCoupling γ μ ν ∧ crossFrameOp γ = 1) := by
  rfl

/-- Unfolding characterization of `IsProbDualFrameWrt`. -/
@[simp]
theorem isProbDualFrameWrt_iff (μ ν : Measure E) (γ : Measure (E × E)) :
    IsProbDualFrameWrt μ ν γ ↔
      IsProbFrame μ ∧ IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν ∧
        TauCeti.IsCoupling γ μ ν ∧ crossFrameOp γ = 1 := by
  rfl

theorem IsProbDualFrameWrt.isProbFrame {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) : IsProbFrame μ := h.1

theorem IsProbDualFrameWrt.isProbabilityMeasure_right {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) : IsProbabilityMeasure ν := h.2.1

theorem IsProbDualFrameWrt.hasFiniteMoment_right {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) : TauCeti.HasFiniteMoment 2 ν := h.2.2.1

theorem IsProbDualFrameWrt.isCoupling {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) : TauCeti.IsCoupling γ μ ν := h.2.2.2.1

theorem IsProbDualFrameWrt.crossFrameOp_eq_one {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) : crossFrameOp γ = 1 := h.2.2.2.2

/-- A probability measure $\nu$ is a **probabilistic dual frame** of $\mu$ if there exists a
coupling $\gamma \in \Gamma(\mu, \nu)$ witnessing `IsProbDualFrameWrt μ ν γ`. -/
def IsProbDualFrame (μ ν : Measure E) : Prop :=
  ∃ γ : Measure (E × E), IsProbDualFrameWrt μ ν γ

/-- Definitional equation for `IsProbDualFrame`. -/
theorem isProbDualFrame_def (μ ν : Measure E) :
    IsProbDualFrame μ ν = (∃ γ : Measure (E × E), IsProbDualFrameWrt μ ν γ) := by
  rfl

/-- Unfolding characterization of `IsProbDualFrame`. -/
@[simp]
theorem isProbDualFrame_iff (μ ν : Measure E) :
    IsProbDualFrame μ ν ↔ ∃ γ : Measure (E × E), IsProbDualFrameWrt μ ν γ := by
  rfl

theorem IsProbDualFrameWrt.isProbDualFrame {μ ν : Measure E} {γ : Measure (E × E)}
    (h : IsProbDualFrameWrt μ ν γ) : IsProbDualFrame μ ν :=
  ⟨γ, h⟩

/-- The inverse frame operator $S_\mu^{-1}$ of a probabilistic frame $\mu$. -/
def canonicalDualOp (μ : Measure E) : E →L[ℝ] E :=
  Ring.inverse (probFrameOp μ)

/-- Definitional equation for `canonicalDualOp`. -/
theorem canonicalDualOp_def (μ : Measure E) :
    canonicalDualOp μ = Ring.inverse (probFrameOp μ) := by
  rfl

/-- The canonical probabilistic dual frame $(S_\mu^{-1})_\# \mu$ of a probabilistic frame $\mu$. -/
def canonicalDualProbFrame (μ : Measure E) : Measure E :=
  μ.map (canonicalDualOp μ)

/-- Definitional equation for `canonicalDualProbFrame`. -/
theorem canonicalDualProbFrame_def (μ : Measure E) :
    canonicalDualProbFrame μ = μ.map (canonicalDualOp μ) := by
  rfl

/-- A measurable map $T : E \to E$ yields a **probabilistic dual frame of pushforward type**
$T_\# \mu$ for a probabilistic frame $\mu$ if $T_\# \mu \in \mathcal{P}_2(E)$ and
$\int_E x T(x)^t \, d\mu(x) = \mathrm{Id}$. -/
def IsPushforwardProbDualFrame (μ : Measure E) (T : E → E) : Prop :=
  IsProbFrame μ ∧ Measurable T ∧ TauCeti.HasFiniteMoment 2 (μ.map T) ∧
    ∫ x, crossRankOneOp x (T x) ∂μ = 1

/-- Definitional equation for `IsPushforwardProbDualFrame`. -/
theorem isPushforwardProbDualFrame_def (μ : Measure E) (T : E → E) :
    IsPushforwardProbDualFrame μ T =
      (IsProbFrame μ ∧ Measurable T ∧ TauCeti.HasFiniteMoment 2 (μ.map T) ∧
        ∫ x, crossRankOneOp x (T x) ∂μ = 1) := by
  rfl

/-- Unfolding characterization of `IsPushforwardProbDualFrame`. -/
@[simp]
theorem isPushforwardProbDualFrame_iff (μ : Measure E) (T : E → E) :
    IsPushforwardProbDualFrame μ T ↔
      IsProbFrame μ ∧ Measurable T ∧ TauCeti.HasFiniteMoment 2 (μ.map T) ∧
        ∫ x, crossRankOneOp x (T x) ∂μ = 1 := by
  rfl

end DualFrameDefs

section CanonicalDualAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `canonicalDualOp μ` equals `S_μ^{-1/2} ∘ S_μ^{-1/2}` for a probabilistic frame $\mu$. -/
theorem canonicalDualOp_eq_invSqrt_comp {μ : Measure E} (hμ : IsProbFrame μ) :
    canonicalDualOp μ = (probFrameOp μ).invSqrt ∘L (probFrameOp μ).invSqrt := by
  rw [canonicalDualOp_def,
    ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hμ.isStrictlyPositive_probFrameOp]

/-- `canonicalDualOp μ` is self-adjoint for a probabilistic frame $\mu$. -/
theorem isSelfAdjoint_canonicalDualOp {μ : Measure E} (hμ : IsProbFrame μ) :
    IsSelfAdjoint (canonicalDualOp μ) := by
  rw [canonicalDualOp_eq_invSqrt_comp hμ, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_invSqrt]

/-- Adjoint of `canonicalDualOp μ` equals itself for a probabilistic frame $\mu$. -/
theorem adjoint_canonicalDualOp {μ : Measure E} (hμ : IsProbFrame μ) :
    (canonicalDualOp μ).adjoint = canonicalDualOp μ :=
  (isSelfAdjoint_canonicalDualOp hμ).adjoint_eq

/-- `S_μ ∘ S_μ⁻¹ = 1` for a probabilistic frame $\mu$. -/
theorem probFrameOp_comp_canonicalDualOp {μ : Measure E} (hμ : IsProbFrame μ) :
    probFrameOp μ ∘L canonicalDualOp μ = 1 := by
  rw [canonicalDualOp_eq_invSqrt_comp hμ]
  exact ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hμ.isStrictlyPositive_probFrameOp

/-- `S_μ⁻¹ ∘ S_μ = 1` for a probabilistic frame $\mu$. -/
theorem canonicalDualOp_comp_probFrameOp {μ : Measure E} (hμ : IsProbFrame μ) :
    canonicalDualOp μ ∘L probFrameOp μ = 1 := by
  rw [canonicalDualOp_eq_invSqrt_comp hμ]
  exact ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self hμ.isStrictlyPositive_probFrameOp

/-- Pointwise left inverse identity $S_\mu (S_\mu^{-1} x) = x$. -/
theorem probFrameOp_canonicalDualOp_apply {μ : Measure E} (hμ : IsProbFrame μ) (x : E) :
    probFrameOp μ (canonicalDualOp μ x) = x := by
  have := congrArg (fun L : E →L[ℝ] E ↦ L x) (probFrameOp_comp_canonicalDualOp hμ)
  simpa using this

/-- Pointwise right inverse identity $S_\mu^{-1} (S_\mu x) = x$. -/
theorem canonicalDualOp_probFrameOp_apply {μ : Measure E} (hμ : IsProbFrame μ) (x : E) :
    canonicalDualOp μ (probFrameOp μ x) = x := by
  have := congrArg (fun L : E →L[ℝ] E ↦ L x) (canonicalDualOp_comp_probFrameOp hμ)
  simpa using this

/-- For a tight probabilistic frame with bound $A > 0$, $S_\mu^{-1} = A^{-1} \cdot \mathrm{Id}$. -/
theorem canonicalDualOp_eq_smul_one_of_isTight {A : ℝ} {μ : Measure E}
    (hμ : IsTightProbFrame A μ) :
    canonicalDualOp μ = A⁻¹ • (1 : E →L[ℝ] E) := by
  have hS : probFrameOp μ = A • (1 : E →L[ℝ] E) :=
    (isTightProbFrame_iff_probFrameOp_eq_smul_one.mp hμ).2.2.2
  have hA : A ≠ 0 := hμ.bound_pos.ne'
  have hcomp := canonicalDualOp_comp_probFrameOp hμ.isProbFrame
  rw [hS, ContinuousLinearMap.comp_smul] at hcomp
  have h1 : A • canonicalDualOp μ = 1 := by
    ext x
    simpa using congrArg (fun L : E →L[ℝ] E ↦ L x) hcomp
  calc
    canonicalDualOp μ = A⁻¹ • (A • canonicalDualOp μ) := by
      rw [inv_smul_smul₀ hA]
    _ = A⁻¹ • (1 : E →L[ℝ] E) := by rw [h1]

/-- The canonical dual frame is a probabilistic dual frame with respect to the graph plan
$(\mathrm{Id}, S_\mu^{-1})_\# \mu$. -/
theorem isProbDualFrameWrt_canonicalDual {μ : Measure E} (hμ : IsProbFrame μ) :
    IsProbDualFrameWrt μ (canonicalDualProbFrame μ) (TauCeti.graphPlan (canonicalDualOp μ) μ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine ⟨hμ,
    (Measure.isProbabilityMeasure_map_iff (canonicalDualOp μ).continuous.aemeasurable).2
      inferInstance,
    hasFiniteMoment_map_clm hμ.hasFiniteMoment (canonicalDualOp μ),
    TauCeti.isCoupling_graphPlan_map (canonicalDualOp μ).continuous.measurable.aemeasurable, ?_⟩
  rw [crossFrameOp_graphPlan_clm hμ.hasFiniteMoment (canonicalDualOp μ),
    adjoint_canonicalDualOp hμ, probFrameOp_comp_canonicalDualOp hμ]

/-- The canonical dual frame is a probabilistic dual frame of $\mu$. -/
theorem isProbDualFrame_canonicalDual {μ : Measure E} (hμ : IsProbFrame μ) :
    IsProbDualFrame μ (canonicalDualProbFrame μ) :=
  (isProbDualFrameWrt_canonicalDual hμ).isProbDualFrame

/-- If $\mu$ has frame bounds $0 < A \le B$, then its canonical dual $(S_\mu^{-1})_\# \mu$
has frame bounds $B^{-1} \le A^{-1}$. -/
theorem hasProbFrameBounds_canonicalDual {A B : ℝ} {μ : Measure E}
    (hμ : HasProbFrameBounds A B μ) :
    HasProbFrameBounds B⁻¹ A⁻¹ (canonicalDualProbFrame μ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hS : probFrameOp (canonicalDualProbFrame μ) = canonicalDualOp μ := by
    rw [canonicalDualProbFrame_def, probFrameOp_map_clm hμ.hasFiniteMoment (canonicalDualOp μ),
      adjoint_canonicalDualOp hμ.isProbFrame,
      probFrameOp_comp_canonicalDualOp hμ.isProbFrame]
    ext x
    simp
  rw [hasProbFrameBounds_iff_probFrameOp]
  refine ⟨(Measure.isProbabilityMeasure_map_iff (canonicalDualOp μ).continuous.aemeasurable).2
      inferInstance,
    hasFiniteMoment_map_clm hμ.hasFiniteMoment (canonicalDualOp μ),
    inv_pos.mpr hμ.upper_pos, inv_anti₀ hμ.lower_pos hμ.lower_le_upper, ?_⟩
  rw [hS, ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds
    (isSelfAdjoint_canonicalDualOp hμ.isProbFrame),
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  have hkey : ∀ x : E,
      ⟪(probFrameOp μ).invSqrt x, probFrameOp μ ((probFrameOp μ).invSqrt x)⟫_ℝ = ‖x‖ ^ 2 ∧
      ‖(probFrameOp μ).invSqrt x‖ ^ 2 = ⟪x, canonicalDualOp μ x⟫_ℝ := fun x ↦ by
    refine ⟨?_, ?_⟩
    · rw [ContinuousLinearMap.inner_invSqrt_apply_invSqrt
        hμ.isProbFrame.isStrictlyPositive_probFrameOp, real_inner_self_eq_norm_sq]
    · rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_invSqrt, canonicalDualOp_eq_invSqrt_comp hμ.isProbFrame,
        ContinuousLinearMap.comp_apply]
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have h1 := hμ.upper_bound ((probFrameOp μ).invSqrt x)
    rw [← inner_probFrameOp_self hμ.hasFiniteMoment, (hkey x).1, (hkey x).2] at h1
    rw [RCLike.re_to_real, real_inner_comm, inv_mul_eq_div, div_le_iff₀ hμ.upper_pos]
    linarith
  · have h1 := hμ.lower_bound ((probFrameOp μ).invSqrt x)
    rw [← inner_probFrameOp_self hμ.hasFiniteMoment, (hkey x).1, (hkey x).2] at h1
    rw [RCLike.re_to_real, real_inner_comm, inv_mul_eq_div, le_div_iff₀ hμ.lower_pos]
    linarith

/-- A pushforward-type dual frame is a probabilistic dual frame with respect to the graph plan
$(\mathrm{Id}, T)_\# \mu$. -/
theorem IsPushforwardProbDualFrame.isProbDualFrameWrt_graphPlan {μ : Measure E} {T : E → E}
    (h : IsPushforwardProbDualFrame μ T) :
    IsProbDualFrameWrt μ (μ.map T) (TauCeti.graphPlan T μ) := by
  have : IsProbabilityMeasure μ := h.1.isProbabilityMeasure
  refine ⟨h.1, (Measure.isProbabilityMeasure_map_iff h.2.1.aemeasurable).2 inferInstance,
    h.2.2.1, TauCeti.isCoupling_graphPlan_map h.2.1.aemeasurable, ?_⟩
  rw [crossFrameOp_graphPlan h.2.1.aemeasurable, h.2.2.2]

/-- A pushforward-type dual frame is a probabilistic dual frame. -/
theorem IsPushforwardProbDualFrame.isProbDualFrame {μ : Measure E} {T : E → E}
    (h : IsPushforwardProbDualFrame μ T) :
    IsProbDualFrame μ (μ.map T) :=
  h.isProbDualFrameWrt_graphPlan.isProbDualFrame

/-- The canonical dual operator gives a pushforward-type probabilistic dual frame. -/
theorem isPushforwardProbDualFrame_canonicalDualOp {μ : Measure E} (hμ : IsProbFrame μ) :
    IsPushforwardProbDualFrame μ (canonicalDualOp μ) := by
  have h := isProbDualFrameWrt_canonicalDual hμ
  refine ⟨hμ, (canonicalDualOp μ).continuous.measurable, h.hasFiniteMoment_right, ?_⟩
  rw [← crossFrameOp_graphPlan (canonicalDualOp μ).continuous.measurable.aemeasurable]
  exact h.crossFrameOp_eq_one

end CanonicalDualAPI

section Potentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The **probabilistic dual frame potential**
$\mathrm{PDFP}_\mu(\nu) = \int_E \int_E \langle x, y \rangle^2 \, d\mu(x) \, d\nu(y)$. -/
def probDualFramePotential (μ ν : Measure E) : ℝ :=
  ∫ y, ∫ x, ⟪x, y⟫_ℝ ^ 2 ∂μ ∂ν

/-- Definitional equation for `probDualFramePotential`. -/
theorem probDualFramePotential_def (μ ν : Measure E) :
    probDualFramePotential μ ν = ∫ y, ∫ x, ⟪x, y⟫_ℝ ^ 2 ∂μ ∂ν := by
  rfl

/-- The extended-nonnegative probabilistic $q$-dual frame potential
$\iint_{E \times E} \lvert \langle x, y \rangle \rvert^q \, d(\mu \otimes \nu)(x, y)$
valued in $[0, \infty]$. -/
def probDualFramePotentialENN (q : ℝ) (μ ν : Measure E) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ q) ∂(μ.prod ν)

/-- Definitional equation for `probDualFramePotentialENN`. -/
theorem probDualFramePotentialENN_def (q : ℝ) (μ ν : Measure E) :
    probDualFramePotentialENN q μ ν =
      ∫⁻ z, ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ q) ∂(μ.prod ν) := by
  rfl

section PotentialProperties

variable [BorelSpace E] [SecondCountableTopology E]

/-- Integrability of `(x, y) ↦ ⟪x, y⟫_ℝ ^ 2` with respect to the product measure `μ.prod ν`
whenever $\mu, \nu \in \mathcal{P}_2(E)$. -/
theorem integrable_inner_sq_prod {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫_ℝ ^ 2) (μ.prod ν) := by
  have h1 : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := integrable_norm_sq_of_hasFiniteMoment hμ
  have h2 : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := integrable_norm_sq_of_hasFiniteMoment hν
  have hprod : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2) (μ.prod ν) :=
    h1.mul_prod h2
  refine hprod.mono'
    ((continuous_inner.comp (continuous_fst.prodMk continuous_snd)).pow 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs : |⟪z.1, z.2⟫_ℝ| ≤ ‖z.1‖ * ‖z.2‖ := abs_real_inner_le_norm z.1 z.2
  have hsq : |⟪z.1, z.2⟫_ℝ| ^ 2 ≤ (‖z.1‖ * ‖z.2‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs] at hsq
  nlinarith

/-- Product-measure formula for `probDualFramePotential`. -/
theorem probDualFramePotential_eq_integral_prod {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    probDualFramePotential μ ν = ∫ z, ⟪z.1, z.2⟫_ℝ ^ 2 ∂(μ.prod ν) := by
  rw [probDualFramePotential_def, integral_prod_symm _ (integrable_inner_sq_prod hμ hν)]

/-- Swapped-order Fubini formula for `probDualFramePotential`. -/
theorem probDualFramePotential_eq_integral_swap {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    probDualFramePotential μ ν = ∫ x, ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂ν ∂μ := by
  rw [probDualFramePotential_eq_integral_prod hμ hν,
    integral_prod _ (integrable_inner_sq_prod hμ hν)]

/-- Symmetry of `probDualFramePotential` in its two arguments. -/
theorem probDualFramePotential_comm {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    probDualFramePotential μ ν = probDualFramePotential ν μ := by
  rw [probDualFramePotential_eq_integral_swap hμ hν, probDualFramePotential_def]
  simp_rw [real_inner_comm]

/-- Integrability of `y ↦ ⟪y, probFrameOp μ y⟫_ℝ` with respect to $\nu \in \mathcal{P}_2(E)$
when $\mu \in \mathcal{P}_2(E)$. -/
theorem integrable_inner_probFrameOp [CompleteSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    Integrable (fun y : E ↦ ⟪y, probFrameOp μ y⟫_ℝ) ν := by
  have hint : Integrable (fun y : E ↦ ∫ x, ⟪x, y⟫_ℝ ^ 2 ∂μ) ν :=
    (integrable_inner_sq_prod hμ hν).integral_prod_right
  refine hint.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [inner_probFrameOp_self hμ y]
  simp_rw [real_inner_comm]

/-- Pushforward formula for `probDualFramePotential μ (μ.map T)`. -/
theorem probDualFramePotential_map [CompleteSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) {T : E → E} (hT : Measurable T) :
    probDualFramePotential μ (μ.map T) = ∫ y, ∫ x, ⟪x, T y⟫_ℝ ^ 2 ∂μ ∂μ := by
  rw [probDualFramePotential_def]
  have hcont : Continuous (fun y : E ↦ ∫ x, ⟪x, y⟫_ℝ ^ 2 ∂μ) := by
    have hfun : (fun y : E ↦ ∫ x, ⟪x, y⟫_ℝ ^ 2 ∂μ) = fun y ↦ ⟪y, probFrameOp μ y⟫_ℝ := by
      ext y
      rw [inner_probFrameOp_self hμ y]
      simp_rw [real_inner_comm]
    rw [hfun]
    exact continuous_inner.comp (continuous_id.prodMk (probFrameOp μ).continuous)
  exact integral_map hT.aemeasurable hcont.aestronglyMeasurable

/-- Quadratic-form formula `PDFP_μ(ν) = ∫ y, ⟪y, S_μ y⟫_ℝ ∂ν`. -/
theorem probDualFramePotential_eq_integral_inner_probFrameOp [CompleteSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    probDualFramePotential μ ν = ∫ y, ⟪y, probFrameOp μ y⟫_ℝ ∂ν := by
  rw [probDualFramePotential_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [inner_probFrameOp_self hμ y]
  simp_rw [real_inner_comm]

/-- Connection between `probDualFramePotentialENN 2` and `probDualFramePotential`. -/
theorem probDualFramePotentialENN_two_eq {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    probDualFramePotentialENN 2 μ ν = ENNReal.ofReal (probDualFramePotential μ ν) := by
  rw [probDualFramePotentialENN_def, probDualFramePotential_eq_integral_prod hμ hν]
  have hcongr : ∫⁻ z, ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ (2 : ℝ)) ∂(μ.prod ν) =
      ∫⁻ z, ENNReal.ofReal (⟪z.1, z.2⟫_ℝ ^ 2) ∂(μ.prod ν) := by
    refine lintegral_congr fun z ↦ ?_
    rw [Real.rpow_two, sq_abs]
  rw [hcongr]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_inner_sq_prod hμ hν)
    (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

end PotentialProperties

end Potentials

section FiniteFrames

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A finite family $\{f_i\}_{i \in \iota}$ in a complex inner product space $H$ is a
**finite frame** if there exist $0 < A \le B$ with
$A \lVert x \rVert^2 \le \sum_i \lvert \langle f_i, x \rangle \rvert^2 \le B \lVert x \rVert^2$
for all $x \in H$. -/
def IsFiniteFrame (f : ι → H) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
    ∀ x : H, A * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪f i, x⟫_ℂ‖ ^ 2 ∧ ∑ i, ‖⟪f i, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2

/-- Definitional equation for `IsFiniteFrame`. -/
theorem isFiniteFrame_def (f : ι → H) :
    IsFiniteFrame f =
      (∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
        ∀ x : H, A * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪f i, x⟫_ℂ‖ ^ 2 ∧
          ∑ i, ‖⟪f i, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2) := by
  rfl

/-- Unfolding characterization of `IsFiniteFrame`. -/
@[simp]
theorem isFiniteFrame_iff (f : ι → H) :
    IsFiniteFrame f ↔
      ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
        ∀ x : H, A * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪f i, x⟫_ℂ‖ ^ 2 ∧
          ∑ i, ‖⟪f i, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  rfl

/-- A finite family $\{g_j\}_{j \in \iota}$ is a **finite dual frame** of $\{f_i\}_{i \in \iota}$
if every $x \in H$ satisfies the reconstruction formula
$x = \sum_i \langle g_i, x \rangle f_i$. -/
def IsFiniteDualFrame (f g : ι → H) : Prop :=
  IsFiniteFrame f ∧ ∀ x : H, ∑ i, ⟪g i, x⟫_ℂ • f i = x

/-- Definitional equation for `IsFiniteDualFrame`. -/
theorem isFiniteDualFrame_def (f g : ι → H) :
    IsFiniteDualFrame f g = (IsFiniteFrame f ∧ ∀ x : H, ∑ i, ⟪g i, x⟫_ℂ • f i = x) := by
  rfl

/-- Unfolding characterization of `IsFiniteDualFrame`. -/
@[simp]
theorem isFiniteDualFrame_iff (f g : ι → H) :
    IsFiniteDualFrame f g ↔ IsFiniteFrame f ∧ ∀ x : H, ∑ i, ⟪g i, x⟫_ℂ • f i = x := by
  rfl

/-- The **finite dual frame potential**
$\mathrm{DFP}(\{f_i\}, \{g_j\}) = \sum_{i, j} \lvert \langle f_i, g_j \rangle \rvert^2$. -/
def finiteDualFramePotential (f g : ι → H) : ℝ :=
  ∑ i, ∑ j, ‖⟪f i, g j⟫_ℂ‖ ^ 2

/-- Definitional equation for `finiteDualFramePotential`. -/
theorem finiteDualFramePotential_def (f g : ι → H) :
    finiteDualFramePotential f g = ∑ i, ∑ j, ‖⟪f i, g j⟫_ℂ‖ ^ 2 := by
  rfl

end FiniteFrames

section HyperplaneProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection $\pi_{x^\perp} : E \to E$ onto the orthogonal complement
$x^\perp = (\mathbb{R} \cdot x)^\perp$ of a vector $x \in E$. -/
def hyperplaneProj (x : E) : E →L[ℝ] E :=
  (Submodule.span ℝ ({x} : Set E))ᗮ.subtypeL.comp
    (Submodule.orthogonalProjectionOnto (Submodule.span ℝ ({x} : Set E))ᗮ)

/-- Definitional equation for `hyperplaneProj`. -/
theorem hyperplaneProj_def (x : E) :
    hyperplaneProj x =
      (Submodule.span ℝ ({x} : Set E))ᗮ.subtypeL.comp
        (Submodule.orthogonalProjectionOnto (Submodule.span ℝ ({x} : Set E))ᗮ) := by
  rfl

/-- Every vector in the range of `hyperplaneProj x` is orthogonal to `x`. -/
@[simp]
theorem inner_hyperplaneProj_eq_zero (x y : E) :
    ⟪x, hyperplaneProj x y⟫_ℝ = 0 := by
  rw [hyperplaneProj_def]
  have hmem : (Submodule.orthogonalProjectionOnto (Submodule.span ℝ ({x} : Set E))ᗮ y : E) ∈
      (Submodule.span ℝ ({x} : Set E))ᗮ :=
    (Submodule.orthogonalProjectionOnto (Submodule.span ℝ ({x} : Set E))ᗮ y).property
  rw [Submodule.mem_orthogonal] at hmem
  exact hmem x (Submodule.subset_span (Set.mem_singleton x))

/-- Explicit formula $\pi_{x^\perp}(y) = y - \langle x, y \rangle x$ for unit vectors
$\lVert x \rVert = 1$. -/
theorem hyperplaneProj_apply_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) (y : E) :
    hyperplaneProj x y = y - ⟪x, y⟫_ℝ • x := by
  set K := (Submodule.span ℝ ({x} : Set E))ᗮ
  have hmem : y - ⟪x, y⟫_ℝ • x ∈ K := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hx]
    ring
  have horth : ⟪x, y⟫_ℝ • x ∈ Kᗮ :=
    Submodule.le_orthogonal_orthogonal _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_singleton x)))
  have hdecomp : y = (y - ⟪x, y⟫_ℝ • x) + ⟪x, y⟫_ℝ • x := (sub_add_cancel y _).symm
  have h1 : Submodule.orthogonalProjectionOnto K (y - ⟪x, y⟫_ℝ • x) = ⟨y - ⟪x, y⟫_ℝ • x, hmem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y - ⟪x, y⟫_ℝ • x, hmem⟩
  have h2 : Submodule.orthogonalProjectionOnto K (⟪x, y⟫_ℝ • x) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth
  rw [hyperplaneProj_def, ContinuousLinearMap.comp_apply]
  change (Submodule.orthogonalProjectionOnto K y : E) = y - ⟪x, y⟫_ℝ • x
  conv_lhs => rw [hdecomp]
  rw [map_add, h1, h2, add_zero]

/-- Distance from `y` to `hyperplaneProj x y` equals `|⟪x, y⟫_ℝ|` when `‖x‖ = 1`. -/
theorem norm_sub_hyperplaneProj_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) (y : E) :
    ‖y - hyperplaneProj x y‖ = |⟪x, y⟫_ℝ| := by
  rw [hyperplaneProj_apply_of_norm_eq_one hx, sub_sub_cancel, norm_smul, Real.norm_eq_abs, hx,
    mul_one]

end HyperplaneProjection

end Papers.arxiv_2502_17760
