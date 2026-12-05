/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.MeasureTheory.Integral.Measurable

/-!
# Definitions and Core Infrastructure for Time-Delayed Leader-Follower Opinion Dynamics

Core definitions and foundational APIs for the time-delayed Hegselmann--Krause leader-follower
model on `EuclideanSpace ℝ (Fin d)` (arXiv:2508.08157):

1. **History clamping and radial closed-ball retraction**: `historyClamp` and
   `radialRetract` (`1`-Lipschitz closed-ball retraction).
2. **Interaction weight kernels**: `IsWeightKernel`,
   `IsLipWeightKernel`, `kernelInfNorm`,
   `kernelBound`, `ballKernelMin`, and
   `kernelMinBound`.
3. **Delayed particle system and diameters**: `particleLeaderRHS`,
   `particleFollowerRHS`, `IsParticleSol`,
   `IsLeaderSolOn`, `finDiam`, `finCrossDiam`,
   `pairWindowDist`, `finWindowRadius`,
   `particleDiam`, `particleWindowDiam`,
   `leaderWindowDiam`, `particleInitRadius`, and
   `leaderInitRadius`.
4. **Mean-field equations and continuity bridges**: `caseOneVel`,
   `caseTwoLeaderVel`, `caseTwoFollowerVel`,
   `IsCharacteristicFlow`, `IsMeasureContinuitySol`,
   `IsCaseOneSol`, `IsCaseTwoSol`,
   `measurable_toMeasure_of_continuous`,
   `IsMeasureContinuitySol.toTauCetiIsContinuityEquation`, and
   `isMeasureContinuitySol_of_isContinuityEquation`.

## Main declarations

* `historyClamp`, `radialRetract`,
  `lipschitzWith_one_radialRetract`.
* `IsWeightKernel`, `IsLipWeightKernel`,
  `kernelBound`, `kernelMinBound`.
* `IsParticleSol`, `IsLeaderSolOn`,
  `particleDiam`, `particleWindowDiam`.
* `IsMeasureContinuitySol`, `IsCaseOneSol`,
  `IsCaseTwoSol`, `IsCharacteristicFlow`.
* `IsMeasureContinuitySol.toTauCetiIsContinuityEquation`,
  `isMeasureContinuitySol_of_isContinuityEquation`.

## Source correspondence

* Section 1 (`\label{sec1}`): `\eqref{eqA}`, `\eqref{weight}`, `\eqref{ic1A}`, `\eqref{ic2A}`,
  Definition `\ref{def'}` (`\eqref{diameter}`, `D_n`), `\eqref{pde1}`, `\eqref{flux1}`,
  `\eqref{pde2}`, `\eqref{init2}`, `\eqref{flux2}`, `\eqref{flux3}`, Section 1 support diameters
  (`d^ν`, `d^{μ,ν}`, `D_0^ν`, `D_0^{μ,ν}`), Definition `\ref{push}`, Definition `\ref{solution}`
  (`\eqref{measure}`).
* Section 2 (`\label{sec2}`): `\eqref{K}`, `C_0`, Remark `\ref{2.5}`, `\eqref{Lambda}`.
* Section 3 (`\label{sec3}`): `C_0^y`.
* Section 4 (`\label{sec4}`): empirical measures `g_s^N`, `\nu_t^N`, `\bar \mu_t^m`.

## Formalization Notes

None in this module (see `Papers/arxiv-2508.08157/README.md` for downstream notes and
counterexamples).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. History Clamping and Radial Closed-Ball Retraction -/

section RetractAndClamp

/-- Clamps a time coordinate `s : ℝ` into the interval `[-τ₀, 0]` for continuous delay
extension. -/
def historyClamp (τ₀ s : ℝ) : ℝ :=
  max (-τ₀) (min s 0)

/-- Definitional unfolding of `historyClamp`. -/
theorem historyClamp_def (τ₀ s : ℝ) : historyClamp τ₀ s = max (-τ₀) (min s 0) :=
  rfl

@[grind =]
theorem historyClamp_apply (τ₀ s : ℝ) : historyClamp τ₀ s = max (-τ₀) (min s 0) :=
  rfl

/-- Clamping into `[-τ₀, 0]` lands inside `Icc (-τ₀) 0` whenever `0 ≤ τ₀`. -/
theorem historyClamp_mem_Icc {τ₀ : ℝ} (hτ : 0 ≤ τ₀) (s : ℝ) :
    historyClamp τ₀ s ∈ Icc (-τ₀) 0 := by
  rw [historyClamp_def]
  exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr hτ) (min_le_right _ _)⟩

/-- `historyClamp` fixes every `s ∈ Icc (-τ₀) 0`. -/
@[simp, grind =]
theorem historyClamp_eq_self {τ₀ s : ℝ} (hs : s ∈ Icc (-τ₀) 0) :
    historyClamp τ₀ s = s := by
  rw [historyClamp_def, min_eq_left hs.2, max_eq_right hs.1]

/-- Continuity of `historyClamp τ₀`. -/
theorem continuous_historyClamp (τ₀ : ℝ) : Continuous (historyClamp τ₀) := by
  rw [show historyClamp τ₀ = fun s ↦ max (-τ₀) (min s 0) from funext (historyClamp_def τ₀)]
  fun_prop

/-- Radial retraction onto the closed ball `closedBall 0 R`. -/
def radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Definitional unfolding of `radialRetract`. -/
theorem radialRetract_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) :
    radialRetract R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x :=
  rfl

/-- On `closedBall 0 R`, `radialRetract R` acts as the identity. -/
@[simp, grind =]
theorem radialRetract_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialRetract R x = x := by
  rw [radialRetract_def]
  exact ite_eq_left_iff.2 fun hn ↦ False.elim (hn hx)

/-- For `0 ≤ R`, `radialRetract R x` has norm at most `R`. -/
theorem norm_radialRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialRetract R x‖ ≤ R := by
  rw [radialRetract_def]
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- For `0 ≤ R`, `radialRetract R` maps into `closedBall 0 R`. -/
theorem mem_closedBall_radialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : radialRetract R x ∈ closedBall (0 : E) R := by
  rw [mem_closedBall_zero_iff]
  exact norm_radialRetract_le hR x

private lemma norm_smul_sub_le_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {x y : E} (hx : R < ‖x‖) (hy : ‖y‖ ≤ R) :
    ‖(R / ‖x‖) • x - y‖ ≤ ‖x - y‖ := by
  have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR hx
  set c : ℝ := R / ‖x‖
  have hc0 : 0 ≤ c := div_nonneg hR hxpos.le
  have hc1 : c < 1 := (div_lt_one hxpos).2 hx
  have hdiff :
      ‖x - y‖ ^ 2 - ‖c • x - y‖ ^ 2 =
        (1 - c) * ((1 + c) * ‖x‖ ^ 2 - 2 * inner ℝ x y) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hc0,
      real_inner_smul_left]
    ring
  have hinner : inner ℝ x y ≤ c * ‖x‖ ^ 2 := by
    calc inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
      _ = c * ‖x‖ ^ 2 := by simp only [c]; field_simp [hxpos.ne']
  have hnonneg : 0 ≤ ‖x - y‖ ^ 2 - ‖c • x - y‖ ^ 2 := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.2 hc1.le) (by nlinarith [sq_nonneg ‖x‖])
  nlinarith [norm_nonneg (c • x - y), norm_nonneg (x - y)]

private lemma norm_smul_sub_smul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {x y : E} (hx : R < ‖x‖) (hy : R < ‖y‖) :
    ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
  have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR hx
  have hypos : 0 < ‖y‖ := lt_of_le_of_lt hR hy
  have hsq :
      ‖x - y‖ ^ 2 - ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖ ^ 2 =
        (‖x‖ - ‖y‖) ^ 2 +
          2 * (‖x‖ * ‖y‖ - R ^ 2) * (1 - inner ℝ x y / (‖x‖ * ‖y‖)) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR hxpos.le),
      Real.norm_of_nonneg (div_nonneg hR hypos.le),
      real_inner_smul_left, real_inner_smul_right]
    field_simp [hxpos.ne', hypos.ne']
    ring
  have hcs : inner ℝ x y / (‖x‖ * ‖y‖) ≤ 1 :=
    (div_le_one (mul_pos hxpos hypos)).2 (real_inner_le_norm x y)
  have hmul : R ^ 2 ≤ ‖x‖ * ‖y‖ := by nlinarith
  have hge : ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg (sub_nonneg.2 hmul) (sub_nonneg.2 hcs)]
  nlinarith [norm_nonneg ((R / ‖x‖) • x - (R / ‖y‖) • y), norm_nonneg (x - y)]

/-- On any real inner product space, `radialRetract R` is `1`-Lipschitz whenever
`0 ≤ R`. -/
theorem lipschitzWith_one_radialRetract {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (radialRetract (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, radialRetract_def, radialRetract_def]
  split_ifs with hx hy hy
  · exact le_rfl
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact norm_smul_sub_le_of_le hR (lt_of_not_ge hy) hx
  · exact norm_smul_sub_le_of_le hR (lt_of_not_ge hx) hy
  · exact norm_smul_sub_smul_le hR (lt_of_not_ge hx) (lt_of_not_ge hy)

/-- Continuity of `radialRetract R` on a real inner product space for `0 ≤ R`. -/
theorem continuous_radialRetract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : Continuous (radialRetract (E := E) R) :=
  (lipschitzWith_one_radialRetract hR).continuous

end RetractAndClamp

/-! ### 2. Interaction Weight Kernels and Uniform Bounds -/

section WeightKernels

variable {d : ℕ}

/-- An interaction kernel on `ℝ^d × ℝ^d` that is continuous, strictly positive, and uniformly
bounded above. -/
def IsWeightKernel (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous (uncurry w) ∧ (∀ x y, 0 < w x y) ∧ ∃ M : ℝ, ∀ x y, w x y ≤ M

/-- Definitional unfolding of `IsWeightKernel`. -/
theorem isWeightKernel_def (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeightKernel w =
      (Continuous (uncurry w) ∧ (∀ x y, 0 < w x y) ∧ ∃ M : ℝ, ∀ x y, w x y ≤ M) :=
  rfl

@[simp, grind =]
theorem isWeightKernel_iff (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeightKernel w ↔
      Continuous (uncurry w) ∧ (∀ x y, 0 < w x y) ∧ ∃ M : ℝ, ∀ x y, w x y ≤ M :=
  Iff.rfl

/-- Continuity extracted from `IsWeightKernel`. -/
theorem IsWeightKernel.continuous {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeightKernel w) : Continuous (uncurry w) :=
  hw.1

/-- Strict positivity extracted from `IsWeightKernel`. -/
theorem IsWeightKernel.pos {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeightKernel w) (x y : EuclideanSpace ℝ (Fin d)) : 0 < w x y :=
  hw.2.1 x y

/-- Upper boundedness of the range extracted from `IsWeightKernel`. -/
theorem IsWeightKernel.bddAbove {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeightKernel w) : BddAbove (Set.range (uncurry w)) := by
  obtain ⟨M, hM⟩ := hw.2.2
  exact ⟨M, forall_mem_range.2 fun p ↦ hM p.1 p.2⟩

/-- An interaction kernel on `ℝ^d × ℝ^d` that is globally `L`-Lipschitz, strictly positive, and
uniformly bounded above. -/
def IsLipWeightKernel (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : ℝ≥0) : Prop :=
  LipschitzWith L (uncurry w) ∧ (∀ x y, 0 < w x y) ∧ ∃ M : ℝ, ∀ x y, w x y ≤ M

/-- Definitional unfolding of `IsLipWeightKernel`. -/
theorem isLipWeightKernel_def (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : ℝ≥0) :
    IsLipWeightKernel w L =
      (LipschitzWith L (uncurry w) ∧ (∀ x y, 0 < w x y) ∧ ∃ M : ℝ, ∀ x y, w x y ≤ M) :=
  rfl

@[simp, grind =]
theorem isLipWeightKernel_iff (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : ℝ≥0) :
    IsLipWeightKernel w L ↔
      LipschitzWith L (uncurry w) ∧ (∀ x y, 0 < w x y) ∧ ∃ M : ℝ, ∀ x y, w x y ≤ M :=
  Iff.rfl

/-- Every `IsLipWeightKernel` is an `IsWeightKernel`. -/
theorem IsLipWeightKernel.isWeightKernel
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hw : IsLipWeightKernel w L) : IsWeightKernel w :=
  ⟨hw.1.continuous, hw.2.1, hw.2.2⟩

/-- Lipschitz difference bound `|w x₁ y₁ - w x₂ y₂| ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)`. -/
theorem IsLipWeightKernel.abs_sub_le
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hw : IsLipWeightKernel w L) (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    |w x₁ y₁ - w x₂ y₂| ≤ (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have h := hw.1.dist_le_mul (x₁, y₁) (x₂, y₂)
  change |w x₁ y₁ - w x₂ y₂| ≤ (L : ℝ) * max (dist x₁ x₂) (dist y₁ y₂) at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  rw [dist_eq_norm, dist_eq_norm]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- Uniform supremum norm `‖w‖_{L^∞} = sup_{(x, y)} |w(x, y)|` of a weight kernel. -/
def kernelInfNorm (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup (Set.range (uncurry fun x y ↦ |w x y|))

/-- Definitional unfolding of `kernelInfNorm`. -/
theorem kernelInfNorm_def (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelInfNorm w = sSup (Set.range (uncurry fun x y ↦ |w x y|)) :=
  rfl

/-- Nonnegativity of `kernelInfNorm`. -/
theorem kernelInfNorm_nonneg (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ kernelInfNorm w :=
  Real.sSup_nonneg <| forall_mem_range.2 fun _ ↦ abs_nonneg _

/-- Upper bound `|w x y| ≤ kernelInfNorm w` for any weight kernel. -/
theorem abs_le_kernelInfNorm {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeightKernel w) (x y : EuclideanSpace ℝ (Fin d)) :
    |w x y| ≤ kernelInfNorm w := by
  obtain ⟨M, hM⟩ := hw.2.2
  have hbdd : BddAbove (Set.range (uncurry fun x y ↦ |w x y|)) :=
    ⟨M, forall_mem_range.2 fun p ↦ by
      rw [uncurry_apply_pair, abs_of_pos (hw.pos p.1 p.2)]
      exact hM _ _⟩
  exact le_csSup hbdd ⟨(x, y), rfl⟩

/-- Positivity of `kernelInfNorm` for a weight kernel. -/
theorem kernelInfNorm_pos {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeightKernel w) : 0 < kernelInfNorm w :=
  (hw.pos 0 0).trans_le ((le_abs_self _).trans (abs_le_kernelInfNorm hw 0 0))

/-- Combined uniform kernel bound `K := max {‖ψ‖_{L^∞}, ‖φ‖_{L^∞}, ‖ρ‖_{L^∞}}`. -/
def kernelBound (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  max (kernelInfNorm ψ) (max (kernelInfNorm φ) (kernelInfNorm ρ))

/-- Definitional unfolding of `kernelBound`. -/
theorem kernelBound_def (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelBound ψ φ ρ = max (kernelInfNorm ψ) (max (kernelInfNorm φ) (kernelInfNorm ρ)) :=
  rfl

/-- Nonnegativity of `kernelBound`. -/
theorem kernelBound_nonneg (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ kernelBound ψ φ ρ :=
  le_max_of_le_left (kernelInfNorm_nonneg ψ)

/-- Strict positivity of `kernelBound` when `ψ` is a weight kernel. -/
theorem kernelBound_pos {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) : 0 < kernelBound ψ φ ρ :=
  (kernelInfNorm_pos hψ).trans_le (le_max_left _ _)

/-- Upper bound `ψ x y ≤ kernelBound ψ φ ρ`. -/
theorem le_kernelBound_left {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (x y : EuclideanSpace ℝ (Fin d)) :
    ψ x y ≤ kernelBound ψ φ ρ :=
  (le_abs_self _).trans ((abs_le_kernelInfNorm hψ x y).trans (le_max_left _ _))

/-- Upper bound `φ x y ≤ kernelBound ψ φ ρ`. -/
theorem le_kernelBound_mid {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsWeightKernel φ) (x y : EuclideanSpace ℝ (Fin d)) :
    φ x y ≤ kernelBound ψ φ ρ :=
  (le_abs_self _).trans ((abs_le_kernelInfNorm hφ x y).trans
    ((le_max_left _ _).trans (le_max_right _ _)))

/-- Upper bound `ρ x y ≤ kernelBound ψ φ ρ`. -/
theorem le_kernelBound_right {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsWeightKernel ρ) (x y : EuclideanSpace ℝ (Fin d)) :
    ρ x y ≤ kernelBound ψ φ ρ :=
  (le_abs_self _).trans ((abs_le_kernelInfNorm hρ x y).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

/-- Minimum of a weight kernel `w` over `closedBall 0 R ×ˢ closedBall 0 R`. -/
def ballKernelMin (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ) : ℝ :=
  sInf (uncurry w '' (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ closedBall 0 R))

/-- Definitional unfolding of `ballKernelMin`. -/
theorem ballKernelMin_def (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (R : ℝ) :
    ballKernelMin w R =
      sInf (uncurry w '' (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ closedBall 0 R)) :=
  rfl

/-- Strict positivity of `ballKernelMin` on `closedBall 0 R` for `0 ≤ R`. -/
theorem ballKernelMin_pos {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeightKernel w) {R : ℝ} (hR : 0 ≤ R) : 0 < ballKernelMin w R := by
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    closedBall 0 R ×ˢ closedBall 0 R
  have hcomp : IsCompact (uncurry w '' S) :=
    ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)).image hw.continuous
  have hne : (uncurry w '' S).Nonempty :=
    ⟨w 0 0, (0, 0), ⟨mem_closedBall_self hR, mem_closedBall_self hR⟩, rfl⟩
  obtain ⟨⟨x, y⟩, _, hmin⟩ := hcomp.sInf_mem hne
  rw [ballKernelMin_def, ← hmin]
  exact hw.pos x y

/-- Lower bound `ballKernelMin w R ≤ w x y` for `‖x‖ ≤ R` and `‖y‖ ≤ R`. -/
theorem ballKernelMin_le {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeightKernel w) {R : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : ballKernelMin w R ≤ w x y := by
  have hcomp : IsCompact (uncurry w ''
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ closedBall 0 R)) :=
    ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)).image hw.continuous
  refine csInf_le hcomp.bddBelow ⟨(x, y), ?_, rfl⟩
  exact ⟨mem_closedBall_zero_iff.2 hx, mem_closedBall_zero_iff.2 hy⟩

/-- Minimum lower bound `Λ := min {ψ₀, φ₀, ρ₀}` on `closedBall 0 R ×ˢ closedBall 0 R`. -/
def kernelMinBound (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (R : ℝ) : ℝ :=
  min (ballKernelMin ψ R) (min (ballKernelMin φ R) (ballKernelMin ρ R))

/-- Definitional unfolding of `kernelMinBound`. -/
theorem kernelMinBound_def (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (R : ℝ) :
    kernelMinBound ψ φ ρ R =
      min (ballKernelMin ψ R) (min (ballKernelMin φ R) (ballKernelMin ρ R)) :=
  rfl

/-- Positivity of `kernelMinBound` for `0 ≤ R`. -/
theorem kernelMinBound_pos {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {R : ℝ} (hR : 0 ≤ R) : 0 < kernelMinBound ψ φ ρ R := by
  rw [kernelMinBound_def]
  exact lt_min (ballKernelMin_pos hψ hR)
    (lt_min (ballKernelMin_pos hφ hR) (ballKernelMin_pos hρ hR))

/-- Comparison `kernelMinBound ψ φ ρ R ≤ kernelBound ψ φ ρ` whenever `0 ≤ R`. -/
theorem kernelMinBound_le_kernelBound
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) {R : ℝ} (hR : 0 ≤ R) :
    kernelMinBound ψ φ ρ R ≤ kernelBound ψ φ ρ := by
  rw [kernelMinBound_def]
  exact (min_le_left _ _).trans
    ((ballKernelMin_le hψ (by simp [hR]) (by simp [hR])).trans (le_kernelBound_left hψ 0 0))

end WeightKernels

/-! ### 3. Delayed Particle System and Diameter Functionals -/

section ParticleSystem

variable {d m N : ℕ}

/-- Leader velocity field in the coupled time-delayed particle system. -/
def particleLeaderRHS (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (i : Fin m) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ((m : ℝ)⁻¹) • ∑ j : Fin m, ψ (y i t) (y j (t - τ₁)) • (y j (t - τ₁) - y i t)

/-- Definitional unfolding of `particleLeaderRHS`. -/
theorem particleLeaderRHS_def (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin m) (t : ℝ) :
    particleLeaderRHS ψ τ₁ y i t =
      ((m : ℝ)⁻¹) • ∑ j : Fin m, ψ (y i t) (y j (t - τ₁)) • (y j (t - τ₁) - y i t) :=
  rfl

@[simp, grind =]
theorem particleLeaderRHS_apply (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin m) (t : ℝ) :
    particleLeaderRHS ψ τ₁ y i t =
      ((m : ℝ)⁻¹) • ∑ j : Fin m, ψ (y i t) (y j (t - τ₁)) • (y j (t - τ₁) - y i t) :=
  rfl

/-- Follower velocity field in the coupled time-delayed particle system. -/
def particleFollowerRHS (φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ)⁻¹) • ∑ j : Fin N, φ (x i t) (x j (t - τ₂)) • (x j (t - τ₂) - x i t) +
    ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ (x i t) (y j (t - τ₁)) • (y j (t - τ₁) - x i t)

/-- Definitional unfolding of `particleFollowerRHS`. -/
theorem particleFollowerRHS_def (φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (t : ℝ) :
    particleFollowerRHS φ ρ τ₁ τ₂ y x i t =
      ((N : ℝ)⁻¹) • ∑ j : Fin N, φ (x i t) (x j (t - τ₂)) • (x j (t - τ₂) - x i t) +
        ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ (x i t) (y j (t - τ₁)) • (y j (t - τ₁) - x i t) :=
  rfl

@[simp, grind =]
theorem particleFollowerRHS_apply (φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (t : ℝ) :
    particleFollowerRHS φ ρ τ₁ τ₂ y x i t =
      ((N : ℝ)⁻¹) • ∑ j : Fin N, φ (x i t) (x j (t - τ₂)) • (x j (t - τ₂) - x i t) +
        ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ (x i t) (y j (t - τ₁)) • (y j (t - τ₁) - x i t) :=
  rfl

/-- Classical global-in-time solution predicate for the delayed leader-follower particle system with
initial histories on `[-max τ₁ τ₂, 0]`. -/
def IsParticleSol (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ContinuousOn (y i) (Ici (-max τ₁ τ₂))) ∧
  (∀ i, ContinuousOn (x i) (Ici (-max τ₁ τ₂))) ∧
  (∀ i, ∀ t > 0, HasDerivAt (y i) (particleLeaderRHS ψ τ₁ y i t) t) ∧
  (∀ i, ∀ t > 0, HasDerivAt (x i) (particleFollowerRHS φ ρ τ₁ τ₂ y x i t) t) ∧
  (∀ i, ∀ t ∈ Icc (-max τ₁ τ₂) 0, y i t = y₀ i t) ∧
  (∀ i, ∀ t ∈ Icc (-max τ₁ τ₂) 0, x i t = x₀ i t)

/-- Definitional unfolding of `IsParticleSol`. -/
theorem isParticleSol_def (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x =
      ((∀ i, ContinuousOn (y i) (Ici (-max τ₁ τ₂))) ∧
      (∀ i, ContinuousOn (x i) (Ici (-max τ₁ τ₂))) ∧
      (∀ i, ∀ t > 0, HasDerivAt (y i) (particleLeaderRHS ψ τ₁ y i t) t) ∧
      (∀ i, ∀ t > 0, HasDerivAt (x i) (particleFollowerRHS φ ρ τ₁ τ₂ y x i t) t) ∧
      (∀ i, ∀ t ∈ Icc (-max τ₁ τ₂) 0, y i t = y₀ i t) ∧
      (∀ i, ∀ t ∈ Icc (-max τ₁ τ₂) 0, x i t = x₀ i t)) :=
  rfl

@[simp, grind =]
theorem isParticleSol_iff (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x ↔
      (∀ i, ContinuousOn (y i) (Ici (-max τ₁ τ₂))) ∧
      (∀ i, ContinuousOn (x i) (Ici (-max τ₁ τ₂))) ∧
      (∀ i, ∀ t > 0, HasDerivAt (y i) (particleLeaderRHS ψ τ₁ y i t) t) ∧
      (∀ i, ∀ t > 0, HasDerivAt (x i) (particleFollowerRHS φ ρ τ₁ τ₂ y x i t) t) ∧
      (∀ i, ∀ t ∈ Icc (-max τ₁ τ₂) 0, y i t = y₀ i t) ∧
      (∀ i, ∀ t ∈ Icc (-max τ₁ τ₂) 0, x i t = x₀ i t) :=
  Iff.rfl

/-- Leader delay-ODE solution predicate on `[-τ₁, T)` for the hybrid mean-field model. -/
def IsLeaderSolOn (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ContinuousOn (y i) (Ico (-τ₁) T)) ∧
  (∀ i, ∀ t ∈ Ico 0 T, HasDerivWithinAt (y i) (particleLeaderRHS ψ τ₁ y i t) (Ici 0) t) ∧
  (∀ i, ∀ t ∈ Icc (-τ₁) 0, y i t = y₀ i t)

/-- Definitional unfolding of `IsLeaderSolOn`. -/
theorem isLeaderSolOn_def (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLeaderSolOn ψ τ₁ y₀ T y =
      ((∀ i, ContinuousOn (y i) (Ico (-τ₁) T)) ∧
      (∀ i, ∀ t ∈ Ico 0 T, HasDerivWithinAt (y i) (particleLeaderRHS ψ τ₁ y i t) (Ici 0) t) ∧
      (∀ i, ∀ t ∈ Icc (-τ₁) 0, y i t = y₀ i t)) :=
  rfl

@[simp, grind =]
theorem isLeaderSolOn_iff (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLeaderSolOn ψ τ₁ y₀ T y ↔
      (∀ i, ContinuousOn (y i) (Ico (-τ₁) T)) ∧
      (∀ i, ∀ t ∈ Ico 0 T, HasDerivWithinAt (y i) (particleLeaderRHS ψ τ₁ y i t) (Ici 0) t) ∧
      (∀ i, ∀ t ∈ Icc (-τ₁) 0, y i t = y₀ i t) :=
  Iff.rfl

/-- Diameter of a finite agent family `f : α → E`. -/
def finDiam {α E : Type*} [NormedAddCommGroup E] (f : α → E) : ℝ :=
  sSup { r : ℝ | ∃ i j : α, r = ‖f i - f j‖ }

/-- Definitional unfolding of `finDiam`. -/
theorem finDiam_def {α E : Type*} [NormedAddCommGroup E] (f : α → E) :
    finDiam f = sSup { r : ℝ | ∃ i j : α, r = ‖f i - f j‖ } :=
  rfl

/-- Maximum pairwise distance between two agent families `f : α → E` and `g : β → E`. -/
def finCrossDiam {α β E : Type*} [NormedAddCommGroup E] (f : α → E) (g : β → E) : ℝ :=
  sSup { r : ℝ | ∃ (i : α) (j : β), r = ‖f i - g j‖ }

/-- Definitional unfolding of `finCrossDiam`. -/
theorem finCrossDiam_def {α β E : Type*} [NormedAddCommGroup E] (f : α → E) (g : β → E) :
    finCrossDiam f g = sSup { r : ℝ | ∃ (i : α) (j : β), r = ‖f i - g j‖ } :=
  rfl

/-- Maximum pairwise distance `sup_{i, j, s ∈ S, t ∈ T} ‖f i s - g j t‖`. -/
def pairWindowDist {α β E : Type*} [NormedAddCommGroup E]
    (f : α → ℝ → E) (g : β → ℝ → E) (S T : Set ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (i : α) (j : β) (s : ℝ) (_ : s ∈ S) (t : ℝ) (_ : t ∈ T),
    r = ‖f i s - g j t‖ }

/-- Definitional unfolding of `pairWindowDist`. -/
theorem pairWindowDist_def {α β E : Type*} [NormedAddCommGroup E]
    (f : α → ℝ → E) (g : β → ℝ → E) (S T : Set ℝ) :
    pairWindowDist f g S T =
      sSup { r : ℝ | ∃ (i : α) (j : β) (s : ℝ) (_ : s ∈ S) (t : ℝ) (_ : t ∈ T),
        r = ‖f i s - g j t‖ } :=
  rfl

/-- Maximum norm `sup_{i, s ∈ S} ‖f i s‖` over an index type and time set. -/
def finWindowRadius {α E : Type*} [NormedAddCommGroup E] (f : α → ℝ → E) (S : Set ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (i : α) (s : ℝ) (_ : s ∈ S), r = ‖f i s‖ }

/-- Definitional unfolding of `finWindowRadius`. -/
theorem finWindowRadius_def {α E : Type*} [NormedAddCommGroup E]
    (f : α → ℝ → E) (S : Set ℝ) :
    finWindowRadius f S = sSup { r : ℝ | ∃ (i : α) (s : ℝ) (_ : s ∈ S), r = ‖f i s‖ } :=
  rfl

/-- Instantaneous global opinion diameter `d(t)` across followers and leaders at time `t`. -/
def particleDiam (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  max (finDiam fun i ↦ x i t)
    (max (finDiam fun i ↦ y i t) (finCrossDiam (fun i ↦ y i t) (fun j ↦ x j t)))

/-- Definitional unfolding of `particleDiam`. -/
theorem particleDiam_def (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    particleDiam y x t =
      max (finDiam fun i ↦ x i t)
        (max (finDiam fun i ↦ y i t) (finCrossDiam (fun i ↦ y i t) (fun j ↦ x j t))) :=
  rfl

/-- Window opinion diameter `D_n` across followers and leaders over `[nτ - τ, nτ]`. -/
def particleWindowDiam (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  let W : Set ℝ := Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)
  max (pairWindowDist x x W W) (max (pairWindowDist y y W W) (pairWindowDist y x W W))

/-- Definitional unfolding of `particleWindowDiam`. -/
theorem particleWindowDiam_def (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    particleWindowDiam τ y x n =
      max (pairWindowDist x x (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))
            (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))
        (max (pairWindowDist y y (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))
              (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))
          (pairWindowDist y x (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))
            (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))) :=
  rfl

/-- Leader-only window diameter over `[nτ - τ, nτ]`. -/
def leaderWindowDiam (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  pairWindowDist y y (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)) (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))

/-- Definitional unfolding of `leaderWindowDiam`. -/
theorem leaderWindowDiam_def (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    leaderWindowDiam τ y n =
      pairWindowDist y y (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))
        (Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)) :=
  rfl

/-- Initial particle norm radius `C_0` over `[-τ, 0]`. -/
def particleInitRadius (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (finWindowRadius x (Icc (-τ) 0)) (finWindowRadius y (Icc (-τ) 0))

/-- Definitional unfolding of `particleInitRadius`. -/
theorem particleInitRadius_def (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    particleInitRadius τ y x =
      max (finWindowRadius x (Icc (-τ) 0)) (finWindowRadius y (Icc (-τ) 0)) :=
  rfl

/-- Initial leader norm radius `C_0^y` on `[-τ, 0]`. -/
def leaderInitRadius (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  finWindowRadius y (Icc (-τ) 0)

/-- Definitional unfolding of `leaderInitRadius`. -/
theorem leaderInitRadius_def (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) :
    leaderInitRadius τ y = finWindowRadius y (Icc (-τ) 0) :=
  rfl

/-- Nonnegativity of `finDiam`. -/
theorem finDiam_nonneg {α E : Type*} [NormedAddCommGroup E] (f : α → E) : 0 ≤ finDiam f :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Nonnegativity of `finCrossDiam`. -/
theorem finCrossDiam_nonneg {α β E : Type*} [NormedAddCommGroup E]
    (f : α → E) (g : β → E) : 0 ≤ finCrossDiam f g :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Nonnegativity of `pairWindowDist`. -/
theorem pairWindowDist_nonneg {α β E : Type*} [NormedAddCommGroup E]
    (f : α → ℝ → E) (g : β → ℝ → E) (S T : Set ℝ) : 0 ≤ pairWindowDist f g S T :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Nonnegativity of `finWindowRadius`. -/
theorem finWindowRadius_nonneg {α E : Type*} [NormedAddCommGroup E]
    (f : α → ℝ → E) (S : Set ℝ) : 0 ≤ finWindowRadius f S :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Nonnegativity of `particleDiam`. -/
theorem particleDiam_nonneg (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : 0 ≤ particleDiam y x t :=
  le_max_of_le_left (finDiam_nonneg _)

/-- Nonnegativity of `particleWindowDiam`. -/
theorem particleWindowDiam_nonneg (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : 0 ≤ particleWindowDiam τ y x n :=
  le_max_of_le_left (pairWindowDist_nonneg _ _ _ _)

/-- Nonnegativity of `particleInitRadius`. -/
theorem particleInitRadius_nonneg (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : 0 ≤ particleInitRadius τ y x :=
  le_max_of_le_left (finWindowRadius_nonneg _ _)

/-- Nonnegativity of `leaderInitRadius`. -/
theorem leaderInitRadius_nonneg (τ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ leaderInitRadius τ y :=
  finWindowRadius_nonneg _ _

/-- Upper bound `‖f i - f j‖ ≤ finDiam f` for finite index type `α`. -/
theorem norm_sub_le_finDiam {α E : Type*} [NormedAddCommGroup E] [Finite α]
    (f : α → E) (i j : α) : ‖f i - f j‖ ≤ finDiam f := by
  have hfin : { r : ℝ | ∃ a b : α, r = ‖f a - f b‖ }.Finite := by
    have hsub : { r : ℝ | ∃ a b : α, r = ‖f a - f b‖ } =
        Set.range (fun p : α × α ↦ ‖f p.1 - f p.2‖) := by
      ext r; exact ⟨fun ⟨a, b, h⟩ ↦ ⟨(a, b), h.symm⟩, fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, b, h.symm⟩⟩
    rw [hsub]
    exact Set.finite_range _
  exact le_csSup hfin.bddAbove ⟨i, j, rfl⟩

/-- Upper bound `‖f i - g j‖ ≤ finCrossDiam f g` for finite index types `α, β`. -/
theorem norm_sub_le_finCrossDiam {α β E : Type*} [NormedAddCommGroup E] [Finite α] [Finite β]
    (f : α → E) (g : β → E) (i : α) (j : β) : ‖f i - g j‖ ≤ finCrossDiam f g := by
  have hfin : { r : ℝ | ∃ (a : α) (b : β), r = ‖f a - g b‖ }.Finite := by
    have hsub : { r : ℝ | ∃ (a : α) (b : β), r = ‖f a - g b‖ } =
        Set.range (fun p : α × β ↦ ‖f p.1 - g p.2‖) := by
      ext r; exact ⟨fun ⟨a, b, h⟩ ↦ ⟨(a, b), h.symm⟩, fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, b, h.symm⟩⟩
    rw [hsub]
    exact Set.finite_range _
  exact le_csSup hfin.bddAbove ⟨i, j, rfl⟩

private lemma compact_image_pair_norm {α β E : Type*} [NormedAddCommGroup E]
    [Finite α] [Finite β] {f : α → ℝ → E} {g : β → ℝ → E} {a₁ b₁ a₂ b₂ : ℝ}
    (hf : ∀ i, ContinuousOn (f i) (Icc a₁ b₁))
    (hg : ∀ j, ContinuousOn (g j) (Icc a₂ b₂)) :
    IsCompact { r : ℝ | ∃ (i : α) (j : β) (s : ℝ) (_ : s ∈ Icc a₁ b₁)
      (t : ℝ) (_ : t ∈ Icc a₂ b₂), r = ‖f i s - g j t‖ } := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hset : { r : ℝ | ∃ (i : α) (j : β) (s : ℝ) (_ : s ∈ Icc a₁ b₁)
      (t : ℝ) (_ : t ∈ Icc a₂ b₂), r = ‖f i s - g j t‖ } =
      ⋃ (i : α) (j : β), (fun p : ℝ × ℝ ↦ ‖f i p.1 - g j p.2‖) ''
        (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
    ext r
    simp only [mem_iUnion, mem_image, mem_prod, Prod.exists, mem_ofPred_eq]
    constructor
    · rintro ⟨i, j, s, hs, t, ht, rfl⟩; exact ⟨i, j, s, t, ⟨hs, ht⟩, rfl⟩
    · rintro ⟨i, j, s, t, ⟨hs, ht⟩, rfl⟩; exact ⟨i, j, s, hs, t, ht, rfl⟩
  rw [hset]
  refine isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ ?_
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (((hf i).comp continuous_fst.continuousOn mapsTo_fst_prod).sub
      ((hg j).comp continuous_snd.continuousOn mapsTo_snd_prod)).norm

/-- Upper bound `‖f i s - g j t‖ ≤ pairWindowDist f g (Icc a₁ b₁) (Icc a₂ b₂)` under continuity
on compact intervals. -/
theorem norm_sub_le_pairWindowDist {α β E : Type*} [NormedAddCommGroup E]
    [Finite α] [Finite β] {f : α → ℝ → E} {g : β → ℝ → E} {a₁ b₁ a₂ b₂ : ℝ}
    (hf : ∀ i, ContinuousOn (f i) (Icc a₁ b₁))
    (hg : ∀ j, ContinuousOn (g j) (Icc a₂ b₂))
    {i : α} {j : β} {s t : ℝ} (hs : s ∈ Icc a₁ b₁) (ht : t ∈ Icc a₂ b₂) :
    ‖f i s - g j t‖ ≤ pairWindowDist f g (Icc a₁ b₁) (Icc a₂ b₂) :=
  le_csSup (compact_image_pair_norm hf hg).bddAbove ⟨i, j, s, hs, t, ht, rfl⟩

/-- Upper bound `‖f i s‖ ≤ finWindowRadius f (Icc a b)` under continuity on `Icc a b`. -/
theorem norm_le_finWindowRadius {α E : Type*} [NormedAddCommGroup E] [Finite α]
    {f : α → ℝ → E} {a b : ℝ} (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    {i : α} {s : ℝ} (hs : s ∈ Icc a b) : ‖f i s‖ ≤ finWindowRadius f (Icc a b) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hset : { r : ℝ | ∃ (j : α) (u : ℝ) (_ : u ∈ Icc a b), r = ‖f j u‖ } =
      ⋃ (j : α), (fun u ↦ ‖f j u‖) '' Icc a b := by
    ext r
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨j, u, hu, h⟩ ↦ ⟨j, u, hu, h.symm⟩, fun ⟨j, u, hu, h⟩ ↦ ⟨j, u, hu, h.symm⟩⟩
  have hcomp : IsCompact { r : ℝ | ∃ (j : α) (u : ℝ) (_ : u ∈ Icc a b), r = ‖f j u‖ } := by
    rw [hset]
    exact isCompact_iUnion fun j ↦ isCompact_Icc.image_of_continuousOn (hf j).norm
  exact le_csSup hcomp.bddAbove ⟨i, s, hs, rfl⟩

end ParticleSystem

/-! ### 4. Mean-Field Equations, Continuity Solutions, and Support Diameters -/

section MeanField

variable {d m N : ℕ}

/-- Nonlocal delayed follower velocity field `v_t^m(x)` in the hybrid mean-field regime. -/
def caseOneVel (φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∫ z, φ x z • (z - x) ∂ν (t - τ₂)) +
    ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ x (y j (t - τ₁)) • (y j (t - τ₁) - x)

/-- Definitional unfolding of `caseOneVel`. -/
theorem caseOneVel_def (φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    caseOneVel φ ρ τ₁ τ₂ y ν t x =
      (∫ z, φ x z • (z - x) ∂ν (t - τ₂)) +
        ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ x (y j (t - τ₁)) • (y j (t - τ₁) - x) :=
  rfl

@[simp, grind =]
theorem caseOneVel_apply (φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    caseOneVel φ ρ τ₁ τ₂ y ν t x =
      (∫ z, φ x z • (z - x) ∂ν (t - τ₂)) +
        ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ x (y j (t - τ₁)) • (y j (t - τ₁) - x) :=
  rfl

/-- Nonlocal delayed leader velocity field in the fully macroscopic mean-field regime. -/
def caseTwoLeaderVel (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ : ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z, ψ x z • (z - x) ∂μ (t - τ₁)

/-- Definitional unfolding of `caseTwoLeaderVel`. -/
theorem caseTwoLeaderVel_def (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ : ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    caseTwoLeaderVel ψ τ₁ μ t x = ∫ z, ψ x z • (z - x) ∂μ (t - τ₁) :=
  rfl

@[simp, grind =]
theorem caseTwoLeaderVel_apply (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ : ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    caseTwoLeaderVel ψ τ₁ μ t x = ∫ z, ψ x z • (z - x) ∂μ (t - τ₁) :=
  rfl

/-- Nonlocal delayed follower velocity field in the fully macroscopic mean-field regime. -/
def caseTwoFollowerVel (φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (μ ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∫ z, φ x z • (z - x) ∂ν (t - τ₂)) + ∫ z, ρ x z • (z - x) ∂μ (t - τ₁)

/-- Definitional unfolding of `caseTwoFollowerVel`. -/
theorem caseTwoFollowerVel_def (φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (μ ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    caseTwoFollowerVel φ ρ τ₁ τ₂ μ ν t x =
      (∫ z, φ x z • (z - x) ∂ν (t - τ₂)) + ∫ z, ρ x z • (z - x) ∂μ (t - τ₁) :=
  rfl

@[simp, grind =]
theorem caseTwoFollowerVel_apply (φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (μ ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    caseTwoFollowerVel φ ρ τ₁ τ₂ μ ν t x =
      (∫ z, φ x z • (z - x) ∂ν (t - τ₂)) + ∫ z, ρ x z • (z - x) ∂μ (t - τ₁) :=
  rfl

/-- Characteristic ODE flow `X(t; x)` generated by a velocity field `v` on `[0, T)`. -/
def IsCharacteristicFlow (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ x, X 0 x = x) ∧
  (∀ x, ContinuousOn (fun t ↦ X t x) (Ico 0 T)) ∧
  (∀ x, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ X s x) (v t (X t x)) (Ici 0) t) ∧
  (∀ t ∈ Ico 0 T, Continuous (X t))

/-- Definitional unfolding of `IsCharacteristicFlow`. -/
theorem isCharacteristicFlow_def (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsCharacteristicFlow v T X =
      ((∀ x, X 0 x = x) ∧
      (∀ x, ContinuousOn (fun t ↦ X t x) (Ico 0 T)) ∧
      (∀ x, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ X s x) (v t (X t x)) (Ici 0) t) ∧
      (∀ t ∈ Ico 0 T, Continuous (X t))) :=
  rfl

@[simp, grind =]
theorem isCharacteristicFlow_iff (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsCharacteristicFlow v T X ↔
      (∀ x, X 0 x = x) ∧
      (∀ x, ContinuousOn (fun t ↦ X t x) (Ico 0 T)) ∧
      (∀ x, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ X s x) (v t (X t x)) (Ici 0) t) ∧
      (∀ t ∈ Ico 0 T, Continuous (X t)) :=
  Iff.rfl

/-- Weak measure-valued continuity-equation solution on `[0, T)` tested against smooth compactly
supported functions on `Iio T ×ˢ univ`. -/
def IsMeasureContinuitySol (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℝ) : Prop :=
  ContinuousOn μ (Ico 0 T) ∧
  ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Iio T ×ˢ Set.univ →
      (∀ t ∈ Ioo 0 T,
        Integrable (fun x ↦ fderiv ℝ φ (t, x) (1, v t x)) (μ t : Measure _)) ∧
      IntegrableOn
        (fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) (Ioo 0 T) ∧
      (∫ t in Ioo 0 T, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) +
        ∫ x, φ (0, x) ∂(μ 0 : Measure _) = 0

/-- Definitional unfolding of `IsMeasureContinuitySol`. -/
theorem isMeasureContinuitySol_def (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    IsMeasureContinuitySol μ v T =
      (ContinuousOn μ (Ico 0 T) ∧
      ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Iio T ×ˢ Set.univ →
          (∀ t ∈ Ioo 0 T,
            Integrable (fun x ↦ fderiv ℝ φ (t, x) (1, v t x)) (μ t : Measure _)) ∧
          IntegrableOn
            (fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) (Ioo 0 T) ∧
          (∫ t in Ioo 0 T, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) +
            ∫ x, φ (0, x) ∂(μ 0 : Measure _) = 0) :=
  rfl

@[simp, grind =]
theorem isMeasureContinuitySol_iff (μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    IsMeasureContinuitySol μ v T ↔
      ContinuousOn μ (Ico 0 T) ∧
      ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Iio T ×ˢ Set.univ →
          (∀ t ∈ Ioo 0 T,
            Integrable (fun x ↦ fderiv ℝ φ (t, x) (1, v t x)) (μ t : Measure _)) ∧
          IntegrableOn
            (fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) (Ioo 0 T) ∧
          (∫ t in Ioo 0 T, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) +
            ∫ x, φ (0, x) ∂(μ 0 : Measure _) = 0 :=
  Iff.rfl

/-- Solution predicate for the hybrid leader-ODE / follower-continuity mean-field system with
initial histories on `[-τ₁, 0]` and `[-τ₂, 0]`. -/
def IsCaseOneSol (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsLeaderSolOn ψ τ₁ y₀ T y ∧
  IsMeasureContinuitySol ν (caseOneVel φ ρ τ₁ τ₂ y fun s ↦ (ν s : Measure _)) T ∧
  (∀ t ∈ Icc (-τ₂) 0, ν t = g t)

/-- Definitional unfolding of `IsCaseOneSol`. -/
theorem isCaseOneSol_def (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν =
      (IsLeaderSolOn ψ τ₁ y₀ T y ∧
      IsMeasureContinuitySol ν (caseOneVel φ ρ τ₁ τ₂ y fun s ↦ (ν s : Measure _)) T ∧
      (∀ t ∈ Icc (-τ₂) 0, ν t = g t)) :=
  rfl

@[simp, grind =]
theorem isCaseOneSol_iff (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ) (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν ↔
      IsLeaderSolOn ψ τ₁ y₀ T y ∧
      IsMeasureContinuitySol ν (caseOneVel φ ρ τ₁ τ₂ y fun s ↦ (ν s : Measure _)) T ∧
      (∀ t ∈ Icc (-τ₂) 0, ν t = g t) :=
  Iff.rfl

/-- Solution predicate for the coupled leader-follower continuity mean-field system with initial
histories on `[-τ₁, 0]` and `[-τ₂, 0]`. -/
def IsCaseTwoSol (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ)
    (f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsMeasureContinuitySol μ (caseTwoLeaderVel ψ τ₁ fun s ↦ (μ s : Measure _)) T ∧
  IsMeasureContinuitySol ν
    (caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) fun s ↦ (ν s : Measure _)) T ∧
  (∀ t ∈ Icc (-τ₁) 0, μ t = f t) ∧
  (∀ t ∈ Icc (-τ₂) 0, ν t = g t)

/-- Definitional unfolding of `IsCaseTwoSol`. -/
theorem isCaseTwoSol_def (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ)
    (f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν =
      (IsMeasureContinuitySol μ (caseTwoLeaderVel ψ τ₁ fun s ↦ (μ s : Measure _)) T ∧
      IsMeasureContinuitySol ν
        (caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) fun s ↦ (ν s : Measure _)) T ∧
      (∀ t ∈ Icc (-τ₁) 0, μ t = f t) ∧
      (∀ t ∈ Icc (-τ₂) 0, ν t = g t)) :=
  rfl

@[simp, grind =]
theorem isCaseTwoSol_iff (ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ₁ τ₂ : ℝ)
    (f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν ↔
      IsMeasureContinuitySol μ (caseTwoLeaderVel ψ τ₁ fun s ↦ (μ s : Measure _)) T ∧
      IsMeasureContinuitySol ν
        (caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) fun s ↦ (ν s : Measure _)) T ∧
      (∀ t ∈ Icc (-τ₁) 0, μ t = f t) ∧
      (∀ t ∈ Icc (-τ₂) 0, ν t = g t) :=
  Iff.rfl

private lemma measurable_apply_of_continuous_probabilityMeasure {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {γ : ℝ → ProbabilityMeasure E} (hγ : Continuous γ)
    {s : Set E} (hs : MeasurableSet s) :
    Measurable fun t ↦ (γ t : Measure E) s := by
  classical
  have hgen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom { U : Set E | IsOpen U } :=
    BorelSpace.measurable_eq
  refine @MeasurableSpace.induction_on_inter E ‹MeasurableSpace E›
    (fun U _ ↦ Measurable fun t ↦ (γ t : Measure E) U)
    { U : Set E | IsOpen U } hgen isPiSystem_isOpen ?_ ?_ ?_ ?_ s hs
  · simp_rw [measure_empty]; exact measurable_const
  · intro U hU
    rcases eq_or_ne U univ with rfl | hU_ne
    · simp_rw [measure_univ]; exact measurable_const
    · have hne : Uᶜ.Nonempty := nonempty_compl.2 hU_ne
      let g : ℕ → E →ᵇ ℝ := fun n ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun x ↦ min ((n : ℝ) * Metric.infDist x Uᶜ) 1,
            (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)).min continuous_const⟩
          1 fun x y ↦ by
            let f : E → ℝ := fun z ↦ min ((n : ℝ) * Metric.infDist z Uᶜ) 1
            have hf0 (z : E) : 0 ≤ f z :=
              le_min (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg) zero_le_one
            have hf1 (z : E) : f z ≤ 1 := min_le_right _ _
            change |f x - f y| ≤ 1
            exact abs_sub_le_iff.2 ⟨by linarith [hf0 y, hf1 x], by linarith [hf0 x, hf1 y]⟩
      have hg_nonneg (n : ℕ) (x : E) : 0 ≤ g n x :=
        le_min (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg) zero_le_one
      have hg_mono : Monotone fun n x ↦ ENNReal.ofReal (g n x) := fun a b hab x ↦ by
        refine ENNReal.ofReal_le_ofReal (min_le_min (mul_le_mul_of_nonneg_right ?_ ?_) le_rfl)
        · exact Nat.cast_le.2 hab
        · exact Metric.infDist_nonneg
      have hsup (x : E) : (⨆ n : ℕ, ENNReal.ofReal (g n x)) = U.indicator 1 x := by
        by_cases hx : x ∈ U
        · have hpos : 0 < Metric.infDist x Uᶜ :=
            (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h ↦ h hx)
          rw [indicator_of_mem hx, Pi.one_apply]
          obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / Metric.infDist x Uᶜ)
          have h1 : 1 ≤ (n₀ : ℝ) * Metric.infDist x Uᶜ :=
            (div_lt_iff₀ hpos).1 hn₀ |>.le
          refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_one.2 (min_le_right _ _)) ?_
          refine le_iSup_of_le n₀ (ge_of_eq ?_)
          change ENNReal.ofReal (min ((n₀ : ℝ) * Metric.infDist x Uᶜ) 1) = 1
          rw [min_eq_right h1, ENNReal.ofReal_one]
        · have hz : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
          rw [indicator_of_notMem hx]
          simp [g, hz]
      have hmeas_int (n : ℕ) : Measurable fun t ↦ ENNReal.ofReal (∫ x, g n x ∂(γ t : Measure E)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (Continuous.measurable ((ProbabilityMeasure.continuous_iff_forall_continuous_integral.1
            hγ) (g n)))
      have heq : (fun t ↦ (γ t : Measure E) U) =
          fun t ↦ ⨆ n : ℕ, ENNReal.ofReal (∫ x, g n x ∂(γ t : Measure E)) := by
        ext t
        have hlin : ∫⁻ x, U.indicator 1 x ∂(γ t : Measure E) =
            ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (g n x) ∂(γ t : Measure E) := by
          have hs := lintegral_iSup (μ := (γ t : Measure E))
            (f := fun n x ↦ ENNReal.ofReal (g n x))
            (fun n ↦ ENNReal.measurable_ofReal.comp (g n).continuous.measurable) hg_mono
          exact (lintegral_congr hsup).symm.trans hs
        rw [← lintegral_indicator_one hU.measurableSet, hlin]
        congr 1; ext n
        have hint : Integrable (g n) (γ t : Measure E) := (g n).integrable _
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (hg_nonneg n))]
      rw [heq]
      exact Measurable.iSup hmeas_int
  · intro s hs hms
    have hcomp : (fun t ↦ (γ t : Measure E) sᶜ) = fun t ↦ 1 - (γ t : Measure E) s := by
      ext t; rw [measure_compl hs (measure_ne_top _ _), measure_univ]
    rw [hcomp]
    exact measurable_const.sub hms
  · intro f hdisj hf_meas hmf
    have hsum : (fun t ↦ (γ t : Measure E) (⋃ i, f i)) =
        fun t ↦ ⨆ s : Finset ℕ, ∑ i ∈ s, (γ t : Measure E) (f i) := by
      ext t; rw [measure_iUnion hdisj hf_meas, tsum_eq_iSup_sum]
    rw [hsum]
    exact Measurable.iSup fun s ↦ s.measurable_sum fun i _ ↦ hmf i

/-- Continuous `ProbabilityMeasure` curves coerce to `Measurable` `Measure`-valued curves. -/
theorem measurable_toMeasure_of_continuous {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {γ : ℝ → ProbabilityMeasure E} (hγ : Continuous γ) :
    Measurable fun t ↦ (γ t : Measure E) :=
  Measure.measurable_of_measurable_coe _ fun _ hs ↦
    measurable_apply_of_continuous_probabilityMeasure hγ hs

/-- Bridges `IsMeasureContinuitySol` on `[0, T)` to `TauCeti.IsContinuityEquation`
on any `(0, b) ⊂ (0, T)` for clamped measure and velocity fields. -/
theorem IsMeasureContinuitySol.toTauCetiIsContinuityEquation
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {v vc : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T b : ℝ}
    (hsol : IsMeasureContinuitySol μ v T) (hb : b ∈ Ioo 0 T)
    (hvc_meas : Measurable (uncurry vc))
    (hvc_eq : ∀ t ∈ Ioo 0 b, ∀ x, vc t x = v t x)
    (hvc_int : ∫⁻ t in Ioo 0 b,
      ∫⁻ x, ‖vc t x‖ₑ ∂(μ (projIcc 0 b hb.1.le t) : Measure _) < ∞) :
    TauCeti.IsContinuityEquation
      (fun t ↦ (μ (projIcc 0 b hb.1.le t) : Measure _)) vc 0 b := by
  let μc : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ μ (projIcc 0 b hb.1.le t)
  have hμc_cont : Continuous μc :=
    (hsol.1.mono (Icc_subset_Ico_right hb.2)).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc 0 b hb.1.le t).2
  refine ⟨measurable_toMeasure_of_continuous hμc_cont, hvc_meas, ?_, hvc_int, ?_⟩
  · rw [show (∫⁻ t in Ioo 0 b,
          (μ (projIcc 0 b hb.1.le t) : Measure (EuclideanSpace ℝ (Fin d))) univ) =
        ∫⁻ _ in Ioo 0 b, (1 : ℝ≥0∞) from lintegral_congr fun _ ↦ measure_univ,
      setLIntegral_const, one_mul]
    exact measure_Ioo_lt_top
  · intro φ hφ hφc hφs
    have hIoo_sub : Ioo 0 b ⊆ Ioo 0 T := Ioo_subset_Ioo_right hb.2.le
    have hφsT : tsupport φ ⊆ Iio T ×ˢ Set.univ :=
      hφs.trans (prod_mono (fun t ht ↦ ht.2.trans hb.2) subset_rfl)
    obtain ⟨_, _, heq⟩ := hsol.2 φ hφ hφc hφsT
    have hzero0 : ∀ x, φ (0, x) = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport fun hx ↦ (hφs hx).1.1.false
    have hderiv_eq : ∀ t ∈ Ioo 0 b,
        (∫ x, fderiv ℝ φ (t, x) (1, vc t x) ∂(μc t : Measure _)) =
          ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _) := fun t ht ↦ by
      have hp : (projIcc 0 b hb.1.le t : ℝ) = t :=
        congrArg Subtype.val (projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩)
      simp_rw [μc, hp, hvc_eq t ht]
    have houter : ∀ t ∈ Ioo 0 T \ Ioo 0 b,
        (∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) = 0 := fun t ht ↦ by
      have hfd : ∀ x, fderiv ℝ φ (t, x) (1, v t x) = 0 := fun x ↦ by
        rw [fderiv_of_notMem_tsupport ℝ fun hx ↦ ht.2 (hφs hx).1]
        simp
      simp [hfd]
    rw [setIntegral_congr_fun measurableSet_Ioo hderiv_eq,
      ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIoo_sub houter]
    simpa [hzero0] using heq

/-- Converse bridge: a narrowly continuous probability-measure curve on `[0, T)` solving
`TauCeti.IsContinuityEquation` on `(0, b)` for every `b ∈ Ioo 0 T` with jointly continuous
velocity satisfies `IsMeasureContinuitySol`. -/
theorem isMeasureContinuitySol_of_isContinuityEquation
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hμ_cont : ContinuousOn μ (Ico 0 T))
    (hv_cont : ContinuousOn (uncurry v) (Ico 0 T ×ˢ Set.univ))
    (hceq : ∀ (b : ℝ) (hb : b ∈ Ioo 0 T),
      TauCeti.IsContinuityEquation
        (fun t ↦ (μ (projIcc 0 b hb.1.le t) : Measure _))
        (fun t x ↦ v (projIcc 0 b hb.1.le t) x) 0 b) :
    IsMeasureContinuitySol μ v T := by
  refine ⟨hμ_cont, fun φ hφ hφc hφs ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hK : IsCompact (Prod.snd '' tsupport φ) := hφc.isCompact.image continuous_snd
  have hint_slice : ∀ t ∈ Ioo 0 T,
      Integrable (fun x ↦ fderiv ℝ φ (t, x) (1, v t x)) (μ t : Measure _) := by
    intro t ht
    have hv_t : Continuous (v t) :=
      hv_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨⟨ht.1.le, ht.2⟩, mem_univ x⟩
    have hf_t : Continuous fun x ↦ fderiv ℝ φ (t, x) (1, v t x) :=
      ((hφ1.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply
        (continuous_const.prodMk hv_t)
    have hf_supp : HasCompactSupport fun x ↦ fderiv ℝ φ (t, x) (1, v t x) :=
      HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
        by_contra hxK
        have hnot : (t, x) ∉ tsupport φ := fun hmem ↦ hxK ⟨(t, x), hmem, rfl⟩
        exact hx (by dsimp only; rw [fderiv_of_notMem_tsupport ℝ hnot]; simp)
    obtain ⟨C, hC⟩ := hf_t.bounded_above_of_compact_support hf_supp
    exact (integrable_const C).mono' hf_t.aestronglyMeasurable (ae_of_all _ hC)
  have hb_ex : ∃ b, ∃ (_ : b ∈ Ioo 0 T), tsupport φ ⊆ Iio b ×ˢ Set.univ := by
    rcases (Prod.fst '' tsupport φ).eq_empty_or_nonempty with hSe | hSne
    · refine ⟨T / 2, ⟨by linarith, by linarith⟩, fun q hq ↦ ?_⟩
      exfalso
      have hmem : q.1 ∈ Prod.fst '' tsupport φ := ⟨q, hq, rfl⟩
      rw [hSe] at hmem
      exact hmem
    · obtain ⟨t_max, ht_mem, ht_max⟩ :=
        (hφc.isCompact.image continuous_fst).exists_isMaxOn hSne continuousOn_id
      obtain ⟨q₀, hq₀, rfl⟩ := ht_mem
      have hq₀T : q₀.1 < T := (hφs hq₀).1
      let b : ℝ := max (T / 2) ((q₀.1 + T) / 2)
      have hb_mem : b ∈ Ioo 0 T := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
      refine ⟨b, hb_mem, fun q hq ↦ ⟨?_, mem_univ _⟩⟩
      have hq_le : q.1 ≤ q₀.1 := ht_max ⟨q, hq, rfl⟩
      have hq_lt : q₀.1 < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact hq_le.trans_lt hq_lt
  obtain ⟨b, hb, hφb⟩ := hb_ex
  have hb0 : 0 ≤ b := (mem_Ioo.1 hb).1.le
  have hbT : b < T := (mem_Ioo.1 hb).2
  let p : ℝ → Icc 0 b := projIcc 0 b hb0
  let μc : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun t ↦ μ (p t)
  let vc : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t x ↦ v (p t) x
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ fderiv ℝ φ q (1, vc q.1 q.2)
  have hp_cont : Continuous fun t ↦ (p t : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc (h := hb0))
  have hμc_cont : Continuous μc :=
    (hμ_cont.mono (Icc_subset_Ico_right hbT)).comp_continuous hp_cont fun t ↦ (p t).2
  have hν_cont : ContinuousOn (fun t ↦ (μc t).toFiniteMeasure) (Icc 0 b) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp hμc_cont).continuousOn
  have hvc_cont : Continuous (uncurry vc) :=
    hv_cont.comp_continuous (hp_cont.prodMap continuous_id)
      fun q ↦ ⟨Icc_subset_Ico_right hbT (p q.1).2, mem_univ q.2⟩
  have hF_cont : Continuous F :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply (continuous_const.prodMk hvc_cont)
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun q hq ↦ by
      by_contra hq_not
      exact hq (by dsimp only [F]; rw [fderiv_of_notMem_tsupport ℝ hq_not]; simp)
  obtain ⟨C, hC⟩ := hF_cont.bounded_above_of_compact_support hF_supp
  have hF_int : IntegrableOn (fun t ↦ ∫ x, F (t, x) ∂(μc t : Measure _)) (Ioo 0 b) := by
    have hae : ∀ᵐ t ∂volume, (μc t : Measure (EuclideanSpace ℝ (Fin d))) univ ≠ ∞ :=
      ae_of_all _ fun t ↦ measure_ne_top _ _
    have hsm : AEStronglyMeasurable (fun t ↦ ∫ x, F (t, x) ∂(μc t : Measure _))
        (volume.restrict (Ioo 0 b)) :=
      (StronglyMeasurable.aestronglyMeasurable_integral_measure hF_cont.stronglyMeasurable
        (f := fun t x ↦ F (t, x)) (measurable_toMeasure_of_continuous hμc_cont) hae).restrict
    refine (integrableOn_const (C := C) (hs := measure_Ioo_lt_top.ne)).mono' hsm ?_
    filter_upwards with t
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ hC (t, x))).trans_eq ?_
    simp
  have hp_eq : ∀ t ∈ Icc 0 b, (p t : ℝ) = t := fun t ht ↦
    congrArg Subtype.val (projIcc_of_mem hb0 ht)
  have hg_eq_Ioo : EqOn (fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _))
      (fun t ↦ ∫ x, F (t, x) ∂(μc t : Measure _)) (Ioo 0 b) := fun t ht ↦ by
    have hpt : (p t : ℝ) = t := hp_eq t ⟨ht.1.le, ht.2.le⟩
    simp_rw [F, μc, vc, hpt]
  have hIoo_sub : Ioo 0 b ⊆ Ioo 0 T := Ioo_subset_Ioo_right hb.2.le
  have houter : ∀ t ∈ Ioo 0 T \ Ioo 0 b,
      (∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) = 0 := fun t ht ↦ by
    have htb : b ≤ t := by
      by_contra hlt
      exact ht.2 ⟨ht.1.1, lt_of_not_ge hlt⟩
    have hfd : ∀ x, fderiv ℝ φ (t, x) (1, v t x) = 0 := fun x ↦ by
      rw [fderiv_of_notMem_tsupport ℝ fun hx ↦ not_lt_of_ge htb (mem_Iio.1 (hφb hx).1)]
      simp
    simp [hfd]
  have hint_Ioo : IntegrableOn
      (fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) (Ioo 0 T) := by
    have hint_b : IntegrableOn
        (fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) (Ioo 0 b) :=
      hF_int.congr_fun hg_eq_Ioo.symm measurableSet_Ioo
    have hint_ind : IntegrableOn
        ((Ioo 0 b).indicator fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _))
        (Ioo 0 T) :=
      (hint_b.integrable_indicator measurableSet_Ioo).integrableOn
    refine hint_ind.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    by_cases htb : t ∈ Ioo 0 b
    · rw [indicator_of_mem htb]
    · rw [indicator_of_notMem htb, houter t ⟨ht, htb⟩]
  obtain ⟨M, hφM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨M', hDφM⟩ :=
    (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hsub :=
    (isContinuityEquationWithSource_zero_iff.2 (hceq b hb)).intervalIntegral_integral_fderiv_eq_sub
      (ν := fun t ↦ (μc t).toFiniteMeasure) hν_cont hφ1 hφM hDφM
      (left_mem_Icc.2 hb0) (right_mem_Icc.2 hb0)
  have hzero_b : ∀ x, φ (b, x) = 0 := fun x ↦
    image_eq_zero_of_notMem_tsupport fun hx ↦ (hφb hx).1.false
  have hμ0 : (μc 0 : Measure (EuclideanSpace ℝ (Fin d))) = (μ 0 : Measure _) := by
    simp [μc, p]
  simp only [Pi.zero_apply, integral_zero_measure, intervalIntegral.integral_zero, add_zero,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hzero_b, integral_zero,
    hμ0, zero_sub] at hsub
  rw [intervalIntegral.integral_of_le hb.1.le, integral_Ioc_eq_integral_Ioo] at hsub
  have hint_eq : (∫ t in Ioo 0 T, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ t : Measure _)) =
      ∫ t in Ioo 0 b, ∫ x, F (t, x) ∂(μc t : Measure _) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIoo_sub houter]
    exact setIntegral_congr_fun measurableSet_Ioo hg_eq_Ioo
  refine ⟨hint_slice, hint_Ioo, ?_⟩
  rw [hint_eq, hsub]
  ring

end MeanField

end Papers.arxiv_2508_08157
