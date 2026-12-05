module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Reynolds, Sylvia Amihere, Dashon
   Mitchell, Vu Thai Luan, "Efficient and Flexible Multirate Temporal Adaptivity",
   arXiv:2510.14964v2, https://arxiv.org/abs/2510.14964v2. Original paper copyright (c) 2025-2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariableStep
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Multirate Temporal Controllers, WRMS Error Tests, and Explicit MRI Methods

Formalization of Sections 1, 2, 3.1, 3.1.1, and 3.2 (and embedded explicit MERK21 / MERK32 method
coefficients from Appendix A) of *Efficient and Flexible Multirate Temporal Adaptivity*
(`arXiv:2510.14964v2`, Daniel R. Reynolds, Sylvia Amihere, Dashon Mitchell, and Vu Thai Luan) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_14964.IsMultirateSolution`,
  `Papers.arxiv_2510_14964.isMultirateSolution_split_iff`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.IsExplicit`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.IsNormalized`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.stageThetaZero`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.stageThetaEnd`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.stageLength`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.stageForcing`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.embedForcing`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.IsExactMRIStages`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.IsExactMRIStep`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.approxMRIStages`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.approxMRISolution`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.approxMRIEmbedding`,
  `Papers.arxiv_2510_14964.ExplicitMRIMethod.approxMRISlowError`,
  `Papers.arxiv_2510_14964.eulerMRI2Method`,
  `Papers.arxiv_2510_14964.merk21Method`,
  `Papers.arxiv_2510_14964.merk32Method`:
  multirate IVP solutions, explicit embedded MRI tableaus, exact stage/step conditions, recursive
  inner-solver rollouts, and concrete 2-, 3-, and 4-abscissa explicit MRI instances.
- `Papers.arxiv_2510_14964.wrmsNorm_wrmsWeights_eq_rpow`,
  `Papers.arxiv_2510_14964.localErrorTest`,
  `Papers.arxiv_2510_14964.localErrorTestLe`,
  `Papers.arxiv_2510_14964.iControllerStep`,
  `Papers.arxiv_2510_14964.iControllerStep_pow_mul_eq`,
  `Papers.arxiv_2510_14964.iControllerStep_ge_iff`,
  `Papers.arxiv_2510_14964.erratum_iController_growth_counterexample`,
  `Papers.arxiv_2510_14964.erratum_iController_shrink_counterexample`:
  WRMS norm bridge, error tests, single-rate I-controller properties, sharp growth equivalence, and
  counterexamples for the `1/(p+1)` exponent discrepancy.
- `Papers.arxiv_2510_14964.mriccNextStep`,
  `Papers.arxiv_2510_14964.mriccNextRatio`,
  `Papers.arxiv_2510_14964.independentIRatio`,
  `Papers.arxiv_2510_14964.mriccNextRatio_div_independentIRatio`,
  `Papers.arxiv_2510_14964.mriccNextRatio_div_independentIRatio_tendsto`,
  `Papers.arxiv_2510_14964.mriccNextRatio_div_independentIRatio_fish_exponent_neg`,
  `Papers.arxiv_2510_14964.mriccNextRatio_div_independentIRatio_fish_tendsto`:
  MRI-CC coupled stepsize/ratio control, ratio comparison with independent I-controllers, general
  asymptotic collapse for `k₂ < 1`, constant sharpness at `k₂ = 1`, and specialization at
  `(k₁, k₂) = (0.42, 0.44)`.
- `Papers.arxiv_2510_14964.decoupledSlowNext`,
  `Papers.arxiv_2510_14964.decoupledFastNext`,
  `Papers.arxiv_2510_14964.MRIStepAttempt`,
  `Papers.arxiv_2510_14964.stepAttemptDecoupled`,
  `Papers.arxiv_2510_14964.telescopicDecoupledUpdate`,
  `Papers.arxiv_2510_14964.stepAttemptDecoupled_telescopic_three_scale`:
  `Decoupled` multirate controller, step attempt algorithm, decoupling invariance, concrete
  two-controller rollout on `merk21Method`, and three-scale telescopic nesting.

## Source correspondence

- Section 1 (`main.tex`, lines 144-175):
  `IsMultirateSolution`, `isMultirateSolution_split_iff`, `ExplicitMRIMethod`,
  `ExplicitMRIMethod.IsExplicit`, `ExplicitMRIMethod.IsNormalized`,
  `ExplicitMRIMethod.IsExactMRIStages`, `ExplicitMRIMethod.IsExactMRIStep`,
  `ExplicitMRIMethod.approxMRIStages`, `ExplicitMRIMethod.approxMRISolution`,
  `ExplicitMRIMethod.approxMRIEmbedding`, `ExplicitMRIMethod.approxMRISlowError`.
- Appendix A (`main.tex`, lines 815-829):
  `merk21Method` (`MERK21`), `merk32Method` (`MERK32`).
- Section 2 (`main.tex`, lines 177-232):
  `wrmsNorm_wrmsWeights_eq_rpow`, `localErrorTest`, `localErrorTestLe`, `iControllerStep`,
  `iControllerStep_pow_mul_eq`, `iControllerStep_ge_iff`.
- Sections 3.1 and 3.1.1 (`main.tex`, lines 239-277): `mriccNextStep`, `mriccNextRatio`,
  `independentIRatio`, `mriccNextRatio_div_independentIRatio`,
  `mriccNextRatio_div_independentIRatio_tendsto`,
  `mriccNextRatio_div_independentIRatio_fish_tendsto`.
- Section 3.2 (`main.tex`, lines 279-306):
  `decoupledSlowNext`, `decoupledFastNext`, `MRIStepAttempt`, `stepAttemptDecoupled`,
  `telescopicDecoupledUpdate`, `stepAttemptDecoupled_telescopic_three_scale`.
-/

@[expose] public section

namespace Papers.arxiv_2510_14964

/-! ### Section 1: Multirate IVPs and Explicit Embedded MRI Methods -/

section MultirateIVP

/-- A solution `y : ℝ → E` to the additively partitioned multirate initial-value problem
`y'(t) = fSlow(t, y(t)) + fFast(t, y(t))` for `t > t₀` with `y(t₀) = y₀`. -/
def IsMultirateSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fSlow fFast : ℝ → E → E) (t₀ : ℝ) (y₀ : E) (y : ℝ → E) : Prop :=
  y t₀ = y₀ ∧ ∀ t : ℝ, t₀ < t → HasDerivAt y (fSlow t (y t) + fFast t (y t)) t

/-- Definitional equality unfolding `IsMultirateSolution`. -/
lemma isMultirateSolution_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fSlow fFast : ℝ → E → E) (t₀ : ℝ) (y₀ : E) (y : ℝ → E) :
    IsMultirateSolution fSlow fFast t₀ y₀ y =
      (y t₀ = y₀ ∧ ∀ t : ℝ, t₀ < t → HasDerivAt y (fSlow t (y t) + fFast t (y t)) t) := rfl

/-- Characterization of `IsMultirateSolution`. -/
@[simp, grind =] lemma isMultirateSolution_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fSlow fFast : ℝ → E → E} {t₀ : ℝ} {y₀ : E} {y : ℝ → E} :
    IsMultirateSolution fSlow fFast t₀ y₀ y ↔
      y t₀ = y₀ ∧ ∀ t : ℝ, t₀ < t → HasDerivAt y (fSlow t (y t) + fFast t (y t)) t := Iff.rfl

/-- Three-way IMEX splitting equivalence: when `fSlow = fImpl + fExpl`, a multirate solution
satisfies `y'(t) = fImpl(t, y(t)) + fExpl(t, y(t)) + fFast(t, y(t))` for `t > t₀`. -/
theorem isMultirateSolution_split_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fImpl fExpl fFast : ℝ → E → E) (t₀ : ℝ) (y₀ : E) (y : ℝ → E) :
    IsMultirateSolution (fImpl + fExpl) fFast t₀ y₀ y ↔
      y t₀ = y₀ ∧
        ∀ t : ℝ, t₀ < t → HasDerivAt y (fImpl t (y t) + fExpl t (y t) + fFast t (y t)) t :=
  Iff.rfl

/-- Concrete non-degenerate `IsMultirateSolution` witness on `ℝ`: `y(t) = exp (-3 * t)` solves
`y'(t) = (-y(t)) + (-2 * y(t))` with `y(0) = 1`. -/
theorem isMultirateSolution_exp_witness :
    IsMultirateSolution (fun _ (u : ℝ) ↦ -u) (fun _ (u : ℝ) ↦ -2 * u) 0 1
      (fun t ↦ Real.exp (-3 * t)) := by
  refine ⟨by norm_num, fun t _ ↦ ?_⟩
  have hlin : HasDerivAt (fun x : ℝ ↦ -3 * x) (-3) t := by
    simpa using (hasDerivAt_id t).const_mul (-3 : ℝ)
  have hd := (Real.hasDerivAt_exp (-3 * t)).comp t hlin
  rw [show Real.exp (-3 * t) * (-3) = -Real.exp (-3 * t) + -2 * Real.exp (-3 * t) by ring] at hd
  exact hd

end MultirateIVP

section ExplicitMRI

/-- Coefficient specification for an `s`-abscissa embedded explicit multirate infinitesimal (MRI)
method with polynomial forcing degree strictly below `K`. -/
@[ext] structure ExplicitMRIMethod (s K : ℕ) where
  /-- Stage abscissae `c_i`. -/
  nodes : Fin s → ℝ
  /-- Normalized stage interval start offsets `a_i` (`θ_{0,i} = t_n + a_i * H`). -/
  stageStart : Fin s → ℝ
  /-- Normalized stage interval end offsets `b_i` (`θ_{F,i} = t_n + b_i * H`). -/
  stageEnd : Fin s → ℝ
  /-- Initial-state combination weights `ω_{i,j}` for `v_{0,i} = ∑_j ω_{i,j} Y_j`. -/
  initWeights : Fin s → Fin s → ℝ
  /-- Polynomial forcing coefficients `Γ_{i,j,k}` in normalized time `((θ - t_n) / H)^k`. -/
  gamma : Fin s → Fin s → Fin K → ℝ
  /-- Embedded last-stage forcing coefficients `Γ̃_{j,k}`. -/
  embedGamma : Fin s → Fin K → ℝ

namespace ExplicitMRIMethod

section Coefficients

/-- Index of the final MRI stage `s - 1` when `0 < s`. -/
def lastStage (s : ℕ) [NeZero s] : Fin s :=
  ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩

/-- Definitional unfolding of `lastStage`. -/
lemma lastStage_def (s : ℕ) [NeZero s] :
    lastStage s = ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ := rfl

/-- Natural-number value of `lastStage s` is `s - 1`. -/
@[simp, grind =] lemma lastStage_val (s : ℕ) [NeZero s] : (lastStage s).1 = s - 1 := rfl

/-- An MRI method is explicit if every stage `i` uses only strictly earlier stages `j < i` for
its initial-state weights `ω_{i,j}` and forcing coefficients `Γ_{i,j,k}`. -/
def IsExplicit {s K : ℕ} (M : ExplicitMRIMethod s K) : Prop :=
  ∀ i j : Fin s, i ≤ j → M.initWeights i j = 0 ∧ ∀ k : Fin K, M.gamma i j k = 0

/-- Definitional equality unfolding `IsExplicit`. -/
lemma isExplicit_def {s K : ℕ} (M : ExplicitMRIMethod s K) :
    M.IsExplicit =
      (∀ i j : Fin s, i ≤ j → M.initWeights i j = 0 ∧ ∀ k : Fin K, M.gamma i j k = 0) := rfl

/-- Characterization of `ExplicitMRIMethod.IsExplicit`. -/
@[simp, grind =] lemma isExplicit_iff {s K : ℕ} {M : ExplicitMRIMethod s K} :
    M.IsExplicit ↔
      ∀ i j : Fin s, i ≤ j → M.initWeights i j = 0 ∧ ∀ k : Fin K, M.gamma i j k = 0 := Iff.rfl

/-- Standard normalization for an embedded MRI method: `c_0 = a_0 = b_0 = 0`,
`c_{s-1} = b_{s-1} = 1`, every stage interval satisfies `a_i ≤ b_i`, and initial-state weights
satisfy `∑_j ω_{i,j} = 1` for every active stage `0 < i`. -/
def IsNormalized {s K : ℕ} [NeZero s] (M : ExplicitMRIMethod s K) : Prop :=
  M.nodes 0 = 0 ∧ M.stageStart 0 = 0 ∧ M.stageEnd 0 = 0 ∧
    M.nodes (lastStage s) = 1 ∧ M.stageEnd (lastStage s) = 1 ∧
    (∀ i : Fin s, M.stageStart i ≤ M.stageEnd i) ∧
    (∀ i : Fin s, 0 < i.1 → ∑ j : Fin s, M.initWeights i j = 1)

/-- Definitional equality unfolding `IsNormalized`. -/
lemma isNormalized_def {s K : ℕ} [NeZero s] (M : ExplicitMRIMethod s K) :
    M.IsNormalized =
      (M.nodes 0 = 0 ∧ M.stageStart 0 = 0 ∧ M.stageEnd 0 = 0 ∧
        M.nodes (lastStage s) = 1 ∧ M.stageEnd (lastStage s) = 1 ∧
        (∀ i : Fin s, M.stageStart i ≤ M.stageEnd i) ∧
        (∀ i : Fin s, 0 < i.1 → ∑ j : Fin s, M.initWeights i j = 1)) := rfl

/-- Characterization of `ExplicitMRIMethod.IsNormalized`. -/
@[simp, grind =] lemma isNormalized_iff {s K : ℕ} [NeZero s] {M : ExplicitMRIMethod s K} :
    M.IsNormalized ↔
      M.nodes 0 = 0 ∧ M.stageStart 0 = 0 ∧ M.stageEnd 0 = 0 ∧
        M.nodes (lastStage s) = 1 ∧ M.stageEnd (lastStage s) = 1 ∧
        (∀ i : Fin s, M.stageStart i ≤ M.stageEnd i) ∧
        (∀ i : Fin s, 0 < i.1 → ∑ j : Fin s, M.initWeights i j = 1) := Iff.rfl

/-- Stage interval start time `θ_{0,i} = t_n + a_i * H`. -/
def stageThetaZero {s K : ℕ} (M : ExplicitMRIMethod s K) (t_n H : ℝ) (i : Fin s) : ℝ :=
  t_n + M.stageStart i * H

/-- Definitional unfolding of `stageThetaZero`. -/
lemma stageThetaZero_def {s K : ℕ} (M : ExplicitMRIMethod s K) (t_n H : ℝ) :
    M.stageThetaZero t_n H = fun i ↦ t_n + M.stageStart i * H := rfl

/-- Evaluation formula for `stageThetaZero`. -/
@[simp, grind =] lemma stageThetaZero_apply {s K : ℕ} (M : ExplicitMRIMethod s K)
    (t_n H : ℝ) (i : Fin s) :
    M.stageThetaZero t_n H i = t_n + M.stageStart i * H := rfl

/-- Stage interval end time `θ_{F,i} = t_n + b_i * H`. -/
def stageThetaEnd {s K : ℕ} (M : ExplicitMRIMethod s K) (t_n H : ℝ) (i : Fin s) : ℝ :=
  t_n + M.stageEnd i * H

/-- Definitional unfolding of `stageThetaEnd`. -/
lemma stageThetaEnd_def {s K : ℕ} (M : ExplicitMRIMethod s K) (t_n H : ℝ) :
    M.stageThetaEnd t_n H = fun i ↦ t_n + M.stageEnd i * H := rfl

/-- Evaluation formula for `stageThetaEnd`. -/
@[simp, grind =] lemma stageThetaEnd_apply {s K : ℕ} (M : ExplicitMRIMethod s K)
    (t_n H : ℝ) (i : Fin s) :
    M.stageThetaEnd t_n H i = t_n + M.stageEnd i * H := rfl

/-- Stage interval length `(b_i - a_i) * H`. -/
def stageLength {s K : ℕ} (M : ExplicitMRIMethod s K) (H : ℝ) (i : Fin s) : ℝ :=
  (M.stageEnd i - M.stageStart i) * H

/-- Definitional unfolding of `stageLength`. -/
lemma stageLength_def {s K : ℕ} (M : ExplicitMRIMethod s K) (H : ℝ) :
    M.stageLength H = fun i ↦ (M.stageEnd i - M.stageStart i) * H := rfl

/-- Evaluation formula for `stageLength`. -/
@[simp, grind =] lemma stageLength_apply {s K : ℕ} (M : ExplicitMRIMethod s K)
    (H : ℝ) (i : Fin s) :
    M.stageLength H i = (M.stageEnd i - M.stageStart i) * H := rfl

/-- Endpoint difference `θ_{F,i} - θ_{0,i}` equals `stageLength H i`. -/
theorem stageThetaEnd_sub_stageThetaZero {s K : ℕ} (M : ExplicitMRIMethod s K)
    (t_n H : ℝ) (i : Fin s) :
    M.stageThetaEnd t_n H i - M.stageThetaZero t_n H i = M.stageLength H i := by
  simp only [stageThetaEnd_apply, stageThetaZero_apply, stageLength_apply]
  ring

end Coefficients

section ForcingAndStages

variable {s K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Slow-to-fast polynomial forcing function `r_i(θ)` for stage `i`, guarded at `H = 0` by
evaluating normalized time `τ = (θ - t_n) / H` as `0` when `H = 0`. -/
noncomputable def stageForcing (M : ExplicitMRIMethod s K) (fSlow : ℝ → E → E) (t_n H : ℝ)
    (Y : Fin s → E) (i : Fin s) (θ : ℝ) : E :=
  let τ : ℝ := if H = 0 then 0 else (θ - t_n) / H
  ∑ j : Fin s, ∑ k : Fin K, (M.gamma i j k * τ ^ k.1) • fSlow (M.stageThetaEnd t_n H j) (Y j)

/-- Definitional unfolding of `stageForcing`. -/
lemma stageForcing_def (M : ExplicitMRIMethod s K) (fSlow : ℝ → E → E) (t_n H : ℝ)
    (Y : Fin s → E) (i : Fin s) :
    M.stageForcing fSlow t_n H Y i = fun θ ↦
      let τ : ℝ := if H = 0 then 0 else (θ - t_n) / H
      ∑ j : Fin s, ∑ k : Fin K, (M.gamma i j k * τ ^ k.1) •
        fSlow (M.stageThetaEnd t_n H j) (Y j) := rfl

/-- Evaluation formula for `stageForcing`. -/
@[simp, grind =] lemma stageForcing_apply (M : ExplicitMRIMethod s K) (fSlow : ℝ → E → E)
    (t_n H : ℝ) (Y : Fin s → E) (i : Fin s) (θ : ℝ) :
    M.stageForcing fSlow t_n H Y i θ =
      let τ : ℝ := if H = 0 then 0 else (θ - t_n) / H
      ∑ j : Fin s, ∑ k : Fin K, (M.gamma i j k * τ ^ k.1) •
        fSlow (M.stageThetaEnd t_n H j) (Y j) := rfl

/-- Embedded last-stage slow forcing function `r̃_s(θ)`, guarded at `H = 0`. -/
noncomputable def embedForcing (M : ExplicitMRIMethod s K) (fSlow : ℝ → E → E) (t_n H : ℝ)
    (Y : Fin s → E) (θ : ℝ) : E :=
  let τ : ℝ := if H = 0 then 0 else (θ - t_n) / H
  ∑ j : Fin s, ∑ k : Fin K, (M.embedGamma j k * τ ^ k.1) • fSlow (M.stageThetaEnd t_n H j) (Y j)

/-- Definitional unfolding of `embedForcing`. -/
lemma embedForcing_def (M : ExplicitMRIMethod s K) (fSlow : ℝ → E → E) (t_n H : ℝ)
    (Y : Fin s → E) :
    M.embedForcing fSlow t_n H Y = fun θ ↦
      let τ : ℝ := if H = 0 then 0 else (θ - t_n) / H
      ∑ j : Fin s, ∑ k : Fin K, (M.embedGamma j k * τ ^ k.1) •
        fSlow (M.stageThetaEnd t_n H j) (Y j) := rfl

/-- Evaluation formula for `embedForcing`. -/
@[simp, grind =] lemma embedForcing_apply (M : ExplicitMRIMethod s K) (fSlow : ℝ → E → E)
    (t_n H : ℝ) (Y : Fin s → E) (θ : ℝ) :
    M.embedForcing fSlow t_n H Y θ =
      let τ : ℝ := if H = 0 then 0 else (θ - t_n) / H
      ∑ j : Fin s, ∑ k : Fin K, (M.embedGamma j k * τ ^ k.1) •
        fSlow (M.stageThetaEnd t_n H j) (Y j) := rfl

/-- Algorithmic recursive inner-solver rollout producing stage values `Y : Fin s → E` from an
explicit inner solver `innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E`. -/
noncomputable def approxMRIStages (M : ExplicitMRIMethod s K)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) : Fin s → E
  | i =>
    if _ : i.1 = 0 then y_n
    else
      let Yprev : Fin s → E := fun j ↦
        if _ : j.1 < i.1 then M.approxMRIStages innerSolve fSlow fFast t_n H y_n j else 0
      let v0 : E := ∑ j : Fin s, M.initWeights i j • Yprev j
      let rhs : ℝ → E → E := fun θ u ↦ fFast θ u + M.stageForcing fSlow t_n H Yprev i θ
      innerSolve rhs (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i) v0
termination_by i => i.1

/-- Definitional unfolding of `approxMRIStages`. -/
lemma approxMRIStages_def (M : ExplicitMRIMethod s K)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) :
    M.approxMRIStages innerSolve fSlow fFast t_n H y_n = fun i ↦
      if i.1 = 0 then y_n
      else
        let Yprev : Fin s → E := fun j ↦
          if j.1 < i.1 then M.approxMRIStages innerSolve fSlow fFast t_n H y_n j else 0
        let v0 : E := ∑ j : Fin s, M.initWeights i j • Yprev j
        let rhs : ℝ → E → E := fun θ u ↦ fFast θ u + M.stageForcing fSlow t_n H Yprev i θ
        innerSolve rhs (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i) v0 := by
  ext i
  conv_lhs => rw [approxMRIStages]
  rfl

/-- Evaluation formula for `approxMRIStages` at stage `i`. -/
@[grind =] lemma approxMRIStages_apply (M : ExplicitMRIMethod s K)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) (i : Fin s) :
    M.approxMRIStages innerSolve fSlow fFast t_n H y_n i =
      if i.1 = 0 then y_n
      else
        let Yprev : Fin s → E := fun j ↦
          if j.1 < i.1 then M.approxMRIStages innerSolve fSlow fFast t_n H y_n j else 0
        let v0 : E := ∑ j : Fin s, M.initWeights i j • Yprev j
        let rhs : ℝ → E → E := fun θ u ↦ fFast θ u + M.stageForcing fSlow t_n H Yprev i θ
        innerSolve rhs (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i) v0 :=
  congrFun (M.approxMRIStages_def innerSolve fSlow fFast t_n H y_n) i

/-- Stage 0 of `approxMRIStages` always equals the step initial condition `y_n`. -/
@[simp, grind =] lemma approxMRIStages_zero [NeZero s] (M : ExplicitMRIMethod s K)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) :
    M.approxMRIStages innerSolve fSlow fFast t_n H y_n 0 = y_n := by
  rw [approxMRIStages_apply]
  simp

/-- For an explicit MRI method, each active stage `0 < i.1` in `approxMRIStages` matches the full
stage vector `Y = approxMRIStages ...` in both initial condition and stage forcing. -/
theorem approxMRIStages_eq_of_isExplicit {M : ExplicitMRIMethod s K} (hM : M.IsExplicit)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) {i : Fin s} (hi : 0 < i.1) :
    let Y := M.approxMRIStages innerSolve fSlow fFast t_n H y_n
    Y i = innerSolve (fun θ u ↦ fFast θ u + M.stageForcing fSlow t_n H Y i θ)
      (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i) (∑ j : Fin s, M.initWeights i j • Y j)
    := by
  intro Y
  dsimp only [Y]
  rw [approxMRIStages_apply, ite_eq_right_iff.mpr (by intro h0; exact (Nat.ne_of_gt hi h0).elim)]
  have hinit :
      (∑ j : Fin s, M.initWeights i j •
          (if j.1 < i.1 then M.approxMRIStages innerSolve fSlow fFast t_n H y_n j else 0)) =
        ∑ j : Fin s, M.initWeights i j • M.approxMRIStages innerSolve fSlow fFast t_n H y_n j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · simp [hj]
    · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
      simp [hj, (hM i j hij).1]
  have hforc : ∀ θ : ℝ,
      M.stageForcing fSlow t_n H
          (fun j ↦
            if j.1 < i.1 then M.approxMRIStages innerSolve fSlow fFast t_n H y_n j else 0) i θ =
        M.stageForcing fSlow t_n H (M.approxMRIStages innerSolve fSlow fFast t_n H y_n) i θ := by
    intro θ
    simp only [stageForcing_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · simp [hj]
    · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
      simp [(hM i j hij).2]
  simp only [hinit, hforc]

/-- Approximate MRI primary step solution `y_{n+1} = Y_{last}` from `approxMRIStages`. -/
noncomputable def approxMRISolution [NeZero s] (M : ExplicitMRIMethod s K)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) : E :=
  M.approxMRIStages innerSolve fSlow fFast t_n H y_n (lastStage s)

/-- Definitional unfolding of `approxMRISolution`. -/
lemma approxMRISolution_def [NeZero s] (M : ExplicitMRIMethod s K)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) :
    M.approxMRISolution innerSolve fSlow fFast t_n H y_n =
      M.approxMRIStages innerSolve fSlow fFast t_n H y_n (lastStage s) := rfl

/-- Evaluation formula for `approxMRISolution`. -/
@[simp, grind =] lemma approxMRISolution_apply [NeZero s] (M : ExplicitMRIMethod s K)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) :
    M.approxMRISolution innerSolve fSlow fFast t_n H y_n =
      M.approxMRIStages innerSolve fSlow fFast t_n H y_n (lastStage s) := rfl

/-- Approximate embedded MRI solution `ỹ_{n+1}` obtained by re-solving the last stage with
`embedForcing`. -/
noncomputable def approxMRIEmbedding [NeZero s] (M : ExplicitMRIMethod s K)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) : E :=
  let Y := M.approxMRIStages innerSolve fSlow fFast t_n H y_n
  let last := lastStage s
  let v0 : E := ∑ j : Fin s, M.initWeights last j • Y j
  let rhs : ℝ → E → E := fun θ u ↦ fFast θ u + M.embedForcing fSlow t_n H Y θ
  innerSolve rhs (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last) v0

/-- Definitional unfolding of `approxMRIEmbedding`. -/
lemma approxMRIEmbedding_def [NeZero s] (M : ExplicitMRIMethod s K)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) :
    M.approxMRIEmbedding innerSolve fSlow fFast t_n H y_n =
      let Y := M.approxMRIStages innerSolve fSlow fFast t_n H y_n
      let last := lastStage s
      let v0 : E := ∑ j : Fin s, M.initWeights last j • Y j
      let rhs : ℝ → E → E := fun θ u ↦ fFast θ u + M.embedForcing fSlow t_n H Y θ
      innerSolve rhs (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last) v0 := rfl

/-- Evaluation formula for `approxMRIEmbedding`. -/
@[simp, grind =] lemma approxMRIEmbedding_apply [NeZero s] (M : ExplicitMRIMethod s K)
    (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E) (fSlow fFast : ℝ → E → E)
    (t_n H : ℝ) (y_n : E) :
    M.approxMRIEmbedding innerSolve fSlow fFast t_n H y_n =
      let Y := M.approxMRIStages innerSolve fSlow fFast t_n H y_n
      let last := lastStage s
      let v0 : E := ∑ j : Fin s, M.initWeights last j • Y j
      let rhs : ℝ → E → E := fun θ u ↦ fFast θ u + M.embedForcing fSlow t_n H Y θ
      innerSolve rhs (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last) v0 := rfl

end ForcingAndStages

section SlowErrorAndExact

/-- Approximate slow local error vector `ε_n^s = ỹ_{n+1} - y_{n+1}^*`. -/
noncomputable def approxMRISlowError {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ExplicitMRIMethod s K) (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E)
    (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E) : E :=
  M.approxMRIEmbedding innerSolve fSlow fFast t_n H y_n -
    M.approxMRISolution innerSolve fSlow fFast t_n H y_n

/-- Definitional unfolding of `approxMRISlowError`. -/
lemma approxMRISlowError_def {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ExplicitMRIMethod s K) (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E)
    (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E) :
    M.approxMRISlowError innerSolve fSlow fFast t_n H y_n =
      M.approxMRIEmbedding innerSolve fSlow fFast t_n H y_n -
        M.approxMRISolution innerSolve fSlow fFast t_n H y_n := rfl

/-- Evaluation formula for `approxMRISlowError`. -/
@[simp, grind =] lemma approxMRISlowError_apply {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K) (innerSolve : (ℝ → E → E) → ℝ → ℝ → E → E)
    (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E) :
    M.approxMRISlowError innerSolve fSlow fFast t_n H y_n =
      M.approxMRIEmbedding innerSolve fSlow fFast t_n H y_n -
        M.approxMRISolution innerSolve fSlow fFast t_n H y_n := rfl

/-- Exact inner-ODE stage solution property for an MRI method: `Y 0 = y_n` and each stage `i > 0`
solves `v_i'(θ) = fFast(θ, v_i(θ)) + r_i(θ)` on `[θ_{0,i}, θ_{F,i}]` with `v_i(θ_{0,i}) = v_{0,i}`
and `Y_i = v_i(θ_{F,i})`. -/
def IsExactMRIStages {s K : ℕ} [NeZero s] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ExplicitMRIMethod s K) (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E)
    (Y : Fin s → E) (v : Fin s → ℝ → E) : Prop :=
  Y 0 = y_n ∧
    (∀ i : Fin s, 0 < i.1 → v i (M.stageThetaZero t_n H i) = ∑ j : Fin s, M.initWeights i j • Y j) ∧
    (∀ i : Fin s, 0 < i.1 →
      ∀ θ ∈ Set.Icc (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i),
        HasDerivWithinAt (v i) (fFast θ (v i θ) + M.stageForcing fSlow t_n H Y i θ)
          (Set.Icc (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i)) θ) ∧
    (∀ i : Fin s, 0 < i.1 → Y i = v i (M.stageThetaEnd t_n H i))

/-- Definitional equality unfolding `IsExactMRIStages`. -/
lemma isExactMRIStages_def {s K : ℕ} [NeZero s] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : ExplicitMRIMethod s K) (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E)
    (Y : Fin s → E) (v : Fin s → ℝ → E) :
    M.IsExactMRIStages fSlow fFast t_n H y_n Y v =
      (Y 0 = y_n ∧
        (∀ i : Fin s, 0 < i.1 →
          v i (M.stageThetaZero t_n H i) = ∑ j : Fin s, M.initWeights i j • Y j) ∧
        (∀ i : Fin s, 0 < i.1 →
          ∀ θ ∈ Set.Icc (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i),
            HasDerivWithinAt (v i) (fFast θ (v i θ) + M.stageForcing fSlow t_n H Y i θ)
              (Set.Icc (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i)) θ) ∧
        (∀ i : Fin s, 0 < i.1 → Y i = v i (M.stageThetaEnd t_n H i))) := rfl

/-- Characterization of `ExplicitMRIMethod.IsExactMRIStages`. -/
@[simp, grind =] lemma isExactMRIStages_iff {s K : ℕ} [NeZero s] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ExplicitMRIMethod s K} {fSlow fFast : ℝ → E → E}
    {t_n H : ℝ} {y_n : E} {Y : Fin s → E} {v : Fin s → ℝ → E} :
    M.IsExactMRIStages fSlow fFast t_n H y_n Y v ↔
      Y 0 = y_n ∧
        (∀ i : Fin s, 0 < i.1 →
          v i (M.stageThetaZero t_n H i) = ∑ j : Fin s, M.initWeights i j • Y j) ∧
        (∀ i : Fin s, 0 < i.1 →
          ∀ θ ∈ Set.Icc (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i),
            HasDerivWithinAt (v i) (fFast θ (v i θ) + M.stageForcing fSlow t_n H Y i θ)
              (Set.Icc (M.stageThetaZero t_n H i) (M.stageThetaEnd t_n H i)) θ) ∧
        (∀ i : Fin s, 0 < i.1 → Y i = v i (M.stageThetaEnd t_n H i)) := Iff.rfl

/-- Exact embedded MRI step relation: `(y_next, y_tilde)` arise from exact inner stage solutions
`IsExactMRIStages` together with an exact embedded final-stage solve using `embedForcing`. -/
def IsExactMRIStep {s K : ℕ} [NeZero s] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ExplicitMRIMethod s K) (fSlow fFast : ℝ → E → E) (t_n H : ℝ)
    (y_n y_next y_tilde : E) : Prop :=
  ∃ Y : Fin s → E, ∃ v : Fin s → ℝ → E, ∃ v_tilde : ℝ → E,
    let last := lastStage s
    M.IsExactMRIStages fSlow fFast t_n H y_n Y v ∧
      v_tilde (M.stageThetaZero t_n H last) = ∑ j : Fin s, M.initWeights last j • Y j ∧
      (∀ θ ∈ Set.Icc (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last),
        HasDerivWithinAt v_tilde (fFast θ (v_tilde θ) + M.embedForcing fSlow t_n H Y θ)
          (Set.Icc (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last)) θ) ∧
      y_next = Y last ∧ y_tilde = v_tilde (M.stageThetaEnd t_n H last)

/-- Definitional equality unfolding `IsExactMRIStep`. -/
lemma isExactMRIStep_def {s K : ℕ} [NeZero s] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : ExplicitMRIMethod s K) (fSlow fFast : ℝ → E → E) (t_n H : ℝ)
    (y_n y_next y_tilde : E) :
    M.IsExactMRIStep fSlow fFast t_n H y_n y_next y_tilde =
      (∃ Y : Fin s → E, ∃ v : Fin s → ℝ → E, ∃ v_tilde : ℝ → E,
        let last := lastStage s
        M.IsExactMRIStages fSlow fFast t_n H y_n Y v ∧
          v_tilde (M.stageThetaZero t_n H last) = ∑ j : Fin s, M.initWeights last j • Y j ∧
          (∀ θ ∈ Set.Icc (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last),
            HasDerivWithinAt v_tilde (fFast θ (v_tilde θ) + M.embedForcing fSlow t_n H Y θ)
              (Set.Icc (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last)) θ) ∧
          y_next = Y last ∧ y_tilde = v_tilde (M.stageThetaEnd t_n H last)) := rfl

/-- Characterization of `ExplicitMRIMethod.IsExactMRIStep`. -/
@[simp, grind =] lemma isExactMRIStep_iff {s K : ℕ} [NeZero s] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ExplicitMRIMethod s K} {fSlow fFast : ℝ → E → E}
    {t_n H : ℝ} {y_n y_next y_tilde : E} :
    M.IsExactMRIStep fSlow fFast t_n H y_n y_next y_tilde ↔
      ∃ Y : Fin s → E, ∃ v : Fin s → ℝ → E, ∃ v_tilde : ℝ → E,
        let last := lastStage s
        M.IsExactMRIStages fSlow fFast t_n H y_n Y v ∧
          v_tilde (M.stageThetaZero t_n H last) = ∑ j : Fin s, M.initWeights last j • Y j ∧
          (∀ θ ∈ Set.Icc (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last),
            HasDerivWithinAt v_tilde (fFast θ (v_tilde θ) + M.embedForcing fSlow t_n H Y θ)
              (Set.Icc (M.stageThetaZero t_n H last) (M.stageThetaEnd t_n H last)) θ) ∧
          y_next = Y last ∧ y_tilde = v_tilde (M.stageThetaEnd t_n H last) := Iff.rfl

end SlowErrorAndExact

end ExplicitMRIMethod

section ConcreteMRIMethods

/-- Minimal 2-abscissa explicit Lie-splitting MRI method (`s = 2`, `K = 1`): stage 0 stores `y_n`,
stage 1 integrates `fFast + fSlow(t_n, Y_0)` on `[t_n, t_n + H]`, and the embedded forcing vanishes.
-/
def eulerMRI2Method : ExplicitMRIMethod 2 1 where
  nodes := fun i ↦ if i.1 = 0 then 0 else 1
  stageStart := fun _ ↦ 0
  stageEnd := fun i ↦ if i.1 = 0 then 0 else 1
  initWeights := Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then 1 else 0
  gamma := fun i j _ ↦ if i.1 = 1 ∧ j.1 = 0 then 1 else 0
  embedGamma := fun _ _ ↦ 0

/-- `eulerMRI2Method` is explicit. -/
theorem eulerMRI2Method_isExplicit : eulerMRI2Method.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eulerMRI2Method]

/-- `eulerMRI2Method` is normalized. -/
theorem eulerMRI2Method_isNormalized : eulerMRI2Method.IsNormalized := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> norm_num [eulerMRI2Method]
  · fin_cases i
    · contradiction
    · rw [Fin.sum_univ_two]; norm_num [eulerMRI2Method]

/-- Stage-forcing evaluation for `eulerMRI2Method`: stage 1 forcing equals `fSlow t_n (Y 0)`. -/
theorem eulerMRI2Method_stageForcing_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 2 → E) (θ : ℝ) :
    eulerMRI2Method.stageForcing fSlow t_n H Y 1 θ = fSlow t_n (Y 0) := by
  simp [eulerMRI2Method]

/-- Second-order 3-abscissa explicit embedded MRI method `MERK21` (`c = [0, 1/2, 1]`). -/
noncomputable def merk21Method : ExplicitMRIMethod 3 2 where
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1
  stageStart := fun _ ↦ 0
  stageEnd := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1
  initWeights := Matrix.of fun i j ↦ if 0 < i.1 ∧ j.1 = 0 then 1 else 0
  gamma := fun i j k ↦
    match i.1, j.1, k.1 with
    | 1, 0, 0 => 1
    | 2, 0, 0 => 1
    | 2, 0, 1 => -2
    | 2, 1, 1 => 2
    | _, _, _ => 0
  embedGamma := fun j k ↦ match j.1, k.1 with | 0, 0 => 1 | _, _ => 0

/-- `merk21Method` is explicit. -/
theorem merk21Method_isExplicit : merk21Method.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact False.elim (by revert hij; decide)
    | exact ⟨by simp [merk21Method], fun k ↦ by fin_cases k <;> simp [merk21Method]⟩

/-- `merk21Method` is normalized. -/
theorem merk21Method_isNormalized : merk21Method.IsNormalized := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> norm_num [merk21Method]
  · fin_cases i
    · contradiction
    · rw [Fin.sum_univ_three]; norm_num [merk21Method]
    · rw [Fin.sum_univ_three]; norm_num [merk21Method]

/-- Stage-1 forcing evaluation for `merk21Method`: `r_{n,2}(θ) = fSlow(t_n, Y_0)`. -/
theorem merk21Method_stageForcing_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 3 → E) (θ : ℝ) :
    merk21Method.stageForcing fSlow t_n H Y 1 θ = fSlow t_n (Y 0) := by
  simp [merk21Method, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Stage-2 forcing evaluation for `merk21Method` with `H ≠ 0`:
`r_n(t_n + τ) = fSlow(t_n, Y_0) + (2 * (τ / H)) • (fSlow(t_n + H / 2, Y_1) - fSlow(t_n, Y_0))`. -/
theorem merk21Method_stageForcing_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 3 → E) (τ : ℝ) :
    merk21Method.stageForcing fSlow t_n H Y 2 (t_n + τ) =
      fSlow t_n (Y 0) +
        (2 * (τ / H)) • (fSlow (t_n + 1 / 2 * H) (Y 1) - fSlow t_n (Y 0)) := by
  simp only [ExplicitMRIMethod.stageForcing_apply, hH, ↓reduceIte, add_sub_cancel_left,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    ExplicitMRIMethod.stageThetaEnd_apply, merk21Method, zero_mul, add_zero, pow_zero, pow_one,
    mul_one, zero_smul, zero_add, add_zero, one_smul]
  rw [smul_sub, neg_mul, neg_smul]
  abel

/-- Embedded forcing evaluation for `merk21Method`: `r̃_n(θ) = fSlow(t_n, Y_0)`. -/
theorem merk21Method_embedForcing {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 3 → E) (θ : ℝ) :
    merk21Method.embedForcing fSlow t_n H Y θ = fSlow t_n (Y 0) := by
  simp [merk21Method, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Third-order 4-abscissa explicit embedded MRI method `MERK32` (`c = [0, 1/2, 2/3, 1]`). -/
noncomputable def merk32Method : ExplicitMRIMethod 4 2 where
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 2 / 3 | _ => 1
  stageStart := fun _ ↦ 0
  stageEnd := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 2 / 3 | _ => 1
  initWeights := Matrix.of fun i j ↦ if 0 < i.1 ∧ j.1 = 0 then 1 else 0
  gamma := fun i j k ↦
    match i.1, j.1, k.1 with
    | 1, 0, 0 => 1
    | 2, 0, 0 => 1
    | 2, 0, 1 => -2
    | 2, 1, 1 => 2
    | 3, 0, 0 => 1
    | 3, 0, 1 => -3 / 2
    | 3, 2, 1 => 3 / 2
    | _, _, _ => 0
  embedGamma := fun j k ↦
    match j.1, k.1 with
    | 0, 0 => 1
    | 0, 1 => -2
    | 1, 1 => 2
    | _, _ => 0

/-- `merk32Method` is explicit. -/
theorem merk32Method_isExplicit : merk32Method.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact False.elim (by revert hij; decide)
    | exact ⟨by simp [merk32Method], fun k ↦ by fin_cases k <;> simp [merk32Method]⟩

/-- `merk32Method` is normalized. -/
theorem merk32Method_isNormalized : merk32Method.IsNormalized := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> norm_num [merk32Method]
  · fin_cases i
    · contradiction
    · rw [Fin.sum_univ_four]; norm_num [merk32Method]
    · rw [Fin.sum_univ_four]; norm_num [merk32Method]
    · rw [Fin.sum_univ_four]; norm_num [merk32Method]

/-- Stage-3 and embedded forcing relation for `merk32Method`: `r̃_n(θ) = r_{n,3}(θ)`. -/
theorem merk32Method_embedForcing_eq_stageForcing_two {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 4 → E) (θ : ℝ) :
    merk32Method.embedForcing fSlow t_n H Y θ = merk32Method.stageForcing fSlow t_n H Y 2 θ := by
  simp only [ExplicitMRIMethod.embedForcing_apply, ExplicitMRIMethod.stageForcing_apply,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two, merk32Method]

/-- Stage-3 forcing evaluation for `merk32Method` with `H ≠ 0`: `r_n(t_n + τ)` equals
`fSlow(t_n, Y_0) + ((3 / 2) * (τ / H)) • (fSlow(t_n + (2 / 3) * H, Y_2) - fSlow(t_n, Y_0))`. -/
theorem merk32Method_stageForcing_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 4 → E) (τ : ℝ) :
    merk32Method.stageForcing fSlow t_n H Y 3 (t_n + τ) =
      fSlow t_n (Y 0) +
        (3 / 2 * (τ / H)) • (fSlow (t_n + 2 / 3 * H) (Y 2) - fSlow t_n (Y 0)) := by
  have h3 : (3 : Fin 4).1 = 3 := rfl
  simp only [ExplicitMRIMethod.stageForcing_apply, hH, ↓reduceIte, add_sub_cancel_left,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
    ExplicitMRIMethod.stageThetaEnd_apply, merk32Method, zero_mul, add_zero, pow_zero, pow_one,
    mul_one, zero_smul, zero_add]
  rw [one_smul, smul_sub, neg_div, neg_mul, neg_smul]
  abel

end ConcreteMRIMethods

end ExplicitMRI

/-! ### Section 2: WRMS Norm, Local Error Test, and Single-Rate I-Controller -/

section SingleRateControl

/-- Bridge between `NumericalAnalysis.wrmsNorm` and the exponent-`1/2` formula with absolute
components `(|eps j| / w j) ^ 2`. -/
theorem wrmsNorm_eq_rpow {N : ℕ} (w eps : Fin N → ℝ) :
    NumericalAnalysis.wrmsNorm w eps =
      ((1 / (N : ℝ)) * ∑ j : Fin N, (|eps j| / w j) ^ 2) ^ (1 / 2 : ℝ) := by
  rw [NumericalAnalysis.wrmsNorm_def, Real.sqrt_eq_rpow, ← one_div (N : ℝ)]
  have hsum : (∑ j : Fin N, (eps j / w j) ^ 2) = ∑ j : Fin N, (|eps j| / w j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, div_pow, sq_abs]
  rw [hsum]

/-- Exact bridge between `NumericalAnalysis.wrmsNorm` with `wrmsWeights reltol abstol y` and
the weighted root-mean-square formula with `reltol * |y j| + abstol j`. -/
theorem wrmsNorm_wrmsWeights_eq_rpow {N : ℕ} (reltol : ℝ) (abstol y eps : Fin N → ℝ) :
    NumericalAnalysis.wrmsNorm (NumericalAnalysis.wrmsWeights reltol abstol y) eps =
      ((1 / (N : ℝ)) *
        ∑ j : Fin N, (|eps j| / (reltol * |y j| + abstol j)) ^ 2) ^ (1 / 2 : ℝ) := by
  rw [wrmsNorm_eq_rpow]
  simp only [NumericalAnalysis.wrmsWeights_apply]

/-- Strict local error acceptance test `‖ε‖_WRMS < 1`. -/
def localErrorTest {N : ℕ} (w eps : Fin N → ℝ) : Prop :=
  NumericalAnalysis.wrmsNorm w eps < 1

/-- Definitional equality unfolding `localErrorTest`. -/
lemma localErrorTest_def {N : ℕ} (w eps : Fin N → ℝ) :
    localErrorTest w eps = (NumericalAnalysis.wrmsNorm w eps < 1) := rfl

/-- Characterization of `localErrorTest`. -/
@[simp, grind =] lemma localErrorTest_iff {N : ℕ} {w eps : Fin N → ℝ} :
    localErrorTest w eps ↔ NumericalAnalysis.wrmsNorm w eps < 1 := Iff.rfl

/-- Non-strict local error acceptance test `‖ε‖_WRMS ≤ 1`. -/
def localErrorTestLe {N : ℕ} (w eps : Fin N → ℝ) : Prop :=
  NumericalAnalysis.wrmsNorm w eps ≤ 1

/-- Definitional equality unfolding `localErrorTestLe`. -/
lemma localErrorTestLe_def {N : ℕ} (w eps : Fin N → ℝ) :
    localErrorTestLe w eps = (NumericalAnalysis.wrmsNorm w eps ≤ 1) := rfl

/-- Characterization of `localErrorTestLe`. -/
@[simp, grind =] lemma localErrorTestLe_iff {N : ℕ} {w eps : Fin N → ℝ} :
    localErrorTestLe w eps ↔ NumericalAnalysis.wrmsNorm w eps ≤ 1 := Iff.rfl

/-- Strict error test acceptance implies non-strict acceptance. -/
theorem localErrorTest.le {N : ℕ} {w eps : Fin N → ℝ} (h : localErrorTest w eps) :
    localErrorTestLe w eps :=
  le_of_lt h

/-- Single-rate I-controller step-size update
`h̃ = σ * h * (tol / normEps) ^ (1 / (p + 1))`. -/
noncomputable def iControllerStep (h normEps tol σ : ℝ) (p : ℕ) : ℝ :=
  σ * h * (tol / normEps) ^ (1 / ((p : ℝ) + 1))

/-- Definitional unfolding of `iControllerStep`. -/
lemma iControllerStep_def (h normEps tol σ : ℝ) (p : ℕ) :
    iControllerStep h normEps tol σ p = σ * h * (tol / normEps) ^ (1 / ((p : ℝ) + 1)) := rfl

/-- Evaluation formula for `iControllerStep`. -/
@[simp, grind =] lemma iControllerStep_apply (h normEps tol σ : ℝ) (p : ℕ) :
    iControllerStep h normEps tol σ p = σ * h * (tol / normEps) ^ (1 / ((p : ℝ) + 1)) := rfl

/-- Positivity of `iControllerStep` whenever `0 < h`, `0 < normEps`, `0 < tol`, and `0 < σ`. -/
theorem iControllerStep_pos {h normEps tol σ : ℝ} (hh : 0 < h) (hnorm : 0 < normEps)
    (htol : 0 < tol) (hσ : 0 < σ) (p : ℕ) :
    0 < iControllerStep h normEps tol σ p := by
  rw [iControllerStep_apply]
  exact mul_pos (mul_pos hσ hh) (Real.rpow_pos_of_pos (div_pos htol hnorm) _)

/-- Antitonicity of `iControllerStep` in `normEps` when `0 ≤ h`, `0 ≤ tol`, `0 ≤ σ`, and
`0 < normEps₁ ≤ normEps₂`. -/
theorem iControllerStep_anti_normEps {h normEps₁ normEps₂ tol σ : ℝ} (hh : 0 ≤ h)
    (h1 : 0 < normEps₁) (h12 : normEps₁ ≤ normEps₂) (htol : 0 ≤ tol) (hσ : 0 ≤ σ) (p : ℕ) :
    iControllerStep h normEps₂ tol σ p ≤ iControllerStep h normEps₁ tol σ p := by
  rw [iControllerStep_apply, iControllerStep_apply]
  have hdiv : tol / normEps₂ ≤ tol / normEps₁ :=
    div_le_div_of_nonneg_left htol h1 h12
  have hexp : 0 ≤ (1 : ℝ) / ((p : ℝ) + 1) := by positivity
  have hrpow : (tol / normEps₂) ^ (1 / ((p : ℝ) + 1)) ≤ (tol / normEps₁) ^ (1 / ((p : ℝ) + 1)) :=
    Real.rpow_le_rpow (div_nonneg htol (h1.trans_le h12).le) hdiv hexp
  exact mul_le_mul_of_nonneg_left hrpow (mul_nonneg hσ hh)

/-- Exact principal-error realization of the un-safeguarded I-controller (`σ = 1`):
`(iControllerStep h normEps tol 1 p) ^ (p + 1) * (normEps / h ^ (p + 1)) = tol`. -/
theorem iControllerStep_pow_mul_eq {h normEps tol : ℝ} (hh : h ≠ 0) (hnorm : 0 < normEps)
    (htol : 0 ≤ tol) (p : ℕ) :
    (iControllerStep h normEps tol 1 p) ^ (p + 1) * (normEps / h ^ (p + 1)) = tol := by
  rw [iControllerStep_apply, one_mul, mul_pow,
    ← Real.rpow_natCast ((tol / normEps) ^ (1 / ((p : ℝ) + 1))) (p + 1)]
  have hexp : (1 / ((p : ℝ) + 1)) * ((p + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    have hp : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp]
  rw [← Real.rpow_mul (div_nonneg htol hnorm.le), hexp, Real.rpow_one]
  have hpow : h ^ (p + 1) ≠ 0 := pow_ne_zero _ hh
  field_simp [hpow, hnorm.ne']

/-- Exact growth equivalence for the un-safeguarded I-controller (`σ = 1`): for `0 < h`, `0 < tol`,
and `0 < normEps`, `h ≤ iControllerStep h normEps tol 1 p ↔ normEps ≤ tol`. -/
theorem iControllerStep_ge_iff {h normEps tol : ℝ} (hh : 0 < h) (hnorm : 0 < normEps)
    (htol : 0 < tol) (p : ℕ) :
    h ≤ iControllerStep h normEps tol 1 p ↔ normEps ≤ tol := by
  rw [iControllerStep_apply, one_mul, le_mul_iff_one_le_right hh]
  have hexp_pos : (0 : ℝ) < 1 / ((p : ℝ) + 1) := by positivity
  have hdiv_nn : 0 ≤ tol / normEps := div_nonneg htol.le hnorm.le
  have hiff := Real.rpow_le_rpow_iff (z := 1 / ((p : ℝ) + 1)) zero_le_one hdiv_nn hexp_pos
  rw [Real.one_rpow] at hiff
  rw [hiff, one_le_div hnorm]

/-- Exact strict-growth equivalence for `σ = 1`:
`h < iControllerStep h normEps tol 1 p ↔ normEps < tol`. -/
theorem iControllerStep_gt_iff {h normEps tol : ℝ} (hh : 0 < h) (hnorm : 0 < normEps)
    (htol : 0 < tol) (p : ℕ) :
    h < iControllerStep h normEps tol 1 p ↔ normEps < tol := by
  rw [iControllerStep_apply, one_mul, lt_mul_iff_one_lt_right hh]
  have hexp_pos : (0 : ℝ) < 1 / ((p : ℝ) + 1) := by positivity
  have hdiv_nn : 0 ≤ tol / normEps := div_nonneg htol.le hnorm.le
  have hiff := Real.rpow_lt_rpow_iff (z := 1 / ((p : ℝ) + 1)) zero_le_one hdiv_nn hexp_pos
  rw [Real.one_rpow] at hiff
  rw [hiff, one_lt_div hnorm]

/-- Exact shrinkage equivalence for `σ = 1`:
`iControllerStep h normEps tol 1 p < h ↔ tol < normEps`. -/
theorem iControllerStep_lt_iff {h normEps tol : ℝ} (hh : 0 < h) (hnorm : 0 < normEps)
    (htol : 0 < tol) (p : ℕ) :
    iControllerStep h normEps tol 1 p < h ↔ tol < normEps := by
  rw [← not_iff_not, not_lt, not_lt]
  exact iControllerStep_ge_iff hh hnorm htol p

/-- Erratum 1 (growth counterexample on genuine WRMS inputs): for `y = ![1, 1]`, `reltol = 0`,
`abstol = ![1, 1]`, `eps = ![9 / 25, 9 / 25]`, `tol = 1 / 2`, `h = 1`, and `p = 1`, the WRMS norm
satisfies `‖eps‖ = 9 / 25 < 1 / 2 = tol` so the step strictly grows (`1 < iControllerStep ...`),
even though `‖eps‖ ^ (1 / (p + 1)) = 3 / 5 > 1 / 2 = tol`. -/
theorem erratum_iController_growth_counterexample :
    let w := NumericalAnalysis.wrmsWeights 0 (![1, 1] : Fin 2 → ℝ) ![1, 1]
    let eps : Fin 2 → ℝ := ![9 / 25, 9 / 25]
    let normEps := NumericalAnalysis.wrmsNorm w eps
    normEps = 9 / 25 ∧
      localErrorTest w eps ∧
      1 < iControllerStep 1 normEps (1 / 2) 1 1 ∧
      (1 / 2 : ℝ) < normEps ^ (1 / ((1 : ℕ) + 1 : ℝ)) := by
  intro w eps normEps
  have hw : ∀ j : Fin 2, w j = 1 := fun j ↦ by fin_cases j <;> norm_num [w]
  have hnorm : normEps = 9 / 25 := by
    dsimp only [normEps]
    rw [NumericalAnalysis.wrmsNorm_def, Fin.sum_univ_two, hw 0, hw 1]
    have hrad : ((2 : ℕ) : ℝ)⁻¹ * ((eps 0 / 1) ^ 2 + (eps 1 / 1) ^ 2) = (9 / 25) ^ 2 := by
      norm_num [eps]
    rw [hrad, Real.sqrt_sq (by norm_num)]
  have hlt1 : localErrorTest w eps := by
    rw [localErrorTest_iff]; change normEps < 1; rw [hnorm]; norm_num
  have hgrow : 1 < iControllerStep 1 normEps (1 / 2) 1 1 := by
    rw [iControllerStep_gt_iff zero_lt_one (by rw [hnorm]; norm_num) (by norm_num) 1, hnorm]
    norm_num
  have hrpow : (1 / 2 : ℝ) < normEps ^ (1 / ((1 : ℕ) + 1 : ℝ)) := by
    rw [hnorm, show (1 : ℝ) / ((1 : ℕ) + 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hnorm, hlt1, hgrow, hrpow⟩

/-- Erratum 1 (reverse shrinkage counterexample on genuine WRMS inputs): for `w = ![1, 1]`,
`eps = ![3, 3]`, `tol = 2`, `h = 1`, and `p = 1`, `‖eps‖ ^ (1 / (p + 1)) = √3 ≤ 2 = tol` holds, yet
the step strictly shrinks (`iControllerStep 1 ‖eps‖ 2 1 1 < 1`). -/
theorem erratum_iController_shrink_counterexample :
    let w := NumericalAnalysis.wrmsWeights 0 (![1, 1] : Fin 2 → ℝ) ![1, 1]
    let eps : Fin 2 → ℝ := ![3, 3]
    let normEps := NumericalAnalysis.wrmsNorm w eps
    normEps = 3 ∧
      normEps ^ (1 / ((1 : ℕ) + 1 : ℝ)) ≤ 2 ∧
      iControllerStep 1 normEps 2 1 1 < 1 := by
  intro w eps normEps
  have hw : ∀ j : Fin 2, w j = 1 := fun j ↦ by fin_cases j <;> norm_num [w]
  have hnorm : normEps = 3 := by
    dsimp only [normEps]
    rw [NumericalAnalysis.wrmsNorm_def, Fin.sum_univ_two, hw 0, hw 1]
    have hrad : ((2 : ℕ) : ℝ)⁻¹ * ((eps 0 / 1) ^ 2 + (eps 1 / 1) ^ 2) = 3 ^ 2 := by
      norm_num [eps]
    rw [hrad, Real.sqrt_sq (by norm_num)]
  have hrpow : normEps ^ (1 / ((1 : ℕ) + 1 : ℝ)) ≤ 2 := by
    rw [hnorm, show (1 : ℝ) / ((1 : ℕ) + 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_le_iff]
    norm_num
  have hshrink : iControllerStep 1 normEps 2 1 1 < 1 := by
    rw [iControllerStep_lt_iff zero_lt_one (by rw [hnorm]; norm_num) (by norm_num) 1, hnorm]
    norm_num
  exact ⟨hnorm, hrpow, hshrink⟩

end SingleRateControl

/-! ### Section 3.1 & 3.1.1: Coupled Stepsize (`H-h`) Control and Asymptotic Limit -/

section CoupledControl

/-- MRI-CC slow step-size update `H^{CC}_{n+1} = H_n * ‖ε_n^s‖ ^ (-k₁ / P)`. -/
noncomputable def mriccNextStep (H normEpsS k₁ P : ℝ) : ℝ :=
  H * normEpsS ^ (-(k₁ / P))

/-- Definitional unfolding of `mriccNextStep`. -/
lemma mriccNextStep_def (H normEpsS k₁ P : ℝ) :
    mriccNextStep H normEpsS k₁ P = H * normEpsS ^ (-(k₁ / P)) := rfl

/-- Evaluation formula for `mriccNextStep`. -/
@[simp, grind =] lemma mriccNextStep_apply (H normEpsS k₁ P : ℝ) :
    mriccNextStep H normEpsS k₁ P = H * normEpsS ^ (-(k₁ / P)) := rfl

/-- Positivity of `mriccNextStep` for `0 < H` and `0 < normEpsS`. -/
theorem mriccNextStep_pos {H normEpsS : ℝ} (hH : 0 < H) (hS : 0 < normEpsS) (k₁ P : ℝ) :
    0 < mriccNextStep H normEpsS k₁ P :=
  mul_pos hH (Real.rpow_pos_of_pos hS _)

/-- When `‖ε_n^s‖ = 1`, `mriccNextStep` leaves `H` unchanged. -/
@[grind =] theorem mriccNextStep_one_error (H k₁ P : ℝ) :
    mriccNextStep H 1 k₁ P = H := by
  simp [mriccNextStep_apply]

/-- MRI-CC multirate ratio update
`M^{CC}_{n+1} = M_n * ‖ε_n^s‖ ^ (-((p + 1) * k₁ / (P * p))) * ‖ε_n^f‖ ^ (k₂ / p)`. -/
noncomputable def mriccNextRatio (M normEpsS normEpsF k₁ k₂ P p : ℝ) : ℝ :=
  M * normEpsS ^ (-(((p + 1) * k₁) / (P * p))) * normEpsF ^ (k₂ / p)

/-- Definitional unfolding of `mriccNextRatio`. -/
lemma mriccNextRatio_def (M normEpsS normEpsF k₁ k₂ P p : ℝ) :
    mriccNextRatio M normEpsS normEpsF k₁ k₂ P p =
      M * normEpsS ^ (-(((p + 1) * k₁) / (P * p))) * normEpsF ^ (k₂ / p) := rfl

/-- Evaluation formula for `mriccNextRatio`. -/
@[simp, grind =] lemma mriccNextRatio_apply (M normEpsS normEpsF k₁ k₂ P p : ℝ) :
    mriccNextRatio M normEpsS normEpsF k₁ k₂ P p =
      M * normEpsS ^ (-(((p + 1) * k₁) / (P * p))) * normEpsF ^ (k₂ / p) := rfl

/-- Positivity of `mriccNextRatio` for `0 < M`, `0 < normEpsS`, and `0 < normEpsF`. -/
theorem mriccNextRatio_pos {M normEpsS normEpsF : ℝ} (hM : 0 < M) (hS : 0 < normEpsS)
    (hF : 0 < normEpsF) (k₁ k₂ P p : ℝ) :
    0 < mriccNextRatio M normEpsS normEpsF k₁ k₂ P p :=
  mul_pos (mul_pos hM (Real.rpow_pos_of_pos hS _)) (Real.rpow_pos_of_pos hF _)

/-- Independent two-scale I-controller multirate ratio update
`M^I_{n+1} = M_n * ‖ε_n^s‖ ^ (-(1 / P)) * ‖ε_n^f‖ ^ (1 / p)`. -/
noncomputable def independentIRatio (M normEpsS normEpsF P p : ℝ) : ℝ :=
  M * normEpsS ^ (-(1 / P)) * normEpsF ^ (1 / p)

/-- Definitional unfolding of `independentIRatio`. -/
lemma independentIRatio_def (M normEpsS normEpsF P p : ℝ) :
    independentIRatio M normEpsS normEpsF P p =
      M * normEpsS ^ (-(1 / P)) * normEpsF ^ (1 / p) := rfl

/-- Evaluation formula for `independentIRatio`. -/
@[simp, grind =] lemma independentIRatio_apply (M normEpsS normEpsF P p : ℝ) :
    independentIRatio M normEpsS normEpsF P p =
      M * normEpsS ^ (-(1 / P)) * normEpsF ^ (1 / p) := rfl

/-- Positivity of `independentIRatio` for `0 < M`, `0 < normEpsS`, and `0 < normEpsF`. -/
theorem independentIRatio_pos {M normEpsS normEpsF : ℝ} (hM : 0 < M) (hS : 0 < normEpsS)
    (hF : 0 < normEpsF) (P p : ℝ) :
    0 < independentIRatio M normEpsS normEpsF P p :=
  mul_pos (mul_pos hM (Real.rpow_pos_of_pos hS _)) (Real.rpow_pos_of_pos hF _)

/-- Exact quotient identity comparing `mriccNextRatio` to `independentIRatio` for positive
`M, normEpsS, normEpsF, P, p`. -/
theorem mriccNextRatio_div_independentIRatio {M normEpsS normEpsF k₁ k₂ P p : ℝ}
    (hM : 0 < M) (hS : 0 < normEpsS) (hF : 0 < normEpsF) (hP : 0 < P) (hp : 0 < p) :
    mriccNextRatio M normEpsS normEpsF k₁ k₂ P p / independentIRatio M normEpsS normEpsF P p =
      normEpsS ^ (-(1 / P) * ((p + 1) * k₁ / p - 1)) * normEpsF ^ ((k₂ - 1) / p) := by
  rw [mriccNextRatio_apply, independentIRatio_apply]
  have hS_exp : -(((p + 1) * k₁) / (P * p)) - -(1 / P) = -(1 / P) * ((p + 1) * k₁ / p - 1) := by
    field_simp [hP.ne', hp.ne']
    ring
  have hF_exp : k₂ / p - 1 / p = (k₂ - 1) / p := by ring
  calc
    (M * normEpsS ^ (-(((p + 1) * k₁) / (P * p))) * normEpsF ^ (k₂ / p)) /
        (M * normEpsS ^ (-(1 / P)) * normEpsF ^ (1 / p))
        = (M / M) * (normEpsS ^ (-(((p + 1) * k₁) / (P * p))) / normEpsS ^ (-(1 / P))) *
            (normEpsF ^ (k₂ / p) / normEpsF ^ (1 / p)) := by ring
    _ = 1 * normEpsS ^ (-(((p + 1) * k₁) / (P * p)) - -(1 / P)) *
          normEpsF ^ (k₂ / p - 1 / p) := by
        rw [div_self hM.ne', ← Real.rpow_sub hS, ← Real.rpow_sub hF]
    _ = normEpsS ^ (-(1 / P) * ((p + 1) * k₁ / p - 1)) * normEpsF ^ ((k₂ - 1) / p) := by
        rw [one_mul, hS_exp, hF_exp]

/-- General asymptotic collapse of `M^{CC}_{n+1} / M^I_{n+1}` as `‖ε_n^f‖ → ∞` whenever `k₂ < 1`
and `0 < M, normEpsS, P, p`. -/
theorem mriccNextRatio_div_independentIRatio_tendsto {M normEpsS k₁ k₂ P p : ℝ}
    (hM : 0 < M) (hS : 0 < normEpsS) (hP : 0 < P) (hp : 0 < p) (hk₂ : k₂ < 1) :
    Filter.Tendsto
      (fun normEpsF : ℝ ↦
        mriccNextRatio M normEpsS normEpsF k₁ k₂ P p /
          independentIRatio M normEpsS normEpsF P p)
      Filter.atTop (nhds 0) := by
  have hexp_pos : 0 < (1 - k₂) / p := div_pos (sub_pos.mpr hk₂) hp
  have hpow :
      Filter.Tendsto (fun x : ℝ ↦ x ^ ((k₂ - 1) / p)) Filter.atTop (nhds 0) := by
    have hneg := tendsto_rpow_neg_atTop hexp_pos
    refine hneg.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
    have hkeq : -((1 - k₂) / p) = (k₂ - 1) / p := by ring
    rw [hkeq]
  have hlim := hpow.const_mul (normEpsS ^ (-(1 / P) * ((p + 1) * k₁ / p - 1)))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  exact (mriccNextRatio_div_independentIRatio hM hS hx hP hp).symm

/-- Constant nonzero sharpness check at `k₂ = 1`: the ratio `M^{CC}_{n+1} / M^I_{n+1}` is strictly
positive and independent of `normEpsF` (and equals `1` when `normEpsS = 1`). -/
theorem mriccNextRatio_div_independentIRatio_eq_of_k2_eq_one {M normEpsS normEpsF k₁ P p : ℝ}
    (hM : 0 < M) (hS : 0 < normEpsS) (hF : 0 < normEpsF) (hP : 0 < P) (hp : 0 < p) :
    mriccNextRatio M normEpsS normEpsF k₁ 1 P p / independentIRatio M normEpsS normEpsF P p =
      normEpsS ^ (-(1 / P) * ((p + 1) * k₁ / p - 1)) := by
  rw [mriccNextRatio_div_independentIRatio hM hS hF hP hp, sub_self, zero_div, Real.rpow_zero,
    mul_one]

/-- Paper parameter specialization (`k₁ = 0.42 = 21 / 50`, `k₂ = 0.44 = 11 / 25`): exact ratio
formula with fast exponent `-14 / (25 * p) = -0.56 / p`. -/
theorem mriccNextRatio_div_independentIRatio_fish_eq {M normEpsS normEpsF P p : ℝ}
    (hM : 0 < M) (hS : 0 < normEpsS) (hF : 0 < normEpsF) (hP : 0 < P) (hp : 0 < p) :
    mriccNextRatio M normEpsS normEpsF (21 / 50) (11 / 25) P p /
        independentIRatio M normEpsS normEpsF P p =
      normEpsS ^ (-(1 / P) * ((21 / 50) * (p + 1) / p - 1)) * normEpsF ^ (-(14 / (25 * p))) := by
  rw [mriccNextRatio_div_independentIRatio hM hS hF hP hp]
  have h1 : (p + 1) * (21 / 50) / p - 1 = (21 / 50) * (p + 1) / p - 1 := by ring
  have h2 : ((11 / 25 : ℝ) - 1) / p = -(14 / (25 * p)) := by ring
  rw [h1, h2]

/-- At the published parameters `(k₁, k₂) = (21 / 50, 11 / 25)` with `0 < p`, the fast-error
exponent `-14 / (25 * p)` is strictly negative. -/
theorem mriccNextRatio_div_independentIRatio_fish_exponent_neg {p : ℝ} (hp : 0 < p) :
    -(14 / (25 * p)) < 0 :=
  neg_lt_zero.mpr (by positivity)

/-- Asymptotic collapse to `0` at `(k₁, k₂) = (21 / 50, 11 / 25)` as `‖ε_n^f‖ → ∞`. -/
theorem mriccNextRatio_div_independentIRatio_fish_tendsto {M normEpsS P p : ℝ}
    (hM : 0 < M) (hS : 0 < normEpsS) (hP : 0 < P) (hp : 0 < p) :
    Filter.Tendsto
      (fun normEpsF : ℝ ↦
        mriccNextRatio M normEpsS normEpsF (21 / 50) (11 / 25) P p /
          independentIRatio M normEpsS normEpsF P p)
      Filter.atTop (nhds 0) :=
  mriccNextRatio_div_independentIRatio_tendsto hM hS hP hp (by norm_num)

end CoupledControl

/-! ### Section 3.2: `Decoupled` Multirate Control and Telescopic Nesting -/

section DecoupledControl

/-- Slow-scale step update under `Decoupled` multirate control: `H̃ = ctrlSlow H ‖ε^s‖`. -/
def decoupledSlowNext (ctrlSlow : ℝ → ℝ → ℝ) (H normEpsS : ℝ) : ℝ :=
  ctrlSlow H normEpsS

/-- Definitional unfolding of `decoupledSlowNext`. -/
lemma decoupledSlowNext_def (ctrlSlow : ℝ → ℝ → ℝ) :
    decoupledSlowNext ctrlSlow = fun H normEpsS ↦ ctrlSlow H normEpsS := rfl

/-- Evaluation formula for `decoupledSlowNext`. -/
@[simp, grind =] lemma decoupledSlowNext_apply (ctrlSlow : ℝ → ℝ → ℝ) (H normEpsS : ℝ) :
    decoupledSlowNext ctrlSlow H normEpsS = ctrlSlow H normEpsS := rfl

/-- Fast-scale step update under `Decoupled` multirate control: `h̃ = ctrlFast h ‖ε^f‖`. -/
def decoupledFastNext (ctrlFast : ℝ → ℝ → ℝ) (h normEpsF : ℝ) : ℝ :=
  ctrlFast h normEpsF

/-- Definitional unfolding of `decoupledFastNext`. -/
lemma decoupledFastNext_def (ctrlFast : ℝ → ℝ → ℝ) :
    decoupledFastNext ctrlFast = fun h normEpsF ↦ ctrlFast h normEpsF := rfl

/-- Evaluation formula for `decoupledFastNext`. -/
@[simp, grind =] lemma decoupledFastNext_apply (ctrlFast : ℝ → ℝ → ℝ) (h normEpsF : ℝ) :
    decoupledFastNext ctrlFast h normEpsF = ctrlFast h normEpsF := rfl

/-- Result of one attempted MRI step under `Decoupled` multirate control, bundling the stage
vectors `Y_i`, primary solution `y_{n+1}^*`, embedded solution `ỹ_{n+1}`, slow error estimate
`ε_n^s`, and predicted slow step `H̃`. -/
@[ext] structure MRIStepAttempt (s : ℕ) (E : Type*) where
  /-- Stage approximations `Y_i` (`i = 0, ..., s - 1`). -/
  stages : Fin s → E
  /-- Primary candidate step solution `y_{n+1}^*`. -/
  yStar : E
  /-- Embedded step solution `ỹ_{n+1}`. -/
  yTilde : E
  /-- Slow local error estimate `ε_n^s = ỹ_{n+1} - y_{n+1}^*`. -/
  epsSlow : E
  /-- Next candidate slow step size `H̃`. -/
  nextSlowStep : ℝ

/-- Single `Decoupled` MRI step attempt: runs `adaptiveSolve ctrlFast` on every active MRI stage
and on the embedded final stage, sets `epsSlow = ỹ_{n+1} - y_{n+1}^*`, and calls `ctrlSlow` on
`H` and `slowNorm epsSlow`. -/
noncomputable def stepAttemptDecoupled {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K)
    (adaptiveSolve : (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → E)
    (ctrlSlow ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E) : MRIStepAttempt s E where
  stages := M.approxMRIStages (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n
  yStar := M.approxMRISolution (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n
  yTilde := M.approxMRIEmbedding (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n
  epsSlow := M.approxMRISlowError (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n
  nextSlowStep := decoupledSlowNext ctrlSlow H
    (slowNorm (M.approxMRISlowError (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n))

/-- Definitional unfolding of `stepAttemptDecoupled`. -/
lemma stepAttemptDecoupled_def {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ExplicitMRIMethod s K)
    (adaptiveSolve : (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → E)
    (ctrlSlow ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E) :
    stepAttemptDecoupled M adaptiveSolve ctrlSlow ctrlFast slowNorm fSlow fFast t_n H y_n =
      { stages := M.approxMRIStages (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n
        yStar := M.approxMRISolution (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n
        yTilde := M.approxMRIEmbedding (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n
        epsSlow := M.approxMRISlowError (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n
        nextSlowStep := decoupledSlowNext ctrlSlow H
          (slowNorm (M.approxMRISlowError (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n)) } :=
  rfl

/-- Stage 0 identity for `stepAttemptDecoupled`: `stages 0 = y_n`. -/
@[simp, grind =] theorem stepAttemptDecoupled_stages_zero {s K : ℕ} [NeZero s] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (M : ExplicitMRIMethod s K)
    (adaptiveSolve : (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → E)
    (ctrlSlow ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E) :
    (stepAttemptDecoupled M adaptiveSolve ctrlSlow ctrlFast slowNorm fSlow fFast t_n H y_n).stages
        0 = y_n :=
  M.approxMRIStages_zero (adaptiveSolve ctrlFast) fSlow fFast t_n H y_n

/-- Slow local error identity for `stepAttemptDecoupled`: `epsSlow = yTilde - yStar`. -/
theorem stepAttemptDecoupled_epsSlow_eq {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K)
    (adaptiveSolve : (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → E)
    (ctrlSlow ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E) :
    let res := stepAttemptDecoupled M adaptiveSolve ctrlSlow ctrlFast slowNorm fSlow fFast t_n H y_n
    res.epsSlow = res.yTilde - res.yStar :=
  rfl

/-- Next slow step identity for `stepAttemptDecoupled`:
`nextSlowStep = ctrlSlow H (slowNorm (yTilde - yStar))`. -/
theorem stepAttemptDecoupled_nextSlowStep_eq {s K : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (M : ExplicitMRIMethod s K)
    (adaptiveSolve : (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → E)
    (ctrlSlow ctrlFast : ℝ → ℝ → ℝ) (slowNorm : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E) :
    let res := stepAttemptDecoupled M adaptiveSolve ctrlSlow ctrlFast slowNorm fSlow fFast t_n H y_n
    res.nextSlowStep = ctrlSlow H (slowNorm (res.yTilde - res.yStar)) :=
  rfl

/-- Decoupling invariance of inner stage solutions: changing `ctrlSlow` or `slowNorm` leaves
`stages`, `yStar`, `yTilde`, and `epsSlow` completely invariant. -/
theorem stepAttemptDecoupled_stages_indep_ctrlSlow {s K : ℕ} [NeZero s] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (M : ExplicitMRIMethod s K)
    (adaptiveSolve : (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → E)
    (ctrlSlow₁ ctrlSlow₂ ctrlFast : ℝ → ℝ → ℝ) (slowNorm₁ slowNorm₂ : E → ℝ)
    (fSlow fFast : ℝ → E → E) (t_n H : ℝ) (y_n : E) :
    let r₁ :=
      stepAttemptDecoupled M adaptiveSolve ctrlSlow₁ ctrlFast slowNorm₁ fSlow fFast t_n H y_n
    let r₂ :=
      stepAttemptDecoupled M adaptiveSolve ctrlSlow₂ ctrlFast slowNorm₂ fSlow fFast t_n H y_n
    r₁.stages = r₂.stages ∧ r₁.epsSlow = r₂.epsSlow :=
  ⟨rfl, rfl⟩

/-- Evaluation of `decoupledFastNext` with an `iControllerStep` fast controller at tolerance `1`:
depends solely on `(h, normEpsF)` (independent of slow step sizes and slow errors). -/
theorem decoupledFastNext_iController_indep_slow (h normEpsF σ : ℝ) (p : ℕ) :
    decoupledFastNext (fun s err ↦ iControllerStep s err 1 σ p) h normEpsF =
      iControllerStep h normEpsF 1 σ p := rfl

/-- Uniform-grid Forward Euler inner solver over `N` substeps from `θ₀` to `θF` (returning `v₀`
when `N = 0`), used to instantiate concrete `stepAttemptDecoupled` rollouts. -/
noncomputable def uniformEulerInnerSolve {E : Type*} [AddCommMonoid E] [Module ℝ E] (N : ℕ) :
    (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → E :=
  fun _ rhs θ₀ θF v₀ ↦
    if N = 0 then v₀
    else
      let h := (θF - θ₀) / (N : ℝ)
      NumericalAnalysis.nonautoVariableRollout (forwardEulerTableau.explicitStepNonauto rhs)
        (fun k ↦ θ₀ + (k : ℝ) * h) v₀ N

/-- Concrete 1-substep `uniformEulerInnerSolve` evaluates to one Forward Euler step across
`[θ₀, θF]`. -/
theorem uniformEulerInnerSolve_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ctrlFast : ℝ → ℝ → ℝ) (rhs : ℝ → E → E) (θ₀ θF : ℝ) (v₀ : E) :
    uniformEulerInnerSolve 1 ctrlFast rhs θ₀ θF v₀ = v₀ + (θF - θ₀) • rhs θ₀ v₀ := by
  simp [uniformEulerInnerSolve, NumericalAnalysis.nonautoVariableRollout_succ,
    ButcherTableau.forwardEulerTableau_explicitStepNonauto_eq]

/-- Concrete 2-substep `uniformEulerInnerSolve` evaluates to two half-interval Forward Euler steps
across `[θ₀, θF]`. -/
theorem uniformEulerInnerSolve_two {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ctrlFast : ℝ → ℝ → ℝ) (rhs : ℝ → E → E) (θ₀ θF : ℝ) (v₀ : E) :
    let h := (θF - θ₀) / 2
    let v₁ := v₀ + h • rhs θ₀ v₀
    uniformEulerInnerSolve 2 ctrlFast rhs θ₀ θF v₀ = v₁ + h • rhs (θ₀ + h) v₁ := by
  intro h v₁
  simp only [uniformEulerInnerSolve, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
    NumericalAnalysis.nonautoVariableRollout_succ, NumericalAnalysis.nonautoVariableRollout_zero,
    ButcherTableau.forwardEulerTableau_explicitStepNonauto_eq]
  push_cast
  norm_num
  dsimp only [h, v₁]
  rw [show 2 * ((θF - θ₀) / 2) - (θF - θ₀) / 2 = (θF - θ₀) / 2 by ring]

/-- Concrete non-degenerate `MRIStepAttempt` witness pairing `merk21Method` with two
`iControllerStep` controllers (`tol = 1`, `σ = 9 / 10`, `P = p = 2`) on the linear decoupled
system `fSlow _ u = ![-u 0, 0]`, `fFast _ u = ![0, -2 * u 1]`, `y₀ = ![1, 1]`, `H = 1 / 2`,
exhibiting non-zero slow error `epsSlow` (`epsSlow 0 = -1 / 16`) and positive `nextSlowStep`. -/
theorem stepAttemptDecoupled_merk21_iController_witness :
    let w := NumericalAnalysis.wrmsWeights 0 (![1, 1] : Fin 2 → ℝ) ![1, 1]
    let ctrlSlow := fun H err ↦ iControllerStep H err 1 (9 / 10) 2
    let ctrlFast := fun h err ↦ iControllerStep h err 1 (9 / 10) 2
    let fSlow : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ u ↦ ![-u 0, 0]
    let fFast : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ u ↦ ![0, -2 * u 1]
    let res := stepAttemptDecoupled merk21Method (uniformEulerInnerSolve 2)
      ctrlSlow ctrlFast (NumericalAnalysis.wrmsNorm w) fSlow fFast 0 (1 / 2) ![1, 1]
    res.stages 0 = ![1, 1] ∧
      res.epsSlow = res.yTilde - res.yStar ∧
      res.epsSlow 0 = -(1 / 16) ∧
      0 < res.nextSlowStep := by
  intro w ctrlSlow ctrlFast fSlow fFast res
  have hY0 : res.stages 0 = ![1, 1] :=
    stepAttemptDecoupled_stages_zero merk21Method (uniformEulerInnerSolve 2)
      ctrlSlow ctrlFast (NumericalAnalysis.wrmsNorm w) fSlow fFast 0 (1 / 2) ![1, 1]
  have hY1 : res.stages 1 = ![3 / 4, 9 / 16] := by
    have h1 : res.stages 1 = uniformEulerInnerSolve 2 ctrlFast
        (fun θ u ↦ fFast θ u + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 1 θ)
        (merk21Method.stageThetaZero 0 (1 / 2) 1)
        (merk21Method.stageThetaEnd 0 (1 / 2) 1)
        (∑ j : Fin 3, merk21Method.initWeights 1 j • res.stages j) :=
      merk21Method.approxMRIStages_eq_of_isExplicit merk21Method_isExplicit
        (uniformEulerInnerSolve 2 ctrlFast) fSlow fFast 0 (1 / 2) ![1, 1]
        (i := (1 : Fin 3)) (by decide)
    have hinit1 : (∑ j : Fin 3, merk21Method.initWeights 1 j • res.stages j) = res.stages 0 := by
      rw [Fin.sum_univ_three]
      simp [merk21Method]
    have hθ0 : merk21Method.stageThetaZero 0 (1 / 2) 1 = 0 := by simp [merk21Method]
    have hθF : merk21Method.stageThetaEnd 0 (1 / 2) 1 = 1 / 4 := by norm_num [merk21Method]
    rw [h1, uniformEulerInnerSolve_two, hinit1, hθ0, hθF,
      merk21Method_stageForcing_one, merk21Method_stageForcing_one, hY0]
    ext k
    fin_cases k <;> norm_num [fSlow, fFast]
  have hY2 : res.yStar = ![9 / 16, 1 / 4] := by
    change res.stages 2 = _
    have h2 : res.stages 2 = uniformEulerInnerSolve 2 ctrlFast
        (fun θ u ↦ fFast θ u + merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 2 θ)
        (merk21Method.stageThetaZero 0 (1 / 2) 2)
        (merk21Method.stageThetaEnd 0 (1 / 2) 2)
        (∑ j : Fin 3, merk21Method.initWeights 2 j • res.stages j) :=
      merk21Method.approxMRIStages_eq_of_isExplicit merk21Method_isExplicit
        (uniformEulerInnerSolve 2 ctrlFast) fSlow fFast 0 (1 / 2) ![1, 1]
        (i := (2 : Fin 3)) (by decide)
    have hinit2 : (∑ j : Fin 3, merk21Method.initWeights 2 j • res.stages j) = res.stages 0 := by
      rw [Fin.sum_univ_three]
      simp [merk21Method]
    have hθ0 : merk21Method.stageThetaZero 0 (1 / 2) 2 = 0 := by simp [merk21Method]
    have hθF : merk21Method.stageThetaEnd 0 (1 / 2) 2 = 1 / 2 := by norm_num [merk21Method]
    have hforc0 :
        merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 2 0 = fSlow 0 (res.stages 0) := by
      have hm := merk21Method_stageForcing_two fSlow 0 (H := (1 / 2 : ℝ)) (by norm_num) res.stages 0
      simpa using hm
    have hforcq :
        merk21Method.stageForcing fSlow 0 (1 / 2) res.stages 2 (1 / 4) =
          fSlow (1 / 4) (res.stages 1) := by
      have hm :=
        merk21Method_stageForcing_two fSlow 0 (H := (1 / 2 : ℝ)) (by norm_num) res.stages (1 / 4)
      rw [zero_add] at hm
      rw [hm, show (2 : ℝ) * ((1 / 4) / (1 / 2)) = 1 by norm_num, one_smul,
        show (0 : ℝ) + 1 / 2 * (1 / 2) = 1 / 4 by norm_num]
      abel
    rw [h2, uniformEulerInnerSolve_two, hinit2, hθ0, hθF, zero_add]
    have hlen : ((1 / 2 : ℝ) - 0) / 2 = 1 / 4 := by norm_num
    rw [hlen, hforc0, hforcq, hY0, hY1]
    ext k
    fin_cases k <;> norm_num [fSlow, fFast]
  have hYt : res.yTilde = ![1 / 2, 1 / 4] := by
    change uniformEulerInnerSolve 2 ctrlFast
        (fun θ u ↦ fFast θ u + merk21Method.embedForcing fSlow 0 (1 / 2) res.stages θ)
        (merk21Method.stageThetaZero 0 (1 / 2) 2)
        (merk21Method.stageThetaEnd 0 (1 / 2) 2)
        (∑ j : Fin 3, merk21Method.initWeights 2 j • res.stages j) = ![1 / 2, 1 / 4]
    have hinit2 : (∑ j : Fin 3, merk21Method.initWeights 2 j • res.stages j) = res.stages 0 := by
      rw [Fin.sum_univ_three]
      simp [merk21Method]
    have hθ0 : merk21Method.stageThetaZero 0 (1 / 2) 2 = 0 := by simp [merk21Method]
    have hθF : merk21Method.stageThetaEnd 0 (1 / 2) 2 = 1 / 2 := by norm_num [merk21Method]
    rw [uniformEulerInnerSolve_two, hinit2, hθ0, hθF,
      merk21Method_embedForcing, merk21Method_embedForcing, hY0]
    ext k
    fin_cases k <;> norm_num [fSlow, fFast]
  have heps0 : res.epsSlow 0 = -(1 / 16) := by
    change (res.yTilde - res.yStar) 0 = -(1 / 16)
    rw [hYt, hY2]
    norm_num
  have hnorm_pos : 0 < NumericalAnalysis.wrmsNorm w res.epsSlow := by
    rw [NumericalAnalysis.wrmsNorm_def, Real.sqrt_pos, Fin.sum_univ_two]
    have hw0 : w 0 = 1 := by norm_num [w]
    have hsum_pos : 0 < (res.epsSlow 0 / w 0) ^ 2 + (res.epsSlow 1 / w 1) ^ 2 := by
      rw [hw0, heps0]
      positivity
    positivity
  have hnext_pos : 0 < res.nextSlowStep := by
    change 0 < iControllerStep (1 / 2) (NumericalAnalysis.wrmsNorm w res.epsSlow) 1 (9 / 10) 2
    exact iControllerStep_pos (by norm_num) hnorm_pos one_pos (by norm_num) 2
  exact ⟨hY0, rfl, heps0, hnext_pos⟩

/-- Multi-scale decoupled step-size update across `m` time scales: scale `k` updates using only
its own single-rate controller `ctrls k`, current step `steps k`, and error norm `errors k`. -/
def telescopicDecoupledUpdate {m : ℕ} (ctrls : Fin m → ℝ → ℝ → ℝ) (steps errors : Fin m → ℝ)
    (k : Fin m) : ℝ :=
  ctrls k (steps k) (errors k)

/-- Definitional unfolding of `telescopicDecoupledUpdate`. -/
lemma telescopicDecoupledUpdate_def {m : ℕ} (ctrls : Fin m → ℝ → ℝ → ℝ)
    (steps errors : Fin m → ℝ) :
    telescopicDecoupledUpdate ctrls steps errors = fun k ↦ ctrls k (steps k) (errors k) := rfl

/-- Evaluation formula for `telescopicDecoupledUpdate`. -/
@[simp, grind =] lemma telescopicDecoupledUpdate_apply {m : ℕ} (ctrls : Fin m → ℝ → ℝ → ℝ)
    (steps errors : Fin m → ℝ) (k : Fin m) :
    telescopicDecoupledUpdate ctrls steps errors k = ctrls k (steps k) (errors k) := rfl

/-- Three-scale telescopic nesting lemma: wrapping a medium-scale `stepAttemptDecoupled` solver
`(M_m, ctrlMed, ctrlFast)` inside an outer slow-scale `stepAttemptDecoupled` `(M_s, ctrlSlow, ...)`
for `y' = fSlow + fMed + fFast` preserves stage 0, `epsSlow = yTilde - yStar`, and independent
controller updates across all three time scales. -/
theorem stepAttemptDecoupled_telescopic_three_scale {s₁ K₁ s₂ K₂ : ℕ} [NeZero s₁] [NeZero s₂]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M_s : ExplicitMRIMethod s₁ K₁) (M_m : ExplicitMRIMethod s₂ K₂)
    (adaptiveFastSolve : (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → E)
    (ctrlSlow ctrlMed ctrlFast : ℝ → ℝ → ℝ)
    (slowNorm medNorm : E → ℝ) (fSlow fMed fFast : ℝ → E → E)
    (t_n H hMed hFast errMed errFast : ℝ) (y_n : E) :
    let midSolve : (ℝ → ℝ → ℝ) → (ℝ → E → E) → ℝ → ℝ → E → E :=
      fun cFast rhs θ₀ θF v₀ ↦
        (stepAttemptDecoupled M_m adaptiveFastSolve ctrlMed cFast medNorm
          fMed (fun θ u ↦ rhs θ u - fMed θ u) θ₀ (θF - θ₀) v₀).yStar
    let outer :=
      stepAttemptDecoupled M_s midSolve ctrlSlow ctrlFast slowNorm
        fSlow (fun θ u ↦ fMed θ u + fFast θ u) t_n H y_n
    let ctrls : Fin 3 → ℝ → ℝ → ℝ :=
      fun k ↦ match k.1 with | 0 => ctrlSlow | 1 => ctrlMed | _ => ctrlFast
    let steps : Fin 3 → ℝ := fun k ↦ match k.1 with | 0 => H | 1 => hMed | _ => hFast
    let errs : Fin 3 → ℝ :=
      fun k ↦ match k.1 with | 0 => slowNorm outer.epsSlow | 1 => errMed | _ => errFast
    outer.stages 0 = y_n ∧
      outer.epsSlow = outer.yTilde - outer.yStar ∧
      telescopicDecoupledUpdate ctrls steps errs 0 = outer.nextSlowStep ∧
      telescopicDecoupledUpdate ctrls steps errs 1 = decoupledSlowNext ctrlMed hMed errMed ∧
      telescopicDecoupledUpdate ctrls steps errs 2 = decoupledFastNext ctrlFast hFast errFast := by
  intro midSolve outer ctrls steps errs
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  exact stepAttemptDecoupled_stages_zero M_s midSolve ctrlSlow ctrlFast slowNorm
    fSlow (fun θ u ↦ fMed θ u + fFast θ u) t_n H y_n

end DecoupledControl

end Papers.arxiv_2510_14964
