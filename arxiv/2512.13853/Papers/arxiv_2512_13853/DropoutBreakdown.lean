module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finley Devlin, Jaron Sanders, "Dropout
   Neural Network Training Viewed from a Percolation Perspective", arXiv:2512.13853 (v3),
   https://arxiv.org/abs/2512.13853v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13853.BondPercolationBounds
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Percolation-Induced Breakdown of Dropout Training

This module formalizes Section 4.1 of Finley Devlin and Jaron Sanders,
*Dropout Neural Network Training Viewed from a Percolation Perspective* (`arXiv:2512.13853v3`),
establishing how subcritical percolation in deep neural networks causes dropout SGD updates to
collapse when training time is not scaled rapidly enough with network depth. Note that Assumption
4.2 (`HasZeroUpdatesOnNoPathAE`, `HasZeroUpdatesOnNoPath`) and
Lemma 4.7 (`eval_eq_eval_zero_of_connectedOutputs_empty`) are defined
in `Papers.arxiv_2512_13853.FeedforwardNetwork`.

## Main declarations

- `Papers.arxiv_2512_13853.HasUniformGradientMomentBound`,
  `Papers.arxiv_2512_13853.HasUniformSecondMomentBound`,
  `hasUniformGradientMomentBound_of_secondMoment`: Assumption 4.1, giving both the uniform
  first-moment bound displayed in the
  source and the uniform second-moment formulation together with their probability-space bridge.
- `Papers.arxiv_2512_13853.measurable_dropoutSgdStep`,
  `Papers.arxiv_2512_13853.measurable_dropoutSgdIter`,
  `Papers.arxiv_2512_13853.StepVar`, `Papers.arxiv_2512_13853.stepFamily`,
  `Papers.arxiv_2512_13853.indepFun_dropoutSgdIter_of_iIndepFun`: Borel measurability of dropout
  SGD iterates and stepwise independence between $(w_t, f_t)$ and $\xi_t$ from mutual independence
  across training steps.
- `Papers.arxiv_2512_13853.integrable_and_integral_filtered_grad_le_ae`,
  `Papers.arxiv_2512_13853.integrable_and_integral_filtered_grad_le`,
  `Papers.arxiv_2512_13853.expected_filtered_grad_le_ae`,
  `Papers.arxiv_2512_13853.expected_filtered_grad_le`,
  `Papers.arxiv_2512_13853.exists_pos_expected_filtered_grad_le_ae`,
  `Papers.arxiv_2512_13853.exists_pos_expected_filtered_grad_le`: single-step filtered gradient
  expectation bounds under `HasZeroUpdatesOnNoPathAE` and `HasZeroUpdatesOnNoPath`
  (`\label{eq:4:proof_E_bound}` and `\label{eq:4:grads_to_0}`).
- `Papers.arxiv_2512_13853.thetaLaw`,
  `Papers.arxiv_2512_13853.hasLaw_real_pathEvent_eq_thetaLaw`,
  `Papers.arxiv_2512_13853.exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_ae`,
  `Papers.arxiv_2512_13853.exists_pos_integral_paramNorm_dropoutSgdIter_sub_le`,
  `Papers.arxiv_2512_13853.exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_of_iIndepFun_ae`,
  `Papers.arxiv_2512_13853.exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_of_iIndepFun`:
  Theorem 4.3, bounding $\mathbb{E}[\lVert w_{T(n)}^{(n)} - w_0^{(n)} \rVert]
  \le M \theta(n) \sum_{t = 0}^{T(n) - 1} \alpha_t^{(n)}$ uniformly across network index $n$.
- `Papers.arxiv_2512_13853.sum_div_add_one_rpow_le`,
  `Papers.arxiv_2512_13853.sum_div_add_one_le`: generalized harmonic partial-sum bounds.
- `Papers.arxiv_2512_13853.exists_pos_integral_paramNorm_dropconnect_sub_le_ae`,
  `Papers.arxiv_2512_13853.exists_pos_integral_paramNorm_dropconnect_sub_le`,
  `Papers.arxiv_2512_13853.tendsto_integral_paramNorm_dropconnect_sub_zero_of_rpow_ae`,
  `Papers.arxiv_2512_13853.tendsto_integral_paramNorm_dropconnect_sub_zero_of_rpow`,
  `Papers.arxiv_2512_13853.tendsto_integral_paramNorm_dropconnect_sub_zero_of_harmonic_ae`,
  `Papers.arxiv_2512_13853.tendsto_integral_paramNorm_dropconnect_sub_zero_of_harmonic`,
  `Papers.arxiv_2512_13853.tendsto_mul_pow_sq_atTop_of_isLittleO_sqrt_log`,
  `tendsto_mul_pow_sq_atTop_of_isBigO_log_rpow`: Corollary 4.4, establishing the exponential and
  doubly exponential training-time
  breakdown regimes for dropconnect on constant-width networks under `HasZeroUpdatesOnNoPathAE`
  and `HasZeroUpdatesOnNoPath`.
- `Papers.arxiv_2512_13853.exists_pos_integral_paramNorm_siteDropout_sub_le_ae`,
  `Papers.arxiv_2512_13853.exists_pos_integral_paramNorm_siteDropout_sub_le`,
  `Papers.arxiv_2512_13853.tendsto_integral_paramNorm_siteDropout_sub_zero_of_rpow_ae`,
  `Papers.arxiv_2512_13853.tendsto_integral_paramNorm_siteDropout_sub_zero_of_rpow`,
  `Papers.arxiv_2512_13853.tendsto_integral_paramNorm_siteDropout_sub_zero_of_harmonic_ae`,
  `Papers.arxiv_2512_13853.tendsto_integral_paramNorm_siteDropout_sub_zero_of_harmonic`,
  `Papers.arxiv_2512_13853.tendsto_mul_pow_atTop_of_isLittleO_log`,
  `Papers.arxiv_2512_13853.tendsto_mul_pow_atTop_of_isBigO_log_rpow`: the original
  neuron-level dropout (site percolation) analogue of Corollary 4.4
  (`breakdown_dropout.tex` lines 171–173) under `HasZeroUpdatesOnNoPathAE` and
  `HasZeroUpdatesOnNoPath`.

## Source correspondence

- `breakdown_dropout.tex`:
  lines 30–174 (`\label{sec:4:perc}`,
  $W(n) = o(\sqrt{\log n})$ at line 109, `\label{eq:4:grads_to_0}` at line 157, and original
  dropout remark at lines 171–173).
- `remaining_proofs.tex`:
  lines 430–525, proofs of `\label{thm:4:main}` (lines 430–475, `\label{eq:4:proof_E_bound}` at
  line 453) and `\label{cor:4:constantW}` (lines 477–525, `\label{eq:4:integral1}` at line 485,
  `\label{eq:4:integral2}` at line 495).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_13853

open scoped BigOperators ENNReal
open MeasureTheory Filter ProbabilityTheory Asymptotics

/-! ### Section 4.1: Uniform Gradient Moment Assumptions (Assumption 4.1) -/

/-- Uniform first-moment bound
$\sup_{n, t \in \mathbb{N}} \mathbb{E}[\lVert g^{(n)}(w, \xi_t^{(n)}) \rVert] < \infty$ on the
stochastic gradient estimates across network sizes $n$, iterations $t$, and parameters $w$. -/
def HasUniformGradientMomentBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L : ℕ → ℕ} (arch : ∀ n, Architecture (L n)) {Ξ : ℕ → Type*}
    (g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n))
    (ξ : ∀ n, ℕ → Ω → Ξ n) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (n t : ℕ) (w : NetworkParams (arch n)),
    Integrable (fun ω ↦ paramNorm (g n w (ξ n t ω))) μ ∧
      ∫ ω, paramNorm (g n w (ξ n t ω)) ∂μ ≤ B

@[simp]
lemma hasUniformGradientMomentBound_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L : ℕ → ℕ} (arch : ∀ n, Architecture (L n)) {Ξ : ℕ → Type*}
    (g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n))
    (ξ : ∀ n, ℕ → Ω → Ξ n) :
    HasUniformGradientMomentBound μ arch g ξ ↔
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (n t : ℕ) (w : NetworkParams (arch n)),
        Integrable (fun ω ↦ paramNorm (g n w (ξ n t ω))) μ ∧
          ∫ ω, paramNorm (g n w (ξ n t ω)) ∂μ ≤ B := by
  rfl

/-- Uniform second-moment bound
$\sup_{n, t \in \mathbb{N}} \mathbb{E}[\lVert g^{(n)}(w, \xi_t^{(n)}) \rVert^2] < \infty$ on the
stochastic gradient estimates across network sizes $n$, iterations $t$, and parameters $w$. -/
def HasUniformSecondMomentBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L : ℕ → ℕ} (arch : ∀ n, Architecture (L n)) {Ξ : ℕ → Type*}
    (g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n))
    (ξ : ∀ n, ℕ → Ω → Ξ n) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (n t : ℕ) (w : NetworkParams (arch n)),
    Integrable (fun ω ↦ paramNorm (g n w (ξ n t ω)) ^ 2) μ ∧
      ∫ ω, paramNorm (g n w (ξ n t ω)) ^ 2 ∂μ ≤ B

@[simp]
lemma hasUniformSecondMomentBound_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L : ℕ → ℕ} (arch : ∀ n, Architecture (L n)) {Ξ : ℕ → Type*}
    (g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n))
    (ξ : ∀ n, ℕ → Ω → Ξ n) :
    HasUniformSecondMomentBound μ arch g ξ ↔
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (n t : ℕ) (w : NetworkParams (arch n)),
        Integrable (fun ω ↦ paramNorm (g n w (ξ n t ω)) ^ 2) μ ∧
          ∫ ω, paramNorm (g n w (ξ n t ω)) ^ 2 ∂μ ≤ B := by
  rfl

/-- On a probability space, a uniform second-moment bound on stochastic gradient norms implies a
uniform first-moment bound. -/
theorem hasUniformGradientMomentBound_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℕ → ℕ} {arch : ∀ n, Architecture (L n)}
    {Ξ : ℕ → Type*} {g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n)}
    {ξ : ∀ n, ℕ → Ω → Ξ n} (hMom : HasUniformSecondMomentBound μ arch g ξ) :
    HasUniformGradientMomentBound μ arch g ξ := by
  rcases hMom with ⟨B, _, hSq⟩
  refine ⟨B + 1, by linarith, fun n t w ↦ ?_⟩
  obtain ⟨hIntSq, _⟩ := hSq n t w
  let u : Ω → ℝ := fun ω ↦ paramNorm (g n w (ξ n t ω))
  have huEq : (fun ω ↦ Real.sqrt (u ω ^ 2)) = u :=
    funext fun _ ↦ Real.sqrt_sq (paramNorm_nonneg _)
  have huMeas : AEStronglyMeasurable u μ :=
    huEq ▸ Real.continuous_sqrt.comp_aestronglyMeasurable hIntSq.aestronglyMeasurable
  have hDomInt : Integrable (fun ω ↦ u ω ^ 2 + 1) μ := hIntSq.add (integrable_const 1)
  have hPt : ∀ ω, u ω ≤ u ω ^ 2 + 1 := fun ω ↦ by nlinarith [sq_nonneg (u ω - 1 / 2)]
  have huInt : Integrable u μ := hDomInt.mono' huMeas (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (paramNorm_nonneg _)]; exact hPt ω)
  refine ⟨huInt, (integral_mono huInt hDomInt hPt).trans ?_⟩
  rw [integral_add hIntSq (integrable_const 1), integral_const, probReal_univ, one_smul]
  linarith

/-! ### Measurability and Independence of Dropout SGD Iterates -/

/-- Borel measurability of a single dropout SGD step in $\omega$ when the filter, noise, current
iterate, and uncurried gradient estimator are measurable. -/
theorem measurable_dropoutSgdStep {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (α_t : ℝ)
    {f_t : Ω → NetworkParams arch} {g : NetworkParams arch → Ξ → NetworkParams arch}
    {ξ_t : Ω → Ξ} {u : Ω → NetworkParams arch}
    (hf : Measurable f_t) (hξ : Measurable ξ_t) (hu : Measurable u)
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun ω ↦ dropoutSgdStep α_t (f_t ω) (fun w ↦ g w (ξ_t ω)) (u ω)) := by
  have hHad : Measurable (fun p : NetworkParams arch × NetworkParams arch ↦ hadamard p.1 p.2) :=
    continuous_hadamard.measurable
  have hG := hg.comp ((hHad.comp (hf.prodMk hu)).prodMk hξ)
  have hSub : Measurable
      (fun ω ↦ u ω - α_t • hadamard (f_t ω) (g (hadamard (f_t ω) (u ω)) (ξ_t ω))) :=
    hu.sub ((hHad.comp (hf.prodMk hG)).const_smul α_t)
  simpa only [dropoutSgdStep_apply] using hSub

/-- Every iterate $w_t$ of dropout SGD is measurable when the filter sequence, noise sequence, and
uncurried gradient estimator are measurable. -/
theorem measurable_dropoutSgdIter {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (w₀ : NetworkParams arch) (α : ℕ → ℝ)
    {f : ℕ → Ω → NetworkParams arch} {g : NetworkParams arch → Ξ → NetworkParams arch}
    {ξ : ℕ → Ω → Ξ} (hf : ∀ t, Measurable (f t)) (hξ : ∀ t, Measurable (ξ t))
    (hg : Measurable (Function.uncurry g)) (t : ℕ) :
    Measurable (dropoutSgdIter w₀ α f g ξ t) := by
  induction t with
  | zero =>
    have hEq : dropoutSgdIter w₀ α f g ξ 0 = fun _ ↦ w₀ :=
      funext (dropoutSgdIter_zero w₀ α f g ξ)
    exact hEq ▸ measurable_const
  | succ t ih =>
    have hEq : dropoutSgdIter w₀ α f g ξ (t + 1) = fun ω ↦
        dropoutSgdStep (α t) (f t ω) (fun w ↦ g w (ξ t ω)) (dropoutSgdIter w₀ α f g ξ t ω) :=
      funext fun _ ↦ by rw [dropoutSgdIter_succ, dropoutSgdStep_apply]
    exact hEq ▸ measurable_dropoutSgdStep (α t) (hf t) (hξ t) ih hg

/-- Coordinate carrier type for the joint family of per-step dropout filters (`false`) and data
noise variables (`true`). -/
abbrev StepVar {L : ℕ} (arch : Architecture L) (Ξ : Type*) : Bool → Type _
  | false => ULift (NetworkParams arch)
  | true => Ξ

/-- Measurable space structure on each coordinate of `StepVar arch Ξ`. -/
instance instMeasurableSpaceStepVar {L : ℕ} (arch : Architecture L) (Ξ : Type*)
    [MeasurableSpace Ξ] : ∀ b : Bool, MeasurableSpace (StepVar arch Ξ b)
  | false => inferInstanceAs (MeasurableSpace (ULift (NetworkParams arch)))
  | true => inferInstanceAs (MeasurableSpace Ξ)

/-- Indexed family combining all dropout filter variables `(t, false) ↦ ULift.up (f t)` and
stochastic gradient noise variables `(t, true) ↦ ξ t` across iterations $t \in \mathbb{N}$. -/
def stepFamily {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    (f : ℕ → Ω → NetworkParams arch) (ξ : ℕ → Ω → Ξ) :
    ∀ p : ℕ × Bool, Ω → StepVar arch Ξ p.2
  | (t, false) => fun ω ↦ ULift.up (f t ω)
  | (t, true) => ξ t

@[simp]
lemma stepFamily_false {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    (f : ℕ → Ω → NetworkParams arch) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    stepFamily f ξ (t, false) = fun ω ↦ ULift.up (f t ω) := by
  rfl

@[simp]
lemma stepFamily_true {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    (f : ℕ → Ω → NetworkParams arch) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    stepFamily f ξ (t, true) = ξ t := by
  rfl

private def buildPrefixIter {L : ℕ} {arch : Architecture L} {Ξ : Type*}
    (w₀ : NetworkParams arch) (α : ℕ → ℝ) (g : NetworkParams arch → Ξ → NetworkParams arch)
    (t : ℕ) (S : Finset (ℕ × Bool))
    (hMemF : ∀ {k : ℕ}, k < t → (k, false) ∈ S) (hMemΞ : ∀ {k : ℕ}, k < t → (k, true) ∈ S) :
    (k : ℕ) → k ≤ t → (∀ i : S, StepVar arch Ξ i.1.2) → NetworkParams arch
  | 0, _, _ => w₀
  | k + 1, hk, x =>
      have hkLt : k < t := Nat.lt_of_succ_le hk
      dropoutSgdStep (α k) (x ⟨(k, false), hMemF hkLt⟩).down
        (fun w ↦ g w (x ⟨(k, true), hMemΞ hkLt⟩))
        (buildPrefixIter w₀ α g t S hMemF hMemΞ k (Nat.le_of_succ_le hk) x)

private lemma measurable_buildPrefixIter {L : ℕ} {arch : Architecture L} {Ξ : Type*}
    [MeasurableSpace Ξ] (w₀ : NetworkParams arch) (α : ℕ → ℝ)
    {g : NetworkParams arch → Ξ → NetworkParams arch} (hg : Measurable (Function.uncurry g))
    (t : ℕ) (S : Finset (ℕ × Bool))
    (hMemF : ∀ {k : ℕ}, k < t → (k, false) ∈ S) (hMemΞ : ∀ {k : ℕ}, k < t → (k, true) ∈ S) :
    ∀ (k : ℕ) (hk : k ≤ t), Measurable (buildPrefixIter w₀ α g t S hMemF hMemΞ k hk) := by
  intro k
  induction k with
  | zero => intro _; exact measurable_const
  | succ k ih =>
    intro hk
    have hkLt : k < t := Nat.lt_of_succ_le hk
    have hDown : Measurable (ULift.down : ULift (NetworkParams arch) → NetworkParams arch) :=
      fun _ hs ↦ hs
    exact measurable_dropoutSgdStep (α k)
      (hDown.comp (measurable_pi_apply (⟨(k, false), hMemF hkLt⟩ : S)))
      (measurable_pi_apply (⟨(k, true), hMemΞ hkLt⟩ : S)) (ih (Nat.le_of_succ_le hk)) hg

private lemma buildPrefixIter_eval {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    (w₀ : NetworkParams arch) (α : ℕ → ℝ)
    (f : ℕ → Ω → NetworkParams arch) (g : NetworkParams arch → Ξ → NetworkParams arch)
    (ξ : ℕ → Ω → Ξ) (t : ℕ) (S : Finset (ℕ × Bool))
    (hMemF : ∀ {k : ℕ}, k < t → (k, false) ∈ S) (hMemΞ : ∀ {k : ℕ}, k < t → (k, true) ∈ S) :
    ∀ (k : ℕ) (hk : k ≤ t) (ω : Ω),
      buildPrefixIter w₀ α g t S hMemF hMemΞ k hk (fun i : S ↦ stepFamily f ξ i.1 ω) =
        dropoutSgdIter w₀ α f g ξ k ω := by
  intro k
  induction k with
  | zero => intro _ ω; simp [buildPrefixIter]
  | succ k ih =>
    intro hk ω
    simp only [buildPrefixIter, stepFamily_false, stepFamily_true,
      ih (Nat.le_of_succ_le hk) ω, dropoutSgdStep_apply, dropoutSgdIter_succ]

/-- If all per-step dropout filters and noise variables in `stepFamily f ξ` are mutually
independent, then at every step $t \in \mathbb{N}$ the pair $(w_t, f_t)$ is independent of the
current step noise $\xi_t$. -/
theorem indepFun_dropoutSgdIter_of_iIndepFun {L : ℕ} {arch : Architecture L} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω}
    (w₀ : NetworkParams arch) (α : ℕ → ℝ)
    {f : ℕ → Ω → NetworkParams arch} {g : NetworkParams arch → Ξ → NetworkParams arch}
    {ξ : ℕ → Ω → Ξ} (hf : ∀ t, Measurable (f t)) (hξ : ∀ t, Measurable (ξ t))
    (hg : Measurable (Function.uncurry g))
    (hIndep : iIndepFun (stepFamily f ξ) μ) (t : ℕ) :
    IndepFun (fun ω ↦ (dropoutSgdIter w₀ α f g ξ t ω, f t ω)) (ξ t) μ := by
  classical
  let S : Finset (ℕ × Bool) := Finset.range t ×ˢ ({false, true} : Finset Bool) ∪ {(t, false)}
  let T : Finset (ℕ × Bool) := {(t, true)}
  have hDisj : Disjoint S T := Finset.disjoint_singleton_right.mpr (by simp [S])
  have hMeasFamily : ∀ p : ℕ × Bool, Measurable (stepFamily f ξ p) := by
    rintro ⟨s, false | true⟩
    · exact Measurable.comp (fun _ hs ↦ hs) (hf s)
    · exact hξ s
  have hBase := hIndep.indepFun_finset S T hDisj hMeasFamily
  have hMemF : ∀ {k : ℕ}, k < t → (k, false) ∈ S := fun hk ↦
    Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, by simp⟩)
  have hMemΞ : ∀ {k : ℕ}, k < t → (k, true) ∈ S := fun hk ↦
    Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, by simp⟩)
  have hMemFt : (t, false) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hDown : Measurable (ULift.down : ULift (NetworkParams arch) → NetworkParams arch) :=
    fun _ hs ↦ hs
  have hφMeas : Measurable (fun x : ∀ i : S, StepVar arch Ξ i.1.2 ↦
      (buildPrefixIter w₀ α g t S hMemF hMemΞ t le_rfl x, (x ⟨(t, false), hMemFt⟩).down)) :=
    (measurable_buildPrefixIter w₀ α hg t S hMemF hMemΞ t le_rfl).prodMk
      (hDown.comp (measurable_pi_apply (⟨(t, false), hMemFt⟩ : S)))
  have hψMeas : Measurable (fun y : ∀ j : T, StepVar arch Ξ j.1.2 ↦
      y ⟨(t, true), Finset.mem_singleton_self _⟩) :=
    measurable_pi_apply (⟨(t, true), Finset.mem_singleton_self _⟩ : T)
  refine (hBase.comp hφMeas hψMeas).congr ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact Filter.Eventually.of_forall fun ω ↦
    Prod.ext (buildPrefixIter_eval w₀ α f g ξ t S hMemF hMemΞ t le_rfl ω) rfl

/-! ### Single-Step Filtered Gradient Expectation Bounds -/

/-- Single-step integrability and expectation bound for a $\{0, 1\}$-filtered stochastic gradient
update under almost-sure no-path vanishing: when $(U, f)$ is independent of the noise $Z$, $f$
is almost surely
$\{0, 1\}$-valued, updates vanish almost surely on disconnected filter graphs, and
$\mathbb{E}[\lVert g(w, Z) \rVert] \le B$ uniformly in $w$, the filtered update norm is integrable
and has expectation at most $B \cdot \mathbb{P}(E)$. -/
theorem integrable_and_integral_filtered_grad_le_ae {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : ℕ} (arch : Architecture L)
    {U f : Ω → NetworkParams arch} (hU : Measurable U) (hf : Measurable f)
    (hfBin : ∀ᵐ ω ∂μ, IsBinaryFilter (f ω))
    {Z : Ω → Ξ} (hZ : Measurable Z)
    (hIndep : IndepFun (fun ω ↦ (U ω, f ω)) Z μ)
    {g : NetworkParams arch → Ξ → NetworkParams arch} (hg : Measurable (Function.uncurry g))
    (hZero : HasZeroUpdatesOnNoPathAE μ arch f g Z)
    {B : ℝ} (hB : 0 ≤ B)
    (hMom : ∀ w : NetworkParams arch,
      Integrable (fun ω ↦ paramNorm (g w (Z ω))) μ ∧
        ∫ ω, paramNorm (g w (Z ω)) ∂μ ≤ B) :
    Integrable (fun ω ↦ paramNorm (hadamard (f ω) (g (hadamard (f ω) (U ω)) (Z ω)))) μ ∧
      ∫ ω, paramNorm (hadamard (f ω) (g (hadamard (f ω) (U ω)) (Z ω))) ∂μ ≤
        B * μ.real (pathEvent arch f) := by
  classical
  let Y : Ω → ℝ := fun ω ↦ paramNorm (hadamard (f ω) (g (hadamard (f ω) (U ω)) (Z ω)))
  have hHad : Measurable (fun p : NetworkParams arch × NetworkParams arch ↦ hadamard p.1 p.2) :=
    continuous_hadamard.measurable
  have hYMeas : Measurable Y := measurable_paramNorm.comp
    (hHad.comp (hf.prodMk (hg.comp ((hHad.comp (hf.prodMk hU)).prodMk hZ))))
  let Eset : Set (NetworkParams arch) := { flt | (connectedOutputs arch flt).Nonempty }
  have hEset : MeasurableSet Eset := measurableSet_connectedOutputs_nonempty arch
  let Φ : (NetworkParams arch × NetworkParams arch) × Ξ → ℝ≥0∞ := fun p ↦
    if p.1.2 ∈ Eset then ENNReal.ofReal (paramNorm (g (hadamard p.1.2 p.1.1) p.2)) else 0
  have hΦMeas : Measurable Φ := by
    have hHadPair : Measurable (fun p : (NetworkParams arch × NetworkParams arch) × Ξ ↦
        hadamard p.1.2 p.1.1) :=
      hHad.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
    exact Measurable.ite (hEset.preimage (measurable_snd.comp measurable_fst))
      (ENNReal.measurable_ofReal.comp
        (measurable_paramNorm.comp (hg.comp (hHadPair.prodMk measurable_snd))))
      measurable_const
  let UF : Ω → NetworkParams arch × NetworkParams arch := fun ω ↦ (U ω, f ω)
  have hUF : Measurable UF := hU.prodMk hf
  have hPointwiseAE : ∀ᵐ ω ∂μ, ENNReal.ofReal (Y ω) ≤ Φ (UF ω, Z ω) := by
    filter_upwards [hfBin, (hasZeroUpdatesOnNoPathAE_iff μ arch f g Z).mp hZero] with ω hBin hZ0
    by_cases hConn : (connectedOutputs arch (f ω)).Nonempty
    · have hMem : f ω ∈ Eset := hConn
      dsimp only [Φ, Y, UF]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hMem).elim]
      exact ENNReal.ofReal_le_ofReal (paramNorm_hadamard_le hBin _)
    · dsimp only [Y]
      rw [hZ0 (Finset.not_nonempty_iff_eq_empty.mp hConn) (U ω), paramNorm_zero,
        ENNReal.ofReal_zero]
      exact bot_le
  have hMapProd : μ.map (fun ω ↦ (UF ω, Z ω)) = (μ.map UF).prod (μ.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hUF.aemeasurable hZ.aemeasurable).mp hIndep
  have hInnerLe : ∀ uf : NetworkParams arch × NetworkParams arch,
      ∫⁻ z, Φ (uf, z) ∂(μ.map Z) ≤ Eset.indicator (fun _ ↦ ENNReal.ofReal B) uf.2 := by
    intro uf
    by_cases hMem : uf.2 ∈ Eset
    · rw [Set.indicator_of_mem hMem]
      let w' : NetworkParams arch := hadamard uf.2 uf.1
      have hFunEq : (fun z : Ξ ↦ Φ (uf, z)) = fun z ↦ ENNReal.ofReal (paramNorm (g w' z)) :=
        funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h hMem).elim
      have hMeasW : Measurable (fun z : Ξ ↦ ENNReal.ofReal (paramNorm (g w' z))) :=
        ENNReal.measurable_ofReal.comp
          (measurable_paramNorm.comp (hg.comp (measurable_const.prodMk measurable_id)))
      rw [hFunEq, lintegral_map hMeasW hZ, ← ofReal_integral_eq_lintegral_ofReal (hMom w').1
        (Filter.Eventually.of_forall fun _ ↦ paramNorm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hMom w').2
    · rw [Set.indicator_of_notMem hMem,
        show (fun z : Ξ ↦ Φ (uf, z)) = fun _ ↦ 0 from
          funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ (hMem h).elim]
      simp
  have hIndMeas : Measurable (fun uf : NetworkParams arch × NetworkParams arch ↦
      Eset.indicator (fun _ ↦ ENNReal.ofReal B) uf.2) :=
    (measurable_const.indicator hEset).comp measurable_snd
  have hLIntegralBound : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤ ENNReal.ofReal B * μ (pathEvent arch f) :=
    calc
      ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤ ∫⁻ ω, Φ (UF ω, Z ω) ∂μ := lintegral_mono_ae hPointwiseAE
      _ = ∫⁻ p, Φ p ∂(μ.map (fun ω ↦ (UF ω, Z ω))) :=
          (lintegral_map hΦMeas (hUF.prodMk hZ)).symm
      _ = ∫⁻ uf, ∫⁻ z, Φ (uf, z) ∂(μ.map Z) ∂(μ.map UF) := by
          rw [hMapProd, lintegral_prod Φ hΦMeas.aemeasurable]
      _ ≤ ∫⁻ uf, Eset.indicator (fun _ ↦ ENNReal.ofReal B) uf.2 ∂(μ.map UF) :=
          lintegral_mono hInnerLe
      _ = ∫⁻ ω, (pathEvent arch f).indicator (fun _ ↦ ENNReal.ofReal B) ω ∂μ := by
          rw [lintegral_map hIndMeas hUF]
          refine lintegral_congr fun ω ↦ ?_
          by_cases hω : ω ∈ pathEvent arch f
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem ((mem_pathEvent arch f ω).mp hω)]
          · rw [Set.indicator_of_notMem hω,
              Set.indicator_of_notMem fun h ↦ hω ((mem_pathEvent arch f ω).mpr h)]
      _ = ENNReal.ofReal B * μ (pathEvent arch f) :=
          lintegral_indicator_const (measurableSet_pathEvent arch hf) (ENNReal.ofReal B)
  have hRhsLtTop : ENNReal.ofReal B * μ (pathEvent arch f) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  have hYNonneg : 0 ≤ᵐ[μ] Y := Filter.Eventually.of_forall fun _ ↦ paramNorm_nonneg _
  refine ⟨⟨hYMeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hYNonneg).mpr (hLIntegralBound.trans_lt hRhsLtTop)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hYNonneg hYMeas.aestronglyMeasurable]
  calc
    (∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ).toReal
      ≤ (ENNReal.ofReal B * μ (pathEvent arch f)).toReal :=
        ENNReal.toReal_mono hRhsLtTop.ne hLIntegralBound
    _ = B * μ.real (pathEvent arch f) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, Measure.real_def]

/-- Single-step integrability and expectation bound for a $\{0, 1\}$-filtered stochastic gradient
update: when $(U, f)$ is independent of the noise $Z$, $f$ is
almost surely $\{0, 1\}$-valued, updates vanish on disconnected filter graphs, and
$\mathbb{E}[\lVert g(w, Z) \rVert] \le B$ uniformly in $w$, the filtered update norm is integrable
and has expectation at most $B \cdot \mathbb{P}(E)$. -/
theorem integrable_and_integral_filtered_grad_le {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : ℕ} (arch : Architecture L)
    {U f : Ω → NetworkParams arch} (hU : Measurable U) (hf : Measurable f)
    (hfBin : ∀ᵐ ω ∂μ, IsBinaryFilter (f ω))
    {Z : Ω → Ξ} (hZ : Measurable Z)
    (hIndep : IndepFun (fun ω ↦ (U ω, f ω)) Z μ)
    {g : NetworkParams arch → Ξ → NetworkParams arch} (hg : Measurable (Function.uncurry g))
    (hZero : HasZeroUpdatesOnNoPath arch f g)
    {B : ℝ} (hB : 0 ≤ B)
    (hMom : ∀ w : NetworkParams arch,
      Integrable (fun ω ↦ paramNorm (g w (Z ω))) μ ∧
        ∫ ω, paramNorm (g w (Z ω)) ∂μ ≤ B) :
    Integrable (fun ω ↦ paramNorm (hadamard (f ω) (g (hadamard (f ω) (U ω)) (Z ω)))) μ ∧
      ∫ ω, paramNorm (hadamard (f ω) (g (hadamard (f ω) (U ω)) (Z ω))) ∂μ ≤
        B * μ.real (pathEvent arch f) :=
  integrable_and_integral_filtered_grad_le_ae μ arch hU hf hfBin hZ hIndep hg
    (hZero.ae μ Z) hB hMom

/-- Expected norm of a filtered stochastic gradient at a fixed parameter vector $w \in \mathcal{W}$
decays with the percolation probability under almost-sure no-path vanishing. -/
theorem expected_filtered_grad_le_ae {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : ℕ} (arch : Architecture L)
    {f : Ω → NetworkParams arch} (hf : Measurable f)
    (hfBin : ∀ᵐ ω ∂μ, IsBinaryFilter (f ω))
    {Z : Ω → Ξ} (hZ : Measurable Z)
    (hIndep : IndepFun f Z μ)
    {g : NetworkParams arch → Ξ → NetworkParams arch} (hg : Measurable (Function.uncurry g))
    (hZero : HasZeroUpdatesOnNoPathAE μ arch f g Z)
    {B : ℝ} (hB : 0 ≤ B)
    (hMom : ∀ w' : NetworkParams arch,
      Integrable (fun ω ↦ paramNorm (g w' (Z ω))) μ ∧
        ∫ ω, paramNorm (g w' (Z ω)) ∂μ ≤ B)
    (w : NetworkParams arch) :
    Integrable (fun ω ↦ paramNorm (hadamard (f ω) (g (hadamard (f ω) w) (Z ω)))) μ ∧
      ∫ ω, paramNorm (hadamard (f ω) (g (hadamard (f ω) w) (Z ω))) ∂μ ≤
        B * μ.real (pathEvent arch f) := by
  have hIndepPair : IndepFun (fun ω ↦ (w, f ω)) Z μ :=
    hIndep.comp (measurable_const.prodMk measurable_id) measurable_id
  exact integrable_and_integral_filtered_grad_le_ae μ arch measurable_const hf hfBin hZ hIndepPair
    hg hZero hB hMom

/-- Expected norm of a filtered stochastic gradient at a fixed parameter vector $w \in \mathcal{W}$
decays with the percolation probability. -/
theorem expected_filtered_grad_le {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : ℕ} (arch : Architecture L)
    {f : Ω → NetworkParams arch} (hf : Measurable f)
    (hfBin : ∀ᵐ ω ∂μ, IsBinaryFilter (f ω))
    {Z : Ω → Ξ} (hZ : Measurable Z)
    (hIndep : IndepFun f Z μ)
    {g : NetworkParams arch → Ξ → NetworkParams arch} (hg : Measurable (Function.uncurry g))
    (hZero : HasZeroUpdatesOnNoPath arch f g)
    {B : ℝ} (hB : 0 ≤ B)
    (hMom : ∀ w' : NetworkParams arch,
      Integrable (fun ω ↦ paramNorm (g w' (Z ω))) μ ∧
        ∫ ω, paramNorm (g w' (Z ω)) ∂μ ≤ B)
    (w : NetworkParams arch) :
    Integrable (fun ω ↦ paramNorm (hadamard (f ω) (g (hadamard (f ω) w) (Z ω)))) μ ∧
      ∫ ω, paramNorm (hadamard (f ω) (g (hadamard (f ω) w) (Z ω))) ∂μ ≤
        B * μ.real (pathEvent arch f) :=
  expected_filtered_grad_le_ae μ arch hf hfBin hZ hIndep hg (hZero.ae μ Z) hB hMom w

/-! ### Percolation Probability of Filter Laws and Main Breakdown Theorem (Theorem 4.3) -/

/-- Percolation probability
$\theta = \lambda(\{ w : \lvert \mathcal{C}(G(F(\cdot, w))) \rvert > 0 \})$ associated with a filter
law $\lambda$ on `NetworkParams arch`. -/
noncomputable def thetaLaw {L : ℕ} (arch : Architecture L)
    (lam : Measure (NetworkParams arch)) : ℝ :=
  lam.real { w : NetworkParams arch | (connectedOutputs arch w).Nonempty }

lemma thetaLaw_def {L : ℕ} (arch : Architecture L)
    (lam : Measure (NetworkParams arch)) :
    thetaLaw arch lam =
      lam.real { w : NetworkParams arch | (connectedOutputs arch w).Nonempty } := by
  rfl

lemma thetaLaw_nonneg {L : ℕ} (arch : Architecture L)
    (lam : Measure (NetworkParams arch)) :
    0 ≤ thetaLaw arch lam :=
  measureReal_nonneg

/-- If a random filter $f$ has distribution $\lambda$ under $\mu$, then the real probability of the
crossing event `pathEvent arch f` equals `thetaLaw arch lam`. -/
lemma hasLaw_real_pathEvent_eq_thetaLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {arch : Architecture L} {lam : Measure (NetworkParams arch)}
    {f : Ω → NetworkParams arch} (hLaw : HasLaw f lam μ) :
    μ.real (pathEvent arch f) = thetaLaw arch lam := by
  rw [pathEvent_def, thetaLaw_def]
  exact hLaw.measureReal_eq (p := fun w ↦ (connectedOutputs arch w).Nonempty)
    (measurableSet_connectedOutputs_nonempty arch)

/-- Uniform sequence version of the filtered gradient expectation bound under almost-sure
no-path vanishing: there exists $M > 0$
such that $\mathbb{E}[\lVert f_t^{(n)} \odot g^{(n)}(f_t^{(n)} \odot w, \xi_t^{(n)}) \rVert]
\le \theta(n) M$ for all $n, t \in \mathbb{N}$ and $w \in \mathcal{W}^{(n)}$. -/
theorem exists_pos_expected_filtered_grad_le_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : ℕ → ℕ} (arch : ∀ n, Architecture (L n))
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (lam : ∀ n, Measure (NetworkParams (arch n)))
    {f : ∀ n, ℕ → Ω → NetworkParams (arch n)} (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (lam n) μ)
    (hfBin : ∀ n t, ∀ᵐ ω ∂μ, IsBinaryFilter (f n t ω))
    {g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n)}
    (hg : ∀ n, Measurable (Function.uncurry (g n)))
    {ξ : ∀ n, ℕ → Ω → Ξ n} (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (f n t) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ arch g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPathAE μ (arch n) (f n t) (g n) (ξ n t)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n t : ℕ) (w : NetworkParams (arch n)),
      Integrable (fun ω ↦
        paramNorm (hadamard (f n t ω) (g n (hadamard (f n t ω) w) (ξ n t ω)))) μ ∧
      ∫ ω, paramNorm (hadamard (f n t ω) (g n (hadamard (f n t ω) w) (ξ n t ω))) ∂μ ≤
        thetaLaw (arch n) (lam n) * M := by
  rcases hMom with ⟨B, _, hBMom⟩
  let M : ℝ := max B 1
  have hMPos : 0 < M := lt_max_of_lt_right zero_lt_one
  refine ⟨M, hMPos, fun n t w ↦ ?_⟩
  have hStep := expected_filtered_grad_le_ae μ (arch n) (hf n t) (hfBin n t) (hξ n t)
    (hIndep n t) (hg n) (hZero n t) hMPos.le
    (fun w' ↦ ⟨(hBMom n t w').1, (hBMom n t w').2.trans (le_max_left B 1)⟩) w
  rw [hasLaw_real_pathEvent_eq_thetaLaw (hLaw n t), mul_comm] at hStep
  exact hStep

/-- Uniform sequence version of the filtered gradient expectation bound:
there exists $M > 0$ such that $\mathbb{E}[\lVert f_t^{(n)} \odot g^{(n)}(f_t^{(n)} \odot w,
\xi_t^{(n)}) \rVert] \le \theta(n) M$ for all $n, t \in \mathbb{N}$ and $w \in \mathcal{W}^{(n)}$.
-/
theorem exists_pos_expected_filtered_grad_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : ℕ → ℕ} (arch : ∀ n, Architecture (L n))
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (lam : ∀ n, Measure (NetworkParams (arch n)))
    {f : ∀ n, ℕ → Ω → NetworkParams (arch n)} (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (lam n) μ)
    (hfBin : ∀ n t, ∀ᵐ ω ∂μ, IsBinaryFilter (f n t ω))
    {g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n)}
    (hg : ∀ n, Measurable (Function.uncurry (g n)))
    {ξ : ∀ n, ℕ → Ω → Ξ n} (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (f n t) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ arch g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPath (arch n) (f n t) (g n)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n t : ℕ) (w : NetworkParams (arch n)),
      Integrable (fun ω ↦
        paramNorm (hadamard (f n t ω) (g n (hadamard (f n t ω) w) (ξ n t ω)))) μ ∧
      ∫ ω, paramNorm (hadamard (f n t ω) (g n (hadamard (f n t ω) w) (ξ n t ω))) ∂μ ≤
        thetaLaw (arch n) (lam n) * M :=
  exists_pos_expected_filtered_grad_le_ae μ arch lam hf hLaw hfBin hg hξ hIndep hMom
    (fun n t ↦ (hZero n t).ae μ (ξ n t))

/-- Upper bound on the expected parameter displacement after $T(n)$ steps of dropout SGD in terms
of the percolation probability $\theta(n)$ and cumulative step sizes under almost-sure no-path
vanishing. -/
theorem exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : ℕ → ℕ} (arch : ∀ n, Architecture (L n))
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (arch n))
    (α : ℕ → ℕ → ℝ) (hα : ∀ n t, 0 ≤ α n t)
    (lam : ∀ n, Measure (NetworkParams (arch n)))
    {f : ∀ n, ℕ → Ω → NetworkParams (arch n)} (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (lam n) μ)
    (hfBin : ∀ n t, ∀ᵐ ω ∂μ, IsBinaryFilter (f n t ω))
    {g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n)}
    (hg : ∀ n, Measurable (Function.uncurry (g n)))
    {ξ : ∀ n, ℕ → Ω → Ξ n} (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t,
      IndepFun (fun ω ↦ (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω))
        (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ arch g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPathAE μ (arch n) (f n t) (g n) (ξ n t))
    (T : ℕ → ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦
        paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) μ) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ ≤
          M * thetaLaw (arch n) (lam n) * ∑ t ∈ Finset.range (T n), α n t := by
  rcases hMom with ⟨B, _, hBMom⟩
  let M : ℝ := max B 1
  have hMPos : 0 < M := lt_max_of_lt_right zero_lt_one
  have hStep : ∀ n t,
      Integrable (fun ω ↦ paramNorm (hadamard (f n t ω)
        (g n (hadamard (f n t ω) (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω))
          (ξ n t ω)))) μ ∧
      ∫ ω, paramNorm (hadamard (f n t ω)
        (g n (hadamard (f n t ω) (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω))
          (ξ n t ω))) ∂μ ≤ M * thetaLaw (arch n) (lam n) := by
    intro n t
    have hUMeas := measurable_dropoutSgdIter (w₀ n) (α n) (hf n) (hξ n) (hg n) t
    have hRes := integrable_and_integral_filtered_grad_le_ae μ (arch n) hUMeas (hf n t) (hfBin n t)
      (hξ n t) (hIndep n t) (hg n) (hZero n t) hMPos.le
      (fun w ↦ ⟨(hBMom n t w).1, (hBMom n t w).2.trans (le_max_left B 1)⟩)
    rwa [hasLaw_real_pathEvent_eq_thetaLaw (hLaw n t)] at hRes
  have hDispInt : ∀ n : ℕ,
      Integrable (fun ω ↦
        paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) μ := by
    intro n
    have hDispMeas : Measurable (fun ω ↦
        paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) :=
      measurable_paramNorm.comp
        ((measurable_dropoutSgdIter (w₀ n) (α n) (hf n) (hξ n) (hg n) (T n)).sub measurable_const)
    have hMajInt : Integrable (fun ω ↦ ∑ t ∈ Finset.range (T n), α n t *
        paramNorm (hadamard (f n t ω)
          (g n (hadamard (f n t ω) (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω))
            (ξ n t ω)))) μ :=
      MeasureTheory.integrable_finsetSum _ fun t _ ↦ (hStep n t).1.const_mul (α n t)
    refine hMajInt.mono' hDispMeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (paramNorm_nonneg _)]
    exact paramNorm_dropoutSgdIter_sub_init_le (w₀ n) (α n) (hα n) (f n) (g n) (ξ n) (T n) ω
  refine ⟨hDispInt, M, hMPos, fun n ↦ ?_⟩
  let stepNorm (t : ℕ) (ω : Ω) : ℝ :=
    paramNorm (hadamard (f n t ω)
      (g n (hadamard (f n t ω) (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω)) (ξ n t ω)))
  have hMajInt : Integrable (fun ω ↦ ∑ t ∈ Finset.range (T n), α n t * stepNorm t ω) μ :=
    MeasureTheory.integrable_finsetSum _ fun t _ ↦ (hStep n t).1.const_mul (α n t)
  calc
    ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ
      ≤ ∫ ω, (∑ t ∈ Finset.range (T n), α n t * stepNorm t ω) ∂μ :=
        integral_mono (hDispInt n) hMajInt fun ω ↦
          paramNorm_dropoutSgdIter_sub_init_le (w₀ n) (α n) (hα n) (f n) (g n) (ξ n) (T n) ω
    _ = ∑ t ∈ Finset.range (T n), α n t * ∫ ω, stepNorm t ω ∂μ := by
        rw [MeasureTheory.integral_finsetSum _ fun t _ ↦ (hStep n t).1.const_mul (α n t)]
        exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul (α n t) _
    _ ≤ ∑ t ∈ Finset.range (T n), α n t * (M * thetaLaw (arch n) (lam n)) :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hStep n t).2 (hα n t)
    _ = M * thetaLaw (arch n) (lam n) * ∑ t ∈ Finset.range (T n), α n t := by
        rw [← Finset.sum_mul, mul_comm]

/-- Upper bound on the expected parameter displacement after $T(n)$ steps of dropout SGD in terms
of the percolation probability $\theta(n)$ and cumulative step sizes. -/
theorem exists_pos_integral_paramNorm_dropoutSgdIter_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : ℕ → ℕ} (arch : ∀ n, Architecture (L n))
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (arch n))
    (α : ℕ → ℕ → ℝ) (hα : ∀ n t, 0 ≤ α n t)
    (lam : ∀ n, Measure (NetworkParams (arch n)))
    {f : ∀ n, ℕ → Ω → NetworkParams (arch n)} (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (lam n) μ)
    (hfBin : ∀ n t, ∀ᵐ ω ∂μ, IsBinaryFilter (f n t ω))
    {g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n)}
    (hg : ∀ n, Measurable (Function.uncurry (g n)))
    {ξ : ∀ n, ℕ → Ω → Ξ n} (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t,
      IndepFun (fun ω ↦ (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω))
        (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ arch g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPath (arch n) (f n t) (g n))
    (T : ℕ → ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦
        paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) μ) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ ≤
          M * thetaLaw (arch n) (lam n) * ∑ t ∈ Finset.range (T n), α n t :=
  exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_ae μ arch w₀ α hα lam hf hLaw hfBin hg hξ
    hIndep hMom (fun n t ↦ (hZero n t).ae μ (ξ n t)) T

/-- Specialization of the expected parameter-displacement bound to mutually independent per-step
filter and noise sequences (`stepFamily`) under a uniform second-moment bound on stochastic
gradients and almost-sure no-path vanishing. -/
theorem exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_of_iIndepFun_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : ℕ → ℕ} (arch : ∀ n, Architecture (L n))
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (arch n))
    (α : ℕ → ℕ → ℝ) (hα : ∀ n t, 0 ≤ α n t)
    (lam : ∀ n, Measure (NetworkParams (arch n)))
    {f : ∀ n, ℕ → Ω → NetworkParams (arch n)} (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (lam n) μ)
    (hfBin : ∀ n t, ∀ᵐ ω ∂μ, IsBinaryFilter (f n t ω))
    {g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n)}
    (hg : ∀ n, Measurable (Function.uncurry (g n)))
    {ξ : ∀ n, ℕ → Ω → Ξ n} (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n, iIndepFun (stepFamily (f n) (ξ n)) μ)
    (hMom : HasUniformSecondMomentBound μ arch g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPathAE μ (arch n) (f n t) (g n) (ξ n t))
    (T : ℕ → ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦
        paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) μ) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ ≤
          M * thetaLaw (arch n) (lam n) * ∑ t ∈ Finset.range (T n), α n t :=
  exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_ae μ arch w₀ α hα lam hf hLaw hfBin hg hξ
    (fun n t ↦ indepFun_dropoutSgdIter_of_iIndepFun (w₀ n) (α n) (hf n) (hξ n) (hg n) (hIndep n) t)
    (hasUniformGradientMomentBound_of_secondMoment hMom) hZero T

/-- Specialization of the expected parameter-displacement bound to mutually independent per-step
filter and noise sequences (`stepFamily`) under a uniform second-moment bound on stochastic
gradients. -/
theorem exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : ℕ → ℕ} (arch : ∀ n, Architecture (L n))
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (arch n))
    (α : ℕ → ℕ → ℝ) (hα : ∀ n t, 0 ≤ α n t)
    (lam : ∀ n, Measure (NetworkParams (arch n)))
    {f : ∀ n, ℕ → Ω → NetworkParams (arch n)} (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (lam n) μ)
    (hfBin : ∀ n t, ∀ᵐ ω ∂μ, IsBinaryFilter (f n t ω))
    {g : ∀ n, NetworkParams (arch n) → Ξ n → NetworkParams (arch n)}
    (hg : ∀ n, Measurable (Function.uncurry (g n)))
    {ξ : ∀ n, ℕ → Ω → Ξ n} (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n, iIndepFun (stepFamily (f n) (ξ n)) μ)
    (hMom : HasUniformSecondMomentBound μ arch g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPath (arch n) (f n t) (g n))
    (T : ℕ → ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦
        paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) μ) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ ≤
          M * thetaLaw (arch n) (lam n) * ∑ t ∈ Finset.range (T n), α n t :=
  exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_of_iIndepFun_ae μ arch w₀ α hα lam hf hLaw
    hfBin hg hξ hIndep hMom (fun n t ↦ (hZero n t).ae μ (ξ n t)) T

/-! ### Generalized Harmonic Partial-Sum Bounds -/

/-- Generalized harmonic partial-sum bound: for $\alpha \ge 0$,
$\rho \in [0, 1)$, and $T \in \mathbb{N}$,
$\sum_{t = 0}^{T - 1} \alpha / (t + 1)^\rho \le (\alpha / (1 - \rho)) T^{1 - \rho}$. -/
theorem sum_div_add_one_rpow_le {α ρ : ℝ} (hα : 0 ≤ α) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (T : ℕ) :
    (∑ t ∈ Finset.range T, α / ((t : ℝ) + 1) ^ ρ) ≤ (α / (1 - ρ)) * (T : ℝ) ^ (1 - ρ) := by
  have hOneSubPos : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hTerm : ∀ t : ℕ, (1 : ℝ) / ((t : ℝ) + 1) ^ ρ ≤
      (((t + 1 : ℕ) : ℝ) ^ (1 - ρ) - (t : ℝ) ^ (1 - ρ)) / (1 - ρ) := fun t ↦ by
    have ht1Pos : 0 < (t : ℝ) + 1 := by positivity
    have hAmGm := Real.geom_mean_le_arith_mean2_weighted hOneSubPos.le hρ₀
      (Nat.cast_nonneg t) ht1Pos.le (sub_add_cancel 1 ρ)
    have hSplit : ((t : ℝ) + 1) ^ (1 - ρ) * ((t : ℝ) + 1) ^ ρ = (t : ℝ) + 1 := by
      rw [← Real.rpow_add ht1Pos, sub_add_cancel, Real.rpow_one]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos ht1Pos ρ) hOneSubPos, one_mul, Nat.cast_add,
      Nat.cast_one, sub_mul, hSplit]
    linarith
  have hSumOne : (∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ^ ρ) ≤
      (T : ℝ) ^ (1 - ρ) / (1 - ρ) := by
    refine (Finset.sum_le_sum fun t _ ↦ hTerm t).trans ?_
    rw [← Finset.sum_div, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - ρ)), Nat.cast_zero,
      Real.zero_rpow hOneSubPos.ne', sub_zero]
  calc
    (∑ t ∈ Finset.range T, α / ((t : ℝ) + 1) ^ ρ)
      = α * ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ^ ρ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ α * ((T : ℝ) ^ (1 - ρ) / (1 - ρ)) := mul_le_mul_of_nonneg_left hSumOne hα
    _ = (α / (1 - ρ)) * (T : ℝ) ^ (1 - ρ) := by ring

/-- Harmonic partial-sum bound: for $\alpha \ge 0$ and
$T \in \mathbb{N}$,
$\sum_{t = 0}^{T - 1} \alpha / (t + 1) \le \alpha (1 + \max(0, \log T))$. -/
theorem sum_div_add_one_le {α : ℝ} (hα : 0 ≤ α) (T : ℕ) :
    (∑ t ∈ Finset.range T, α / ((t : ℝ) + 1)) ≤ α * (1 + max 0 (Real.log (T : ℝ))) := by
  have hHarm : ∀ m : ℕ,
      (∑ t ∈ Finset.range (m + 1), (1 : ℝ) / ((t : ℝ) + 1)) ≤ 1 + Real.log ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      set x : ℝ := (m : ℝ) + 1
      have hxPos : 0 < x := by positivity
      have hx1Pos : 0 < x + 1 := by positivity
      have hStep : (1 : ℝ) / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
        have hExp := Real.add_one_le_exp (-(1 / (x + 1)))
        rw [show -(1 / (x + 1)) + 1 = x / (x + 1) by field_simp; ring] at hExp
        have hLog := (Real.log_le_iff_le_exp (div_pos hxPos hx1Pos)).mpr hExp
        rw [Real.log_div hxPos.ne' hx1Pos.ne'] at hLog
        linarith
      rw [show ((m + 1 : ℕ) : ℝ) + 1 = x + 1 by dsimp [x]; push_cast; ring]
      linarith
  have hOne : (∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1)) ≤
      1 + max 0 (Real.log (T : ℝ)) := by
    rcases T with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty]
      linarith [le_max_left (0 : ℝ) (Real.log ((0 : ℕ) : ℝ))]
    · refine (hHarm m).trans ?_
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
      linarith [le_max_right (0 : ℝ) (Real.log ((m : ℝ) + 1))]
  calc
    (∑ t ∈ Finset.range T, α / ((t : ℝ) + 1))
      = α * ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ α * (1 + max 0 (Real.log (T : ℝ))) := mul_le_mul_of_nonneg_left hOne hα

/-! ### Private Asymptotic Squeeze Helpers for Corollary 4.4 -/

private lemma tendsto_zero_of_exp_neg_mul_rpow_isBigO {F u : ℕ → ℝ} {T : ℕ → ℕ}
    {M ρ c α₀ : ℝ} (hM : 0 ≤ M) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hc₁ : c < (1 - ρ)⁻¹) (hα₀ : 0 < α₀) (hFNonneg : ∀ n, 0 ≤ F n)
    (hFLe : ∀ n, F n ≤ M * Real.exp (-u n) * ∑ t ∈ Finset.range (T n), α₀ / ((t : ℝ) + 1) ^ ρ)
    (hT : (fun n : ℕ ↦ (T n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.exp (c * u n)))
    (hu : Tendsto u atTop atTop) :
    Tendsto F atTop (nhds 0) := by
  have hOneSubPos : 0 < 1 - ρ := sub_pos.mpr hρ₁
  obtain ⟨C, hCPos, hCBound⟩ := hT.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hCBound
  let K : ℝ := M * (α₀ / (1 - ρ)) * C ^ (1 - ρ)
  have hRatePos : 0 < 1 - c * (1 - ρ) := by
    have : c * (1 - ρ) < (1 - ρ)⁻¹ * (1 - ρ) := mul_lt_mul_of_pos_right hc₁ hOneSubPos
    rw [inv_mul_cancel₀ hOneSubPos.ne'] at this; linarith
  have hUpperZero :
      Tendsto (fun n : ℕ ↦ K * Real.exp (-(1 - c * (1 - ρ)) * u n)) atTop (nhds 0) := by
    have hAtBot : Tendsto (fun n : ℕ ↦ -(1 - c * (1 - ρ)) * u n) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hRatePos hu)).congr
        fun _ ↦ by dsimp [Function.comp]; ring
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hAtBot).const_mul K
  have hEventBound : ∀ᶠ n : ℕ in atTop, F n ≤ K * Real.exp (-(1 - c * (1 - ρ)) * u n) := by
    filter_upwards [hCBound] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)] at hn
    have hRpowLe : (T n : ℝ) ^ (1 - ρ) ≤ C ^ (1 - ρ) * Real.exp ((c * u n) * (1 - ρ)) := by
      calc
        (T n : ℝ) ^ (1 - ρ) ≤ (C * Real.exp (c * u n)) ^ (1 - ρ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hn hOneSubPos.le
        _ = C ^ (1 - ρ) * Real.exp ((c * u n) * (1 - ρ)) := by
          rw [Real.mul_rpow hCPos.le (Real.exp_nonneg _), ← Real.exp_mul]
    calc
      F n ≤ M * Real.exp (-u n) * ((α₀ / (1 - ρ)) * (T n : ℝ) ^ (1 - ρ)) :=
        (hFLe n).trans (mul_le_mul_of_nonneg_left
          (sum_div_add_one_rpow_le hα₀.le hρ₀ hρ₁ (T n)) (by positivity))
      _ ≤ M * Real.exp (-u n) *
          ((α₀ / (1 - ρ)) * (C ^ (1 - ρ) * Real.exp ((c * u n) * (1 - ρ)))) := by gcongr
      _ = K * Real.exp (-(1 - c * (1 - ρ)) * u n) := by
        dsimp [K]
        rw [show -(1 - c * (1 - ρ)) * u n = -u n + c * u n * (1 - ρ) by ring, Real.exp_add]
        ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperZero
    (Filter.Eventually.of_forall hFNonneg) hEventBound

private lemma tendsto_zero_of_exp_neg_mul_harmonic_isBigO {F u : ℕ → ℝ} {T : ℕ → ℕ}
    {M c α₀ : ℝ} (hM : 0 ≤ M) (hc₁ : c < 1) (hα₀ : 0 < α₀) (hFNonneg : ∀ n, 0 ≤ F n)
    (hFLe : ∀ n, F n ≤ M * Real.exp (-u n) * ∑ t ∈ Finset.range (T n), α₀ / ((t : ℝ) + 1))
    (hT : (fun n : ℕ ↦ (T n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.exp (Real.exp (c * u n))))
    (hu : Tendsto u atTop atTop) :
    Tendsto F atTop (nhds 0) := by
  obtain ⟨C, _, hCBound⟩ := hT.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hCBound
  let C₁ : ℝ := max C 1
  have hC₁GeOne : 1 ≤ C₁ := le_max_right C 1
  have hC₁Pos : 0 < C₁ := zero_lt_one.trans_le hC₁GeOne
  let K₁ : ℝ := M * α₀ * (1 + Real.log C₁)
  let K₂ : ℝ := M * α₀
  have hTerm1 : Tendsto (fun n : ℕ ↦ K₁ * Real.exp (-u n)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).const_mul K₁
  have hTerm2 : Tendsto (fun n : ℕ ↦ K₂ * Real.exp (-(1 - c) * u n)) atTop (nhds 0) := by
    have hAtBot : Tendsto (fun n : ℕ ↦ -(1 - c) * u n) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (sub_pos.mpr hc₁) hu)).congr
        fun _ ↦ by dsimp [Function.comp]; ring
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hAtBot).const_mul K₂
  have hUpperZero :
      Tendsto (fun n : ℕ ↦ K₁ * Real.exp (-u n) + K₂ * Real.exp (-(1 - c) * u n))
        atTop (nhds 0) := by
    simpa only [add_zero] using hTerm1.add hTerm2
  have hEventBound :
      ∀ᶠ n : ℕ in atTop, F n ≤ K₁ * Real.exp (-u n) + K₂ * Real.exp (-(1 - c) * u n) := by
    filter_upwards [hCBound] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)] at hn
    have hnC₁ : (T n : ℝ) ≤ C₁ * Real.exp (Real.exp (c * u n)) :=
      hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_nonneg _))
    have hMaxLog : max 0 (Real.log (T n : ℝ)) ≤ Real.log C₁ + Real.exp (c * u n) := by
      rcases Nat.eq_zero_or_pos (T n) with hT0 | hTPos
      · rw [hT0, Nat.cast_zero, Real.log_zero, max_self]
        exact add_nonneg (Real.log_nonneg hC₁GeOne) (Real.exp_nonneg _)
      · have hTGe1 : (1 : ℝ) ≤ (T n : ℝ) := by exact_mod_cast hTPos
        rw [max_eq_right (Real.log_nonneg hTGe1)]
        calc
          Real.log (T n : ℝ) ≤ Real.log (C₁ * Real.exp (Real.exp (c * u n))) :=
            Real.log_le_log (zero_lt_one.trans_le hTGe1) hnC₁
          _ = Real.log C₁ + Real.exp (c * u n) := by
            rw [Real.log_mul hC₁Pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    calc
      F n ≤ M * Real.exp (-u n) * (α₀ * (1 + max 0 (Real.log (T n : ℝ)))) :=
        (hFLe n).trans (mul_le_mul_of_nonneg_left (sum_div_add_one_le hα₀.le (T n)) (by positivity))
      _ ≤ M * Real.exp (-u n) * (α₀ * (1 + (Real.log C₁ + Real.exp (c * u n)))) := by gcongr
      _ = K₁ * Real.exp (-u n) + K₂ * Real.exp (-(1 - c) * u n) := by
        dsimp [K₁, K₂]
        rw [show -(1 - c) * u n = -u n + c * u n by ring, Real.exp_add]
        ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperZero
    (Filter.Eventually.of_forall hFNonneg) hEventBound

/-! ### Section 4.1.1: Breakdown of Dropconnect on Constant-Width Networks (Corollary 4.4) -/

private theorem exists_pos_integral_paramNorm_constWidth_sub_le_ae {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → ℕ)
    (σ : ∀ n, Fin (n + 1) → ℝ → ℝ) {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n))) (α : ℕ → ℕ → ℝ)
    (hα : ∀ n t, 0 ≤ α n t) (lam : ∀ n, Measure (NetworkParams (constWidthArch n (W n) (σ n))))
    {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t)) (hLaw : ∀ n t, HasLaw (f n t) (lam n) μ)
    (hfBin : ∀ n t, ∀ᵐ ω ∂μ, IsBinaryFilter (f n t ω))
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPathAE μ (constWidthArch n (W n) (σ n)) (f n t) (g n)
      (ξ n t))
    (T : ℕ → ℕ) (boundSeq : ℕ → ℝ)
    (hTheta : ∀ n, thetaLaw (constWidthArch n (W n) (σ n)) (lam n) ≤ boundSeq n) :
    (∀ n : ℕ, Integrable (fun ω ↦
      paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) μ) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ ≤
          M * boundSeq n * ∑ t ∈ Finset.range (T n), α n t := by
  obtain ⟨hInt, M, hMPos, hBound⟩ := exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_ae μ
    (fun n ↦ constWidthArch n (W n) (σ n)) w₀ α hα lam hf hLaw hfBin hg hξ hIndep hMom hZero T
  refine ⟨hInt, M, hMPos, fun n ↦ (hBound n).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hTheta n) hMPos.le)
    (Finset.sum_nonneg fun t _ ↦ hα n t)

/-- Dropconnect parameter-displacement bound on depth-$n$, width-$W(n)$ constant-width networks
under almost-sure no-path vanishing. -/
theorem exists_pos_integral_paramNorm_dropconnect_sub_le_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)))
    (α : ℕ → ℕ → ℝ) (hα : ∀ n t, 0 ≤ α n t) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (dropconnectPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPathAE μ (constWidthArch n (W n) (σ n)) (f n t) (g n)
      (ξ n t)) (T : ℕ → ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦
      paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) μ) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ ≤
          M * Real.exp (-(n : ℝ) * p ^ (W n ^ 2)) * ∑ t ∈ Finset.range (T n), α n t := by
  refine exists_pos_integral_paramNorm_constWidth_sub_le_ae μ W σ w₀ α hα
    (fun n ↦ (dropconnectPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure)
    hf hLaw (fun n t ↦ hasLaw_dropconnectPMF_ae_isBinaryFilter (hLaw n t))
    hg hξ hIndep hMom hZero T _ fun n ↦ ?_
  rw [← hasLaw_real_pathEvent_eq_thetaLaw (hLaw n 0),
    hasLaw_dropconnectPMF_real_pathEvent (hLaw n 0)]
  have hBaseLe : 1 - p ^ (W n ^ 2) ≤ Real.exp (-p ^ (W n ^ 2)) := by
    linarith [Real.add_one_le_exp (-p ^ (W n ^ 2))]
  calc
    thetaBond p (W n) n ≤ (1 - p ^ (W n ^ 2)) ^ (n + 1) :=
      thetaBond_le_one_sub_pow_sq hp₀.le hp₁.le (W n) n
    _ ≤ (Real.exp (-p ^ (W n ^ 2))) ^ (n + 1) :=
      pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)) hBaseLe _
    _ = Real.exp (-((n : ℝ) + 1) * p ^ (W n ^ 2)) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ Real.exp (-(n : ℝ) * p ^ (W n ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [pow_nonneg hp₀.le (W n ^ 2)])

/-- Dropconnect specialization of the parameter-displacement bound on depth-$n$, width-$W(n)$
constant-width networks. -/
theorem exists_pos_integral_paramNorm_dropconnect_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)))
    (α : ℕ → ℕ → ℝ) (hα : ∀ n t, 0 ≤ α n t) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (dropconnectPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPath (constWidthArch n (W n) (σ n)) (f n t) (g n))
    (T : ℕ → ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦
      paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) μ) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ ≤
          M * Real.exp (-(n : ℝ) * p ^ (W n ^ 2)) * ∑ t ∈ Finset.range (T n), α n t :=
  exists_pos_integral_paramNorm_dropconnect_sub_le_ae μ W σ w₀ α hα hp₀ hp₁ hf hLaw hg hξ
    hIndep hMom (fun n t ↦ (hZero n t).ae μ (ξ n t)) T

/-- Polynomial step-size decay breakdown for dropconnect under almost-sure no-path vanishing. -/
theorem tendsto_integral_paramNorm_dropconnect_sub_zero_of_rpow_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n))) {α : ℕ → ℕ → ℝ} {ρ c α₀ p : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (_hc₀ : 0 < c) (hc₁ : c < (1 - ρ)⁻¹) (hα₀ : 0 < α₀)
    (hαEq : ∀ n t, α n t = α₀ / ((t : ℝ) + 1) ^ ρ) (hp₀ : 0 < p) (hp₁ : p < 1)
    {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (dropconnectPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPathAE μ (constWidthArch n (W n) (σ n)) (f n t) (g n)
      (ξ n t)) {T : ℕ → ℕ}
    (hT : (fun n : ℕ ↦ (T n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.exp (c * (n : ℝ) * p ^ (W n ^ 2))))
    (hDiverge : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ (W n ^ 2)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ)
      atTop (nhds 0) := by
  have hαNonneg : ∀ n t, 0 ≤ α n t := fun n t ↦ by
    rw [hαEq n t]; exact div_nonneg hα₀.le (Real.rpow_nonneg (by positivity) ρ)
  obtain ⟨_, M, hMPos, hBound⟩ := exists_pos_integral_paramNorm_dropconnect_sub_le_ae μ W σ w₀ α
    hαNonneg hp₀ hp₁ hf hLaw hg hξ hIndep hMom hZero T
  refine tendsto_zero_of_exp_neg_mul_rpow_isBigO hMPos.le hρ₀ hρ₁ hc₁ hα₀
    (fun n ↦ integral_nonneg fun _ ↦ paramNorm_nonneg _)
    (fun n ↦ by simpa only [neg_mul, hαEq n] using hBound n)
    (by simpa only [mul_assoc] using hT) hDiverge

/-- Polynomial step-size decay breakdown for dropconnect. -/
theorem tendsto_integral_paramNorm_dropconnect_sub_zero_of_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n))) {α : ℕ → ℕ → ℝ} {ρ c α₀ p : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (_hc₀ : 0 < c) (hc₁ : c < (1 - ρ)⁻¹) (hα₀ : 0 < α₀)
    (hαEq : ∀ n t, α n t = α₀ / ((t : ℝ) + 1) ^ ρ) (hp₀ : 0 < p) (hp₁ : p < 1)
    {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (dropconnectPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPath (constWidthArch n (W n) (σ n)) (f n t) (g n))
    {T : ℕ → ℕ}
    (hT : (fun n : ℕ ↦ (T n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.exp (c * (n : ℝ) * p ^ (W n ^ 2))))
    (hDiverge : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ (W n ^ 2)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ)
      atTop (nhds 0) :=
  tendsto_integral_paramNorm_dropconnect_sub_zero_of_rpow_ae μ W σ w₀ hρ₀ hρ₁ _hc₀ hc₁ hα₀
    hαEq hp₀ hp₁ hf hLaw hg hξ hIndep hMom (fun n t ↦ (hZero n t).ae μ (ξ n t)) hT hDiverge

/-- Harmonic step-size decay breakdown for dropconnect under almost-sure no-path vanishing. -/
theorem tendsto_integral_paramNorm_dropconnect_sub_zero_of_harmonic_ae {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ) {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n))) {α : ℕ → ℕ → ℝ} {c α₀ p : ℝ}
    (_hc₀ : 0 < c) (hc₁ : c < 1) (hα₀ : 0 < α₀) (hαEq : ∀ n t, α n t = α₀ / ((t : ℝ) + 1))
    (hp₀ : 0 < p) (hp₁ : p < 1) {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (dropconnectPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPathAE μ (constWidthArch n (W n) (σ n)) (f n t) (g n)
      (ξ n t)) {T : ℕ → ℕ}
    (hT : (fun n : ℕ ↦ (T n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.exp (Real.exp (c * (n : ℝ) * p ^ (W n ^ 2)))))
    (hDiverge : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ (W n ^ 2)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ)
      atTop (nhds 0) := by
  have hαNonneg : ∀ n t, 0 ≤ α n t := fun n t ↦ by
    rw [hαEq n t]; exact div_nonneg hα₀.le (by positivity)
  obtain ⟨_, M, hMPos, hBound⟩ := exists_pos_integral_paramNorm_dropconnect_sub_le_ae μ W σ w₀ α
    hαNonneg hp₀ hp₁ hf hLaw hg hξ hIndep hMom hZero T
  refine tendsto_zero_of_exp_neg_mul_harmonic_isBigO hMPos.le hc₁ hα₀
    (fun n ↦ integral_nonneg fun _ ↦ paramNorm_nonneg _)
    (fun n ↦ by simpa only [neg_mul, hαEq n] using hBound n)
    (by simpa only [mul_assoc] using hT) hDiverge

/-- Harmonic step-size decay breakdown for dropconnect. -/
theorem tendsto_integral_paramNorm_dropconnect_sub_zero_of_harmonic {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ) {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n))) {α : ℕ → ℕ → ℝ} {c α₀ p : ℝ}
    (_hc₀ : 0 < c) (hc₁ : c < 1) (hα₀ : 0 < α₀) (hαEq : ∀ n t, α n t = α₀ / ((t : ℝ) + 1))
    (hp₀ : 0 < p) (hp₁ : p < 1) {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (dropconnectPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPath (constWidthArch n (W n) (σ n)) (f n t) (g n))
    {T : ℕ → ℕ}
    (hT : (fun n : ℕ ↦ (T n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.exp (Real.exp (c * (n : ℝ) * p ^ (W n ^ 2)))))
    (hDiverge : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ (W n ^ 2)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ)
      atTop (nhds 0) :=
  tendsto_integral_paramNorm_dropconnect_sub_zero_of_harmonic_ae μ W σ w₀ _hc₀ hc₁ hα₀ hαEq
    hp₀ hp₁ hf hLaw hg hξ hIndep hMom (fun n t ↦ (hZero n t).ae μ (ξ n t)) hT hDiverge

/-! ### Original Dropout (Site Percolation) Breakdown Analogue -/

/-- Neuron-level dropout (site percolation) parameter-displacement bound on depth-$n$,
width-$W(n)$ constant-width networks under almost-sure no-path vanishing. -/
theorem exists_pos_integral_paramNorm_siteDropout_sub_le_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)))
    (α : ℕ → ℕ → ℝ) (hα : ∀ n t, 0 ≤ α n t) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (siteDropoutPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPathAE μ (constWidthArch n (W n) (σ n)) (f n t) (g n)
      (ξ n t)) (T : ℕ → ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦
      paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) μ) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ ≤
          M * Real.exp (-(n : ℝ) * p ^ W n) * ∑ t ∈ Finset.range (T n), α n t := by
  refine exists_pos_integral_paramNorm_constWidth_sub_le_ae μ W σ w₀ α hα
    (fun n ↦ (siteDropoutPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure)
    hf hLaw (fun n t ↦ hasLaw_siteDropoutPMF_ae_isBinaryFilter (hLaw n t))
    hg hξ hIndep hMom hZero T _ fun n ↦ ?_
  rw [← hasLaw_real_pathEvent_eq_thetaLaw (hLaw n 0),
    hasLaw_siteDropoutPMF_real_pathEvent (hLaw n 0)]
  rcases Nat.eq_zero_or_pos (W n) with hW0 | hWPos
  · rw [hW0, thetaSite_zero_width]; exact Real.exp_nonneg _
  · rw [thetaSite_eq p hWPos n]
    have hBaseLe : 1 - p ^ W n ≤ Real.exp (-p ^ W n) := by
      linarith [Real.add_one_le_exp (-p ^ W n)]
    calc
      (1 - p ^ W n) ^ n ≤ (Real.exp (-p ^ W n)) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)) hBaseLe n
      _ = Real.exp (-(n : ℝ) * p ^ W n) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Original neuron-level dropout (site percolation) specialization of the parameter-displacement
bound on depth-$n$, width-$W(n)$ constant-width networks. -/
theorem exists_pos_integral_paramNorm_siteDropout_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)))
    (α : ℕ → ℕ → ℝ) (hα : ∀ n t, 0 ≤ α n t) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (siteDropoutPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPath (constWidthArch n (W n) (σ n)) (f n t) (g n))
    (T : ℕ → ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦
      paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n)) μ) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ ≤
          M * Real.exp (-(n : ℝ) * p ^ W n) * ∑ t ∈ Finset.range (T n), α n t :=
  exists_pos_integral_paramNorm_siteDropout_sub_le_ae μ W σ w₀ α hα hp₀ hp₁ hf hLaw hg hξ
    hIndep hMom (fun n t ↦ (hZero n t).ae μ (ξ n t)) T

/-- Polynomial step-size decay breakdown for original neuron-level dropout under almost-sure
no-path vanishing. -/
theorem tendsto_integral_paramNorm_siteDropout_sub_zero_of_rpow_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n))) {α : ℕ → ℕ → ℝ} {ρ c α₀ p : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (_hc₀ : 0 < c) (hc₁ : c < (1 - ρ)⁻¹) (hα₀ : 0 < α₀)
    (hαEq : ∀ n t, α n t = α₀ / ((t : ℝ) + 1) ^ ρ) (hp₀ : 0 < p) (hp₁ : p < 1)
    {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (siteDropoutPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPathAE μ (constWidthArch n (W n) (σ n)) (f n t) (g n)
      (ξ n t)) {T : ℕ → ℕ}
    (hT : (fun n : ℕ ↦ (T n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.exp (c * (n : ℝ) * p ^ W n)))
    (hDiverge : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ)
      atTop (nhds 0) := by
  have hαNonneg : ∀ n t, 0 ≤ α n t := fun n t ↦ by
    rw [hαEq n t]; exact div_nonneg hα₀.le (Real.rpow_nonneg (by positivity) ρ)
  obtain ⟨_, M, hMPos, hBound⟩ := exists_pos_integral_paramNorm_siteDropout_sub_le_ae μ W σ w₀ α
    hαNonneg hp₀ hp₁ hf hLaw hg hξ hIndep hMom hZero T
  refine tendsto_zero_of_exp_neg_mul_rpow_isBigO hMPos.le hρ₀ hρ₁ hc₁ hα₀
    (fun n ↦ integral_nonneg fun _ ↦ paramNorm_nonneg _)
    (fun n ↦ by simpa only [neg_mul, hαEq n] using hBound n)
    (by simpa only [mul_assoc] using hT) hDiverge

/-- Polynomial step-size decay breakdown for original neuron-level dropout. -/
theorem tendsto_integral_paramNorm_siteDropout_sub_zero_of_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n))) {α : ℕ → ℕ → ℝ} {ρ c α₀ p : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (_hc₀ : 0 < c) (hc₁ : c < (1 - ρ)⁻¹) (hα₀ : 0 < α₀)
    (hαEq : ∀ n t, α n t = α₀ / ((t : ℝ) + 1) ^ ρ) (hp₀ : 0 < p) (hp₁ : p < 1)
    {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (siteDropoutPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPath (constWidthArch n (W n) (σ n)) (f n t) (g n))
    {T : ℕ → ℕ}
    (hT : (fun n : ℕ ↦ (T n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.exp (c * (n : ℝ) * p ^ W n)))
    (hDiverge : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ)
      atTop (nhds 0) :=
  tendsto_integral_paramNorm_siteDropout_sub_zero_of_rpow_ae μ W σ w₀ hρ₀ hρ₁ _hc₀ hc₁ hα₀
    hαEq hp₀ hp₁ hf hLaw hg hξ hIndep hMom (fun n t ↦ (hZero n t).ae μ (ξ n t)) hT hDiverge

/-- Harmonic step-size decay breakdown for original neuron-level dropout under almost-sure no-path
vanishing. -/
theorem tendsto_integral_paramNorm_siteDropout_sub_zero_of_harmonic_ae {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ) {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n))) {α : ℕ → ℕ → ℝ} {c α₀ p : ℝ}
    (_hc₀ : 0 < c) (hc₁ : c < 1) (hα₀ : 0 < α₀) (hαEq : ∀ n t, α n t = α₀ / ((t : ℝ) + 1))
    (hp₀ : 0 < p) (hp₁ : p < 1) {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (siteDropoutPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPathAE μ (constWidthArch n (W n) (σ n)) (f n t) (g n)
      (ξ n t)) {T : ℕ → ℕ}
    (hT : (fun n : ℕ ↦ (T n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.exp (Real.exp (c * (n : ℝ) * p ^ W n))))
    (hDiverge : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ)
      atTop (nhds 0) := by
  have hαNonneg : ∀ n t, 0 ≤ α n t := fun n t ↦ by
    rw [hαEq n t]; exact div_nonneg hα₀.le (by positivity)
  obtain ⟨_, M, hMPos, hBound⟩ := exists_pos_integral_paramNorm_siteDropout_sub_le_ae μ W σ w₀ α
    hαNonneg hp₀ hp₁ hf hLaw hg hξ hIndep hMom hZero T
  refine tendsto_zero_of_exp_neg_mul_harmonic_isBigO hMPos.le hc₁ hα₀
    (fun n ↦ integral_nonneg fun _ ↦ paramNorm_nonneg _)
    (fun n ↦ by simpa only [neg_mul, hαEq n] using hBound n)
    (by simpa only [mul_assoc] using hT) hDiverge

/-- Harmonic step-size decay breakdown for original neuron-level dropout. -/
theorem tendsto_integral_paramNorm_siteDropout_sub_zero_of_harmonic {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℕ → ℕ) (σ : ∀ n, Fin (n + 1) → ℝ → ℝ) {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (w₀ : ∀ n, NetworkParams (constWidthArch n (W n) (σ n))) {α : ℕ → ℕ → ℝ} {c α₀ p : ℝ}
    (_hc₀ : 0 < c) (hc₁ : c < 1) (hα₀ : 0 < α₀) (hαEq : ∀ n t, α n t = α₀ / ((t : ℝ) + 1))
    (hp₀ : 0 < p) (hp₁ : p < 1) {f : ∀ n, ℕ → Ω → NetworkParams (constWidthArch n (W n) (σ n))}
    (hf : ∀ n t, Measurable (f n t))
    (hLaw : ∀ n t, HasLaw (f n t) (siteDropoutPMF p hp₀.le hp₁.le (W n) n (σ n)).toMeasure μ)
    {g : ∀ n, NetworkParams (constWidthArch n (W n) (σ n)) → Ξ n →
      NetworkParams (constWidthArch n (W n) (σ n))}
    (hg : ∀ n, Measurable (Function.uncurry (g n))) {ξ : ∀ n, ℕ → Ω → Ξ n}
    (hξ : ∀ n t, Measurable (ξ n t))
    (hIndep : ∀ n t, IndepFun (fun ω ↦
      (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) t ω, f n t ω)) (ξ n t) μ)
    (hMom : HasUniformGradientMomentBound μ (fun n ↦ constWidthArch n (W n) (σ n)) g ξ)
    (hZero : ∀ n t, HasZeroUpdatesOnNoPath (constWidthArch n (W n) (σ n)) (f n t) (g n))
    {T : ℕ → ℕ}
    (hT : (fun n : ℕ ↦ (T n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.exp (Real.exp (c * (n : ℝ) * p ^ W n))))
    (hDiverge : Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, paramNorm (dropoutSgdIter (w₀ n) (α n) (f n) (g n) (ξ n) (T n) ω - w₀ n) ∂μ)
      atTop (nhds 0) :=
  tendsto_integral_paramNorm_siteDropout_sub_zero_of_harmonic_ae μ W σ w₀ _hc₀ hc₁ hα₀ hαEq
    hp₀ hp₁ hf hLaw hg hξ hIndep hMom (fun n t ↦ (hZero n t).ae μ (ξ n t)) hT hDiverge

/-! ### Logarithmic Width Scaling Sufficient Conditions -/

/-- For $p \in (0, 1)$ and $W(n) = o(\log n)$, the site-dropout scaling exponent satisfies
$n p^{W(n)} \to \infty$ as $n \to \infty$. -/
theorem tendsto_mul_pow_atTop_of_isLittleO_log {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop atTop := by
  have hNegLogpPos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp₀ hp₁)
  have hLower : Tendsto (fun n : ℕ ↦ Real.exp ((1 / 2) * Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by norm_num)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine tendsto_atTop_mono' atTop ?_ hLower
  filter_upwards [hW.bound (show 0 < 1 / (2 * (-Real.log p)) by positivity),
    eventually_gt_atTop 1] with n hn hn1
  have hnPos : 0 < (n : ℝ) := by positivity
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hLogPos.le] at hn
  rw [show (n : ℝ) * p ^ W n = Real.exp (Real.log (n : ℝ) + (W n : ℝ) * Real.log p) by
    rw [Real.exp_add, Real.exp_log hnPos, ← Real.rpow_natCast p, Real.rpow_def_of_pos hp₀,
      mul_comm (Real.log p)]]
  apply Real.exp_le_exp.mpr
  have hDom : (W n : ℝ) * (-Real.log p) ≤ (1 / 2) * Real.log (n : ℝ) := by
    calc
      (W n : ℝ) * (-Real.log p)
        ≤ (1 / (2 * (-Real.log p)) * Real.log (n : ℝ)) * (-Real.log p) :=
          mul_le_mul_of_nonneg_right hn hNegLogpPos.le
      _ = (1 / 2) * Real.log (n : ℝ) := by field_simp [(Real.log_neg hp₀ hp₁).ne]
  linarith

/-- For $p \in (0, 1)$ and $W(n) = o(\sqrt{\log n})$, the dropconnect scaling exponent satisfies
$n p^{W(n)^2} \to \infty$ as $n \to \infty$. -/
theorem tendsto_mul_pow_sq_atTop_of_isLittleO_sqrt_log {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ (W n ^ 2)) atTop atTop := by
  have hWSq : (fun n : ℕ ↦ ((W n ^ 2 : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
    refine (hW.mul hW).congr' (Eventually.of_forall fun n ↦ by push_cast; ring) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    exact Real.mul_self_sqrt (Real.log_nonneg (by exact_mod_cast hn1))
  exact tendsto_mul_pow_atTop_of_isLittleO_log hp₀ hp₁ hWSq

private lemma isLittleO_log_rpow_of_lt {τ₁ τ₂ : ℝ} (hτ : τ₁ < τ₂) :
    (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ τ₁) =o[atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ τ₂) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn1 h0
    exact False.elim ((Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn1)) τ₂).ne' h0)
  · have hExp : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(τ₂ - τ₁))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hτ)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine hExp.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn1
    rw [neg_sub, Real.rpow_sub (Real.log_pos (by exact_mod_cast hn1))]

/-- For $p \in (0, 1)$, $\tau \in [0, 1)$, and $W(n) = O(\log^\tau n)$, the site-dropout scaling
exponent satisfies $n p^{W(n)} \to \infty$ as $n \to \infty$. -/
theorem tendsto_mul_pow_atTop_of_isBigO_log_rpow {p τ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (_hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =O[atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ τ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ W n) atTop atTop :=
  tendsto_mul_pow_atTop_of_isLittleO_log hp₀ hp₁ (hW.trans_isLittleO (by
    simpa only [Real.rpow_one] using isLittleO_log_rpow_of_lt hτ₁))

/-- For $p \in (0, 1)$, $\tau \in [0, 1 / 2)$, and $W(n) = O(\log^\tau n)$, the dropconnect
scaling exponent satisfies $n p^{W(n)^2} \to \infty$ as $n \to \infty$. -/
theorem tendsto_mul_pow_sq_atTop_of_isBigO_log_rpow {p τ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1 / 2) {W : ℕ → ℕ}
    (hW : (fun n : ℕ ↦ (W n : ℝ)) =O[atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ τ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * p ^ (W n ^ 2)) atTop atTop := by
  have hWSq : (fun n : ℕ ↦ ((W n ^ 2 : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (2 * τ)) := by
    obtain ⟨C, _, hCBound⟩ := hW.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hCBound
    refine Asymptotics.IsBigO.of_bound (C ^ 2) ?_
    filter_upwards [hCBound, eventually_gt_atTop 1] with n hn hn1
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hLogPos.le τ)] at hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hLogPos.le (2 * τ)), Nat.cast_pow]
    calc
      (W n : ℝ) ^ 2 ≤ (C * (Real.log (n : ℝ)) ^ τ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
      _ = C ^ 2 * ((Real.log (n : ℝ)) ^ τ) ^ (2 : ℕ) := by ring
      _ = C ^ 2 * (Real.log (n : ℝ)) ^ (2 * τ) := by
        rw [← Real.rpow_natCast ((Real.log (n : ℝ)) ^ τ), ← Real.rpow_mul hLogPos.le]
        ring_nf
  exact tendsto_mul_pow_atTop_of_isBigO_log_rpow hp₀ hp₁ (by linarith) (by linarith) hWSq

end Papers.arxiv_2512_13853
