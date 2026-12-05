module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Zheng Dong, Yao Xie, "Deep
   spatio-temporal point processes: Advances and new directions", arXiv:2504.06364 (v1),
   https://arxiv.org/abs/2504.06364v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2504_06364.ClassicalIntensity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Integral.Measurable

/-!
# Causal Point-Process Compensators and History-Conditioned Rate Limits

Establishes the Papangelou–Brémaud causal compensator framework (`IsCausalProcess`,
`HasCausalConditionalIntensity`) shared across the conditional intensity rate limit of Section
2, the maximum-likelihood perturbation and identifiability theory of
Section 4.2.2, and the
least-squares unbiasedness identity of Section 4.3 (`\eqref{pop_l2_loss}`, `\eqref{LS_loss}`) in
Cheng, Dong, and Xie, *Deep Spatio-temporal Point Processes: Advances and New Directions*
(`arXiv:2504.06364v1`):

1. **Strict causal processes and causal conditional intensity**:
   - `IsCausalProcess`: measurability/adaptivity condition requiring a process `H ω x` to depend
     on `ω` solely through the strict causal restriction
     `(N ω).restrict {x' | timeOf x' < timeOf x}`;
   - `HasCausalConditionalIntensity`: nonnegative `lintegral` compensator characterization
     `∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P = ∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P` across all
     jointly measurable strictly causal nonnegative test processes `H`.
2. **Automatic finiteness and signed Bochner compensator transfer**:
   - `HasCausalConditionalIntensity.ae_univ_lt_top`: derives almost-sure finiteness
     `N ω Set.univ < ∞` from an almost-sure upper bound `lam ω x ≤ c₂` on finite `(X, ν)` and
     `(Ω, P)`;
   - `HasCausalConditionalIntensity.integral_eq`: transfers the nonnegative `lintegral` compensator
     identity to bounded signed real-valued causal processes `g : Ω → X → ℝ`.
3. **Conditional intensity rate limit given causal history**:
   - `tendsto_conditionalIntensity_of_hasCausalConditionalIntensity`: proves that on any
     positive-probability causal history event `E` determined by strict past events prior to `t`,
     the conditional expected count over `[t, t + Δt] × B(s, Δs)` normalized by
     `Δt * volume (B(s, Δs))` converges to `lamE (t, s)` as `(Δt, Δs) → (0⁺, 0⁺)`.

## Main declarations

- `Papers.arxiv_2504_06364.IsCausalProcess`,
  `Papers.arxiv_2504_06364.isCausalProcess_iff`,
  `Papers.arxiv_2504_06364.HasCausalConditionalIntensity`,
  `Papers.arxiv_2504_06364.hasCausalConditionalIntensity_def`,
  `Papers.arxiv_2504_06364.hasCausalConditionalIntensity_iff`,
  `Papers.arxiv_2504_06364.HasCausalConditionalIntensity.ae_univ_lt_top`,
  `Papers.arxiv_2504_06364.HasCausalConditionalIntensity.integral_eq`,
  `Papers.arxiv_2504_06364.tendsto_conditionalIntensity_of_hasCausalConditionalIntensity`.

## Source correspondence

- `final.tex` (`arXiv:2504.06364v1`):
  - Section 2 (`\label{sec:background}`, lines 160–170): conditional intensity rate limit given
    causal history $\mathcal{H}_t$;
  - Section 4.2.2 (lines 712–721): martingale compensator identity
    $\mathbb{E}[d\mathbb{N}_j(x) / \lambda_j[k^*](x) - dx] = 0$ and quadratic compensator identity;
  - Section 4.3 (lines 747–762): conditional expectation identity for empirical least-squares loss.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_06364

/-- A process `H : Ω → X → β` is strictly causal with respect to `timeOf` and random counting
measure `N` if `H ω x` depends on `ω` only through `(N ω).restrict {x' | timeOf x' < timeOf x}`. -/
def IsCausalProcess {Ω X β : Type*} [MeasurableSpace X] (timeOf : X → ℝ)
    (N : Ω → Measure X) (H : Ω → X → β) : Prop :=
  ∀ ω₁ ω₂ x,
    (N ω₁).restrict {x' | timeOf x' < timeOf x} =
      (N ω₂).restrict {x' | timeOf x' < timeOf x} →
    H ω₁ x = H ω₂ x

/-- Definitional expansion of `IsCausalProcess`. -/
theorem isCausalProcess_def {Ω X β : Type*} [MeasurableSpace X] (timeOf : X → ℝ)
    (N : Ω → Measure X) (H : Ω → X → β) :
    IsCausalProcess timeOf N H =
      (∀ ω₁ ω₂ x,
        (N ω₁).restrict {x' | timeOf x' < timeOf x} =
          (N ω₂).restrict {x' | timeOf x' < timeOf x} →
        H ω₁ x = H ω₂ x) := by
  rfl

/-- Equivalence characterization of `IsCausalProcess`. -/
@[simp] theorem isCausalProcess_iff {Ω X β : Type*} [MeasurableSpace X]
    {timeOf : X → ℝ} {N : Ω → Measure X} {H : Ω → X → β} :
    IsCausalProcess timeOf N H ↔
      ∀ ω₁ ω₂ x,
        (N ω₁).restrict {x' | timeOf x' < timeOf x} =
          (N ω₂).restrict {x' | timeOf x' < timeOf x} →
        H ω₁ x = H ω₂ x := by
  rfl

/-- **Papangelou–Brémaud causal conditional intensity**: `N : Ω → Measure X` on `(Ω, P)` admits
causal conditional intensity `lam : Ω → X → ℝ` with respect to reference measure `ν` and time map
`timeOf` if `N` is measurable, `lam` is jointly measurable, strictly causal, and a.s. nonnegative,
and every nonnegative jointly measurable strictly causal test process `H : Ω → X → ℝ≥0∞` satisfies
`∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P = ∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P`. -/
def HasCausalConditionalIntensity {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (timeOf : X → ℝ) (ν : Measure X) (P : Measure Ω)
    (N : Ω → Measure X) (lam : Ω → X → ℝ) : Prop :=
  Measurable N ∧
  Measurable (Function.uncurry lam) ∧
  IsCausalProcess timeOf N lam ∧
  (∀ᵐ ω ∂P, ∀ x, 0 ≤ lam ω x) ∧
  ∀ H : Ω → X → ℝ≥0∞,
    Measurable (Function.uncurry H) →
    IsCausalProcess timeOf N H →
    ∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P =
      ∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P

/-- Definitional expansion of `HasCausalConditionalIntensity`. -/
theorem hasCausalConditionalIntensity_def {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (timeOf : X → ℝ) (ν : Measure X) (P : Measure Ω)
    (N : Ω → Measure X) (lam : Ω → X → ℝ) :
    HasCausalConditionalIntensity timeOf ν P N lam =
      (Measurable N ∧
      Measurable (Function.uncurry lam) ∧
      IsCausalProcess timeOf N lam ∧
      (∀ᵐ ω ∂P, ∀ x, 0 ≤ lam ω x) ∧
      ∀ H : Ω → X → ℝ≥0∞,
        Measurable (Function.uncurry H) →
        IsCausalProcess timeOf N H →
        ∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P =
          ∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P) := by
  rfl

/-- Equivalence characterization of `HasCausalConditionalIntensity`. -/
@[simp] theorem hasCausalConditionalIntensity_iff {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {timeOf : X → ℝ} {ν : Measure X} {P : Measure Ω}
    {N : Ω → Measure X} {lam : Ω → X → ℝ} :
    HasCausalConditionalIntensity timeOf ν P N lam ↔
      Measurable N ∧
      Measurable (Function.uncurry lam) ∧
      IsCausalProcess timeOf N lam ∧
      (∀ᵐ ω ∂P, ∀ x, 0 ≤ lam ω x) ∧
      ∀ H : Ω → X → ℝ≥0∞,
        Measurable (Function.uncurry H) →
        IsCausalProcess timeOf N H →
        ∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P =
          ∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P := by
  rfl

/-- Under `HasCausalConditionalIntensity` on a finite reference space `(X, ν)` and finite measure
`P` with an almost-sure upper bound `lam ω x ≤ c₂`, `N ω` has finite total mass almost surely. -/
theorem HasCausalConditionalIntensity.ae_univ_lt_top {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {timeOf : X → ℝ} {ν : Measure X} [IsFiniteMeasure ν]
    {P : Measure Ω} [IsFiniteMeasure P] {N : Ω → Measure X} {lam : Ω → X → ℝ}
    (hInt : HasCausalConditionalIntensity timeOf ν P N lam)
    {c₂ : ℝ} (hbound : ∀ᵐ ω ∂P, ∀ x, lam ω x ≤ c₂) :
    ∀ᵐ ω ∂P, N ω Set.univ < ∞ := by
  rw [hasCausalConditionalIntensity_iff] at hInt
  rcases hInt with ⟨hN, _, _, _, hcomp⟩
  have h1 := hcomp (fun _ _ ↦ 1) measurable_const (fun _ _ _ _ ↦ rfl)
  simp only [lintegral_one, one_mul] at h1
  have hrhs_le :
      (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (lam ω x) ∂ν ∂P) ≤
        ENNReal.ofReal c₂ * ν Set.univ * P Set.univ := by
    have hae : (fun ω ↦ ∫⁻ x, ENNReal.ofReal (lam ω x) ∂ν) ≤ᵐ[P]
        fun _ ↦ ENNReal.ofReal c₂ * ν Set.univ := by
      filter_upwards [hbound] with ω hω
      calc (∫⁻ x, ENNReal.ofReal (lam ω x) ∂ν)
          ≤ ∫⁻ _, ENNReal.ofReal c₂ ∂ν :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hω x)
        _ = ENNReal.ofReal c₂ * ν Set.univ := lintegral_const _
    calc (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (lam ω x) ∂ν ∂P)
        ≤ ∫⁻ _, ENNReal.ofReal c₂ * ν Set.univ ∂P := lintegral_mono_ae hae
      _ = ENNReal.ofReal c₂ * ν Set.univ * P Set.univ := by
          rw [lintegral_const, mul_assoc]
  have hfin : (∫⁻ ω, N ω Set.univ ∂P) < ∞ := by
    rw [h1]
    exact lt_of_le_of_lt hrhs_le
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _))
        (measure_lt_top P _))
  exact ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp hN) hfin.ne

/-- **Signed Bochner compensator identity**: for a bounded jointly measurable strictly causal
process `g : Ω → X → ℝ` under `HasCausalConditionalIntensity` with a.s. bounded intensity
`0 ≤ lam ω x ≤ c₂` on finite `(X, ν)` and `(Ω, P)`, `g ω` is a.s. `N ω`-integrable and
`∫ ω, (∫ x, g ω x ∂(N ω)) ∂P = ∫ ω, (∫ x, g ω x * lam ω x ∂ν) ∂P`. -/
theorem HasCausalConditionalIntensity.integral_eq {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {timeOf : X → ℝ} {ν : Measure X} [IsFiniteMeasure ν]
    {P : Measure Ω} [IsFiniteMeasure P] {N : Ω → Measure X} {lam : Ω → X → ℝ}
    (hInt : HasCausalConditionalIntensity timeOf ν P N lam)
    {g : Ω → X → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_causal : IsCausalProcess timeOf N g)
    {M c₂ : ℝ} (hM : 0 ≤ M)
    (hg_bd : ∀ᵐ ω ∂P, ∀ x, |g ω x| ≤ M)
    (hlam_bd : ∀ᵐ ω ∂P, ∀ x, lam ω x ≤ c₂) :
    (∀ᵐ ω ∂P, Integrable (g ω) (N ω)) ∧
    Integrable (fun ω ↦ ∫ x, g ω x ∂(N ω)) P ∧
    Integrable (fun ω ↦ ∫ x, g ω x * lam ω x ∂ν) P ∧
    (∫ ω, (∫ x, g ω x ∂(N ω)) ∂P) = ∫ ω, (∫ x, g ω x * lam ω x ∂ν) ∂P := by
  have hNfin : ∀ᵐ ω ∂P, N ω Set.univ < ∞ := hInt.ae_univ_lt_top hlam_bd
  rw [hasCausalConditionalIntensity_iff] at hInt
  rcases hInt with ⟨hN, hlam_meas, _, hlam_nn, hcomp⟩
  have hpart : ∀ h : Ω → X → ℝ,
      Measurable (Function.uncurry h) →
      IsCausalProcess timeOf N h →
      (∀ ω x, 0 ≤ h ω x) →
      (∀ᵐ ω ∂P, ∀ x, h ω x ≤ M) →
      (∀ᵐ ω ∂P, Integrable (h ω) (N ω)) ∧
      Integrable (fun ω ↦ ∫ x, h ω x ∂(N ω)) P ∧
      Integrable (fun ω ↦ ∫ x, h ω x * lam ω x ∂ν) P ∧
      (∫ ω, (∫ x, h ω x ∂(N ω)) ∂P) = ∫ ω, (∫ x, h ω x * lam ω x ∂ν) ∂P := by
    intro h hh_meas hh_causal hh_nn hh_bd
    let H : Ω → X → ℝ≥0∞ := fun ω x ↦ ENNReal.ofReal (h ω x)
    have hH_meas : Measurable (Function.uncurry H) :=
      ENNReal.measurable_ofReal.comp hh_meas
    have hH_causal : IsCausalProcess timeOf N H := fun ω₁ ω₂ x hrest ↦
      congrArg ENNReal.ofReal (hh_causal ω₁ ω₂ x hrest)
    have hH_eq := hcomp H hH_meas hH_causal
    have hae_int_N : ∀ᵐ ω ∂P, Integrable (h ω) (N ω) := by
      filter_upwards [hNfin, hh_bd] with ω hω_fin hω_bd
      have : IsFiniteMeasure (N ω) := ⟨hω_fin⟩
      refine ⟨(hh_meas.comp
        (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable, ?_⟩
      calc (∫⁻ x, ‖h ω x‖ₑ ∂(N ω))
          ≤ ∫⁻ _, ENNReal.ofReal M ∂(N ω) := lintegral_mono fun x ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (hh_nn ω x)]
            exact ENNReal.ofReal_le_ofReal (hω_bd x)
        _ = ENNReal.ofReal M * N ω Set.univ := lintegral_const _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω_fin
    have hpt_int : ∀ ω, (∀ x, h ω x ≤ M) → (∀ x, 0 ≤ lam ω x) → (∀ x, lam ω x ≤ c₂) →
        Integrable (fun x ↦ h ω x * lam ω x) ν := by
      intro ω hω_h hω_nn hω_c₂
      have hprod_meas : Measurable (Function.uncurry fun ω x ↦ h ω x * lam ω x) :=
        hh_meas.mul hlam_meas
      refine ⟨(hprod_meas.comp
        (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable, ?_⟩
      calc (∫⁻ x, ‖h ω x * lam ω x‖ₑ ∂ν)
          ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) ∂ν := lintegral_mono fun x ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hh_nn ω x) (hω_nn x))]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul (hω_h x) (hω_c₂ x) (hω_nn x) hM)
        _ = ENNReal.ofReal (M * c₂) * ν Set.univ := lintegral_const _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
    have hint_rhs : Integrable (fun ω ↦ ∫ x, h ω x * lam ω x ∂ν) P := by
      have hprod_meas : Measurable (Function.uncurry fun ω x ↦ h ω x * lam ω x) :=
        hh_meas.mul hlam_meas
      refine ⟨(hprod_meas.stronglyMeasurable.integral_prod_right).aestronglyMeasurable, ?_⟩
      have hae_le : (fun ω ↦ ‖∫ x, h ω x * lam ω x ∂ν‖ₑ) ≤ᵐ[P]
          fun _ ↦ ENNReal.ofReal (M * c₂ * ν.real Set.univ) := by
        filter_upwards [hh_bd, hlam_nn, hlam_bd] with ω hω_h hω_nn hω_c₂
        rw [← ofReal_norm, Real.norm_of_nonneg
          (integral_nonneg fun x ↦ mul_nonneg (hh_nn ω x) (hω_nn x))]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (∫ x, h ω x * lam ω x ∂ν)
            ≤ ∫ _, M * c₂ ∂ν := integral_mono (hpt_int ω hω_h hω_nn hω_c₂)
              (integrable_const _) fun x ↦ mul_le_mul (hω_h x) (hω_c₂ x) (hω_nn x) hM
          _ = M * c₂ * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      calc (∫⁻ ω, ‖∫ x, h ω x * lam ω x ∂ν‖ₑ ∂P)
          ≤ ∫⁻ _, ENNReal.ofReal (M * c₂ * ν.real Set.univ) ∂P := lintegral_mono_ae hae_le
        _ = ENNReal.ofReal (M * c₂ * ν.real Set.univ) * P Set.univ := lintegral_const _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _)
    have hrhs_lint :
        (∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P) < ∞ := by
      have hae_le : (fun ω ↦ ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν) ≤ᵐ[P]
          fun _ ↦ ENNReal.ofReal (M * c₂) * ν Set.univ := by
        filter_upwards [hh_bd, hlam_nn, hlam_bd] with ω hω_h hω_nn hω_c₂
        calc (∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν)
            ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) ∂ν := lintegral_mono fun x ↦ by
              dsimp only [H]
              rw [← ENNReal.ofReal_mul (hh_nn ω x)]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul (hω_h x) (hω_c₂ x) (hω_nn x) hM)
          _ = ENNReal.ofReal (M * c₂) * ν Set.univ := lintegral_const _
      calc (∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P)
          ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) * ν Set.univ ∂P := lintegral_mono_ae hae_le
        _ = ENNReal.ofReal (M * c₂) * ν Set.univ * P Set.univ := by
            rw [lintegral_const, mul_assoc]
        _ < ∞ := ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)) (measure_lt_top P _)
    have hlhs_lint : (∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P) < ∞ := hH_eq.symm ▸ hrhs_lint
    have hint_lhs : Integrable (fun ω ↦ ∫ x, h ω x ∂(N ω)) P := by
      have haesm : AEStronglyMeasurable (fun ω ↦ ∫ x, h ω x ∂(N ω)) P :=
        hh_meas.stronglyMeasurable.aestronglyMeasurable_integral_measure hN
          (hNfin.mono fun _ hω ↦ hω.ne)
      refine ⟨haesm, ?_⟩
      have hae_eq : (fun ω ↦ ‖∫ x, h ω x ∂(N ω)‖ₑ) =ᵐ[P] fun ω ↦ ∫⁻ x, H ω x ∂(N ω) := by
        filter_upwards [hae_int_N] with ω hω_int
        rw [← ofReal_norm, Real.norm_of_nonneg (integral_nonneg (hh_nn ω)),
          integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hh_nn ω))
            hω_int.aestronglyMeasurable,
          ENNReal.ofReal_toReal]
        exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hh_nn ω))).1
          hω_int.hasFiniteIntegral |>.ne
      rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae_eq]
      exact hlhs_lint
    have heq_bochner :
        (∫ ω, (∫ x, h ω x ∂(N ω)) ∂P) = ∫ ω, (∫ x, h ω x * lam ω x ∂ν) ∂P := by
      rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun ω ↦ integral_nonneg (hh_nn ω))
          hint_lhs.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae
          (by filter_upwards [hlam_nn] with ω hω; exact integral_nonneg fun x ↦
            mul_nonneg (hh_nn ω x) (hω x))
          hint_rhs.aestronglyMeasurable]
      have hlhs_congr :
          (fun ω ↦ ENNReal.ofReal (∫ x, h ω x ∂(N ω))) =ᵐ[P]
            fun ω ↦ ∫⁻ x, H ω x ∂(N ω) := by
        filter_upwards [hae_int_N] with ω hω_int
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hh_nn ω))
          hω_int.aestronglyMeasurable, ENNReal.ofReal_toReal]
        exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hh_nn ω))).1
          hω_int.hasFiniteIntegral |>.ne
      have hrhs_congr :
          (fun ω ↦ ENNReal.ofReal (∫ x, h ω x * lam ω x ∂ν)) =ᵐ[P]
            fun ω ↦ ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν := by
        filter_upwards [hh_bd, hlam_nn, hlam_bd] with ω hω_h hω_nn hω_c₂
        have hnn_prod : ∀ x, 0 ≤ h ω x * lam ω x := fun x ↦ mul_nonneg (hh_nn ω x) (hω_nn x)
        have haesm_prod : AEStronglyMeasurable (fun x ↦ h ω x * lam ω x) ν :=
          ((hh_meas.mul hlam_meas).comp
            (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn_prod) haesm_prod]
        have hmul_eq : (fun x ↦ ENNReal.ofReal (h ω x * lam ω x)) =
            fun x ↦ H ω x * ENNReal.ofReal (lam ω x) := by
          ext x; exact ENNReal.ofReal_mul (hh_nn ω x)
        rw [hmul_eq, ENNReal.ofReal_toReal]
        refine ne_of_lt ?_
        calc (∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν)
            ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) ∂ν := lintegral_mono fun x ↦ by
              dsimp only [H]
              rw [← ENNReal.ofReal_mul (hh_nn ω x)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul (hω_h x) (hω_c₂ x) (hω_nn x) hM)
          _ = ENNReal.ofReal (M * c₂) * ν Set.univ := lintegral_const _
          _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
      rw [lintegral_congr_ae hlhs_congr, lintegral_congr_ae hrhs_congr, hH_eq]
    exact ⟨hae_int_N, hint_lhs, hint_rhs, heq_bochner⟩
  let gPos : Ω → X → ℝ := fun ω x ↦ max (g ω x) 0
  let gNeg : Ω → X → ℝ := fun ω x ↦ max (-g ω x) 0
  have hgPos_meas : Measurable (Function.uncurry gPos) := hg_meas.max measurable_const
  have hgNeg_meas : Measurable (Function.uncurry gNeg) := hg_meas.neg.max measurable_const
  have hgPos_causal : IsCausalProcess timeOf N gPos := fun ω₁ ω₂ x hr ↦ by
    dsimp only [gPos]; rw [hg_causal ω₁ ω₂ x hr]
  have hgNeg_causal : IsCausalProcess timeOf N gNeg := fun ω₁ ω₂ x hr ↦ by
    dsimp only [gNeg]; rw [hg_causal ω₁ ω₂ x hr]
  have hgPos_bd : ∀ᵐ ω ∂P, ∀ x, gPos ω x ≤ M := by
    filter_upwards [hg_bd] with ω hω x
    exact max_le ((le_abs_self _).trans (hω x)) hM
  have hgNeg_bd : ∀ᵐ ω ∂P, ∀ x, gNeg ω x ≤ M := by
    filter_upwards [hg_bd] with ω hω x
    exact max_le ((neg_le_abs _).trans (hω x)) hM
  obtain ⟨hIntN_pos, hIntP_pos, hIntR_pos, hEq_pos⟩ :=
    hpart gPos hgPos_meas hgPos_causal (fun _ _ ↦ le_max_right _ _) hgPos_bd
  obtain ⟨hIntN_neg, hIntP_neg, hIntR_neg, hEq_neg⟩ :=
    hpart gNeg hgNeg_meas hgNeg_causal (fun _ _ ↦ le_max_right _ _) hgNeg_bd
  have hg_decomp : ∀ ω x, g ω x = gPos ω x - gNeg ω x := fun ω x ↦ by
    dsimp only [gPos, gNeg]
    rcases le_total 0 (g ω x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  have hprod_int_pos : ∀ ω, (∀ x, gPos ω x ≤ M) → (∀ x, 0 ≤ lam ω x) → (∀ x, lam ω x ≤ c₂) →
      Integrable (fun x ↦ gPos ω x * lam ω x) ν := by
    intro ω hp_bd h_nn h_c₂
    refine ⟨((hgPos_meas.mul hlam_meas).comp
      (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable, ?_⟩
    calc (∫⁻ x, ‖gPos ω x * lam ω x‖ₑ ∂ν)
        ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) ∂ν := lintegral_mono fun x ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (h_nn x))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul (hp_bd x) (h_c₂ x) (h_nn x) hM)
      _ = ENNReal.ofReal (M * c₂) * ν Set.univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
  have hprod_int_neg : ∀ ω, (∀ x, gNeg ω x ≤ M) → (∀ x, 0 ≤ lam ω x) → (∀ x, lam ω x ≤ c₂) →
      Integrable (fun x ↦ gNeg ω x * lam ω x) ν := by
    intro ω hn_bd h_nn h_c₂
    refine ⟨((hgNeg_meas.mul hlam_meas).comp
      (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable, ?_⟩
    calc (∫⁻ x, ‖gNeg ω x * lam ω x‖ₑ ∂ν)
        ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) ∂ν := lintegral_mono fun x ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (h_nn x))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul (hn_bd x) (h_c₂ x) (h_nn x) hM)
      _ = ENNReal.ofReal (M * c₂) * ν Set.univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
  have hae_int_g : ∀ᵐ ω ∂P, Integrable (g ω) (N ω) := by
    filter_upwards [hIntN_pos, hIntN_neg] with ω hp hn
    have hfun : g ω = fun x ↦ gPos ω x - gNeg ω x := funext (hg_decomp ω)
    rw [hfun]
    exact hp.sub hn
  have hIntP_g : Integrable (fun ω ↦ ∫ x, g ω x ∂(N ω)) P := by
    refine (hIntP_pos.sub hIntP_neg).congr ?_
    filter_upwards [hIntN_pos, hIntN_neg] with ω hp hn
    simp only [Pi.sub_apply]
    rw [← integral_sub hp hn]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hg_decomp ω x).symm)
  have hIntR_g : Integrable (fun ω ↦ ∫ x, g ω x * lam ω x ∂ν) P := by
    refine (hIntR_pos.sub hIntR_neg).congr ?_
    filter_upwards [hgPos_bd, hgNeg_bd, hlam_nn, hlam_bd] with ω hp_bd hn_bd h_nn h_c₂
    simp only [Pi.sub_apply]
    rw [← integral_sub (hprod_int_pos ω hp_bd h_nn h_c₂) (hprod_int_neg ω hn_bd h_nn h_c₂)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [hg_decomp ω x, sub_mul])
  have hEq_g : (∫ ω, (∫ x, g ω x ∂(N ω)) ∂P) = ∫ ω, (∫ x, g ω x * lam ω x ∂ν) ∂P := by
    have hlhs_split :
        (∫ ω, (∫ x, g ω x ∂(N ω)) ∂P) =
          (∫ ω, (∫ x, gPos ω x ∂(N ω)) ∂P) - ∫ ω, (∫ x, gNeg ω x ∂(N ω)) ∂P := by
      rw [← integral_sub hIntP_pos hIntP_neg]
      refine integral_congr_ae ?_
      filter_upwards [hIntN_pos, hIntN_neg] with ω hp hn
      rw [← integral_sub hp hn]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hg_decomp ω x)
    have hrhs_split :
        (∫ ω, (∫ x, g ω x * lam ω x ∂ν) ∂P) =
          (∫ ω, (∫ x, gPos ω x * lam ω x ∂ν) ∂P) -
            ∫ ω, (∫ x, gNeg ω x * lam ω x ∂ν) ∂P := by
      rw [← integral_sub hIntR_pos hIntR_neg]
      refine integral_congr_ae ?_
      filter_upwards [hgPos_bd, hgNeg_bd, hlam_nn, hlam_bd] with ω hp_bd hn_bd h_nn h_c₂
      rw [← integral_sub (hprod_int_pos ω hp_bd h_nn h_c₂) (hprod_int_neg ω hn_bd h_nn h_c₂)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [hg_decomp ω x, sub_mul])
    rw [hlhs_split, hrhs_split, hEq_pos, hEq_neg]
  exact ⟨hae_int_g, hIntP_g, hIntR_g, hEq_g⟩

/-- **Conditional intensity rate limit given causal history**: for a
point process `N` satisfying `HasCausalConditionalIntensity` on `ℝ × EuclideanSpace ℝ (Fin d)`
(`1 ≤ d`) and any positive-probability causal history event `E` determined by strict past events
before `t` on which `lam ω` equals `lamE` (measurable and continuous at `(t, s)`), the normalized
conditional expected count `(P.real E)⁻¹ * ∫ ω in E, (N ω).real ([t, t + Δt] × B(s, Δs)) ∂P`
divided by `Δt * volume (B(s, Δs))` converges to `lamE (t, s)` as `(Δt, Δs) → (0⁺, 0⁺)`. -/
theorem tendsto_conditionalIntensity_of_hasCausalConditionalIntensity {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : Ω → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {lamE : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Ω → Measure (ℝ × EuclideanSpace ℝ (Fin d))}
    {E : Set Ω} {t : ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hInt : HasCausalConditionalIntensity Prod.fst volume P N lam)
    (hE_meas : MeasurableSet E) (hPE_pos : 0 < P E)
    (hE_causal : ∀ ω₁ ω₂,
      (N ω₁).restrict {q | q.1 < t} = (N ω₂).restrict {q | q.1 < t} → (ω₁ ∈ E ↔ ω₂ ∈ E))
    (hlamE_eq : ∀ ω ∈ E, ∀ q, lam ω q = lamE q)
    (hnn : ∀ q, 0 ≤ lamE q) (hmeas : Measurable lamE) (hcont : ContinuousAt lamE (t, s)) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        ((∫ ω in E, (N ω).real (Set.Icc t (t + p.1) ×ˢ Metric.ball s p.2) ∂P) / P.real E) /
          (p.1 * (volume (Metric.ball s p.2)).toReal))
      (nhdsWithin (0, 0) (Set.Ioi 0 ×ˢ Set.Ioi 0))
      (𝓝 (lamE (t, s))) := by
  have hPE_real_pos : 0 < P.real E :=
    ENNReal.toReal_pos hPE_pos.ne' (measure_ne_top P E)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁_cont⟩ := Metric.continuousAt_iff.1 hcont 1 zero_lt_one
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 (tendsto_conditionalIntensity_ratio hd hmeas hcont) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ⟨Δt, Δs⟩ ⟨hΔt, hΔs⟩ hdist ↦ ?_⟩
  have hdist₁ : dist (Δt, Δs) (0, 0) < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist (Δt, Δs) (0, 0) < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_of_nonneg hΔt.le,
    Real.norm_of_nonneg hΔs.le] at hdist₁
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc t (t + Δt) ×ˢ Metric.ball s Δs
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_ball
  have hQ_vol_lt : volume Q < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hlam_bd : ∀ q ∈ Q, lamE q ≤ |lamE (t, s)| + 1 := by
    rintro ⟨τ, ν⟩ ⟨hτ, hν⟩
    have hq_dist : dist (τ, ν) (t, s) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
      exact max_lt ((sub_le_iff_le_add'.2 hτ.2).trans_lt ((le_max_left _ _).trans_lt hdist₁))
        (lt_trans (Metric.mem_ball.1 hν) ((le_max_right _ _).trans_lt hdist₁))
    have hd_lt : |lamE (τ, ν) - lamE (t, s)| < 1 := by
      simpa [Real.dist_eq] using hδ₁_cont hq_dist
    linarith [abs_lt.1 hd_lt, le_abs_self (lamE (t, s))]
  rw [hasCausalConditionalIntensity_iff] at hInt
  rcases hInt with ⟨hN_meas, _, _, _, hcomp⟩
  let H : Ω → ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun ω q ↦ (E ×ˢ Q).indicator 1 (ω, q)
  have hH_meas : Measurable (Function.uncurry H) :=
    measurable_const.indicator (hE_meas.prod hQ_meas)
  have hH_causal : IsCausalProcess Prod.fst N H := by
    intro ω₁ ω₂ q hrest
    by_cases hq : q ∈ Q
    · have hsub : {q' : ℝ × EuclideanSpace ℝ (Fin d) | q'.1 < t} ⊆ {q' | q'.1 < q.1} :=
        fun q' hq' ↦ lt_of_lt_of_le hq' hq.1.1
      have hrest_t : (N ω₁).restrict {q' | q'.1 < t} = (N ω₂).restrict {q' | q'.1 < t} := by
        rw [← Measure.restrict_restrict_of_subset hsub, hrest,
          Measure.restrict_restrict_of_subset hsub]
      have hE_iff := hE_causal ω₁ ω₂ hrest_t
      by_cases hω₁ : ω₁ ∈ E
      · have hω₂ : ω₂ ∈ E := hE_iff.1 hω₁
        simp [H, hω₁, hω₂, hq]
      · have hω₂ : ω₂ ∉ E := fun h ↦ hω₁ (hE_iff.2 h)
        simp [H, hω₁, hω₂, hq]
    · simp [H, hq]
  have hH_eq := hcomp H hH_meas hH_causal
  have hlhs_H : (∫⁻ ω, ∫⁻ q, H ω q ∂(N ω) ∂P) = ∫⁻ ω in E, N ω Q ∂P := by
    rw [← lintegral_indicator hE_meas]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · have h1 : H ω = Q.indicator (fun _ ↦ 1) := by
        ext q
        by_cases hq : q ∈ Q <;> simp [H, hω, hq]
      rw [h1, lintegral_indicator hQ_meas, setLIntegral_one, Set.indicator_of_mem hω]
    · have h0 : H ω = fun _ ↦ 0 := by ext q; simp [H, hω]
      rw [h0, lintegral_zero, Set.indicator_of_notMem hω]
  have hrhs_H :
      (∫⁻ ω, ∫⁻ q, H ω q * ENNReal.ofReal (lam ω q) ∂volume ∂P) =
        P E * ∫⁻ q in Q, ENNReal.ofReal (lamE q) := by
    have hinner : ∀ ω,
        (∫⁻ q, H ω q * ENNReal.ofReal (lam ω q)) =
          E.indicator (fun _ ↦ ∫⁻ q in Q, ENNReal.ofReal (lamE q)) ω := by
      intro ω
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, ← lintegral_indicator hQ_meas]
        refine lintegral_congr fun q ↦ ?_
        by_cases hq : q ∈ Q
        · simp [H, hω, hq, hlamE_eq ω hω q]
        · simp [H, hq]
      · rw [Set.indicator_of_notMem hω]
        have h0 : (fun q ↦ H ω q * ENNReal.ofReal (lam ω q)) = fun _ ↦ 0 := by
          ext q; simp [H, hω]
        rw [h0, lintegral_zero]
    simp_rw [hinner]
    rw [lintegral_indicator hE_meas, setLIntegral_const, mul_comm]
  have hQ_int_lt : (∫⁻ q in Q, ENNReal.ofReal (lamE q)) < ∞ := by
    calc (∫⁻ q in Q, ENNReal.ofReal (lamE q))
        ≤ ∫⁻ _ in Q, ENNReal.ofReal (|lamE (t, s)| + 1) :=
          setLIntegral_mono measurable_const fun q hq ↦
            ENNReal.ofReal_le_ofReal (hlam_bd q hq)
      _ = ENNReal.ofReal (|lamE (t, s)| + 1) * volume Q := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ_vol_lt
  have hE_NQ_lt : (∫⁻ ω in E, N ω Q ∂P) < ∞ := by
    rw [← hlhs_H, hH_eq, hrhs_H]
    exact ENNReal.mul_lt_top (measure_lt_top P E) hQ_int_lt
  have hae_fin : ∀ᵐ ω ∂(P.restrict E), N ω Q < ∞ :=
    ae_lt_top ((Measure.measurable_coe hQ_meas).comp hN_meas) hE_NQ_lt.ne
  have hmeas_real : Measurable (fun ω ↦ (N ω).real Q) :=
    ((Measure.measurable_coe hQ_meas).comp hN_meas).ennreal_toReal
  have hexp_E :
      (∫ ω in E, (N ω).real Q ∂P) / P.real E = ∫ q in Q, lamE q := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hmeas_real.aestronglyMeasurable.restrict]
    have hae_ofReal : (fun ω ↦ ENNReal.ofReal ((N ω).real Q)) =ᵐ[P.restrict E]
        fun ω ↦ N ω Q := by
      filter_upwards [hae_fin] with ω hω
      rw [measureReal_def, ENNReal.ofReal_toReal hω.ne]
    rw [lintegral_congr_ae hae_ofReal, ← hlhs_H, hH_eq, hrhs_H,
      ENNReal.toReal_mul, ← measureReal_def, mul_div_cancel_left₀ _ hPE_real_pos.ne',
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
        hmeas.aestronglyMeasurable.restrict]
  change dist (((∫ ω in E, (N ω).real Q ∂P) / P.real E) /
    (Δt * (volume (Metric.ball s Δs)).toReal)) (lamE (t, s)) < ε
  rw [hexp_E]
  exact hδ₂_lim ⟨hΔt, hΔs⟩ hdist₂

end Papers.arxiv_2504_06364
