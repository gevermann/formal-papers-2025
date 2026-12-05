module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MartingaleRepresentation
public import Papers.arxiv_2509_25472.FiltrationTransfer
public import Papers.arxiv_2509_25472.SliceVariational

import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Martingale Representation of Simple Dual Measures and Slice Decomposition

This module formalizes Lemma 2.1 (`\label{lem1}`, `\eqref{3}`–`\eqref{equality}`) of
`arxiv.tex` and links `dualObjective` at any `simpleDualMeasure`
to `dualSliceFunctional` and `optimalCertaintyEquivalent` under standard Lean axioms.

## Formalization notes

* `\eqref{5}` (conditional expectation second-moment identity): the source omits the outer
  expectation `E_Q[...]` on the LHS;
  `integral_sq_condExp_ouCenteredPrice_sub_simpleDualMeasure_eq` formalizes the corrected
  identity with `∫ ω, (Q[B_T - B_t | ℱ_t] ω)^2 ∂Q`, matching `\eqref{duality}` and
  `\eqref{equality}`.
-/

public section

noncomputable section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

/-! ### 1. Filtration Measurability and Simple Dual Rate Helpers -/

section FiltrationHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Strong `ℱ`-adaptedness of `ouRefBrownian μ S₀ W T`. -/
theorem stronglyAdapted_ouRefBrownian (μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (T : ℝ≥0) :
    StronglyAdapted ℱ (ouRefBrownian μ S₀ W T) := by
  rw [ouRefBrownian_def]
  have hadp : StronglyAdapted ℱ (-ouDrift μ S₀ W) := fun t ↦
    (stronglyMeasurable_const.sub (stronglyAdapted_ouStockPrice μ S₀ hW hWc t)).neg
  exact stronglyAdapted_girsanovDrift hW (hadp.isStronglyPredictable_of_continuous fun ω ↦
    (continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω))).neg) T

/-- Ambient strong measurability of `ouRefBrownian μ S₀ W T t`. -/
theorem stronglyMeasurable_ouRefBrownian (μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (T t : ℝ≥0) :
    StronglyMeasurable (ouRefBrownian μ S₀ W T t) :=
  (stronglyAdapted_ouRefBrownian μ S₀ hW hWc T t).mono (ℱ.le t)

/-- Strong `ℱ`-adaptedness of `simpleDualBrownian μ S₀ W T η` for any `IsSimpleDualRate`. -/
theorem stronglyAdapted_simpleDualBrownian (μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {T : ℝ≥0}
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) :
    StronglyAdapted ℱ (simpleDualBrownian μ S₀ W T η) := by
  rw [simpleDualBrownian_def]
  exact stronglyAdapted_girsanovDrift (stronglyAdapted_ouRefBrownian μ S₀ hW hWc T)
    hη.isStronglyPredictable T

/-- Ambient strong measurability of `simpleDualBrownian μ S₀ W T η t`. -/
theorem stronglyMeasurable_simpleDualBrownian (μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {T : ℝ≥0}
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) (t : ℝ≥0) :
    StronglyMeasurable (simpleDualBrownian μ S₀ W T η t) :=
  (stronglyAdapted_simpleDualBrownian μ S₀ hW hWc hη t).mono (ℱ.le t)

/-- Two-step null-augmented natural filtration transfer from `(ℱ, W, P)` to `(ℱ, W^Q, Q)`. -/
theorem filtration_le_nullAugment_simpleDualBrownian_of_natural {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T : ℝ≥0}
    (hW_meas : ∀ t, StronglyMeasurable (W t))
    (hnat : ∀ t ≤ T, ℱ t ≤ (Filtration.natural W hW_meas).nullAugment P t) {η : ℝ≥0 → Ω → ℝ}
    (hη : IsSimpleDualRate ℱ T η)
    (hWQ_meas : ∀ t, StronglyMeasurable (simpleDualBrownian μ S₀ W T η t)) :
    ∀ t ≤ T, ℱ t ≤ (Filtration.natural (simpleDualBrownian μ S₀ W T η) hWQ_meas).nullAugment
      (simpleDualMeasure hW hWc μ S₀ T η) t :=
  have hBhat := stronglyMeasurable_ouRefBrownian μ S₀
    (fun t ↦ (hW.adapted t).stronglyMeasurable) hWc T
  filtration_le_nullAugment_simpleDualBrownian hW hWc μ S₀ hBhat
    (filtration_le_nullAugment_ouRefBrownian hW hWc μ S₀ hW_meas hnat hBhat) hη hWQ_meas

/-- Everywhere sample-path continuity of `simpleDualBrownian μ S₀ W T η`. -/
theorem continuous_simpleDualBrownian_of_isSimpleDualRate {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T : ℝ≥0}
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) (ω : Ω) :
    Continuous fun t : ℝ≥0 ↦ simpleDualBrownian μ S₀ W T η t ω := by
  obtain ⟨K, _, hKb⟩ := hη.exists_abs_le
  exact continuous_simpleDualBrownian μ S₀ (fun s _ ω' ↦ hKb s ω')
    (fun _ ↦ ((hη.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (hWc ω)

/-- Any bounded left-adapted `simpleHolding τ n a` on `[0, T]` satisfies `IsSimpleDualRate`. -/
theorem isSimpleDualRate_simpleHolding {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {n : ℕ} {τ : ℕ → ℝ≥0}
    {a : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (hτ0 : τ 0 = 0) (hτ : MonotoneOn τ (Set.Iic n))
    (hτn : τ n ≤ T) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hKb : ∀ j < n, ∀ ω, |a j ω| ≤ K) : IsSimpleDualRate ℱ T (simpleHolding τ n a) :=
  (isSimpleDualRate_iff ℱ T (simpleHolding τ n a)).mpr
    ⟨n, τ, a, K, hK, hτ0, hτ, hτn, ha, hKb, rfl⟩

end FiltrationHelpers

/-! ### 2. Coefficient Extraction `\eqref{3}` and Kernel Integrability -/

section SimpleDualKernelDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma sum_indicator_Ioc_of_mem {τ : ℕ → ℝ≥0} {n j : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (hj : j < n) (c : ℕ → ℝ) {t : ℝ≥0}
    (ht : t ∈ Set.Ioc (τ j) (τ (j + 1))) :
    (∑ i ∈ Finset.range n, (Set.Ioc (τ i) (τ (i + 1))).indicator (fun _ ↦ c i) t) = c j := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) (fun i hi hij ↦
    Set.indicator_of_notMem (fun hit ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hit.2.trans (hτ (h.trans hj) hj.le h)).not_gt ht.1
      · exact (ht.2.trans (hτ (h.trans (Finset.mem_range.mp hi))
          (Finset.mem_range.mp hi).le h)).not_gt hit.1) _), Set.indicator_of_mem ht]

private lemma sum_indicator_Ioc_of_notMem {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (c : ℕ → ℝ) {t : ℝ≥0} (ht : t ∉ Set.Ioc (τ 0) (τ n)) :
    (∑ i ∈ Finset.range n, (Set.Ioc (τ i) (τ (i + 1))).indicator (fun _ ↦ c i) t) = 0 :=
  Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (fun hit ↦ ht
    (Set.Ioc_subset_Ioc (hτ (Nat.zero_le n) (Finset.mem_range.mp hi).le (Nat.zero_le i))
      (hτ (Finset.mem_range.mp hi) Set.self_mem_Iic (Finset.mem_range.mp hi)) hit)) _

/-- Deterministic mean component $a_t = \mathbb{E}_Q[\eta_t]$ of `simpleHolding τ n a`. -/
def simpleDualMean (Q : Measure Ω) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (t : ℝ≥0) : ℝ :=
  ∑ j ∈ Finset.range n, (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ ∫ ω, a j ω ∂Q) t

/-- Function-level unfolding lemma for `simpleDualMean`. -/
theorem simpleDualMean_def (Q : Measure Ω) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) :
    simpleDualMean Q τ n a = fun t ↦ ∑ j ∈ Finset.range n,
      (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ ∫ ω, a j ω ∂Q) t := by rfl

/-- Pointwise evaluation rule for `simpleDualMean`. -/
@[simp, grind =]
theorem simpleDualMean_apply (Q : Measure Ω) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (t : ℝ≥0) :
    simpleDualMean Q τ n a t = ∑ j ∈ Finset.range n,
      (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ ∫ ω, a j ω ∂Q) t := by rfl

/-- On `(τ j, τ (j + 1)]`, `simpleDualMean Q τ n a t` equals `∫ ω, a j ω ∂Q`. -/
theorem simpleDualMean_of_mem_Ioc (Q : Measure Ω) {τ : ℕ → ℝ≥0} {n j : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (hj : j < n) (a : ℕ → Ω → ℝ) {t : ℝ≥0}
    (ht : t ∈ Set.Ioc (τ j) (τ (j + 1))) : simpleDualMean Q τ n a t = ∫ ω, a j ω ∂Q :=
  sum_indicator_Ioc_of_mem hτ hj _ ht

/-- Outside `(τ 0, τ n]`, `simpleDualMean Q τ n a t` vanishes. -/
theorem simpleDualMean_of_notMem_Ioc (Q : Measure Ω) {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (a : ℕ → Ω → ℝ) {t : ℝ≥0} (ht : t ∉ Set.Ioc (τ 0) (τ n)) :
    simpleDualMean Q τ n a t = 0 := sum_indicator_Ioc_of_notMem hτ _ ht

/-- Martingale-representation kernel $l_{t, s}(\omega)$ of `simpleHolding τ n a`. -/
def simpleDualKernel {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} {W_Q : ℝ≥0 → Ω → ℝ}
    (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ)
    (t s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n,
    (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ hWQ.martingaleReprIntegrand (τ j) (a j) s ω) t

/-- Function-level unfolding lemma for `simpleDualKernel`. -/
theorem simpleDualKernel_def {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} {W_Q : ℝ≥0 → Ω → ℝ}
    (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) :
    simpleDualKernel hWQ τ n a = fun t s ω ↦ ∑ j ∈ Finset.range n,
      (Set.Ioc (τ j) (τ (j + 1))).indicator
        (fun _ ↦ hWQ.martingaleReprIntegrand (τ j) (a j) s ω) t := by rfl

/-- Pointwise evaluation rule for `simpleDualKernel`. -/
@[simp, grind =]
theorem simpleDualKernel_apply {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} {W_Q : ℝ≥0 → Ω → ℝ}
    (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ)
    (t s : ℝ≥0) (ω : Ω) :
    simpleDualKernel hWQ τ n a t s ω = ∑ j ∈ Finset.range n,
      (Set.Ioc (τ j) (τ (j + 1))).indicator
        (fun _ ↦ hWQ.martingaleReprIntegrand (τ j) (a j) s ω) t := by rfl

/-- On `(τ j, τ (j + 1)]`, `simpleDualKernel` equals `hWQ.martingaleReprIntegrand (τ j) (a j)`. -/
theorem simpleDualKernel_of_mem_Ioc {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} {W_Q : ℝ≥0 → Ω → ℝ}
    (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q) {τ : ℕ → ℝ≥0} {n j : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (hj : j < n) (a : ℕ → Ω → ℝ) {t : ℝ≥0}
    (ht : t ∈ Set.Ioc (τ j) (τ (j + 1))) (s : ℝ≥0) (ω : Ω) :
    simpleDualKernel hWQ τ n a t s ω = hWQ.martingaleReprIntegrand (τ j) (a j) s ω :=
  sum_indicator_Ioc_of_mem hτ hj _ ht

/-- Outside `(τ 0, τ n]`, `simpleDualKernel hWQ τ n a t s ω` vanishes. -/
theorem simpleDualKernel_of_notMem_Ioc {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    {W_Q : ℝ≥0 → Ω → ℝ} (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q) {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (a : ℕ → Ω → ℝ) {t : ℝ≥0} (ht : t ∉ Set.Ioc (τ 0) (τ n))
    (s : ℝ≥0) (ω : Ω) : simpleDualKernel hWQ τ n a t s ω = 0 :=
  sum_indicator_Ioc_of_notMem hτ _ ht

/-- Whenever `t ≤ s`, `simpleDualKernel hWQ τ n a t s ω` vanishes identically. -/
theorem simpleDualKernel_eq_zero_of_le {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    {W_Q : ℝ≥0 → Ω → ℝ} (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q) (τ : ℕ → ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) {t s : ℝ≥0} (hts : t ≤ s) (ω : Ω) :
    simpleDualKernel hWQ τ n a t s ω = 0 := by
  rw [simpleDualKernel_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hm : t ∈ Set.Ioc (τ j) (τ (j + 1))
  · rw [Set.indicator_of_mem hm,
      hWQ.martingaleReprIntegrand_eq_zero_of_gt (τ j) (a j) (hm.1.trans_le hts) ω]
  · exact Set.indicator_of_notMem hm _

private lemma brownianIntegrable_sum_const_mul {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {H : ℕ → ℝ≥0 → Ω → ℝ} (c : ℕ → ℝ) (n : ℕ)
    (hH : ∀ j < n, BrownianIntegrable ℱ Q (H j)) :
    BrownianIntegrable ℱ Q (fun s ω ↦ ∑ j ∈ Finset.range n, c j * H j s ω) := by
  induction n with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty] using
      (brownianIntegrable_const_iff (P := Q)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  | succ k ih => simpa only [Finset.sum_range_succ] using
      (ih fun j hj ↦ hH j (Nat.lt_succ_of_lt hj)).add ((hH k (Nat.lt_succ_self k)).const_mul _)

/-- For every fixed `t : ℝ≥0`, `simpleDualKernel hWQ τ n a t` is `BrownianIntegrable ℱ Q`. -/
theorem brownianIntegrable_simpleDualKernel {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    {W_Q : ℝ≥0 → Ω → ℝ} (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q) (τ : ℕ → ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) (t : ℝ≥0) : BrownianIntegrable ℱ Q (simpleDualKernel hWQ τ n a t) := by
  have : IsProbabilityMeasure Q := (hWQ.hasLaw_eval 0).isProbabilityMeasure
  rw [show simpleDualKernel hWQ τ n a t = fun s ω ↦ ∑ j ∈ Finset.range n,
      (if t ∈ Set.Ioc (τ j) (τ (j + 1)) then (1 : ℝ) else 0) *
        hWQ.martingaleReprIntegrand (τ j) (a j) s ω by
    ext s ω; rw [simpleDualKernel_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hm : t ∈ Set.Ioc (τ j) (τ (j + 1)) <;> simp [hm]]
  exact brownianIntegrable_sum_const_mul _ n fun j _ ↦
    hWQ.brownianIntegrable_martingaleReprIntegrand (τ j) (a j)

private lemma itoIntegral_martingaleReprIntegrand_eq {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    {W_Q : ℝ≥0 → Ω → ℝ} (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q)
    (hcWQ : ∀ᵐ ω ∂Q, Continuous fun t : ℝ≥0 ↦ W_Q t ω) (s : ℝ≥0) (f : Ω → ℝ) {t : ℝ≥0}
    (hst : s ≤ t) :
    hWQ.itoIntegral (hWQ.martingaleReprIntegrand s f) t =ᵐ[Q]
      hWQ.itoIntegral (hWQ.martingaleReprIntegrand s f) s := by
  have hstop := (hWQ.itoIntegral_indicator_Iic_indist hcWQ
    (hWQ.brownianIntegrable_martingaleReprIntegrand s f) s).ae_eq_eval t
  rwa [show (fun u ω ↦ if u ≤ s then hWQ.martingaleReprIntegrand s f u ω else 0) =
      hWQ.martingaleReprIntegrand s f from by
    ext u ω; split_ifs with hu
    · rfl
    · exact (hWQ.martingaleReprIntegrand_eq_zero_of_gt s f (lt_of_not_ge hu) ω).symm,
    min_eq_right hst] at hstop

/-- **Martingale representation `\eqref{3}`**: `η_t = a_t + ∫_0^t l_{t, s} dW^Q_s` a.s. -/
theorem simpleHolding_ae_eq_simpleDualMean_add_itoIntegral {ℱ : Filtration ℝ≥0 mΩ}
    {Q : Measure Ω} {W_Q : ℝ≥0 → Ω → ℝ} (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q)
    (hcWQ : ∀ᵐ ω ∂Q, Continuous fun t : ℝ≥0 ↦ W_Q t ω)
    (hWQ_meas : ∀ t, StronglyMeasurable (W_Q t)) {T : ℝ≥0}
    (hnat_Q : ∀ t ≤ T, ℱ t ≤ (Filtration.natural W_Q hWQ_meas).nullAugment Q t)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n)) (hτn : τ n ≤ T)
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (ha2 : ∀ j < n, MemLp (a j) 2 Q)
    (t : ℝ≥0) :
    simpleHolding τ n a t =ᵐ[Q] fun ω ↦
      simpleDualMean Q τ n a t + hWQ.itoIntegral (simpleDualKernel hWQ τ n a t) t ω := by
  by_cases hex : ∃ j < n, t ∈ Set.Ioc (τ j) (τ (j + 1))
  · obtain ⟨j, hj, htj⟩ := hex
    have hker : simpleDualKernel hWQ τ n a t = hWQ.martingaleReprIntegrand (τ j) (a j) := by
      ext s ω; exact simpleDualKernel_of_mem_Ioc hWQ hτ hj a htj s ω
    filter_upwards [hWQ.martingaleReprIntegrand_ae_eq hcWQ hWQ_meas
        (hnat_Q (τ j) ((hτ hj.le Set.self_mem_Iic hj.le).trans hτn)) (ha j hj) (ha2 j hj),
      itoIntegral_martingaleReprIntegrand_eq hWQ hcWQ (τ j) (a j) htj.1.le] with ω hω hs
    rw [simpleHolding_of_mem_Ioc hτ hj htj ω, simpleDualMean_of_mem_Ioc Q hτ hj a htj, hker, hω,
      hs]
  · push Not at hex
    have h0 (f : ℕ → ℝ) := Finset.sum_eq_zero fun j hj ↦
      Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) (fun _ ↦ f j)
    have hker0 : simpleDualKernel hWQ τ n a t = 0 := by
      ext s ω; rw [simpleDualKernel_apply]; exact h0 _
    filter_upwards [(hWQ.itoIntegral_zero_indist hcWQ).ae_eq_eval t] with ω hω
    rw [show simpleHolding τ n a t ω = 0 by rw [simpleHolding_def]; exact h0 _,
      show simpleDualMean Q τ n a t = 0 by rw [simpleDualMean_apply]; exact h0 _,
      hker0, zero_add, hω]; rfl

end SimpleDualKernelDefs

/-! ### 3. Step-Function Integral Calculus and Product Fubini Helpers -/

section StepAndFubiniHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private def overlapLen (a b c d : ℝ≥0) : ℝ := ((min b d - max a c : ℝ≥0) : ℝ)
private lemma overlapLen_nonneg (a b c d : ℝ≥0) : 0 ≤ overlapLen a b c d := NNReal.coe_nonneg _
private lemma overlapLen_le_right (a b c d : ℝ≥0) : overlapLen a b c d ≤ b :=
  NNReal.coe_le_coe.mpr (tsub_le_self.trans (min_le_left b d))

private lemma continuous_overlapLen (b c d : ℝ≥0) (left : Bool) :
    Continuous fun a : ℝ≥0 ↦ if left then overlapLen a b c d else overlapLen b a c d := by
  cases left
  · exact NNReal.continuous_coe.comp ((continuous_id.min continuous_const).sub continuous_const)
  · exact NNReal.continuous_coe.comp (continuous_const.sub (continuous_id.max continuous_const))

private lemma setIntegral_Ioc_sum_indicator {τ : ℕ → ℝ≥0} {n : ℕ} (c : ℕ → ℝ) (a b : ℝ≥0) :
    (∫ u in Ioc a b, (∑ j ∈ Finset.range n,
      (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ c j) u) ∂nnvolume) =
      ∑ j ∈ Finset.range n, overlapLen a b (τ j) (τ (j + 1)) * c j := by
  rw [integral_finsetSum _ fun j _ ↦ (integrableOn_const
    (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top) :
    IntegrableOn (fun _ : ℝ≥0 ↦ c j) (Ioc a b) nnvolume).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc, setIntegral_const,
    smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal]; rfl

private lemma sq_sum_indicator_Ioc {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n))
    (c : ℕ → ℝ) (u : ℝ≥0) :
    (∑ j ∈ Finset.range n, (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ c j) u) ^ 2 =
      ∑ j ∈ Finset.range n, (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ (c j) ^ 2) u := by
  by_cases hex : ∃ j < n, u ∈ Set.Ioc (τ j) (τ (j + 1))
  · obtain ⟨j, hj, huj⟩ := hex
    rw [sum_indicator_Ioc_of_mem hτ hj c huj, sum_indicator_Ioc_of_mem hτ hj _ huj]
  · push Not at hex
    have h0 (f : ℕ → ℝ) := Finset.sum_eq_zero fun j hj ↦
      Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) (fun _ ↦ f j)
    rw [h0 c, h0 _, zero_pow two_ne_zero]

private lemma integral_timeMeasure_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ≥0) (f : ℝ≥0 → E) :
    ∫ s, f s ∂(timeMeasure T) = ∫ s in Ioc 0 T, f s ∂nnvolume := by
  rw [timeMeasure_def, ← nnvolume_def]

private lemma prod_timeMeasure_compl_Ioc_null {Q : Measure Ω} [SFinite Q] (T : ℝ≥0) :
    ((timeMeasure T).prod Q) ((Ioc 0 T)ᶜ ×ˢ Set.univ) = 0 := by
  rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
    compl_inter_self, measure_empty, zero_mul]

private lemma prod3_lt_swap {Q : Measure Ω} [IsProbabilityMeasure Q] (T : ℝ≥0)
    {F : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hF_int : Integrable (fun q : ℝ≥0 × ℝ≥0 × Ω ↦ F q.1 q.2.1 q.2.2)
      ((timeMeasure T).prod ((timeMeasure T).prod Q))) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ∫ t in Ioc p.1 T, F t p.1 p.2 ∂nnvolume)
      ((timeMeasure T).prod Q) ∧
    IntegrableOn (fun t ↦ ∫ p, (if p.1 ≤ t then F t p.1 p.2 else 0) ∂((timeMeasure T).prod Q))
      (Ioc 0 T) nnvolume ∧
    (∫ t in Ioc 0 T, ∫ p, (if p.1 ≤ t then F t p.1 p.2 else 0) ∂((timeMeasure T).prod Q)
        ∂nnvolume) =
      ∫ s in Ioc 0 T, ∫ ω, (∫ t in Ioc s T, F t s ω ∂nnvolume) ∂Q ∂nnvolume := by
  let S_lt : Set (ℝ≥0 × ℝ≥0 × Ω) := {q | q.2.1 < q.1}
  have hG_int := hF_int.indicator (measurableSet_lt (measurable_fst.comp measurable_snd)
    measurable_fst : MeasurableSet S_lt)
  have hset {s : ℝ≥0} (hs : s ∈ Ioc 0 T) (ω : Ω) :
      (∫ t in Ioc 0 T, S_lt.indicator (fun q ↦ F q.1 q.2.1 q.2.2) (t, (s, ω)) ∂nnvolume) =
        ∫ t in Ioc s T, F t s ω ∂nnvolume := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ show S_lt.indicator
        (fun q ↦ F q.1 q.2.1 q.2.2) (t, (s, ω)) = (Set.Ioc s T).indicator (F · s ω) t by
          by_cases hst : s < t
          · simp [S_lt, hst, ht.2]
          · simp [S_lt, hst],
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc_left hs.1.le)]
  have haep (t : ℝ≥0) : (fun p : ℝ≥0 × Ω ↦ S_lt.indicator (fun q ↦ F q.1 q.2.1 q.2.2) (t, p))
      =ᵐ[(timeMeasure T).prod Q] fun p ↦ if p.1 ≤ t then F t p.1 p.2 else 0 := by
    have htm : (timeMeasure T) {t} = 0 := by
      rw [timeMeasure_def, ← nnvolume_def, Measure.restrict_apply (measurableSet_singleton t)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton t)
    filter_upwards [compl_mem_ae_iff.mpr (by rw [Measure.prod_prod, htm, zero_mul] :
      ((timeMeasure T).prod Q) ({t} ×ˢ Set.univ) = 0)] with p hp
    have hne : p.1 ≠ t := by simpa using hp
    by_cases hlt : p.1 < t
    · rw [Set.indicator_of_mem (show (t, p) ∈ S_lt from hlt),
        ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    · rw [Set.indicator_of_notMem (show (t, p) ∉ S_lt from hlt),
        ite_eq_right_iff.mpr fun h ↦ absurd h fun hle ↦ hlt (lt_of_le_of_ne hle hne)]
  have hL : (∫ t in Ioc 0 T, ∫ p, (if p.1 ≤ t then F t p.1 p.2 else 0) ∂((timeMeasure T).prod Q)
        ∂nnvolume) =
      ∫ q, S_lt.indicator (fun q ↦ F q.1 q.2.1 q.2.2) q
        ∂((timeMeasure T).prod ((timeMeasure T).prod Q)) := by
    rw [integral_prod _ hG_int, integral_timeMeasure_eq_setIntegral]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ integral_congr_ae (haep t).symm
  refine ⟨hG_int.integral_prod_right.congr ?_, by
      rw [IntegrableOn, nnvolume_def, ← timeMeasure_def]
      exact hG_int.integral_prod_left.congr (.of_forall fun t ↦ integral_congr_ae (haep t)), ?_⟩
  · filter_upwards [compl_mem_ae_iff.mpr (prod_timeMeasure_compl_Ioc_null T)] with ⟨s, ω⟩ hp
    dsimp only; rw [integral_timeMeasure_eq_setIntegral]; exact hset (by simpa using hp) ω
  · rw [hL, integral_prod_symm _ hG_int, integral_prod _ hG_int.integral_prod_right,
      integral_timeMeasure_eq_setIntegral]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ integral_congr_ae (.of_forall fun ω ↦
      by dsimp only; rw [integral_timeMeasure_eq_setIntegral]; exact hset hs ω)

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le {a b : ℝ≥0} (hab : a ≤ b)
    (f : ℝ≥0 → ℝ) :
    (∫ u in Ioc a b, f u ∂nnvolume) = ∫ x in (a : ℝ)..(b : ℝ), f x.toNNReal := by
  have hmap : (nnvolume.restrict (Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (a : ℝ) (b : ℝ)) := by
    rw [show Set.Ioc a b = ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) from by
        ext u; simp [Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe],
      ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun (u : ℝ) (hu : u ∈ Set.Ioc (a : ℝ) (b : ℝ)) ↦
        Set.mem_Ici.mpr (a.coe_nonneg.trans hu.1.le)]
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  by_cases hint : IntegrableOn (fun x : ℝ ↦ f x.toNNReal) (Ioc (a : ℝ) (b : ℝ)) volume
  · rw [← hmap, integral_map NNReal.continuous_coe.measurable.aemeasurable
      (hmap ▸ hint.aestronglyMeasurable)]
    exact integral_congr_ae (.of_forall fun u ↦ by simp [Real.toNNReal_coe])
  · have hnot : ¬ IntegrableOn f (Ioc a b) nnvolume := fun h ↦ hint (by
      rw [IntegrableOn, ← hmap]
      exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr
        (by rwa [show (fun x : ℝ ↦ f x.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ) = f by
          ext u; simp [Real.toNNReal_coe]]))
    rw [integral_undef hnot, integral_undef hint]

end StepAndFubiniHelpers

/-! ### 4. Second-Moment and Conditional Identities `\eqref{4}`–`\eqref{7}` -/

section MomentIdentities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma memLp_timeMeasure_of_bi {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (Function.uncurry H) 2 ((timeMeasure t).prod P) := by
  simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hH.memLp t

private lemma memLp_of_sm_abs_le {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q]
    {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K : ℝ} {n j : ℕ}
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i)) (hKb : ∀ i < n, ∀ ω, |a i ω| ≤ K)
    (hj : j < n) : MemLp (a j) 2 Q :=
  MemLp.of_bound ((ha j hj).mono (ℱ.le _)).aestronglyMeasurable K
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hKb j hj ω)

private lemma simpleDual_bm_props {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    (μ S₀ : ℝ) {T : ℝ≥0} {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hτ0 : τ 0 = 0) (hτ : MonotoneOn τ (Set.Iic n)) (hτn : τ n ≤ T)
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (hKb : ∀ j < n, ∀ ω, |a j ω| ≤ K) :
    IsProbabilityMeasure (simpleDualMeasure hW hWc μ S₀ T (simpleHolding τ n a)) ∧
      (∀ᵐ ω ∂(simpleDualMeasure hW hWc μ S₀ T (simpleHolding τ n a)),
        Continuous fun t : ℝ≥0 ↦ simpleDualBrownian μ S₀ W T (simpleHolding τ n a) t ω) :=
  have hη := isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb
  ⟨(isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T hη).1,
   .of_forall (continuous_simpleDualBrownian_of_isSimpleDualRate hWc μ S₀ hη)⟩

private lemma integral_timeMeasure_prod_eq_indicator {Q : Measure Ω} [IsProbabilityMeasure Q]
    {T t : ℝ≥0} (ht : t ≤ T) (F : ℝ≥0 → Ω → ℝ) :
    (∫ p, F p.1 p.2 ∂((timeMeasure t).prod Q)) =
      ∫ p, (if p.1 ≤ t then F p.1 p.2 else 0) ∂((timeMeasure T).prod Q) := by
  conv_lhs =>
    rw [show timeMeasure t = (timeMeasure T).restrict (Set.Iic t) by
        rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic,
          show Set.Iic t ∩ Set.Ioc 0 T = Set.Ioc 0 t by
            ext s; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht⟩⟩],
      ← Measure.restrict_univ (μ := Q), Measure.prod_restrict,
      ← integral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
  exact integral_congr_ae (.of_forall fun ⟨s, ω⟩ ↦ by by_cases hs : s ≤ t <;> simp [hs])

private lemma condExp_range_sum_const_mul {Q : Measure Ω}
    {m : MeasurableSpace Ω} (c : ℕ → ℝ) (f : ℕ → Ω → ℝ) (n : ℕ)
    (hf : ∀ j < n, Integrable (f j) Q) :
    Q[fun ω ↦ ∑ j ∈ Finset.range n, c j * f j ω | m] =ᵐ[Q]
      fun ω ↦ ∑ j ∈ Finset.range n, c j * Q[f j | m] ω := by
  induction n with
  | zero =>
    rw [show (fun ω ↦ ∑ j ∈ Finset.range 0, c j * f j ω) = (0 : Ω → ℝ) by ext; simp]
    simp only [Finset.range_zero, Finset.sum_empty]
    filter_upwards [EventuallyEq.of_eq (condExp_zero (μ := Q) (m := m) (E := ℝ))] with ω hω
    simpa only [Pi.zero_apply] using hω
  | succ k ih =>
    have hsum : Integrable (fun ω ↦ ∑ j ∈ Finset.range k, c j * f j ω) Q :=
      integrable_finsetSum _ fun j hj ↦
        (hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).const_mul (c j)
    have hsmul : Q[fun ω ↦ c k * f k ω | m] =ᵐ[Q] fun ω ↦ c k * Q[f k | m] ω :=
      condExp_smul (c k) (f k) m
    rw [show (fun ω ↦ ∑ j ∈ Finset.range (k + 1), c j * f j ω) =
        (fun ω ↦ ∑ j ∈ Finset.range k, c j * f j ω) + (fun ω ↦ c k * f k ω) by
      ext ω; simp [Finset.sum_range_succ]]
    filter_upwards [condExp_add hsum ((hf k (Nat.lt_succ_self k)).const_mul (c k)) m, hsmul,
      ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)] with ω ha hm hs
    simp only [Finset.sum_range_succ, Pi.add_apply] at ha hs ⊢; rw [ha, hm, hs]

private lemma integrable_ouCenteredPrice_sub_sq_prod {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T : ℝ≥0} {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hQR : Q ≪ refMeasure hW μ S₀ T)
    (hkl : klDiv Q (refMeasure hW μ S₀ T) ≠ ∞) :
    Integrable (fun p : ℝ≥0 × Ω ↦ (ouCenteredPrice μ S₀ W p.1 p.2 - (μ - S₀)) ^ 2)
      ((timeMeasure T).prod Q) := by
  have hB_sm : StronglyMeasurable (Function.uncurry (ouCenteredPrice μ S₀ W)) :=
    ((stronglyAdapted_ouCenteredPrice μ S₀ (fun s ↦ (hW.adapted s).stronglyMeasurable)
      hWc).isStronglyPredictable_of_continuous
      fun ω ↦ continuous_ouCenteredPrice μ S₀ (hWc ω)).mono ℱ.predictable_le_prod
  refine (((integrable_pathSupSq_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl).comp_snd
      (timeMeasure T)).const_mul 2 |>.add (integrable_const (2 * (μ - S₀) ^ 2))).mono'
    ((hB_sm.sub stronglyMeasurable_const).pow 2).aestronglyMeasurable ?_
  filter_upwards [compl_mem_ae_iff.mpr (prod_timeMeasure_compl_Ioc_null T)] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
  have hsq := sq_le_pathSupSq (by simpa using hp : p.1 ∈ Ioc 0 T).2
    (continuous_ouCenteredPrice μ S₀ (hWc p.2))
  nlinarith [sq_nonneg (ouCenteredPrice μ S₀ W p.1 p.2 + (μ - S₀))]

section WQHelpers

variable {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω} {W_Q : ℝ≥0 → Ω → ℝ}
  (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q)

private lemma setIntegral_Ioc_simpleDualKernel (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ)
    (a₀ b₀ s : ℝ≥0) (ω : Ω) :
    (∫ u in Ioc a₀ b₀, simpleDualKernel hWQ τ n a u s ω ∂nnvolume) =
      ∑ j ∈ Finset.range n,
        overlapLen a₀ b₀ (τ j) (τ (j + 1)) * hWQ.martingaleReprIntegrand (τ j) (a j) s ω := by
  simp_rw [simpleDualKernel_apply]; exact setIntegral_Ioc_sum_indicator _ a₀ b₀

private lemma setIntegral_simpleDualKernel_Ioc_zero_eq (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ)
    (t s : ℝ≥0) (ω : Ω) :
    (∫ u in Ioc 0 t, simpleDualKernel hWQ τ n a u s ω ∂nnvolume) =
      ∫ u in Ioc s t, simpleDualKernel hWQ τ n a u s ω ∂nnvolume := by
  simp_rw [setIntegral_Ioc_simpleDualKernel hWQ]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases le_or_gt s (τ j) with hsj | hjs
  · dsimp only [overlapLen]; rw [max_eq_right (zero_le : (0 : ℝ≥0) ≤ τ j), max_eq_right hsj]
  · simp [hWQ.martingaleReprIntegrand_eq_zero_of_gt (τ j) (a j) hjs ω]

private lemma itoIntegral_sum_const_mul_ae_eq
    (hcWQ : ∀ᵐ ω ∂Q, Continuous fun t : ℝ≥0 ↦ W_Q t ω) {H : ℕ → ℝ≥0 → Ω → ℝ} (c : ℕ → ℝ)
    (n : ℕ) (hH : ∀ j < n, BrownianIntegrable ℱ Q (H j)) (t : ℝ≥0) :
    hWQ.itoIntegral (fun s ω ↦ ∑ j ∈ Finset.range n, c j * H j s ω) t =ᵐ[Q]
      fun ω ↦ ∑ j ∈ Finset.range n, c j * hWQ.itoIntegral (H j) t ω := by
  have : IsProbabilityMeasure Q := (hWQ.hasLaw_eval 0).isProbabilityMeasure
  induction n with
  | zero =>
    rw [show (fun s ω ↦ ∑ j ∈ Finset.range 0, c j * H j s ω) = (0 : ℝ≥0 → Ω → ℝ) by ext; simp]
    simp only [Finset.range_zero, Finset.sum_empty]
    filter_upwards [(hWQ.itoIntegral_zero_indist hcWQ).ae_eq_eval t] with ω hω
    simpa only [Pi.zero_apply] using hω
  | succ k ih =>
    have hbi_s := brownianIntegrable_sum_const_mul c k fun j hj ↦ hH j (Nat.lt_succ_of_lt hj)
    have hbi_k := hH k (Nat.lt_succ_self k)
    rw [show (fun s ω ↦ ∑ j ∈ Finset.range (k + 1), c j * H j s ω) =
        (fun s ω ↦ ∑ j ∈ Finset.range k, c j * H j s ω) + (fun s ω ↦ c k * H k s ω) by
      ext s ω; simp [Finset.sum_range_succ]]
    filter_upwards [(hWQ.itoIntegral_add_indist hcWQ hbi_s (hbi_k.const_mul (c k))).ae_eq_eval t,
      (hWQ.itoIntegral_const_mul_indist hcWQ hbi_k (c k)).ae_eq_eval t,
      ih fun j hj ↦ hH j (Nat.lt_succ_of_lt hj)] with ω ha hm hs
    simp only [Pi.add_apply, Finset.sum_range_succ] at ha hs ⊢; rw [ha, hs, hm]

private lemma integral_sq_const_add_itoIntegral
    (hcWQ : ∀ᵐ ω ∂Q, Continuous fun t : ℝ≥0 ↦ W_Q t ω) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ Q H) (c : ℝ) (t : ℝ≥0) :
    (∫ ω, (c + hWQ.itoIntegral H t ω) ^ 2 ∂Q) =
      c ^ 2 + ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod Q) := by
  have : IsProbabilityMeasure Q := (hWQ.hasLaw_eval 0).isProbabilityMeasure
  have hI := hWQ.memLp_itoIntegral hcWQ hH t
  have h1 : Integrable (fun ω ↦ c ^ 2 + 2 * c * hWQ.itoIntegral H t ω) Q :=
    (integrable_const _).add ((hI.integrable one_le_two).const_mul _)
  rw [show (fun ω ↦ (c + hWQ.itoIntegral H t ω) ^ 2) =
      fun ω ↦ (c ^ 2 + 2 * c * hWQ.itoIntegral H t ω) + (hWQ.itoIntegral H t ω) ^ 2 by
        ext ω; ring,
    integral_add h1 hI.integrable_sq,
    integral_add (integrable_const _) ((hI.integrable one_le_two).const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    hWQ.integral_itoIntegral_eq_zero hcWQ hH t, mul_zero, add_zero,
    hWQ.integral_sq_itoIntegral hcWQ hH t]

private lemma integrable_sq_lCoeff_prod (T : ℝ≥0) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (j : ℕ) :
    Integrable (fun p : ℝ≥0 × Ω ↦ (hWQ.martingaleReprIntegrand (τ j) (a j) p.1 p.2) ^ 2)
      ((timeMeasure T).prod Q) :=
  (memLp_timeMeasure_of_bi (hWQ.brownianIntegrable_martingaleReprIntegrand (τ j) (a j))
    T).integrable_sq

private lemma integrable_sq_const_add_sum_lCoeff_prod3 (T : ℝ≥0) (τ : ℕ → ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) (d M : ℝ) (c : ℝ≥0 → ℕ → ℝ)
    (hc_meas : ∀ j < n, Measurable fun t : ℝ≥0 ↦ c t j)
    (hc_bnd : ∀ t ∈ Ioc 0 T, ∀ j < n, |c t j| ≤ M) :
    Integrable (fun q : ℝ≥0 × ℝ≥0 × Ω ↦
        (d + ∑ j ∈ Finset.range n,
          c q.1 j * hWQ.martingaleReprIntegrand (τ j) (a j) q.2.1 q.2.2) ^ 2)
      ((timeMeasure T).prod ((timeMeasure T).prod Q)) := by
  have : IsProbabilityMeasure Q := (hWQ.hasLaw_eval 0).isProbabilityMeasure
  let lC (j : ℕ) := hWQ.martingaleReprIntegrand (τ j) (a j)
  have hdom : Integrable (fun q : ℝ≥0 × ℝ≥0 × Ω ↦
      2 * d ^ 2 + 2 * (n : ℝ) * M ^ 2 * ∑ j ∈ Finset.range n, (lC j q.2.1 q.2.2) ^ 2)
      ((timeMeasure T).prod ((timeMeasure T).prod Q)) :=
    (integrable_const _).add ((integrable_finsetSum (Finset.range n) fun j _ ↦
      (integrable_sq_lCoeff_prod hWQ T τ a j).comp_snd (timeMeasure T)).const_mul _)
  have hsm : StronglyMeasurable (fun q : ℝ≥0 × ℝ≥0 × Ω ↦
      (d + ∑ j ∈ Finset.range n, c q.1 j * lC j q.2.1 q.2.2) ^ 2) :=
    (stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      ((hc_meas j (Finset.mem_range.mp hj)).comp measurable_fst).stronglyMeasurable.mul
      (((hWQ.brownianIntegrable_martingaleReprIntegrand (τ j) (a j)).isStronglyPredictable.mono
        ℱ.predictable_le_prod).comp_measurable measurable_snd))).pow 2
  refine hdom.mono' hsm.aestronglyMeasurable ?_
  filter_upwards [compl_mem_ae_iff.mpr (prod_timeMeasure_compl_Ioc_null T)] with q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  let s := ∑ j ∈ Finset.range n, c q.1 j * lC j q.2.1 q.2.2
  have hcs : s ^ 2 ≤ (n : ℝ) * ∑ j ∈ Finset.range n, (c q.1 j * lC j q.2.1 q.2.2) ^ 2 := by
    simpa [s, mul_comm (n : ℝ)] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun j ↦ c q.1 j * lC j q.2.1 q.2.2) (fun _ ↦ (1 : ℝ))
  have hterm : ∑ j ∈ Finset.range n, (c q.1 j * lC j q.2.1 q.2.2) ^ 2 ≤
      M ^ 2 * ∑ j ∈ Finset.range n, (lC j q.2.1 q.2.2) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_pow, ← sq_abs (c q.1 j)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (hc_bnd q.1 (by simpa using hq) j (Finset.mem_range.mp hj)) 2) (sq_nonneg _)
  change (d + s) ^ 2 ≤
    2 * d ^ 2 + 2 * (n : ℝ) * M ^ 2 * ∑ j ∈ Finset.range n, (lC j q.2.1 q.2.2) ^ 2
  nlinarith [sq_nonneg (d - s), mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg n)]

private lemma integrable_sq_lCoeff_ae (T : ℝ≥0) (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) :
    ∀ᵐ s ∂(timeMeasure T), ∀ j < n,
      Integrable (fun ω ↦ (hWQ.martingaleReprIntegrand (τ j) (a j) s ω) ^ 2) Q := by
  have : IsProbabilityMeasure Q := (hWQ.hasLaw_eval 0).isProbabilityMeasure
  rw [ae_all_iff]; intro j
  by_cases hj : j < n
  · exact ((integrable_prod_iff (integrable_sq_lCoeff_prod hWQ T τ a j).aestronglyMeasurable).mp
      (integrable_sq_lCoeff_prod hWQ T τ a j)).1.mono fun _ hs _ ↦ hs
  · exact .of_forall fun _ h ↦ absurd h hj

private lemma integral_sq_simpleDualKernel_Ioc_eq (T : ℝ≥0) {n : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : MonotoneOn τ (Set.Iic n)) (a : ℕ → Ω → ℝ) (s : ℝ≥0)
    (hs_int : ∀ j < n, Integrable (fun ω ↦ (hWQ.martingaleReprIntegrand (τ j) (a j) s ω) ^ 2) Q) :
    (∫ t in Ioc s T, ∫ ω, (simpleDualKernel hWQ τ n a t s ω) ^ 2 ∂Q ∂nnvolume) =
      ∑ j ∈ Finset.range n, overlapLen s T (τ j) (τ (j + 1)) *
        ∫ ω, (hWQ.martingaleReprIntegrand (τ j) (a j) s ω) ^ 2 ∂Q ∧
    (∫ ω, (∫ t in Ioc s T, (simpleDualKernel hWQ τ n a t s ω) ^ 2 ∂nnvolume) ∂Q) =
      ∑ j ∈ Finset.range n, overlapLen s T (τ j) (τ (j + 1)) *
        ∫ ω, (hWQ.martingaleReprIntegrand (τ j) (a j) s ω) ^ 2 ∂Q := by
  have hpt (t : ℝ≥0) (ω : Ω) : (simpleDualKernel hWQ τ n a t s ω) ^ 2 = ∑ j ∈ Finset.range n,
      (Set.Ioc (τ j) (τ (j + 1))).indicator
        (fun _ ↦ (hWQ.martingaleReprIntegrand (τ j) (a j) s ω) ^ 2) t := by
    rw [simpleDualKernel_apply]
    exact sq_sum_indicator_Ioc hτ (fun j ↦ hWQ.martingaleReprIntegrand (τ j) (a j) s ω) t
  refine ⟨?_, ?_⟩
  · simp_rw [show ∀ t : ℝ≥0, (∫ ω, (simpleDualKernel hWQ τ n a t s ω) ^ 2 ∂Q) =
        ∑ j ∈ Finset.range n, (Set.Ioc (τ j) (τ (j + 1))).indicator
          (fun _ ↦ ∫ ω, (hWQ.martingaleReprIntegrand (τ j) (a j) s ω) ^ 2 ∂Q) t from
      fun t ↦ by
        simp_rw [hpt t]
        rw [integral_finsetSum _ fun j hj ↦ by
          by_cases ht : t ∈ Set.Ioc (τ j) (τ (j + 1))
          · simpa [ht] using hs_int j (Finset.mem_range.mp hj)
          · simp [ht]]
        exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases ht : t ∈ Set.Ioc (τ j) (τ (j + 1)) <;> simp [ht],
      setIntegral_Ioc_sum_indicator]
  · simp_rw [show ∀ ω, (∫ t in Ioc s T, (simpleDualKernel hWQ τ n a t s ω) ^ 2 ∂nnvolume) =
        ∑ j ∈ Finset.range n, overlapLen s T (τ j) (τ (j + 1)) *
          (hWQ.martingaleReprIntegrand (τ j) (a j) s ω) ^ 2 from fun ω ↦ by
      simp_rw [hpt]; exact setIntegral_Ioc_sum_indicator _ s T]
    rw [integral_finsetSum _ fun j hj ↦ (hs_int j (Finset.mem_range.mp hj)).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

private lemma integrable_prod3_sq_setIntegral_Ioc_left (T : ℝ≥0) (τ : ℕ → ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) :
    Integrable (fun q : ℝ≥0 × ℝ≥0 × Ω ↦
        (∫ u in Ioc q.1 T, simpleDualKernel hWQ τ n a u q.2.1 q.2.2 ∂nnvolume) ^ 2)
      ((timeMeasure T).prod ((timeMeasure T).prod Q)) := by
  simp_rw [setIntegral_Ioc_simpleDualKernel hWQ]
  rw [show (fun q : ℝ≥0 × ℝ≥0 × Ω ↦ (∑ j ∈ Finset.range n, overlapLen q.1 T (τ j) (τ (j + 1)) *
        hWQ.martingaleReprIntegrand (τ j) (a j) q.2.1 q.2.2) ^ 2) =
      fun q ↦ ((0 : ℝ) + ∑ j ∈ Finset.range n, overlapLen q.1 T (τ j) (τ (j + 1)) *
        hWQ.martingaleReprIntegrand (τ j) (a j) q.2.1 q.2.2) ^ 2 by ext; rw [zero_add]]
  exact integrable_sq_const_add_sum_lCoeff_prod3 hWQ T τ n a 0 (T : ℝ)
    (fun t j ↦ overlapLen t T (τ j) (τ (j + 1)))
    (fun j _ ↦ (continuous_overlapLen T (τ j) (τ (j + 1)) true).measurable)
    fun _ _ _ _ ↦ by
      rw [abs_of_nonneg (overlapLen_nonneg _ _ _ _)]; exact overlapLen_le_right _ _ _ _

private lemma integrable_prod3_sq_one_add_setIntegral_Ioc (T : ℝ≥0) (τ : ℕ → ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) :
    Integrable (fun q : ℝ≥0 × ℝ≥0 × Ω ↦
        (1 + ∫ u in Ioc q.2.1 q.1, simpleDualKernel hWQ τ n a u q.2.1 q.2.2 ∂nnvolume) ^ 2)
      ((timeMeasure T).prod ((timeMeasure T).prod Q)) := by
  simp_rw [← setIntegral_simpleDualKernel_Ioc_zero_eq hWQ, setIntegral_Ioc_simpleDualKernel hWQ]
  exact integrable_sq_const_add_sum_lCoeff_prod3 hWQ T τ n a 1 (T : ℝ)
    (fun t j ↦ overlapLen 0 t (τ j) (τ (j + 1)))
    (fun j _ ↦ (continuous_overlapLen 0 (τ j) (τ (j + 1)) false).measurable)
    fun t ht _ _ ↦ by
      rw [abs_of_nonneg (overlapLen_nonneg _ _ _ _)]
      exact (overlapLen_le_right 0 t _ _).trans ht.2

end WQHelpers

/-- Square-integrability of `simpleDualKernel` on `(timeMeasure T).prod ((timeMeasure T).prod Q)`.
-/
theorem simpleDualKernel_sq_integrable {ℱ : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
    {W_Q : ℝ≥0 → Ω → ℝ} (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q) (T : ℝ≥0) (τ : ℕ → ℝ≥0)
    (n : ℕ) (a : ℕ → Ω → ℝ) :
    Integrable (fun q : ℝ≥0 × ℝ≥0 × Ω ↦ (simpleDualKernel hWQ τ n a q.1 q.2.1 q.2.2) ^ 2)
      ((timeMeasure T).prod ((timeMeasure T).prod Q)) := by
  rw [show (fun q : ℝ≥0 × ℝ≥0 × Ω ↦ (simpleDualKernel hWQ τ n a q.1 q.2.1 q.2.2) ^ 2) =
      fun q ↦ ((0 : ℝ) + ∑ j ∈ Finset.range n,
        ((Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ (1 : ℝ)) q.1) *
          hWQ.martingaleReprIntegrand (τ j) (a j) q.2.1 q.2.2) ^ 2 by
    ext q; rw [zero_add, simpleDualKernel_apply]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ ↦ by
      by_cases hq : q.1 ∈ Set.Ioc (τ j) (τ (j + 1)) <;> simp [hq])]
  exact integrable_sq_const_add_sum_lCoeff_prod3 hWQ T τ n a 0 1
    (fun t j ↦ (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ (1 : ℝ)) t)
    (fun j _ ↦ measurable_const.indicator measurableSet_Ioc)
    fun t _ j _ ↦ by by_cases ht : t ∈ Set.Ioc (τ j) (τ (j + 1)) <;> simp [ht]

/-- On `(a₀, b₀]`, `s, ω ↦ ∫ u in Ioc a₀ b₀, simpleDualKernel hWQ τ n a u s ω ∂nnvolume` is
`BrownianIntegrable ℱ Q`. -/
theorem brownianIntegrable_setIntegral_simpleDualKernel {ℱ : Filtration ℝ≥0 mΩ}
    {Q : Measure Ω} {W_Q : ℝ≥0 → Ω → ℝ} (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q)
    (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (a₀ b₀ : ℝ≥0) :
    BrownianIntegrable ℱ Q
      (fun s ω ↦ ∫ u in Ioc a₀ b₀, simpleDualKernel hWQ τ n a u s ω ∂nnvolume) := by
  have : IsProbabilityMeasure Q := (hWQ.hasLaw_eval 0).isProbabilityMeasure
  simp_rw [setIntegral_Ioc_simpleDualKernel hWQ]
  exact brownianIntegrable_sum_const_mul (fun j ↦ overlapLen a₀ b₀ (τ j) (τ (j + 1))) n
    fun j _ ↦ hWQ.brownianIntegrable_martingaleReprIntegrand (τ j) (a j)

section SimpleDualIdentities

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
  (μ S₀ : ℝ) {T : ℝ≥0} (hW_meas : ∀ t, StronglyMeasurable (W t))
  (hnat : ∀ t ≤ T, ℱ t ≤ (Filtration.natural W hW_meas).nullAugment P t) {n : ℕ}
  {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (hτ0 : τ 0 = 0)
  (hτ : MonotoneOn τ (Set.Iic n)) (hτn : τ n ≤ T)
  (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (hKb : ∀ j < n, ∀ ω, |a j ω| ≤ K)
include hW hWc μ S₀ T hW_meas hnat hK hτ0 hτ hτn ha hKb

private lemma simpleDual_repr_a_j {j : ℕ} (hj : j < n) :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
      (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
    let lC := hWQ_bm.martingaleReprIntegrand (τ j) (a j)
    (a j =ᵐ[Q] fun ω ↦ (∫ ω', a j ω' ∂Q) + hWQ_bm.itoIntegral lC (τ j) ω) ∧
      (∀ t : ℝ≥0, Q[a j | ℱ t] =ᵐ[Q] fun ω ↦ (∫ ω', a j ω' ∂Q) + hWQ_bm.itoIntegral lC t ω) ∧
      (∀ t : ℝ≥0, τ j ≤ t → a j =ᵐ[Q]
        fun ω ↦ (∫ ω', a j ω' ∂Q) + hWQ_bm.itoIntegral lC t ω) := by
  intro η Q hWQ_bm lC
  have hη := isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb
  obtain ⟨_, hcWQ⟩ := simpleDual_bm_props hW hWc μ S₀ hK hτ0 hτ hτn ha hKb
  have hWQ_meas := stronglyMeasurable_simpleDualBrownian μ S₀
    (fun s ↦ (hW.adapted s).stronglyMeasurable) hWc hη
  have hnat_Q := filtration_le_nullAugment_simpleDualBrownian_of_natural hW hWc μ S₀ hW_meas hnat
    hη hWQ_meas
  have ha2 : MemLp (a j) 2 Q := memLp_of_sm_abs_le ha hKb hj
  have hτj_le : τ j ≤ T := (hτ hj.le Set.self_mem_Iic hj.le).trans hτn
  have hrepr := hWQ_bm.martingaleReprIntegrand_ae_eq hcWQ hWQ_meas (hnat_Q (τ j) hτj_le)
    (ha j hj) ha2
  have hge (t : ℝ≥0) (hle : τ j ≤ t) :
      a j =ᵐ[Q] fun ω ↦ (∫ ω', a j ω' ∂Q) + hWQ_bm.itoIntegral lC t ω := by
    filter_upwards [hrepr, itoIntegral_martingaleReprIntegrand_eq hWQ_bm hcWQ (τ j) (a j) hle]
      with ω hω hs; rw [hω, hs]
  refine ⟨hrepr, fun t ↦ ?_, hge⟩
  rcases le_or_gt t (τ j) with htj | hjt
  · exact hWQ_bm.martingaleReprIntegrand_condExp_ae_eq hcWQ hWQ_meas (hnat_Q (τ j) hτj_le)
      (ha j hj) ha2 htj
  · have hce := condExp_of_stronglyMeasurable (ℱ.le t)
      ((ha j hj).mono (ℱ.mono hjt.le)) (ha2.integrable one_le_two) (μ := Q)
    filter_upwards [hge t hjt.le] with ω hω; rw [hce, hω]

/-- **Equation `\eqref{4}`**: expected quadratic variation of `η` under `Q`. -/
theorem integral_itoQuadVar_simpleHolding_eq :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
      (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
    let a_det := simpleDualMean Q τ n a; let l := simpleDualKernel hWQ_bm τ n a
    (∫ ω, itoQuadVar η T ω ∂Q) = (∫ t in Ioc 0 T, (a_det t) ^ 2 ∂nnvolume) +
      ∫ s in Ioc 0 T, ∫ t in Ioc s T, ∫ ω, (l t s ω) ^ 2 ∂Q ∂nnvolume ∂nnvolume := by
  intro η Q hWQ_bm a_det l
  obtain ⟨_, hcWQ⟩ := simpleDual_bm_props hW hWc μ S₀ hK hτ0 hτ hτn ha hKb
  let lC (j : ℕ) := hWQ_bm.martingaleReprIntegrand (τ j) (a j)
  let len (j : ℕ) : ℝ := overlapLen 0 T (τ j) (τ (j + 1))
  have hqv_eq (ω : Ω) : itoQuadVar η T ω = ∑ j ∈ Finset.range n, len j * (a j ω) ^ 2 := by
    rw [itoQuadVar_apply]; simp_rw [η, simpleHolding_def, sq_sum_indicator_Ioc hτ]
    exact setIntegral_Ioc_sum_indicator _ 0 T
  have hL_sq_eq (j : ℕ) (hj : j < n) : (∫ p, (lC j p.1 p.2) ^ 2 ∂((timeMeasure (τ j)).prod Q)) =
      ∫ s in Ioc 0 T, (∫ ω, (lC j s ω) ^ 2 ∂Q) ∂nnvolume := by
    rw [integral_timeMeasure_prod_eq_indicator ((hτ hj.le Set.self_mem_Iic hj.le).trans hτn)
        (fun s ω ↦ (lC j s ω) ^ 2),
      show (∫ p, (if p.1 ≤ τ j then (lC j p.1 p.2) ^ 2 else 0) ∂((timeMeasure T).prod Q)) =
          ∫ p, (lC j p.1 p.2) ^ 2 ∂((timeMeasure T).prod Q) from
        integral_congr_ae (.of_forall fun ⟨s, ω⟩ ↦ by
          dsimp only; by_cases hs : s ≤ τ j
          · simp [hs]
          · rw [ite_eq_right hs]
            simp [lC, hWQ_bm.martingaleReprIntegrand_eq_zero_of_gt (τ j) (a j)
              (lt_of_not_ge hs) ω]),
      integral_prod _ (integrable_sq_lCoeff_prod hWQ_bm T τ a j),
      integral_timeMeasure_eq_setIntegral]
  have hLHS : (∫ ω, itoQuadVar η T ω ∂Q) = (∑ j ∈ Finset.range n, len j * (∫ ω, a j ω ∂Q) ^ 2) +
      ∑ j ∈ Finset.range n, len j * ∫ s in Ioc 0 T, (∫ ω, (lC j s ω) ^ 2 ∂Q) ∂nnvolume := by
    simp_rw [hqv_eq]
    rw [integral_finsetSum _ fun j hj ↦
        (memLp_of_sm_abs_le ha hKb (Finset.mem_range.mp hj)).integrable_sq.const_mul _,
      Finset.sum_congr rfl fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj
        rw [integral_const_mul, hWQ_bm.integral_sq_eq_sq_integral_add_of_repr hcWQ
          (hWQ_bm.brownianIntegrable_martingaleReprIntegrand (τ j) (a j))
          (simpleDual_repr_a_j hW hWc μ S₀ hW_meas hnat hK hτ0 hτ hτn ha hKb hj').1,
          hL_sq_eq j hj', mul_add],
      Finset.sum_add_distrib]
  have hRHS1 : (∫ t in Ioc 0 T, (a_det t) ^ 2 ∂nnvolume) =
      ∑ j ∈ Finset.range n, len j * (∫ ω, a j ω ∂Q) ^ 2 := by
    dsimp only [a_det]; simp_rw [simpleDualMean_apply, sq_sum_indicator_Ioc hτ]
    exact setIntegral_Ioc_sum_indicator _ 0 T
  have hRHS2 : (∫ s in Ioc 0 T, ∫ t in Ioc s T, ∫ ω, (l t s ω) ^ 2 ∂Q ∂nnvolume ∂nnvolume) =
      ∑ j ∈ Finset.range n, len j * ∫ s in Ioc 0 T, (∫ ω, (lC j s ω) ^ 2 ∂Q) ∂nnvolume := by
    rw [show (∫ s in Ioc 0 T, ∫ t in Ioc s T, ∫ ω, (l t s ω) ^ 2 ∂Q ∂nnvolume ∂nnvolume) =
        ∫ s in Ioc 0 T, (∑ j ∈ Finset.range n, len j * ∫ ω, (lC j s ω) ^ 2 ∂Q) ∂nnvolume from by
      rw [← integral_timeMeasure_eq_setIntegral, ← integral_timeMeasure_eq_setIntegral]
      refine integral_congr_ae ((integrable_sq_lCoeff_ae hWQ_bm T τ n a).mono fun s hs_int ↦ ?_)
      dsimp only [l]; rw [(integral_sq_simpleDualKernel_Ioc_eq hWQ_bm T hτ a s hs_int).1]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj' := Finset.mem_range.mp hj
      by_cases hsj : s ≤ τ j
      · dsimp only [len, overlapLen]
        rw [min_eq_right ((hτ hj' Set.self_mem_Iic hj').trans hτn), max_eq_right hsj,
          max_eq_right (zero_le : (0 : ℝ≥0) ≤ τ j)]
      · simp [lC, hWQ_bm.martingaleReprIntegrand_eq_zero_of_gt (τ j) (a j) (lt_of_not_ge hsj)],
      integral_finsetSum _ fun j _ ↦ by
        rw [nnvolume_def, ← timeMeasure_def]
        exact (integrable_sq_lCoeff_prod hWQ_bm T τ a j).integral_prod_left.const_mul (len j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hLHS, hRHS1, hRHS2]

/-- Conditional expectation of `∫_{Ioc t T} η_u du` given `ℱ t`. -/
theorem condExp_setIntegral_simpleHolding_ae_eq (t : ℝ≥0) :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
      (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
    let a_det := simpleDualMean Q τ n a; let l := simpleDualKernel hWQ_bm τ n a
    Q[fun ω ↦ ∫ u in Ioc t T, η u ω ∂nnvolume | ℱ t] =ᵐ[Q]
      fun ω ↦ (∫ u in Ioc t T, a_det u ∂nnvolume) +
        hWQ_bm.itoIntegral (fun s ω ↦ ∫ u in Ioc t T, l u s ω ∂nnvolume) t ω := by
  intro η Q hWQ_bm a_det l
  obtain ⟨_, hcWQ⟩ := simpleDual_bm_props hW hWc μ S₀ hK hτ0 hτ hτn ha hKb
  have hce_j : ∀ᵐ ω ∂Q, ∀ j < n, Q[a j | ℱ t] ω = (∫ ω', a j ω' ∂Q) +
      hWQ_bm.itoIntegral (hWQ_bm.martingaleReprIntegrand (τ j) (a j)) t ω := by
    rw [ae_all_iff]; intro j
    by_cases hj : j < n
    · exact ((simpleDual_repr_a_j hW hWc μ S₀ hW_meas hnat hK hτ0 hτ hτn ha hKb hj).2.1 t).mono
        fun ω hω _ ↦ hω
    · exact .of_forall fun _ h ↦ absurd h hj
  dsimp only [η, a_det, l]
  simp_rw [simpleHolding_def, simpleDualMean_apply, setIntegral_Ioc_sum_indicator,
    setIntegral_Ioc_simpleDualKernel hWQ_bm]
  filter_upwards [condExp_range_sum_const_mul (Q := Q) (m := ℱ t)
      (fun j ↦ overlapLen t T (τ j) (τ (j + 1))) a n
      fun j hj ↦ (memLp_of_sm_abs_le ha hKb hj).integrable one_le_two,
    hce_j,
    itoIntegral_sum_const_mul_ae_eq hWQ_bm hcWQ (fun j ↦ overlapLen t T (τ j) (τ (j + 1))) n
      (fun j _ ↦ hWQ_bm.brownianIntegrable_martingaleReprIntegrand (τ j) (a j)) t]
    with ω h1 h2 h3
  rw [h1, h3, Finset.sum_congr rfl fun j hj ↦ by rw [h2 j (Finset.mem_range.mp hj)]]
  simp_rw [mul_add, Finset.sum_add_distrib]

omit hW_meas hnat in
private lemma ouCenteredPrice_ae_eq_simpleDualBrownian_add {t : ℝ≥0} (ht : t ≤ T) :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    ouCenteredPrice μ S₀ W t =ᵐ[Q]
      fun ω ↦ simpleDualBrownian μ S₀ W T η t ω + ∫ u in Ioc 0 t, η u ω ∂nnvolume := by
  intro η Q
  have hη := isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb
  obtain ⟨_, _, _, hQP, _, _, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T hη
  filter_upwards [hQP.ae_eq (ouRefBrownian_ae_eq_ouCenteredPrice_of_le hW hWc μ S₀ ht).1]
    with ω hω
  rw [← hω, simpleDualBrownian_apply, girsanovDrift_apply, min_eq_left ht]; ring

/-- Conditional expectation representation of `B_T - B_t` given `ℱ_t` for `t ≤ T`. -/
theorem condExp_ouCenteredPrice_sub_simpleDualMeasure_ae_eq {t : ℝ≥0} (ht : t ≤ T) :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
      (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
    let a_det := simpleDualMean Q τ n a; let l := simpleDualKernel hWQ_bm τ n a
    Q[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω' | ℱ t] =ᵐ[Q]
      fun ω ↦ (∫ u in Ioc t T, a_det u ∂nnvolume) +
        hWQ_bm.itoIntegral (fun s ω ↦ ∫ u in Ioc t T, l u s ω ∂nnvolume) t ω := by
  intro η Q hWQ_bm a_det l
  obtain ⟨_, _⟩ := simpleDual_bm_props hW hWc μ S₀ hK hτ0 hτ hτn ha hKb
  let W_Q := simpleDualBrownian μ S₀ W T η
  have hdiff_ae : (fun ω ↦ ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W t ω) =ᵐ[Q]
      (W_Q T - W_Q t) + fun ω ↦ ∫ u in Ioc t T, η u ω ∂nnvolume := by
    filter_upwards
      [ouCenteredPrice_ae_eq_simpleDualBrownian_add hW hWc μ S₀ hK hτ0 hτ hτn ha hKb le_rfl,
       ouCenteredPrice_ae_eq_simpleDualBrownian_add hW hWc μ S₀ hK hτ0 hτ hτn ha hKb ht]
      with ω hTω htω
    have hint : IntegrableOn (fun s ↦ η s ω) (Ioc 0 T) nnvolume := by
      simp_rw [η, simpleHolding_def]
      exact integrable_finsetSum _ fun j _ ↦ (integrableOn_const
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top) :
        IntegrableOn (fun _ : ℝ≥0 ↦ a j ω) (Ioc 0 T) nnvolume).indicator measurableSet_Ioc
    have hsplit : (∫ u in Ioc 0 T, η u ω ∂nnvolume) =
        (∫ u in Ioc 0 t, η u ω ∂nnvolume) + ∫ u in Ioc t T, η u ω ∂nnvolume := by
      rw [← Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ t) ht]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right ht))
        (hint.mono_set (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)))
    rw [Pi.add_apply, Pi.sub_apply, hTω, htω, hsplit]; ring
  have hI_int : Integrable (fun ω ↦ ∫ u in Ioc t T, η u ω ∂nnvolume) Q := by
    simp_rw [η, simpleHolding_def, setIntegral_Ioc_sum_indicator]
    exact integrable_finsetSum _ fun j hj ↦
      ((memLp_of_sm_abs_le ha hKb (Finset.mem_range.mp hj)).integrable one_le_two).const_mul _
  filter_upwards [(condExp_congr_ae hdiff_ae).trans
      (condExp_add ((hWQ_bm.integrable_eval T).sub (hWQ_bm.integrable_eval t)) hI_int (ℱ t)),
    hWQ_bm.condExp_sub ht, condExp_setIntegral_simpleHolding_ae_eq hW hWc μ S₀ hW_meas hnat hK
      hτ0 hτ hτn ha hKb t] with ω hc hz hηω
  rw [hc, Pi.add_apply, hz, zero_add, hηω]

/-- **Equation `\eqref{5}`** (conditional second-moment form with outer expectation
$\mathbb{E}_Q[\cdot]$). -/
theorem integral_sq_condExp_ouCenteredPrice_sub_simpleDualMeasure_eq :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
      (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
    let a_det := simpleDualMean Q τ n a; let l := simpleDualKernel hWQ_bm τ n a
    (∫ t in Ioc 0 T,
        ∫ ω, (Q[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2
          ∂Q ∂nnvolume) =
      (∫ t in Ioc 0 T, (∫ u in Ioc t T, a_det u ∂nnvolume) ^ 2 ∂nnvolume) +
        ∫ s in Ioc 0 T, ∫ ω,
          (∫ t in Ioc s T, (∫ u in Ioc t T, l u s ω ∂nnvolume) ^ 2 ∂nnvolume) ∂Q ∂nnvolume := by
  intro η Q hWQ_bm a_det l
  obtain ⟨_, hcWQ⟩ := simpleDual_bm_props hW hWc μ S₀ hK hτ0 hτ hτn ha hKb
  let F : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun t s ω ↦ (∫ u in Ioc t T, l u s ω ∂nnvolume) ^ 2
  obtain ⟨_, hint2, hswap⟩ := prod3_lt_swap T (Q := Q) (F := F)
    (integrable_prod3_sq_setIntegral_Ioc_left hWQ_bm T τ n a)
  have hint1 : IntegrableOn (fun t ↦ (∫ u in Ioc t T, a_det u ∂nnvolume) ^ 2)
      (Ioc 0 T) nnvolume := by
    simp_rw [a_det, simpleDualMean_apply, setIntegral_Ioc_sum_indicator]
    exact integrableOn_Ioc_of_continuous ((continuous_finsetSum _ fun j _ ↦
      (continuous_overlapLen T (τ j) (τ (j + 1)) true).mul continuous_const).pow 2) T
  rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [integral_congr_ae ((condExp_ouCenteredPrice_sub_simpleDualMeasure_ae_eq hW hWc μ S₀
          hW_meas hnat hK hτ0 hτ hτn ha hKb ht.2).mono fun ω hω ↦ congrArg (· ^ 2) hω),
        integral_sq_const_add_itoIntegral hWQ_bm hcWQ
          (brownianIntegrable_setIntegral_simpleDualKernel hWQ_bm τ n a t T) _ t,
        integral_timeMeasure_prod_eq_indicator ht.2 (fun s ω ↦ F t s ω)],
    integral_add hint1 hint2, hswap]

private lemma ouCenteredPrice_ae_eq_setIntegral_add_itoIntegral {t : ℝ≥0} (ht : t ≤ T) :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
      (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
    let a_det := simpleDualMean Q τ n a; let l := simpleDualKernel hWQ_bm τ n a
    BrownianIntegrable ℱ Q (fun s ω ↦ (1 : ℝ) + ∫ u in Ioc 0 t, l u s ω ∂nnvolume) ∧
    ouCenteredPrice μ S₀ W t =ᵐ[Q]
      fun ω ↦ (∫ r in Ioc 0 t, a_det r ∂nnvolume) +
        hWQ_bm.itoIntegral (fun s ω ↦ (1 : ℝ) + ∫ u in Ioc 0 t, l u s ω ∂nnvolume) t ω := by
  intro η Q hWQ_bm a_det l
  obtain ⟨_, hcWQ⟩ := simpleDual_bm_props hW hWc μ S₀ hK hτ0 hτ hτn ha hKb
  have h1_bi : BrownianIntegrable ℱ Q (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := Q)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hL_bi := brownianIntegrable_setIntegral_simpleDualKernel hWQ_bm τ n a 0 t
  refine ⟨h1_bi.add hL_bi, ?_⟩
  have hterm_ae : ∀ᵐ ω ∂Q, ∀ j < n, overlapLen 0 t (τ j) (τ (j + 1)) * a j ω =
      overlapLen 0 t (τ j) (τ (j + 1)) * ((∫ ω', a j ω' ∂Q) +
        hWQ_bm.itoIntegral (hWQ_bm.martingaleReprIntegrand (τ j) (a j)) t ω) := by
    rw [ae_all_iff]; intro j
    by_cases hj : j < n
    · by_cases hτj : τ j ≤ t
      · exact ((simpleDual_repr_a_j hW hWc μ S₀ hW_meas hnat hK hτ0 hτ hτn ha hKb hj).2.2 t
          hτj).mono fun ω hω _ ↦ by rw [hω]
      · have h0 : overlapLen 0 t (τ j) (τ (j + 1)) = 0 := by
          dsimp only [overlapLen]
          rw [tsub_eq_zero_of_le ((min_le_left t _).trans ((le_of_not_ge hτj).trans
            (le_max_right 0 _))), NNReal.coe_zero]
        exact .of_forall fun ω _ ↦ by rw [h0, zero_mul, zero_mul]
    · exact .of_forall fun _ h ↦ absurd h hj
  filter_upwards
    [ouCenteredPrice_ae_eq_simpleDualBrownian_add hW hWc μ S₀ hK hτ0 hτ hτn ha hKb ht,
     (hWQ_bm.itoIntegral_one_indist hcWQ).ae_eq_eval t,
     (hWQ_bm.itoIntegral_add_indist hcWQ h1_bi hL_bi).ae_eq_eval t, hterm_ae,
     itoIntegral_sum_const_mul_ae_eq hWQ_bm hcWQ (fun j ↦ overlapLen 0 t (τ j) (τ (j + 1))) n
       (fun j _ ↦ hWQ_bm.brownianIntegrable_martingaleReprIntegrand (τ j) (a j)) t]
    with ω hBω h1ω haddω htm hsumω
  have heta_eq : (∫ u in Ioc 0 t, η u ω ∂nnvolume) = (∫ r in Ioc 0 t, a_det r ∂nnvolume) +
      hWQ_bm.itoIntegral (fun s ω ↦ ∫ u in Ioc 0 t, l u s ω ∂nnvolume) t ω := by
    dsimp only [η, a_det, l] at htm ⊢
    simp_rw [simpleHolding_def, simpleDualMean_apply, setIntegral_Ioc_sum_indicator,
      setIntegral_Ioc_simpleDualKernel hWQ_bm]
    rw [hsumω, Finset.sum_congr rfl fun j hj ↦ htm j (Finset.mem_range.mp hj)]
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hBω, show simpleDualBrownian μ S₀ W T η t ω = hWQ_bm.itoIntegral 1 t ω from h1ω.symm,
    heta_eq, show hWQ_bm.itoIntegral (fun s ω ↦ (1 : ℝ) + ∫ u in Ioc 0 t, l u s ω ∂nnvolume) t ω
      = hWQ_bm.itoIntegral 1 t ω +
        hWQ_bm.itoIntegral (fun s ω ↦ ∫ u in Ioc 0 t, l u s ω ∂nnvolume) t ω from haddω]
  ring

/-- Expectation of `ouCenteredPrice μ S₀ W T` under `simpleDualMeasure`. -/
theorem integral_ouCenteredPrice_simpleDualMeasure_eq :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let a_det := simpleDualMean Q τ n a
    ∫ ω, ouCenteredPrice μ S₀ W T ω ∂Q = ∫ t in Ioc 0 T, a_det t ∂nnvolume := by
  intro η Q a_det
  obtain ⟨_, hcWQ⟩ := simpleDual_bm_props hW hWc μ S₀ hK hτ0 hτ hτn ha hKb
  let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
    (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
  obtain ⟨hbi, hae⟩ := ouCenteredPrice_ae_eq_setIntegral_add_itoIntegral hW hWc μ S₀ hW_meas
    hnat hK hτ0 hτ hτn ha hKb le_rfl
  rw [integral_congr_ae hae, integral_add (integrable_const _)
      ((hWQ_bm.memLp_itoIntegral hcWQ hbi T).integrable one_le_two),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    hWQ_bm.integral_itoIntegral_eq_zero hcWQ hbi T, add_zero]

/-- **Equation `\eqref{6}`**: second moment of `B_T` under `simpleDualMeasure`. -/
theorem integral_sq_ouCenteredPrice_simpleDualMeasure_eq :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
      (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
    let a_det := simpleDualMean Q τ n a; let l := simpleDualKernel hWQ_bm τ n a
    (∫ ω, (ouCenteredPrice μ S₀ W T ω) ^ 2 ∂Q) = (∫ t in Ioc 0 T, a_det t ∂nnvolume) ^ 2 +
      ∫ s in Ioc 0 T, ∫ ω, (1 + ∫ u in Ioc s T, l u s ω ∂nnvolume) ^ 2 ∂Q ∂nnvolume := by
  intro η Q hWQ_bm a_det l
  obtain ⟨_, hcWQ⟩ := simpleDual_bm_props hW hWc μ S₀ hK hτ0 hτ hτn ha hKb
  obtain ⟨hbi, hae⟩ := ouCenteredPrice_ae_eq_setIntegral_add_itoIntegral hW hWc μ S₀ hW_meas
    hnat hK hτ0 hτ hτn ha hKb le_rfl
  rw [integral_congr_ae (hae.mono fun ω hω ↦ by rw [hω]),
    integral_sq_const_add_itoIntegral hWQ_bm hcWQ hbi _ T,
    integral_prod (fun p : ℝ≥0 × Ω ↦ (1 + ∫ u in Ioc 0 T, l u p.1 p.2 ∂nnvolume) ^ 2)
      (memLp_timeMeasure_of_bi hbi T).integrable_sq,
    integral_timeMeasure_eq_setIntegral]
  dsimp only [η, Q, a_det, l]; simp_rw [setIntegral_simpleDualKernel_Ioc_zero_eq]

/-- **Equation `\eqref{7}`**: expected integrated squared deviation of $B_t - (\mu - S_0)$. -/
theorem integral_setIntegral_sq_ouCenteredPrice_sub_simpleDualMeasure_eq :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
      (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
    let a_det := simpleDualMean Q τ n a; let l := simpleDualKernel hWQ_bm τ n a
    (∫ ω, (∫ t in Ioc 0 T, (ouCenteredPrice μ S₀ W t ω - (μ - S₀)) ^ 2 ∂nnvolume) ∂Q) =
      (∫ t in Ioc 0 T, ((∫ r in Ioc 0 t, a_det r ∂nnvolume) - (μ - S₀)) ^ 2 ∂nnvolume) +
        ∫ s in Ioc 0 T, ∫ ω, (∫ t in Ioc s T,
          (1 + ∫ u in Ioc s t, l u s ω ∂nnvolume) ^ 2 ∂nnvolume) ∂Q ∂nnvolume := by
  intro η Q hWQ_bm a_det l
  have hη := isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb
  obtain ⟨_, hQR, _, _, _, _, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T hη
  obtain ⟨_, hcWQ⟩ := simpleDual_bm_props hW hWc μ S₀ hK hτ0 hτ hτn ha hKb
  have hfub :
      (∫ ω, (∫ t in Ioc 0 T, (ouCenteredPrice μ S₀ W t ω - (μ - S₀)) ^ 2 ∂nnvolume) ∂Q) =
        ∫ t in Ioc 0 T, (∫ ω, (ouCenteredPrice μ S₀ W t ω - (μ - S₀)) ^ 2 ∂Q) ∂nnvolume := by
    simp_rw [← integral_timeMeasure_eq_setIntegral]
    exact (integral_integral_swap (f := fun t ω ↦ (ouCenteredPrice μ S₀ W t ω - (μ - S₀)) ^ 2)
      (integrable_ouCenteredPrice_sub_sq_prod hW hWc μ S₀ hQR
        (klDiv_simpleDualMeasure_refMeasure hW hWc μ S₀ T hη).1)).symm
  let F : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun t s ω ↦ (1 + ∫ u in Ioc s t, l u s ω ∂nnvolume) ^ 2
  obtain ⟨_, hint2, hswap⟩ := prod3_lt_swap T (Q := Q) (F := F)
    (integrable_prod3_sq_one_add_setIntegral_Ioc hWQ_bm T τ n a)
  have hint1 : IntegrableOn (fun t ↦ ((∫ r in Ioc 0 t, a_det r ∂nnvolume) - (μ - S₀)) ^ 2)
      (Ioc 0 T) nnvolume := by
    simp_rw [a_det, simpleDualMean_apply, setIntegral_Ioc_sum_indicator]
    exact integrableOn_Ioc_of_continuous (((continuous_finsetSum _ fun j _ ↦
      (continuous_overlapLen 0 (τ j) (τ (j + 1)) false).mul continuous_const).sub
      continuous_const).pow 2) T
  have hcongr_t :
      (∫ t in Ioc 0 T, (∫ ω, (ouCenteredPrice μ S₀ W t ω - (μ - S₀)) ^ 2 ∂Q) ∂nnvolume) =
        ∫ t in Ioc 0 T, (((∫ r in Ioc 0 t, a_det r ∂nnvolume) - (μ - S₀)) ^ 2 +
          ∫ p, (if p.1 ≤ t then F t p.1 p.2 else 0) ∂((timeMeasure T).prod Q)) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    obtain ⟨hbi, hae⟩ := ouCenteredPrice_ae_eq_setIntegral_add_itoIntegral hW hWc μ S₀ hW_meas
      hnat hK hτ0 hτ hτn ha hKb ht.2
    have hae_sub : (fun ω ↦ ouCenteredPrice μ S₀ W t ω - (μ - S₀)) =ᵐ[Q] fun ω ↦
        ((∫ r in Ioc 0 t, a_det r ∂nnvolume) - (μ - S₀)) +
          hWQ_bm.itoIntegral (fun s ω ↦ (1 : ℝ) + ∫ u in Ioc 0 t, l u s ω ∂nnvolume) t ω :=
      hae.mono fun ω hω ↦ by dsimp only [a_det, l] at hω ⊢; rw [hω]; ring
    rw [integral_congr_ae (hae_sub.mono fun ω hω ↦ congrArg (· ^ 2) hω),
      integral_sq_const_add_itoIntegral hWQ_bm hcWQ hbi _ t,
      integral_timeMeasure_prod_eq_indicator ht.2
        (fun s ω ↦ (1 + ∫ u in Ioc 0 t, l u s ω ∂nnvolume) ^ 2)]
    congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only; split_ifs
    · dsimp only [F]; rw [setIntegral_simpleDualKernel_Ioc_zero_eq]
    · rfl
  rw [hfub, hcongr_t, integral_add hint1 hint2, hswap]

end SimpleDualIdentities

end MomentIdentities

/-! ### 5. Dual Representation `\eqref{equality}` and Slice Variational Decomposition -/

section DualRepresentation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma integrable_dualKernelSliceIntegrand_prod (δ : ℝ) {ℱ : Filtration ℝ≥0 mΩ}
    {Q : Measure Ω} {W_Q : ℝ≥0 → Ω → ℝ} (hWQ : IsFilteredPreBrownianReal ℱ W_Q Q) (T : ℝ≥0)
    (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) :
    let l := simpleDualKernel hWQ τ n a
    let f1 : ℝ≥0 → Ω → ℝ := fun s ω ↦ (1 + ∫ t in Ioc s T, l t s ω ∂nnvolume) ^ 2
    let f2 : ℝ≥0 → Ω → ℝ := fun s ω ↦
      ∫ t in Ioc s T, (1 + ∫ u in Ioc s t, l u s ω ∂nnvolume) ^ 2 ∂nnvolume
    let f3 : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ t in Ioc s T, (l t s ω) ^ 2 ∂nnvolume
    let f4 : ℝ≥0 → Ω → ℝ := fun s ω ↦
      ∫ t in Ioc s T, (∫ u in Ioc t T, l u s ω ∂nnvolume) ^ 2 ∂nnvolume
    Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * f1 p.1 p.2 + (1 / 2 : ℝ) * f2 p.1 p.2 +
        (1 / 2 : ℝ) * f3 p.1 p.2 + (δ / 2) * f4 p.1 p.2) ((timeMeasure T).prod Q) ∧
      (1 / 2 : ℝ) * (∫ s in Ioc 0 T, ∫ ω, f1 s ω ∂Q ∂nnvolume) +
        (1 / 2 : ℝ) * (∫ s in Ioc 0 T, ∫ ω, f2 s ω ∂Q ∂nnvolume) +
        (1 / 2 : ℝ) * (∫ s in Ioc 0 T, ∫ ω, f3 s ω ∂Q ∂nnvolume) +
        (δ / 2) * (∫ s in Ioc 0 T, ∫ ω, f4 s ω ∂Q ∂nnvolume) =
      ∫ s in Ioc 0 T, ∫ ω, ((1 / 2 : ℝ) * f1 s ω + (1 / 2 : ℝ) * f2 s ω +
        (1 / 2 : ℝ) * f3 s ω + (δ / 2) * f4 s ω) ∂Q ∂nnvolume := by
  have : IsProbabilityMeasure Q := (hWQ.hasLaw_eval 0).isProbabilityMeasure
  intro l f1 f2 f3 f4
  have hf1 : Integrable (fun p : ℝ≥0 × Ω ↦ f1 p.1 p.2) ((timeMeasure T).prod Q) := by
    have hbi1 := ((brownianIntegrable_const_iff (P := Q)).mpr
      ⟨stronglyMeasurable_const, memLp_const 1⟩).add
      (brownianIntegrable_setIntegral_simpleDualKernel hWQ τ n a 0 T)
    refine (memLp_timeMeasure_of_bi hbi1 T).integrable_sq.congr (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    dsimp only [f1, l, Function.uncurry_apply_pair, Pi.add_apply]
    rw [setIntegral_simpleDualKernel_Ioc_zero_eq]
  have hf2 := (prod3_lt_swap T (Q := Q)
    (F := fun t s ω ↦ (1 + ∫ u in Ioc s t, l u s ω ∂nnvolume) ^ 2)
    (integrable_prod3_sq_one_add_setIntegral_Ioc hWQ T τ n a)).1
  have hf3 := (prod3_lt_swap T (Q := Q) (F := fun t s ω ↦ (l t s ω) ^ 2)
    (simpleDualKernel_sq_integrable hWQ T τ n a)).1
  have hf4 := (prod3_lt_swap T (Q := Q) (F := fun t s ω ↦ (∫ u in Ioc t T, l u s ω ∂nnvolume) ^ 2)
    (integrable_prod3_sq_setIntegral_Ioc_left hWQ T τ n a)).1
  have hg1 : Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * f1 p.1 p.2) ((timeMeasure T).prod Q) :=
    hf1.const_mul _
  have hg2 : Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * f2 p.1 p.2) ((timeMeasure T).prod Q) :=
    hf2.const_mul _
  have hg3 : Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * f3 p.1 p.2) ((timeMeasure T).prod Q) :=
    hf3.const_mul _
  have hg4 : Integrable (fun p : ℝ≥0 × Ω ↦ (δ / 2) * f4 p.1 p.2) ((timeMeasure T).prod Q) :=
    hf4.const_mul _
  have hg12 : Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * f1 p.1 p.2 +
      (1 / 2 : ℝ) * f2 p.1 p.2) ((timeMeasure T).prod Q) := hg1.add hg2
  have hg123 : Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * f1 p.1 p.2 +
      (1 / 2 : ℝ) * f2 p.1 p.2 + (1 / 2 : ℝ) * f3 p.1 p.2) ((timeMeasure T).prod Q) :=
    hg12.add hg3
  have hg1234 : Integrable (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * f1 p.1 p.2 +
      (1 / 2 : ℝ) * f2 p.1 p.2 + (1 / 2 : ℝ) * f3 p.1 p.2 + (δ / 2) * f4 p.1 p.2)
      ((timeMeasure T).prod Q) := hg123.add hg4
  refine ⟨hg1234, ?_⟩
  simp_rw [← integral_timeMeasure_eq_setIntegral]
  rw [← integral_prod _ hf1, ← integral_prod _ hf2, ← integral_prod _ hf3,
    ← integral_prod _ hf4, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_prod _ hg1234,
    integral_add hg123 hg4, integral_add hg12 hg3, integral_add hg1 hg2]

/-- **Equation `\eqref{equality}`**: exact representation of `dualObjective` at any
`simpleDualMeasure` in terms of `a_det` and `l`. -/
theorem dualObjective_simpleDualMeasure_eq (δ Φ₀ μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {T : ℝ≥0}
    (hW_meas : ∀ t, StronglyMeasurable (W t))
    (hnat : ∀ t ≤ T, ℱ t ≤ (Filtration.natural W hW_meas).nullAugment P t) {n : ℕ}
    {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (hτ0 : τ 0 = 0)
    (hτ : MonotoneOn τ (Set.Iic n)) (hτn : τ n ≤ T)
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (hKb : ∀ j < n, ∀ ω, |a j ω| ≤ K) :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
      (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
    let a_det := simpleDualMean Q τ n a; let l := simpleDualKernel hWQ_bm τ n a
    dualObjective δ Φ₀ μ S₀ hW T Q = -(T : ℝ) / 2 +
      (Φ₀ - (μ - S₀)) * (∫ t in Ioc 0 T, a_det t ∂nnvolume) +
      (1 / 2 : ℝ) * (∫ t in Ioc 0 T, a_det t ∂nnvolume) ^ 2 +
      (1 / 2 : ℝ) * (∫ t in Ioc 0 T, (a_det t) ^ 2 ∂nnvolume) +
      (1 / 2 : ℝ) * ∫ t in Ioc 0 T, ((∫ r in Ioc 0 t, a_det r ∂nnvolume) - (μ - S₀)) ^ 2 ∂nnvolume
      + (δ / 2) * ∫ t in Ioc 0 T, (∫ u in Ioc t T, a_det u ∂nnvolume) ^ 2 ∂nnvolume +
      ∫ s in Ioc 0 T, ∫ ω, ((1 / 2 : ℝ) * (1 + ∫ t in Ioc s T, l t s ω ∂nnvolume) ^ 2 +
        (1 / 2 : ℝ) * ∫ t in Ioc s T, (1 + ∫ u in Ioc s t, l u s ω ∂nnvolume) ^ 2 ∂nnvolume +
        (1 / 2 : ℝ) * ∫ t in Ioc s T, (l t s ω) ^ 2 ∂nnvolume +
        (δ / 2) * ∫ t in Ioc s T, (∫ u in Ioc t T, l u s ω ∂nnvolume) ^ 2 ∂nnvolume)
        ∂Q ∂nnvolume := by
  intro η Q hWQ_bm a_det l
  let R := refMeasure hW μ S₀ T; let B := ouCenteredPrice μ S₀ W
  have hη := isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  obtain ⟨_, hQR, _, _, _, _, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T hη
  obtain ⟨hkl, hkl_val⟩ := klDiv_simpleDualMeasure_refMeasure hW hWc μ S₀ T hη
  have hBT_lp := memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl le_rfl
  have hint_path : Integrable (fun ω ↦ ∫ t in Ioc 0 T, (B t ω - (μ - S₀)) ^ 2 ∂nnvolume) Q := by
    simp_rw [← integral_timeMeasure_eq_setIntegral]
    exact (integrable_ouCenteredPrice_sub_sq_prod hW hWc μ S₀ hQR hkl).integral_prod_right
  have h0_i : Integrable (fun _ : Ω ↦ -(T : ℝ) / 2) Q := integrable_const _
  have h1_i : Integrable (fun ω ↦ -(T : ℝ) / 2 + (Φ₀ - (μ - S₀)) * B T ω) Q :=
    h0_i.add ((hBT_lp.integrable one_le_two).const_mul (Φ₀ - (μ - S₀)))
  have h2_i : Integrable (fun ω ↦ -(T : ℝ) / 2 + (Φ₀ - (μ - S₀)) * B T ω +
      (1 / 2 : ℝ) * (B T ω) ^ 2) Q := h1_i.add (hBT_lp.integrable_sq.const_mul (1 / 2 : ℝ))
  have h3_i : Integrable (fun ω ↦ -(T : ℝ) / 2 + (Φ₀ - (μ - S₀)) * B T ω +
      (1 / 2 : ℝ) * (B T ω) ^ 2 +
      (1 / 2 : ℝ) * ∫ t in Ioc 0 T, (B t ω - (μ - S₀)) ^ 2 ∂nnvolume) Q :=
    h2_i.add (hint_path.const_mul (1 / 2 : ℝ))
  have hsplit_int : (∫ ω, Φ₀ * B T ω - ouLogDensityPathwise μ S₀ B T ω + llr Q R ω ∂Q) =
      -(T : ℝ) / 2 + (Φ₀ - (μ - S₀)) * (∫ ω, B T ω ∂Q) + (1 / 2 : ℝ) * (∫ ω, (B T ω) ^ 2 ∂Q) +
        (1 / 2 : ℝ) * (∫ ω, (∫ t in Ioc 0 T, (B t ω - (μ - S₀)) ^ 2 ∂nnvolume) ∂Q) +
        (∫ ω, llr Q R ω ∂Q) := by
    simp_rw [show ∀ ω, Φ₀ * B T ω - ouLogDensityPathwise μ S₀ B T ω + llr Q R ω =
        -(T : ℝ) / 2 + (Φ₀ - (μ - S₀)) * B T ω + (1 / 2 : ℝ) * (B T ω) ^ 2 +
          (1 / 2 : ℝ) * (∫ t in Ioc 0 T, (B t ω - (μ - S₀)) ^ 2 ∂nnvolume) + llr Q R ω from
      fun ω ↦ by
        rw [ouLogDensityPathwise_apply, show (∫ t in Ioc 0 T, (μ - S₀ - B t ω) ^ 2 ∂nnvolume) =
          ∫ t in Ioc 0 T, (B t ω - (μ - S₀)) ^ 2 ∂nnvolume from
            setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring]; ring]
    rw [integral_add h3_i (klDiv_ne_top_iff.mp hkl).2, integral_add h2_i (hint_path.const_mul _),
      integral_add h1_i (hBT_lp.integrable_sq.const_mul _),
      integral_add h0_i ((hBT_lp.integrable one_le_two).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hf3_swap : (∫ s in Ioc 0 T, ∫ t in Ioc s T, ∫ ω, (l t s ω) ^ 2 ∂Q ∂nnvolume ∂nnvolume) =
      ∫ s in Ioc 0 T, ∫ ω, (∫ t in Ioc s T, (l t s ω) ^ 2 ∂nnvolume) ∂Q ∂nnvolume := by
    rw [← integral_timeMeasure_eq_setIntegral, ← integral_timeMeasure_eq_setIntegral]
    refine integral_congr_ae ((integrable_sq_lCoeff_ae hWQ_bm T τ n a).mono fun s hs_int ↦ ?_)
    have hpair := integral_sq_simpleDualKernel_Ioc_eq hWQ_bm T hτ a s hs_int
    exact hpair.1.trans hpair.2.symm
  rw [dualObjective_apply]
  change (∫ ω, Φ₀ * B T ω - ouLogDensityPathwise μ S₀ B T ω + llr Q R ω ∂Q) +
    (δ / 2) * ∫ t in Ioc 0 T, ∫ ω, (Q[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂Q ∂nnvolume = _
  rw [hsplit_int, ← toReal_klDiv_of_measure_eq hQR (by simp only [measure_univ]), hkl_val,
    integral_itoQuadVar_simpleHolding_eq hW hWc μ S₀ hW_meas hnat hK hτ0 hτ hτn ha hKb,
    integral_sq_condExp_ouCenteredPrice_sub_simpleDualMeasure_eq hW hWc μ S₀ hW_meas hnat hK hτ0
      hτ hτn ha hKb,
    integral_ouCenteredPrice_simpleDualMeasure_eq hW hWc μ S₀ hW_meas hnat hK hτ0 hτ hτn ha hKb,
    integral_sq_ouCenteredPrice_simpleDualMeasure_eq hW hWc μ S₀ hW_meas hnat hK hτ0 hτ hτn ha
      hKb,
    integral_setIntegral_sq_ouCenteredPrice_sub_simpleDualMeasure_eq hW hWc μ S₀ hW_meas hnat hK
      hτ0 hτ hτn ha hKb, hf3_swap]
  linarith [(integrable_dualKernelSliceIntegrand_prod δ hWQ_bm T τ n a).2]

/-- Translation of `dualSliceFunctional δ Φ₀ θ (s : ℝ) (T : ℝ)` to `nnvolume` on `(s, T]`. -/
theorem dualSliceFunctional_nnreal_eq (δ Φ₀ θ : ℝ) {s T : ℝ≥0} (hsT : s ≤ T) (f : ℝ≥0 → ℝ) :
    dualSliceFunctional δ Φ₀ θ (s : ℝ) (T : ℝ) (fun u ↦ f u.toNNReal) =
      (Φ₀ - θ) * (∫ t in Ioc s T, f t ∂nnvolume) +
        (1 / 2 : ℝ) * (∫ t in Ioc s T, f t ∂nnvolume) ^ 2 +
        (1 / 2 : ℝ) * (∫ t in Ioc s T, (f t) ^ 2 ∂nnvolume) +
        (1 / 2 : ℝ) * ∫ t in Ioc s T, ((∫ v in Ioc s t, f v ∂nnvolume) - θ) ^ 2 ∂nnvolume +
        (δ / 2) * ∫ t in Ioc s T, (∫ v in Ioc t T, f v ∂nnvolume) ^ 2 ∂nnvolume := by
  rw [dualSliceFunctional_apply,
    ← setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le hsT f,
    ← setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le hsT (fun t ↦ (f t) ^ 2),
    show (∫ t in (s : ℝ)..(T : ℝ), ((∫ v in (s : ℝ)..t, f v.toNNReal) - θ) ^ 2) =
        ∫ t in Ioc s T, ((∫ v in Ioc s t, f v ∂nnvolume) - θ) ^ 2 ∂nnvolume from
      (intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (NNReal.coe_le_coe.mpr hsT)] at ht
        conv_lhs =>
          rw [← Real.coe_toNNReal t (s.coe_nonneg.trans ht.1),
            ← setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le (NNReal.coe_le_coe.mp
              (by rw [Real.coe_toNNReal t (s.coe_nonneg.trans ht.1)]; exact ht.1)) f]).trans
        (setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le hsT _).symm,
    show (∫ t in (s : ℝ)..(T : ℝ), (∫ v in t..(T : ℝ), f v.toNNReal) ^ 2) =
        ∫ t in Ioc s T, (∫ v in Ioc t T, f v ∂nnvolume) ^ 2 ∂nnvolume from
      (intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (NNReal.coe_le_coe.mpr hsT)] at ht
        conv_lhs =>
          rw [← Real.coe_toNNReal t (s.coe_nonneg.trans ht.1),
            ← setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le
              (Real.toNNReal_le_iff_le_coe.mpr ht.2) f]).trans
        (setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le hsT _).symm]

/-- **Slice-variational decomposition of `dualObjective` at any `simpleDualMeasure`**. -/
theorem dualObjective_simpleDualMeasure_eq_dualSliceFunctional (δ Φ₀ μ S₀ : ℝ)
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {T : ℝ≥0} (hW_meas : ∀ t, StronglyMeasurable (W t))
    (hnat : ∀ t ≤ T, ℱ t ≤ (Filtration.natural W hW_meas).nullAugment P t) {n : ℕ}
    {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (hτ0 : τ 0 = 0)
    (hτ : MonotoneOn τ (Set.Iic n)) (hτn : τ n ≤ T)
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (hKb : ∀ j < n, ∀ ω, |a j ω| ≤ K) :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
      (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
    let a_det := simpleDualMean Q τ n a; let l := simpleDualKernel hWQ_bm τ n a
    dualObjective δ Φ₀ μ S₀ hW T Q = -(T : ℝ) / 2 +
      dualSliceFunctional δ Φ₀ (μ - S₀) 0 (T : ℝ) (fun t ↦ a_det t.toNNReal) +
      ∫ s in Ioc 0 T, ∫ ω, ((1 / 2 : ℝ) + dualSliceFunctional δ 0 (-1) (s : ℝ) (T : ℝ)
        (fun u ↦ l u.toNNReal s ω)) ∂Q ∂nnvolume := by
  intro η Q hWQ_bm a_det l
  have h0_ds := dualSliceFunctional_nnreal_eq δ Φ₀ (μ - S₀) (zero_le : (0 : ℝ≥0) ≤ T) a_det
  rw [NNReal.coe_zero] at h0_ds
  rw [dualObjective_simpleDualMeasure_eq δ Φ₀ μ S₀ hW hWc hW_meas hnat hK hτ0 hτ hτn ha hKb,
    h0_ds, show (∫ s in Ioc 0 T, ∫ ω, ((1 / 2 : ℝ) * (1 + ∫ t in Ioc s T, l t s ω ∂nnvolume) ^ 2
        + (1 / 2 : ℝ) * ∫ t in Ioc s T, (1 + ∫ u in Ioc s t, l u s ω ∂nnvolume) ^ 2 ∂nnvolume
        + (1 / 2 : ℝ) * ∫ t in Ioc s T, (l t s ω) ^ 2 ∂nnvolume +
        (δ / 2) * ∫ t in Ioc s T, (∫ u in Ioc t T, l u s ω ∂nnvolume) ^ 2 ∂nnvolume)
        ∂Q ∂nnvolume) =
      ∫ s in Ioc 0 T, ∫ ω, ((1 / 2 : ℝ) + dualSliceFunctional δ 0 (-1) (s : ℝ) (T : ℝ)
        (fun u ↦ l u.toNNReal s ω)) ∂Q ∂nnvolume from
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ integral_congr_ae (.of_forall fun ω ↦ by
      have hds := dualSliceFunctional_nnreal_eq δ 0 (-1) hs.2 (fun u ↦ l u s ω)
      dsimp only at hds ⊢; rw [hds]
      rw [show (∫ t in Ioc s T, ((∫ v in Ioc s t, l v s ω ∂nnvolume) - (-1 : ℝ)) ^ 2 ∂nnvolume)
          = ∫ t in Ioc s T, (1 + ∫ u in Ioc s t, l u s ω ∂nnvolume) ^ 2 ∂nnvolume from
        setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring]; ring)]
  ring

private lemma memLp_sum_indicator_Ioc_toNNReal (τ : ℕ → ℝ≥0) (n : ℕ) (c : ℕ → ℝ) (s₀ T : ℝ≥0) :
    MemLp (fun u : ℝ ↦ ∑ j ∈ Finset.range n,
      (Set.Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ c j) u.toNNReal)
      2 (volume.restrict (Set.Icc (s₀ : ℝ) (T : ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (s₀ : ℝ) (T : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound ((Finset.measurable_sum _ fun j _ ↦
      measurable_const.indicator measurableSet_Ioc).comp
      continuous_real_toNNReal.measurable).aestronglyMeasurable (∑ j ∈ Finset.range n, |c j|)
    (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    by_cases hu : u.toNNReal ∈ Set.Ioc (τ j) (τ (j + 1)) <;> simp [hu])

/-- Lower bound `optimalCertaintyEquivalent ≤ dualObjective` for every simple dual measure
(`0 < δ`). -/
theorem optimalCertaintyEquivalent_le_dualObjective_simpleDualMeasure {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {T : ℝ≥0} (hW_meas : ∀ t, StronglyMeasurable (W t))
    (hnat : ∀ t ≤ T, ℱ t ≤ (Filtration.natural W hW_meas).nullAugment P t) {n : ℕ}
    {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (hτ0 : τ 0 = 0)
    (hτ : MonotoneOn τ (Set.Iic n)) (hτn : τ n ≤ T)
    (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (hKb : ∀ j < n, ∀ ω, |a j ω| ≤ K) :
    let η := simpleHolding τ n a; let Q := simpleDualMeasure hW hWc μ S₀ T η
    optimalCertaintyEquivalent δ Φ₀ μ S₀ T ≤ dualObjective δ Φ₀ μ S₀ hW T Q := by
  intro η Q
  let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T
    (isSimpleDualRate_simpleHolding T hK hτ0 hτ hτn ha hKb)).2.2.2.2.2.1
  let a_det := simpleDualMean Q τ n a; let l := simpleDualKernel hWQ_bm τ n a
  obtain ⟨_, _⟩ := simpleDual_bm_props hW hWc μ S₀ hK hτ0 hτ hτn ha hKb
  rw [dualObjective_simpleDualMeasure_eq_dualSliceFunctional δ Φ₀ μ S₀ hW hWc hW_meas hnat hK hτ0
    hτ hτn ha hKb]
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hT_pos
  · subst hT0
    rw [optimalCertaintyEquivalent_def, NNReal.coe_zero, riccatiQuadForm_def,
      riccatiP11_zero hδ.le, riccatiP12_zero, riccatiP22_zero, intervalIntegral.integral_same,
      Set.Ioc_self, setIntegral_empty, dualSliceFunctional_def]; simp
  · have ha_lb : riccatiQuadForm δ T (μ - S₀) Φ₀ ≤
        dualSliceFunctional δ Φ₀ (μ - S₀) 0 (T : ℝ) (fun t ↦ a_det t.toNNReal) := by
      have hm := memLp_sum_indicator_Ioc_toNNReal τ n (fun j ↦ ∫ ω, a j ω ∂Q) 0 T
      have hmin := dualSliceMinValue_le_dualSliceFunctional hδ Φ₀ (μ - S₀)
        (NNReal.coe_pos.mpr hT_pos) (by simpa only [a_det, simpleDualMean_def, NNReal.coe_zero])
      rwa [dualSliceMinValue_def, sub_zero] at hmin
    let g : ℝ≥0 → ℝ := fun s ↦ (1 / 2 : ℝ) * (hedgingValueKernel δ ((T : ℝ) - (s : ℝ)) + 1)
    let rhs_sw : ℝ≥0 → Ω → ℝ := fun s ω ↦
      (1 / 2 : ℝ) + dualSliceFunctional δ 0 (-1) (s : ℝ) (T : ℝ) (fun u ↦ l u.toNNReal s ω)
    have hpt_lb (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) (ω : Ω) : g s ≤ rhs_sw s ω := by
      rcases eq_or_lt_of_le hs.2 with rfl | hsT
      · dsimp only [g, rhs_sw]
        rw [sub_self, hedgingValueKernel_zero hδ.le, dualSliceFunctional_def]; simp
      · have hsT_R : (s : ℝ) < (T : ℝ) := NNReal.coe_lt_coe.mpr hsT
        have hm := memLp_sum_indicator_Ioc_toNNReal τ n
          (fun j ↦ hWQ_bm.martingaleReprIntegrand (τ j) (a j) s ω) s T
        have hmin := dualSliceMinValue_le_dualSliceFunctional hδ 0 (-1) hsT_R
          (by simpa only [l, simpleDualKernel_apply] using hm)
        rwa [← dualSliceFunctional_dualSliceMinimizer hδ 0 (-1) hsT_R,
          ← add_le_add_iff_left (1 / 2 : ℝ),
          add_half_dualSliceFunctional_zero_neg_one_dualSliceMinimizer hδ hsT_R.le] at hmin
    have hrhs_prod : Integrable (fun p : ℝ≥0 × Ω ↦ rhs_sw p.1 p.2) ((timeMeasure T).prod Q) := by
      refine (integrable_dualKernelSliceIntegrand_prod δ hWQ_bm T τ n a).1.congr ?_
      filter_upwards [compl_mem_ae_iff.mpr (prod_timeMeasure_compl_Ioc_null T)] with p hp
      have hp1 : p.1 ∈ Set.Ioc 0 T := by simpa using hp
      dsimp only [rhs_sw]
      rw [dualSliceFunctional_nnreal_eq δ 0 (-1) hp1.2 (fun u ↦ l u p.1 p.2),
        show (∫ t in Ioc p.1 T, ((∫ v in Ioc p.1 t, l v p.1 p.2 ∂nnvolume) - (-1 : ℝ)) ^ 2
            ∂nnvolume) =
          ∫ t in Ioc p.1 T, (1 + ∫ u in Ioc p.1 t, l u p.1 p.2 ∂nnvolume) ^ 2 ∂nnvolume from
            setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring]; ring
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
      refine ContinuousOn.const_mul (ContinuousOn.add ((continuousOn_hedgingValueKernel hδ).comp
        (continuous_const.sub NNReal.continuous_coe).continuousOn fun _ hs ↦ ?_)
        continuousOn_const) _
      exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2)
    have hg_int : IntegrableOn g (Set.Ioc 0 T) nnvolume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
      exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        ((hg_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
        C ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨zero_le, hs.2⟩)
    have hrhs_ae := ((integrable_prod_iff hrhs_prod.aestronglyMeasurable).mp hrhs_prod).1
    rw [timeMeasure_def, ← nnvolume_def] at hrhs_ae
    have hint_g_le := setIntegral_mono_ae_restrict hg_int
      (by rw [IntegrableOn, nnvolume_def, ← timeMeasure_def]; exact hrhs_prod.integral_prod_left)
      (by filter_upwards [hrhs_ae, ae_restrict_mem measurableSet_Ioc] with s hs_int hs
          rw [← show (∫ _ : Ω, g s ∂Q) = g s by simp]
          exact integral_mono (integrable_const _) hs_int (hpt_lb s hs))
    have hg_val : (∫ s in Set.Ioc 0 T, g s ∂nnvolume) =
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t) + (T : ℝ) / 2 := by
      rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le (zero_le : (0 : ℝ≥0) ≤ T),
        NNReal.coe_zero, show (∫ x in (0 : ℝ)..(T : ℝ), g x.toNNReal) =
            ∫ x in (0 : ℝ)..(T : ℝ), (1 / 2 : ℝ) * (hedgingValueKernel δ ((T : ℝ) - x) + 1) from
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le T.coe_nonneg] at hx; dsimp only [g]; rw [Real.coe_toNNReal x hx.1]]
      have hV_int : IntervalIntegrable (fun x : ℝ ↦ hedgingValueKernel δ ((T : ℝ) - x))
          volume 0 (T : ℝ) := ContinuousOn.intervalIntegrable_of_Icc T.coe_nonneg
        ((continuousOn_hedgingValueKernel hδ).comp
          (continuous_const.sub continuous_id).continuousOn fun _ hx ↦ sub_nonneg.mpr hx.2)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hV_int intervalIntegrable_const,
        intervalIntegral.integral_comp_sub_left (hedgingValueKernel δ) (T : ℝ), sub_zero,
        sub_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    rw [optimalCertaintyEquivalent_def]; linarith [ha_lb, hint_g_le, hg_val]

end DualRepresentation

end Papers.arxiv_2509_25472

end
