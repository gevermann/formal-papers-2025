module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06294.VarianceTraining
public import Papers.arxiv_2512_06294.InhomogeneousDegradation

import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# DeepIS, DeepCV, and Transition-Kernel DeepCV Estimators

Unbiasedness, variance decomposition, optimal control-variate coefficient, zero-variance
theorems, approximation-error variance formula, and joint non-vacuity witnesses for SSA with Deep
Importance Sampling (`DeepIS`), SSA with Deep Control Variates (`DeepCV`), and transition-kernel
`DeepCV` under standard Lean axioms.

## Main declarations

* `isPropensity`, `deepISLikelihood`, `deepIS`: DeepIS adjusted propensities, Radon–Nikodym
  likelihood ratio, and estimator.
* `deepIS_unbiased_of_integrable`, `deepIS_unbiased_of_bounded`, `deepIS_unbiased`,
  `deepIS_exact_zero_variance`: unbiasedness and exact zero-variance theorem for DeepIS.
* `deepCVControl`, `deepCV`, `deepCVOptimalRho`, `approxError`, `transitionKernelDeepCV`: DeepCV
  control variate, estimator, optimal coefficient, error, and transition-kernel estimator.
* `deepCV_unbiased`, `deepCV_variance_eq`, `deepCV_variance_optimal_le`,
  `deepCV_control_variance_eq`, `deepCV_covariance_eq`, `deepCV_exact_zero_variance`,
  `deepCV_variance_error`, `transitionKernelDeepCV_unbiased`: DeepCV unbiasedness, variance/
  covariance identities, optimality, zero-variance, error formula, and kernel unbiasedness.
* `deepIS_doobPureDegradation_witness`, `deepCV_pureDegradation_witness`: joint intended-domain
  non-vacuity witnesses on `pureDegradationNetwork` and its exact Doob `h`-transform.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`): Equations (`eq:prop_is`),
  (`eq:is_unbiased`), (`eq:288`), (`eq:300`), (`eq:305`), (`eq:z_is_methods`),
  (`eq:z_cv_methods`), (`eq:def_eis`), (`eq:1542`), (`eq:var_cv_estimator`), (`eq:optimal_rho`),
  (`eq:var_z`), (`eq:covar_x_z`), (`eq:zero_variance`), (`eq:variance_cv`),
  and (`eq:1641`)–(`eq:1644`).

## Formalization Notes: None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### 1. SSA with Deep Importance Sampling (`DeepIS`) -/

section DeepIS

/-- Adjusted time-dependent DeepIS propensity `λ_k^{IS}(x, f, t) = Π_{ζ_k} uHat(x, f, t) λ_k(x)`
(`eq:prop_is`), returning `0` when `uHat x f t = 0`. -/
noncomputable def isPropensity {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ)
    (k : Fin M) (x : Fin N → ℕ) (t : ℝ) : ℝ :=
  if uHat x f t = 0 then 0
  else shiftRatio (net.stoich k) (fun y ↦ uHat y f t) x * net.propensity k x

/-- Definitional expansion of `isPropensity`. -/
theorem isPropensity_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ) (k : Fin M)
    (x : Fin N → ℕ) : isPropensity net uHat f k x = fun t ↦ if uHat x f t = 0 then 0 else
      shiftRatio (net.stoich k) (fun y ↦ uHat y f t) x * net.propensity k x := by rfl

/-- Pointwise evaluation rule for `isPropensity`. -/
@[simp] theorem isPropensity_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ) (k : Fin M)
    (x : Fin N → ℕ) (t : ℝ) : isPropensity net uHat f k x t = if uHat x f t = 0 then 0 else
      (uHat (displaceState x (net.stoich k)) f t / uHat x f t) * net.propensity k x := by
  dsimp only [isPropensity]; simp only [shiftRatio_apply]

/-- Boundary admissibility of `isPropensity`: if `x + ζ_k` leaves `ℕ^N`, then
`isPropensity net uHat f k x t = 0` (`line 1489`). -/
theorem isPropensity_eq_zero_of_neg {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ) (k : Fin M)
    (x : Fin N → ℕ) (t : ℝ) (hneg : ¬ IsNonnegDisplaced x (net.stoich k)) :
    isPropensity net uHat f k x t = 0 := by
  rw [isNonnegDisplaced_iff] at hneg; push Not at hneg
  obtain ⟨i, hi⟩ := hneg; rw [StochasticReactionNetwork.stoich_apply] at hi
  simp [isPropensity_apply, net.propensity_eq_zero_of_neg k x i hi]

/-- Pathwise DeepIS likelihood ratio `Z_η^{IS}(f, t, T)` (`eq:lr_is`, `eq:z_is_methods`) over
`[0, t]` using tilted propensities `s ↦ isPropensity net uHat f k y (T - s)`. -/
noncomputable def deepISLikelihood {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (t T : ℝ) : ℝ :=
  pathwiseLikelihoodRatio net (fun k y s ↦ isPropensity net uHat f k y (T - s)) x₀ X R 0 t

/-- Definitional expansion of `deepISLikelihood`. -/
theorem deepISLikelihood_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (t T : ℝ) :
    deepISLikelihood net uHat f x₀ X R t T = pathwiseLikelihoodRatio net
      (fun k y s ↦ isPropensity net uHat f k y (T - s)) x₀ X R 0 t := by rfl

/-- Pointwise evaluation rule for `deepISLikelihood`. -/
@[simp] theorem deepISLikelihood_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (t T : ℝ) :
    deepISLikelihood net uHat f x₀ X R t T = pathwiseLikelihoodRatio net
      (fun k y s ↦ isPropensity net uHat f k y (T - s)) x₀ X R 0 t := by rfl

/-- At `t = 0`, `deepISLikelihood` equals `1`. -/
theorem deepISLikelihood_self {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (T : ℝ) :
    deepISLikelihood net uHat f x₀ X R 0 T = 1 := pathwiseLikelihoodRatio_self _ _ _ _ _ _

/-- Deep Importance Sampling (DeepIS) estimator `E_η^{IS}(f, t) = f(X(t)) * Z(t)`
(`eq:def_eis`). -/
noncomputable def deepIS {N : ℕ} (f : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ))
    (Z : ℝ → ℝ) (t : ℝ) : ℝ := f (X t) * Z t

/-- Definitional expansion of `deepIS`. -/
theorem deepIS_def {N : ℕ} (f : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ)) (Z : ℝ → ℝ) :
    deepIS f X Z = fun t ↦ f (X t) * Z t := by rfl

/-- Pointwise evaluation rule for `deepIS`. -/
@[simp] theorem deepIS_apply {N : ℕ} (f : (Fin N → ℕ) → ℝ) (X : ℝ → (Fin N → ℕ))
    (Z : ℝ → ℝ) (t : ℝ) : deepIS f X Z t = f (X t) * Z t := by rfl

private noncomputable def deepISJumpFactor {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω)
    (X : ℝ → Ω → (Fin N → ℕ)) (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ)
    (T : ℝ) (k : Fin M) (y : Fin N → ℕ) (s : ℝ) : ℝ :=
  if 0 < q k y s then expectedOutput P X (displaceState y (net.stoich k)) f (T - s) *
    (net.propensity k y / q k y s) - expectedOutput P X y f (T - s)
  else 0

/-- Predictable integrand `H_k(s, ω)` in the Girsanov martingale representation of `DeepIS`. -/
noncomputable def deepISJumpIntegrand {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω)
    (X : ℝ → Ω → (Fin N → ℕ)) (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ)
    (T : ℝ) (x : Fin N → ℕ) (X_IS : ℝ → Ω' → (Fin N → ℕ)) (R_IS : Fin M → ℝ → Ω' → ℕ)
    (k : Fin M) (s : ℝ) (ω : Ω') : ℝ :=
  pathwiseLikelihoodRatioLeft net q x (X_IS · ω) (R_IS · · ω) 0 s *
    deepISJumpFactor net P X q f T k (rtcPreJumpState net x (R_IS · · ω) s) s

/-- Definitional expansion of `deepISJumpIntegrand`. -/
theorem deepISJumpIntegrand_def {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ) (x : Fin N → ℕ)
    (X_IS : ℝ → Ω' → (Fin N → ℕ)) (R_IS : Fin M → ℝ → Ω' → ℕ) (k : Fin M) :
    deepISJumpIntegrand net P X q f T x X_IS R_IS k = fun s ω ↦
      pathwiseLikelihoodRatioLeft net q x (X_IS · ω) (R_IS · · ω) 0 s *
        (if 0 < q k (rtcPreJumpState net x (R_IS · · ω) s) s then
          expectedOutput P X (displaceState (rtcPreJumpState net x (R_IS · · ω) s)
            (net.stoich k)) f (T - s) * (net.propensity k (rtcPreJumpState net x (R_IS · · ω) s) /
            q k (rtcPreJumpState net x (R_IS · · ω) s) s) -
            expectedOutput P X (rtcPreJumpState net x (R_IS · · ω) s) f (T - s) else 0) := by rfl

/-- Pointwise evaluation rule for `deepISJumpIntegrand`. -/
theorem deepISJumpIntegrand_apply {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ) (x : Fin N → ℕ)
    (X_IS : ℝ → Ω' → (Fin N → ℕ)) (R_IS : Fin M → ℝ → Ω' → ℕ) (k : Fin M) (s : ℝ) (ω : Ω') :
    deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω =
      pathwiseLikelihoodRatioLeft net q x (X_IS · ω) (R_IS · · ω) 0 s *
        (if 0 < q k (rtcPreJumpState net x (R_IS · · ω) s) s then
          expectedOutput P X (displaceState (rtcPreJumpState net x (R_IS · · ω) s)
            (net.stoich k)) f (T - s) * (net.propensity k (rtcPreJumpState net x (R_IS · · ω) s) /
            q k (rtcPreJumpState net x (R_IS · · ω) s) s) -
            expectedOutput P X (rtcPreJumpState net x (R_IS · · ω) s) f (T - s) else 0) := by rfl

private lemma deepISJumpIntegrand_eq_factor {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ) (x : Fin N → ℕ)
    (X_IS : ℝ → Ω' → (Fin N → ℕ)) (R_IS : Fin M → ℝ → Ω' → ℕ) (k : Fin M) (s : ℝ) (ω : Ω') :
    deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω =
      pathwiseLikelihoodRatioLeft net q x (X_IS · ω) (R_IS · · ω) 0 s *
        deepISJumpFactor net P X q f T k (rtcPreJumpState net x (R_IS · · ω) s) s := by rfl

private lemma leftCount_eq_of_past {N M : ℕ} {Ω : Type*} {X : ℝ → Ω → (Fin N → ℕ)}
    {R : Fin M → ℝ → Ω → ℕ} {u : ℝ} {ω₁ ω₂ : Ω}
    (hpast : ∀ v < u, X v ω₁ = X v ω₂ ∧ ∀ k, R k v ω₁ = R k v ω₂) (k : Fin M) :
    leftCount (R k · ω₁) u = leftCount (R k · ω₂) u := by
  simp only [leftCount_def]; congr 1; ext n; simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, ((hpast v hv).2 k).symm.trans h⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨v, hv, ((hpast v hv).2 k).trans h⟩⟩

/-- `deepISJumpIntegrand` is strictly past-dependent (predictable) on path space. -/
theorem deepISJumpIntegrand_isStrictlyPastDependent {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ) (x : Fin N → ℕ)
    (X_IS : ℝ → Ω' → (Fin N → ℕ)) (R_IS : Fin M → ℝ → Ω' → ℕ) (k : Fin M) :
    IsStrictlyPastDependent X_IS R_IS (deepISJumpIntegrand net P X q f T x X_IS R_IS k) := by
  rw [isStrictlyPastDependent_def]; intro s ω₁ ω₂ hs hpast
  have hZ := pathwiseLikelihoodRatioLeft_isStrictlyPastDependent net q x X_IS R_IS le_rfl
  rw [isStrictlyPastDependent_def] at hZ
  have hZ_eq := hZ hs hpast; simp only [ite_eq_left_iff.mpr fun h ↦ (h hs.le).elim] at hZ_eq
  have hpre_eq : rtcPreJumpState net x (R_IS · · ω₁) s = rtcPreJumpState net x (R_IS · · ω₂) s :=
    funext fun _ ↦ by simp only [rtcPreJumpState_apply, leftCount_eq_of_past hpast]
  simp only [deepISJumpIntegrand_eq_factor, hZ_eq, hpre_eq]

private lemma expectedOutput_abs_le {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    {f : (Fin N → ℕ) → ℝ} {B : ℝ} (hf : ∀ y, |f y| ≤ B) (y : Fin N → ℕ) (τ : ℝ) :
    |expectedOutput P X y f τ| ≤ B := by
  have : IsProbabilityMeasure (P y) := hproc.isProbabilityMeasure y; rw [expectedOutput_apply]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const B)
    (Filter.Eventually.of_forall fun _ ↦ hf _)).trans_eq (by simp [probReal_univ]))

private lemma variance_fun_const (c : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : ProbabilityTheory.variance (fun _ : Ω ↦ c) μ = 0 := by
  rw [variance_eq_integral aemeasurable_const, integral_const, probReal_univ, one_smul]; simp

private lemma covariance_congr_left {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X X' Y : Ω → ℝ} (h : X =ᵐ[μ] X') :
    ProbabilityTheory.covariance X Y μ = ProbabilityTheory.covariance X' Y μ := by
  simp_rw [ProbabilityTheory.covariance, integral_congr_ae h]
  exact integral_congr_ae (h.mono fun _ hω ↦ by dsimp only; rw [hω])

private lemma aesm_intervalIntegral_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {a b : ℝ} (hab : a ≤ b) {F : ℝ → Ω → ℝ} (hF : AEStronglyMeasurable
      (fun p : ℝ × Ω ↦ F p.1 p.2) ((volume.restrict (Set.Ioc a b)).prod μ)) :
    AEStronglyMeasurable (fun ω ↦ ∫ s in a..b, F s ω) μ := by
  rw [show (fun ω ↦ ∫ s in a..b, F s ω) = fun ω ↦ ∫ s, F s ω ∂(volume.restrict (Set.Ioc a b))
    from funext fun _ ↦ intervalIntegral.integral_of_le hab]
  exact hF.prod_swap.integral_prod_right'

private lemma aesm_inhomogeneousPropensity {N M : ℕ} {Ω' : Type*} [MeasurableSpace Ω']
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P_IS : (Fin N → ℕ) → Measure Ω'} {X_IS : ℝ → Ω' → (Fin N → ℕ)}
    {R_IS : Fin M → ℝ → Ω' → ℕ} (hIS : IsInhomogeneousReactionProcess net T q P_IS X_IS R_IS)
    (x : Fin N → ℕ) (k : Fin M) {b : ℝ} (hb : b ≤ T) :
    AEStronglyMeasurable (fun p : ℝ × Ω' ↦ q k (X_IS p.1 p.2) p.1)
      ((volume.restrict (Set.Ioc 0 b)).prod (P_IS x)) := by
  classical
  have : IsProbabilityMeasure (P_IS x) := hIS.isProbabilityMeasure x
  let q' (y : Fin N → ℕ) := (hIS.integrableOn_propensity k y).aestronglyMeasurable.mk (q k y)
  have hq'_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 b)), ∀ y, q' y s = q k y s := by
    rw [ae_all_iff]; intro y
    have hle : volume.restrict (Set.Ioc 0 b) ≤ volume.restrict (Set.Icc 0 T) :=
      Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hb)) le_rfl
    exact (Filter.Eventually.filter_mono (ae_mono hle)
      (hIS.integrableOn_propensity k y).aestronglyMeasurable.ae_eq_mk).mono fun _ hs ↦ hs.symm
  exact (aesm_state_comp hIS.measurable_state q' fun y ↦
    (hIS.integrableOn_propensity k y).aestronglyMeasurable.stronglyMeasurable_mk.measurable).congr
    ((Measure.quasiMeasurePreserving_fst.ae hq'_ae).mono fun _ hp ↦ hp _)

/-- General unbiasedness of `DeepIS` under integrability and measurability of the Girsanov
martingale integrand (`eq:is_unbiased`). -/
theorem deepIS_unbiased_of_integrable {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    {T : ℝ} (hT : 0 ≤ T) {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {P_IS : (Fin N → ℕ) → Measure Ω'}
    {X_IS : ℝ → Ω' → (Fin N → ℕ)} {R_IS : Fin M → ℝ → Ω' → ℕ}
    (hIS : IsInhomogeneousReactionProcess net T q P_IS X_IS R_IS) (x : Fin N → ℕ)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (hq_pos : ∀ k y, ∀ s ∈ Set.Icc 0 T, 0 < net.propensity k y → 0 < q k y s)
    (hq_ac : ∀ k y, ∀ s ∈ Set.Icc 0 T, net.propensity k y = 0 → q k y s = 0)
    (hH_meas : ∀ k : Fin M, AEStronglyMeasurable
      (Function.uncurry (deepISJumpIntegrand net P X q f T x X_IS R_IS k))
      ((volume.restrict (Set.Ioc 0 T)).prod (P_IS x)))
    (hH_count_meas : ∀ k : Fin M, AEStronglyMeasurable (fun ω ↦ countingIntegral (R_IS k · ω)
      (deepISJumpIntegrand net P X q f T x X_IS R_IS k · ω) 0 T) (P_IS x))
    (hH_count : ∀ k : Fin M, Integrable (fun ω ↦ countingIntegral (R_IS k · ω)
      (fun s ↦ |deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω|) 0 T) (P_IS x))
    (hH_int : ∀ k : Fin M, Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T, q k (X_IS s ω) s *
      |deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω|) (P_IS x)) :
    Integrable (fun ω ↦ deepIS f (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) T) (P_IS x) ∧
      ∫ ω, deepIS f (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) T ∂(P_IS x) =
        expectedOutput P X x f T := by
  have : IsProbabilityMeasure (P_IS x) := hIS.isProbabilityMeasure x
  let H := deepISJumpIntegrand net P X q f T x X_IS R_IS
  let V (y : Fin N → ℕ) (s : ℝ) : ℝ := expectedOutput P X y f (T - s)
  let V' (y : Fin N → ℕ) (s : ℝ) : ℝ :=
    -net.generator (fun z ↦ expectedOutput P X z f (T - s)) y
  have hcomp_int : ∀ k : Fin M, Integrable (fun ω ↦ compensatedIntegral (R_IS k · ω)
      (fun s ↦ q k (X_IS s ω) s) (H k · ω) 0 T) (P_IS x) := fun k ↦ by
    have h_aesm : AEStronglyMeasurable (fun ω ↦ compensatedIntegral (R_IS k · ω)
        (fun s ↦ q k (X_IS s ω) s) (H k · ω) 0 T) (P_IS x) := by
      simp_rw [compensatedIntegral_apply]
      exact (hH_count_meas k).sub (aesm_intervalIntegral_prod hT
        (F := fun s ω ↦ q k (X_IS s ω) s * H k s ω)
        ((aesm_inhomogeneousPropensity hIS x k le_rfl).mul (hH_meas k)))
    refine ((hH_count k).add (hH_int k)).mono' h_aesm
      ((hIS.ae_trajectory x).mono fun ω htraj ↦ ?_)
    rw [Real.norm_eq_abs, compensatedIntegral_apply]
    have hi_le : |∫ s in (0 : ℝ)..T, q k (X_IS s ω) s * H k s ω| ≤
        ∫ s in (0 : ℝ)..T, q k (X_IS s ω) s * |H k s ω| := by
      by_cases hii : IntervalIntegrable (fun s ↦ q k (X_IS s ω) s * H k s ω) volume 0 T
      · rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm hT).trans_eq
          (intervalIntegral.integral_congr fun s hs ↦ ?_)
        rw [Set.uIcc_of_le hT] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hIS.propensity_nonneg k _ s hs)]
      · rw [intervalIntegral.integral_undef hii, abs_zero]
        exact intervalIntegral.integral_nonneg hT fun s hs ↦
          mul_nonneg (hIS.propensity_nonneg k _ s hs) (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add
      (countingIntegral_abs_le_nonneg (htraj.count_mono k) (H k · ω) 0 T).1 hi_le)
  have hcomp_zero : ∀ k : Fin M, ∫ ω, compensatedIntegral (R_IS k · ω)
      (fun s ↦ q k (X_IS s ω) s) (H k · ω) 0 T ∂(P_IS x) = 0 := fun k ↦
    hIS.integral_compensated_eq_zero x k (H k)
      (deepISJumpIntegrand_isStrictlyPastDependent net P X q f T x X_IS R_IS k)
      (hH_meas k) (hH_count k) (hH_int k)
  have hpath : (fun ω ↦ deepIS f (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) T) =ᵐ[P_IS x]
      fun ω ↦ expectedOutput P X x f T + ∑ k : Fin M, compensatedIntegral (R_IS k · ω)
        (fun s ↦ q k (X_IS s ω) s) (H k · ω) 0 T := (hIS.ae_trajectory x).mono fun ω htraj ↦ by
    have hjump_pos : ∀ k, ∀ s ∈ Set.Ioc 0 T, 0 < countingJump (R_IS k · ω) s →
        0 < net.propensity k (rtcPreJumpState net x (R_IS · · ω) s) := fun k s hs hj ↦
      lt_of_le_of_ne (net.propensity_nonneg k _) fun heq ↦ by
        linarith [htraj.jump_propensity_pos k s hs.1 hs.2 hj,
          hq_ac k _ s ⟨hs.1.le, hs.2⟩ heq.symm]
    have hform := pathwise_exponential_likelihood_jump_formula htraj le_rfl hT le_rfl
      (fun k y s hs ↦ hIS.propensity_nonneg k y s hs) (fun k y ↦ hIS.integrableOn_propensity k y)
      V V' (fun y ↦ hproc.continuousOn_backwardExpectedOutput hf y 0 T)
      (fun y s hs ↦ hproc.hasDerivAt_backwardExpectedOutput hf y hs.2)
      (fun y ↦ ((net.continuousOn_generator V
        (fun z ↦ hproc.continuousOn_backwardExpectedOutput hf z 0 T) y).neg
        ).intervalIntegrable_of_Icc hT) (fun _ _ _ ↦ neg_add_cancel _) hq_pos hjump_pos
    rw [show V (X_IS T ω) T = f (X_IS T ω) by
          dsimp only [V]; rw [sub_self, hproc.expectedOutput_zero],
      show V (X_IS 0 ω) 0 = expectedOutput P X x f T by
        dsimp only [V]; rw [sub_zero, htraj.state_nonpos 0 le_rfl]] at hform
    have hform' : f (X_IS T ω) * pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 T -
        expectedOutput P X x f T = ∑ k : Fin M,
        compensatedIntegral (R_IS k · ω) (fun s ↦ q k (X_IS s ω) s) (H k · ω) 0 T := hform
    dsimp only; rw [deepIS_apply]; linarith [hform']
  refine ⟨((integrable_const _).add (MeasureTheory.integrable_finsetSum Finset.univ
    fun k _ ↦ hcomp_int k)).congr hpath.symm, ?_⟩
  rw [integral_congr_ae hpath, integral_add (integrable_const _)
      (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hcomp_int k),
    integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ fun k _ ↦ hcomp_int k]
  simp_rw [hcomp_zero, Finset.sum_const_zero, add_zero]

private lemma continuousOn_logPropensityRatio {N M : ℕ} (net : StochasticReactionNetwork N M)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) {T : ℝ}
    (hq_cont : ∀ k y, ContinuousOn (q k y) (Set.Icc 0 T))
    (hq_pos : ∀ k y, ∀ s ∈ Set.Icc 0 T, 0 < net.propensity k y → 0 < q k y s)
    (k : Fin M) (y : Fin N → ℕ) :
    ContinuousOn (fun u ↦ Real.log (net.propensity k y / q k y u)) (Set.Icc 0 T) := by
  rcases eq_or_lt_of_le (net.propensity_nonneg k y) with hlam0 | hlam_pos
  · exact (continuousOn_const (c := 0)).congr fun u _ ↦ by simp [← hlam0]
  · exact ((continuousOn_const (c := net.propensity k y)).div (hq_cont k y) fun u hu ↦
      (hq_pos k y u hu hlam_pos).ne').log fun u hu ↦
      (div_pos hlam_pos (hq_pos k y u hu hlam_pos)).ne'

private lemma continuousOn_deepISJumpFactor {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (q : Fin M → (Fin N → ℕ) → ℝ → ℝ) {T : ℝ} {f : (Fin N → ℕ) → ℝ}
    (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) (hq_cont : ∀ k y, ContinuousOn (q k y) (Set.Icc 0 T))
    (hq_pos : ∀ k y, ∀ s ∈ Set.Icc 0 T, 0 < net.propensity k y → 0 < q k y s)
    (hq_ac : ∀ k y, ∀ s ∈ Set.Icc 0 T, net.propensity k y = 0 → q k y s = 0)
    (k : Fin M) (y : Fin N → ℕ) :
    ContinuousOn (deepISJumpFactor net P X q f T k y) (Set.Icc 0 T) := by
  rcases eq_or_lt_of_le (net.propensity_nonneg k y) with hlam0 | hlam_pos
  · exact (continuousOn_const (c := 0)).congr fun s hs ↦ by
      dsimp only [deepISJumpFactor]
      exact ite_eq_right_iff.mpr fun h ↦ by linarith [hq_ac k y s hs hlam0.symm]
  · refine (((hproc.continuousOn_backwardExpectedOutput hf (displaceState y (net.stoich k)) 0 T
      ).mul ((continuousOn_const (c := net.propensity k y)).div (hq_cont k y) fun s hs ↦
        (hq_pos k y s hs hlam_pos).ne')).sub
      (hproc.continuousOn_backwardExpectedOutput hf y 0 T)).congr fun s hs ↦ ?_
    dsimp only [deepISJumpFactor]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (hq_pos k y s hs hlam_pos)).elim]; rfl

private lemma aesm_pathwiseLikelihoodRatioLeft_at {N M : ℕ} {Ω' : Type*} [MeasurableSpace Ω']
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P_IS : (Fin N → ℕ) → Measure Ω'} {X_IS : ℝ → Ω' → (Fin N → ℕ)}
    {R_IS : Fin M → ℝ → Ω' → ℕ} (hIS : IsInhomogeneousReactionProcess net T q P_IS X_IS R_IS)
    (x : Fin N → ℕ) (hq_cont : ∀ k y, ContinuousOn (q k y) (Set.Icc 0 T))
    (hq_pos : ∀ k y, ∀ s ∈ Set.Icc 0 T, 0 < net.propensity k y → 0 < q k y s)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 T) : AEStronglyMeasurable
      (fun ω ↦ pathwiseLikelihoodRatioLeft net q x (X_IS · ω) (R_IS · · ω) 0 s) (P_IS x) := by
  have : IsProbabilityMeasure (P_IS x) := hIS.isProbabilityMeasure x
  let φ (k' : Fin M) (y : Fin N → ℕ) (u : ℝ) : ℝ := Real.log (net.propensity k' y / q k' y u)
  have hcntL : ∀ k' : Fin M, AEStronglyMeasurable (fun ω ↦ countingIntegralLeft (R_IS k' · ω)
      (fun u ↦ φ k' (rtcPreJumpState net x (R_IS · · ω) u) u) 0 s) (P_IS x) := fun k' ↦ by
    have hc_full : AEStronglyMeasurable (fun ω ↦ countingIntegral (R_IS k' · ω)
        (fun u ↦ φ k' (rtcPreJumpState net x (R_IS · · ω) u) u) 0 s) (P_IS x) := by
      refine aesm_countingIntegral_of_tendsto_left hIS x k' hs.1.le _
        (fun u _ ↦ aesm_rtcPreJumpState_at hIS x u fun y ↦ φ k' y u)
        ((hIS.ae_trajectory x).mono fun ω htraj u hu ↦ ?_)
      have huI : u ∈ Set.Icc 0 T := ⟨hu.1.le, hu.2.trans hs.2⟩
      refine (((continuousOn_logPropensityRatio net q hq_cont hq_pos k'
        (rtcPreJumpState net x (R_IS · · ω) u)).continuousWithinAt huI).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hu.1)
          fun _ ht ↦ ⟨ht.1.le, ht.2.le.trans huI.2⟩))).congr' (eventually_nhdsWithin_iff.mpr ?_)
      filter_upwards [eventually_nhdsWithin_iff.mp
        (rtcPreJumpState_eventuallyEq_left net x htraj.count_mono u)] with t ht htu
      rw [ht htu]
    have hRs : Measurable (fun ω ↦ (R_IS k' s ω : ℝ)) := (measurable_of_countable _).comp
      ((hIS.measurable_count k').comp (measurable_const.prodMk measurable_id))
    have hLs : AEStronglyMeasurable (fun ω ↦ (leftCount (R_IS k' · ω) s : ℝ)) (P_IS x) :=
      ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
        (aesm_leftCount_at hIS x k' s).1).aestronglyMeasurable.congr
        ((aesm_leftCount_at hIS x k' s).2.mono fun _ h ↦ congrArg Nat.cast h)
    have hcj : AEStronglyMeasurable (fun ω ↦ (countingJump (R_IS k' · ω) s : ℝ)) (P_IS x) :=
      (hRs.aestronglyMeasurable.sub hLs).congr ((hIS.ae_trajectory x).mono fun ω htraj ↦ by
        change (R_IS k' s ω : ℝ) - (leftCount (R_IS k' · ω) s : ℝ) =
          (countingJump (R_IS k' · ω) s : ℝ)
        rw [countingJump_apply, Nat.cast_sub (leftCount_le (htraj.count_mono k') s)])
    refine (hc_full.sub (hcj.mul (aesm_rtcPreJumpState_at hIS x s fun y ↦ φ k' y s))).congr
      ((hIS.ae_trajectory x).mono fun ω htraj ↦ ?_)
    change countingIntegral (R_IS k' · ω) _ 0 s - (countingJump (R_IS k' · ω) s : ℝ) * _ = _
    rw [countingIntegral_eq_left_add_jump (htraj.count_mono k') _ hs.1, add_sub_cancel_right]
  have hint_s : ∀ k' : Fin M, AEStronglyMeasurable (fun ω ↦ ∫ u in (0 : ℝ)..s,
      (net.propensity k' (X_IS u ω) - q k' (X_IS u ω) u)) (P_IS x) := fun k' ↦
    aesm_intervalIntegral_prod hs.1.le
      (F := fun u ω ↦ net.propensity k' (X_IS u ω) - q k' (X_IS u ω) u)
      ((aesm_state_comp hIS.measurable_state (fun y _ ↦ net.propensity k' y)
        (fun _ ↦ measurable_const)).sub (aesm_inhomogeneousPropensity hIS x k' hs.2))
  simp_rw [pathwiseLikelihoodRatioLeft_apply]
  exact Real.continuous_exp.comp_aestronglyMeasurable
    ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k' _ ↦ hcntL k').sub
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k' _ ↦ hint_s k'))

private lemma tendsto_left_pathwiseLikelihoodRatioLeft {N M : ℕ} {T : ℝ}
    {net : StochasticReactionNetwork N M} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x : Fin N → ℕ} {X_IS : ℝ → (Fin N → ℕ)} {R_IS : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x X_IS R_IS)
    (hq_cont : ∀ k y, ContinuousOn (q k y) (Set.Icc 0 T)) {s : ℝ} (hs : s ∈ Set.Ioc 0 T) :
    Tendsto (fun t ↦ pathwiseLikelihoodRatioLeft net q x X_IS R_IS 0 t)
      (nhdsWithin s (Set.Iio s)) (𝓝 (pathwiseLikelihoodRatioLeft net q x X_IS R_IS 0 s)) := by
  classical
  simp_rw [pathwiseLikelihoodRatioLeft_apply]
  refine Real.continuous_exp.continuousAt.tendsto.comp (Tendsto.sub
    (tendsto_finsetSum Finset.univ fun k' _ ↦ ?_) (tendsto_finsetSum Finset.univ fun k' _ ↦ ?_))
  · let J_s := (finite_jumpSet_Ioo (htraj.count_mono k') 0 s).toFinset
    let uL := if hJ : J_s.Nonempty then (J_s.max' hJ + s) / 2 else s / 2
    have huL : uL < s := by
      by_cases hJ : J_s.Nonempty
      · simp only [uL, dite_eq_left hJ]
        linarith [((Set.Finite.mem_toFinset _).mp (Finset.max'_mem J_s hJ)).1.2]
      · simp only [uL, dite_eq_right hJ]; linarith [hs.1]
    refine Filter.EventuallyEq.tendsto (by
      filter_upwards [Ioo_mem_nhdsLT huL] with t ht
      rw [countingIntegralLeft_eq_sum_toFinset (htraj.count_mono k'),
        countingIntegralLeft_eq_sum_toFinset (htraj.count_mono k')]
      congr 1; ext u; simp only [Set.Finite.mem_toFinset]
      refine ⟨fun ⟨⟨h0u, hut⟩, hju⟩ ↦ ⟨⟨h0u, hut.trans ht.2⟩, hju⟩, fun ⟨⟨h0u, hus⟩, hju⟩ ↦ ?_⟩
      have hmem : u ∈ J_s := (Set.Finite.mem_toFinset _).mpr ⟨⟨h0u, hus⟩, hju⟩
      have hJ : J_s.Nonempty := ⟨u, hmem⟩; have := Finset.le_max' J_s u hmem
      simp only [uL, dite_eq_left hJ] at ht huL; exact ⟨⟨h0u, by linarith [ht.1, huL]⟩, hju⟩)
  · have hT0 : 0 ≤ T := hs.1.le.trans hs.2
    have h_intOn : IntegrableOn (fun u ↦ net.propensity k' (X_IS u) - q k' (X_IS u) u)
        (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hT0, ← intervalIntegrable_iff_integrableOn_Icc_of_le hT0]
      exact htraj.intervalIntegrable_comp_state le_rfl hT0 le_rfl
        (φ := fun y u ↦ net.propensity k' y - q k' y u) fun y ↦
        (continuousOn_const.sub (hq_cont k' y)).intervalIntegrable_of_Icc hT0
    have hcont := intervalIntegral.continuousOn_primitive_interval h_intOn
    rw [Set.uIcc_of_le hT0] at hcont
    exact (hcont.continuousWithinAt ⟨hs.1.le, hs.2⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hs.1) fun _ ht ↦ ⟨ht.1.le, ht.2.le.trans hs.2⟩))

private lemma aesm_deepISJumpIntegrand {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    {T : ℝ} (hT : 0 ≤ T) {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {P_IS : (Fin N → ℕ) → Measure Ω'}
    {X_IS : ℝ → Ω' → (Fin N → ℕ)} {R_IS : Fin M → ℝ → Ω' → ℕ}
    (hIS : IsInhomogeneousReactionProcess net T q P_IS X_IS R_IS) (x : Fin N → ℕ)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (hq_cont : ∀ k y, ContinuousOn (q k y) (Set.Icc 0 T))
    (hq_pos : ∀ k y, ∀ s ∈ Set.Icc 0 T, 0 < net.propensity k y → 0 < q k y s)
    (hq_ac : ∀ k y, ∀ s ∈ Set.Icc 0 T, net.propensity k y = 0 → q k y s = 0) (k : Fin M) :
    AEStronglyMeasurable (Function.uncurry (deepISJumpIntegrand net P X q f T x X_IS R_IS k))
      ((volume.restrict (Set.Ioc 0 T)).prod (P_IS x)) := by
  let μ_prod := (volume.restrict (Set.Ioc 0 T)).prod (P_IS x)
  have hcnt : ∀ k' : Fin M, AEStronglyMeasurable (fun p : ℝ × Ω' ↦
      if 0 ≤ p.1 ∧ p.1 ≤ T then countingIntegralLeft (R_IS k' · p.2)
        (fun u ↦ Real.log (net.propensity k' (rtcPreJumpState net x (R_IS · · p.2) u) /
          q k' (rtcPreJumpState net x (R_IS · · p.2) u) u)) 0 p.1 else 0) μ_prod := fun k' ↦
    aesm_countingIntegralLeft_state hIS x k' le_rfl hT le_rfl
      (fun y u ↦ Real.log (net.propensity k' y / q k' y u))
      (continuousOn_logPropensityRatio net q hq_cont hq_pos k')
  have hint : ∀ k' : Fin M, AEStronglyMeasurable (fun p : ℝ × Ω' ↦
      if 0 ≤ p.1 ∧ p.1 ≤ T then ∫ u in (0 : ℝ)..p.1,
        (net.propensity k' (X_IS u p.2) - q k' (X_IS u p.2) u) else 0) μ_prod := fun k' ↦
    aesm_intervalIntegral_state hIS x le_rfl hT le_rfl
      (fun y u ↦ net.propensity k' y - q k' y u) fun y ↦ continuousOn_const.sub (hq_cont k' y)
  have hL_aesm : AEStronglyMeasurable (fun p : ℝ × Ω' ↦
      pathwiseLikelihoodRatioLeft net q x (X_IS · p.2) (R_IS · · p.2) 0 p.1) μ_prod := by
    refine (Real.continuous_exp.comp_aestronglyMeasurable
      ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun k' _ ↦ hcnt k').sub
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k' _ ↦ hint k'))).congr
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
        fun p hp ↦ ?_)
    dsimp only; rw [pathwiseLikelihoodRatioLeft_apply]
    have hpIcc : 0 ≤ p.1 ∧ p.1 ≤ T := ⟨hp.1.le, hp.2⟩
    simp only [Pi.sub_apply, ite_eq_left_iff.mpr fun (h : ¬(0 ≤ p.1 ∧ p.1 ≤ T)) ↦ (h hpIcc).elim]
  let Ψ (y : Fin N → ℕ) (s : ℝ) : ℝ :=
    if s ∈ Set.Icc 0 T then deepISJumpFactor net P X q f T k y s else 0
  have hΨ_aesm := aesm_rtcPreJumpState_comp hIS x x (μ := volume.restrict (Set.Ioc 0 T)) Ψ
    fun y ↦ ContinuousOn.measurable_piecewise
      (continuousOn_deepISJumpFactor hproc q hf hq_cont hq_pos hq_ac k y)
      continuousOn_const measurableSet_Icc
  refine (hL_aesm.mul hΨ_aesm).congr ((Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)).mono fun p hp ↦ ?_)
  dsimp only [Function.uncurry, Pi.mul_apply, Ψ]
  rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hp.1.le, hp.2⟩).elim, deepISJumpIntegrand_eq_factor]

private lemma aesm_deepISJumpIntegrand_slice {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P_IS : (Fin N → ℕ) → Measure Ω'} {X_IS : ℝ → Ω' → (Fin N → ℕ)}
    {R_IS : Fin M → ℝ → Ω' → ℕ} (hIS : IsInhomogeneousReactionProcess net T q P_IS X_IS R_IS)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (hq_cont : ∀ k y, ContinuousOn (q k y) (Set.Icc 0 T))
    (hq_pos : ∀ k y, ∀ s ∈ Set.Icc 0 T, 0 < net.propensity k y → 0 < q k y s) (k : Fin M)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 T) :
    AEStronglyMeasurable (deepISJumpIntegrand net P X q f T x X_IS R_IS k s) (P_IS x) :=
  (aesm_pathwiseLikelihoodRatioLeft_at hIS x hq_cont hq_pos hs).mul
    (aesm_rtcPreJumpState_at hIS x s fun y ↦ deepISJumpFactor net P X q f T k y s)

private lemma tendsto_left_deepISJumpIntegrand {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {x : Fin N → ℕ} {f : (Fin N → ℕ) → ℝ}
    (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) (hq_cont : ∀ k y, ContinuousOn (q k y) (Set.Icc 0 T))
    (hq_pos : ∀ k y, ∀ s ∈ Set.Icc 0 T, 0 < net.propensity k y → 0 < q k y s)
    (hq_ac : ∀ k y, ∀ s ∈ Set.Icc 0 T, net.propensity k y = 0 → q k y s = 0)
    {X_IS : ℝ → (Fin N → ℕ)} {R_IS : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x X_IS R_IS) (k : Fin M) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 T) : Tendsto (fun t ↦ deepISJumpIntegrand net P X q f T x
        (fun r _ ↦ X_IS r) (fun k' r _ ↦ R_IS k' r) k t ()) (nhdsWithin s (Set.Iio s))
      (𝓝 (deepISJumpIntegrand net P X q f T x (fun r _ ↦ X_IS r)
        (fun k' r _ ↦ R_IS k' r) k s ())) := by
  have hZ_left := tendsto_left_pathwiseLikelihoodRatioLeft htraj hq_cont hs
  have hΨ_left : Tendsto (fun t ↦ deepISJumpFactor net P X q f T k
      (rtcPreJumpState net x R_IS t) t) (nhdsWithin s (Set.Iio s))
      (𝓝 (deepISJumpFactor net P X q f T k (rtcPreJumpState net x R_IS s) s)) :=
    (((continuousOn_deepISJumpFactor hproc q hf hq_cont hq_pos hq_ac k
      (rtcPreJumpState net x R_IS s)).continuousWithinAt ⟨hs.1.le, hs.2⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hs.1) fun _ ht ↦
        ⟨ht.1.le, ht.2.le.trans hs.2⟩))).congr' (eventually_nhdsWithin_iff.mpr (by
      filter_upwards [eventually_nhdsWithin_iff.mp
        (rtcPreJumpState_eventuallyEq_left net x htraj.count_mono s)] with t ht hts
      rw [ht hts]))
  simpa only [deepISJumpIntegrand_eq_factor] using hZ_left.mul hΨ_left

/-- Unbiasedness of `DeepIS` under boundedness of the left-limit likelihood ratio, jump propensity
ratios, and integrable reaction counts and integrated propensities (`eq:is_unbiased`). -/
theorem deepIS_unbiased_of_bounded {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    {T : ℝ} (hT : 0 ≤ T) {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {P_IS : (Fin N → ℕ) → Measure Ω'}
    {X_IS : ℝ → Ω' → (Fin N → ℕ)} {R_IS : Fin M → ℝ → Ω' → ℕ}
    (hIS : IsInhomogeneousReactionProcess net T q P_IS X_IS R_IS) (x : Fin N → ℕ)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (hq_cont : ∀ k y, ContinuousOn (q k y) (Set.Icc 0 T))
    (hq_pos : ∀ k y, ∀ s ∈ Set.Icc 0 T, 0 < net.propensity k y → 0 < q k y s)
    (hq_ac : ∀ k y, ∀ s ∈ Set.Icc 0 T, net.propensity k y = 0 → q k y s = 0)
    (hL_bdd : ∃ BL : ℝ, ∀ᵐ ω ∂(P_IS x), ∀ s ∈ Set.Icc 0 T,
      pathwiseLikelihoodRatioLeft net q x (X_IS · ω) (R_IS · · ω) 0 s ≤ BL)
    (hratio_bdd : ∃ BR : ℝ, ∀ᵐ ω ∂(P_IS x), ∀ k : Fin M, ∀ s ∈ Set.Ioc 0 T,
      0 < countingJump (R_IS k · ω) s → net.propensity k (rtcPreJumpState net x (R_IS · · ω) s) /
        q k (rtcPreJumpState net x (R_IS · · ω) s) s ≤ BR)
    (hR_int : ∀ k : Fin M, Integrable (fun ω ↦ (R_IS k T ω : ℝ)) (P_IS x))
    (hlam_int : ∀ k : Fin M,
      Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T, net.propensity k (X_IS s ω)) (P_IS x))
    (hq_int : ∀ k : Fin M,
      Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T, q k (X_IS s ω) s) (P_IS x)) :
    Integrable (fun ω ↦ deepIS f (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) T) (P_IS x) ∧
      ∫ ω, deepIS f (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) T ∂(P_IS x) =
        expectedOutput P X x f T := by
  have : IsProbabilityMeasure (P_IS x) := hIS.isProbabilityMeasure x
  obtain ⟨Bf_raw, hBf_raw⟩ := hf; obtain ⟨BL_raw, hBL⟩ := hL_bdd
  obtain ⟨BR_raw, hBR⟩ := hratio_bdd
  let Bf := max Bf_raw 0; let BL := max BL_raw 0; let BR := max BR_raw 0
  have hBf : ∀ y, |f y| ≤ Bf := fun y ↦ (hBf_raw y).trans (le_max_left _ _)
  have hBf0 : 0 ≤ Bf := le_max_right _ _; have hBL0 : 0 ≤ BL := le_max_right _ _
  have hU_bdd := expectedOutput_abs_le hproc hBf
  have hH_meas := aesm_deepISJumpIntegrand hproc hT hIS x ⟨Bf, hBf⟩ hq_cont hq_pos hq_ac
  have hH_left : ∀ k : Fin M, ∀ᵐ ω ∂(P_IS x), ∀ s ∈ Set.Ioc 0 T,
      Tendsto (deepISJumpIntegrand net P X q f T x X_IS R_IS k · ω)
        (nhdsWithin s (Set.Iio s)) (𝓝 (deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω)) :=
    fun k ↦ (hIS.ae_trajectory x).mono fun _ htraj _ hs ↦
      tendsto_left_deepISJumpIntegrand hproc ⟨Bf, hBf⟩ hq_cont hq_pos hq_ac htraj k hs
  have hH_count_meas : ∀ k : Fin M, AEStronglyMeasurable (fun ω ↦ countingIntegral (R_IS k · ω)
      (deepISJumpIntegrand net P X q f T x X_IS R_IS k · ω) 0 T) (P_IS x) := fun k ↦
    aesm_countingIntegral_of_tendsto_left hIS x k hT _
      (fun _ hs ↦ aesm_deepISJumpIntegrand_slice hIS x f hq_cont hq_pos k hs) (hH_left k)
  have hH_count : ∀ k : Fin M, Integrable (fun ω ↦ countingIntegral (R_IS k · ω)
      (fun s ↦ |deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω|) 0 T) (P_IS x) := fun k ↦ by
    have haesm := aesm_countingIntegral_of_tendsto_left hIS x k hT _
      (fun _ hs ↦ (aesm_deepISJumpIntegrand_slice hIS x f hq_cont hq_pos k hs).norm)
      ((hH_left k).mono fun _ hω s hs ↦ (hω s hs).abs)
    refine ((hR_int k).const_mul (BL * (Bf * BR + Bf))).mono' haesm
      (((hIS.ae_trajectory x).and (hBL.and hBR)).mono fun ω ⟨htraj, hL_ω, hR_ω⟩ ↦ ?_)
    have hnn := (countingIntegral_abs_le_nonneg (htraj.count_mono k)
      (deepISJumpIntegrand net P X q f T x X_IS R_IS k · ω) 0 T).2
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
    have h1 := countingIntegral_one (htraj.count_mono k) (htraj.count_right_continuous k) hT
    rw [htraj.count_nonpos k 0 le_rfl, Nat.cast_zero, sub_zero,
      countingIntegral_eq_sum_toFinset (htraj.count_mono k)] at h1
    simp_rw [mul_one] at h1
    have hsum_le : (∑ s ∈ (finite_jumpSet_Ioc (htraj.count_mono k) 0 T).toFinset,
        ↑(countingJump (R_IS k · ω) s) *
          |deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω|) ≤
        ∑ s ∈ (finite_jumpSet_Ioc (htraj.count_mono k) 0 T).toFinset,
          ↑(countingJump (R_IS k · ω) s) * (BL * (Bf * BR + Bf)) := by
      refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Set.Finite.mem_toFinset] at hs; rw [deepISJumpIntegrand_eq_factor, abs_mul]
      have hL_s : |pathwiseLikelihoodRatioLeft net q x (X_IS · ω) (R_IS · · ω) 0 s| ≤ BL := by
        rw [abs_of_pos (by rw [pathwiseLikelihoodRatioLeft_apply]; exact Real.exp_pos _)]
        exact (hL_ω s ⟨hs.1.1.le, hs.1.2⟩).trans (le_max_left _ _)
      let y := rtcPreJumpState net x (R_IS · · ω) s
      have hfactor : |deepISJumpFactor net P X q f T k y s| ≤ Bf * BR + Bf := by
        dsimp only [deepISJumpFactor]; split_ifs with hqp
        · have hr_nn := div_nonneg (net.propensity_nonneg k y) hqp.le
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hr_nn]
          exact add_le_add (mul_le_mul (hU_bdd _ _) ((hR_ω k s hs.1 hs.2).trans (le_max_left _ _))
            hr_nn hBf0) (hU_bdd _ _)
        · rw [abs_zero]; positivity
      exact mul_le_mul hL_s hfactor (abs_nonneg _) hBL0
    exact hsum_le.trans_eq (by rw [← Finset.sum_mul, h1, mul_comm])
  have hH_int : ∀ k : Fin M, Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T, q k (X_IS s ω) s *
      |deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω|) (P_IS x) := fun k ↦ by
    let fswap : Ω' × ℝ → ℝ := fun z ↦ deepISJumpIntegrand net P X q f T x X_IS R_IS k z.2 z.1
    have hswap_k : AEStronglyMeasurable fswap ((P_IS x).prod (volume.restrict (Set.Ioc 0 T))) :=
      (hH_meas k).prod_swap
    refine (((hlam_int k).add (hq_int k)).const_mul (BL * Bf)).mono' (aesm_intervalIntegral_prod
      hT (F := fun s ω ↦ q k (X_IS s ω) s * |deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω|)
      ((aesm_inhomogeneousPropensity hIS x k le_rfl).mul (hH_meas k).norm))
      (((hIS.ae_trajectory x).and (hBL.and (Measure.ae_ae_of_ae_prod hswap_k.ae_eq_mk))).mono
        fun ω ⟨htraj, hL_ω, hH_eq⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hT fun s hs ↦
      mul_nonneg (hIS.propensity_nonneg k _ s hs) (abs_nonneg _))]
    have h_ii_lam : IntervalIntegrable (fun s ↦ net.propensity k (X_IS s ω)) volume 0 T :=
      htraj.intervalIntegrable_comp_state le_rfl hT le_rfl (φ := fun y _ ↦ net.propensity k y)
        fun _ ↦ continuousOn_const.intervalIntegrable
    have h_ii_q : IntervalIntegrable (fun s ↦ q k (X_IS s ω) s) volume 0 T :=
      htraj.intervalIntegrable_comp_state le_rfl hT le_rfl (φ := fun y s ↦ q k y s)
        fun y ↦ (hq_cont k y).intervalIntegrable_of_Icc hT
    have h_ii_rhs := (h_ii_lam.add h_ii_q).const_mul (BL * Bf)
    have hae_pt : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
        q k (X_IS s ω) s * |deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω| ≤
          (BL * Bf) * (net.propensity k (X_IS s ω) + q k (X_IS s ω) s) := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (((ae_restrict_iff' measurableSet_Ioc).mp
        (htraj.rtcPreJumpState_ae_eq le_rfl le_rfl)).mono fun s h_eq hsI ↦ ?_)
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨hsI.1.le, hsI.2⟩
      have hq_nn := hIS.propensity_nonneg k (X_IS s ω) s hs_Icc
      have hL_le : |pathwiseLikelihoodRatioLeft net q x (X_IS · ω) (R_IS · · ω) 0 s| ≤ BL := by
        rw [abs_of_pos (by rw [pathwiseLikelihoodRatioLeft_apply]; exact Real.exp_pos _)]
        exact (hL_ω s hs_Icc).trans (le_max_left _ _)
      rw [deepISJumpIntegrand_eq_factor, abs_mul, h_eq hsI]
      have hq_fac : q k (X_IS s ω) s * |deepISJumpFactor net P X q f T k (X_IS s ω) s| ≤
          Bf * (net.propensity k (X_IS s ω) + q k (X_IS s ω) s) := by
        dsimp only [deepISJumpFactor]; split_ifs with hqp
        · let y := X_IS s ω
          rw [← abs_of_nonneg hq_nn, ← abs_mul, abs_of_nonneg hq_nn,
            show q k y s * (expectedOutput P X (displaceState y (net.stoich k)) f (T - s) *
              (net.propensity k y / q k y s) - expectedOutput P X y f (T - s)) =
              expectedOutput P X (displaceState y (net.stoich k)) f (T - s) *
                net.propensity k y - expectedOutput P X y f (T - s) * q k y s by
              rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hqp.ne', mul_comm (q k y s)]]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (net.propensity_nonneg k _), abs_of_nonneg hq_nn]
          nlinarith [hU_bdd (displaceState y (net.stoich k)) (T - s), hU_bdd y (T - s),
            net.propensity_nonneg k y]
        · rw [abs_zero, mul_zero]
          exact mul_nonneg hBf0 (add_nonneg (net.propensity_nonneg k _) hq_nn)
      exact (by ring : q k (X_IS s ω) s * (_ * _) = _ * (q k (X_IS s ω) s * _)).trans_le
        ((mul_le_mul hL_le hq_fac (mul_nonneg hq_nn (abs_nonneg _)) hBL0).trans_eq (by ring))
    have h_ii_lhs : IntervalIntegrable (fun s ↦ q k (X_IS s ω) s *
        |deepISJumpIntegrand net P X q f T x X_IS R_IS k s ω|) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp h_ii_rhs).mono'
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp h_ii_q).aestronglyMeasurable.mul
          ((continuous_abs.stronglyMeasurable.comp_measurable
            (hswap_k.stronglyMeasurable_mk.measurable.comp
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable.congr
            (hH_eq.mono fun _ hs ↦ congrArg abs hs.symm))) ?_
      filter_upwards [hae_pt, (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun s hs ↦
          hIS.propensity_nonneg k (X_IS s ω) s ⟨hs.1.le, hs.2⟩)] with s hpt hq_nn
      rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq_nn (abs_nonneg _))]
    refine (intervalIntegral.integral_mono_ae_restrict hT h_ii_lhs h_ii_rhs
      (by rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc])).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h_ii_lam h_ii_q]; rfl
  exact deepIS_unbiased_of_integrable hproc hT hIS x ⟨Bf, hBf⟩ hq_pos hq_ac hH_meas
    hH_count_meas hH_count hH_int

/-- Unbiasedness of `DeepIS` with tilted propensities `isPropensity net uHat tildeF k y (T - s)`
and `deepISLikelihood` (`eq:is_unbiased`). -/
theorem deepIS_unbiased {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    {T : ℝ} (hT : 0 ≤ T) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (tildeF : (Fin N → ℕ) → ℝ) {P_IS : (Fin N → ℕ) → Measure Ω'} {X_IS : ℝ → Ω' → (Fin N → ℕ)}
    {R_IS : Fin M → ℝ → Ω' → ℕ} (hIS : IsInhomogeneousReactionProcess net T
      (fun k y s ↦ isPropensity net uHat tildeF k y (T - s)) P_IS X_IS R_IS) (x : Fin N → ℕ)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (hu_pos : ∀ y, ∀ τ ∈ Set.Icc 0 T, 0 < uHat y tildeF τ)
    (hu_cont : ∀ y, ContinuousOn (fun τ ↦ uHat y tildeF τ) (Set.Icc 0 T))
    (hL_bdd : ∃ BL : ℝ, ∀ᵐ ω ∂(P_IS x), ∀ s ∈ Set.Icc 0 T, pathwiseLikelihoodRatioLeft net
      (fun k y u ↦ isPropensity net uHat tildeF k y (T - u)) x (X_IS · ω) (R_IS · · ω) 0 s ≤ BL)
    (hratio_bdd : ∃ BR : ℝ, ∀ᵐ ω ∂(P_IS x), ∀ k : Fin M, ∀ s ∈ Set.Ioc 0 T,
      0 < countingJump (R_IS k · ω) s → net.propensity k (rtcPreJumpState net x (R_IS · · ω) s) /
        isPropensity net uHat tildeF k (rtcPreJumpState net x (R_IS · · ω) s) (T - s) ≤ BR)
    (hR_int : ∀ k : Fin M, Integrable (fun ω ↦ (R_IS k T ω : ℝ)) (P_IS x))
    (hlam_int : ∀ k : Fin M,
      Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T, net.propensity k (X_IS s ω)) (P_IS x))
    (hq_int : ∀ k : Fin M, Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T,
      isPropensity net uHat tildeF k (X_IS s ω) (T - s)) (P_IS x)) :
    Integrable (fun ω ↦ deepIS f (X_IS · ω)
        (fun t ↦ deepISLikelihood net uHat tildeF x (X_IS · ω) (R_IS · · ω) t T) T) (P_IS x) ∧
      ∫ ω, deepIS f (X_IS · ω)
        (fun t ↦ deepISLikelihood net uHat tildeF x (X_IS · ω) (R_IS · · ω) t T) T ∂(P_IS x) =
        expectedOutput P X x f T := by
  have hsub : Set.MapsTo (fun s : ℝ ↦ T - s) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun _ hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
  have hq_cont : ∀ k y, ContinuousOn (fun s ↦ isPropensity net uHat tildeF k y (T - s))
      (Set.Icc 0 T) := fun k y ↦ by
    have hcomp (z) : ContinuousOn (fun s ↦ uHat z tildeF (T - s)) (Set.Icc 0 T) :=
      (hu_cont z).comp (continuous_const.sub continuous_id).continuousOn hsub
    refine (((hcomp (displaceState y (net.stoich k))).div (hcomp y) fun s hs ↦
      (hu_pos y _ (hsub hs)).ne').mul (continuousOn_const (c := net.propensity k y))).congr
      fun s hs ↦ by rw [isPropensity_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (hu_pos y _ (hsub hs)).ne']; rfl
  have hq_pos : ∀ k y, ∀ s ∈ Set.Icc 0 T, 0 < net.propensity k y →
      0 < isPropensity net uHat tildeF k y (T - s) := fun k y s hs hl ↦ by
    rw [isPropensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (hu_pos y _ (hsub hs)).ne']
    exact mul_pos (div_pos (hu_pos _ _ (hsub hs)) (hu_pos y _ (hsub hs))) hl
  simpa only [deepISLikelihood_def] using deepIS_unbiased_of_bounded hproc hT hIS x hf hq_cont
    hq_pos (fun k y s _ hlam ↦ by simp [isPropensity_apply, hlam]) hL_bdd hratio_bdd
    hR_int hlam_int hq_int

/-- Exact zero-variance optimality of `DeepIS` (`eq:is_unbiased`, `eq:288`): when `q` equals the
exact Doob `h`-transform propensity induced by `U(·, f, T - ·)` for a bounded strictly positive
observable `f`, a single `DeepIS` sample recovers `U(x, f, T)` almost surely and has zero
variance. -/
theorem deepIS_exact_zero_variance {N M : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    {T : ℝ} (hT : 0 ≤ T) {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {P_IS : (Fin N → ℕ) → Measure Ω'}
    {X_IS : ℝ → Ω' → (Fin N → ℕ)} {R_IS : Fin M → ℝ → Ω' → ℕ}
    (hIS : IsInhomogeneousReactionProcess net T q P_IS X_IS R_IS) (x : Fin N → ℕ)
    {f : (Fin N → ℕ) → ℝ} (hf_bdd : ∃ B : ℝ, ∀ y, |f y| ≤ B) (hf_pos : ∀ y, 0 < f y)
    (hq : ∀ k y, ∀ s ∈ Set.Icc 0 T,
      q k y s = isPropensity net (fun z g τ ↦ expectedOutput P X z g τ) f k y (T - s)) :
    ((fun ω ↦ deepIS f (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) T) =ᵐ[P_IS x]
        fun _ ↦ expectedOutput P X x f T) ∧
      Integrable (fun ω ↦ deepIS f (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) T) (P_IS x) ∧
      ∫ ω, deepIS f (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) T ∂(P_IS x) =
        expectedOutput P X x f T ∧
      ProbabilityTheory.variance (fun ω ↦ deepIS f (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) T)
        (P_IS x) = 0 := by
  have : IsProbabilityMeasure (P_IS x) := hIS.isProbabilityMeasure x
  have hae : (fun ω ↦ deepIS f (X_IS · ω)
      (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) T) =ᵐ[P_IS x]
      fun _ ↦ expectedOutput P X x f T := (hIS.ae_trajectory x).mono fun ω htraj ↦ by
    have hqStar : ∀ k y, ∀ s ∈ Set.Icc 0 T, q k y s = shiftRatio (net.stoich k)
        (fun z ↦ expectedOutput P X z f (T - s)) y * net.propensity k y := fun k y s hs ↦ by
      have hpos := hproc.expectedOutput_pos hf_bdd hf_pos y (T - s)
      rw [hq k y s hs, isPropensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne',
        shiftRatio_apply]
    have hid := hproc.optimalIS_pathwise_identity htraj le_rfl hT le_rfl hf_bdd hf_pos hqStar
    rw [htraj.state_nonpos 0 le_rfl, sub_zero] at hid; dsimp only; rw [deepIS_apply, ← hid]
  exact ⟨hae, (integrable_const _).congr hae.symm,
    by rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul],
    by rw [variance_congr hae, variance_fun_const]⟩

end DeepIS

/-! ### 2. SSA with Deep Control Variates (`DeepCV`) and Transition-Kernel `DeepCV` -/

section DeepCV

/-- Deep Control Variates (DeepCV) auxiliary control variate `Z_η^{CV}(f, t, T)`
(`eq:covariate_mean`, `eq:z_cv_methods`). -/
noncomputable def deepCVControl {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ) (t T : ℝ) : ℝ :=
  ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
    (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ uHat y f (T - s)) (rtcPreJumpState net x₀ R s))
    0 t

/-- Definitional expansion of `deepCVControl`. -/
theorem deepCVControl_def {N M : ℕ} (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ) : (fun t ↦ deepCVControl net x₀ X R uHat f t T) = fun t ↦
      ∑ k : Fin M, compensatedIntegral (R k) (fun s ↦ net.propensity k (X s))
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ uHat y f (T - s))
          (rtcPreJumpState net x₀ R s)) 0 t := by rfl

/-- Pointwise evaluation rule for `deepCVControl`. -/
@[simp] theorem deepCVControl_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ) (t T : ℝ) :
    deepCVControl net x₀ X R uHat f t T = ∑ k : Fin M, compensatedIntegral (R k)
      (fun s ↦ net.propensity k (X s)) (fun s ↦ shiftDiff (net.stoich k)
        (fun y ↦ uHat y f (T - s)) (rtcPreJumpState net x₀ R s)) 0 t := by rfl

/-- At `t = 0`, `deepCVControl` vanishes identically. -/
theorem deepCVControl_zero {N M : ℕ} (net : StochasticReactionNetwork N M) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ) : deepCVControl net x₀ X R uHat f 0 T = 0 := by
  simp [deepCVControl_apply]

/-- Deep Control Variates (DeepCV) estimator `E_η^{CV}(f, tildeF, t, T) = f(X(t)) - ρ Z^{CV}`
(`eq:1542`, `eq:295`). -/
noncomputable def deepCV {N M : ℕ} (net : StochasticReactionNetwork N M)
    (f tildeF : (Fin N → ℕ) → ℝ) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (rho t T : ℝ) : ℝ :=
  f (X t) - rho * deepCVControl net x₀ X R uHat tildeF t T

/-- Definitional expansion of `deepCV`. -/
theorem deepCV_def {N M : ℕ} (net : StochasticReactionNetwork N M) (f tildeF : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (x₀ : Fin N → ℕ)
    (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (rho t T : ℝ) :
    deepCV net f tildeF uHat x₀ X R rho t T =
      f (X t) - rho * deepCVControl net x₀ X R uHat tildeF t T := by rfl

/-- Pointwise evaluation rule for `deepCV`. -/
@[simp] theorem deepCV_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (f tildeF : (Fin N → ℕ) → ℝ) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (rho t T : ℝ) :
    deepCV net f tildeF uHat x₀ X R rho t T =
      f (X t) - rho * deepCVControl net x₀ X R uHat tildeF t T := by rfl

/-- Integrability and zero-mean property of `deepCVControl` for any bounded measurable
approximator `uHat · tildeF`. -/
theorem IsReactionProcess.integrable_and_integral_deepCVControl {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (x : Fin N → ℕ) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (tildeF : (Fin N → ℕ) → ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (hu_meas : ∀ y, Measurable (fun τ ↦ uHat y tildeF τ))
    (hu_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc (T - t) T, |uHat y tildeF τ| ≤ Bu) :
    Integrable (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T) (P x) ∧
      ∫ ω, deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T ∂(P x) = 0 := by
  obtain ⟨Bu, hBu⟩ := hu_bdd
  have hterm : ∀ k : Fin M,
      Integrable (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ uHat y tildeF (T - s))
          (rtcPreJumpState net x (R · · ω) s)) 0 t) (P x) ∧
      ∫ ω, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ uHat y tildeF (T - s))
          (rtcPreJumpState net x (R · · ω) s)) 0 t ∂(P x) = 0 := fun k ↦ by
    let Φ (y : Fin N → ℕ) (s : ℝ) := shiftDiff (net.stoich k) (fun z ↦ uHat z tildeF (T - s)) y
    have hΦ_meas : ∀ y, Measurable (Φ y) := fun y ↦ by
      simp only [Φ, shiftDiff_apply]
      exact ((hu_meas _).comp (measurable_const.sub measurable_id)).sub
        ((hu_meas y).comp (measurable_const.sub measurable_id))
    have hΦ_bdd : ∃ B : ℝ, ∀ y, ∀ s ∈ Set.Icc 0 t, |Φ y s| ≤ B := ⟨2 * Bu, fun y s hs ↦ by
      have hsI : T - s ∈ Set.Icc (T - t) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      dsimp only [Φ]; rw [shiftDiff_apply]
      have h1 := hBu (displaceState y (net.stoich k)) _ hsI; have h2 := hBu y _ hsI
      exact (abs_sub _ _).trans (by linarith)⟩
    exact ⟨hproc.integrable_compensatedIntegral_state x k le_rfl ht Φ hΦ_meas hΦ_bdd,
      hproc.integral_compensated_state_eq_zero x k le_rfl ht Φ hΦ_meas hΦ_bdd⟩
  simp_rw [deepCVControl_apply]
  refine ⟨MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hterm k).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hterm k).1]
  simp_rw [fun k ↦ (hterm k).2, Finset.sum_const_zero]

/-- Unbiasedness of `DeepCV` (`eq:300`) for arbitrary `f`, `tildeF`, `rho`, and `0 ≤ t`. -/
theorem deepCV_unbiased {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (x : Fin N → ℕ) {f tildeF : (Fin N → ℕ) → ℝ} (hf : ∃ Bf : ℝ, ∀ y, |f y| ≤ Bf)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (rho : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (hu_meas : ∀ y, Measurable (fun τ ↦ uHat y tildeF τ))
    (hu_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc (T - t) T, |uHat y tildeF τ| ≤ Bu) :
    Integrable (fun ω ↦ deepCV net f tildeF uHat x (X · ω) (R · · ω) rho t T) (P x) ∧
      ∫ ω, deepCV net f tildeF uHat x (X · ω) (R · · ω) rho t T ∂(P x) =
        expectedOutput P X x f t := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x; obtain ⟨Bf, hBf⟩ := hf
  have hf_int : Integrable (fun ω ↦ f (X t ω)) (P x) := Integrable.of_bound
    ((measurable_of_countable f).comp (hproc.measurable_state_at t)).aestronglyMeasurable Bf
    (Filter.Eventually.of_forall fun _ ↦ hBf _)
  obtain ⟨hZ_int, hZ_zero⟩ :=
    hproc.integrable_and_integral_deepCVControl x uHat tildeF ht T hu_meas hu_bdd
  simp_rw [deepCV_apply]; refine ⟨hf_int.sub (hZ_int.const_mul rho), ?_⟩
  rw [integral_sub hf_int (hZ_int.const_mul rho), integral_const_mul, hZ_zero, mul_zero,
    sub_zero, ← expectedOutput_apply]

private lemma continuousOn_and_bdd_shiftDiff {N M : ℕ} (net : StochasticReactionNetwork N M)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ) {t : ℝ} (T : ℝ)
    (hu_cont : ∀ y, ContinuousOn (fun τ ↦ uHat y f τ) (Set.Icc (T - t) T))
    (hu_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc (T - t) T, |uHat y f τ| ≤ Bu) :
    (∀ k y, ContinuousOn
        (fun s ↦ shiftDiff (net.stoich k) (fun z ↦ uHat z f (T - s)) y) (Set.Icc 0 t)) ∧
      ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc 0 t,
        |shiftDiff (net.stoich k) (fun z ↦ uHat z f (T - s)) y| ≤ B := by
  obtain ⟨Bu, hBu⟩ := hu_bdd
  have hsub : Set.MapsTo (fun s : ℝ ↦ T - s) (Set.Icc 0 t) (Set.Icc (T - t) T) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun k y ↦ ?_, ⟨2 * Bu, fun k y s hs ↦ ?_⟩⟩
  · simp only [shiftDiff_apply]
    exact ((hu_cont _).comp (continuous_const.sub continuous_id).continuousOn hsub).sub
      ((hu_cont y).comp (continuous_const.sub continuous_id).continuousOn hsub)
  · rw [shiftDiff_apply]
    have h1 := hBu (displaceState y (net.stoich k)) _ (hsub hs); have h2 := hBu y _ (hsub hs)
    exact (abs_sub _ _).trans (by linarith)

private lemma memLp_deepCVControl {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (x : Fin N → ℕ) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (tildeF : (Fin N → ℕ) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (hu_cont : ∀ y, ContinuousOn (fun τ ↦ uHat y tildeF τ) (Set.Icc (T - t) T))
    (hu_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc (T - t) T, |uHat y tildeF τ| ≤ Bu) :
    MemLp (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T) 2 (P x) := by
  obtain ⟨hH_cont, hH_bdd⟩ := continuousOn_and_bdd_shiftDiff net uHat tildeF T hu_cont hu_bdd
  simpa only [deepCVControl_apply] using
    hproc.memLp_compensatedIntegral_sum x le_rfl ht _ hH_cont hH_bdd

private lemma memLp_obs {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X : ℝ → Ω → (Fin N → ℕ)} (hX : ∀ t, Measurable (X t)) (t : ℝ)
    {f : (Fin N → ℕ) → ℝ} (hf : ∃ Bf : ℝ, ∀ y, |f y| ≤ Bf) : MemLp (fun ω ↦ f (X t ω)) 2 μ := by
  obtain ⟨Bf, hBf⟩ := hf
  exact MemLp.of_bound ((measurable_of_countable f).comp (hX t)).aestronglyMeasurable Bf
    (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hBf _)

/-- Variance decomposition of the `DeepCV` estimator (`eq:var_cv_estimator`). -/
theorem deepCV_variance_eq {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (x : Fin N → ℕ) {f tildeF : (Fin N → ℕ) → ℝ} (hf : ∃ Bf : ℝ, ∀ y, |f y| ≤ Bf)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (rho : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (hu_cont : ∀ y, ContinuousOn (fun τ ↦ uHat y tildeF τ) (Set.Icc (T - t) T))
    (hu_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc (T - t) T, |uHat y tildeF τ| ≤ Bu) :
    ProbabilityTheory.variance (fun ω ↦ deepCV net f tildeF uHat x (X · ω) (R · · ω) rho t T)
        (P x) = varianceOutput P X x f t + rho ^ 2 * ProbabilityTheory.variance
          (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T) (P x) -
        2 * rho * ProbabilityTheory.covariance (fun ω ↦ f (X t ω))
          (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T) (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hF := memLp_obs (P x) hproc.measurable_state_at t hf
  have hZ := memLp_deepCVControl hproc x uHat tildeF ht T hu_cont hu_bdd
  simp only [deepCV_apply]
  rw [variance_fun_sub hF (hZ.const_mul rho), variance_const_mul,
    covariance_const_mul_right, varianceOutput_apply]; ring

/-- Optimal variance-minimizing control-variate coefficient `ρ*` (`eq:optimal_rho`). -/
noncomputable def deepCVOptimalRho {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω)
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ) (f tildeF : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (x : Fin N → ℕ) (t T : ℝ) : ℝ :=
  ProbabilityTheory.covariance (fun ω ↦ f (X t ω))
      (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T) (P x) /
    ProbabilityTheory.variance
      (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T) (P x)

/-- Definitional expansion of `deepCVOptimalRho`. -/
theorem deepCVOptimalRho_def {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (net : StochasticReactionNetwork N M) (P : (Fin N → ℕ) → Measure Ω)
    (X : ℝ → Ω → (Fin N → ℕ)) (R : Fin M → ℝ → Ω → ℕ) (f tildeF : (Fin N → ℕ) → ℝ)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (x : Fin N → ℕ) (t T : ℝ) :
    deepCVOptimalRho net P X R f tildeF uHat x t T =
      ProbabilityTheory.covariance (fun ω ↦ f (X t ω))
          (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T) (P x) /
        ProbabilityTheory.variance
          (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T) (P x) := by rfl

/-- Variance optimality of `deepCVOptimalRho`: using `ρ*` minimizes the `DeepCV` variance over all
`ρ : ℝ` (including both `Var(Z) > 0` and `Var(Z) = 0`) and never exceeds `Var(f(X(t)))`
(`eq:optimal_rho`). -/
theorem deepCV_variance_optimal_le {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (x : Fin N → ℕ) {f tildeF : (Fin N → ℕ) → ℝ} (hf : ∃ Bf : ℝ, ∀ y, |f y| ≤ Bf)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (hu_cont : ∀ y, ContinuousOn (fun τ ↦ uHat y tildeF τ) (Set.Icc (T - t) T))
    (hu_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc (T - t) T, |uHat y tildeF τ| ≤ Bu) (ρ : ℝ) :
    ProbabilityTheory.variance (fun ω ↦ deepCV net f tildeF uHat x (X · ω) (R · · ω)
        (deepCVOptimalRho net P X R f tildeF uHat x t T) t T) (P x) ≤
      ProbabilityTheory.variance
        (fun ω ↦ deepCV net f tildeF uHat x (X · ω) (R · · ω) ρ t T) (P x) ∧
      ProbabilityTheory.variance (fun ω ↦ deepCV net f tildeF uHat x (X · ω) (R · · ω)
        (deepCVOptimalRho net P X R f tildeF uHat x t T) t T) (P x) ≤
      varianceOutput P X x f t := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  let Z : Ω → ℝ := fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T
  let F : Ω → ℝ := fun ω ↦ f (X t ω)
  let ρStar := deepCVOptimalRho net P X R f tildeF uHat x t T
  have hZ_mem := memLp_deepCVControl hproc x uHat tildeF ht T hu_cont hu_bdd
  have hopt : ∀ r : ℝ, ProbabilityTheory.variance
        (fun ω ↦ deepCV net f tildeF uHat x (X · ω) (R · · ω) ρStar t T) (P x) ≤
      ProbabilityTheory.variance
        (fun ω ↦ deepCV net f tildeF uHat x (X · ω) (R · · ω) r t T) (P x) := fun r ↦ by
    rw [deepCV_variance_eq hproc x hf uHat ρStar ht T hu_cont hu_bdd,
      deepCV_variance_eq hproc x hf uHat r ht T hu_cont hu_bdd]
    change varianceOutput P X x f t + ρStar ^ 2 * Var[Z; P x] - 2 * ρStar * cov[F, Z; P x] ≤
      varianceOutput P X x f t + r ^ 2 * Var[Z; P x] - 2 * r * cov[F, Z; P x]
    rcases eq_or_lt_of_le (variance_nonneg Z (P x)) with hZ0 | hZpos
    · have hcov0 : cov[F, Z; P x] = 0 := by
        rw [covariance]; exact integral_eq_zero_of_ae
          ((ae_eq_integral_of_variance_eq_zero hZ_mem hZ0.symm).mono fun _ hω ↦ by
            dsimp only [Z] at hω ⊢; rw [hω, sub_self, mul_zero]; rfl)
      rw [← hZ0, hcov0]; simp
    · have hcov : cov[F, Z; P x] = ρStar * Var[Z; P x] := by
        dsimp only [ρStar, F, Z] at hZpos ⊢; rw [deepCVOptimalRho_def]; field_simp [hZpos.ne']
      nlinarith [mul_nonneg (sq_nonneg (r - ρStar)) hZpos.le,
        (by rw [hcov]; ring : varianceOutput P X x f t + r ^ 2 * Var[Z; P x] -
          2 * r * cov[F, Z; P x] - (varianceOutput P X x f t + ρStar ^ 2 * Var[Z; P x] -
          2 * ρStar * cov[F, Z; P x]) = (r - ρStar) ^ 2 * Var[Z; P x])]
  refine ⟨hopt ρ, ?_⟩
  have h0 := hopt 0
  rwa [show (fun ω ↦ deepCV net f tildeF uHat x (X · ω) (R · · ω) 0 t T) =
    fun ω ↦ f (X t ω) from funext fun _ ↦ by simp [deepCV_apply], ← varianceOutput_apply] at h0

/-- Variance of the `DeepCV` control variate (`eq:var_z`, Brémaud–Watanabe isometry). -/
theorem deepCV_control_variance_eq {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (x : Fin N → ℕ) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (f : (Fin N → ℕ) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (hu_cont : ∀ y, ContinuousOn (fun τ ↦ uHat y f τ) (Set.Icc (T - t) T))
    (hu_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc (T - t) T, |uHat y f τ| ≤ Bu) :
    ProbabilityTheory.variance (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat f t T)
        (P x) = ∫ ω, (∫ s in (0 : ℝ)..t, ∑ k : Fin M,
        (shiftDiff (net.stoich k) (fun z ↦ uHat z f (T - s)) (X s ω)) ^ 2 *
          net.propensity k (X s ω)) ∂(P x) := by
  obtain ⟨hH_cont, hH_bdd⟩ := continuousOn_and_bdd_shiftDiff net uHat f T hu_cont hu_bdd
  simp_rw [deepCVControl_apply]
  rw [hproc.variance_compensatedIntegral_sum x le_rfl ht _ hH_cont hH_bdd]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ intervalIntegral.integral_congr
    fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Covariance between `f(X(t))` and `deepCVControl` (`eq:covar_x_z`). -/
theorem deepCV_covariance_eq {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (x : Fin N → ℕ) {f tildeF : (Fin N → ℕ) → ℝ} (hf : ∃ Bf : ℝ, ∀ y, |f y| ≤ Bf)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (hu_cont : ∀ y, ContinuousOn (fun τ ↦ uHat y tildeF τ) (Set.Icc (T - t) T))
    (hu_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc (T - t) T, |uHat y tildeF τ| ≤ Bu) :
    ProbabilityTheory.covariance (fun ω ↦ f (X t ω))
        (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat tildeF t T) (P x) =
      ∫ ω, (∫ s in (0 : ℝ)..t, ∑ k : Fin M,
        shiftDiff (net.stoich k) (fun z ↦ expectedOutput P X z f (t - s)) (X s ω) *
          shiftDiff (net.stoich k) (fun z ↦ uHat z tildeF (T - s)) (X s ω) *
          net.propensity k (X s ω)) ∂(P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x; obtain ⟨Bf, hBf⟩ := hf
  let H (k : Fin M) (y) (s) :=
    shiftDiff (net.stoich k) (fun z ↦ expectedOutput P X z f (t - s)) y
  let G (k : Fin M) (y) (s) := shiftDiff (net.stoich k) (fun z ↦ uHat z tildeF (T - s)) y
  have hH_cont : ∀ k y, ContinuousOn (H k y) (Set.Icc 0 t) := fun k y ↦ by
    simp only [H, shiftDiff_apply]
    exact (hproc.continuousOn_backwardExpectedOutput ⟨Bf, hBf⟩ _ 0 t).sub
      (hproc.continuousOn_backwardExpectedOutput ⟨Bf, hBf⟩ y 0 t)
  have hH_bdd : ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc 0 t, |H k y s| ≤ B := ⟨2 * Bf, fun k y s _ ↦ by
    simp only [H, shiftDiff_apply]
    exact (abs_sub _ _).trans (by
      linarith [expectedOutput_abs_le hproc hBf (displaceState y (net.stoich k)) (t - s),
        expectedOutput_abs_le hproc hBf y (t - s)])⟩
  obtain ⟨hG_cont, hG_bdd⟩ := continuousOn_and_bdd_shiftDiff net uHat tildeF T hu_cont hu_bdd
  let M_U : Ω → ℝ := fun ω ↦ ∑ k : Fin M, compensatedIntegral (R k · ω)
    (fun s ↦ net.propensity k (X s ω)) (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) 0 t
  have hM_U_int : Integrable M_U (P x) :=
    (hproc.memLp_compensatedIntegral_sum x le_rfl ht H hH_cont hH_bdd).integrable one_le_two
  have hfc : (fun ω ↦ f (X t ω)) =ᵐ[P x] fun ω ↦ expectedOutput P X x f t + M_U ω := by
    filter_upwards [hproc.ae_trajectory x, hproc.pathwise_fc_mean x le_rfl ht f ⟨Bf, hBf⟩]
      with _ htraj hpath
    dsimp only [M_U, H]; rwa [htraj.state_nonpos 0 le_rfl, sub_zero] at hpath
  rw [covariance_congr_left hfc, covariance_const_add_left hM_U_int]
  simp_rw [deepCVControl_apply]
  rw [hproc.covariance_compensatedIntegral_sum x le_rfl ht H G hH_cont hG_cont hH_bdd hG_bdd]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ intervalIntegral.integral_congr
    fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp only [H, G]; ring)

private lemma intervalIntegrable_propensity_mul_rtc {N M : ℕ}
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {x : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectoryOn net T q x X R) (hT : 0 ≤ T)
    (Φ : Fin M → (Fin N → ℕ) → ℝ → ℝ) (hΦ : ∀ k y, ContinuousOn (Φ k y) (Set.Icc 0 T))
    (k : Fin M) : IntervalIntegrable (fun s ↦ net.propensity k (X s) *
      Φ k (rtcPreJumpState net x R s) s) volume 0 T := by
  refine (htraj.intervalIntegrable_comp_state le_rfl hT le_rfl (φ := fun y s ↦
    net.propensity k y * Φ k y s) fun y ↦ (continuousOn_const.mul (hΦ k y)
      ).intervalIntegrable_of_Icc hT).congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr ?_)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
    (htraj.rtcPreJumpState_ae_eq le_rfl le_rfl)] with s hs hsI
  rw [Set.uIoc_of_le hT] at hsI; rw [hs hsI]

/-- Exact zero-variance optimality of `DeepCV` (`eq:305`, `eq:zero_variance`): when `uHat · f`
matches the exact expected output `U(·, f, ·)` on `[0, T]`, a single sample recovers `U(x, f, T)`
almost surely, the estimator variance vanishes, `Var(Z) = Cov(f(X(T)), Z) = Var(f(X(T)))`, and
`ρ* = 1` whenever `Var(Z) ≠ 0`. -/
theorem deepCV_exact_zero_variance {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (x : Fin N → ℕ) {f : (Fin N → ℕ) → ℝ} (hf : ∃ Bf : ℝ, ∀ y, |f y| ≤ Bf)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ y, ∀ τ ∈ Set.Icc 0 T, uHat y f τ = expectedOutput P X y f τ) :
    ((fun ω ↦ deepCV net f f uHat x (X · ω) (R · · ω) 1 T T) =ᵐ[P x]
        fun _ ↦ expectedOutput P X x f T) ∧
      ProbabilityTheory.variance (fun ω ↦ deepCV net f f uHat x (X · ω) (R · · ω) 1 T T)
        (P x) = 0 ∧
      ProbabilityTheory.variance (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat f T T)
        (P x) = varianceOutput P X x f T ∧
      ProbabilityTheory.covariance (fun ω ↦ f (X T ω))
        (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat f T T) (P x) =
        varianceOutput P X x f T ∧
      (ProbabilityTheory.variance (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat f T T)
        (P x) ≠ 0 → deepCVOptimalRho net P X R f f uHat x T T = 1) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x; obtain ⟨Bf, hBf⟩ := hf
  have hsub_T : Set.MapsTo (fun τ : ℝ ↦ T - τ) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun _ hτ ↦ ⟨sub_nonneg.mpr hτ.2, sub_le_self T hτ.1⟩
  have hu_sub : ∀ s ∈ Set.Icc 0 T, ∀ z,
      uHat z f (T - s) = expectedOutput P X z f (T - s) := fun s hs z ↦ hu z _ (hsub_T hs)
  have hae : (fun ω ↦ deepCV net f f uHat x (X · ω) (R · · ω) 1 T T) =ᵐ[P x]
      fun _ ↦ expectedOutput P X x f T := by
    filter_upwards [hproc.ae_trajectory x, hproc.pathwise_fc_mean x le_rfl hT f ⟨Bf, hBf⟩]
      with ω htraj hpath
    rw [htraj.state_nonpos 0 le_rfl, sub_zero] at hpath
    have hZ_eq : deepCVControl net x (X · ω) (R · · ω) uHat f T T =
        ∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
          (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ expectedOutput P X y f (T - s))
            (rtcPreJumpState net x (R · · ω) s)) 0 T := by
      rw [deepCVControl_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [compensatedIntegral_apply]; congr 1
      · simp_rw [countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
        exact Finset.sum_congr rfl fun s hs ↦ by
          rw [Set.Finite.mem_toFinset] at hs
          simp only [shiftDiff_apply, hu_sub s ⟨hs.1.1.le, hs.1.2⟩]
      · exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hT] at hs; simp only [shiftDiff_apply, hu_sub s hs]
    rw [deepCV_apply, one_mul, hZ_eq]; linarith
  have hu_cont : ∀ y, ContinuousOn (fun τ ↦ uHat y f τ) (Set.Icc (T - T) T) := fun y ↦ by
    rw [sub_self]
    exact ((hproc.continuousOn_backwardExpectedOutput ⟨Bf, hBf⟩ y 0 T).comp
      (continuous_const.sub continuous_id).continuousOn hsub_T).congr fun τ hτ ↦ by
        simp only [hu y τ hτ, Function.comp_def, Pi.sub_apply, id_eq, sub_sub_cancel]
  have hu_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc (T - T) T, |uHat y f τ| ≤ Bu := ⟨Bf, fun y τ hτ ↦ by
    rw [sub_self] at hτ; rw [hu y τ hτ]; exact expectedOutput_abs_le hproc hBf y τ⟩
  have hswap : (∫ ω, (∫ s in (0 : ℝ)..T, ∑ k : Fin M, (shiftDiff (net.stoich k)
        (fun z ↦ expectedOutput P X z f (T - s)) (X s ω)) ^ 2 *
        net.propensity k (X s ω)) ∂(P x)) = varianceOutput P X x f T := by
    rw [hproc.varianceOutput_eq_expected_integral x hT ⟨Bf, hBf⟩]
    refine integral_congr_ae ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
    dsimp only; rw [intervalIntegral.integral_finsetSum fun k _ ↦ (htraj.toOn T
        ).intervalIntegrable_comp_state le_rfl hT le_rfl (φ := fun y s ↦ (shiftDiff
          (net.stoich k) (fun z ↦ expectedOutput P X z f (T - s)) y) ^ 2 *
          net.propensity k y) fun y ↦ ContinuousOn.intervalIntegrable_of_Icc hT (by
          simp only [shiftDiff_apply]; exact (((hproc.continuousOn_backwardExpectedOutput
            ⟨Bf, hBf⟩ _ 0 T).sub (hproc.continuousOn_backwardExpectedOutput ⟨Bf, hBf⟩ y 0 T
            )).pow 2).mul continuousOn_const)]
    exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hvarZ : ProbabilityTheory.variance
      (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat f T T) (P x) =
      varianceOutput P X x f T := by
    rw [deepCV_control_variance_eq hproc x uHat f hT T hu_cont hu_bdd, ← hswap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ intervalIntegral.integral_congr
      fun s hs ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [Set.uIcc_of_le hT] at hs; simp only [shiftDiff_apply, hu_sub s hs])
  have hcovZ : ProbabilityTheory.covariance (fun ω ↦ f (X T ω))
      (fun ω ↦ deepCVControl net x (X · ω) (R · · ω) uHat f T T) (P x) =
      varianceOutput P X x f T := by
    rw [deepCV_covariance_eq hproc x ⟨Bf, hBf⟩ uHat hT T hu_cont hu_bdd, ← hswap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ intervalIntegral.integral_congr
      fun s hs ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [Set.uIcc_of_le hT] at hs; simp only [shiftDiff_apply, hu_sub s hs]; ring)
  exact ⟨hae, by rw [variance_congr hae, variance_fun_const], hvarZ, hcovZ, fun hne ↦ by
    rw [deepCVOptimalRho_def, hcovZ, hvarZ, div_self (hvarZ ▸ hne)]⟩

/-- Neural approximation error `ε(x, f, t) = U(x, f, t) - uHat(x, f, t)` (`line 1597`). -/
noncomputable def approxError {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin N → ℕ) → Measure Ω) (X : ℝ → Ω → (Fin N → ℕ))
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ)
    (t : ℝ) : ℝ := expectedOutput P X x f t - uHat x f t

/-- Definitional expansion of `approxError`. -/
theorem approxError_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : (Fin N → ℕ) → Measure Ω)
    (X : ℝ → Ω → (Fin N → ℕ)) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) :
    approxError P X uHat x f = fun t ↦ expectedOutput P X x f t - uHat x f t := by rfl

/-- Pointwise evaluation rule for `approxError`. -/
theorem approxError_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : (Fin N → ℕ) → Measure Ω)
    (X : ℝ → Ω → (Fin N → ℕ)) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ) :
    approxError P X uHat x f t = expectedOutput P X x f t - uHat x f t := by rfl

/-- Exact approximation-error variance representation for `DeepCV` (`eq:variance_cv`, Appendix
A.3). -/
theorem deepCV_variance_error {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (x : Fin N → ℕ) {f : (Fin N → ℕ) → ℝ} (hf : ∃ Bf : ℝ, ∀ y, |f y| ≤ Bf)
    (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ∀ y, ContinuousOn (fun τ ↦ uHat y f τ) (Set.Icc 0 T))
    (hu_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc 0 T, |uHat y f τ| ≤ Bu) :
    ProbabilityTheory.variance (fun ω ↦ deepCV net f f uHat x (X · ω) (R · · ω) 1 T T) (P x) =
      ∫ ω, (∑ k : Fin M, ∫ s in (0 : ℝ)..T, (shiftDiff (net.stoich k)
        (fun z ↦ approxError P X uHat z f (T - s)) (X s ω)) ^ 2 *
        net.propensity k (X s ω)) ∂(P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨Bf, hBf⟩ := hf; obtain ⟨Bu, hBu⟩ := hu_bdd
  let H_U (k : Fin M) (y) (s) :=
    shiftDiff (net.stoich k) (fun z ↦ expectedOutput P X z f (T - s)) y
  let H_u (k : Fin M) (y) (s) := shiftDiff (net.stoich k) (fun z ↦ uHat z f (T - s)) y
  let H_err (k : Fin M) (y) (s) :=
    shiftDiff (net.stoich k) (fun z ↦ approxError P X uHat z f (T - s)) y
  have hHU_cont : ∀ k y, ContinuousOn (H_U k y) (Set.Icc 0 T) := fun k y ↦ by
    simp only [H_U, shiftDiff_apply]
    exact (hproc.continuousOn_backwardExpectedOutput ⟨Bf, hBf⟩ _ 0 T).sub
      (hproc.continuousOn_backwardExpectedOutput ⟨Bf, hBf⟩ y 0 T)
  have hHu_cont : ∀ k y, ContinuousOn (H_u k y) (Set.Icc 0 T) :=
    (continuousOn_and_bdd_shiftDiff net uHat f T (by simpa using hu_cont)
      ⟨Bu, by simpa using hBu⟩).1
  have herr_eq : ∀ k y s, H_err k y s = H_U k y s - H_u k y s := fun k y s ↦ by
    simp only [H_err, H_U, H_u, shiftDiff_apply, approxError_apply]; ring
  have hHerr_cont : ∀ k y, ContinuousOn (H_err k y) (Set.Icc 0 T) := fun k y ↦
    ((hHU_cont k y).sub (hHu_cont k y)).congr fun s _ ↦ herr_eq k y s
  have hHerr_bdd : ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc 0 T, |H_err k y s| ≤ B :=
    ⟨2 * (Bf + Bu), fun k y s hs ↦ by
      simp only [H_err, shiftDiff_apply, approxError_apply]
      have hsT : T - s ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
      have hbd (z) : |expectedOutput P X z f (T - s) - uHat z f (T - s)| ≤ Bf + Bu :=
        (abs_sub _ _).trans (add_le_add (expectedOutput_abs_le hproc hBf z _) (hBu z _ hsT))
      exact (abs_sub _ _).trans (by linarith [hbd (displaceState y (net.stoich k)), hbd y])⟩
  have hpath : (fun ω ↦ deepCV net f f uHat x (X · ω) (R · · ω) 1 T T) =ᵐ[P x]
      fun ω ↦ expectedOutput P X x f T + ∑ k : Fin M, compensatedIntegral (R k · ω)
        (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ H_err k (rtcPreJumpState net x (R · · ω) s) s) 0 T := by
    filter_upwards [hproc.ae_trajectory x, hproc.pathwise_fc_mean x le_rfl hT f ⟨Bf, hBf⟩]
      with ω htraj hfc
    rw [htraj.state_nonpos 0 le_rfl, sub_zero] at hfc
    have hsub_sum : (∑ k : Fin M, compensatedIntegral (R k · ω)
          (fun s ↦ net.propensity k (X s ω))
          (fun s ↦ H_U k (rtcPreJumpState net x (R · · ω) s) s) 0 T) -
        deepCVControl net x (X · ω) (R · · ω) uHat f T T = ∑ k : Fin M, compensatedIntegral
          (R k · ω) (fun s ↦ net.propensity k (X s ω))
          (fun s ↦ H_err k (rtcPreJumpState net x (R · · ω) s) s) 0 T := by
      rw [deepCVControl_apply, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← compensatedIntegral_sub (htraj.count_mono k)
        (intervalIntegrable_propensity_mul_rtc (htraj.toOn T) hT H_U hHU_cont k)
        (intervalIntegrable_propensity_mul_rtc (htraj.toOn T) hT H_u hHu_cont k)]
      exact congrArg (compensatedIntegral _ _ · 0 T) (funext fun s ↦ (herr_eq k _ s).symm)
    rw [deepCV_apply, one_mul, hfc]; linarith [hsub_sum]
  have hmem := hproc.memLp_compensatedIntegral_sum x le_rfl hT H_err hHerr_cont hHerr_bdd
  rw [variance_congr hpath, variance_const_add hmem.aestronglyMeasurable,
    hproc.variance_compensatedIntegral_sum x le_rfl hT H_err hHerr_cont hHerr_bdd]
  refine integral_congr_ae ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
  dsimp only; rw [intervalIntegral.integral_finsetSum fun k _ ↦ (htraj.toOn T
      ).intervalIntegrable_comp_state le_rfl hT le_rfl (φ := fun y s ↦ net.propensity k y *
      (H_err k y s) ^ 2) fun y ↦ (continuousOn_const.mul ((hHerr_cont k y).pow 2)
      ).intervalIntegrable_of_Icc hT]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
    dsimp only [H_err]; ring

/-- Transition-kernel `DeepCV` estimator (`eq:1641`) using a kernel approximator `kHat` and
observable `δ_{x'}`. -/
noncomputable def transitionKernelDeepCV {N M : ℕ} (net : StochasticReactionNetwork N M)
    (kHat : (Fin N → ℕ) → (Fin N → ℕ) → ℝ → ℝ) (x' x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ))
    (R : Fin M → ℝ → ℕ) (t : ℝ) : ℝ :=
  kroneckerDelta x' (X t) - ∑ k : Fin M, compensatedIntegral (R k)
    (fun s ↦ net.propensity k (X s))
    (fun s ↦ shiftDiff (net.stoich k) (fun y ↦ kHat y x' (t - s)) (rtcPreJumpState net x₀ R s))
    0 t

/-- Definitional expansion of `transitionKernelDeepCV`. -/
theorem transitionKernelDeepCV_def {N M : ℕ} (net : StochasticReactionNetwork N M)
    (kHat : (Fin N → ℕ) → (Fin N → ℕ) → ℝ → ℝ) (x' x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ))
    (R : Fin M → ℝ → ℕ) : transitionKernelDeepCV net kHat x' x₀ X R = fun t ↦
      kroneckerDelta x' (X t) - ∑ k : Fin M, compensatedIntegral (R k)
        (fun s ↦ net.propensity k (X s)) (fun s ↦ shiftDiff (net.stoich k)
          (fun y ↦ kHat y x' (t - s)) (rtcPreJumpState net x₀ R s)) 0 t := by rfl

/-- Pointwise evaluation rule for `transitionKernelDeepCV`. -/
@[simp] theorem transitionKernelDeepCV_apply {N M : ℕ} (net : StochasticReactionNetwork N M)
    (kHat : (Fin N → ℕ) → (Fin N → ℕ) → ℝ → ℝ) (x' x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ))
    (R : Fin M → ℝ → ℕ) (t : ℝ) : transitionKernelDeepCV net kHat x' x₀ X R t =
      kroneckerDelta x' (X t) - ∑ k : Fin M, compensatedIntegral (R k)
        (fun s ↦ net.propensity k (X s)) (fun s ↦ shiftDiff (net.stoich k)
          (fun y ↦ kHat y x' (t - s)) (rtcPreJumpState net x₀ R s)) 0 t := by rfl

/-- Identification of `transitionKernelDeepCV` with `deepCV` applied to `kroneckerDelta x'`
(`eq:1643`). -/
theorem transitionKernelDeepCV_eq_deepCV {N M : ℕ} (net : StochasticReactionNetwork N M)
    (kHat : (Fin N → ℕ) → (Fin N → ℕ) → ℝ → ℝ) (uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ)
    (x' x₀ : Fin N → ℕ) (X : ℝ → (Fin N → ℕ)) (R : Fin M → ℝ → ℕ) (t : ℝ)
    (hk : ∀ y τ, kHat y x' τ = uHat y (kroneckerDelta x') τ) :
    transitionKernelDeepCV net kHat x' x₀ X R t =
      deepCV net (kroneckerDelta x') (kroneckerDelta x') uHat x₀ X R 1 t t := by
  simp only [transitionKernelDeepCV_apply, deepCV_apply, deepCVControl_apply, one_mul, hk]

/-- Unbiasedness of `transitionKernelDeepCV` for estimating `K(x, x', t) = ℙ_x(X(t) = x')`
(`eq:1644`). -/
theorem transitionKernelDeepCV_unbiased {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} (hproc : IsReactionProcess net P X R)
    (kHat : (Fin N → ℕ) → (Fin N → ℕ) → ℝ → ℝ) (x' x : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hk_meas : ∀ y, Measurable (fun τ ↦ kHat y x' τ))
    (hk_bdd : ∃ Bk : ℝ, ∀ y, ∀ τ ∈ Set.Icc 0 t, |kHat y x' τ| ≤ Bk) :
    Integrable (fun ω ↦ transitionKernelDeepCV net kHat x' x (X · ω) (R · · ω) t) (P x) ∧
      ∫ ω, transitionKernelDeepCV net kHat x' x (X · ω) (R · · ω) t ∂(P x) =
        transitionKernel P X x x' t := by
  let uHat : (Fin N → ℕ) → ((Fin N → ℕ) → ℝ) → ℝ → ℝ := fun y _ τ ↦ kHat y x' τ
  have heq : ∀ ω, transitionKernelDeepCV net kHat x' x (X · ω) (R · · ω) t =
      deepCV net (kroneckerDelta x') (kroneckerDelta x') uHat x (X · ω) (R · · ω) 1 t t :=
    fun _ ↦ transitionKernelDeepCV_eq_deepCV net kHat uHat x' x _ _ t fun _ _ ↦ rfl
  simp_rw [heq]; rw [hproc.transitionKernel_eq_expectedOutput x x' t]
  exact deepCV_unbiased hproc x ⟨1, abs_kroneckerDelta_le_one x'⟩ uHat 1 ht t hk_meas
    (by simpa [uHat] using hk_bdd)

end DeepCV

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section JointNonVacuityWitnesses

private lemma doobTestObs_abs_le_one (y : Fin 1 → ℕ) : |doobTestObs y| ≤ 1 := by
  rw [abs_of_pos (doobTestObs_pos y)]; exact doobTestObs_le_one y

/-- Joint non-vacuity witness on `pureDegradationNetwork 1` and its exact Doob `h`-transform:
jointly instantiates `deepIS_unbiased_of_bounded` and `deepIS_exact_zero_variance` for the
non-constant strictly positive observable `doobTestObs y = (1 / 2)^(y 0)` at `x = fun _ ↦ 2` and
`T = 1`. -/
theorem deepIS_doobPureDegradation_witness :
    let net := pureDegradationNetwork 1 zero_le_one
    let P := pureDegradationMeasure 1
    let X := pureDegradationState
    let q := doobPureDeathPropensity 1 1
    let P_IS := pureDegradationMeasure 1
    let X_IS := doobPureDeathState 1 1
    let R_IS := doobPureDeathCount 1 1
    let x : Fin 1 → ℕ := fun _ ↦ 2
    0 < x 0 ∧ doobTestObs (fun _ ↦ 0) ≠ doobTestObs x ∧
      IsInhomogeneousReactionProcess net 1 q P_IS X_IS R_IS ∧
      Integrable (fun ω ↦ deepIS doobTestObs (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) 1) (P_IS x) ∧
      ∫ ω, deepIS doobTestObs (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) 1 ∂(P_IS x) =
        expectedOutput P X x doobTestObs 1 ∧
      ((fun ω ↦ deepIS doobTestObs (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) 1) =ᵐ[P_IS x]
        fun _ ↦ expectedOutput P X x doobTestObs 1) ∧
      ProbabilityTheory.variance (fun ω ↦ deepIS doobTestObs (X_IS · ω)
        (fun t ↦ pathwiseLikelihoodRatio net q x (X_IS · ω) (R_IS · · ω) 0 t) 1)
        (P_IS x) = 0 := by
  intro net P X q P_IS X_IS R_IS x; let R := pureDegradationCount
  have hproc : IsReactionProcess net P X R := isReactionProcess_pureDegradation zero_lt_one
  have hIS : IsInhomogeneousReactionProcess net 1 q P_IS X_IS R_IS :=
    isInhomogeneousReactionProcess_doobPureDegradation zero_lt_one zero_lt_one
  have : IsProbabilityMeasure (P_IS x) := hIS.isProbabilityMeasure x
  have hf_bdd : ∃ B : ℝ, ∀ y, |doobTestObs y| ≤ B := ⟨1, doobTestObs_abs_le_one⟩
  have hq_cont : ∀ k y, ContinuousOn (q k y) (Set.Icc 0 1) := fun k y ↦ by
    rw [show q k y = fun s ↦ doobRate 1 1 s * (y 0 : ℝ) from
      funext (doobPureDeathPropensity_apply 1 1 k y)]
    exact ((continuousOn_doobRate_Iic zero_lt_one).mono Set.Icc_subset_Iic_self).mul
      continuousOn_const
  have hq_pos : ∀ k y, ∀ s ∈ Set.Icc 0 1, 0 < net.propensity k y → 0 < q k y s := by
    intro k y s hs hlam; dsimp only [net, q] at hlam ⊢
    rw [pureDegradationNetwork_propensity, one_mul] at hlam; rw [doobPureDeathPropensity_apply]
    exact mul_pos (zero_lt_one.trans_le (doobRate_bounds zero_lt_one hs.2).1) hlam
  have hq_ac : ∀ k y, ∀ s ∈ Set.Icc 0 1, net.propensity k y = 0 → q k y s = 0 := by
    intro k y s _ hlam; dsimp only [net, q] at hlam ⊢
    rw [pureDegradationNetwork_propensity, one_mul] at hlam
    simp [doobPureDeathPropensity_apply, hlam]
  have hL_bdd : ∃ BL : ℝ, ∀ᵐ ω ∂(P_IS x), ∀ s ∈ Set.Icc 0 1,
      pathwiseLikelihoodRatioLeft net q x (X_IS · ω) (R_IS · · ω) 0 s ≤ BL :=
    ⟨Real.exp (1 * 1 * (x 0 : ℝ)), (hIS.ae_trajectory x).mono fun _ htraj _ hs ↦
      (pathwiseLikelihoodRatioLeft_doobPureDeath_bounds zero_lt_one htraj hs.1 hs.2).2⟩
  have hratio_bdd : ∃ BR : ℝ, ∀ᵐ ω ∂(P_IS x), ∀ k : Fin 1, ∀ s ∈ Set.Ioc 0 1,
      0 < countingJump (R_IS k · ω) s → net.propensity k (rtcPreJumpState net x (R_IS · · ω) s) /
        q k (rtcPreJumpState net x (R_IS · · ω) s) s ≤ BR := by
    refine ⟨1, (hIS.ae_trajectory x).mono fun ω htraj k s hs hjump ↦ ?_⟩
    have hq_gt := htraj.jump_propensity_pos k s hs.1 hs.2 hjump
    have hr := (doobRate_bounds zero_lt_one hs.2).1
    dsimp only [net, q] at hq_gt ⊢; rw [doobPureDeathPropensity_apply] at hq_gt ⊢
    have hy : 0 < (rtcPreJumpState net x (R_IS · · ω) s 0 : ℝ) := by
      by_contra hle; exact absurd hq_gt
        (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp hle)))
    rw [pureDegradationNetwork_propensity, one_mul, div_mul_cancel_right₀ hy.ne', ← one_div]
    exact (div_le_one (zero_lt_one.trans_le hr)).mpr hr
  have hgd := ae_isGoodDeathSample zero_lt_one x
  have hR_int : ∀ k : Fin 1, Integrable (fun ω ↦ (R_IS k 1 ω : ℝ)) (P_IS x) := fun k ↦
    Integrable.of_bound ((Measurable.of_discrete (α := ℕ)).comp
      ((measurable_uncurry_doobPureDeathCount 1 1 k).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable (x 0 : ℝ)
      (hgd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; norm_cast; dsimp only [R_IS]
        rw [doobPureDeathCount_def, ((isGoodDeathSample_iff x ω).mp hω).1,
          pureDegradationCount_def]; split_ifs
        · exact Nat.zero_le _
        · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
  have hlam_int : ∀ k : Fin 1,
      Integrable (fun ω ↦ ∫ s in (0 : ℝ)..1, net.propensity k (X_IS s ω)) (P_IS x) := fun k ↦
    Integrable.of_bound (aesm_intervalIntegral_prod zero_le_one
      (F := fun s ω ↦ net.propensity k (X_IS s ω)) (aesm_state_comp hIS.measurable_state
        (fun y _ ↦ net.propensity k y) fun _ ↦ measurable_const)) (x 0 : ℝ)
      (hgd.mono fun ω hω ↦ (intervalIntegral.norm_integral_le_of_norm_le_const (C := (x 0 : ℝ))
        fun s _ ↦ by
          dsimp only [net, X_IS]; rw [pureDegradationNetwork_propensity, one_mul,
            Real.norm_of_nonneg (Nat.cast_nonneg _), doobPureDeathState_apply,
            ((isGoodDeathSample_iff x ω).mp hω).1]; exact_mod_cast Nat.sub_le (x 0) _).trans_eq
        (by simp))
  have hq_int : ∀ k : Fin 1,
      Integrable (fun ω ↦ ∫ s in (0 : ℝ)..1, q k (X_IS s ω) s) (P_IS x) := fun k ↦
    Integrable.of_bound (aesm_intervalIntegral_prod zero_le_one
      (F := fun s ω ↦ q k (X_IS s ω) s) (aesm_inhomogeneousPropensity hIS x k le_rfl))
      (2 * (x 0 : ℝ)) (hgd.mono fun ω hω ↦ (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * (x 0 : ℝ)) fun s hs ↦ by
          dsimp only [q, X_IS]; rw [Set.uIoc_of_le zero_le_one] at hs
          have hrb := doobRate_bounds zero_lt_one hs.2
          rw [doobPureDeathPropensity_apply, Real.norm_of_nonneg
            (mul_nonneg (by linarith) (Nat.cast_nonneg _)), doobPureDeathState_apply,
            ((isGoodDeathSample_iff x ω).mp hω).1]
          exact mul_le_mul (hrb.2.trans_eq (mul_one 2)) (Nat.cast_le.mpr (Nat.sub_le _ _))
            (Nat.cast_nonneg _) zero_le_two).trans_eq (by simp))
  have hq_star : ∀ k y, ∀ s ∈ Set.Icc 0 1,
      q k y s = isPropensity net (fun z g τ ↦ expectedOutput P X z g τ) doobTestObs k y (1 - s) :=
    fun k y s hs ↦ by
      have hpos := hproc.expectedOutput_pos hf_bdd doobTestObs_pos y (1 - s)
      dsimp only [q, net, P, X] at hpos ⊢
      rw [doobPureDeathPropensity_eq_doobTransform zero_lt_one k y hs.2, isPropensity_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne', mul_comm]
      simp only [backwardExpectedOutput_apply, shiftRatio_apply]
  have hunb := deepIS_unbiased_of_bounded hproc zero_le_one hIS x hf_bdd hq_cont hq_pos hq_ac
    hL_bdd hratio_bdd hR_int hlam_int hq_int
  have hzv := deepIS_exact_zero_variance hproc zero_le_one hIS x hf_bdd doobTestObs_pos hq_star
  refine ⟨by norm_num [x], ?_, hIS, hunb.1, hunb.2, hzv.1, hzv.2.2.2⟩
  norm_num [doobTestObs_apply, x]

/-- Joint non-vacuity witness on `pureDegradationNetwork 1`: jointly instantiates
`deepCV_unbiased` (for arbitrary `ρ : ℝ`), `deepCV_variance_error` on a constant neural surrogate,
and `deepCV_exact_zero_variance` on the exact expected output `U`, for
`doobTestObs y = (1 / 2)^(y 0)` at `x = fun _ ↦ 2` and `T = 1`. -/
theorem deepCV_pureDegradation_witness (ρ : ℝ) :
    let net := pureDegradationNetwork 1 zero_le_one
    let P := pureDegradationMeasure 1
    let X := pureDegradationState
    let R := pureDegradationCount
    let uHat₀ : (Fin 1 → ℕ) → ((Fin 1 → ℕ) → ℝ) → ℝ → ℝ := fun y _ _ ↦ doobTestObs y
    let uHatStar : (Fin 1 → ℕ) → ((Fin 1 → ℕ) → ℝ) → ℝ → ℝ :=
      fun y g τ ↦ expectedOutput P X y g τ
    let x : Fin 1 → ℕ := fun _ ↦ 2
    0 < x 0 ∧ doobTestObs (fun _ ↦ 0) ≠ doobTestObs x ∧ IsReactionProcess net P X R ∧
      Integrable (fun ω ↦ deepCV net doobTestObs doobTestObs uHat₀ x (X · ω) (R · · ω) ρ 1 1)
        (P x) ∧
      ∫ ω, deepCV net doobTestObs doobTestObs uHat₀ x (X · ω) (R · · ω) ρ 1 1 ∂(P x) =
        expectedOutput P X x doobTestObs 1 ∧
      ProbabilityTheory.variance
        (fun ω ↦ deepCV net doobTestObs doobTestObs uHat₀ x (X · ω) (R · · ω) 1 1 1) (P x) =
        ∫ ω, (∑ k : Fin 1, ∫ s in (0 : ℝ)..1, (shiftDiff (net.stoich k)
          (fun z ↦ approxError P X uHat₀ z doobTestObs (1 - s)) (X s ω)) ^ 2 *
          net.propensity k (X s ω)) ∂(P x) ∧
      ((fun ω ↦ deepCV net doobTestObs doobTestObs uHatStar x (X · ω) (R · · ω) 1 1 1) =ᵐ[P x]
        fun _ ↦ expectedOutput P X x doobTestObs 1) ∧
      ProbabilityTheory.variance
        (fun ω ↦ deepCV net doobTestObs doobTestObs uHatStar x (X · ω) (R · · ω) 1 1 1)
        (P x) = 0 := by
  intro net P X R uHat₀ uHatStar x
  have hproc : IsReactionProcess net P X R := isReactionProcess_pureDegradation zero_lt_one
  have hf_bdd : ∃ B : ℝ, ∀ y, |doobTestObs y| ≤ B := ⟨1, doobTestObs_abs_le_one⟩
  have hu0_bdd : ∃ Bu : ℝ, ∀ y, ∀ τ ∈ Set.Icc (1 - 1 : ℝ) 1, |uHat₀ y doobTestObs τ| ≤ Bu :=
    ⟨1, fun y _ _ ↦ doobTestObs_abs_le_one y⟩
  have hunb := deepCV_unbiased hproc x hf_bdd (tildeF := doobTestObs) uHat₀ ρ zero_le_one 1
    (fun _ ↦ measurable_const) hu0_bdd
  have herr := deepCV_variance_error hproc x hf_bdd uHat₀ zero_le_one
    (fun _ ↦ continuousOn_const) (by simpa using hu0_bdd)
  have hzv := deepCV_exact_zero_variance hproc x hf_bdd uHatStar zero_le_one fun _ _ _ ↦ rfl
  refine ⟨by norm_num [x], ?_, hproc, hunb.1, hunb.2, herr, hzv.1, hzv.2.1⟩
  norm_num [doobTestObs_apply, x]

end JointNonVacuityWitnesses

end Papers.arxiv_2512_06294
