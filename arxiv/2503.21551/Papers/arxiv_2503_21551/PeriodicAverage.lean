module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Ferraro, Christian Grilletta,
   Emanuele Pigani, Samir Suweis, Sandro Azaele, Amos Maritan, "Synchronization and chaos in
   complex ecological communities with delayed interactions", arXiv:2503.21551 (v1),
   https://arxiv.org/abs/2503.21551v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_21551.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Periodic Time Averages and Dynamical Mean-Field Theory Identities

Exact time-average equivalence for oscillating delayed generalized Lotka–Volterra communities
and generating-functional / saddle-point identities in the dynamical mean-field theory (DMFT)
derivation.

## Main declarations

- `timeAverage`: time average `(1 / T) ∫_0^T f(t) dt` over a period `T`.
- `periodic_timeAverage_shift`: invariance of the period-`T` time average under time shifts.
- `periodic_delayed_glv_timeAverage_eq`: stationary balance relation
  `1 - \overline{x}_i + ∑_j α_{ij} \overline{x}_j = 0` for any surviving `T`-periodic species
  in the normalized distributed-delay GLV system.
- `periodic_delayed_glv_timeAverage_eq_unique_equilibrium`: equality of time-averaged abundances
  and equilibrium abundances `\overline{x}_i = x_i^*` under uniqueness of the surviving-species
  equilibrium.
- `gaussian_disorder_charFun_identity`, `gaussian_disorder_order_parameter_charFun`: exact
  Gaussian disorder average of the generating functional in terms of macroscopic order parameters
  `M, N, C, D`.
- `dmftActionExponent`, `dmft_saddle_point_stationarity`, `dmft_saddle_point_causal_vanishing`:
  stationarity conditions of the DMFT action functional with respect to `M, N, C, D`.
- `gaussian_noise_hubbard_stratonovich`: Gaussian characteristic-functional identity decoupling
  the quadratic conjugate-field term into the effective noise `\eta`.

## Source correspondence

- `4_MM.tex`: `\label{eq:self-consisten-noise}` and
  `\label{eq:time-average}` (lines 23–42).
- `SI.tex`: `\label{eq:DMFT-disorder-average}`, and `\label{eq:DMFT-equation}`
  (lines 9–111).
- `arXiv:2503.21551v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_21551

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-! ## Periodic Time Averages in Delayed Generalized Lotka–Volterra Dynamics -/

/-- Time average `(1 / T) ∫_0^T f(t) dt` over a period `T`. -/
@[expose] noncomputable def timeAverage (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, f t

lemma timeAverage_def :
    timeAverage = fun (T : ℝ) (f : ℝ → ℝ) ↦ (1 / T) * ∫ t in (0 : ℝ)..T, f t :=
  rfl

@[simp]
lemma timeAverage_apply (T : ℝ) (f : ℝ → ℝ) :
    timeAverage T f = (1 / T) * ∫ t in (0 : ℝ)..T, f t :=
  rfl

/-- Shifting a `T`-periodic function by a constant lag `τ` preserves its time average over
`[0, T]`. -/
theorem periodic_timeAverage_shift {T : ℝ} {f : ℝ → ℝ}
    (hf_per : ∀ t : ℝ, f (t + T) = f t) (τ : ℝ) :
    timeAverage T (fun t ↦ f (t - τ)) = timeAverage T f := by
  simp only [timeAverage_apply]
  congr 1
  rw [intervalIntegral.integral_comp_sub_right (fun u ↦ f u) τ, zero_sub, sub_eq_neg_add]
  have hper : Function.Periodic f T := hf_per
  simpa using hper.intervalIntegral_add_eq (-τ) 0

private lemma periodic_continuous_bounded {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : ∀ t : ℝ, f (t + T) = f t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |f s| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun s ↦ ?_⟩
  have hper : Function.Periodic f T := hf_per
  let n : ℤ := ⌊s / T⌋
  have h_mem : s - n • T ∈ Set.Icc (0 : ℝ) T := by
    rw [zsmul_eq_mul]
    constructor
    · have h1 : (n : ℝ) ≤ s / T := Int.floor_le (s / T)
      have h2 : (n : ℝ) * T ≤ s := (le_div_iff₀ hT).mp h1
      linarith
    · have h1 : s / T < (n : ℝ) + 1 := Int.lt_floor_add_one (s / T)
      have h2 : s < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp h1
      linarith
  have h_eq : f s = f (s - n • T) := (hper.sub_zsmul_eq n).symm
  rw [h_eq, ← Real.norm_eq_abs]
  exact (hM₀ (s - n • T) h_mem).trans (le_max_left _ _)

private lemma continuous_delay_conv {K f : ℝ → ℝ} {M : ℝ}
    (hK_meas : Measurable K) (hK_nonneg : ∀ τ : ℝ, 0 ≤ K τ)
    (hK_int : IntegrableOn K (Set.Ioi 0))
    (hf_cont : Continuous f) (hf_bdd : ∀ s : ℝ, |f s| ≤ M) :
    Continuous (fun t : ℝ ↦ ∫ τ : ℝ in Set.Ioi 0, K τ * f (t - τ)) := by
  refine continuous_of_dominated (bound := fun τ : ℝ ↦ K τ * M) ?_ ?_
    (hK_int.mul_const M) ?_
  · intro t
    exact ((hK_meas.mul (hf_cont.measurable.comp (measurable_const.sub measurable_id)))
      ).aestronglyMeasurable
  · intro t
    refine ae_of_all _ fun τ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg τ)]
    exact mul_le_mul_of_nonneg_left (hf_bdd (t - τ)) (hK_nonneg τ)
  · refine ae_of_all _ fun τ ↦ ?_
    exact continuous_const.mul (hf_cont.comp (continuous_id.sub continuous_const))

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ j ∈ s, Continuous (g j)) :
    Continuous (fun t : ℝ ↦ ∑ j ∈ s, g j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h_eq : (fun t : ℝ ↦ ∑ j ∈ insert a s, g j t) = (fun t : ℝ ↦ g a t + ∑ j ∈ s, g j t) := by
      funext t
      exact Finset.sum_insert ha
    rw [h_eq]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (a b : ℝ) (hg : ∀ j ∈ s, IntervalIntegrable (g j) volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ j ∈ s, g j t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact intervalIntegrable_const
  | insert y s hy ihs =>
    have h_eq : (fun t : ℝ ↦ ∑ j ∈ insert y s, g j t) =
        (fun t : ℝ ↦ g y t + ∑ j ∈ s, g j t) := by
      funext t
      exact Finset.sum_insert hy
    rw [h_eq]
    exact (hg y (Finset.mem_insert_self y s)).add
      (ihs fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (a b : ℝ) (hg : ∀ j ∈ s, IntervalIntegrable (g j) volume a b) :
    ∫ t in a..b, ∑ j ∈ s, g j t = ∑ j ∈ s, ∫ t in a..b, g j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hg' : ∀ j ∈ s, IntervalIntegrable (g j) volume a b :=
      fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hg x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum' s g a b hg'), ih hg']

/-- For any surviving `T`-periodic species `i` (`∀ t, 0 < x i t`) in the normalized
distributed-delay generalized Lotka–Volterra system (`∫_0^∞ K(τ) dτ = 1`), the period-`T` time
averages satisfy the steady-state balance equation
`1 - \overline{x}_i + ∑_j α_{ij} \overline{x}_j = 0`. -/
theorem periodic_delayed_glv_timeAverage_eq {S : ℕ} {α : Fin S → Fin S → ℝ}
    {K : ℝ → ℝ} {x : Fin S → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T)
    (hK_meas : Measurable K)
    (hK_nonneg : ∀ τ : ℝ, 0 ≤ K τ)
    (hK_int : IntegrableOn K (Set.Ioi 0))
    (hK_norm : ∫ τ : ℝ in Set.Ioi 0, K τ = 1)
    (hx_c1 : ∀ j : Fin S, ContDiff ℝ 1 (x j))
    (hx_per : ∀ (j : Fin S) (t : ℝ), x j (t + T) = x j t)
    (hsol : IsDistributedDelayedGLV S α K x)
    (i : Fin S) (hi : ∀ t : ℝ, 0 < x i t) :
    1 - timeAverage T (x i) + ∑ j : Fin S, α i j * timeAverage T (x j) = 0 := by
  rw [isDistributedDelayedGLV_iff] at hsol
  have hx_cont : ∀ j : Fin S, Continuous (x j) := fun j ↦ (hx_c1 j).continuous
  have hx_bdd : ∀ j : Fin S, ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |x j s| ≤ M :=
    fun j ↦ periodic_continuous_bounded hT (hx_cont j) (hx_per j)
  choose M hM_nonneg hM_bdd using hx_bdd
  let R : ℝ → ℝ := fun t ↦
    1 - x i t + ∑ j : Fin S, α i j * ∫ τ : ℝ in Set.Ioi 0, K τ * x j (t - τ)
  have hlog_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.log (x i s)) (R t) t := by
    intro t
    have hd := (hsol i t).log (hi t).ne'
    convert hd using 1
    exact (mul_div_cancel_left₀ _ (hi t).ne').symm
  have hR_cont : Continuous R := by
    refine (continuous_const.sub (hx_cont i)).add ?_
    refine continuous_finset_sum' Finset.univ _ fun j _ ↦ continuous_const.mul ?_
    exact continuous_delay_conv hK_meas hK_nonneg hK_int (hx_cont j) (hM_bdd j)
  have hftc : ∫ t in (0 : ℝ)..T, R t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hlog_deriv t)
      (hR_cont.intervalIntegrable 0 T)]
    have hper0 : x i T = x i 0 := by simpa using hx_per i 0
    rw [hper0, sub_self]
  have hfin_uIoc : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) T)) := by
    rw [Set.uIoc_of_le hT.le]
    exact ⟨by simp⟩
  have hswap : ∀ j : Fin S,
      ∫ t in (0 : ℝ)..T, ∫ τ : ℝ in Set.Ioi 0, K τ * x j (t - τ) =
        ∫ t in (0 : ℝ)..T, x j t := by
    intro j
    have hint_prod :
        Integrable (Function.uncurry fun (t τ : ℝ) ↦ K τ * x j (t - τ))
          ((volume.restrict (Set.uIoc (0 : ℝ) T)).prod (volume.restrict (Set.Ioi 0))) := by
      have hdom :
          Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (K p.2 * M j))
            ((volume.restrict (Set.uIoc (0 : ℝ) T)).prod (volume.restrict (Set.Ioi 0))) :=
        (integrable_const (1 : ℝ)).mul_prod (hK_int.mul_const (M j))
      refine hdom.mono' ?_ ?_
      · exact ((hK_meas.comp measurable_snd).mul
          ((hx_cont j).measurable.comp (measurable_fst.sub measurable_snd))
          ).aestronglyMeasurable
      · refine ae_of_all _ fun p ↦ ?_
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg p.2), one_mul]
        exact mul_le_mul_of_nonneg_left (hM_bdd j (p.1 - p.2)) (hK_nonneg p.2)
    rw [intervalIntegral_integral_swap hint_prod]
    have hinner : ∀ τ : ℝ,
        ∫ t in (0 : ℝ)..T, K τ * x j (t - τ) = K τ * ∫ t in (0 : ℝ)..T, x j t := by
      intro τ
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hsh := periodic_timeAverage_shift (hx_per j) τ
      simp only [timeAverage_apply, one_div] at hsh
      exact mul_left_cancel₀ (inv_ne_zero hT.ne') hsh
    simp_rw [hinner, integral_mul_const, hK_norm, one_mul]
  have h_sum_int :
      IntervalIntegrable
        (fun t : ℝ ↦ ∑ j : Fin S, α i j * ∫ τ : ℝ in Set.Ioi 0, K τ * x j (t - τ))
        volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    refine continuous_finset_sum' Finset.univ _ fun j _ ↦ continuous_const.mul ?_
    exact continuous_delay_conv hK_meas hK_nonneg hK_int (hx_cont j) (hM_bdd j)
  have h1_int : IntervalIntegrable (fun t : ℝ ↦ 1 - x i t) volume 0 T :=
    (continuous_const.sub (hx_cont i)).intervalIntegrable 0 T
  have h_expand :
      ∫ t in (0 : ℝ)..T, R t =
        T - (∫ t in (0 : ℝ)..T, x i t) + ∑ j : Fin S, α i j * ∫ t in (0 : ℝ)..T, x j t := by
    change ∫ t in (0 : ℝ)..T,
      ((1 - x i t) + ∑ j : Fin S, α i j * ∫ τ : ℝ in Set.Ioi 0, K τ * x j (t - τ)) = _
    rw [intervalIntegral.integral_add h1_int h_sum_int,
      intervalIntegral.integral_sub intervalIntegrable_const ((hx_cont i).intervalIntegrable 0 T),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      intervalIntegral_finset_sum']
    · simp_rw [intervalIntegral.integral_const_mul, hswap]
    · intro j _
      refine Continuous.intervalIntegrable (continuous_const.mul ?_) 0 T
      exact continuous_delay_conv hK_meas hK_nonneg hK_int (hx_cont j) (hM_bdd j)
  rw [hftc] at h_expand
  simp only [timeAverage_apply, one_div]
  have hmul := congr_arg (fun z : ℝ ↦ T⁻¹ * z) h_expand
  simp only [mul_zero, mul_add, mul_sub] at hmul
  rw [inv_mul_cancel₀ hT.ne', Finset.mul_sum] at hmul
  have h_terms :
      (∑ j : Fin S, T⁻¹ * (α i j * ∫ t in (0 : ℝ)..T, x j t)) =
        ∑ j : Fin S, α i j * (T⁻¹ * ∫ t in (0 : ℝ)..T, x j t) := by
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_terms] at hmul
  exact hmul.symm

/-- When the surviving-species equilibrium `x^*` is unique (and extinct species vanish identically
in both `x` and `x^*`), the period-`T` time-averaged abundances `\overline{x}_i` coincide with
the steady-state abundances `x_i^*`. -/
theorem periodic_delayed_glv_timeAverage_eq_unique_equilibrium {S : ℕ} {α : Fin S → Fin S → ℝ}
    {K : ℝ → ℝ} {x : Fin S → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T)
    (hK_meas : Measurable K)
    (hK_nonneg : ∀ τ : ℝ, 0 ≤ K τ)
    (hK_int : IntegrableOn K (Set.Ioi 0))
    (hK_norm : ∫ τ : ℝ in Set.Ioi 0, K τ = 1)
    (hx_c1 : ∀ j : Fin S, ContDiff ℝ 1 (x j))
    (hx_per : ∀ (j : Fin S) (t : ℝ), x j (t + T) = x j t)
    (hsol : IsDistributedDelayedGLV S α K x)
    (xStar : Fin S → ℝ)
    (hxStar_surv : ∀ i : Fin S, (∀ t : ℝ, 0 < x i t) →
      1 - xStar i + ∑ j : Fin S, α i j * xStar j = 0)
    (hx_ext : ∀ j : Fin S, (¬ ∀ t : ℝ, 0 < x j t) → x j = 0 ∧ xStar j = 0)
    (hinj : ∀ v : Fin S → ℝ,
      (∀ j : Fin S, (¬ ∀ t : ℝ, 0 < x j t) → v j = 0) →
      (∀ i : Fin S, (∀ t : ℝ, 0 < x i t) → -v i + ∑ j : Fin S, α i j * v j = 0) →
      v = 0) :
    ∀ i : Fin S, timeAverage T (x i) = xStar i := by
  let v : Fin S → ℝ := fun j ↦ timeAverage T (x j) - xStar j
  have hv_zero : v = 0 := by
    refine hinj v ?_ ?_
    · intro j hj
      obtain ⟨hx0, hxs0⟩ := hx_ext j hj
      simp [v, timeAverage_apply, hx0, hxs0]
    · intro i hi
      have havg := periodic_delayed_glv_timeAverage_eq hT hK_meas hK_nonneg hK_int hK_norm
        hx_c1 hx_per hsol i hi
      have heq := hxStar_surv i hi
      have hsub :
          (1 - timeAverage T (x i) + ∑ j : Fin S, α i j * timeAverage T (x j)) -
            (1 - xStar i + ∑ j : Fin S, α i j * xStar j) = 0 := by
        rw [havg, heq, sub_self]
      calc
        -v i + ∑ j : Fin S, α i j * v j
          = (1 - timeAverage T (x i) + ∑ j : Fin S, α i j * timeAverage T (x j)) -
              (1 - xStar i + ∑ j : Fin S, α i j * xStar j) := by
            simp only [v, mul_sub, Finset.sum_sub_distrib]
            ring
        _ = 0 := hsub
  intro i
  have hvi : v i = 0 := congr_fun hv_zero i
  exact sub_eq_zero.mp hvi

/-- For any surviving `T`-periodic species `i` (`∀ t, 0 < x i t`) in the discrete-delay
generalized Lotka–Volterra system `IsDiscreteDelayedGLV S α τ x`, the period-`T` time averages
satisfy the off-diagonal steady-state balance equation
`1 - \overline{x}_i + ∑_{j ≠ i} α_{ij} \overline{x}_j = 0`. -/
theorem periodic_discrete_delayed_glv_timeAverage_eq {S : ℕ} {α : Fin S → Fin S → ℝ}
    {τ : ℝ} {x : Fin S → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T)
    (hx_cont : ∀ j : Fin S, Continuous (x j))
    (hx_per : ∀ (j : Fin S) (t : ℝ), x j (t + T) = x j t)
    (hsol : IsDiscreteDelayedGLV S α τ x)
    (i : Fin S) (hi : ∀ t : ℝ, 0 < x i t) :
    1 - timeAverage T (x i) + ∑ j ∈ Finset.univ.erase i, α i j * timeAverage T (x j) = 0 := by
  rw [isDiscreteDelayedGLV_iff] at hsol
  let R : ℝ → ℝ := fun t ↦
    1 - x i t + ∑ j ∈ Finset.univ.erase i, α i j * x j (t - τ)
  have hlog_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.log (x i s)) (R t) t := by
    intro t
    convert (hsol i t).log (hi t).ne' using 1
    exact (mul_div_cancel_left₀ _ (hi t).ne').symm
  have hsum_cont :
      Continuous (fun t : ℝ ↦ ∑ j ∈ Finset.univ.erase i, α i j * x j (t - τ)) :=
    continuous_finset_sum' (Finset.univ.erase i) _ fun j _ ↦
      continuous_const.mul ((hx_cont j).comp (continuous_id.sub continuous_const))
  have hR_cont : Continuous R := (continuous_const.sub (hx_cont i)).add hsum_cont
  have hftc : ∫ t in (0 : ℝ)..T, R t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hlog_deriv t)
      (hR_cont.intervalIntegrable 0 T)]
    have hper0 : x i T = x i 0 := by simpa using hx_per i 0
    rw [hper0, sub_self]
  have h1_int : IntervalIntegrable (fun t : ℝ ↦ 1 - x i t) volume 0 T :=
    (continuous_const.sub (hx_cont i)).intervalIntegrable 0 T
  have hshift_int : ∀ j : Fin S,
      ∫ t in (0 : ℝ)..T, x j (t - τ) = ∫ t in (0 : ℝ)..T, x j t := by
    intro j
    have hsh := periodic_timeAverage_shift (hx_per j) τ
    simp only [timeAverage_apply, one_div] at hsh
    exact mul_left_cancel₀ (inv_ne_zero hT.ne') hsh
  have h_expand :
      ∫ t in (0 : ℝ)..T, R t =
        T - (∫ t in (0 : ℝ)..T, x i t) +
          ∑ j ∈ Finset.univ.erase i, α i j * ∫ t in (0 : ℝ)..T, x j t := by
    change ∫ t in (0 : ℝ)..T,
      ((1 - x i t) + ∑ j ∈ Finset.univ.erase i, α i j * x j (t - τ)) = _
    rw [intervalIntegral.integral_add h1_int (hsum_cont.intervalIntegrable 0 T),
      intervalIntegral.integral_sub intervalIntegrable_const ((hx_cont i).intervalIntegrable 0 T),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      intervalIntegral_finset_sum']
    · simp_rw [intervalIntegral.integral_const_mul, hshift_int]
    · intro j _
      exact (continuous_const.mul
        ((hx_cont j).comp (continuous_id.sub continuous_const))).intervalIntegrable 0 T
  rw [hftc] at h_expand
  simp only [timeAverage_apply, one_div]
  have hmul := congr_arg (fun z : ℝ ↦ T⁻¹ * z) h_expand
  simp only [mul_zero, mul_add, mul_sub] at hmul
  rw [inv_mul_cancel₀ hT.ne', Finset.mul_sum] at hmul
  have h_terms :
      (∑ j ∈ Finset.univ.erase i, T⁻¹ * (α i j * ∫ t in (0 : ℝ)..T, x j t)) =
        ∑ j ∈ Finset.univ.erase i, α i j * (T⁻¹ * ∫ t in (0 : ℝ)..T, x j t) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h_terms] at hmul
  exact hmul.symm

/-- Equality of period-`T` time-averaged abundances `\overline{x}_i` and steady-state abundances
`x_i^*` in the discrete-delay generalized Lotka–Volterra system `IsDiscreteDelayedGLV S α τ x`
under uniqueness of the surviving-species equilibrium (`2_results.tex` line 88). -/
theorem periodic_discrete_delayed_glv_timeAverage_eq_unique_equilibrium
    {S : ℕ} {α : Fin S → Fin S → ℝ} {τ : ℝ} {x : Fin S → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T)
    (hx_cont : ∀ j : Fin S, Continuous (x j))
    (hx_per : ∀ (j : Fin S) (t : ℝ), x j (t + T) = x j t)
    (hsol : IsDiscreteDelayedGLV S α τ x)
    (xStar : Fin S → ℝ)
    (hxStar_surv : ∀ i : Fin S, (∀ t : ℝ, 0 < x i t) →
      1 - xStar i + ∑ j ∈ Finset.univ.erase i, α i j * xStar j = 0)
    (hx_ext : ∀ j : Fin S, (¬ ∀ t : ℝ, 0 < x j t) → x j = 0 ∧ xStar j = 0)
    (hinj : ∀ v : Fin S → ℝ,
      (∀ j : Fin S, (¬ ∀ t : ℝ, 0 < x j t) → v j = 0) →
      (∀ i : Fin S, (∀ t : ℝ, 0 < x i t) →
        -v i + ∑ j ∈ Finset.univ.erase i, α i j * v j = 0) →
      v = 0) :
    ∀ i : Fin S, timeAverage T (x i) = xStar i := by
  let v : Fin S → ℝ := fun j ↦ timeAverage T (x j) - xStar j
  have hv_zero : v = 0 := by
    refine hinj v ?_ ?_
    · intro j hj
      obtain ⟨hx0, hxs0⟩ := hx_ext j hj
      simp [v, timeAverage_apply, hx0, hxs0]
    · intro i hi
      have havg := periodic_discrete_delayed_glv_timeAverage_eq hT hx_cont hx_per hsol i hi
      have heq := hxStar_surv i hi
      calc
        -v i + ∑ j ∈ Finset.univ.erase i, α i j * v j
          = (1 - timeAverage T (x i) +
              ∑ j ∈ Finset.univ.erase i, α i j * timeAverage T (x j)) -
            (1 - xStar i + ∑ j ∈ Finset.univ.erase i, α i j * xStar j) := by
            simp only [v, mul_sub, Finset.sum_sub_distrib]
            ring
        _ = 0 := by rw [havg, heq, sub_self]
  intro i
  exact sub_eq_zero.mp (congr_fun hv_zero i)

/-! ## Dynamical Mean-Field Theory Disorder Average and Saddle-Point Identities -/

/-- Exact Gaussian characteristic-function identity for independent disordered couplings
`α_{jk} ~ \mathcal{N}(\mu / S, \sigma^2 / S)` (`SI.tex` Eq. 28–33). -/
theorem gaussian_disorder_charFun_identity {S : ℕ} (μ σ : ℝ) (A : Fin S → Fin S → ℝ) :
    (∏ j : Fin S, ∏ k : Fin S,
      charFun (gaussianReal (μ / S) ⟨σ ^ 2 / S, by positivity⟩) (-A j k)) =
      Complex.exp
        (-Complex.I * ((μ / S : ℝ) : ℂ) * ((∑ j : Fin S, ∑ k : Fin S, A j k : ℝ) : ℂ) -
          ((σ ^ 2 / (2 * S) : ℝ) : ℂ) * ((∑ j : Fin S, ∑ k : Fin S, (A j k) ^ 2 : ℝ) : ℂ)) := by
  have hcf : ∀ j k : Fin S,
      charFun (gaussianReal (μ / S) ⟨σ ^ 2 / S, by positivity⟩) (-A j k) =
        Complex.exp
          (((-A j k : ℝ) : ℂ) * ((μ / S : ℝ) : ℂ) * Complex.I -
            ((σ ^ 2 / S : ℝ) : ℂ) * ((-A j k : ℝ) : ℂ) ^ 2 / 2) := by
    intro j k
    exact charFun_gaussianReal (μ := μ / S) (v := ⟨σ ^ 2 / S, by positivity⟩) (-A j k)
  simp_rw [hcf, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Specialization of `gaussian_disorder_charFun_identity` to rank-1 conjugate/activity weights
`A_{jk} = \hat{x}_j M_k`, expressing the disorder average in terms of the macroscopic order
parameters `M = S^{-1} ∑_k M_k`, `N = i S^{-1} ∑_j \hat{x}_j`, `C = S^{-1} ∑_k M_k^2`, and
`D = S^{-1} ∑_j \hat{x}_j^2`. -/
theorem gaussian_disorder_order_parameter_charFun {S : ℕ} (hS : 1 ≤ S) (μ σ : ℝ)
    (xHat M_k : Fin S → ℝ) :
    let v : ℝ≥0 := ⟨σ ^ 2 / S, by positivity⟩
    let M : ℝ := (1 / (S : ℝ)) * ∑ k : Fin S, M_k k
    let N : ℂ := Complex.I * ((1 / (S : ℝ)) : ℂ) * ((∑ j : Fin S, xHat j : ℝ) : ℂ)
    let C : ℝ := (1 / (S : ℝ)) * ∑ k : Fin S, (M_k k) ^ 2
    let D : ℝ := (1 / (S : ℝ)) * ∑ j : Fin S, (xHat j) ^ 2
    (∏ j : Fin S, ∏ k : Fin S,
      charFun (gaussianReal (μ / S) v) (-(xHat j * M_k k))) =
      Complex.exp (-(S : ℂ) * μ * M * N - (1 / 2 : ℂ) * S * σ ^ 2 * C * D) := by
  intro v M N C D
  have h1 := gaussian_disorder_charFun_identity μ σ (fun j k ↦ xHat j * M_k k)
  rw [show (∏ j : Fin S, ∏ k : Fin S, charFun (gaussianReal (μ / S) v) (-(xHat j * M_k k))) =
      (∏ j : Fin S, ∏ k : Fin S,
        charFun (gaussianReal (μ / S) ⟨σ ^ 2 / S, by positivity⟩) (-(xHat j * M_k k))) from rfl,
    h1]
  congr 1
  have hS_ne : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum1 :
      (∑ j : Fin S, ∑ k : Fin S, xHat j * M_k k : ℝ) =
        (∑ j : Fin S, xHat j) * (∑ k : Fin S, M_k k) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsum2 :
      (∑ j : Fin S, ∑ k : Fin S, (xHat j * M_k k) ^ 2 : ℝ) =
        (∑ j : Fin S, (xHat j) ^ 2) * (∑ k : Fin S, (M_k k) ^ 2) := by
    have hsq : ∀ j k : Fin S, (xHat j * M_k k) ^ 2 = (xHat j) ^ 2 * (M_k k) ^ 2 :=
      fun j k ↦ mul_pow _ _ 2
    simp_rw [hsq, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum1, hsum2]
  simp only [M, N, C, D]
  push_cast
  field_simp [hS_ne]

/-- Discretized DMFT saddle-point action exponent `\Psi + \Phi` (`SI.tex` Eq. 55–61) for
time step `dt`, macroscopic order parameters `M, N, C, D`, and conjugate fields
`\hat{M}, \hat{N}, \hat{C}, \hat{D}`. -/
@[expose] noncomputable def dmftActionExponent (μ σ dt : ℝ)
    (M N C D MHat NHat CHat DHat : ℂ) : ℂ :=
  Complex.I * dt * (MHat * M + NHat * N) +
    Complex.I * dt ^ 2 * (CHat * C + DHat * D) -
    μ * dt * M * N - (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * C * D

lemma dmftActionExponent_def :
    dmftActionExponent = fun (μ σ dt : ℝ) (M N C D MHat NHat CHat DHat : ℂ) ↦
      Complex.I * dt * (MHat * M + NHat * N) +
        Complex.I * dt ^ 2 * (CHat * C + DHat * D) -
        μ * dt * M * N - (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * C * D :=
  rfl

@[simp]
lemma dmftActionExponent_apply (μ σ dt : ℝ) (M N C D MHat NHat CHat DHat : ℂ) :
    dmftActionExponent μ σ dt M N C D MHat NHat CHat DHat =
      Complex.I * dt * (MHat * M + NHat * N) +
        Complex.I * dt ^ 2 * (CHat * C + DHat * D) -
        μ * dt * M * N - (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * C * D :=
  rfl

private lemma hasDerivAt_dmftActionExponent_M (μ σ dt : ℝ) (M N C D MHat NHat CHat DHat : ℂ) :
    HasDerivAt (fun m : ℂ ↦ dmftActionExponent μ σ dt m N C D MHat NHat CHat DHat)
      ((Complex.I * MHat - μ * N) * dt) M := by
  let c0 : ℂ :=
    Complex.I * dt * NHat * N + Complex.I * dt ^ 2 * (CHat * C + DHat * D) -
      (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * C * D
  have hd : HasDerivAt
      (fun m : ℂ ↦ (Complex.I * dt * MHat - μ * dt * N) * m + c0)
      (Complex.I * dt * MHat - μ * dt * N) M := by
    simpa using ((hasDerivAt_id M).const_mul (Complex.I * dt * MHat - μ * dt * N)).add_const c0
  convert hd using 1
  · ext m
    simp only [dmftActionExponent_apply, c0]
    ring
  · ring

private lemma hasDerivAt_dmftActionExponent_N (μ σ dt : ℝ) (M N C D MHat NHat CHat DHat : ℂ) :
    HasDerivAt (fun n : ℂ ↦ dmftActionExponent μ σ dt M n C D MHat NHat CHat DHat)
      ((Complex.I * NHat - μ * M) * dt) N := by
  let c0 : ℂ :=
    Complex.I * dt * MHat * M + Complex.I * dt ^ 2 * (CHat * C + DHat * D) -
      (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * C * D
  have hd : HasDerivAt
      (fun n : ℂ ↦ (Complex.I * dt * NHat - μ * dt * M) * n + c0)
      (Complex.I * dt * NHat - μ * dt * M) N := by
    simpa using ((hasDerivAt_id N).const_mul (Complex.I * dt * NHat - μ * dt * M)).add_const c0
  convert hd using 1
  · ext n
    simp only [dmftActionExponent_apply, c0]
    ring
  · ring

private lemma hasDerivAt_dmftActionExponent_C (μ σ dt : ℝ) (M N C D MHat NHat CHat DHat : ℂ) :
    HasDerivAt (fun c : ℂ ↦ dmftActionExponent μ σ dt M N c D MHat NHat CHat DHat)
      ((Complex.I * CHat - (1 / 2 : ℂ) * σ ^ 2 * D) * dt ^ 2) C := by
  let c0 : ℂ :=
    Complex.I * dt * (MHat * M + NHat * N) + Complex.I * dt ^ 2 * DHat * D - μ * dt * M * N
  have hd : HasDerivAt
      (fun c : ℂ ↦ (Complex.I * dt ^ 2 * CHat - (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * D) * c + c0)
      (Complex.I * dt ^ 2 * CHat - (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * D) C := by
    simpa using ((hasDerivAt_id C).const_mul
      (Complex.I * dt ^ 2 * CHat - (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * D)).add_const c0
  convert hd using 1
  · ext c
    simp only [dmftActionExponent_apply, c0]
    ring
  · ring

private lemma hasDerivAt_dmftActionExponent_D (μ σ dt : ℝ) (M N C D MHat NHat CHat DHat : ℂ) :
    HasDerivAt (fun d : ℂ ↦ dmftActionExponent μ σ dt M N C d MHat NHat CHat DHat)
      ((Complex.I * DHat - (1 / 2 : ℂ) * σ ^ 2 * C) * dt ^ 2) D := by
  let c0 : ℂ :=
    Complex.I * dt * (MHat * M + NHat * N) + Complex.I * dt ^ 2 * CHat * C - μ * dt * M * N
  have hd : HasDerivAt
      (fun d : ℂ ↦ (Complex.I * dt ^ 2 * DHat - (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * C) * d + c0)
      (Complex.I * dt ^ 2 * DHat - (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * C) D := by
    simpa using ((hasDerivAt_id D).const_mul
      (Complex.I * dt ^ 2 * DHat - (1 / 2 : ℂ) * σ ^ 2 * dt ^ 2 * C)).add_const c0
  convert hd using 1
  · ext d
    simp only [dmftActionExponent_apply, c0]
    ring
  · ring

/-- Stationarity of the discretized DMFT action `\Psi + \Phi` with respect to `M, N, C, D`
(for `dt ≠ 0`) holds if and only if the four saddle-point equations (`SI.tex` Eq. 79–82) are
satisfied: `i \hat{M} = \mu N`, `i \hat{N} = \mu M`, `i \hat{C} = \frac{1}{2} \sigma^2 D`, and
`i \hat{D} = \frac{1}{2} \sigma^2 C`. -/
theorem dmft_saddle_point_stationarity (μ σ dt : ℝ) (hdt : dt ≠ 0)
    (M N C D MHat NHat CHat DHat : ℂ) :
    (deriv (fun m : ℂ ↦ dmftActionExponent μ σ dt m N C D MHat NHat CHat DHat) M = 0 ∧
      deriv (fun n : ℂ ↦ dmftActionExponent μ σ dt M n C D MHat NHat CHat DHat) N = 0 ∧
      deriv (fun c : ℂ ↦ dmftActionExponent μ σ dt M N c D MHat NHat CHat DHat) C = 0 ∧
      deriv (fun d : ℂ ↦ dmftActionExponent μ σ dt M N C d MHat NHat CHat DHat) D = 0) ↔
    (Complex.I * MHat = μ * N ∧
      Complex.I * NHat = μ * M ∧
      Complex.I * CHat = (1 / 2 : ℂ) * σ ^ 2 * D ∧
      Complex.I * DHat = (1 / 2 : ℂ) * σ ^ 2 * C) := by
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  have hdt2C : (dt : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hdtC
  rw [(hasDerivAt_dmftActionExponent_M μ σ dt M N C D MHat NHat CHat DHat).deriv,
    (hasDerivAt_dmftActionExponent_N μ σ dt M N C D MHat NHat CHat DHat).deriv,
    (hasDerivAt_dmftActionExponent_C μ σ dt M N C D MHat NHat CHat DHat).deriv,
    (hasDerivAt_dmftActionExponent_D μ σ dt M N C D MHat NHat CHat DHat).deriv]
  simp only [mul_eq_zero, hdtC, hdt2C, or_false, sub_eq_zero]

/-- At the causal saddle point where `N = 0` and `D = 0`, the saddle-point equations force
`\hat{M} = 0` and `\hat{C} = 0` (`SI.tex` line 91). -/
theorem dmft_saddle_point_causal_vanishing (μ σ dt : ℝ) (hdt : dt ≠ 0)
    (M C MHat NHat CHat DHat : ℂ)
    (hstat :
      deriv (fun m : ℂ ↦ dmftActionExponent μ σ dt m 0 C 0 MHat NHat CHat DHat) M = 0 ∧
      deriv (fun n : ℂ ↦ dmftActionExponent μ σ dt M n C 0 MHat NHat CHat DHat) 0 = 0 ∧
      deriv (fun c : ℂ ↦ dmftActionExponent μ σ dt M 0 c 0 MHat NHat CHat DHat) C = 0 ∧
      deriv (fun d : ℂ ↦ dmftActionExponent μ σ dt M 0 C d MHat NHat CHat DHat) 0 = 0) :
    MHat = 0 ∧ CHat = 0 := by
  obtain ⟨hM, _, hC, _⟩ :=
    (dmft_saddle_point_stationarity μ σ dt hdt M 0 C 0 MHat NHat CHat DHat).mp hstat
  simp only [mul_zero, mul_eq_zero, Complex.I_ne_zero, false_or] at hM hC
  exact ⟨hM, hC⟩

/-- Hubbard–Stratonovich Gaussian noise identity (`SI.tex` Eq. 98–110, `4_MM.tex`
`\label{eq:self-consisten-noise}`): for a centered Gaussian random variable `\eta` with variance
`v`, `\mathbb{E}[\exp(i \sigma \hat{x} \eta)] = \exp(-\frac{1}{2} \sigma^2 v \hat{x}^2)`. -/
theorem gaussian_noise_hubbard_stratonovich {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {η : Ω → ℝ} {v : ℝ≥0}
    (hη : HasLaw η (gaussianReal 0 v) P) (σ xHat : ℝ) :
    ∫ ω : Ω, Complex.exp (Complex.I * σ * xHat * η ω) ∂P =
      Complex.exp (-(1 / 2 : ℂ) * σ ^ 2 * v * xHat ^ 2) := by
  have hmgf := complexMGF_gaussianReal hη (Complex.I * (σ : ℂ) * (xHat : ℂ))
  have h_lhs :
      complexMGF η P (Complex.I * (σ : ℂ) * (xHat : ℂ)) =
        ∫ ω : Ω, Complex.exp (Complex.I * σ * xHat * η ω) ∂P := by
    rfl
  rw [← h_lhs, hmgf]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_add]
  have hI : (Complex.I * (σ : ℂ) * (xHat : ℂ)) ^ 2 = -(σ : ℂ) ^ 2 * (xHat : ℂ) ^ 2 := by
    calc
      (Complex.I * (σ : ℂ) * (xHat : ℂ)) ^ 2
        = Complex.I ^ 2 * (σ : ℂ) ^ 2 * (xHat : ℂ) ^ 2 := by ring
      _ = (-1) * (σ : ℂ) ^ 2 * (xHat : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = -(σ : ℂ) ^ 2 * (xHat : ℂ) ^ 2 := by ring
  rw [hI]
  ring

end Papers.arxiv_2503_21551
