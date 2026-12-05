module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Alessandro Bondi, Nathan
   De Carvalho, Eyal Neuman, Sturmius Tuschmann, "Fredholm Approach to Nonlinear Propagator
   Models", arXiv:2503.04323 (v1), https://arxiv.org/abs/2503.04323. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04323.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Exponential, Multi-Exponential, and Fractional Volterra Propagators

Admissibility, dual square-integrability, kernel-constant bounds, positive semi-definiteness,
multi-exponential algebraic monotonicity obstruction, and closed-form `L²([0, T])` fractional
approximation loss for the benchmark propagators in `arXiv:2503.04323v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04323».expKernel`, `Papers.«arxiv-2503.04323».isAdmissibleKernel_expKernel`,
  `Papers.«arxiv-2503.04323».isPosSemidefKernel_expKernel`: single-exponential propagator and PSD.
* `Papers.«arxiv-2503.04323».sumExpLag`, `Papers.«arxiv-2503.04323».sumExpKernel`,
  `Papers.«arxiv-2503.04323».volterraOp_sumExpKernel`,
  `Papers.«arxiv-2503.04323».isPosSemidefKernel_sumExpKernel`,
  `Papers.«arxiv-2503.04323».MultiExpMonotoneCond`,
  `Papers.«arxiv-2503.04323».not_multiExpMonotoneCond_id_two`: multi-exponential kernel and check.
* `Papers.«arxiv-2503.04323».shiftedFracLag`, `Papers.«arxiv-2503.04323».shiftedFracKernel`,
  `Papers.«arxiv-2503.04323».isAdmissibleKernel_shiftedFracKernel`,
  `Papers.«arxiv-2503.04323».integral_sq_shiftedFracLag_sub_sumExpLag`: fractional kernel and loss.

## Source correspondence

* Sections 1, 2, 3.4, and 5 (`Nonlinear_Impact_paper.tex`, lines 236, 371–383, 470–483, 838–858,
  1180–1222): `\label{power-prop}`, `\label{r:model_flexibility}`, `\label{eq:expkern}`,
  `\label{eq:exponential_kernel_def}`, `\label{eq:def_shifted_frac_kernel}`,
  `\label{eq:def_sum_of_exponentials}`, `\label{eq:loss_approximate_fractional_kernel}`, and
  `\label{suff_condition_f}`.
-/

public section

namespace Papers.arxiv_2503_04323

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section ExpKernel

private theorem ae_omega_ae_time' {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ} {P : Measure Ω}
    [SFinite P] {Q : Set.Icc (0 : ℝ) T × Ω → Prop} (hQ : ∀ᵐ p ∂(ambMeasure T P), Q p) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Q (s, ω) := by
  rw [ambMeasure_def] at hQ
  exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := P)
    (ν := timeMeasure T)).quasiMeasurePreserving.tendsto_ae hQ)

private theorem setIntegral_Icc_le_mul {a b : ℝ} (B : ℝ) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc a b)) (hpt : ∀ s ∈ Set.Icc a b, f s ≤ B) :
    (∫ s in Set.Icc a b, f s) ≤ (b - a) * B := by
  refine (setIntegral_mono_on hf (integrableOn_const (hs := measure_Icc_lt_top.ne))
    measurableSet_Icc hpt).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem isAdmissible_of_continuous_lag (T : ℝ) {L : ℝ → ℝ} (hL : Continuous L) :
    IsAdmissibleKernel T (fun t s ↦ if s ≤ t then L (t - s) else 0) ∧
      IsAdmissibleDualKernel T (fun t s ↦ if s ≤ t then L (t - s) else 0) := by
  have hm : Measurable (fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦
      if p.2.1 ≤ p.1.1 then L (p.1.1 - p.2.1) else 0) :=
    Measurable.ite (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
      (measurable_subtype_coe.comp measurable_fst)) (hL.measurable.comp
        ((measurable_subtype_coe.comp measurable_fst).sub
          (measurable_subtype_coe.comp measurable_snd))) measurable_const
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) (max T 0)) (hL.pow 2).continuousOn
  refine ⟨(isAdmissibleKernel_iff _ _).mpr ⟨hm, max T 0 * max B 0, fun t ht ↦ ?_⟩,
    (isAdmissibleDualKernel_iff _ _).mpr ⟨hm, max T 0 * max B 0, fun t ht ↦ ?_⟩⟩
  · have heq : EqOn (fun s ↦ |if s ≤ t then L (t - s) else 0| ^ 2)
        (fun s ↦ (L (t - s)) ^ 2) (Set.Icc 0 t) :=
      fun s hs ↦ by simp only [hs.2, ↓reduceIte, sq_abs]
    have hint : IntegrableOn (fun s ↦ |if s ≤ t then L (t - s) else 0| ^ 2) (Set.Icc 0 t) :=
      (((hL.comp (continuous_const.sub continuous_id)).pow 2).integrableOn_Icc).congr_fun
        heq.symm measurableSet_Icc
    refine ⟨hint, (setIntegral_Icc_le_mul (max B 0) ht.1 hint fun s hs ↦ ?_).trans ?_⟩
    · simp only [hs.2, ↓reduceIte, sq_abs]
      exact ((Real.le_norm_self _).trans (hB (t - s) ⟨sub_nonneg.mpr hs.2,
        (sub_le_self t hs.1).trans (ht.2.trans (le_max_left T 0))⟩)).trans (le_max_left B 0)
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (ht.2.trans (le_max_left T 0)) (le_max_right B 0)
  · have heq : EqOn (fun s ↦ |if t ≤ s then L (s - t) else 0| ^ 2)
        (fun s ↦ (L (s - t)) ^ 2) (Set.Icc t T) :=
      fun s hs ↦ by simp only [hs.1, ↓reduceIte, sq_abs]
    have hint : IntegrableOn (fun s ↦ |if t ≤ s then L (s - t) else 0| ^ 2) (Set.Icc t T) :=
      (((hL.comp (continuous_id.sub continuous_const)).pow 2).integrableOn_Icc).congr_fun
        heq.symm measurableSet_Icc
    refine ⟨hint, (setIntegral_Icc_le_mul (max B 0) ht.2 hint fun s hs ↦ ?_).trans
      (mul_le_mul_of_nonneg_right ((sub_le_self T ht.1).trans (le_max_left T 0))
        (le_max_right B 0))⟩
    simp only [hs.1, ↓reduceIte, sq_abs]
    exact ((Real.le_norm_self _).trans (hB (s - t) ⟨sub_nonneg.mpr hs.1,
      (sub_le_self s ht.1).trans (hs.2.trans (le_max_left T 0))⟩)).trans (le_max_left B 0)

/-- Single-exponential causal Volterra propagator `G(t, s) := 1_{s ≤ t} a e^{-b(t - s)}`
(`\label{eq:expkern}` and `\label{eq:exponential_kernel_def}`). -/
noncomputable def expKernel (a b t s : ℝ) : ℝ :=
  if s ≤ t then a * Real.exp (-b * (t - s)) else 0
/-- Pointwise evaluation of `expKernel`. -/
@[simp] theorem expKernel_apply (a b t s : ℝ) :
    expKernel a b t s = if s ≤ t then a * Real.exp (-b * (t - s)) else 0 := by rfl
/-- Unapplied definitional unfolding of `expKernel`. -/
theorem expKernel_def (a b : ℝ) :
    expKernel a b = fun t s ↦ if s ≤ t then a * Real.exp (-b * (t - s)) else 0 := by rfl
/-- `expKernel a b` is an admissible Volterra propagator for all `T a b : ℝ`. -/
theorem isAdmissibleKernel_expKernel (T a b : ℝ) : IsAdmissibleKernel T (expKernel a b) :=
  (isAdmissible_of_continuous_lag T (L := fun u ↦ a * Real.exp (-b * u)) (by fun_prop)).1
/-- Dual Volterra square-integrability of `expKernel a b` for all `T a b : ℝ`. -/
theorem isAdmissibleDualKernel_expKernel (T a b : ℝ) : IsAdmissibleDualKernel T (expKernel a b) :=
  (isAdmissible_of_continuous_lag T (L := fun u ↦ a * Real.exp (-b * u)) (by fun_prop)).2

/-- Upper bound `kernelConst T (expKernel a b) ≤ T * a ^ 2` for `0 ≤ T` and `0 ≤ b`. -/
theorem kernelConst_expKernel_le {T a b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) :
    kernelConst T (expKernel a b) ≤ T * a ^ 2 := by
  rw [kernelConst_def]; refine csSup_le ((Set.nonempty_Icc.mpr hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩; dsimp only
  have hint := ((isAdmissibleKernel_iff T (expKernel a b)).mp
    (isAdmissibleKernel_expKernel T a b)).2.choose_spec t ht |>.1
  refine (setIntegral_Icc_le_mul (a ^ 2) ht.1 hint fun s hs ↦ ?_).trans ?_
  · simp only [expKernel_apply, hs.2, ↓reduceIte, sq_abs, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg a)
      (pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])))
  · rw [sub_zero]; exact mul_le_mul_of_nonneg_right ht.2 (sq_nonneg a)

/-- Upper bound `dualKernelConst T (expKernel a b) ≤ T * a ^ 2` for `0 ≤ T` and `0 ≤ b`. -/
theorem dualKernelConst_expKernel_le {T a b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) :
    dualKernelConst T (expKernel a b) ≤ T * a ^ 2 := by
  rw [dualKernelConst_def]; refine csSup_le ((Set.nonempty_Icc.mpr hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩; dsimp only
  have hint := ((isAdmissibleDualKernel_iff T (expKernel a b)).mp
    (isAdmissibleDualKernel_expKernel T a b)).2.choose_spec t ht |>.1
  refine (setIntegral_Icc_le_mul (a ^ 2) ht.2 hint fun s hs ↦ ?_).trans
    (mul_le_mul_of_nonneg_right (sub_le_self T ht.1) (sq_nonneg a))
  simp only [expKernel_apply, hs.1, ↓reduceIte, sq_abs, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg a)
    (pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])))

private theorem pathwise_exp_convolution_nonneg {T b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc 0 T)) :
    0 ≤ ∫ t in Set.Icc 0 T, f t * ∫ s in Set.Icc 0 t, Real.exp (-b * (t - s)) * f s := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (b * s) * f s
  have hg_on : IntegrableOn g (Set.Icc 0 T) := by
    simpa only [g, mul_comm (Real.exp _)] using
      hf.mul_continuousOn (Continuous.continuousOn (by fun_prop)) isCompact_Icc
  have hg_ii : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hg_on.mono_set Ioc_subset_Icc_self)
  let J : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hJ_ac : AbsolutelyContinuousOnInterval J 0 T :=
    hg_ii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  let E : ℝ → ℝ := fun t ↦ Real.exp (-2 * b * t)
  have hF_ac : AbsolutelyContinuousOnInterval (fun t ↦ E t * (J t * J t)) 0 T :=
    ((ContDiff.contDiffOn (n := 1) (by fun_prop)).absolutelyContinuousOnInterval).mul
      (hJ_ac.mul hJ_ac)
  let V₁ : ℝ → ℝ := fun t ↦ -2 * b * E t * (J t * J t)
  let V₂ : ℝ → ℝ := fun t ↦ 2 * E t * J t * g t
  have hderiv : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      HasDerivAt (fun s ↦ E s * (J s * J s)) (V₁ t + V₂ t) t := by
    filter_upwards [hg_ii.ae_hasDerivAt_integral] with t ht hmem
    have hdJ : HasDerivAt J (g t) t := ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
    have hd_lin : HasDerivAt (fun s : ℝ ↦ -2 * b * s) (-2 * b) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-2 * b)
    exact (hd_lin.exp.mul (hdJ.mul hdJ)).congr_deriv
      (by dsimp only [E, V₁, V₂, Pi.mul_apply]; ring)
  have hV₁_ii : IntervalIntegrable V₁ volume 0 T :=
    (((Continuous.continuousOn (by fun_prop)).const_mul (-2 * b)).mul
      (hJ_ac.continuousOn.mul hJ_ac.continuousOn)).intervalIntegrable
  have hV₂_ii : IntervalIntegrable V₂ volume 0 T := by
    simpa only [add_sub_cancel_left] using
      (hF_ac.intervalIntegrable_of_ae_hasDerivAt hderiv).sub hV₁_ii
  have hV₁_pull : ∫ t in (0 : ℝ)..T, V₁ t = (-2 * b) * ∫ t in (0 : ℝ)..T, E t * (J t * J t) := by
    simp_rw [V₁, mul_assoc (-2 * b)]; exact intervalIntegral.integral_const_mul (-2 * b) _
  have hV₂_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, V₂ t := by
    have hF0 : E 0 * (J 0 * J 0) = 0 := by simp [J]
    have h1 : 0 ≤ E T * (J T * J T) := mul_nonneg (Real.exp_nonneg _) (mul_self_nonneg _)
    have h2 : 0 ≤ 2 * b * ∫ t in (0 : ℝ)..T, E t * (J t * J t) :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦
        mul_nonneg (Real.exp_nonneg _) (mul_self_nonneg _))
    linarith [hF_ac.integral_eq_sub_of_ae_hasDerivAt hderiv,
      intervalIntegral.integral_add hV₁_ii hV₂_ii]
  have hV₂_eq : ∫ t in (0 : ℝ)..T, V₂ t =
      2 * ∫ t in Set.Icc 0 T, f t * ∫ s in Set.Icc 0 t, Real.exp (-b * (t - s)) * f s := by
    rw [intervalIntegral.integral_of_le hT, restrict_Ioc_eq_restrict_Icc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hJt : Real.exp (-b * t) * J t = ∫ s in Set.Icc 0 t, Real.exp (-b * (t - s)) * f s := by
      dsimp only [J, g]
      rw [intervalIntegral.integral_of_le ht.1, restrict_Ioc_eq_restrict_Icc, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hexp : Real.exp (-2 * b * t) * Real.exp (b * t) = Real.exp (-b * t) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [V₂, E, g]
    rw [show 2 * Real.exp (-2 * b * t) * J t * (Real.exp (b * t) * f t) =
      2 * (f t * ((Real.exp (-2 * b * t) * Real.exp (b * t)) * J t)) by ring, hexp, hJt]
  linarith

/-- Positive semi-definiteness of the single-exponential Volterra operator on `ProgL2 ℱ P`
for `0 ≤ T`, `0 ≤ a`, and `0 ≤ b` (`\label{eq:sdp_operator_def}` and
`\label{eq:exponential_kernel_def}`). -/
theorem isPosSemidefKernel_expKernel {Ω : Type*} {mΩ : MeasurableSpace Ω} {T a b : ℝ}
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [SFinite P]
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsPosSemidefKernel ℱ P (isAdmissibleKernel_expKernel T a b) := by
  let hK := isAdmissibleKernel_expKernel T a b
  rw [isPosSemidefKernel_iff]; intro u; rw [inner_progL2_eq]; refine integral_nonneg_of_ae ?_
  filter_upwards [ae_omega_ae_time' (volterraOp_coeFn ℱ P hK u),
    ae_omega_ae_time' (progRep_ae_eq u), ae_integrable_time_sq u] with ω hω_op hω_rep hω_sq
  have hω_m : AEStronglyMeasurable
      (fun t : Set.Icc (0 : ℝ) T ↦ (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) (timeMeasure T) :=
    ((measurable_progRep u).comp
      (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.congr hω_rep
  have hf_on : IntegrableOn (fun s ↦ evalProg u s ω) (Set.Icc 0 T) :=
    (integrable_timeMeasure_iff T _).mp <| by
      simpa only [evalProg_coe] using
        ((memLp_two_iff_integrable_sq hω_m).mpr hω_sq).integrable one_le_two
  have heq : (∫ t : Set.Icc (0 : ℝ) T, (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) *
      (volterraOp ℱ P hK u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) ∂(timeMeasure T)) =
      a * ∫ t in Set.Icc 0 T,
        evalProg u t ω * ∫ s in Set.Icc 0 t, Real.exp (-b * (t - s)) * evalProg u s ω := by
    refine (integral_congr_ae (g := fun t : Set.Icc (0 : ℝ) T ↦
        a * (evalProg u t.1 ω * ∫ s in Set.Icc (0 : ℝ) t.1, Real.exp (-b * (t.1 - s)) *
          evalProg u s ω)) (hω_op.mono fun t ht ↦ ?_)).trans ?_
    · dsimp only; rw [← evalProg_coe u t ω, ht]
      have hpull : (∫ s in Set.Icc (0 : ℝ) t.1, expKernel a b t.1 s * evalProg u s ω) =
          a * ∫ s in Set.Icc (0 : ℝ) t.1, Real.exp (-b * (t.1 - s)) * evalProg u s ω := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          simp [expKernel, hs.2, mul_assoc]
      rw [hpull]; ring
    · rw [integral_const_mul, integral_timeMeasure T (fun t ↦
        evalProg u t ω * ∫ s in Set.Icc 0 t, Real.exp (-b * (t - s)) * evalProg u s ω)]
  rw [heq]; exact mul_nonneg ha (pathwise_exp_convolution_nonneg hT hb hf_on)

end ExpKernel

section SumExpKernel

/-- Multi-exponential decay lag `G_p(t) := ∑_{i = 1}^p ξ_i e^{-x_i t}`
(`\label{eq:def_sum_of_exponentials}`). -/
noncomputable def sumExpLag (p : ℕ) (ξ x : Fin p → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin p, ξ i * Real.exp (-x i * t)
/-- Pointwise evaluation of `sumExpLag`. -/
@[simp] theorem sumExpLag_apply (p : ℕ) (ξ x : Fin p → ℝ) (t : ℝ) :
    sumExpLag p ξ x t = ∑ i : Fin p, ξ i * Real.exp (-x i * t) := by rfl
/-- Unapplied definitional unfolding of `sumExpLag`. -/
theorem sumExpLag_def (p : ℕ) (ξ x : Fin p → ℝ) :
    sumExpLag p ξ x = fun t ↦ ∑ i : Fin p, ξ i * Real.exp (-x i * t) := by rfl

/-- Causal multi-exponential Volterra propagator
`G(t, s) := 1_{s ≤ t} ∑_{i = 1}^p ξ_i e^{-x_i(t - s)}` (`\label{eq:def_sum_of_exponentials}`). -/
noncomputable def sumExpKernel (p : ℕ) (ξ x : Fin p → ℝ) (t s : ℝ) : ℝ :=
  if s ≤ t then sumExpLag p ξ x (t - s) else 0
/-- Pointwise evaluation of `sumExpKernel`. -/
@[simp] theorem sumExpKernel_apply (p : ℕ) (ξ x : Fin p → ℝ) (t s : ℝ) :
    sumExpKernel p ξ x t s = if s ≤ t then sumExpLag p ξ x (t - s) else 0 := by rfl
/-- Unapplied definitional unfolding of `sumExpKernel`. -/
theorem sumExpKernel_def (p : ℕ) (ξ x : Fin p → ℝ) :
    sumExpKernel p ξ x = fun t s ↦ if s ≤ t then sumExpLag p ξ x (t - s) else 0 := by rfl
/-- Pointwise decomposition of `sumExpKernel` into single-exponential kernels `expKernel`. -/
theorem sumExpKernel_eq_sum_expKernel (p : ℕ) (ξ x : Fin p → ℝ) (t s : ℝ) :
    sumExpKernel p ξ x t s = ∑ i : Fin p, expKernel (ξ i) (x i) t s := by
  by_cases hst : s ≤ t <;> simp [sumExpKernel, sumExpLag, expKernel, hst]
/-- Admissibility of `sumExpKernel p ξ x` for all `T : ℝ` and `ξ x : Fin p → ℝ`. -/
theorem isAdmissibleKernel_sumExpKernel (T : ℝ) (p : ℕ) (ξ x : Fin p → ℝ) :
    IsAdmissibleKernel T (sumExpKernel p ξ x) :=
  (isAdmissible_of_continuous_lag T (L := sumExpLag p ξ x) (by rw [sumExpLag_def]; fun_prop)).1
/-- Dual Volterra square-integrability of `sumExpKernel p ξ x` for all `T : ℝ` and `ξ x`. -/
theorem isAdmissibleDualKernel_sumExpKernel (T : ℝ) (p : ℕ) (ξ x : Fin p → ℝ) :
    IsAdmissibleDualKernel T (sumExpKernel p ξ x) :=
  (isAdmissible_of_continuous_lag T (L := sumExpLag p ξ x) (by rw [sumExpLag_def]; fun_prop)).2

private theorem volterraOp_congr {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [SFinite P]
    {K₁ K₂ : ℝ → ℝ → ℝ} (hK : K₁ = K₂) (hK₁ : IsAdmissibleKernel T K₁)
    (hK₂ : IsAdmissibleKernel T K₂) : volterraOp ℱ P hK₁ = volterraOp ℱ P hK₂ := by
  subst hK; rfl

private theorem exists_volterraOp_finset_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [SFinite P]
    {ι : Type*} (s : Finset ι) (G : ι → ℝ → ℝ → ℝ) (hG : ∀ i, IsAdmissibleKernel T (G i)) :
    ∃ hsum : IsAdmissibleKernel T (fun t r ↦ ∑ i ∈ s, G i t r),
      volterraOp ℱ P hsum = ∑ i ∈ s, volterraOp ℱ P (hG i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun t r : ℝ ↦ ∑ i ∈ (∅ : Finset ι), G i t r) =
        fun t r ↦ (0 : ℝ) * unitKernel t r := by ext; simp
    refine ⟨heq ▸ (isAdmissibleKernel_unitKernel T).const_mul 0, ?_⟩
    rw [Finset.sum_empty,
      volterraOp_congr ℱ P heq _ ((isAdmissibleKernel_unitKernel T).const_mul 0),
      volterraOp_const_mul_kernel ℱ P (isAdmissibleKernel_unitKernel T) 0]; ext1 u; simp
  | @insert a s ha ih =>
    obtain ⟨hsums, hop⟩ := ih
    have heq : (fun t r ↦ ∑ i ∈ insert a s, G i t r) = fun t r ↦ G a t r + ∑ i ∈ s, G i t r := by
      ext t r; exact Finset.sum_insert ha
    exact ⟨heq ▸ (hG a).add hsums, by
      rw [volterraOp_congr ℱ P heq _ ((hG a).add hsums), volterraOp_add_kernel ℱ P (hG a) hsums,
        hop, Finset.sum_insert ha]⟩

/-- Finite-sum operator decomposition `𝐆 = ∑_{i = 1}^p 𝐆_i` for `sumExpKernel`
(`\label{eq:def_sum_of_exponentials}`). -/
theorem volterraOp_sumExpKernel {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [SFinite P]
    (p : ℕ) (ξ x : Fin p → ℝ) :
    volterraOp ℱ P (isAdmissibleKernel_sumExpKernel T p ξ x) =
      ∑ i : Fin p, volterraOp ℱ P (isAdmissibleKernel_expKernel T (ξ i) (x i)) := by
  obtain ⟨hsum, hop⟩ := exists_volterraOp_finset_sum ℱ P Finset.univ
    (fun i : Fin p ↦ expKernel (ξ i) (x i)) (fun i ↦ isAdmissibleKernel_expKernel T (ξ i) (x i))
  have heq : sumExpKernel p ξ x = fun t s ↦ ∑ i ∈ Finset.univ, expKernel (ξ i) (x i) t s := by
    ext t s; exact sumExpKernel_eq_sum_expKernel p ξ x t s
  exact (volterraOp_congr ℱ P heq (isAdmissibleKernel_sumExpKernel T p ξ x) hsum).trans hop

/-- Positive semi-definiteness of the multi-exponential Volterra operator on `ProgL2 ℱ P`
for `0 ≤ T`, `0 ≤ ξ_i`, and `0 ≤ x_i` (`\label{eq:sdp_operator_def}` and
`\label{eq:def_sum_of_exponentials}`). -/
theorem isPosSemidefKernel_sumExpKernel {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [SFinite P]
    {p : ℕ} {ξ x : Fin p → ℝ} (hT : 0 ≤ T) (hξ : ∀ i, 0 ≤ ξ i) (hx : ∀ i, 0 ≤ x i) :
    IsPosSemidefKernel ℱ P (isAdmissibleKernel_sumExpKernel T p ξ x) := by
  rw [isPosSemidefKernel_iff]; intro u; rw [volterraOp_sumExpKernel, sum_apply, inner_sum]
  exact Finset.sum_nonneg fun i _ ↦
    (isPosSemidefKernel_iff ℱ P _).mp (isPosSemidefKernel_expKernel ℱ P hT (hξ i) (hx i)) u

/-- Pointwise algebraic sufficient condition on `h` for multi-exponential monotonicity
(`\label{suff_condition_f}`). -/
def MultiExpMonotoneCond (p : ℕ) (b : Fin p → ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ x y : Fin p → ℝ, 0 ≤ (h (∑ i, x i) - h (∑ i, y i)) * (∑ i, b i * (x i - y i)) +
    (∑ i, (x i - y i)) *
      (deriv h (∑ i, x i) * (∑ i, b i * x i) - deriv h (∑ i, y i) * (∑ i, b i * y i))
/-- Definitional characterization of `MultiExpMonotoneCond`. -/
@[simp] theorem multiExpMonotoneCond_iff (p : ℕ) (b : Fin p → ℝ) (h : ℝ → ℝ) :
    MultiExpMonotoneCond p b h ↔
      ∀ x y : Fin p → ℝ, 0 ≤ (h (∑ i, x i) - h (∑ i, y i)) * (∑ i, b i * (x i - y i)) +
        (∑ i, (x i - y i)) *
          (deriv h (∑ i, x i) * (∑ i, b i * x i) - deriv h (∑ i, y i) * (∑ i, b i * y i)) := by rfl
/-- Factored quadratic form of `MultiExpMonotoneCond 2 b id` (`\label{suff_condition_f}`). -/
theorem multiExpMonotoneCond_id_two_iff_prod (b : Fin 2 → ℝ) :
    MultiExpMonotoneCond 2 b id ↔ ∀ x y : Fin 2 → ℝ,
      0 ≤ (x 0 + x 1 - y 0 - y 1) * (b 0 * (x 0 - y 0) + b 1 * (x 1 - y 1)) := by
  rw [multiExpMonotoneCond_iff]; refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  simp only [id_eq, deriv_id, one_mul, Fin.sum_univ_two]; constructor <;> intro h <;> nlinarith
/-- Expanded quadratic form of `MultiExpMonotoneCond 2 b id` (`\label{suff_condition_f}`). -/
theorem multiExpMonotoneCond_id_two_iff (b : Fin 2 → ℝ) :
    MultiExpMonotoneCond 2 b id ↔ ∀ x y : Fin 2 → ℝ,
      -(b 0 + b 1) * (x 0 - y 0) * (x 1 - y 1) ≤
        b 0 * (x 0 - y 0) ^ 2 + b 1 * (x 1 - y 1) ^ 2 := by
  rw [multiExpMonotoneCond_id_two_iff_prod]
  exact forall_congr' fun x ↦ forall_congr' fun y ↦ ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Whenever two mean-reversion speeds `b i ≠ b j` differ, the pointwise sufficient condition
`MultiExpMonotoneCond p b id` fails even for linear impact `h = id` (`\label{suff_condition_f}`). -/
theorem not_multiExpMonotoneCond_id_of_ne {p : ℕ} {b : Fin p → ℝ} {i j : Fin p}
    (hij : i ≠ j) (hb : b i ≠ b j) : ¬ MultiExpMonotoneCond p b id := by
  classical
  intro hcond
  let x : Fin p → ℝ := fun k ↦ if k = i then b j + 1 else if k = j then -(b i + 1) else 0
  have hxy := hcond x 0
  simp only [Pi.zero_apply, sub_zero, id_eq, deriv_id, one_mul, mul_zero,
    Finset.sum_const_zero] at hxy
  have hsum2 : ∀ f : Fin p → ℝ, (∀ k, k ≠ i → k ≠ j → f k = 0) → ∑ k, f k = f i + f j := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin p))), Finset.sum_pair hij]
    intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k hk.1 hk.2
  have hx1 : ∑ k, x k = b j - b i := by
    rw [hsum2 x fun k hki hkj ↦ by simp [x, hki, hkj]]; simp only [x, ↓reduceIte, hij.symm]; ring
  have hx2 : ∑ k, b k * x k = b i - b j := by
    rw [hsum2 _ fun k hki hkj ↦ by simp [x, hki, hkj]]; simp only [x, ↓reduceIte, hij.symm]; ring
  rw [hx1, hx2] at hxy; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hb)]

/-- Refutation of `MultiExpMonotoneCond 2 b id` for `b 0 ≠ b 1` (`\label{suff_condition_f}`). -/
theorem not_multiExpMonotoneCond_id_two {b : Fin 2 → ℝ} (hb : b 0 ≠ b 1) :
    ¬ MultiExpMonotoneCond 2 b id := not_multiExpMonotoneCond_id_of_ne (by decide) hb

end SumExpKernel

section ShiftedFracKernel

private theorem intervalIntegrable_add_rpow {r c : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ (x + c) ^ r) volume a b := by
  simpa only [add_sub_cancel_right] using
    (intervalIntegral.intervalIntegrable_rpow' (a := a + c) (b := b + c) hr).comp_add_right c

private theorem intervalIntegrable_sub_rpow {r c : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ (c - x) ^ r) volume a b := by
  simpa only [sub_sub_cancel] using
    (intervalIntegral.intervalIntegrable_rpow' (a := c - a) (b := c - b) hr).comp_sub_left c

private theorem shiftedFrac_bound_mono {ξ ν ε a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hε : 0 ≤ ε)
    (hν : ν ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ξ ^ 2 * ((a + ε) ^ (2 * ν - 1) - ε ^ (2 * ν - 1)) / (2 * ν - 1) ≤
      ξ ^ 2 * ((b + ε) ^ (2 * ν - 1) - ε ^ (2 * ν - 1)) / (2 * ν - 1) := by
  have hpos : 0 < 2 * ν - 1 := by linarith only [hν.1]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.rpow_le_rpow (by linarith) (by linarith) hpos.le) _)
    (sq_nonneg ξ)) hpos.le

/-- `ε`-shifted fractional power-law lag `G_{ν, ε}(t) := ξ (t + ε)^{ν - 1}`
(`\label{eq:def_shifted_frac_kernel}`). -/
noncomputable def shiftedFracLag (ξ ν ε t : ℝ) : ℝ := ξ * (t + ε) ^ (ν - 1)
/-- Pointwise evaluation of `shiftedFracLag`. -/
@[simp] theorem shiftedFracLag_apply (ξ ν ε t : ℝ) :
    shiftedFracLag ξ ν ε t = ξ * (t + ε) ^ (ν - 1) := by rfl
/-- Unapplied definitional unfolding of `shiftedFracLag`. -/
theorem shiftedFracLag_def (ξ ν ε : ℝ) :
    shiftedFracLag ξ ν ε = fun t ↦ ξ * (t + ε) ^ (ν - 1) := by rfl

/-- Causal `ε`-shifted (and unshifted `ε = 0`) fractional Volterra propagator
`G(t, s) := 1_{s < t} ξ (t - s + ε)^{ν - 1}` (`\label{power-prop}` and
`\label{eq:def_shifted_frac_kernel}`). -/
noncomputable def shiftedFracKernel (ξ ν ε t s : ℝ) : ℝ :=
  if s < t then shiftedFracLag ξ ν ε (t - s) else 0
/-- Pointwise evaluation of `shiftedFracKernel`. -/
@[simp] theorem shiftedFracKernel_apply (ξ ν ε t s : ℝ) :
    shiftedFracKernel ξ ν ε t s = if s < t then shiftedFracLag ξ ν ε (t - s) else 0 := by rfl
/-- Unapplied definitional unfolding of `shiftedFracKernel`. -/
theorem shiftedFracKernel_def (ξ ν ε : ℝ) :
    shiftedFracKernel ξ ν ε = fun t s ↦ if s < t then shiftedFracLag ξ ν ε (t - s) else 0 := by rfl

private theorem shiftedFrac_slice_forward {ξ ν ε t : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hν : ν ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    IntegrableOn (fun s ↦ |shiftedFracKernel ξ ν ε t s| ^ 2) (Set.Icc 0 t) ∧
      (∫ s in Set.Icc 0 t, |shiftedFracKernel ξ ν ε t s| ^ 2) =
        ξ ^ 2 * ((t + ε) ^ (2 * ν - 1) - ε ^ (2 * ν - 1)) / (2 * ν - 1) := by
  let g : ℝ → ℝ := fun s ↦ ξ ^ 2 * ((t + ε) - s) ^ (2 * ν - 2)
  have hr : -1 < 2 * ν - 2 := by linarith only [hν.1]
  have hg_ii : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_sub_rpow hr 0 t).const_mul (ξ ^ 2)
  have heq_ico : EqOn (fun s ↦ |shiftedFracKernel ξ ν ε t s| ^ 2) g (Set.Ico 0 t) := fun s hs ↦ by
    simp only [shiftedFracKernel_apply, hs.2, ↓reduceIte, shiftedFracLag_apply, sq_abs, mul_pow, g]
    rw [show t - s + ε = t + ε - s by ring, ← Real.rpow_natCast (_ ^ (ν - 1)) 2,
      ← Real.rpow_mul (by linarith [hs.2])]
    congr 2; push_cast; ring
  have hg_ico : IntegrableOn g (Set.Ico 0 t) := by
    rw [IntegrableOn, restrict_Ico_eq_restrict_Icc, ← restrict_Ioc_eq_restrict_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hg_ii
  refine ⟨by rw [IntegrableOn, ← restrict_Ico_eq_restrict_Icc]
             exact hg_ico.congr_fun heq_ico.symm measurableSet_Ico, ?_⟩
  rw [← restrict_Ico_eq_restrict_Icc, setIntegral_congr_fun measurableSet_Ico heq_ico,
    restrict_Ico_eq_restrict_Icc, ← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le ht]
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (2 * ν - 2)) (t + ε),
    show t + ε - t = ε by ring, show t + ε - 0 = t + ε by ring, integral_rpow (Or.inl hr),
    show 2 * ν - 2 + 1 = 2 * ν - 1 by ring, mul_div_assoc]

private theorem shiftedFrac_slice_dual {T ξ ν ε t : ℝ} (ht : t ∈ Set.Icc 0 T) (hε : 0 ≤ ε)
    (hν : ν ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    IntegrableOn (fun s ↦ |shiftedFracKernel ξ ν ε s t| ^ 2) (Set.Icc t T) ∧
      (∫ s in Set.Icc t T, |shiftedFracKernel ξ ν ε s t| ^ 2) =
        ξ ^ 2 * ((T - t + ε) ^ (2 * ν - 1) - ε ^ (2 * ν - 1)) / (2 * ν - 1) := by
  let g : ℝ → ℝ := fun s ↦ ξ ^ 2 * (s + (-t + ε)) ^ (2 * ν - 2)
  have hr : -1 < 2 * ν - 2 := by linarith only [hν.1]
  have hg_ii : IntervalIntegrable g volume t T :=
    (intervalIntegrable_add_rpow hr t T).const_mul (ξ ^ 2)
  have heq_ioc : EqOn (fun s ↦ |shiftedFracKernel ξ ν ε s t| ^ 2) g (Set.Ioc t T) := fun s hs ↦ by
    simp only [shiftedFracKernel_apply, hs.1, ↓reduceIte, shiftedFracLag_apply, sq_abs, mul_pow, g]
    rw [show s - t + ε = s + (-t + ε) by ring, ← Real.rpow_natCast (_ ^ (ν - 1)) 2,
      ← Real.rpow_mul (by linarith [hs.1])]
    congr 2; push_cast; ring
  refine ⟨by rw [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
             exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mp hg_ii).congr_fun
               heq_ioc.symm measurableSet_Ioc, ?_⟩
  rw [← restrict_Ioc_eq_restrict_Icc, setIntegral_congr_fun measurableSet_Ioc heq_ioc,
    ← intervalIntegral.integral_of_le ht.2]
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun u ↦ u ^ (2 * ν - 2)) (-t + ε),
    show t + (-t + ε) = ε by ring, show T + (-t + ε) = T - t + ε by ring,
    integral_rpow (Or.inl hr), show 2 * ν - 2 + 1 = 2 * ν - 1 by ring, mul_div_assoc]

/-- Admissibility of `shiftedFracKernel ξ ν ε` for `0 ≤ ε` and `ν ∈ (1 / 2, 1)` (incl. `ε = 0`). -/
theorem isAdmissibleKernel_shiftedFracKernel (T ξ ν ε : ℝ) (hε : 0 ≤ ε)
    (hν : ν ∈ Set.Ioo (1 / 2 : ℝ) 1) : IsAdmissibleKernel T (shiftedFracKernel ξ ν ε) := by
  rw [isAdmissibleKernel_iff]
  refine ⟨Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
    (measurable_subtype_coe.comp measurable_fst))
    (measurable_const.mul ((((measurable_subtype_coe.comp measurable_fst).sub
      (measurable_subtype_coe.comp measurable_snd)).add measurable_const).pow_const (ν - 1)))
    measurable_const,
    ξ ^ 2 * ((max T 0 + ε) ^ (2 * ν - 1) - ε ^ (2 * ν - 1)) / (2 * ν - 1), fun t ht ↦ ?_⟩
  obtain ⟨hint, hval⟩ := shiftedFrac_slice_forward ht.1 hε hν
  exact ⟨hint, hval.trans_le (shiftedFrac_bound_mono ht.1 (ht.2.trans (le_max_left T 0)) hε hν)⟩

/-- Dual square-integrability of `shiftedFracKernel ξ ν ε` for `0 ≤ ε` and `ν ∈ (1 / 2, 1)`. -/
theorem isAdmissibleDualKernel_shiftedFracKernel (T ξ ν ε : ℝ) (hε : 0 ≤ ε)
    (hν : ν ∈ Set.Ioo (1 / 2 : ℝ) 1) : IsAdmissibleDualKernel T (shiftedFracKernel ξ ν ε) := by
  rw [isAdmissibleDualKernel_iff]
  refine ⟨((isAdmissibleKernel_iff _ _).mp (isAdmissibleKernel_shiftedFracKernel T ξ ν ε hε hν)).1,
    ξ ^ 2 * ((max T 0 + ε) ^ (2 * ν - 1) - ε ^ (2 * ν - 1)) / (2 * ν - 1), fun t ht ↦ ?_⟩
  obtain ⟨hint, hval⟩ := shiftedFrac_slice_dual ht hε hν
  exact ⟨hint, hval.trans_le (shiftedFrac_bound_mono (sub_nonneg.mpr ht.2)
    ((sub_le_self T ht.1).trans (le_max_left T 0)) hε hν)⟩

/-- Value of `kernelConst T (shiftedFracKernel ξ ν ε)` for `0 ≤ T`, `0 ≤ ε`, `ν ∈ (1 / 2, 1)`. -/
theorem kernelConst_shiftedFracKernel {T ξ ν ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hν : ν ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    kernelConst T (shiftedFracKernel ξ ν ε) =
      ξ ^ 2 * ((T + ε) ^ (2 * ν - 1) - ε ^ (2 * ν - 1)) / (2 * ν - 1) := by
  refine le_antisymm (by
    rw [kernelConst_def]; refine csSup_le ((Set.nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [(shiftedFrac_slice_forward ht.1 hε hν).2]
    exact shiftedFrac_bound_mono ht.1 ht.2 hε hν) ?_
  have hle := setIntegral_sq_le_kernelConst
    (isAdmissibleKernel_shiftedFracKernel T ξ ν ε hε hν) ⟨hT, le_rfl⟩
  rwa [(shiftedFrac_slice_forward hT hε hν).2] at hle

/-- Exact value of `dualKernelConst T (shiftedFracKernel ξ ν ε)` for `0 ≤ T`, `0 ≤ ε`,
`ν ∈ (1 / 2, 1)`. -/
theorem dualKernelConst_shiftedFracKernel {T ξ ν ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hν : ν ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    dualKernelConst T (shiftedFracKernel ξ ν ε) =
      ξ ^ 2 * ((T + ε) ^ (2 * ν - 1) - ε ^ (2 * ν - 1)) / (2 * ν - 1) := by
  refine le_antisymm (by
    rw [dualKernelConst_def]; refine csSup_le ((Set.nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [(shiftedFrac_slice_dual ht hε hν).2]
    exact shiftedFrac_bound_mono (sub_nonneg.mpr ht.2) (sub_le_self T ht.1) hε hν) ?_
  have hle := setIntegral_sq_le_dualKernelConst
    (isAdmissibleDualKernel_shiftedFracKernel T ξ ν ε hε hν) ⟨le_rfl, hT⟩
  simpa only [sub_zero] using (shiftedFrac_slice_dual ⟨le_rfl, hT⟩ hε hν).2.symm.trans_le hle

end ShiftedFracKernel

section FractionalApproximationLoss

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  have heq : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
  rw [heq]; exact IntervalIntegrable.sum s hf

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsi : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s hsi), ih hsi]

private theorem intervalIntegral_exp_neg_mul {T c : ℝ} (hc : 0 < c) :
    ∫ t in (0 : ℝ)..T, Real.exp (-c * t) = (1 - Real.exp (-c * T)) / c := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) (by linarith : -c ≠ 0)]
  simp only [mul_zero, integral_exp, Real.exp_zero, smul_eq_mul, neg_mul]
  rw [inv_neg, div_eq_inv_mul]; ring

private theorem intervalIntegral_rpow_mul_exp_neg {T ν ε r : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hν : 0 < ν) (hr : 0 < r) :
    ∫ t in (0 : ℝ)..T, (t + ε) ^ (ν - 1) * Real.exp (-r * t) =
      (Real.exp (r * ε) / r ^ ν) * Real.Gamma ν *
        (TauCeti.regularizedGamma ν (r * (T + ε)) - TauCeti.regularizedGamma ν (r * ε)) := by
  let φ : ℝ → ℝ := fun u ↦ u ^ (ν - 1) * Real.exp (-u)
  have hcongr : EqOn (fun t ↦ (t + ε) ^ (ν - 1) * Real.exp (-r * t))
      (fun t ↦ (Real.exp (r * ε) / r ^ (ν - 1)) * φ (r * t + r * ε)) (uIcc 0 T) := by
    rw [uIcc_of_le hT]; intro t ht
    have hrpow : (r * t + r * ε) ^ (ν - 1) = r ^ (ν - 1) * (t + ε) ^ (ν - 1) := by
      rw [show r * t + r * ε = r * (t + ε) by ring, Real.mul_rpow hr.le (by linarith [ht.1])]
    have hexp : Real.exp (r * ε) * Real.exp (-(r * t + r * ε)) = Real.exp (-r * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hr_ne : r ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    dsimp only [φ]; rw [hrpow, ← hexp]; field_simp [hr_ne]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (f := φ) hr.ne' (r * ε), smul_eq_mul,
    show r * 0 + r * ε = r * ε by ring, show r * T + r * ε = r * (T + ε) by ring]
  have hφ_int : ∀ a b : ℝ, IntervalIntegrable φ volume a b :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith)
  have hdiff : ∫ u in (r * ε)..(r * (T + ε)), φ u =
      TauCeti.lowerIncompleteGamma ν (r * (T + ε)) - TauCeti.lowerIncompleteGamma ν (r * ε) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hφ_int 0 (r * ε)) (hφ_int (r * ε) (r * (T + ε)))
    have h1 := TauCeti.lowerIncompleteGamma_eq_integral (s := ν) (mul_nonneg hr.le hε)
    have h2 := TauCeti.lowerIncompleteGamma_eq_integral (s := ν)
      (mul_nonneg hr.le (add_nonneg hT hε))
    dsimp only [φ] at hadj ⊢; linarith
  have hG : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hreg : ∀ x : ℝ, TauCeti.lowerIncompleteGamma ν x =
      Real.Gamma ν * TauCeti.regularizedGamma ν x := fun x ↦ by
    rw [TauCeti.regularizedGamma_eq_div, mul_div_cancel₀ _ hG]
  have hr_pow : r ^ (ν - 1) * r = r ^ ν := by
    simpa only [Real.rpow_one, sub_add_cancel] using (Real.rpow_add hr (ν - 1) 1).symm
  have hpref : (Real.exp (r * ε) / r ^ (ν - 1)) * r⁻¹ = Real.exp (r * ε) / r ^ ν := by
    rw [← div_eq_mul_inv, div_div, hr_pow]
  rw [hdiff, hreg (r * (T + ε)), hreg (r * ε), ← mul_sub,
    show Real.exp (r * ε) / r ^ (ν - 1) * (r⁻¹ * (Real.Gamma ν *
      (TauCeti.regularizedGamma ν (r * (T + ε)) - TauCeti.regularizedGamma ν (r * ε)))) =
      ((Real.exp (r * ε) / r ^ (ν - 1)) * r⁻¹) * Real.Gamma ν *
        (TauCeti.regularizedGamma ν (r * (T + ε)) - TauCeti.regularizedGamma ν (r * ε)) by ring,
    hpref]

/-- Exact closed-form `L²([0, T])` approximation loss between the `ε`-shifted fractional kernel lag
`G_{ν, ε}` and the `p`-factor multi-exponential lag `G_p`
(`\label{eq:loss_approximate_fractional_kernel}`). -/
theorem integral_sq_shiftedFracLag_sub_sumExpLag {T ξ ν ε : ℝ} {p : ℕ}
    {ξ_vec x_vec : Fin p → ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε) (hν : ν ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hx : ∀ i : Fin p, 0 < x_vec i) :
    ∫ t in Set.Icc 0 T, (shiftedFracLag ξ ν ε t - sumExpLag p ξ_vec x_vec t) ^ 2 =
      (∑ i : Fin p, ∑ j : Fin p, (ξ_vec i * ξ_vec j) / (x_vec i + x_vec j) *
        (1 - Real.exp (-(x_vec i + x_vec j) * T))) +
      ξ ^ 2 * (((T + ε) ^ (2 * ν - 1) - ε ^ (2 * ν - 1)) / (2 * ν - 1)) -
      2 * ξ * ∑ i : Fin p, (ξ_vec i * Real.exp (x_vec i * ε) / (x_vec i) ^ ν) * Real.Gamma ν *
        (TauCeti.regularizedGamma ν (x_vec i * (T + ε)) -
          TauCeti.regularizedGamma ν (x_vec i * ε)) := by
  have hr1 : -1 < 2 * ν - 2 := by linarith only [hν.1]
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hT]
  let f₁ : ℝ → ℝ := fun t ↦ (sumExpLag p ξ_vec x_vec t) ^ 2
  let f₂ : ℝ → ℝ := fun t ↦ ξ ^ 2 * (t + ε) ^ (2 * ν - 2)
  let g : Fin p → ℝ → ℝ := fun i t ↦ ξ_vec i * ((t + ε) ^ (ν - 1) * Real.exp (-x_vec i * t))
  let f₃ : ℝ → ℝ := fun t ↦ 2 * ξ * ∑ i : Fin p, g i t
  have hcongr : EqOn (fun t ↦ (shiftedFracLag ξ ν ε t - sumExpLag p ξ_vec x_vec t) ^ 2)
      (fun t ↦ f₁ t + f₂ t - f₃ t) (uIcc 0 T) := by
    rw [uIcc_of_le hT]; intro t ht
    have hsq : (shiftedFracLag ξ ν ε t) ^ 2 = f₂ t := by
      simp only [shiftedFracLag_apply, mul_pow, f₂]
      rw [← Real.rpow_natCast ((t + ε) ^ (ν - 1)) 2, ← Real.rpow_mul (by linarith [ht.1])]
      congr 2; push_cast; ring
    have hcross : 2 * (shiftedFracLag ξ ν ε t * sumExpLag p ξ_vec x_vec t) = f₃ t := by
      simp only [shiftedFracLag_apply, sumExpLag_apply, f₃, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only; rw [show (shiftedFracLag ξ ν ε t - sumExpLag p ξ_vec x_vec t) ^ 2 =
      f₁ t + (shiftedFracLag ξ ν ε t) ^ 2 -
        2 * (shiftedFracLag ξ ν ε t * sumExpLag p ξ_vec x_vec t) by dsimp only [f₁]; ring,
      hsq, hcross]
  have hf₁ : IntervalIntegrable f₁ volume 0 T :=
    (show Continuous f₁ by dsimp only [f₁]; rw [sumExpLag_def]; fun_prop).intervalIntegrable 0 T
  have hf₂ : IntervalIntegrable f₂ volume 0 T := (intervalIntegrable_add_rpow hr1 0 T).const_mul _
  have hg_ii : ∀ i : Fin p, IntervalIntegrable (g i) volume 0 T := fun i ↦
    ((intervalIntegrable_add_rpow (by linarith only [hν.1]) 0 T).mul_continuousOn
      (Continuous.continuousOn (by fun_prop))).const_mul (ξ_vec i)
  have hf₃ : IntervalIntegrable f₃ volume 0 T :=
    (intervalIntegrable_finset_sum Finset.univ fun i _ ↦ hg_ii i).const_mul (2 * ξ)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub (hf₁.add hf₂) hf₃,
    intervalIntegral.integral_add hf₁ hf₂]
  have val₁ : ∫ t in (0 : ℝ)..T, f₁ t = ∑ i : Fin p, ∑ j : Fin p,
      (ξ_vec i * ξ_vec j) / (x_vec i + x_vec j) * (1 - Real.exp (-(x_vec i + x_vec j) * T)) := by
    have hf₁_eq : f₁ = fun t ↦ ∑ i : Fin p, ∑ j : Fin p,
        (ξ_vec i * ξ_vec j) * Real.exp (-(x_vec i + x_vec j) * t) := by
      ext t; simp only [f₁, sumExpLag_apply, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ξ_vec i * Real.exp (-x_vec i * t) * (ξ_vec j * Real.exp (-x_vec j * t)) =
        (ξ_vec i * ξ_vec j) * (Real.exp (-x_vec i * t) * Real.exp (-x_vec j * t)) by ring,
        ← Real.exp_add]; congr 2; ring
    rw [hf₁_eq, intervalIntegral_finset_sum Finset.univ
      (fun i _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 T)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_finset_sum Finset.univ
      (fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 T)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_mul (add_pos (hx i) (hx j))]
    ring
  have val₂ : ∫ t in (0 : ℝ)..T, f₂ t =
      ξ ^ 2 * (((T + ε) ^ (2 * ν - 1) - ε ^ (2 * ν - 1)) / (2 * ν - 1)) := by
    dsimp only [f₂]; rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun u ↦ u ^ (2 * ν - 2)) ε, zero_add,
      integral_rpow (Or.inl hr1), show 2 * ν - 2 + 1 = 2 * ν - 1 by ring]
  have val₃ : ∫ t in (0 : ℝ)..T, f₃ t =
      2 * ξ * ∑ i : Fin p, (ξ_vec i * Real.exp (x_vec i * ε) / (x_vec i) ^ ν) * Real.Gamma ν *
        (TauCeti.regularizedGamma ν (x_vec i * (T + ε)) -
          TauCeti.regularizedGamma ν (x_vec i * ε)) := by
    dsimp only [f₃]; rw [intervalIntegral.integral_const_mul,
      intervalIntegral_finset_sum Finset.univ fun i _ ↦ hg_ii i]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [g]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_rpow_mul_exp_neg hT hε (by linarith only [hν.1]) (hx i)]; ring
  rw [val₁, val₂, val₃]

end FractionalApproximationLoss

end Papers.arxiv_2503_04323
