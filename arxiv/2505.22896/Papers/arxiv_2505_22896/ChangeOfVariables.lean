module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22896.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Change of Variables Compatibility

Formalizes Section 3.2 of R. D. George and C. Vignat, "Exploring Integration by Differentiation"
(`arXiv:2505.22896`, `paper2.tex:364-383`), verifying that
integration by differentiation commutes with change of variables on both finite intervals and the
half-line `(0, ∞)`.

## Main declarations

* `Papers.«arxiv-2505.22896».pseudoDiffOp_laplace_interval`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_laplace_interval_comp`,
  `Papers.«arxiv-2505.22896».laplace_interval_comp_compatibility`,
  `Papers.«arxiv-2505.22896».laplace_Ioi_comp_compatibility`,
  `Papers.«arxiv-2505.22896».laplace_Ioi_zero_comp_compatibility`
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Interval Nat

section ChangeOfVariables

private lemma hasDerivAt_exp_neg_mul' (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * y))) (-y * Real.exp (-(x * y))) x := by
  simpa [neg_mul, mul_comm] using ((hasDerivAt_id x).mul_const y).neg.exp

private lemma exp_neg_mul_le_of_ball' {u y x M : ℝ} (hu : u ∈ Metric.ball y 1) (hx : |x| ≤ M) :
    Real.exp (-(x * u)) ≤ Real.exp ((|y| + 1) * M) := by
  have hu_abs : |u| ≤ |y| + 1 := by
    have : |u - y| < 1 := by simpa [Real.dist_eq] using hu
    linarith [abs_sub_abs_le_abs_sub u y]
  refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ?_)
  rw [abs_mul, mul_comm |x| |u|]
  exact mul_le_mul hu_abs hx (abs_nonneg _) (by positivity)

private lemma pseudoDiffOp_neg' (c : ℕ → ℝ) (Φ : ℝ → ℝ) (y : ℝ) :
    pseudoDiffOp c (fun u : ℝ ↦ -Φ u) y = -pseudoDiffOp c Φ y := by
  simp only [pseudoDiffOp_apply, smul_eq_mul, iteratedDeriv_fun_neg, mul_neg, tsum_neg]

private lemma Icc_bound_of_mem_Ioc' {a b x : ℝ} (hx : x ∈ Ioc a b) : |x| ≤ max |a| |b| := by
  have hx' : x ∈ Icc a b := Ioc_subset_Icc_self hx
  exact abs_le.mpr ⟨by linarith [abs_le.mp (le_max_left |a| |b|), hx'.1],
    by linarith [abs_le.mp (le_max_right |a| |b|), hx'.2]⟩

private lemma integrableOn_hasSum_of_summable_integral_norm' {I : Set ℝ} (hI : MeasurableSet I)
    {u : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hu_int : ∀ n : ℕ, IntegrableOn (u n) I)
    (hu_sum : Summable fun n : ℕ ↦ ∫ x in I, ‖u n x‖)
    (hF : ∀ x ∈ I, HasSum (fun n : ℕ ↦ u n x) (F x)) :
    IntegrableOn F I := by
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun N x ↦ ∑ n ∈ Finset.range N, u n x)
      (fun N ↦ (integrable_finsetSum (Finset.range N) fun n _ ↦ hu_int n).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hI] with x hx
    exact (hF x hx).tendsto_sum_nat
  · refine lt_of_le_of_lt (b := ∑' n : ℕ, ∫⁻ x in I, ‖u n x‖ₑ) ?_ (lt_top_iff_ne_top.mpr ?_)
    · calc ∫⁻ x in I, ‖F x‖ₑ
          ≤ ∫⁻ x in I, ∑' n : ℕ, ‖u n x‖ₑ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hI] with x hx
            rw [← (hF x hx).tsum_eq]
            exact eNorm_tsum_le_tsum_eNorm
        _ = ∑' n : ℕ, ∫⁻ x in I, ‖u n x‖ₑ :=
            lintegral_tsum fun n ↦ (hu_int n).aestronglyMeasurable.eNorm
    · have heq : ∀ n : ℕ, ∫⁻ x in I, ‖u n x‖ₑ = ‖∫ x in I, ‖u n x‖‖ₑ := fun n ↦ by
        have hnn : 0 ≤ ∫ x in I, ‖u n x‖ := integral_nonneg fun x ↦ norm_nonneg (u n x)
        rw [show (fun x ↦ ‖u n x‖ₑ) = fun x ↦ ENNReal.ofReal ‖u n x‖ from
          funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs],
          ← ofReal_integral_eq_lintegral_ofReal (hu_int n).norm (.of_forall fun _ ↦ norm_nonneg _),
          Real.eNorm_eq_ofReal hnn]
      simp_rw [heq]
      exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hu_sum.abs

/-- Finite-interval Laplace integration by differentiation for arbitrary ordered bounds `u₀, u₁ : ℝ`
and all `y : ℝ` (`paper2.tex:374`). -/
theorem pseudoDiffOp_laplace_interval (u₀ u₁ : ℝ) {c : ℕ → ℝ} {y : ℝ}
    (habs : Summable fun n : ℕ ↦ |c n| * (max |u₀| |u₁|) ^ n) :
    ∫ u in u₀..u₁, (∑' n : ℕ, c n * u ^ n) * Real.exp (-(u * y)) =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ u in u₀..u₁, Real.exp (-(u * w))) y := by
  have hle_case : ∀ a b : ℝ, a ≤ b →
      Summable (fun n : ℕ ↦ |c n| * (max |a| |b|) ^ n) →
      ∫ u in a..b, (∑' n : ℕ, c n * u ^ n) * Real.exp (-(u * y)) =
        pseudoDiffOp c (fun w : ℝ ↦ ∫ u in a..b, Real.exp (-(u * w))) y := by
    intro a b hab habs_ab
    let M : ℝ := max |a| |b|
    have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
    have hint : ∀ n : ℕ, ∀ w ∈ Metric.ball y 1,
        IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-(w * u)) * 1) (Ioc a b) := fun n w _ ↦
      ((ContinuousOn.mul
        (by fun_prop : Continuous fun u : ℝ ↦ u ^ n * Real.exp (-(w * u))).continuousOn
        (by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)).continuousOn).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioc a b) ∧
        ∀ w ∈ Metric.ball y 1, ∀ u ∈ Ioc a b,
          ‖(-u) ^ (n + 1) * Real.exp (-(w * u)) * 1‖ ≤ B u := fun n ↦ by
      refine ⟨fun _ ↦ M ^ (n + 1) * Real.exp ((|y| + 1) * M),
        integrableOn_const (hs := measure_Ioc_lt_top.ne), ?_⟩
      intro w hw u hu
      have huM : |u| ≤ M := Icc_bound_of_mem_Ioc' hu
      have hexp : Real.exp (-(w * u)) ≤ Real.exp ((|y| + 1) * M) := by
        rw [mul_comm w u]; exact exp_neg_mul_le_of_ball' hw huM
      rw [mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) huM _) hexp
        (Real.exp_pos _).le (pow_nonneg hM _)
    have hderiv := iteratedDeriv_setIntegral_exp_neg_mul measurableSet_Ioc hint hdom
    have hint_c : ∀ n : ℕ,
        IntegrableOn (fun u : ℝ ↦ c n * u ^ n * Real.exp (-(y * u)) * 1) (Ioc a b) := fun n ↦
      (by fun_prop : Continuous fun u : ℝ ↦ c n * u ^ n * Real.exp (-(y * u)) * 1).continuousOn
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsumnorm : Summable fun n : ℕ ↦
        ∫ u in Ioc a b, ‖c n * u ^ n * Real.exp (-(y * u)) * 1‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (habs_ab.mul_right (Real.exp (|y| * M) * (b - a)))
      have hle : ∫ u in Ioc a b, ‖c n * u ^ n * Real.exp (-(y * u)) * 1‖ ≤
          ∫ _ in Ioc a b, |c n| * M ^ n * Real.exp (|y| * M) := by
        refine setIntegral_mono_on (hint_c n).norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
        have huM : |u| ≤ M := Icc_bound_of_mem_Ioc' hu
        have hexp : Real.exp (-(y * u)) ≤ Real.exp (|y| * M) :=
          Real.exp_le_exp.mpr ((neg_le_abs _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left huM (abs_nonneg y)))
        rw [mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) huM _)
          (abs_nonneg _)) hexp (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (pow_nonneg hM _))
      refine hle.trans ?_
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
      exact le_of_eq (by ring)
    have hset := pseudoDiffOp_laplace_set measurableSet_Ioc hint_c hsumnorm
      (fun n ↦ hderiv n y (Metric.mem_ball_self zero_lt_one))
    have hrew : (fun w : ℝ ↦ ∫ u in a..b, Real.exp (-(u * w))) =
        fun w : ℝ ↦ ∫ u in Ioc a b, Real.exp (-(w * u)) * 1 := by
      ext w; rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [mul_comm u w, mul_one]
    rw [hrew, ← hset, intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [mul_one, mul_comm y u]
  rcases le_total u₀ u₁ with h | h
  · exact hle_case u₀ u₁ h habs
  · rw [intervalIntegral.integral_symm u₁ u₀,
      show (fun w : ℝ ↦ ∫ u in u₀..u₁, Real.exp (-(u * w))) =
        fun w ↦ -(∫ u in u₁..u₀, Real.exp (-(u * w))) from
        funext fun w ↦ intervalIntegral.integral_symm u₁ u₀,
      pseudoDiffOp_neg',
      hle_case u₁ u₀ h (by simpa only [max_comm] using habs)]

/-- Change-of-variables Laplace differentiation on `[a, b]` (`paper2.tex:378-381`):
`∫_a^b f(φ(x)) e^{-φ(x) y} φ'(x) dx = f(-∂_y) ∫_a^b e^{-φ(x) y} φ'(x) dx`. -/
theorem pseudoDiffOp_laplace_interval_comp {a b : ℝ} {phi phi' : ℝ → ℝ} {c : ℕ → ℝ} {R y : ℝ}
    (hphi : ∀ x ∈ uIcc a b, HasDerivAt phi (phi' x) x)
    (hphi' : ContinuousOn phi' (uIcc a b))
    (hR : ∀ x ∈ uIcc a b, |phi x| ≤ R)
    (habs : Summable fun n : ℕ ↦ |c n| * R ^ n) :
    ∫ x in a..b, (∑' n : ℕ, c n * (phi x) ^ n) * Real.exp (-(phi x * y)) * phi' x =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ x in a..b, Real.exp (-(phi x * w)) * phi' x) y := by
  let f : ℝ → ℝ := fun u ↦ ∑' n : ℕ, c n * u ^ n
  have hf_cont : ContinuousOn (fun u : ℝ ↦ f u * Real.exp (-(u * y))) (phi '' uIcc a b) := by
    have hf_ser : ContinuousOn f (phi '' uIcc a b) := by
      refine continuousOn_tsum
        (fun n ↦ (by fun_prop : Continuous fun u : ℝ ↦ c n * u ^ n).continuousOn) habs ?_
      intro n u ⟨x, hx, hux⟩
      rw [← hux, Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hR x hx) n) (abs_nonneg _)
    exact hf_ser.mul (by fun_prop)
  have hlhs : ∫ x in a..b, f (phi x) * Real.exp (-(phi x * y)) * phi' x =
      ∫ u in phi a..phi b, f u * Real.exp (-(u * y)) :=
    intervalIntegral.integral_comp_mul_deriv' hphi hphi' hf_cont
  have hrhs_fun : (fun w : ℝ ↦ ∫ x in a..b, Real.exp (-(phi x * w)) * phi' x) =
      fun w : ℝ ↦ ∫ u in phi a..phi b, Real.exp (-(u * w)) := by
    ext w
    exact intervalIntegral.integral_comp_mul_deriv hphi hphi'
      (by fun_prop : Continuous fun u ↦ Real.exp (-(u * w)))
  have habs_ab : Summable fun n : ℕ ↦ |c n| * (max |phi a| |phi b|) ^ n := by
    have hM_le : max |phi a| |phi b| ≤ R := max_le (hR a left_mem_uIcc) (hR b right_mem_uIcc)
    refine habs.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hM_le n)
      (abs_nonneg _)
  rw [hlhs, hrhs_fun]
  exact pseudoDiffOp_laplace_interval (phi a) (phi b) habs_ab

/-- Full finite-interval change-of-variables compatibility chain (`paper2.tex:367-382`):
`∫_a^b f(φ(x)) e^{-φ(x) y} φ'(x) dx = f(-∂_y) ∫_a^b e^{-φ(x) y} φ'(x) dx
  = f(-∂_y) ∫_{φ a}^{φ b} e^{-u y} du = ∫_{φ a}^{φ b} f(u) e^{-u y} du`. -/
theorem laplace_interval_comp_compatibility {a b : ℝ} {phi phi' : ℝ → ℝ} {c : ℕ → ℝ} {R y : ℝ}
    (hphi : ∀ x ∈ uIcc a b, HasDerivAt phi (phi' x) x)
    (hphi' : ContinuousOn phi' (uIcc a b))
    (hR : ∀ x ∈ uIcc a b, |phi x| ≤ R)
    (habs : Summable fun n : ℕ ↦ |c n| * R ^ n) :
    (∫ x in a..b, (∑' n : ℕ, c n * (phi x) ^ n) * Real.exp (-(phi x * y)) * phi' x =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ x in a..b, Real.exp (-(phi x * w)) * phi' x) y) ∧
    (pseudoDiffOp c (fun w : ℝ ↦ ∫ x in a..b, Real.exp (-(phi x * w)) * phi' x) y =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ u in phi a..phi b, Real.exp (-(u * w))) y) ∧
    (pseudoDiffOp c (fun w : ℝ ↦ ∫ u in phi a..phi b, Real.exp (-(u * w))) y =
      ∫ u in phi a..phi b, (∑' n : ℕ, c n * u ^ n) * Real.exp (-(u * y))) := by
  have hrhs_fun : (fun w : ℝ ↦ ∫ x in a..b, Real.exp (-(phi x * w)) * phi' x) =
      fun w : ℝ ↦ ∫ u in phi a..phi b, Real.exp (-(u * w)) := funext fun w ↦
    intervalIntegral.integral_comp_mul_deriv hphi hphi'
      (by fun_prop : Continuous fun u ↦ Real.exp (-(u * w)))
  have habs_ab : Summable fun n : ℕ ↦ |c n| * (max |phi a| |phi b|) ^ n := by
    have hM_le : max |phi a| |phi b| ≤ R := max_le (hR a left_mem_uIcc) (hR b right_mem_uIcc)
    refine habs.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hM_le n)
      (abs_nonneg _)
  have h1 := pseudoDiffOp_laplace_interval_comp (y := y) hphi hphi' hR habs
  have h2 : pseudoDiffOp c (fun w : ℝ ↦ ∫ x in a..b, Real.exp (-(phi x * w)) * phi' x) y =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ u in phi a..phi b, Real.exp (-(u * w))) y := by rw [hrhs_fun]
  have h3 := (pseudoDiffOp_laplace_interval (phi a) (phi b) (y := y) habs_ab).symm
  exact ⟨h1, h2, h3⟩

private lemma phi_le_of_mem_Ici {a x : ℝ} {phi phi' : ℝ → ℝ}
    (hphi : ContinuousOn phi (Ici a))
    (hphi_deriv : ∀ t ∈ Ioi a, HasDerivAt phi (phi' t) t)
    (hphi'_nn : ∀ t ∈ Ioi a, 0 ≤ phi' t) (hx : x ∈ Ici a) :
    phi a ≤ phi x := by
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hax
  · exact le_rfl
  · have hmono : MonotoneOn phi (Icc a x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a x) (hphi.mono Icc_subset_Ici_self)
        (fun t ht ↦ by
          have ht' : t ∈ Ioo a x := interior_Icc (a := a) (b := x) ▸ ht
          exact (hphi_deriv t ht'.1).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht' : t ∈ Ioo a x := interior_Icc (a := a) (b := x) ▸ ht
          rw [(hphi_deriv t ht'.1).deriv]
          exact hphi'_nn t ht'.1
    exact hmono (left_mem_Icc.mpr hax.le) (right_mem_Icc.mpr hax.le) hax.le

private lemma integrableOn_comp_mul_deriv_Ioi_of_nonneg {a : ℝ} {phi phi' g : ℝ → ℝ}
    (hphi : ContinuousOn phi (Ici a))
    (hphi_deriv : ∀ x ∈ Ioi a, HasDerivAt phi (phi' x) x)
    (hphi'_nn : ∀ x ∈ Ioi a, 0 ≤ phi' x)
    (hg : IntegrableOn g (Ioi (phi a))) :
    IntegrableOn (fun x : ℝ ↦ g (phi x) * phi' x) (Ioi a) := by
  have hfi : ∀ b : ℝ, IntegrableOn (fun x : ℝ ↦ g (phi x) * phi' x) (Ioc a b) := fun b ↦ by
    rcases le_or_gt b a with hba | hab
    · simp [Ioc_eq_empty_of_le hba]
    · have hIab : uIcc a b ⊆ Ici a := by rw [uIcc_of_le hab.le]; exact Icc_subset_Ici_self
      have hIoo : Ioo (min a b) (max a b) ⊆ Ioi a := by
        rw [min_eq_left hab.le]; exact Ioo_subset_Ioi_self
      have hphi_ab : ContinuousOn phi (uIcc a b) := hphi.mono hIab
      have hphi_deriv_ab : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt phi (phi' x) x :=
        fun x hx ↦ hphi_deriv x (hIoo hx)
      have hphi'_nn_ab : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ phi' x :=
        fun x hx ↦ hphi'_nn x (hIoo hx)
      have hphia_le : phi a ≤ phi b := phi_le_of_mem_Ici hphi hphi_deriv hphi'_nn hab.le
      have hg_int : IntervalIntegrable g volume (phi a) (phi b) :=
        intervalIntegrable_iff_integrableOn_Ioc_of_le hphia_le |>.mpr
          (hg.mono_set Ioc_subset_Ioi_self)
      have hcomp_int := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
        hphi_ab hphi_deriv_ab hphi'_nn_ab).mpr hg_int
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hcomp_int
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (∫ u in Ioi (phi a), |g u|) a
    (b := id) hfi tendsto_id ?_
  filter_upwards [Ioi_mem_atTop a] with b (hb : a < b)
  change ∫ x in a..b, ‖g (phi x) * phi' x‖ ≤ ∫ u in Ioi (phi a), |g u|
  have hIab : uIcc a b ⊆ Ici a := by rw [uIcc_of_le hb.le]; exact Icc_subset_Ici_self
  have hIoo : Ioo (min a b) (max a b) ⊆ Ioi a := by
    rw [min_eq_left hb.le]; exact Ioo_subset_Ioi_self
  have hphi_ab : ContinuousOn phi (uIcc a b) := hphi.mono hIab
  have hphi_deriv_ab : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt phi (phi' x) x :=
    fun x hx ↦ hphi_deriv x (hIoo hx)
  have hphi'_nn_ab : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ phi' x :=
    fun x hx ↦ hphi'_nn x (hIoo hx)
  have hphia_le : phi a ≤ phi b := phi_le_of_mem_Ici hphi hphi_deriv hphi'_nn hb.le
  have hnorm_eq : ∫ x in a..b, ‖g (phi x) * phi' x‖ = ∫ x in a..b, |g (phi x)| * phi' x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [uIoc_of_le hb.le] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hphi'_nn x hx.1)]
  have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    hphi_ab hphi_deriv_ab hphi'_nn_ab (g := fun u ↦ |g u|)
  simp only [Function.comp_apply] at hcomp
  rw [hnorm_eq, hcomp, intervalIntegral.integral_of_le hphia_le]
  exact setIntegral_mono_set hg.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)

/-- Half-line change-of-variables compatibility for Laplace integration by differentiation
(`paper2.tex:367-382`): for a monotone substitution `φ : [a, ∞) → [φ a, ∞)` with `0 ≤ φ a`,
`φ x → ∞`, and `0 ≤ φ' x`,
`∫_a^∞ f(φ(x)) e^{-φ(x) y} φ'(x) dx = f(-∂_y) ∫_a^∞ e^{-φ(x) y} φ'(x) dx
  = f(-∂_y) ∫_{φ a}^∞ e^{-u y} du = ∫_{φ a}^∞ f(u) e^{-u y} du`. -/
theorem laplace_Ioi_comp_compatibility {a : ℝ} {phi phi' : ℝ → ℝ} {c : ℕ → ℝ} {y : ℝ}
    (hy : 0 < y) (hphia : 0 ≤ phi a)
    (hphi : ContinuousOn phi (Ici a)) (hphi_top : Tendsto phi atTop atTop)
    (hphi_deriv : ∀ x ∈ Ioi a, HasDerivAt phi (phi' x) x)
    (hphi'_nn : ∀ x ∈ Ioi a, 0 ≤ phi' x)
    (habs : Summable fun n : ℕ ↦ |c n| * (n ! : ℝ) / y ^ (n + 1)) :
    (∫ x in Ioi a, (∑' n : ℕ, c n * (phi x) ^ n) * Real.exp (-(phi x * y)) * phi' x =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ x in Ioi a, Real.exp (-(phi x * w)) * phi' x) y) ∧
    (pseudoDiffOp c (fun w : ℝ ↦ ∫ x in Ioi a, Real.exp (-(phi x * w)) * phi' x) y =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ u in Ioi (phi a), Real.exp (-(u * w))) y) ∧
    (pseudoDiffOp c (fun w : ℝ ↦ ∫ u in Ioi (phi a), Real.exp (-(u * w))) y =
      ∫ u in Ioi (phi a), (∑' n : ℕ, c n * u ^ n) * Real.exp (-(u * y))) := by
  have hsub : Ioi (phi a) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hphia
  have himg : phi '' Ici a ⊆ Ici (phi a) := by
    rintro _ ⟨x, hx, rfl⟩
    exact phi_le_of_mem_Ici hphi hphi_deriv hphi'_nn hx
  have hcomp_exp : ∀ w : ℝ, 0 < w →
      ∫ x in Ioi a, Real.exp (-(phi x * w)) * phi' x =
        ∫ u in Ioi (phi a), Real.exp (-(u * w)) := by
    intro w hw
    have hg1_Ioi : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u * w))) (Ioi (phi a)) := by
      refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hw).mono_set hsub |>.congr
        (.of_forall fun u ↦ by simp [mul_comm u w])
    have hg1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u * w))) (phi '' Ici a) :=
      (hg1_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm).mono_set himg
    have hg2_Ioi := integrableOn_comp_mul_deriv_Ioi_of_nonneg hphi hphi_deriv hphi'_nn hg1_Ioi
    exact MeasureTheory.integral_comp_mul_deriv_Ioi hphi hphi_top
      (fun x hx ↦ (hphi_deriv x hx).hasDerivWithinAt)
      (by fun_prop : Continuous fun u ↦ Real.exp (-(u * w))).continuousOn
      hg1 (hg2_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm)
  have hev_w : (fun w : ℝ ↦ ∫ x in Ioi a, Real.exp (-(phi x * w)) * phi' x) =ᶠ[𝓝 y]
      fun w : ℝ ↦ ∫ u in Ioi (phi a), Real.exp (-(u * w)) := by
    filter_upwards [Ioi_mem_nhds hy] with w hw
    exact hcomp_exp w (mem_Ioi.mp hw)
  have hstep2 : pseudoDiffOp c (fun w : ℝ ↦ ∫ x in Ioi a, Real.exp (-(phi x * w)) * phi' x) y =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ u in Ioi (phi a), Real.exp (-(u * w))) y :=
    pseudoDiffOp_congr_eventuallyEq hev_w
  have hpos_ball : ∀ w ∈ Metric.ball y (y / 2), y / 2 < w := fun w hw ↦ by
    have : |w - y| < y / 2 := by simpa [Real.dist_eq] using hw
    linarith [(abs_lt.mp this).1]
  have hint_all : ∀ n : ℕ, ∀ w ∈ Metric.ball y (y / 2),
      IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-(w * u)) * 1) (Ioi (phi a)) := fun n w hw ↦ by
    have hw_pos : 0 < w := lt_trans (half_pos hy) (hpos_ball w hw)
    simpa only [mul_one] using
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hw_pos).mono_set hsub
  have hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioi (phi a)) ∧
      ∀ w ∈ Metric.ball y (y / 2), ∀ u ∈ Ioi (phi a),
        ‖(-u) ^ (n + 1) * Real.exp (-(w * u)) * 1‖ ≤ B u := fun n ↦ by
    refine ⟨fun u ↦ u ^ (n + 1) * Real.exp (-((y / 2) * u)),
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n + 1) (half_pos hy)).mono_set hsub, ?_⟩
    intro w hw u hu
    have hu0 : 0 < u := mem_Ioi.mp (hsub hu)
    have hw_gt : y / 2 < w := hpos_ball w hw
    rw [mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos hu0,
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hu0.le _)
    nlinarith [hu0.le]
  have hderiv := iteratedDeriv_setIntegral_exp_neg_mul measurableSet_Ioi hint_all hdom
  have hint_c : ∀ n : ℕ,
      IntegrableOn (fun u : ℝ ↦ c n * u ^ n * Real.exp (-(y * u)) * 1) (Ioi (phi a)) :=
    fun n ↦ ((hint_all n y (Metric.mem_ball_self (half_pos hy))).const_mul (c n)).congr
      (.of_forall fun _ ↦ by dsimp; ring)
  have hsumnorm : Summable fun n : ℕ ↦
      ∫ u in Ioi (phi a), ‖c n * u ^ n * Real.exp (-(y * u)) * 1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) habs
    have hle : ∫ u in Ioi (phi a), ‖c n * u ^ n * Real.exp (-(y * u)) * 1‖ ≤
        ∫ u in Ioi (0 : ℝ), |c n| * (u ^ n * Real.exp (-(y * u))) := by
      have hcongr : ∫ u in Ioi (phi a), ‖c n * u ^ n * Real.exp (-(y * u)) * 1‖ =
          ∫ u in Ioi (phi a), |c n| * (u ^ n * Real.exp (-(y * u))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu0 : 0 < u := mem_Ioi.mp (hsub hu)
        rw [mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hu0.le,
          abs_of_pos (Real.exp_pos _)]
        ring
      rw [hcongr]
      refine setIntegral_mono_set
        ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hy).const_mul |c n|)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ by
          dsimp only; positivity)
        (Eventually.of_forall fun _ hx ↦ hsub hx)
    refine hle.trans ?_
    rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi n hy]
    exact le_of_eq (by ring)
  have hstep3 : pseudoDiffOp c (fun w : ℝ ↦ ∫ u in Ioi (phi a), Real.exp (-(u * w))) y =
      ∫ u in Ioi (phi a), (∑' n : ℕ, c n * u ^ n) * Real.exp (-(u * y)) := by
    have hrew : (fun w : ℝ ↦ ∫ u in Ioi (phi a), Real.exp (-(u * w))) =
        fun w : ℝ ↦ ∫ u in Ioi (phi a), Real.exp (-(w * u)) * 1 := by
      ext w; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [mul_comm u w, mul_one]
    rw [hrew, ← pseudoDiffOp_laplace_set measurableSet_Ioi hint_c hsumnorm
      (fun n ↦ hderiv n y (Metric.mem_ball_self (half_pos hy)))]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [mul_one, mul_comm y u]
  obtain ⟨K, hK⟩ := habs.tendsto_atTop_zero.bddAbove_range
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ |c 0| * ((0 ! : ℕ) : ℝ) / y ^ (0 + 1)).trans
    (hK ⟨0, rfl⟩)
  have hbound_R : ∀ (R : ℝ), 0 ≤ R →
      Summable (fun n : ℕ ↦ (K * y) * ((y * R) ^ n / (n ! : ℝ))) ∧
      ∀ n : ℕ, ∀ u : ℝ, |u| ≤ R →
        ‖c n * u ^ n‖ ≤ (K * y) * ((y * R) ^ n / (n ! : ℝ)) := by
    intro R hR
    refine ⟨(Real.summable_pow_div_factorial (y * R)).mul_left (K * y), fun n u hu ↦ ?_⟩
    have hcn : |c n| * (n ! : ℝ) / y ^ (n + 1) ≤ K := hK ⟨n, rfl⟩
    have hcn' : |c n| ≤ K * y ^ (n + 1) / (n ! : ℝ) := by
      have hn : (0 : ℝ) < n ! := by positivity
      have hy1 : 0 < y ^ (n + 1) := pow_pos hy _
      rw [le_div_iff₀ hn]
      calc |c n| * (n ! : ℝ)
          = (|c n| * (n ! : ℝ) / y ^ (n + 1)) * y ^ (n + 1) := by field_simp [hy1.ne']
        _ ≤ K * y ^ (n + 1) := mul_le_mul_of_nonneg_right hcn hy1.le
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |c n| * |u| ^ n
        ≤ (K * y ^ (n + 1) / (n ! : ℝ)) * R ^ n :=
          mul_le_mul hcn' (pow_le_pow_left₀ (abs_nonneg _) hu n) (pow_nonneg (abs_nonneg _) _)
            (by positivity)
      _ = (K * y) * ((y * R) ^ n / (n ! : ℝ)) := by rw [pow_succ, mul_pow]; ring
  have hsum_u : ∀ u : ℝ, Summable fun n : ℕ ↦ c n * u ^ n := fun u ↦ by
    obtain ⟨hs, hb⟩ := hbound_R |u| (abs_nonneg u)
    exact (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hb n u le_rfl).of_norm
  let f : ℝ → ℝ := fun u ↦ ∑' n : ℕ, c n * u ^ n
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro u₀
    let R : ℝ := |u₀| + 1
    have hR : 0 ≤ R := by positivity
    obtain ⟨hs, hb⟩ := hbound_R R hR
    have hcont_ball : ContinuousOn f (Metric.ball 0 R) :=
      continuousOn_tsum (fun n ↦ (by fun_prop : Continuous fun u : ℝ ↦ c n * u ^ n).continuousOn)
        hs fun n u hu ↦ hb n u (by simpa [Real.dist_eq] using (mem_ball_zero_iff.mp hu).le)
    exact hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds (by simp [R]))
  let g : ℝ → ℝ := fun u ↦ f u * Real.exp (-(u * y))
  have hg_cont : Continuous g := hf_cont.mul (by fun_prop)
  have hg_Ioi0 : IntegrableOn g (Ioi 0) := by
    refine integrableOn_hasSum_of_summable_integral_norm' measurableSet_Ioi
      (u := fun n u ↦ c n * u ^ n * Real.exp (-(u * y)))
      (fun n ↦ ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hy).const_mul (c n)).congr
        (.of_forall fun u ↦ by dsimp; rw [mul_comm y u]; ring))
      ?_ (fun u _ ↦ ((hsum_u u).hasSum.mul_right (Real.exp (-(u * y)))).congr_fun
        fun n ↦ by ring)
    refine habs.congr fun n ↦ ?_
    have hcongr : ∫ u in Ioi (0 : ℝ), ‖c n * u ^ n * Real.exp (-(u * y))‖ =
        |c n| * ∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-(y * u)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hu0.le,
        abs_of_pos (Real.exp_pos _), mul_comm u y]
      ring
    rw [hcongr, TauCeti.integral_pow_mul_exp_neg_mul_Ioi n hy]; ring
  have hg_Ioi : IntegrableOn g (Ioi (phi a)) := hg_Ioi0.mono_set hsub
  have hg1 : IntegrableOn g (phi '' Ici a) :=
    (hg_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm).mono_set himg
  have hg2_Ioi := integrableOn_comp_mul_deriv_Ioi_of_nonneg hphi hphi_deriv hphi'_nn hg_Ioi
  have hg2 := hg2_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hcomp_f := MeasureTheory.integral_comp_mul_deriv_Ioi hphi hphi_top
    (fun x hx ↦ (hphi_deriv x hx).hasDerivWithinAt) hg_cont.continuousOn hg1 hg2
  exact ⟨hcomp_f.trans (hstep3.symm.trans hstep2.symm), hstep2, hstep3⟩

/-- Half-line change-of-variables compatibility specialized to `φ a = 0` (`paper2.tex:367-382`):
`∫_a^∞ f(φ(x)) e^{-φ(x) y} φ'(x) dx = f(-∂_y) ∫_a^∞ e^{-φ(x) y} φ'(x) dx
  = f(-∂_y)(y⁻¹) = ∫_0^∞ f(u) e^{-u y} du`. -/
theorem laplace_Ioi_zero_comp_compatibility {a : ℝ} {phi phi' : ℝ → ℝ} {c : ℕ → ℝ} {y : ℝ}
    (hy : 0 < y) (hphia : phi a = 0)
    (hphi : ContinuousOn phi (Ici a)) (hphi_top : Tendsto phi atTop atTop)
    (hphi_deriv : ∀ x ∈ Ioi a, HasDerivAt phi (phi' x) x)
    (hphi'_nn : ∀ x ∈ Ioi a, 0 ≤ phi' x)
    (habs : Summable fun n : ℕ ↦ |c n| * (n ! : ℝ) / y ^ (n + 1)) :
    (∫ x in Ioi a, (∑' n : ℕ, c n * (phi x) ^ n) * Real.exp (-(phi x * y)) * phi' x =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ x in Ioi a, Real.exp (-(phi x * w)) * phi' x) y) ∧
    (pseudoDiffOp c (fun w : ℝ ↦ ∫ x in Ioi a, Real.exp (-(phi x * w)) * phi' x) y =
      pseudoDiffOp c (fun w : ℝ ↦ w⁻¹) y) ∧
    (pseudoDiffOp c (fun w : ℝ ↦ w⁻¹) y =
      ∫ u in Ioi (0 : ℝ), (∑' n : ℕ, c n * u ^ n) * Real.exp (-(u * y))) := by
  obtain ⟨h1, h2, h3⟩ :=
    laplace_Ioi_comp_compatibility hy hphia.ge hphi hphi_top hphi_deriv hphi'_nn habs
  rw [hphia] at h2 h3
  have hev : (fun w : ℝ ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-(u * w))) =ᶠ[𝓝 y] fun w : ℝ ↦ w⁻¹ := by
    filter_upwards [Ioi_mem_nhds hy] with w (hw : 0 < w)
    have h0 := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hw
    simpa [pow_zero, one_mul, pow_one, mul_comm w] using h0
  have hinv_eq : pseudoDiffOp c (fun w : ℝ ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-(u * w))) y =
      pseudoDiffOp c (fun w : ℝ ↦ w⁻¹) y := pseudoDiffOp_congr_eventuallyEq hev
  exact ⟨h1, h2.trans hinv_eq, hinv_eq.symm.trans h3⟩

end ChangeOfVariables

end Papers.arxiv_2505_22896
