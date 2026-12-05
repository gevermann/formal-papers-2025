module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.AsymptoticLightTraffic
public import Papers.arxiv_2503_04448.BatchSojourn
public import Papers.arxiv_2503_04448.TimeToDelivery
public import Papers.arxiv_2503_04448.Witnesses

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2503_04448.CircleTransforms
import all Papers.arxiv_2503_04448.Witnesses

/-!
# Light-Traffic Performance Theorem, Policy Comparisons, and Counterexamples

Exact light-traffic limits ($\lambda \downarrow 0$) of the exhaustive mean batch sojourn time
$\mathbb{E}[S^B]$ and mean time to delivery $\mathbb{E}[D]$ (`Theorem 12` / `thm:lighttraffic`),
light-traffic comparisons against the globally gated discipline (`Remark rem:light_comp`),
and counterexamples showing that asymmetric arrival densities violate the prose equality
$\lim_{\lambda \downarrow 0} \mathbb{E}[D_{\mathrm{EX}}] =
\lim_{\lambda \downarrow 0} \mathbb{E}[S^B_{\mathrm{GG}}]$ (`main.tex` line 999) for Tim Engels,
Ivo Adan, Onno Boxma, and Jacques Resing, *Polling on a circle with non-uniform batch arrivals*
(`arXiv:2503.04448`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle.tendsto_lightTraffic_meanEXBatchSojourn`,
  `tendsto_lightTraffic_meanEXDelivery`.
* `Papers.«arxiv-2503.04448».PollingCircle`:
  `tendsto_lightTraffic_meanGGBatchSojourn_sub_meanEXBatchSojourn`,
  `tendsto_lightTraffic_meanGGDelivery_sub_meanEXDelivery`.
* `Papers.«arxiv-2503.04448».quadraticBatchCircle_lightTraffic_delivery_ne_GG_batchSojourn`,
  `exists_pollingCircle_lightTraffic_delivery_gt_GG_batchSojourn`: counterexamples on asymmetric
  densities witnessing `171 / 56 ≠ 199 / 56` and `13 / 6 > 11 / 6`.

## Source correspondence

* Section 7.2 (`main.tex`, lines 972–1009): Theorem
  `\ref{thm:lighttraffic}` (`\eqref{eq:batchsojourn_lighttraffic1}` and the delivery limit) and
  Remark `\ref{rem:light_comp}`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section Helpers

private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1

private lemma zero_mem_I01 : (0 : ℝ) ∈ I01 := ⟨le_rfl, zero_le_one⟩

private lemma one_mem_I01 : (1 : ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩

private lemma abs_circleIntegral_le_const_of_norm_le {a b B : ℝ}
    (ha : a ∈ I01) (hb : b ∈ I01) (hB : 0 ≤ B) {g : ℝ → ℝ}
    (hbd : ∀ x ∈ I01, |g x| ≤ B) : |circleIntegral a b g| ≤ B := by
  have hbnd : ∀ c d : ℝ, c ∈ I01 → d ∈ I01 → c ≤ d →
      ‖∫ x in c..d, g x‖ ≤ B * (d - c) := fun c d hc hd hcd ↦ by
    have hnorm : ∀ x ∈ Set.uIoc c d, ‖g x‖ ≤ B := fun x hx ↦ by
      rw [Set.uIoc_of_le hcd] at hx
      exact (Real.norm_eq_abs _).trans_le (hbd x ⟨hc.1.trans hx.1.le, hx.2.trans hd.2⟩)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hcd)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [circleIntegral_def]
  split_ifs with hab
  · calc |∫ x in a..b, g x| = ‖∫ x in a..b, g x‖ := (Real.norm_eq_abs _).symm
      _ ≤ B * (b - a) := hbnd a b ha hb hab
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.2]) hB
      _ = B := mul_one B
  · have hba : b < a := lt_of_not_ge hab
    have h1 := hbnd a 1 ha one_mem_I01 ha.2
    have h2 := hbnd 0 b zero_mem_I01 hb hb.1
    rw [Real.norm_eq_abs] at h1 h2
    calc |(∫ x in a..1, g x) + ∫ x in 0..b, g x|
        ≤ |∫ x in a..1, g x| + |∫ x in 0..b, g x| := abs_add_le _ _
      _ ≤ B * (1 - a) + B * (b - 0) := add_le_add h1 h2
      _ = B * (1 - a + b) := by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (by linarith [hba]) hB
      _ = B := mul_one B

private lemma intervalIntegrable_of_meas_bdd {g : ℝ → ℝ}
    (hm : Measurable (I01.indicator g)) {C : ℝ} (hC : ∀ u ∈ I01, |g u| ≤ C) :
    IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ⟨hm.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hu ↦ Set.indicator_of_mem hu g),
    HasFiniteIntegral.of_bounded (C := C) ((ae_restrict_mem measurableSet_Icc).mono hC)⟩

private lemma abs_nextCycleKer_sub_one_div_sub_one_le {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht : t ∈ I01) :
    |(Real.exp (r * t + r) - r * t * Real.exp (r * t) - 1) / r - 1| ≤
      7 * Real.exp 2 * r := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (s * (t + 1)) - s * t * Real.exp (s * t)
  let φ' : ℝ → ℝ := fun s ↦
    (t + 1) * Real.exp (s * (t + 1)) - t * (1 + s * t) * Real.exp (s * t)
  let φ'' : ℝ → ℝ := fun s ↦
    (t + 1) ^ 2 * Real.exp (s * (t + 1)) - t ^ 2 * (2 + s * t) * Real.exp (s * t)
  have hφ_c : ContinuousOn φ (Set.Icc 0 r) :=
    Continuous.continuousOn (by dsimp only [φ]; fun_prop)
  have hφ_d : ∀ s ∈ Set.Ioo 0 r, HasDerivAt φ (φ' s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.exp (x * (t + 1))) ((t + 1) * Real.exp (s * (t + 1))) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).mul_const (t + 1)).exp
    have h2 : HasDerivAt (fun x ↦ x * t * Real.exp (x * t))
        (t * (1 + s * t) * Real.exp (s * t)) s := by
      have ha : HasDerivAt (fun x ↦ x * t) t s := by simpa using (hasDerivAt_id s).mul_const t
      have hb : HasDerivAt (fun x ↦ Real.exp (x * t)) (t * Real.exp (s * t)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).mul_const t).exp
      exact (ha.mul hb).congr_deriv (by ring)
    exact h1.sub h2
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hr0 hφ_c hφ_d
  have hφ'_c : ContinuousOn φ' (Set.Icc 0 c) :=
    Continuous.continuousOn (by dsimp only [φ']; fun_prop)
  have hφ'_d : ∀ s ∈ Set.Ioo 0 c, HasDerivAt φ' (φ'' s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x ↦ (t + 1) * Real.exp (x * (t + 1)))
        ((t + 1) ^ 2 * Real.exp (s * (t + 1))) s := by
      have hd := (((hasDerivAt_id s).mul_const (t + 1)).exp).const_mul (t + 1)
      exact hd.congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun x ↦ t * (1 + x * t) * Real.exp (x * t))
        (t ^ 2 * (2 + s * t) * Real.exp (s * t)) s := by
      have ha : HasDerivAt (fun x ↦ t * (1 + x * t)) (t * t) s := by
        have hd := ((hasDerivAt_id s).mul_const t).const_add 1 |>.const_mul t
        exact hd.congr_deriv (by simp)
      have hb : HasDerivAt (fun x ↦ Real.exp (x * t)) (t * Real.exp (s * t)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).mul_const t).exp
      exact (ha.mul hb).congr_deriv (by ring)
    exact h1.sub h2
  obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc_mem.1 hφ'_c hφ'_d
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ'0 : φ' 0 = 1 := by simp [φ']
  have hdiv_eq : (Real.exp (r * t + r) - r * t * Real.exp (r * t) - 1) / r - 1 =
      c * φ'' d := by
    have hφr : φ r = Real.exp (r * t + r) - r * t * Real.exp (r * t) := by
      dsimp only [φ]; rw [mul_add, mul_one]
    have h1 : (Real.exp (r * t + r) - r * t * Real.exp (r * t) - 1) / r = φ' c := by
      rw [hc_eq, hφr, hφ0, sub_zero]
    have h2 : φ' c - 1 = c * φ'' d := by
      rw [hd_eq, hφ'0, sub_zero]; field_simp [hc_mem.1.ne']
    rw [h1, h2]
  have hd0 : 0 ≤ d := hd_mem.1.le
  have hd1 : d ≤ 1 := (hd_mem.2.trans hc_mem.2).le.trans hr1.le
  have hbd1 : |(t + 1) ^ 2 * Real.exp (d * (t + 1))| ≤ 4 * Real.exp 2 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hsq : (t + 1) ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
    have hexp : Real.exp (d * (t + 1)) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    exact mul_le_mul hsq hexp (Real.exp_pos _).le (by norm_num)
  have hbd2 : |t ^ 2 * (2 + d * t) * Real.exp (d * t)| ≤ 3 * Real.exp 2 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (by nlinarith [ht.1])) (Real.exp_pos _).le)]
    have hp : t ^ 2 * (2 + d * t) ≤ 3 := by
      have htsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hdt : d * t ≤ 1 := (mul_le_mul_of_nonneg_right hd1 ht.1).trans (by linarith [ht.2])
      exact (mul_le_mul htsq (show 2 + d * t ≤ 3 by linarith [hdt])
        (by nlinarith [hd0, ht.1]) zero_le_one).trans_eq (by norm_num)
    have hexp : Real.exp (d * t) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (((mul_le_mul_of_nonneg_right hd1 ht.1).trans
        (by linarith [ht.2])).trans one_le_two)
    exact mul_le_mul hp hexp (Real.exp_pos _).le (by norm_num)
  have hbd_dd : |φ'' d| ≤ 7 * Real.exp 2 := by
    dsimp only [φ'']
    exact (abs_sub _ _).trans (by linarith [hbd1, hbd2])
  rw [hdiv_eq, abs_mul, abs_of_pos hc_mem.1]
  calc c * |φ'' d| ≤ r * (7 * Real.exp 2) :=
        mul_le_mul hc_mem.2.le hbd_dd (abs_nonneg _) hr0.le
    _ = 7 * Real.exp 2 * r := by ring

private lemma mul_le_one' {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by linarith)

private lemma tendsto_real_exp_comp {f : ℝ → ℝ} {l : Filter ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) : Tendsto (fun x ↦ Real.exp (f x)) l (𝓝 (Real.exp a)) := by
  simpa only [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hf

private lemma tendsto_div_nhdsGT {f g : ℝ → ℝ} {l : Filter ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun x ↦ f x / g x) l (𝓝 (a / b)) := by
  simpa only [Pi.div_def] using hf.div hg hb

private lemma tendsto_mul_nhdsGT {f g : ℝ → ℝ} {l : Filter ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x ↦ f x * g x) l (𝓝 (a * b)) := by
  simpa only [Pi.mul_def] using hf.mul hg

private lemma tendsto_pow_nhdsGT {f : ℝ → ℝ} {l : Filter ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (n : ℕ) :
    Tendsto (fun x ↦ f x ^ n) l (𝓝 (a ^ n)) := by
  simpa only [Pi.pow_def] using hf.pow n

end Helpers

namespace PollingCircle

section ModelContinuityAndIntegrability

private lemma continuousOn_pgfK_I01 (pc : PollingCircle) : ContinuousOn pc.pgfK I01 :=
  fun _ hz ↦ (pc.hasDerivWithinAt_pgfK hz).continuousWithinAt

private lemma piCirc_mem_I01 (pc : PollingCircle) {u v : ℝ} (hu : u ∈ I01) (hv : v ∈ I01) :
    circleIntegral u v pc.pi ∈ I01 :=
  ⟨circleIntegral_nonneg hu hv pc.hpi_nonneg,
    (circleIntegral_le_integral_zero_one hu hv pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
      pc.hpi_int⟩

private lemma tailPi_mem_I01 (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    (∫ ν in u..1, pc.pi ν) ∈ I01 := by
  simpa only [circleIntegral_of_le hu.2] using pc.piCirc_mem_I01 hu one_mem_I01

private lemma continuousOn_tailPi (pc : PollingCircle) :
    ContinuousOn (fun u ↦ ∫ ν in u..1, pc.pi ν) I01 := by
  have hprim : ContinuousOn (fun u ↦ ∫ ν in (0 : ℝ)..u, pc.pi ν) I01 := by
    have h_int : IntegrableOn pc.pi (Set.uIcc (0 : ℝ) 1) volume := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), IntegrableOn,
        ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        pc.pi_intervalIntegrable
    simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1) h_int
  have heq : Set.EqOn (fun u ↦ ∫ ν in u..1, pc.pi ν)
      (fun u ↦ 1 - ∫ ν in (0 : ℝ)..u, pc.pi ν) I01 := fun u hu ↦ by
    have hu_u : u ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu
    have h0u := pc.pi_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hu_u)
    have hu1 := pc.pi_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc hu_u Set.right_mem_uIcc)
    linarith [intervalIntegral.integral_add_adjacent_intervals h0u hu1, pc.hpi_int]
  exact (continuousOn_const.sub hprim).congr heq

private lemma measurable_indicator_pgfK_circ (pc : PollingCircle) :
    Measurable ((I01 ×ˢ I01).indicator
      (Function.uncurry fun u x ↦ pc.pgfK (circleIntegral u x pc.pi))) := by
  let cl : ℝ → ℝ := fun z ↦ max 0 (min 1 z)
  have hcl_mem : ∀ z : ℝ, cl z ∈ I01 := fun z ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hKc : Continuous (fun z ↦ pc.pgfK (cl z)) :=
    pc.continuousOn_pgfK_I01.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) hcl_mem
  have hm_ci := measurable_indicator_circleIntegral pc.pi_intervalIntegrable
  have heq : (I01 ×ˢ I01).indicator
      (Function.uncurry fun u x ↦ pc.pgfK (circleIntegral u x pc.pi)) =
      (I01 ×ˢ I01).indicator (fun p ↦ pc.pgfK (cl
        ((I01 ×ˢ I01).indicator (fun q : ℝ × ℝ ↦ circleIntegral q.1 q.2 pc.pi) p))) := by
    ext p
    by_cases hp : p ∈ I01 ×ˢ I01
    · have hci := pc.piCirc_mem_I01 hp.1 hp.2
      simp only [Set.indicator_of_mem hp, Function.uncurry, cl,
        min_eq_right hci.2, max_eq_right hci.1]
    · simp only [Set.indicator_of_notMem hp]
  rw [heq]
  exact (hKc.measurable.comp hm_ci).indicator (measurableSet_Icc.prod measurableSet_Icc)

private lemma intervalIntegrable_pgfK_circ_slice (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) :
    IntervalIntegrable (fun x ↦ pc.pgfK (circleIntegral u x pc.pi)) volume 0 1 := by
  refine intervalIntegrable_of_meas_bdd ?_ (C := 1) fun x hx ↦ ?_
  · have hm := (pc.measurable_indicator_pgfK_circ).comp
      ((measurable_const (a := u)).prodMk measurable_id)
    have heq : I01.indicator (fun x ↦ pc.pgfK (circleIntegral u x pc.pi)) =
        fun x ↦ (I01 ×ˢ I01).indicator
          (Function.uncurry fun u x ↦ pc.pgfK (circleIntegral u x pc.pi)) (u, x) := by
      ext x; by_cases hx : x ∈ I01
      · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mk_mem_prod hu hx),
          Function.uncurry]
      · simp only [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (fun h ↦ hx h.2 : (u, x) ∉ I01 ×ˢ I01)]
    rw [heq]
    exact hm
  · have hci := pc.piCirc_mem_I01 hu hx
    rw [abs_of_nonneg (pc.pgfK_nonneg hci.1)]
    exact pc.pgfK_le_one (abs_le.mpr ⟨by linarith [hci.1], hci.2⟩)

private lemma intervalIntegrable_integral_01_pgfK_circ (pc : PollingCircle) :
    IntervalIntegrable (fun u ↦ ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi))
      volume 0 1 := by
  have _ : IsFiniteMeasure (volume.restrict I01) := ⟨by simp [I01, Real.volume_Icc]⟩
  have hsm : StronglyMeasurable (Function.uncurry fun u x ↦
      (I01 ×ˢ I01).indicator
        (Function.uncurry fun a b ↦ pc.pgfK (circleIntegral a b pc.pi)) (u, x)) :=
    (pc.measurable_indicator_pgfK_circ.comp
      (measurable_fst.prodMk measurable_snd)).stronglyMeasurable
  have hm_int : Measurable (I01.indicator
      fun u ↦ ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)) := by
    let F : ℝ → ℝ := fun u ↦
      ∫ x in I01, (I01 ×ˢ I01).indicator
        (Function.uncurry fun a b ↦ pc.pgfK (circleIntegral a b pc.pi)) (u, x)
    have hF_meas : Measurable F := (hsm.integral_prod_right (ν := volume.restrict I01)).measurable
    have heq : I01.indicator (fun u ↦ ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)) =
        I01.indicator F := by
      ext u; by_cases hu : u ∈ I01
      · simp only [Set.indicator_of_mem hu, F]
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
        refine (setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_).symm
        simp only [Set.indicator_of_mem (Set.mk_mem_prod hu hx), Function.uncurry]
      · simp only [Set.indicator_of_notMem hu]
    rw [heq]
    exact hF_meas.indicator measurableSet_Icc
  refine intervalIntegrable_of_meas_bdd hm_int (C := 1) fun u hu ↦ ?_
  calc |∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)|
      = ‖∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)‖ := (Real.norm_eq_abs _).symm
    _ ≤ 1 * |1 - (0 : ℝ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hx
          have hci := pc.piCirc_mem_I01 hu ⟨hx.1.le, hx.2⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (pc.pgfK_nonneg hci.1)]
          exact pc.pgfK_le_one (abs_le.mpr ⟨by linarith [hci.1], hci.2⟩)
    _ = 1 := by norm_num

end ModelContinuityAndIntegrability

section ExhaustivePerformanceLightTraffic

private lemma tendsto_exp_rho_sub_one_div_rho (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (Real.exp (pc.withRate lam').rho - 1) / (pc.withRate lam').rho)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hd : Tendsto (slope Real.exp 0) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa only [Real.exp_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
  have hrho : Tendsto (fun lam' ↦ (pc.withRate lam').rho) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ pc.tendsto_withRate_rho_nhdsGT_zero
      (Eventually.of_forall fun lam' ↦ (pc.withRate lam').rho_pos.ne')
  refine (hd.comp hrho).congr fun lam' ↦ ?_
  simp only [Function.comp_apply, slope_def_field, sub_zero, Real.exp_zero, div_eq_inv_mul]

private lemma tendsto_exp_rho_sub_one_div_lam (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (1 / (pc.withRate lam').lam) * (Real.exp (pc.withRate lam').rho - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (pc.meanBatch * pc.meanService)) := by
  have heq : (fun lam' ↦ (1 / (pc.withRate lam').lam) * (Real.exp (pc.withRate lam').rho - 1)) =
      fun lam' ↦ (pc.meanBatch * pc.meanService) *
        ((Real.exp (pc.withRate lam').rho - 1) / (pc.withRate lam').rho) := by
    ext lam'
    let q := pc.withRate lam'
    have hrho : q.rho = q.lam * pc.meanBatch * pc.meanService := by
      rw [q.rho_def, withRate_meanBatch, withRate_meanService]
    have hlam0 : q.lam ≠ 0 := q.hlam.ne'
    have hB0 : pc.meanService ≠ 0 := pc.meanService_pos.ne'
    have hK0 : pc.meanBatch ≠ 0 := pc.meanBatch_pos.ne'
    dsimp only [q] at hrho hlam0
    rw [hrho]
    field_simp [hlam0, hB0, hK0]
  rw [heq]
  simpa only [mul_one] using pc.tendsto_exp_rho_sub_one_div_rho.const_mul
    (pc.meanBatch * pc.meanService)

private lemma abs_batchSojourn_spread_le (q : PollingCircle) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ I01, |q.pi z| ≤ M) :
    |∫ u in (0 : ℝ)..1, q.serverDensity u * ∫ x in (0 : ℝ)..1,
      q.pi x * q.pgfKDeriv (circleIntegral u x q.pi) *
        circleIntegral u x (fun y ↦ q.fKSolution y u * q.meanService *
          Real.exp (q.rho * circleIntegral y x q.pi))| ≤
      M ^ 2 * q.meanBatch * q.meanService * Real.exp 1 * supNormIcc2 q.gKSolution := by
  let B : ℝ := M ^ 2 * q.meanBatch * q.meanService * Real.exp 1 * supNormIcc2 q.gKSolution
  have houter_bd : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖q.serverDensity u * ∫ x in (0 : ℝ)..1,
        q.pi x * q.pgfKDeriv (circleIntegral u x q.pi) *
          circleIntegral u x (fun y ↦ q.fKSolution y u * q.meanService *
            Real.exp (q.rho * circleIntegral y x q.pi))‖ ≤ B := fun u hu ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu01 : u ∈ I01 := ⟨hu.1.le, hu.2⟩
    have hsd_pos := q.serverDensity_pos hu01
    let C_in : ℝ := M * supNormIcc2 q.gKSolution / q.serverDensity u * q.meanService * Real.exp 1
    have hCin0 : 0 ≤ C_in := by
      have := q.meanService_pos.le; have := supNormIcc2_nonneg q.gKSolution; positivity
    have hinner_bd : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
        ‖q.pi x * q.pgfKDeriv (circleIntegral u x q.pi) *
          circleIntegral u x (fun y ↦ q.fKSolution y u * q.meanService *
            Real.exp (q.rho * circleIntegral y x q.pi))‖ ≤ M * q.meanBatch * C_in := by
      intro x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hx01 : x ∈ I01 := ⟨hx.1.le, hx.2⟩
      have hci_ux := q.piCirc_mem_I01 hu01 hx01
      have hkd_nn := q.pgfKDeriv_nonneg hci_ux.1
      have hkd_le := q.pgfKDeriv_le_meanBatch hci_ux.1 hci_ux.2
      have hcirc_bd : |circleIntegral u x (fun y ↦ q.fKSolution y u * q.meanService *
          Real.exp (q.rho * circleIntegral y x q.pi))| ≤ C_in := by
        refine abs_circleIntegral_le_const_of_norm_le hu01 hx01 hCin0 fun y hy ↦ ?_
        have hci_yx := q.piCirc_mem_I01 hy hx01
        have hf_bd : |q.fKSolution y u| ≤ M * supNormIcc2 q.gKSolution / q.serverDensity u := by
          rw [q.fKSolution_def, q.fOfG_def, abs_div, abs_mul, abs_of_pos hsd_pos]
          refine div_le_div_of_nonneg_right ?_ hsd_pos.le
          exact mul_le_mul (hM y hy) (abs_le_supNormIcc2 q.bddMeasIcc2_gKSolution hy hu01)
            (abs_nonneg _) hM0
        have hexp_bd : |Real.exp (q.rho * circleIntegral y x q.pi)| ≤ Real.exp 1 := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (mul_le_one' q.rho_lt_one.le hci_yx.1 hci_yx.2)
        rw [abs_mul, abs_mul, abs_of_pos q.meanService_pos]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hf_bd q.meanService_pos.le) hexp_bd
          (abs_nonneg _) (mul_nonneg (div_nonneg (mul_nonneg hM0 (supNormIcc2_nonneg _))
            hsd_pos.le) q.meanService_pos.le)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hkd_nn]
      exact mul_le_mul (mul_le_mul (hM x hx01) hkd_le hkd_nn hM0) hcirc_bd (abs_nonneg _)
        (mul_nonneg hM0 q.meanBatch_pos.le)
    have hx_int := intervalIntegral.norm_integral_le_of_norm_le_const hinner_bd
    rw [show |1 - (0 : ℝ)| = 1 by norm_num, mul_one, Real.norm_eq_abs] at hx_int
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hsd_pos]
    exact (mul_le_mul_of_nonneg_left hx_int hsd_pos.le).trans_eq
      (by dsimp only [B, C_in]; field_simp [hsd_pos.ne'])
  simpa only [Real.norm_eq_abs, show |1 - (0 : ℝ)| = 1 by norm_num, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B) houter_bd

/-- Light-traffic limit of the exhaustive mean batch sojourn time as $\lambda' \downarrow 0$:
$\mathbb{E}[S^B] \to \mathbb{E}[K]\mathbb{E}[B] + \alpha -
\alpha \int_0^1 \int_0^1 \tilde{K}\left(\int_u^{x*} \pi(\nu)\,\mathrm{d}\nu\right)
\,\mathrm{d}x\,\mathrm{d}u$. -/
theorem tendsto_lightTraffic_meanEXBatchSojourn (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').meanEXBatchSojourn) (𝓝[>] (0 : ℝ))
      (𝓝 (pc.meanBatch * pc.meanService + pc.α -
        pc.α * (∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
          pc.pgfK (circleIntegral u x pc.pi)))) := by
  let I_K : ℝ := ∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)
  let A : ℝ → ℝ := fun lam' ↦
    pc.meanService + pc.α / (1 - (pc.withRate lam').rho) -
      (pc.α * ((2 * (pc.withRate lam').rho - (pc.withRate lam').rho ^ 2) /
          (1 - (pc.withRate lam').rho)) * pc.invBatchSuccMean +
        (1 - (pc.withRate lam').rho) * pc.α * I_K) +
      (pc.withRate lam').rho * (1 + (pc.withRate lam').rho) * pc.secondService /
        (2 * (1 - (pc.withRate lam').rho) * pc.meanService) -
      ((pc.withRate lam').rho ^ 2 * pc.secondService /
          ((1 - (pc.withRate lam').rho) * pc.meanService)) * (∫ x in (0 : ℝ)..1, pc.pgfK x) +
      (1 / (pc.withRate lam').lam) * (Real.exp (pc.withRate lam').rho - 1) -
      pc.meanService * Real.exp (pc.withRate lam').rho
  let R : ℝ → ℝ := fun lam' ↦
    (pc.withRate lam').rho * pc.meanService *
      (∫ x in (0 : ℝ)..1, pc.pgfK x * Real.exp ((pc.withRate lam').rho * x))
  let S : ℝ → ℝ := fun lam' ↦
    ∫ u in (0 : ℝ)..1, (pc.withRate lam').serverDensity u * ∫ x in (0 : ℝ)..1,
      pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
        circleIntegral u x (fun y ↦ (pc.withRate lam').fKSolution y u * pc.meanService *
          Real.exp ((pc.withRate lam').rho * circleIntegral y x pc.pi))
  have heq : (fun lam' ↦ (pc.withRate lam').meanEXBatchSojourn) =
      fun lam' ↦ A lam' + R lam' + S lam' := by
    ext lam'
    let q := pc.withRate lam'
    have h1 := q.meanEXBatchSojourn_eq
    rw [q.alpha_term_batchSojourn_eq] at h1
    simp only [q, withRate_meanService, withRate_α, withRate_invBatchSuccMean, withRate_pgfK,
      withRate_pi, withRate_secondService, withRate_pgfKDeriv, A, R, S, I_K] at h1 ⊢
    exact h1
  have hA_lim : Tendsto A (𝓝[>] (0 : ℝ))
      (𝓝 (pc.meanBatch * pc.meanService + pc.α - pc.α * I_K)) := by
    have h_a1 := (tendsto_div_nhdsGT (tendsto_const_nhds (x := pc.α))
      pc.tendsto_one_sub_withRate_rho_nhdsGT_zero one_ne_zero).const_add pc.meanService
    have h_a2 := (((tendsto_div_nhdsGT
        ((pc.tendsto_withRate_rho_nhdsGT_zero.const_mul (2 : ℝ)).sub
          (tendsto_pow_nhdsGT pc.tendsto_withRate_rho_nhdsGT_zero 2))
        pc.tendsto_one_sub_withRate_rho_nhdsGT_zero one_ne_zero).const_mul pc.α).mul_const
      pc.invBatchSuccMean).add
        ((pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.mul_const pc.α).mul_const I_K)
    have h_a3 := tendsto_div_nhdsGT
      ((tendsto_mul_nhdsGT pc.tendsto_withRate_rho_nhdsGT_zero
        (pc.tendsto_withRate_rho_nhdsGT_zero.const_add 1)).mul_const pc.secondService)
      ((pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.const_mul (2 : ℝ)).mul_const pc.meanService)
      (by simp [pc.meanService_pos.ne'])
    have h_a4 := (tendsto_div_nhdsGT
      ((tendsto_pow_nhdsGT pc.tendsto_withRate_rho_nhdsGT_zero 2).mul_const pc.secondService)
      (pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.mul_const pc.meanService)
      (by simp [pc.meanService_pos.ne'])).mul_const (∫ x in (0 : ℝ)..1, pc.pgfK x)
    have h_a6 :=
      (tendsto_real_exp_comp pc.tendsto_withRate_rho_nhdsGT_zero).const_mul pc.meanService
    have h_all := ((((h_a1.sub h_a2).add h_a3).sub h_a4).add
      pc.tendsto_exp_rho_sub_one_div_lam).sub h_a6
    have h_eq : pc.meanService + pc.α / 1 -
        (pc.α * ((2 * 0 - 0 ^ 2) / 1) * pc.invBatchSuccMean + 1 * pc.α * I_K) +
        0 * (1 + 0) * pc.secondService / (2 * 1 * pc.meanService) -
        0 ^ 2 * pc.secondService / (1 * pc.meanService) * (∫ x in (0 : ℝ)..1, pc.pgfK x) +
        pc.meanBatch * pc.meanService - pc.meanService * Real.exp 0 =
        pc.meanBatch * pc.meanService + pc.α - pc.α * I_K := by
      norm_num [Real.exp_zero]; ring
    rwa [h_eq] at h_all
  have hR_lim : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbd : ∀ lam' : ℝ, |R lam'| ≤ (pc.withRate lam').rho * (pc.meanService * Real.exp 1) := by
      intro lam'
      let q := pc.withRate lam'
      have h_int_norm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := Real.exp 1)
        (f := fun x ↦ pc.pgfK x * Real.exp (q.rho * x)) fun x hx ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hx
          have hx01 : x ∈ I01 := ⟨hx.1.le, hx.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pc.pgfK_nonneg hx01.1),
            abs_of_pos (Real.exp_pos _)]
          have hk1 := pc.pgfK_le_one (abs_le.mpr ⟨by linarith [hx01.1], hx01.2⟩)
          have he1 : Real.exp (q.rho * x) ≤ Real.exp 1 :=
            Real.exp_le_exp.mpr (mul_le_one' q.rho_lt_one.le hx01.1 hx01.2)
          exact (mul_le_mul hk1 he1 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
      have h_int : |∫ x in (0 : ℝ)..1, pc.pgfK x * Real.exp (q.rho * x)| ≤ Real.exp 1 := by
        simpa only [Real.norm_eq_abs, show |1 - (0 : ℝ)| = 1 by norm_num, mul_one] using h_int_norm
      dsimp only [R]
      rw [abs_mul, abs_mul, abs_of_pos q.rho_pos, abs_of_pos pc.meanService_pos]
      calc q.rho * pc.meanService * |∫ x in (0 : ℝ)..1, pc.pgfK x * Real.exp (q.rho * x)|
          ≤ q.rho * pc.meanService * Real.exp 1 :=
            mul_le_mul_of_nonneg_left h_int (mul_nonneg q.rho_pos.le pc.meanService_pos.le)
        _ = q.rho * (pc.meanService * Real.exp 1) := by ring
    have h_up : Tendsto (fun lam' ↦ (pc.withRate lam').rho * (pc.meanService * Real.exp 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using
        pc.tendsto_withRate_rho_nhdsGT_zero.mul_const (pc.meanService * Real.exp 1)
    exact squeeze_zero_norm'
      (Eventually.of_forall fun lam' ↦ (Real.norm_eq_abs _).trans_le (hbd lam')) h_up
  have hS_lim : Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨M, hM0, hM⟩ := pc.abs_pi_bdd
    have hupper : Tendsto (fun lam' ↦ M ^ 2 * pc.meanBatch * pc.meanService * Real.exp 1 *
        supNormIcc2 (pc.withRate lam').gKSolution) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using pc.tendsto_supNormIcc2_gKSolution_zero.const_mul
        (M ^ 2 * pc.meanBatch * pc.meanService * Real.exp 1)
    refine squeeze_zero_norm' (Eventually.of_forall fun lam' ↦ ?_) hupper
    rw [Real.norm_eq_abs]
    simpa only [withRate_pi, withRate_meanBatch, withRate_meanService, withRate_pgfKDeriv] using
      (pc.withRate lam').abs_batchSojourn_spread_le hM0 fun z hz ↦ by
        rw [withRate_pi]; exact hM z hz
  rw [heq]
  simpa only [add_zero] using (hA_lim.add hR_lim).add hS_lim

private lemma tendsto_meanEXDelivery_term1 (pc : PollingCircle) :
    Tendsto (fun lam' ↦
      (1 / ((pc.withRate lam').lam * pc.meanBatch)) * (Real.exp (pc.withRate lam').rho - 1) *
        (∫ u in (0 : ℝ)..1, (pc.withRate lam').serverDensity u *
          pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (pc.meanService * ∫ u in (0 : ℝ)..1, pc.pgfKDeriv (∫ ν in u..1, pc.pi ν))) := by
  have hk_cont : ContinuousOn (fun u ↦ pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) I01 :=
    pc.continuousOn_pgfKDeriv.comp pc.continuousOn_tailPi fun u hu ↦ pc.tailPi_mem_I01 hu
  have hi_k : IntervalIntegrable (fun u ↦ pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) volume 0 1 :=
    hk_cont.intervalIntegrable_of_Icc zero_le_one
  have hi_pk : IntervalIntegrable (fun u ↦ pc.pi u * pc.pgfKDeriv (∫ ν in u..1, pc.pi ν))
      volume 0 1 :=
    pc.pi_intervalIntegrable.mul_continuousOn (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hk_cont)
  have hint_eq : ∀ lam' : ℝ,
      (∫ u in (0 : ℝ)..1, (pc.withRate lam').serverDensity u *
        pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) =
      (pc.withRate lam').rho * (∫ u in (0 : ℝ)..1, pc.pi u *
        pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) +
      (1 - (pc.withRate lam').rho) *
        (∫ u in (0 : ℝ)..1, pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) := fun lam' ↦ by
    have hcongr : (∫ u in (0 : ℝ)..1, (pc.withRate lam').serverDensity u *
        pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) =
        ∫ u in (0 : ℝ)..1, (pc.withRate lam').rho * (pc.pi u *
          pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) +
          (1 - (pc.withRate lam').rho) * pc.pgfKDeriv (∫ ν in u..1, pc.pi ν) :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [pc.withRate_serverDensity]; ring
    rw [hcongr, intervalIntegral.integral_add (hi_pk.const_mul _) (hi_k.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h_fac1 : Tendsto (fun lam' ↦
      (1 / ((pc.withRate lam').lam * pc.meanBatch)) * (Real.exp (pc.withRate lam').rho - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 pc.meanService) := by
    have heq : (fun lam' ↦ (1 / ((pc.withRate lam').lam * pc.meanBatch)) *
        (Real.exp (pc.withRate lam').rho - 1)) =
        fun lam' ↦ ((1 / (pc.withRate lam').lam) * (Real.exp (pc.withRate lam').rho - 1)) /
          pc.meanBatch := by
      ext lam'; ring
    rw [heq]
    have hdiv := pc.tendsto_exp_rho_sub_one_div_lam.div_const pc.meanBatch
    have h_eq : pc.meanBatch * pc.meanService / pc.meanBatch = pc.meanService := by
      field_simp [pc.meanBatch_pos.ne']
    rwa [h_eq] at hdiv
  have h_fac2 : Tendsto (fun lam' ↦ ∫ u in (0 : ℝ)..1, (pc.withRate lam').serverDensity u *
      pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u in (0 : ℝ)..1, pc.pgfKDeriv (∫ ν in u..1, pc.pi ν))) := by
    simp_rw [hint_eq]
    simpa using (pc.tendsto_withRate_rho_nhdsGT_zero.mul_const _).add
      (pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.mul_const _)
  exact h_fac1.mul h_fac2

private lemma tendsto_meanEXDelivery_term2 (pc : PollingCircle) :
    Tendsto (fun lam' ↦
      (1 / ((pc.withRate lam').lam * pc.meanBatch)) * (∫ u in (0 : ℝ)..1,
        (pc.withRate lam').serverDensity u *
          (pc.meanBatch - pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) *
          (Real.exp ((pc.withRate lam').rho * (∫ ξ in u..1, pc.pi ξ) +
              (pc.withRate lam').rho) -
            (pc.withRate lam').rho * (∫ ω in u..1, pc.pi ω) *
              Real.exp ((pc.withRate lam').rho * (∫ ξ in u..1, pc.pi ξ)) - 1)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (pc.meanService * ∫ u in (0 : ℝ)..1,
        (pc.meanBatch - pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)))) := by
  let tail : ℝ → ℝ := fun u ↦ ∫ ν in u..1, pc.pi ν
  let M_fn : ℝ → ℝ := fun u ↦ pc.meanBatch - pc.pgfKDeriv (tail u)
  let K_fn : ℝ → ℝ → ℝ := fun r u ↦
    (Real.exp (r * tail u + r) - r * tail u * Real.exp (r * tail u) - 1) / r
  have hM_cont : ContinuousOn M_fn I01 :=
    continuousOn_const.sub (pc.continuousOn_pgfKDeriv.comp pc.continuousOn_tailPi
      fun u hu ↦ pc.tailPi_mem_I01 hu)
  have hM_int : IntervalIntegrable M_fn volume 0 1 := hM_cont.intervalIntegrable_of_Icc zero_le_one
  have hM_bd : ∀ u ∈ I01, |M_fn u| ≤ pc.meanBatch := fun u hu ↦ by
    have htu := pc.tailPi_mem_I01 hu
    have h0 := pc.pgfKDeriv_nonneg htu.1
    have h1 := pc.pgfKDeriv_le_meanBatch htu.1 htu.2
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  have heq : (fun lam' ↦
      (1 / ((pc.withRate lam').lam * pc.meanBatch)) * (∫ u in (0 : ℝ)..1,
        (pc.withRate lam').serverDensity u * M_fn u *
          (Real.exp ((pc.withRate lam').rho * tail u + (pc.withRate lam').rho) -
            (pc.withRate lam').rho * tail u *
              Real.exp ((pc.withRate lam').rho * tail u) - 1))) =
      fun lam' ↦ pc.meanService * ∫ u in (0 : ℝ)..1,
        (pc.withRate lam').serverDensity u * M_fn u * K_fn (pc.withRate lam').rho u := by
    ext lam'
    let q := pc.withRate lam'
    have h1 : (1 / (q.lam * pc.meanBatch)) = pc.meanService / q.rho := by
      have hrho : q.rho = q.lam * pc.meanBatch * pc.meanService := by
        rw [q.rho_def, withRate_meanBatch, withRate_meanService]
      rw [hrho]
      field_simp [q.hlam.ne', pc.meanBatch_pos.ne', pc.meanService_pos.ne']
    rw [h1, div_eq_mul_inv, mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [K_fn]
    ring
  rw [heq]
  obtain ⟨Mp, _, hMp⟩ := pc.abs_pi_bdd
  let C : ℝ := ((Mp + 1) * pc.meanBatch * (1 + 7 * Real.exp 2) + pc.meanBatch * (7 * Real.exp 2))
  have hdiff_lim : Tendsto (fun lam' ↦
      (∫ u in (0 : ℝ)..1, (pc.withRate lam').serverDensity u * M_fn u *
        K_fn (pc.withRate lam').rho u) - ∫ u in (0 : ℝ)..1, M_fn u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_up : Tendsto (fun lam' ↦ C * (pc.withRate lam').rho) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using pc.tendsto_withRate_rho_nhdsGT_zero.const_mul C
    refine squeeze_zero_norm' (Eventually.of_forall fun lam' ↦ ?_) h_up
    let q := pc.withRate lam'
    have hK_cont : ContinuousOn (K_fn q.rho) I01 := by
      have ht := pc.continuousOn_tailPi
      dsimp only [K_fn]
      exact ((((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul ht).add
        continuousOn_const)).sub ((continuousOn_const.mul ht).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ht)))).sub
        continuousOn_const).div_const q.rho)
    have hMK_int : IntervalIntegrable (fun u ↦ q.serverDensity u * M_fn u * K_fn q.rho u)
        volume 0 1 := by
      have heq_f : (fun u ↦ q.serverDensity u * M_fn u * K_fn q.rho u) =
          fun u ↦ q.serverDensity u * (M_fn u * K_fn q.rho u) := funext fun u ↦ by ring
      rw [heq_f]
      exact q.serverDensity_intervalIntegrable.mul_continuousOn
        (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ (hM_cont.mul hK_cont))
    rw [← intervalIntegral.integral_sub hMK_int hM_int]
    have hbd : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖q.serverDensity u * M_fn u * K_fn q.rho u - M_fn u‖ ≤ C * q.rho := fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu01 : u ∈ I01 := ⟨hu.1.le, hu.2⟩
      have htu := pc.tailPi_mem_I01 hu01
      have hK_err := abs_nextCycleKer_sub_one_div_sub_one_le q.rho_pos q.rho_lt_one htu
      have hK_abs : |K_fn q.rho u| ≤ 1 + 7 * Real.exp 2 := by
        have h1 : |K_fn q.rho u - 1| ≤ 7 * Real.exp 2 :=
          hK_err.trans (mul_le_of_le_one_right (by positivity) q.rho_lt_one.le)
        rw [show K_fn q.rho u = (K_fn q.rho u - 1) + 1 by ring]
        linarith [abs_add_le (K_fn q.rho u - 1) 1, show |(1 : ℝ)| = 1 from abs_one]
      have hsd_err : |q.serverDensity u - 1| ≤ q.rho * (Mp + 1) := by
        rw [pc.withRate_serverDensity, show q.rho * pc.pi u + (1 - q.rho) - 1 =
            q.rho * (pc.pi u - 1) by ring, abs_mul, abs_of_pos q.rho_pos]
        refine mul_le_mul_of_nonneg_left ?_ q.rho_pos.le
        exact (abs_sub (pc.pi u) 1).trans
          (by linarith [hMp u hu01, show |(1 : ℝ)| = 1 from abs_one])
      rw [Real.norm_eq_abs, show q.serverDensity u * M_fn u * K_fn q.rho u - M_fn u =
          (q.serverDensity u - 1) * M_fn u * K_fn q.rho u + M_fn u * (K_fn q.rho u - 1) by ring]
      have hMp0 : 0 ≤ q.rho * (Mp + 1) :=
        mul_nonneg q.rho_pos.le (by linarith [hMp 0 zero_mem_I01])
      have h1 : |(q.serverDensity u - 1) * M_fn u * K_fn q.rho u| ≤
          (Mp + 1) * pc.meanBatch * (1 + 7 * Real.exp 2) * q.rho := by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul hsd_err (hM_bd u hu01) (abs_nonneg _) hMp0) hK_abs
          (abs_nonneg _) (mul_nonneg hMp0 pc.meanBatch_pos.le)).trans_eq (by ring)
      have h2 : |M_fn u * (K_fn q.rho u - 1)| ≤ pc.meanBatch * (7 * Real.exp 2) * q.rho := by
        rw [abs_mul]
        exact (mul_le_mul (hM_bd u hu01) hK_err (abs_nonneg _) pc.meanBatch_pos.le).trans_eq
          (by ring)
      exact (abs_add_le _ _).trans (by dsimp only [C]; linarith [h1, h2])
    have h_int_bd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := C * q.rho) hbd
    simpa only [show |1 - (0 : ℝ)| = 1 by norm_num, mul_one] using h_int_bd
  have hint_lim : Tendsto (fun lam' ↦
      ∫ u in (0 : ℝ)..1,
        (pc.withRate lam').serverDensity u * M_fn u * K_fn (pc.withRate lam').rho u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (0 : ℝ)..1, M_fn u)) := by
    simpa only [zero_add, sub_add_cancel] using
      hdiff_lim.add (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..1, M_fn u))
  exact hint_lim.const_mul pc.meanService

private lemma tendsto_meanEXDelivery_spread_zero (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').deliverySpreadTerm (pc.withRate lam').fKSolution)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := pc.abs_pi_bdd
  let K : ℝ := M * pc.meanService * (Real.exp 2 + Real.exp 1)
  have hbd : ∀ lam' : ℝ,
      |(pc.withRate lam').deliverySpreadTerm (pc.withRate lam').fKSolution| ≤
        3 * K * supNormIcc2 (pc.withRate lam').gKSolution := fun lam' ↦ by
    let q := pc.withRate lam'
    have hK0 : 0 ≤ K := by have := pc.meanService_pos.le; positivity
    have hS0 : 0 ≤ supNormIcc2 q.gKSolution := supNormIcc2_nonneg _
    have hexp1 : ∀ z ∈ I01, |Real.exp (q.rho * ∫ ξ in z..1, pc.pi ξ)| ≤ Real.exp 1 := fun z hz ↦ by
      have htz := pc.tailPi_mem_I01 hz
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_one' q.rho_lt_one.le htz.1 htz.2)
    have hexp2 : ∀ z ∈ I01,
        |Real.exp (q.rho * (∫ ξ in z..1, pc.pi ξ) + q.rho) -
          q.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (q.rho * ∫ ξ in z..1, pc.pi ξ)| ≤
        Real.exp 2 + Real.exp 1 := fun z hz ↦ by
      have htz := pc.tailPi_mem_I01 hz
      have hp1 : q.rho * (∫ ω in z..1, pc.pi ω) ≤ 1 := mul_le_one' q.rho_lt_one.le htz.1 htz.2
      have h1 : |Real.exp (q.rho * (∫ ξ in z..1, pc.pi ξ) + q.rho)| ≤ Real.exp 2 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by linarith [hp1, q.rho_lt_one])
      have h2 : |q.rho * (∫ ω in z..1, pc.pi ω) *
          Real.exp (q.rho * ∫ ξ in z..1, pc.pi ξ)| ≤ Real.exp 1 := by
        rw [abs_mul, abs_mul, abs_of_pos q.rho_pos, abs_of_nonneg htz.1,
          abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul hp1 (Real.exp_le_exp.mpr hp1) (Real.exp_pos _).le
          zero_le_one).trans_eq (one_mul _)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hkern_bd : ∀ {u a b : ℝ} (hu : u ∈ I01) (ha : a ∈ I01) (hb : b ∈ I01) (hab : a ≤ b)
        (w : ℝ → ℝ) (hw : ∀ z ∈ I01, |w z| ≤ Real.exp 2 + Real.exp 1)
        (g : ℝ) (hg : |g| ≤ 1),
        ‖q.serverDensity u * g *
          ∫ z in a..b, q.fKSolution z u * pc.meanService * w z‖ ≤ K * supNormIcc2 q.gKSolution := by
      intro u a b hu ha hb hab w hw g hg
      have hsd_pos := q.serverDensity_pos hu
      have hin : ∀ z ∈ Set.uIoc a b,
          ‖q.fKSolution z u * pc.meanService * w z‖ ≤
            (M * supNormIcc2 q.gKSolution / q.serverDensity u) * pc.meanService *
              (Real.exp 2 + Real.exp 1) := fun z hz ↦ by
        rw [Set.uIoc_of_le hab] at hz
        have hz01 : z ∈ I01 := ⟨ha.1.trans hz.1.le, hz.2.trans hb.2⟩
        have hf : |q.fKSolution z u| ≤ M * supNormIcc2 q.gKSolution / q.serverDensity u := by
          rw [q.fKSolution_def, q.fOfG_def, abs_div, abs_mul, abs_of_pos hsd_pos,
            show q.pi z = pc.pi z from congrFun (pc.withRate_pi lam') z]
          refine div_le_div_of_nonneg_right ?_ hsd_pos.le
          exact mul_le_mul (hM z hz01) (abs_le_supNormIcc2 q.bddMeasIcc2_gKSolution hz01 hu)
            (abs_nonneg _) hM0
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos pc.meanService_pos]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hf pc.meanService_pos.le) (hw z hz01)
          (abs_nonneg _) (by positivity [pc.meanService_pos.le])
      have h_int := intervalIntegral.norm_integral_le_of_norm_le_const hin
      rw [Real.norm_eq_abs] at h_int
      have hba1 : |b - a| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith [ha.1, hb.2]
      have h_int1 : |∫ z in a..b, q.fKSolution z u * pc.meanService * w z| ≤
          (M * supNormIcc2 q.gKSolution / q.serverDensity u) * pc.meanService *
            (Real.exp 2 + Real.exp 1) :=
        h_int.trans (mul_le_of_le_one_right (by positivity [pc.meanService_pos.le]) hba1)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hsd_pos]
      calc q.serverDensity u * |g| * |∫ z in a..b, _|
          ≤ q.serverDensity u * 1 * ((M * supNormIcc2 q.gKSolution / q.serverDensity u) *
              pc.meanService * (Real.exp 2 + Real.exp 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg hsd_pos.le) h_int1 (abs_nonneg _)
              (mul_nonneg hsd_pos.le zero_le_one)
        _ = K * supNormIcc2 q.gKSolution := by
            dsimp only [K]; field_simp [hsd_pos.ne']
    have hpgf_bd : ∀ u ∈ I01, |pc.pgfK (∫ ν in u..1, pc.pi ν)| ≤ 1 := fun u hu ↦ by
      have htu := pc.tailPi_mem_I01 hu
      rw [abs_of_nonneg (pc.pgfK_nonneg htu.1)]
      exact pc.pgfK_le_one (abs_le.mpr ⟨by linarith [htu.1], htu.2⟩)
    have h1sub_bd : ∀ u ∈ I01, |1 - pc.pgfK (∫ ν in u..1, pc.pi ν)| ≤ 1 := fun u hu ↦ by
      have htu := pc.tailPi_mem_I01 hu
      have h0 := pc.pgfK_nonneg htu.1
      have h1 := pc.pgfK_le_one (abs_le.mpr ⟨by linarith [htu.1], htu.2⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith
    have h_out : ∀ (g : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (a b : ℝ → ℝ),
        (∀ u ∈ I01, a u ∈ I01 ∧ b u ∈ I01 ∧ a u ≤ b u ∧ |g u| ≤ 1 ∧
          ∀ z ∈ I01, |w u z| ≤ Real.exp 2 + Real.exp 1) →
        |∫ u in (0 : ℝ)..1, q.serverDensity u * g u *
          ∫ z in a u..b u, q.fKSolution z u * pc.meanService * w u z| ≤
          K * supNormIcc2 q.gKSolution := fun g w a b h_hyp ↦ by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := K * supNormIcc2 q.gKSolution) fun u hu ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hu
          have hu01 : u ∈ I01 := ⟨hu.1.le, hu.2⟩
          obtain ⟨ha, hb, hab, hg, hw⟩ := h_hyp u hu01
          exact hkern_bd hu01 ha hb hab (w u) hw (g u) hg
      simpa only [Real.norm_eq_abs, show |1 - (0 : ℝ)| = 1 by norm_num, mul_one] using hn
    have hT1 := h_out (fun u ↦ pc.pgfK (∫ ν in u..1, pc.pi ν))
      (fun _ z ↦ Real.exp (q.rho * ∫ ξ in z..1, pc.pi ξ)) (fun u ↦ u) (fun _ ↦ 1)
      fun u hu ↦ ⟨hu, one_mem_I01, hu.2, hpgf_bd u hu,
        fun z hz ↦ (hexp1 z hz).trans (le_add_of_nonneg_left (Real.exp_pos _).le)⟩
    have hT2 := h_out (fun u ↦ 1 - pc.pgfK (∫ ν in u..1, pc.pi ν))
      (fun _ z ↦ Real.exp (q.rho * (∫ ξ in z..1, pc.pi ξ) + q.rho) -
        q.rho * (∫ ω in z..1, pc.pi ω) * Real.exp (q.rho * ∫ ξ in z..1, pc.pi ξ))
      (fun u ↦ u) (fun _ ↦ 1) fun u hu ↦ ⟨hu, one_mem_I01, hu.2, h1sub_bd u hu, hexp2⟩
    have hT3 := h_out (fun u ↦ 1 - pc.pgfK (∫ ν in u..1, pc.pi ν))
      (fun _ z ↦ Real.exp (q.rho * ∫ ξ in z..1, pc.pi ξ)) (fun _ ↦ 0) (fun u ↦ u)
      fun u hu ↦ ⟨zero_mem_I01, hu, hu.1, h1sub_bd u hu,
        fun z hz ↦ (hexp1 z hz).trans (le_add_of_nonneg_left (Real.exp_pos _).le)⟩
    rw [q.deliverySpreadTerm_def]
    simp only [q, withRate_pi, withRate_pgfK, withRate_meanService] at hT1 hT2 hT3 ⊢
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by linarith [hT1, hT2, hT3])
  have h_up : Tendsto (fun lam' ↦ 3 * K * supNormIcc2 (pc.withRate lam').gKSolution)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using pc.tendsto_supNormIcc2_gKSolution_zero.const_mul (3 * K)
  exact squeeze_zero_norm'
    (Eventually.of_forall fun lam' ↦ (Real.norm_eq_abs _).trans_le (hbd lam')) h_up

/-- Light-traffic limit of the exhaustive mean time to delivery as $\lambda' \downarrow 0$:
$\mathbb{E}[D] \to \mathbb{E}[B]\mathbb{E}[K] + \frac{3}{2}\alpha -
\alpha \int_0^1 \tilde{K}\left(\int_u^1 \pi(x)\,\mathrm{d}x\right)\,\mathrm{d}u$. -/
theorem tendsto_lightTraffic_meanEXDelivery (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').meanEXDelivery) (𝓝[>] (0 : ℝ))
      (𝓝 (pc.meanService * pc.meanBatch + (3 / 2 : ℝ) * pc.α -
        pc.α * (∫ u in (0 : ℝ)..1, pc.pgfK (∫ x in u..1, pc.pi x)))) := by
  let tail : ℝ → ℝ := fun u ↦ ∫ ν in u..1, pc.pi ν
  have h1sub_cont : ContinuousOn (fun u ↦ 1 - pc.pgfK (tail u)) I01 :=
    continuousOn_const.sub (pc.continuousOn_pgfK_I01.comp pc.continuousOn_tailPi
      fun u hu ↦ pc.tailPi_mem_I01 hu)
  have hi_1sub : IntervalIntegrable (fun u ↦ 1 - pc.pgfK (tail u)) volume 0 1 :=
    h1sub_cont.intervalIntegrable_of_Icc zero_le_one
  have hi_p1sub : IntervalIntegrable (fun u ↦ pc.pi u * (1 - pc.pgfK (tail u))) volume 0 1 :=
    pc.pi_intervalIntegrable.mul_continuousOn
      (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ h1sub_cont)
  have h_pgf_int : IntervalIntegrable (fun u ↦ pc.pgfK (tail u)) volume 0 1 :=
    (pc.continuousOn_pgfK_I01.comp pc.continuousOn_tailPi
      fun u hu ↦ pc.tailPi_mem_I01 hu).intervalIntegrable_of_Icc zero_le_one
  have hk_int : IntervalIntegrable (fun u ↦ pc.pgfKDeriv (tail u)) volume 0 1 :=
    (pc.continuousOn_pgfKDeriv.comp pc.continuousOn_tailPi
      fun u hu ↦ pc.tailPi_mem_I01 hu).intervalIntegrable_of_Icc zero_le_one
  have hm_int : IntervalIntegrable (fun u ↦ pc.meanBatch - pc.pgfKDeriv (tail u)) volume 0 1 :=
    intervalIntegrable_const.sub hk_int
  have hB_sum : pc.meanService * (∫ u in (0 : ℝ)..1, pc.pgfKDeriv (tail u)) +
      pc.meanService * (∫ u in (0 : ℝ)..1, (pc.meanBatch - pc.pgfKDeriv (tail u))) =
      pc.meanService * pc.meanBatch := by
    rw [← mul_add, ← intervalIntegral.integral_add hk_int hm_int]; simp
  have h1sub_eq : (∫ u in (0 : ℝ)..1, (1 - pc.pgfK (tail u))) =
      1 - ∫ u in (0 : ℝ)..1, pc.pgfK (tail u) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const h_pgf_int,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  have ht3 : Tendsto (fun lam' ↦ pc.α / (2 * (1 - (pc.withRate lam').rho)))
      (𝓝[>] (0 : ℝ)) (𝓝 (pc.α / 2)) := by
    simpa only [mul_one] using tendsto_div_nhdsGT (tendsto_const_nhds (x := pc.α))
      (pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.const_mul (2 : ℝ)) (by norm_num)
  have ht4 : Tendsto (fun lam' ↦
      (pc.α / (1 - (pc.withRate lam').rho)) * ∫ u in (0 : ℝ)..1,
        (pc.withRate lam').serverDensity u * (1 - pc.pgfK (tail u)))
      (𝓝[>] (0 : ℝ)) (𝓝 (pc.α * (1 - ∫ u in (0 : ℝ)..1, pc.pgfK (tail u)))) := by
    have hint_eq : ∀ lam' : ℝ,
        (∫ u in (0 : ℝ)..1, (pc.withRate lam').serverDensity u * (1 - pc.pgfK (tail u))) =
        (pc.withRate lam').rho * (∫ u in (0 : ℝ)..1, pc.pi u * (1 - pc.pgfK (tail u))) +
          (1 - (pc.withRate lam').rho) *
            (∫ u in (0 : ℝ)..1, (1 - pc.pgfK (tail u))) := fun lam' ↦ by
      have hcongr : (∫ u in (0 : ℝ)..1, (pc.withRate lam').serverDensity u *
          (1 - pc.pgfK (tail u))) =
          ∫ u in (0 : ℝ)..1, (pc.withRate lam').rho * (pc.pi u * (1 - pc.pgfK (tail u))) +
            (1 - (pc.withRate lam').rho) * (1 - pc.pgfK (tail u)) :=
        intervalIntegral.integral_congr fun u _ ↦ by rw [pc.withRate_serverDensity]; ring
      rw [hcongr, intervalIntegral.integral_add (hi_p1sub.const_mul _) (hi_1sub.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [hint_eq, h1sub_eq]
    have hf1 : Tendsto (fun lam' ↦ pc.α / (1 - (pc.withRate lam').rho))
        (𝓝[>] (0 : ℝ)) (𝓝 pc.α) := by
      simpa only [div_one] using tendsto_div_nhdsGT (tendsto_const_nhds (x := pc.α))
        pc.tendsto_one_sub_withRate_rho_nhdsGT_zero one_ne_zero
    have hf2 := (pc.tendsto_withRate_rho_nhdsGT_zero.mul_const
        (∫ u in (0 : ℝ)..1, pc.pi u * (1 - pc.pgfK (tail u)))).add
      (pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.mul_const
        (1 - ∫ u in (0 : ℝ)..1, pc.pgfK (tail u)))
    simpa only [zero_mul, one_mul, zero_add] using tendsto_mul_nhdsGT hf1 hf2
  have ht5 : Tendsto (fun lam' ↦ (pc.withRate lam').rho * pc.secondService / (2 * pc.meanService))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul, zero_div] using
      (pc.tendsto_withRate_rho_nhdsGT_zero.mul_const pc.secondService).div_const
        (2 * pc.meanService)
  have ht6 : Tendsto (fun lam' ↦ (pc.withRate lam').rho ^ 2 * pc.secondService /
      (2 * (1 - (pc.withRate lam').rho) * pc.meanService)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnum := (tendsto_pow_nhdsGT pc.tendsto_withRate_rho_nhdsGT_zero 2).mul_const
      pc.secondService
    have hden := (pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.const_mul (2 : ℝ)).mul_const
      pc.meanService
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div] using
      tendsto_div_nhdsGT hnum hden (by simp [pc.meanService_pos.ne'])
  have ht7 : Tendsto (fun lam' ↦ ((pc.withRate lam').rho * pc.secondService /
      ((1 - (pc.withRate lam').rho) * pc.meanService)) * pc.batchRatioMean)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnum := pc.tendsto_withRate_rho_nhdsGT_zero.mul_const pc.secondService
    have hden := pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.mul_const pc.meanService
    simpa only [zero_mul, zero_div] using (tendsto_div_nhdsGT hnum hden
      (by simp [pc.meanService_pos.ne'])).mul_const pc.batchRatioMean
  have ht8 : Tendsto (fun lam' ↦ ((pc.withRate lam').rho * pc.secondService / pc.meanService) *
      (∫ ω in (0 : ℝ)..1, Real.exp ((pc.withRate lam').rho * ω) * (1 - pc.pgfK ω)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbd : ∀ lam' : ℝ,
        |((pc.withRate lam').rho * pc.secondService / pc.meanService) *
          (∫ ω in (0 : ℝ)..1, Real.exp ((pc.withRate lam').rho * ω) * (1 - pc.pgfK ω))| ≤
        (pc.withRate lam').rho * (pc.secondService / pc.meanService * Real.exp 1) := by
      intro lam'
      let q := pc.withRate lam'
      have h_int_norm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := Real.exp 1)
        (f := fun ω ↦ Real.exp (q.rho * ω) * (1 - pc.pgfK ω)) fun ω hω ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hω
          have hω01 : ω ∈ I01 := ⟨hω.1.le, hω.2⟩
          have h0 := pc.pgfK_nonneg hω01.1
          have h1 := pc.pgfK_le_one (abs_le.mpr ⟨by linarith [hω01.1], hω01.2⟩)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (sub_nonneg.mpr h1)]
          have he : Real.exp (q.rho * ω) ≤ Real.exp 1 :=
            Real.exp_le_exp.mpr (mul_le_one' q.rho_lt_one.le hω01.1 hω01.2)
          exact (mul_le_mul he (by linarith) (by linarith) (Real.exp_pos _).le).trans_eq (mul_one _)
      have h_int : |∫ ω in (0 : ℝ)..1, Real.exp (q.rho * ω) * (1 - pc.pgfK ω)| ≤ Real.exp 1 := by
        simpa only [Real.norm_eq_abs, show |1 - (0 : ℝ)| = 1 by norm_num, mul_one] using h_int_norm
      have hcoef : 0 ≤ q.rho * pc.secondService / pc.meanService :=
        div_nonneg (mul_nonneg q.rho_pos.le pc.secondService_nonneg) pc.meanService_pos.le
      rw [abs_mul, abs_of_nonneg hcoef]
      exact (mul_le_mul_of_nonneg_left h_int hcoef).trans_eq (by ring)
    have h_up : Tendsto (fun lam' ↦ (pc.withRate lam').rho *
        (pc.secondService / pc.meanService * Real.exp 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using pc.tendsto_withRate_rho_nhdsGT_zero.mul_const
        (pc.secondService / pc.meanService * Real.exp 1)
    exact squeeze_zero_norm'
      (Eventually.of_forall fun lam' ↦ (Real.norm_eq_abs _).trans_le (hbd lam')) h_up
  have heq : (fun lam' ↦ (pc.withRate lam').meanEXDelivery) = fun lam' ↦
      (1 / ((pc.withRate lam').lam * pc.meanBatch)) * (Real.exp (pc.withRate lam').rho - 1) *
        (∫ u in (0 : ℝ)..1, (pc.withRate lam').serverDensity u * pc.pgfKDeriv (tail u)) +
      (1 / ((pc.withRate lam').lam * pc.meanBatch)) * (∫ u in (0 : ℝ)..1,
        (pc.withRate lam').serverDensity u * (pc.meanBatch - pc.pgfKDeriv (tail u)) *
          (Real.exp ((pc.withRate lam').rho * tail u + (pc.withRate lam').rho) -
            (pc.withRate lam').rho * tail u * Real.exp ((pc.withRate lam').rho * tail u) - 1)) +
      pc.α / (2 * (1 - (pc.withRate lam').rho)) +
      (pc.α / (1 - (pc.withRate lam').rho)) * (∫ u in (0 : ℝ)..1,
        (pc.withRate lam').serverDensity u * (1 - pc.pgfK (tail u))) +
      (pc.withRate lam').rho * pc.secondService / (2 * pc.meanService) +
      (pc.withRate lam').rho ^ 2 * pc.secondService /
        (2 * (1 - (pc.withRate lam').rho) * pc.meanService) +
      ((pc.withRate lam').rho * pc.secondService /
        ((1 - (pc.withRate lam').rho) * pc.meanService)) * pc.batchRatioMean -
      ((pc.withRate lam').rho * pc.secondService / pc.meanService) *
        (∫ ω in (0 : ℝ)..1, Real.exp ((pc.withRate lam').rho * ω) * (1 - pc.pgfK ω)) +
      (pc.withRate lam').deliverySpreadTerm (pc.withRate lam').fKSolution := by
    ext lam'
    rw [(pc.withRate lam').meanEXDelivery_eq]
    simp only [withRate_meanBatch, withRate_pgfKDeriv, withRate_pi, withRate_α, withRate_pgfK,
      withRate_secondService, withRate_meanService, withRate_batchRatioMean, tail]
  rw [heq]
  have h_all := (((((((pc.tendsto_meanEXDelivery_term1.add pc.tendsto_meanEXDelivery_term2).add
    ht3).add ht4).add ht5).add ht6).add ht7).sub ht8).add pc.tendsto_meanEXDelivery_spread_zero
  have hlim : pc.meanService * (∫ u in (0 : ℝ)..1, pc.pgfKDeriv (∫ ν in u..1, pc.pi ν)) +
      pc.meanService * (∫ u in (0 : ℝ)..1,
        (pc.meanBatch - pc.pgfKDeriv (∫ ν in u..1, pc.pi ν))) +
      pc.α / 2 + pc.α * (1 - ∫ u in (0 : ℝ)..1, pc.pgfK (tail u)) + 0 + 0 + 0 - 0 + 0 =
      pc.meanService * pc.meanBatch + (3 / 2 : ℝ) * pc.α -
        pc.α * (∫ u in (0 : ℝ)..1, pc.pgfK (∫ x in u..1, pc.pi x)) := by
    dsimp only [tail] at hB_sum ⊢
    rw [hB_sum]
    ring
  rwa [hlim] at h_all

end ExhaustivePerformanceLightTraffic

section PolicyComparisonLightTraffic

/-- Light-traffic comparison of the mean batch sojourn time under the globally gated and
exhaustive polling policies as $\lambda' \downarrow 0$. -/
theorem tendsto_lightTraffic_meanGGBatchSojourn_sub_meanEXBatchSojourn (pc : PollingCircle) :
    Tendsto
      (fun lam' ↦ (pc.withRate lam').meanGGBatchSojourn - (pc.withRate lam').meanEXBatchSojourn)
      (𝓝[>] (0 : ℝ))
      (𝓝 (pc.α / 2 + pc.α * (∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (pc.pgfK (circleIntegral u x pc.pi) - pc.pgfK (circleIntegral 0 x pc.pi))))) := by
  have hsub := pc.tendsto_lightTraffic_meanGGBatchSojourn.sub
    pc.tendsto_lightTraffic_meanEXBatchSojourn
  have h_cdf : (∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x)) =
      ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral 0 x pc.pi) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [pc.arrivalCDF_eq_integral hx, circleIntegral_of_le hx.1]
  have h_const : (∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral 0 x pc.pi)) =
      ∫ _u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral 0 x pc.pi) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  have h_int_eq :
      (∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)) -
        ∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x) =
      ∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (pc.pgfK (circleIntegral u x pc.pi) - pc.pgfK (circleIntegral 0 x pc.pi)) := by
    rw [h_cdf, h_const, ← intervalIntegral.integral_sub pc.intervalIntegrable_integral_01_pgfK_circ
      intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact (intervalIntegral.integral_sub (pc.intervalIntegrable_pgfK_circ_slice hu)
      (pc.intervalIntegrable_pgfK_circ_slice zero_mem_I01)).symm
  have hlim : pc.meanService * pc.meanBatch + (3 / 2 : ℝ) * pc.α -
      pc.α * (∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x)) -
      (pc.meanBatch * pc.meanService + pc.α -
        pc.α * (∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi))) =
      pc.α / 2 + pc.α * (∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (pc.pgfK (circleIntegral u x pc.pi) - pc.pgfK (circleIntegral 0 x pc.pi))) := by
    rw [← h_int_eq]; ring
  rwa [hlim] at hsub

/-- Light-traffic comparison of the mean time to delivery under the globally gated and exhaustive
polling policies as $\lambda' \downarrow 0$. -/
theorem tendsto_lightTraffic_meanGGDelivery_sub_meanEXDelivery (pc : PollingCircle) :
    Tendsto
      (fun lam' ↦ (pc.withRate lam').meanGGDelivery - (pc.withRate lam').meanEXDelivery)
      (𝓝[>] (0 : ℝ))
      (𝓝 (pc.α * (∫ u in (0 : ℝ)..1, pc.pgfK (∫ x in u..1, pc.pi x)))) := by
  have hsub := pc.tendsto_lightTraffic_meanGGDelivery.sub pc.tendsto_lightTraffic_meanEXDelivery
  have hlim : pc.meanService * pc.meanBatch + (3 / 2 : ℝ) * pc.α -
      (pc.meanService * pc.meanBatch + (3 / 2 : ℝ) * pc.α -
        pc.α * (∫ u in (0 : ℝ)..1, pc.pgfK (∫ x in u..1, pc.pi x))) =
      pc.α * (∫ u in (0 : ℝ)..1, pc.pgfK (∫ x in u..1, pc.pi x)) := by ring
  rwa [hlim] at hsub

end PolicyComparisonLightTraffic

end PollingCircle

section ErrataWitnesses

/-- On `quadraticBatchCircle` ($\pi(x) = 3x^2$, $K \in \{1, 2\}$, $B \in \{1, 2\}$), the
light-traffic limits of $\mathbb{E}[D_{\mathrm{EX}}]$ and $\mathbb{E}[S^B_{\mathrm{GG}}]$ differ
(`171 / 56 ≠ 199 / 56`), refuting the prose equality on `main.tex` line 999 for general $\pi$. -/
theorem quadraticBatchCircle_lightTraffic_delivery_ne_GG_batchSojourn :
    Tendsto (fun lam' ↦ (quadraticBatchCircle.withRate lam').meanEXDelivery)
      (𝓝[>] (0 : ℝ)) (𝓝 (171 / 56)) ∧
      Tendsto (fun lam' ↦ (quadraticBatchCircle.withRate lam').meanGGBatchSojourn)
        (𝓝[>] (0 : ℝ)) (𝓝 (199 / 56)) ∧
      (171 / 56 : ℝ) ≠ 199 / 56 := by
  have hk1 : Integrable (fun k : ℕ ↦ (k : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  have hk2 : Integrable (fun k : ℕ ↦ (k : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  have hb1 : Integrable (fun b : ℝ≥0 ↦ (b : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0)) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  have hb2 : Integrable (fun b : ℝ≥0 ↦ (b : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0)) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
  have hmK : quadraticBatchCircle.meanBatch = 3 / 2 := by
    rw [PollingCircle.meanBatch_def]
    change ∫ k : ℕ, (k : ℝ) ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac 1) +
        ((1 / 2 : ℝ≥0∞) • Measure.dirac 2)) = 3 / 2
    rw [integral_add_measure hk1 hk2]; simp; norm_num
  have hmB : quadraticBatchCircle.meanService = 3 / 2 := by
    rw [PollingCircle.meanService_def]
    change ∫ b : ℝ≥0, (b : ℝ) ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0)) +
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0))) = 3 / 2
    rw [integral_add_measure hb1 hb2]; simp; norm_num
  have hpgf : ∀ z : ℝ, |z| ≤ 1 → quadraticBatchCircle.pgfK z = (z + z ^ 2) / 2 := fun z _ ↦ by
    have hz1 : Integrable (fun k : ℕ ↦ z ^ k) ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
      MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
    have hz2 : Integrable (fun k : ℕ ↦ z ^ k) ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) :=
      MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
    rw [PollingCircle.pgfK_def, TauCeti.Probability.pgf_def]
    change ∫ k : ℕ, z ^ k ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac 1) +
        ((1 / 2 : ℝ≥0∞) • Measure.dirac 2)) = (z + z ^ 2) / 2
    rw [integral_add_measure hz1 hz2]; simp; ring
  have hcdf : ∀ x ∈ I01, quadraticBatchCircle.arrivalCDF x = x ^ 3 := fun x hx ↦ by
    rw [quadraticBatchCircle.arrivalCDF_eq_integral hx]
    change ∫ u in (0 : ℝ)..x, 3 * u ^ 2 = x ^ 3
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have htail : ∀ u ∈ I01, ∫ x in u..1, quadraticBatchCircle.pi x = 1 - u ^ 3 := fun u _ ↦ by
    change ∫ x in u..1, 3 * x ^ 2 = 1 - u ^ 3
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have h_gg_int : ∫ x in (0 : ℝ)..1,
      quadraticBatchCircle.pgfK (quadraticBatchCircle.arrivalCDF x) = 11 / 56 := by
    have hcongr : ∫ x in (0 : ℝ)..1,
        quadraticBatchCircle.pgfK (quadraticBatchCircle.arrivalCDF x) =
        ∫ x in (0 : ℝ)..1, (x ^ 3 + x ^ 6) / 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [hcdf x hx,
        hpgf _ (by rw [abs_of_nonneg (pow_nonneg hx.1 3)]; exact pow_le_one₀ hx.1 hx.2)]
      ring
    have h3 : IntervalIntegrable (fun x : ℝ ↦ x ^ 3) volume 0 1 := Continuous.intervalIntegrable
      (by fun_prop) 0 1
    have h6 : IntervalIntegrable (fun x : ℝ ↦ x ^ 6) volume 0 1 := Continuous.intervalIntegrable
      (by fun_prop) 0 1
    rw [hcongr, intervalIntegral.integral_div, intervalIntegral.integral_add h3 h6,
      integral_pow, integral_pow]
    norm_num
  have h_ex_int : ∫ u in (0 : ℝ)..1,
      quadraticBatchCircle.pgfK (∫ x in u..1, quadraticBatchCircle.pi x) = 39 / 56 := by
    have hcongr : ∫ u in (0 : ℝ)..1,
        quadraticBatchCircle.pgfK (∫ x in u..1, quadraticBatchCircle.pi x) =
        ∫ u in (0 : ℝ)..1, (2 - 3 * u ^ 3 + u ^ 6) / 2 := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hu3 : u ^ 3 ∈ I01 := ⟨pow_nonneg hu.1 3, pow_le_one₀ hu.1 hu.2⟩
      rw [htail u hu, hpgf _ (abs_le.mpr ⟨by linarith [hu3.2], by linarith [hu3.1]⟩)]
      ring
    have h2 : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume 0 1 := intervalIntegrable_const
    have h3 : IntervalIntegrable (fun u : ℝ ↦ 3 * u ^ 3) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have h6 : IntervalIntegrable (fun u : ℝ ↦ u ^ 6) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [hcongr, intervalIntegral.integral_div, intervalIntegral.integral_add (h2.sub h3) h6,
      intervalIntegral.integral_sub h2 h3, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
  have hα : quadraticBatchCircle.α = 1 := rfl
  have hex := quadraticBatchCircle.tendsto_lightTraffic_meanEXDelivery
  have hgg := quadraticBatchCircle.tendsto_lightTraffic_meanGGBatchSojourn
  rw [hmB, hmK, hα, h_ex_int, show (3 / 2 : ℝ) * (3 / 2) + 3 / 2 * 1 - 1 * (39 / 56) = 171 / 56 by
    norm_num] at hex
  rw [hmB, hmK, hα, h_gg_int, show (3 / 2 : ℝ) * (3 / 2) + 3 / 2 * 1 - 1 * (11 / 56) = 199 / 56 by
    norm_num] at hgg
  exact ⟨hex, hgg, by norm_num⟩

/-- Existence of an asymmetric `PollingCircle` ($\pi(x) = 2(1 - x)$, $K \equiv 1$, $B \equiv 1$,
$\alpha = 1$) for which $\lim_{\lambda \downarrow 0} \mathbb{E}[D_{\mathrm{EX}}] = 13 / 6 >
11 / 6 = \lim_{\lambda \downarrow 0} \mathbb{E}[S^B_{\mathrm{GG}}]$, disproving both the
equality and the light-traffic dominance argument on `main.tex` line 999. -/
theorem exists_pollingCircle_lightTraffic_delivery_gt_GG_batchSojourn :
    ∃ pc : PollingCircle,
      Tendsto (fun lam' ↦ (pc.withRate lam').meanEXDelivery) (𝓝[>] (0 : ℝ)) (𝓝 (13 / 6)) ∧
      Tendsto (fun lam' ↦ (pc.withRate lam').meanGGBatchSojourn) (𝓝[>] (0 : ℝ)) (𝓝 (11 / 6)) ∧
      (11 / 6 : ℝ) < 13 / 6 := by
  have hint_sub : ∀ a b : ℝ, ∫ x in a..b, (1 - x) = (b - a) - (b ^ 2 - a ^ 2) / 2 := fun a b ↦ by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x)
      intervalIntegrable_const (Continuous.intervalIntegrable continuous_id a b),
      intervalIntegral.integral_const, integral_id]
    ring
  let pc : PollingCircle :=
    { α := 1, lam := 1 / 2, batchLaw := Measure.dirac 1, serviceLaw := Measure.dirac (1 : ℝ≥0),
      pi := fun x ↦ 2 * (1 - x), hα := zero_lt_one, hlam := by norm_num,
      hbatch_prob := inferInstance, hbatch_pos := by simp,
      hbatch_sq := integrable_dirac eNorm_lt_top, hservice_prob := inferInstance,
      hservice_pos := by simp, hservice_sq := integrable_dirac eNorm_lt_top,
      hpi_meas := measurable_const.mul (measurable_const.sub measurable_id),
      hpi_nonneg := fun _ hx ↦ by linarith [hx.2],
      hpi_bdd := ⟨2, fun _ hx ↦ by linarith [hx.1]⟩,
      hpi_int := by rw [intervalIntegral.integral_const_mul, hint_sub]; norm_num,
      hρ := by simp; norm_num }
  have hmK : pc.meanBatch = 1 := by rw [PollingCircle.meanBatch_def]; simp [pc]
  have hmB : pc.meanService = 1 := by rw [PollingCircle.meanService_def]; simp [pc]
  have hpgf : ∀ z : ℝ, pc.pgfK z = z := fun z ↦ by
    rw [PollingCircle.pgfK_def, TauCeti.Probability.pgf_def]; simp [pc]
  have hcdf : ∀ x ∈ I01, pc.arrivalCDF x = 2 * x - x ^ 2 := fun x hx ↦ by
    rw [pc.arrivalCDF_eq_integral hx]
    change ∫ u in (0 : ℝ)..x, 2 * (1 - u) = 2 * x - x ^ 2
    rw [intervalIntegral.integral_const_mul, hint_sub]; ring
  have h_gg_int : ∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x) = 2 / 3 := by
    have hcongr : ∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x) =
        ∫ x in (0 : ℝ)..1, (2 * x - x ^ 2) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hx; rw [hpgf, hcdf x hx]
    rw [hcongr, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
  have h_ex_int : ∫ u in (0 : ℝ)..1, pc.pgfK (∫ x in u..1, pc.pi x) = 1 / 3 := by
    have hcongr : ∫ u in (0 : ℝ)..1, pc.pgfK (∫ x in u..1, pc.pi x) =
        ∫ u in (0 : ℝ)..1, (1 - 2 * u + u ^ 2) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [hpgf]
      change ∫ x in u..1, 2 * (1 - x) = 1 - 2 * u + u ^ 2
      rw [intervalIntegral.integral_const_mul, hint_sub]; ring
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun u : ℝ ↦ 2 * u) volume 0 1 := Continuous.intervalIntegrable
      (by fun_prop) 0 1
    have h3 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2) volume 0 1 := Continuous.intervalIntegrable
      (by fun_prop) 0 1
    rw [hcongr, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  have hα : pc.α = 1 := rfl
  have hex := pc.tendsto_lightTraffic_meanEXDelivery
  have hgg := pc.tendsto_lightTraffic_meanGGBatchSojourn
  rw [hmB, hmK, hα, h_ex_int, show (1 : ℝ) * 1 + 3 / 2 * 1 - 1 * (1 / 3) = 13 / 6 by norm_num]
    at hex
  rw [hmB, hmK, hα, h_gg_int, show (1 : ℝ) * 1 + 3 / 2 * 1 - 1 * (2 / 3) = 11 / 6 by norm_num]
    at hgg
  exact ⟨pc, hex, hgg, by norm_num⟩

end ErrataWitnesses

end Papers.arxiv_2503_04448
