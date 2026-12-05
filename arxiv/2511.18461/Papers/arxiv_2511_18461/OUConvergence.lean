module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2511_18461.OrnsteinUhlenbeck
public import Papers.arxiv_2511_18461.SubordinatorConvergence

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Convergence of Stationary Ornstein--Uhlenbeck Processes (Lemma 3.2)

Formalizes Lemma 3.2 (`\label{lem:3-2.2}`) of Wu and Shu (`arXiv:2511.18461v1`), proving $L^p$
($p \in (0, 2)$) and in-probability uniform convergence of the stationary subordinated
$\alpha$-stable Ornstein--Uhlenbeck process to the Brownian Ornstein--Uhlenbeck process on $[-T, T]$
as $\alpha \to 2^-$. Uniform-in-$\alpha$ backward tail tightness and exponential tail-integral
convergence are in `OUTailTightness.lean`.

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - Lemma 3.2 (`\label{lem:3-2.2}`, lines 285--292):
    `integrable_sup_ouLevy_sub_ouBrownian_rpow`, `tendsto_integral_sup_ouLevy_sub_ouBrownian_rpow`,
    `tendsto_prob_sup_ouLevy_sub_ouBrownian_ge`, `tendstoInMeasure_sup_ouLevy_sub_ouBrownian`.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Measurability, Hölder, and Uniform Subordinator Moment Helpers -/

section OUConvergenceHelpers

/-- Any càdlàg real path has bounded absolute value on every compact interval $[a, b]$. -/
lemma bddAbove_abs_image_of_isCadlag {f : ℝ → ℝ} (hf : IsCadlag f) {a b : ℝ} :
    BddAbove ((fun t ↦ |f t|) '' Icc a b) := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).subset_closedBall 0
  exact ⟨C, fun _ ⟨t, ht, hty⟩ ↦ by
    rw [← hty]; simpa [Metric.mem_closedBall, Real.dist_eq] using hC ⟨t, ht, rfl⟩⟩

private lemma bddAbove_abs_image_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} :
    BddAbove ((fun t ↦ |f t|) '' Icc a b) :=
  bddAbove_abs_image_of_isCadlag hf.isCadlag

private lemma ennreal_add_rpow_le (a b : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (a ^ p + b ^ p) := by
  have hadd : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow hadd hp
    _ = (2 : ℝ≥0∞) ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (a ^ p + b ^ p) := by
        rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp]
        refine mul_le_mul_right ?_ _
        rcases le_total a b with hle | hle
        · rw [max_eq_right hle]; exact le_add_self
        · rw [max_eq_left hle]; exact le_self_add

/-- Elementary exponential-difference bound $|e^x - 1| \le |x| e^{|x|}$ for all
$x \in \mathbb{R}$. -/
lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
    have h2 : (-x + 1) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
    have h1 := Real.add_one_le_exp x
    have h2 : (1 : ℝ) ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

private lemma ofReal_sSup_abs_Icc_of_cadlag {f : ℝ → ℝ} (hf : IsCadlag f) {T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal (sSup ((fun t ↦ |f t|) '' Icc (-T) T)) =
      max (ENNReal.ofReal |f T|)
        (⨆ q : {q : ℚ // -T ≤ (q : ℝ) ∧ (q : ℝ) ≤ T}, ENNReal.ofReal |f q|) := by
  have hbdd := bddAbove_abs_image_of_isCadlag hf (a := -T) (b := T)
  have hfin : (⨆ q : {q : ℚ // -T ≤ (q : ℝ) ∧ (q : ℝ) ≤ T}, ENNReal.ofReal |f q|) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨q.1, q.2, rfl⟩))
  refine le_antisymm ?_ (max_le
    (ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨T, ⟨by linarith, le_rfl⟩, rfl⟩))
    (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨q.1, q.2, rfl⟩)))
  rw [ENNReal.ofReal_le_iff_le_toReal (max_ne_top ENNReal.ofReal_ne_top hfin)]
  refine csSup_le (Nonempty.image _ ⟨0, ⟨by linarith, hT.le⟩⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · exact (ENNReal.ofReal_le_iff_le_toReal (max_ne_top ENNReal.ofReal_ne_top hfin)).mp
      (le_max_left _ _)
  · refine le_trans ?_ (ENNReal.toReal_mono (max_ne_top ENNReal.ofReal_ne_top hfin)
      (le_max_right _ _))
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hboth := (Metric.tendsto_nhds.mp (hf.isRightContinuous t).abs δ hδ).and
      (Ioo_mem_nhdsGT ht_lt)
    rw [eventually_nhdsWithin_iff] at hboth
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hboth
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : t < t + r) ht_lt)
    have hq_prop := hr_sub (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [lt_of_lt_of_le hq2 (min_le_left _ _)]) hq1
    have hq_le : |f q| ≤
        (⨆ q' : {q : ℚ // -T ≤ (q : ℝ) ∧ (q : ℝ) ≤ T}, ENNReal.ofReal |f q'.1|).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
      exact le_iSup (fun q' : {q : ℚ // -T ≤ (q : ℝ) ∧ (q : ℝ) ≤ T} ↦ ENNReal.ofReal |f q'.1|)
        ⟨q, ⟨by linarith [ht.1], (lt_of_lt_of_le hq2 (min_le_right _ _)).le⟩⟩
    have hdist : abs (|f q| - |f t|) < δ := by simpa [Real.dist_eq] using hq_prop.1
    linarith [(abs_lt.mp hdist).1]

private lemma measurable_wiener_runningSup :
    Measurable (fun p : ℝ × C(ℝ, ℝ) ↦
      ENNReal.ofReal (sSup ((fun u ↦ |p.2 u|) '' Icc (-max p.1 0) (max p.1 0)))) := by
  have heq : (fun p : ℝ × C(ℝ, ℝ) ↦
      ENNReal.ofReal (sSup ((fun u ↦ |p.2 u|) '' Icc (-max p.1 0) (max p.1 0)))) =
      fun p ↦ max (ENNReal.ofReal |p.2 (1 * max p.1 0)|)
        (⨆ q : {q : ℚ // (-1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1},
          ENNReal.ofReal |p.2 ((q : ℝ) * max p.1 0)|) := by
    ext ⟨x, ω⟩
    set r := max x 0
    have hr : 0 ≤ r := le_max_right x 0
    have himg : (fun u ↦ |ω u|) '' Icc (-r) r = (fun t ↦ |ω (t * r)|) '' Icc (-1) 1 := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩
        rcases hr.eq_or_lt with hr0 | hr_pos
        · exact ⟨0, ⟨by norm_num, by norm_num⟩, by
            have : u = 0 := by linarith [hu.1, hu.2]
            simp [this, hr0.symm]⟩
        · exact ⟨u / r, ⟨(le_div_iff₀ hr_pos).mpr (by linarith [hu.1]),
            (div_le_iff₀ hr_pos).mpr (by linarith [hu.2])⟩,
            by dsimp only; rw [div_mul_cancel₀ _ hr_pos.ne']⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t * r, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
    rw [himg]
    exact ofReal_sSup_abs_Icc_of_cadlag
      (ω.continuous.comp (continuous_id.mul continuous_const)).isCadlag one_pos
  rw [heq]
  have hm (c : ℝ) : Measurable (fun p : ℝ × C(ℝ, ℝ) ↦ ENNReal.ofReal |p.2 (c * max p.1 0)|) :=
    (continuous_abs.measurable.comp (continuous_eval.measurable.comp
      (measurable_snd.prodMk
        (measurable_const.mul (measurable_fst.max measurable_const))))).ennreal_ofReal
  exact (hm 1).max (Measurable.iSup fun q ↦ hm q.1)

/-- Integrability and closed-form value of $\int_{-\infty}^{-R} e^{a s}\,ds = e^{-a R} / a$
for $a > 0$ and $R \in \mathbb{R}$. -/
lemma integral_exp_mul_Iic {a R : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (a * s)) (Iic (-R)) ∧
      ∫ s in Iic (-R), Real.exp (a * s) = Real.exp (-a * R) / a := by
  have hint_ioi : IntegrableOn (fun u : ℝ ↦ Real.exp ((-a) * u)) (Ioi R) :=
    integrableOn_exp_mul_Ioi (by linarith) R
  have hint_ici : IntegrableOn (fun u : ℝ ↦ Real.exp ((-a) * u)) (Ici R) :=
    hint_ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (a * s)) (Iic (-R)) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ici R = Iic (-R) := by ext x; simp
    have h1 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun u : ℝ ↦ Real.exp ((-a) * u))
      (s := Ici R)).mpr hint_ici
    rw [hpre] at h1
    exact h1.congr_fun (fun s _ ↦ by simp [Function.comp_apply, mul_neg, neg_mul]) measurableSet_Iic
  refine ⟨hint, ?_⟩
  have hsub := integral_comp_neg_Iic (c := -R) (f := fun u : ℝ ↦ Real.exp ((-a) * u))
  simp only [neg_neg] at hsub
  rw [show (fun s : ℝ ↦ Real.exp (a * s)) = fun s ↦ Real.exp ((-a) * (-s)) by
    ext s; congr 1; ring, hsub, integral_exp_mul_Ioi (by linarith) R]
  ring

private lemma lintegral_exp_mul_rpow_le_Iic {p R : ℝ} (hp1 : 1 ≤ p) (hR : 0 ≤ R)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Iic (-R)))) :
    (∫⁻ s in Iic (-R), ENNReal.ofReal (Real.exp s) * g s) ^ p ≤
      ∫⁻ s in Iic (-R), ENNReal.ofReal (Real.exp s) * (g s) ^ p := by
  rcases hp1.eq_or_lt with rfl | hp_gt
  · simp
  · let q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]; refine ⟨hp_gt, ?_⟩
      have : p - 1 ≠ 0 := by linarith
      dsimp only [q]; field_simp; ring
    have hq_pos : 0 < q := hpq.symm.pos
    have hdecomp : (fun s : ℝ ↦ ENNReal.ofReal (Real.exp s) * g s) =
        fun s ↦ (ENNReal.ofReal (Real.exp (s / p)) * g s) * ENNReal.ofReal (Real.exp (s / q)) := by
      ext s
      rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      calc s = s * (p⁻¹ + q⁻¹) := by rw [hpq.inv_add_inv_eq_one, mul_one]
        _ = s / p + s / q := by ring
    have hf1 : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (s / p)) * g s)
        (volume.restrict (Iic (-R))) :=
      ((Real.continuous_exp.measurable.comp
        (measurable_id.div_const p)).ennreal_ofReal).aemeasurable.mul hg
    have hf2 : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (s / q)))
        (volume.restrict (Iic (-R))) :=
      ((Real.continuous_exp.measurable.comp
        (measurable_id.div_const q)).ennreal_ofReal).aemeasurable
    have hpow1 : (fun s : ℝ ↦ (ENNReal.ofReal (Real.exp (s / p)) * g s) ^ p) =
        fun s ↦ ENNReal.ofReal (Real.exp s) * (g s) ^ p := by
      ext s
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        div_mul_cancel₀ _ (by linarith : p ≠ 0)]
    have hpow2 : (fun s : ℝ ↦ (ENNReal.ofReal (Real.exp (s / q))) ^ q) =
        fun s ↦ ENNReal.ofReal (Real.exp s) := by
      ext s
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        div_mul_cancel₀ _ hq_pos.ne']
    have hexp_le1 : (∫⁻ s in Iic (-R), ENNReal.ofReal (Real.exp s)) ^ (1 / q) ≤ 1 := by
      have hi := integral_exp_mul_Iic (R := R) one_pos
      simp only [one_mul, neg_one_mul, div_one] at hi
      rw [← ofReal_integral_eq_lintegral_ofReal hi.1
        (ae_restrict_of_forall_mem measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le), hi.2]
      have h1 : ENNReal.ofReal (Real.exp (-R)) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith))
      simpa using ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / q)
    rw [hdecomp]
    calc (∫⁻ s in Iic (-R), (ENNReal.ofReal (Real.exp (s / p)) * g s) *
            ENNReal.ofReal (Real.exp (s / q))) ^ p
        ≤ ((∫⁻ s in Iic (-R), (ENNReal.ofReal (Real.exp (s / p)) * g s) ^ p) ^ (1 / p) *
            (∫⁻ s in Iic (-R), (ENNReal.ofReal (Real.exp (s / q))) ^ q) ^ (1 / q)) ^ p :=
          ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hf1 hf2) (by linarith)
      _ ≤ ((∫⁻ s in Iic (-R), ENNReal.ofReal (Real.exp s) * (g s) ^ p) ^ (1 / p) * 1) ^ p := by
          rw [hpow1, hpow2]
          exact ENNReal.rpow_le_rpow (mul_le_mul_right hexp_le1 _) (by linarith)
      _ = ∫⁻ s in Iic (-R), ENNReal.ofReal (Real.exp s) * (g s) ^ p := by
          rw [mul_one, ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : p ≠ 0),
            ENNReal.rpow_one]

private lemma lintegral_neg_coupledSubordinator_rpow_le {q α₀ α a : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hα₀ : α₀ ∈ Ioo (max 1 (2 * q)) 2) (hα : α ∈ Ico α₀ 2) (ha : 1 ≤ a) :
    ∫⁻ π, ENNReal.ofReal ((-coupledSubordinator α (-a) π) ^ q) ∂prmMeasure ≤
      ENNReal.ofReal ((1 + 2 / (α₀ / (2 * q) - 1)) * a) := by
  have hq_pos : 0 < q := hq.1
  have ha_pos : 0 < a := lt_of_lt_of_le one_pos ha
  have hα₀_gt1 : 1 < α₀ := (max_lt_iff.mp hα₀.1).1
  have hα₀_gt2q : 2 * q < α₀ := (max_lt_iff.mp hα₀.1).2
  have hα₀_pos : 0 < α₀ := lt_trans zero_lt_one hα₀_gt1
  have hα1 : 1 < α := lt_of_lt_of_le hα₀_gt1 hα.1
  have hm_sub : Measurable (fun π ↦ -coupledSubordinator α (-a) π) :=
    (measurable_uncurry_coupledSubordinator.comp
      ((measurable_const (a := (α, -a))).prodMk measurable_id)).neg
  have hnn : ∀ π, 0 ≤ -coupledSubordinator α (-a) π := fun π ↦ by
    have : coupledSubordinator α (-a) π ≤ 0 := by
      simpa only [coupledSubordinator_zero] using
        monotone_coupledSubordinator α π (by linarith : -a ≤ 0)
    linarith
  rw [lintegral_eq_lintegral_meas_le prmMeasure (.of_forall fun π ↦ Real.rpow_nonneg (hnn π) q)
    (hm_sub.pow_const q).aemeasurable]
  let t₀ : ℝ := a ^ (2 * q / α₀)
  have ht₀_ge1 : 1 ≤ t₀ := Real.one_le_rpow ha (by positivity)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le one_pos ht₀_ge1
  rw [← Ioc_union_Ioi_eq_Ioi ht₀_pos.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have hpart1 : ∫⁻ t in Ioc 0 t₀, prmMeasure {π | t ≤ (-coupledSubordinator α (-a) π) ^ q} ≤
      ENNReal.ofReal t₀ :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans
      (by simp [Real.volume_Ioc, sub_zero])
  let β : ℝ := α₀ / (2 * q)
  have hβ_gt1 : 1 < β := by dsimp only [β]; rw [one_lt_div (by positivity)]; exact hα₀_gt2q
  have hβm1_pos : 0 < β - 1 := sub_pos.mpr hβ_gt1
  have hpart2 : ∫⁻ t in Ioi t₀, prmMeasure {π | t ≤ (-coupledSubordinator α (-a) π) ^ q} ≤
      ENNReal.ofReal (2 / (β - 1) * t₀) := by
    have hmono : ∀ t ∈ Ioi t₀, prmMeasure {π | t ≤ (-coupledSubordinator α (-a) π) ^ q} ≤
        ENNReal.ofReal (2 * a * t ^ (-β)) := by
      intro t (ht : t₀ < t)
      have ht_pos : 0 < t := lt_trans ht₀_pos ht
      have hset : {π | t ≤ (-coupledSubordinator α (-a) π) ^ q} =
          {π | t ^ (1 / q) ≤ -coupledSubordinator α (-a) π} := by
        ext π; simp only [mem_ofPred_eq]; constructor
        · intro h
          calc t ^ (1 / q) ≤ ((-coupledSubordinator α (-a) π) ^ q) ^ (1 / q) :=
                Real.rpow_le_rpow ht_pos.le h (by positivity)
            _ = -coupledSubordinator α (-a) π := by
                rw [← Real.rpow_mul (hnn π), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
        · intro h
          calc t = (t ^ (1 / q)) ^ q := by
                rw [← Real.rpow_mul ht_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
            _ ≤ (-coupledSubordinator α (-a) π) ^ q := Real.rpow_le_rpow (by positivity) h hq_pos.le
      rw [hset]
      refine (prmMeasure_neg_coupledSubordinator_ge_le hα1 hα.2 ha_pos.le (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.rpow_mul ht_pos.le]
      have hexp : 1 / q * (-α / 2) ≤ -β := by
        dsimp only [β]
        have h1 : α₀ / (2 * q) ≤ α / (2 * q) := div_le_div_of_nonneg_right hα.1 (by positivity)
        have h2 : 1 / q * (-α / 2) = -(α / (2 * q)) := by ring
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (lt_of_le_of_lt ht₀_ge1 ht).le hexp) (by positivity)
    calc ∫⁻ t in Ioi t₀, prmMeasure {π | t ≤ (-coupledSubordinator α (-a) π) ^ q}
        ≤ ∫⁻ t in Ioi t₀, ENNReal.ofReal (2 * a * t ^ (-β)) :=
          setLIntegral_mono' measurableSet_Ioi hmono
      _ = ENNReal.ofReal (∫ t in Ioi t₀, 2 * a * t ^ (-β)) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_Ioi_rpow_of_lt (by linarith) ht₀_pos).const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : t₀ < t) ↦ by
              have := lt_trans ht₀_pos ht; positivity)).symm
      _ = ENNReal.ofReal (2 / (β - 1) * t₀) := by
          congr 1
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht₀_pos]
          have hpow : a * t₀ ^ (-β + 1) = t₀ := by
            dsimp only [t₀, β]
            have hq_ne : q ≠ 0 := hq_pos.ne'
            have hα₀_ne : α₀ ≠ 0 := hα₀_pos.ne'
            rw [← Real.rpow_mul ha_pos.le, ← Real.rpow_one_add' ha_pos.le (by
              have : 1 + 2 * q / α₀ * (-(α₀ / (2 * q)) + 1) = 2 * q / α₀ := by field_simp; ring
              rw [this]; positivity)]
            congr 1; field_simp; ring
          have hne : -β + 1 ≠ 0 := by linarith
          calc 2 * a * (-t₀ ^ (-β + 1) / (-β + 1))
              = 2 * (a * t₀ ^ (-β + 1)) / (β - 1) := by field_simp; ring
            _ = 2 / (β - 1) * t₀ := by rw [hpow]; ring
  have ht₀_le_a : t₀ ≤ a := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ha ((div_le_one hα₀_pos).mpr hα₀_gt2q.le)
  calc (∫⁻ t in Ioc 0 t₀, prmMeasure {π | t ≤ (-coupledSubordinator α (-a) π) ^ q}) +
          ∫⁻ t in Ioi t₀, prmMeasure {π | t ≤ (-coupledSubordinator α (-a) π) ^ q}
      ≤ ENNReal.ofReal t₀ + ENNReal.ofReal (2 / (β - 1) * t₀) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((1 + 2 / (β - 1)) * t₀) := by
        rw [← ENNReal.ofReal_add ht₀_pos.le (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal ((1 + 2 / (α₀ / (2 * q) - 1)) * a) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht₀_le_a (by positivity))

end OUConvergenceHelpers

/-! ### 2. Lemma 3.2 (`\label{lem:3-2.2}`): $L^p$ Uniform Convergence of Stationary OU Processes -/

section Lemma32

/-- Running supremum $\sup_{t \in [-T, T]} |z_t^\alpha - z_t|$ of the OU discrepancy. -/
noncomputable def ouDiffSup (α T : ℝ) (ωπ : LevySampleSpace) : ℝ :=
  sSup ((fun t ↦ |ouLevy α (levyShift α t ωπ) - ouBrownian (brownianShift t ωπ)|) '' Icc (-T) T)

lemma ouDiffSup_def (α T : ℝ) (ωπ : LevySampleSpace) :
    ouDiffSup α T ωπ = sSup ((fun t ↦
      |ouLevy α (levyShift α t ωπ) - ouBrownian (brownianShift t ωπ)|) '' Icc (-T) T) := by rfl

private noncomputable def subDiffSup (α M : ℝ) (π : Measure (ℝ × ℝ)) : ℝ :=
  sSup ((fun u ↦ |coupledSubordinator α u π - u|) '' Icc (-M) M)

private lemma ouDiffSup_nonneg {α T : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hT : 0 < T)
    {ωπ : LevySampleSpace} (hL : ωπ ∈ levyTemperedSet α) (hB : ωπ ∈ brownianTemperedSet) :
    0 ≤ ouDiffSup α T ωπ := by
  have hcad := (isCadlag_ouLevy_shift hα1 hα2 hL).continuous_comp₂
    (continuous_ouBrownian_shift hB).isCadlag continuous_sub
  exact le_trans (abs_nonneg _)
    (le_csSup (bddAbove_abs_image_of_isCadlag hcad) ⟨0, ⟨by linarith, hT.le⟩, rfl⟩)

private lemma ae_ouDiffSup_nonneg {α T : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hT : 0 < T) :
    ∀ᵐ ωπ ∂levyProbMeasure, 0 ≤ ouDiffSup α T ωπ := by
  filter_upwards [ae_mem_levyTemperedSet hα1 hα2, ae_mem_brownianTemperedSet] with ωπ hL hB
  exact ouDiffSup_nonneg hα1 hα2 hT hL hB

private lemma subDiffSup_nonneg (α : ℝ) {M : ℝ} (hM : 0 < M) (π : Measure (ℝ × ℝ)) :
    0 ≤ subDiffSup α M π := by
  have hcad := (isCadlag_coupledSubordinator α π).continuous_comp₂
    continuous_id.isCadlag continuous_sub
  exact le_trans (abs_nonneg _)
    (le_csSup (bddAbove_abs_image_of_isCadlag hcad) ⟨0, ⟨by linarith, hM.le⟩, rfl⟩)

private lemma aemeasurable_ouDiffSup {α T : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hT : 0 < T) :
    AEMeasurable (ouDiffSup α T) levyProbMeasure := by
  have hm_at (t : ℝ) : Measurable (fun ωπ ↦
      ENNReal.ofReal |ouLevy α (levyShift α t ωπ) - ouBrownian (brownianShift t ωπ)|) := by
    have h1 := (measurable_uncurry_ouLevy_shift α).comp
      ((measurable_const (a := t)).prodMk measurable_id)
    have h2 := measurable_uncurry_ouBrownian_shift.comp
      ((measurable_const (a := t)).prodMk measurable_id)
    exact (continuous_abs.measurable.comp (h1.sub h2)).ennreal_ofReal
  let QSet : Type := {q : ℚ // -T ≤ (q : ℝ) ∧ (q : ℝ) ≤ T}
  let g_enn : LevySampleSpace → ℝ≥0∞ := fun ωπ ↦
    max (ENNReal.ofReal |ouLevy α (levyShift α T ωπ) - ouBrownian (brownianShift T ωπ)|)
      (⨆ q : QSet,
        ENNReal.ofReal |ouLevy α (levyShift α q.1 ωπ) - ouBrownian (brownianShift q.1 ωπ)|)
  have hm_sup : Measurable (fun ωπ ↦ ⨆ q : QSet,
      ENNReal.ofReal |ouLevy α (levyShift α q.1 ωπ) - ouBrownian (brownianShift q.1 ωπ)|) :=
    Measurable.iSup fun q ↦ hm_at q.1
  have hm_max : Measurable g_enn := (hm_at T).max hm_sup
  let g : LevySampleSpace → ℝ := fun ωπ ↦ (g_enn ωπ).toReal
  have hgm : Measurable g := hm_max.ennreal_toReal
  refine hgm.aemeasurable.congr ?_
  filter_upwards [ae_mem_levyTemperedSet hα1 hα2, ae_mem_brownianTemperedSet] with ωπ hL hB
  have hcad := (isCadlag_ouLevy_shift hα1 hα2 hL).continuous_comp₂
    (continuous_ouBrownian_shift hB).isCadlag continuous_sub
  dsimp only [g, g_enn]
  rw [← ofReal_sSup_abs_Icc_of_cadlag hcad hT]
  exact ENNReal.toReal_ofReal (ouDiffSup_nonneg hα1 hα2 hT hL hB)

private noncomputable def ouNearSup (α M : ℝ) (ωπ : LevySampleSpace) : ℝ :=
  sSup ((fun u ↦ |subordinatedBrownian α u ωπ - brownianCoord u ωπ|) '' Icc (-M) M)

private lemma ouNearSup_nonneg (α : ℝ) {M : ℝ} (hM : 0 ≤ M) (ωπ : LevySampleSpace) :
    0 ≤ ouNearSup α M ωπ := by
  have hcad := (isCadlag_subordinatedBrownian α ωπ).continuous_comp₂
    (continuous_brownianCoord ωπ).isCadlag continuous_sub
  exact le_trans (abs_nonneg _)
    (le_csSup (bddAbove_abs_image_of_isCadlag hcad) ⟨0, ⟨by linarith, hM⟩, rfl⟩)

private lemma measurable_ouNearSup (α : ℝ) {M : ℝ} (hM : 0 < M) :
    Measurable (fun ωπ : LevySampleSpace ↦ ENNReal.ofReal (ouNearSup α M ωπ)) := by
  have hm_at (u : ℝ) : Measurable (fun ωπ : LevySampleSpace ↦
      ENNReal.ofReal |subordinatedBrownian α u ωπ - brownianCoord u ωπ|) :=
    (continuous_abs.measurable.comp
      (((measurable_uncurry_subordinatedBrownian α).comp
        ((measurable_const (a := u)).prodMk measurable_id)).sub
        (measurable_uncurry_brownianCoord.comp
          ((measurable_const (a := u)).prodMk measurable_id)))).ennreal_ofReal
  let QSet : Type := {q : ℚ // -M ≤ (q : ℝ) ∧ (q : ℝ) ≤ M}
  let g_enn : LevySampleSpace → ℝ≥0∞ := fun ωπ ↦
    max (ENNReal.ofReal |subordinatedBrownian α M ωπ - brownianCoord M ωπ|)
      (⨆ q : QSet, ENNReal.ofReal |subordinatedBrownian α q.1 ωπ - brownianCoord q.1 ωπ|)
  have hm_sup : Measurable (fun ωπ ↦ ⨆ q : QSet,
      ENNReal.ofReal |subordinatedBrownian α q.1 ωπ - brownianCoord q.1 ωπ|) :=
    Measurable.iSup fun q ↦ hm_at q.1
  have hm_max : Measurable g_enn := (hm_at M).max hm_sup
  have heq : (fun ωπ : LevySampleSpace ↦ ENNReal.ofReal (ouNearSup α M ωπ)) = g_enn := by
    ext ωπ
    have hcad := (isCadlag_subordinatedBrownian α ωπ).continuous_comp₂
      (continuous_brownianCoord ωπ).isCadlag continuous_sub
    exact ofReal_sSup_abs_Icc_of_cadlag hcad hM
  rw [heq]
  exact hm_max

private noncomputable def ouTailU (α T s : ℝ) (ωπ : LevySampleSpace) : ℝ≥0∞ :=
  ENNReal.ofReal (sSup ((fun v ↦ |ωπ.1 v|) '' Icc (-max (T - s) 0) (max (T - s) 0))) +
  ENNReal.ofReal (sSup ((fun v ↦ |ωπ.1 v|) ''
    Icc (-max (-coupledSubordinator α (s - T) ωπ.2) 0)
      (max (-coupledSubordinator α (s - T) ωπ.2) 0)))

private lemma measurable_ouTailU_fst (T : ℝ) :
    Measurable (fun q : ℝ × LevySampleSpace ↦ ENNReal.ofReal
      (sSup ((fun v ↦ |q.2.1 v|) '' Icc (-max (T - q.1) 0) (max (T - q.1) 0)))) :=
  measurable_wiener_runningSup.comp
    ((measurable_const.sub measurable_fst).prodMk (measurable_fst.comp measurable_snd))

private lemma measurable_ouTailU_snd (α T : ℝ) :
    Measurable (fun q : ℝ × LevySampleSpace ↦ ENNReal.ofReal (sSup ((fun v ↦ |q.2.1 v|) ''
      Icc (-max (-coupledSubordinator α (q.1 - T) q.2.2) 0)
        (max (-coupledSubordinator α (q.1 - T) q.2.2) 0)))) :=
  measurable_wiener_runningSup.comp
    (((measurable_uncurry_coupledSubordinator.comp
      ((measurable_const.prodMk (measurable_fst.sub measurable_const)).prodMk
        (measurable_snd.comp measurable_snd))).neg).prodMk (measurable_fst.comp measurable_snd))

private lemma measurable_ouTailU (α T : ℝ) :
    Measurable (fun q : ℝ × LevySampleSpace ↦ ouTailU α T q.1 q.2) :=
  (measurable_ouTailU_fst T).add (measurable_ouTailU_snd α T)

private noncomputable def ouTailBound (α T R : ℝ) (ωπ : LevySampleSpace) : ℝ≥0∞ :=
  ∫⁻ s in Iic (-R), ENNReal.ofReal (Real.exp s) * ouTailU α T s ωπ

private lemma measurable_ouTailBound (α T R : ℝ) :
    Measurable (fun ωπ : LevySampleSpace ↦ ouTailBound α T R ωπ) :=
  Measurable.lintegral_prod_right' (ν := volume.restrict (Iic (-R)))
    (((Real.continuous_exp.measurable.comp measurable_snd).ennreal_ofReal).mul
      ((measurable_ouTailU α T).comp measurable_swap))

private lemma ouDiffSup_le_near_add_tail {α T R : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hT : 0 < T)
    (hRT : T ≤ R) {ωπ : LevySampleSpace} (hL : ωπ ∈ levyTemperedSet α)
    (hB : ωπ ∈ brownianTemperedSet) :
    ENNReal.ofReal (ouDiffSup α T ωπ) ≤
      ENNReal.ofReal (2 * ouNearSup α (T + R) ωπ) + ouTailBound α T R ωπ := by
  let M : ℝ := T + R
  let Near : ℝ := ouNearSup α M ωπ
  let U (s : ℝ) : ℝ≥0∞ := ouTailU α T s ωπ
  let Tail : ℝ≥0∞ := ouTailBound α T R ωπ
  have hcad_W : IsCadlag (fun u ↦ subordinatedBrownian α u ωπ - brownianCoord u ωπ) :=
    (isCadlag_subordinatedBrownian α ωπ).continuous_comp₂
      (continuous_brownianCoord ωπ).isCadlag continuous_sub
  have hbdd_W := bddAbove_abs_image_of_isCadlag hcad_W (a := -M) (b := M)
  have hNear_nn : 0 ≤ Near := ouNearSup_nonneg α (by linarith) ωπ
  change ENNReal.ofReal (ouDiffSup α T ωπ) ≤ ENNReal.ofReal (2 * Near) + Tail
  by_cases hTtop : Tail = ∞
  · rw [hTtop, add_top]; exact le_top
  · rw [← ENNReal.ofReal_toReal hTtop, ← ENNReal.ofReal_add (by linarith) ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal (csSup_le (Nonempty.image _ ⟨0, ⟨by linarith, hT.le⟩⟩) ?_)
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [ouLevy_levyShift hα1 hα2 hL t, ouBrownian_brownianShift hB t]
    have hdiff_eq : (subordinatedBrownian α t ωπ -
          ∫ s in Iic (0 : ℝ), Real.exp s * subordinatedBrownian α (t + s) ωπ) -
        (brownianCoord t ωπ - ∫ s in Iic (0 : ℝ), Real.exp s * brownianCoord (t + s) ωπ) =
        (subordinatedBrownian α t ωπ - brownianCoord t ωπ) -
          ∫ s in Iic (0 : ℝ), Real.exp s *
            (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ) := by
      have hsub := (integral_sub (integrableOn_exp_mul_subordinatedBrownian hL t)
        (integrableOn_exp_mul_brownianCoord hB t)).symm
      have hmul : ∫ s in Iic (0 : ℝ), (Real.exp s * subordinatedBrownian α (t + s) ωπ -
            Real.exp s * brownianCoord (t + s) ωπ) =
          ∫ s in Iic (0 : ℝ), Real.exp s *
            (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ) :=
        setIntegral_congr_fun measurableSet_Iic fun s _ ↦ (mul_sub _ _ _).symm
      linarith
    rw [hdiff_eq]
    have hterm1 : |subordinatedBrownian α t ωπ - brownianCoord t ωπ| ≤ Near :=
      le_csSup hbdd_W ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    have hint_all : IntegrableOn (fun s : ℝ ↦ Real.exp s *
        (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ)) (Iic (0 : ℝ)) :=
      ((integrableOn_exp_mul_subordinatedBrownian hL t).sub
        (integrableOn_exp_mul_brownianCoord hB t)).congr_fun
        (fun s _ ↦ by simp [mul_sub]) measurableSet_Iic
    have hsplit_int : ∫ s in Iic (0 : ℝ), Real.exp s *
          (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ) =
        (∫ s in Iic (-R), Real.exp s *
          (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ)) +
        ∫ s in Ioc (-R) 0, Real.exp s *
          (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ) := by
      rw [← Iic_union_Ioc_eq_Iic (by linarith : -R ≤ 0),
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (hint_all.mono_set (Iic_subset_Iic.mpr (by linarith)))
          (hint_all.mono_set Ioc_subset_Iic_self)]
    have hnear_int : |∫ s in Ioc (-R) 0, Real.exp s *
        (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ)| ≤ Near := by
      calc |∫ s in Ioc (-R) 0, Real.exp s *
            (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ)|
          ≤ ∫ s in Ioc (-R) 0, ‖Real.exp s *
              (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc (-R) 0, Real.exp s * Near := by
            refine setIntegral_mono_on (hint_all.mono_set Ioc_subset_Iic_self).norm
              ((integrableOn_exp_Iic_zero.mono_set Ioc_subset_Iic_self).mul_const _)
              measurableSet_Ioc fun s hs ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
            exact mul_le_mul_of_nonneg_left
              (le_csSup hbdd_W ⟨t + s, ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩, rfl⟩)
              (Real.exp_pos s).le
        _ ≤ ∫ s in Iic (0 : ℝ), Real.exp s * Near :=
            setIntegral_mono_set (integrableOn_exp_Iic_zero.mul_const _)
              (ae_restrict_of_forall_mem measurableSet_Iic fun s _ ↦
                mul_nonneg (Real.exp_pos s).le hNear_nn)
              (Eventually.of_forall fun _ hx ↦ hx.2)
        _ = Near := by rw [integral_mul_const, integral_exp_Iic_zero, one_mul]
    have htail_int : |∫ s in Iic (-R), Real.exp s *
        (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ)| ≤ Tail.toReal := by
      have hint_R := (hint_all.mono_set (Iic_subset_Iic.mpr (by linarith : -R ≤ 0))).norm
      have hle_ofReal : ENNReal.ofReal (∫ s in Iic (-R), ‖Real.exp s *
          (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ)‖) ≤ Tail := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_R
          (ae_restrict_of_forall_mem measurableSet_Iic fun _ _ ↦ norm_nonneg _)]
        refine setLIntegral_mono' measurableSet_Iic fun s (hs : s ≤ -R) ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s),
          ENNReal.ofReal_mul (Real.exp_pos s).le]
        refine mul_le_mul_right ?_ _
        have hts_np : t + s ≤ 0 := by linarith [ht.2, hRT]
        have hS_np : coupledSubordinator α (t + s) ωπ.2 ≤ 0 := by
          simpa only [coupledSubordinator_zero] using monotone_coupledSubordinator α ωπ.2 hts_np
        have hS_lo := monotone_coupledSubordinator α ωπ.2 (by linarith [ht.1] : s - T ≤ t + s)
        have hS_nn : 0 ≤ -coupledSubordinator α (s - T) ωπ.2 := by
          have : coupledSubordinator α (s - T) ωπ.2 ≤ 0 := by
            simpa only [coupledSubordinator_zero] using
              monotone_coupledSubordinator α ωπ.2 (by linarith : s - T ≤ 0)
          linarith
        have h1 : |ωπ.1 (t + s)| ≤ sSup ((fun v ↦ |ωπ.1 v|) '' Icc (-(T - s)) (T - s)) :=
          le_csSup (bddAbove_abs_image_of_continuous ωπ.1.continuous)
            ⟨t + s, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
        have h2 : |ωπ.1 (coupledSubordinator α (t + s) ωπ.2)| ≤
            sSup ((fun v ↦ |ωπ.1 v|) ''
              Icc (-(-coupledSubordinator α (s - T) ωπ.2)) (-coupledSubordinator α (s - T) ωπ.2)) :=
          le_csSup (bddAbove_abs_image_of_continuous ωπ.1.continuous)
            ⟨coupledSubordinator α (t + s) ωπ.2, ⟨by linarith, by linarith⟩, rfl⟩
        have htri : |subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ| ≤
            sSup ((fun v ↦ |ωπ.1 v|) '' Icc (-(T - s)) (T - s)) +
            sSup ((fun v ↦ |ωπ.1 v|) ''
              Icc (-(-coupledSubordinator α (s - T) ωπ.2))
                (-coupledSubordinator α (s - T) ωπ.2)) := by
          rw [subordinatedBrownian_def, brownianCoord_def]
          linarith [abs_sub (ωπ.1 (coupledSubordinator α (t + s) ωπ.2)) (ωπ.1 (t + s))]
        dsimp only [U, ouTailU]
        rw [max_eq_left (by linarith : 0 ≤ T - s), max_eq_left hS_nn]
        exact (ENNReal.ofReal_le_ofReal htri).trans ENNReal.ofReal_add_le
      calc |∫ s in Iic (-R), Real.exp s *
            (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ)|
          ≤ ∫ s in Iic (-R), ‖Real.exp s *
              (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ Tail.toReal := (ENNReal.ofReal_le_iff_le_toReal hTtop).mp hle_ofReal
    rw [hsplit_int]
    have htri1 := abs_sub (subordinatedBrownian α t ωπ - brownianCoord t ωπ)
      ((∫ s in Iic (-R), Real.exp s *
          (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ)) +
        ∫ s in Ioc (-R) 0, Real.exp s *
          (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ))
    have htri2 := abs_add_le
      (∫ s in Iic (-R), Real.exp s *
        (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ))
      (∫ s in Ioc (-R) 0, Real.exp s *
        (subordinatedBrownian α (t + s) ωπ - brownianCoord (t + s) ωπ))
    linarith

private lemma lintegral_tail_rpow_le {p T α₀ : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (hT : 0 < T)
    (hα₀ : α₀ ∈ Ioo (max 1 p) 2) :
    ∃ C₂ > 0, ∀ R : ℝ, max 1 T ≤ R → ∀ α ∈ Ico α₀ 2,
      ∫⁻ ωπ, (ouTailBound α T R ωπ) ^ p ∂levyProbMeasure ≤
      ENNReal.ofReal (C₂ * Real.exp (-R / 2)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  obtain ⟨Csup, hCsup_pos, _, hCsup⟩ :=
    exists_holder_and_sup_moment_twoSidedWiener ⟨hp_pos, hp2⟩ one_pos
  have hq : p / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hα₀' : α₀ ∈ Ioo (max 1 (2 * (p / 2))) 2 := by
    have : 2 * (p / 2) = p := by ring
    rwa [this]
  let Csub : ℝ := 1 + 2 / (α₀ / (2 * (p / 2)) - 1)
  have hCsub_pos : 0 < Csub := by
    have : 0 < α₀ / (2 * (p / 2)) - 1 := by
      rw [sub_pos, one_lt_div (by linarith)]; linarith [(max_lt_iff.mp hα₀.1).2]
    positivity
  refine ⟨(2 : ℝ) ^ p * Csup * (1 + Csub) * (2 * (T + 2)), by positivity, fun R hR α hα ↦ ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR1
  let Afun (s : ℝ) (ωπ : LevySampleSpace) : ℝ≥0∞ :=
    ENNReal.ofReal (sSup ((fun v ↦ |ωπ.1 v|) '' Icc (-max (T - s) 0) (max (T - s) 0)))
  let Bfun (s : ℝ) (ωπ : LevySampleSpace) : ℝ≥0∞ :=
    ENNReal.ofReal (sSup ((fun v ↦ |ωπ.1 v|) ''
      Icc (-max (-coupledSubordinator α (s - T) ωπ.2) 0)
        (max (-coupledSubordinator α (s - T) ωπ.2) 0)))
  have hA_meas : Measurable (fun q : ℝ × LevySampleSpace ↦ Afun q.1 q.2) :=
    measurable_ouTailU_fst T
  have hB_meas : Measurable (fun q : ℝ × LevySampleSpace ↦ Bfun q.1 q.2) :=
    measurable_ouTailU_snd α T
  have hU_meas : Measurable (fun q : ℝ × LevySampleSpace ↦ ouTailU α T q.1 q.2) :=
    measurable_ouTailU α T
  have hprod_meas : Measurable (fun q : LevySampleSpace × ℝ ↦
      ENNReal.ofReal (Real.exp q.2) * (ouTailU α T q.2 q.1) ^ p) :=
    ((Real.continuous_exp.measurable.comp measurable_snd).ennreal_ofReal).mul
      ((hU_meas.comp measurable_swap).pow_const p)
  have hinner_s (s : ℝ) (hs : s ∈ Iic (-R)) :
      ∫⁻ ωπ, (ouTailU α T s ωπ) ^ p ∂levyProbMeasure ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * Csup * (1 + Csub) * (T - s)) := by
    have hTs_ge1 : 1 ≤ T - s := by linarith [hs.out]
    have hTs_pos : 0 < T - s := lt_of_lt_of_le one_pos hTs_ge1
    have hA_int : ∫⁻ ωπ, (Afun s ωπ) ^ p ∂levyProbMeasure ≤ ENNReal.ofReal (Csup * (T - s)) := by
      have hma : Measurable (fun ωπ : LevySampleSpace ↦ (Afun s ωπ) ^ p) :=
        (hA_meas.comp ((measurable_const (a := s)).prodMk measurable_id)).pow_const p
      rw [levyProbMeasure_def]
      rw [lintegral_prod (fun ωπ : C(ℝ, ℝ) × Measure (ℝ × ℝ) ↦ (Afun s ωπ) ^ p) hma.aemeasurable]
      have hconst (ω : C(ℝ, ℝ)) : ∫⁻ π, (Afun s (ω, π)) ^ p ∂prmMeasure =
          ENNReal.ofReal ((sSup ((fun v ↦ |ω v|) '' Icc (-(T - s)) (T - s))) ^ p) := by
        have hnn : 0 ≤ sSup ((fun v ↦ |ω v|) '' Icc (-(T - s)) (T - s)) :=
          le_trans (abs_nonneg _)
            (le_csSup (bddAbove_abs_image_of_continuous ω.continuous)
              ⟨0, ⟨by linarith, hTs_pos.le⟩, rfl⟩)
        simp only [Afun, max_eq_left hTs_pos.le, lintegral_const, measure_univ, mul_one,
          ENNReal.ofReal_rpow_of_nonneg hnn hp_pos.le]
      simp_rw [hconst]
      have hsup := hCsup (T - s) hTs_pos.le
      rw [← ofReal_integral_eq_lintegral_ofReal hsup.1 (.of_forall fun ω ↦ Real.rpow_nonneg
        (le_trans (abs_nonneg _) (le_csSup (bddAbove_abs_image_of_continuous ω.continuous)
          ⟨0, ⟨by linarith, hTs_pos.le⟩, rfl⟩)) p)]
      refine ENNReal.ofReal_le_ofReal (hsup.2.trans (mul_le_mul_of_nonneg_left ?_ hCsup_pos.le))
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hTs_ge1 (by linarith : p / 2 ≤ 1)
    have hB_int : ∫⁻ ωπ, (Bfun s ωπ) ^ p ∂levyProbMeasure ≤
        ENNReal.ofReal (Csup * Csub * (T - s)) := by
      have hmb : Measurable (fun ωπ : LevySampleSpace ↦ (Bfun s ωπ) ^ p) :=
        (hB_meas.comp ((measurable_const (a := s)).prodMk measurable_id)).pow_const p
      rw [levyProbMeasure_def]
      rw [lintegral_prod_symm
        (fun ωπ : C(ℝ, ℝ) × Measure (ℝ × ℝ) ↦ (Bfun s ωπ) ^ p) hmb.aemeasurable]
      have hinner_π (π : Measure (ℝ × ℝ)) :
          ∫⁻ ω, (Bfun s (ω, π)) ^ p ∂twoSidedWienerMeasure ≤
            ENNReal.ofReal Csup *
              ENNReal.ofReal ((-coupledSubordinator α (-(T - s)) π) ^ (p / 2)) := by
        have hsT : s - T = -(T - s) := by ring
        have hr_nn : 0 ≤ -coupledSubordinator α (-(T - s)) π := by
          have : coupledSubordinator α (-(T - s)) π ≤ 0 := by
            simpa only [coupledSubordinator_zero] using
              monotone_coupledSubordinator α π (by linarith : -(T - s) ≤ 0)
          linarith
        have heq : (fun ω : C(ℝ, ℝ) ↦ (Bfun s (ω, π)) ^ p) =
            fun ω ↦ ENNReal.ofReal ((sSup ((fun v ↦ |ω v|) ''
              Icc (-(-coupledSubordinator α (-(T - s)) π))
                (-coupledSubordinator α (-(T - s)) π))) ^ p) := by
          ext ω
          have hnn : 0 ≤ sSup ((fun v ↦ |ω v|) ''
              Icc (-(-coupledSubordinator α (-(T - s)) π))
                (-coupledSubordinator α (-(T - s)) π)) :=
            le_trans (abs_nonneg _) (le_csSup (bddAbove_abs_image_of_continuous ω.continuous)
              ⟨0, ⟨by linarith, hr_nn⟩, rfl⟩)
          simp only [Bfun, hsT, max_eq_left hr_nn, ENNReal.ofReal_rpow_of_nonneg hnn hp_pos.le]
        rw [heq]
        have hsup := hCsup (-coupledSubordinator α (-(T - s)) π) hr_nn
        rw [← ofReal_integral_eq_lintegral_ofReal hsup.1 (.of_forall fun ω ↦ Real.rpow_nonneg
          (le_trans (abs_nonneg _) (le_csSup (bddAbove_abs_image_of_continuous ω.continuous)
            ⟨0, ⟨by linarith, hr_nn⟩, rfl⟩)) p), ← ENNReal.ofReal_mul hCsup_pos.le]
        exact ENNReal.ofReal_le_ofReal hsup.2
      calc ∫⁻ π, ∫⁻ ω, (Bfun s (ω, π)) ^ p ∂twoSidedWienerMeasure ∂prmMeasure
          ≤ ∫⁻ π, ENNReal.ofReal Csup *
              ENNReal.ofReal ((-coupledSubordinator α (-(T - s)) π) ^ (p / 2)) ∂prmMeasure :=
            lintegral_mono hinner_π
        _ = ENNReal.ofReal Csup *
              ∫⁻ π, ENNReal.ofReal ((-coupledSubordinator α (-(T - s)) π) ^ (p / 2)) ∂prmMeasure :=
            lintegral_const_mul _ (((measurable_uncurry_coupledSubordinator.comp
              ((measurable_const (a := (α, -(T - s)))).prodMk measurable_id)).neg.pow_const
                (p / 2)).ennreal_ofReal)
        _ ≤ ENNReal.ofReal Csup * ENNReal.ofReal (Csub * (T - s)) :=
            mul_le_mul_right (lintegral_neg_coupledSubordinator_rpow_le hq hα₀' hα hTs_ge1) _
        _ = ENNReal.ofReal (Csup * Csub * (T - s)) := by
            rw [← ENNReal.ofReal_mul hCsup_pos.le, mul_assoc]
    have hma : Measurable (fun ωπ : LevySampleSpace ↦ (Afun s ωπ) ^ p) :=
      (hA_meas.comp ((measurable_const (a := s)).prodMk measurable_id)).pow_const p
    have hmb : Measurable (fun ωπ : LevySampleSpace ↦ (Bfun s ωπ) ^ p) :=
      (hB_meas.comp ((measurable_const (a := s)).prodMk measurable_id)).pow_const p
    have hsum_m : Measurable (fun ωπ : LevySampleSpace ↦ (Afun s ωπ) ^ p + (Bfun s ωπ) ^ p) :=
      hma.add hmb
    calc ∫⁻ ωπ, (ouTailU α T s ωπ) ^ p ∂levyProbMeasure
        ≤ ∫⁻ ωπ, ENNReal.ofReal ((2 : ℝ) ^ p) * ((Afun s ωπ) ^ p + (Bfun s ωπ) ^ p)
            ∂levyProbMeasure :=
          lintegral_mono fun ωπ ↦ ennreal_add_rpow_le (Afun s ωπ) (Bfun s ωπ) hp_pos.le
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
            (∫⁻ ωπ, (Afun s ωπ) ^ p ∂levyProbMeasure +
              ∫⁻ ωπ, (Bfun s ωπ) ^ p ∂levyProbMeasure) := by
          rw [lintegral_const_mul _ hsum_m, lintegral_add_left hma]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            (ENNReal.ofReal (Csup * (T - s)) + ENNReal.ofReal (Csup * Csub * (T - s))) :=
          mul_le_mul_right (add_le_add hA_int hB_int) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ p * Csup * (1 + Csub) * (T - s)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hexp_half := integral_exp_mul_Iic (R := R) (a := (1 : ℝ) / 2) (by norm_num)
  have hK_nn : 0 ≤ (2 : ℝ) ^ p * Csup * (1 + Csub) := by positivity
  calc ∫⁻ ωπ, (ouTailBound α T R ωπ) ^ p ∂levyProbMeasure
      ≤ ∫⁻ ωπ, (∫⁻ s in Iic (-R), ENNReal.ofReal (Real.exp s) * (ouTailU α T s ωπ) ^ p)
          ∂levyProbMeasure :=
        lintegral_mono fun ωπ ↦ lintegral_exp_mul_rpow_le_Iic hp1 hR_pos.le
          (hU_meas.comp (measurable_id.prodMk (measurable_const (a := ωπ)))).aemeasurable
    _ = ∫⁻ s in Iic (-R), (∫⁻ ωπ, ENNReal.ofReal (Real.exp s) * (ouTailU α T s ωπ) ^ p
          ∂levyProbMeasure) :=
        lintegral_lintegral_swap (μ := levyProbMeasure) (ν := volume.restrict (Iic (-R)))
          hprod_meas.aemeasurable
    _ = ∫⁻ s in Iic (-R), ENNReal.ofReal (Real.exp s) *
          ∫⁻ ωπ, (ouTailU α T s ωπ) ^ p ∂levyProbMeasure :=
        setLIntegral_congr_fun measurableSet_Iic fun s _ ↦
          lintegral_const_mul _
            ((hU_meas.comp ((measurable_const (a := s)).prodMk measurable_id)).pow_const p)
    _ ≤ ∫⁻ s in Iic (-R), ENNReal.ofReal (Real.exp s) *
          ENNReal.ofReal ((2 : ℝ) ^ p * Csup * (1 + Csub) * (T - s)) :=
        setLIntegral_mono' measurableSet_Iic fun s hs ↦ mul_le_mul_right (hinner_s s hs) _
    _ ≤ ∫⁻ s in Iic (-R), ENNReal.ofReal ((2 : ℝ) ^ p * Csup * (1 + Csub) * (T + 2)) *
          ENNReal.ofReal (Real.exp ((1 : ℝ) / 2 * s)) := by
        refine setLIntegral_mono' measurableSet_Iic fun s (hs : s ≤ -R) ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos s).le,
          ← ENNReal.ofReal_mul (mul_nonneg hK_nn (by positivity))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : -s ≤ 2 * Real.exp (-s / 2) := by linarith [Real.add_one_le_exp (-s / 2)]
        have h2 : (1 : ℝ) ≤ Real.exp (-s / 2) := Real.one_le_exp (by linarith)
        have h3 : Real.exp s * (T - s) ≤ (T + 2) * Real.exp ((1 : ℝ) / 2 * s) := by
          calc Real.exp s * (T - s)
              ≤ Real.exp s * (T * Real.exp (-s / 2) + 2 * Real.exp (-s / 2)) :=
                mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos s).le
            _ = (T + 2) * (Real.exp s * Real.exp (-s / 2)) := by ring
            _ = (T + 2) * Real.exp ((1 : ℝ) / 2 * s) := by rw [← Real.exp_add]; congr 2; ring
        calc Real.exp s * ((2 : ℝ) ^ p * Csup * (1 + Csub) * (T - s))
            = (2 : ℝ) ^ p * Csup * (1 + Csub) * (Real.exp s * (T - s)) := by ring
          _ ≤ (2 : ℝ) ^ p * Csup * (1 + Csub) * ((T + 2) * Real.exp ((1 : ℝ) / 2 * s)) :=
              mul_le_mul_of_nonneg_left h3 hK_nn
          _ = (2 : ℝ) ^ p * Csup * (1 + Csub) * (T + 2) * Real.exp ((1 : ℝ) / 2 * s) := by ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * Csup * (1 + Csub) * (T + 2)) *
          ∫⁻ s in Iic (-R), ENNReal.ofReal (Real.exp ((1 : ℝ) / 2 * s)) :=
        lintegral_const_mul _ ((Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id)).ennreal_ofReal)
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * Csup * (1 + Csub) * (2 * (T + 2)) * Real.exp (-R / 2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hexp_half.1
          (ae_restrict_of_forall_mem measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le),
          hexp_half.2, ← ENNReal.ofReal_mul (mul_nonneg hK_nn (by positivity))]
        congr 1; ring

private lemma lintegral_ouDiffSup_rpow_le {p T α₀ : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2) (hT : 0 < T) (hα₀ : α₀ ∈ Ioo (max 1 p) 2) :
    ∃ C₂ > 0, ∀ R : ℝ, max 1 T ≤ R → ∃ C₁ > 0, ∀ α ∈ Ico α₀ 2,
      ∫⁻ ωπ, ENNReal.ofReal (ouDiffSup α T ωπ ^ p) ∂levyProbMeasure ≤
      ENNReal.ofReal (C₁ * (∫ π, subDiffSup α (T + R) π ^ (p / 8) ∂prmMeasure +
        ∫ π, subDiffSup α (T + R) π ^ (p / 2) ∂prmMeasure) +
        C₂ * Real.exp (-R / 2)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  obtain ⟨Ct, hCt_pos, hTail_all⟩ := lintegral_tail_rpow_le hp1 hp2 hT hα₀
  refine ⟨(4 : ℝ) ^ p * Ct, by positivity, fun R hR ↦ ?_⟩
  let M : ℝ := T + R
  have hM_pos : 0 < M := by linarith [le_trans (le_max_left _ _) hR]
  obtain ⟨Cw, hCw_pos, hCw_hold, _⟩ :=
    exists_holder_and_sup_moment_twoSidedWiener ⟨hp_pos, hp2⟩ hM_pos
  refine ⟨(4 : ℝ) ^ p * Cw, by positivity, fun α hα ↦ ?_⟩
  have hα1 : 1 < α := lt_of_lt_of_le (max_lt_iff.mp hα₀.1).1 hα.1
  have hNear_nn (ωπ : LevySampleSpace) : 0 ≤ ouNearSup α M ωπ :=
    ouNearSup_nonneg α hM_pos.le ωπ
  have hNear_meas :
      Measurable (fun ωπ : LevySampleSpace ↦ ENNReal.ofReal (ouNearSup α M ωπ ^ p)) := by
    have heq : (fun ωπ : LevySampleSpace ↦ ENNReal.ofReal (ouNearSup α M ωπ ^ p)) =
        fun ωπ ↦ (ENNReal.ofReal (ouNearSup α M ωπ)) ^ p := by
      ext ωπ; exact (ENNReal.ofReal_rpow_of_nonneg (hNear_nn ωπ) hp_pos.le).symm
    rw [heq]
    exact (measurable_ouNearSup α hM_pos).pow_const p
  have hTail_meas : Measurable (fun ωπ : LevySampleSpace ↦ (ouTailBound α T R ωπ) ^ p) :=
    (measurable_ouTailBound α T R).pow_const p
  have hNear_bound : ∫⁻ ωπ, ENNReal.ofReal (ouNearSup α M ωπ ^ p) ∂levyProbMeasure ≤
      ENNReal.ofReal (Cw * (∫ π, subDiffSup α M π ^ (p / 8) ∂prmMeasure +
        ∫ π, subDiffSup α M π ^ (p / 2) ∂prmMeasure)) := by
    rw [levyProbMeasure_def]
    rw [lintegral_prod_symm
      (fun ωπ : C(ℝ, ℝ) × Measure (ℝ × ℝ) ↦ ENNReal.ofReal (ouNearSup α M ωπ ^ p))
      hNear_meas.aemeasurable]
    have hinner (π : Measure (ℝ × ℝ)) :
        ∫⁻ ω, ENNReal.ofReal (ouNearSup α M (ω, π) ^ p) ∂twoSidedWienerMeasure ≤
        ENNReal.ofReal (Cw * (subDiffSup α M π ^ (p / 8) + subDiffSup α M π ^ (p / 2))) := by
      have hhold := hCw_hold (fun u ↦ coupledSubordinator α u π)
        (monotone_coupledSubordinator α π) (coupledSubordinator_zero α π)
      have heq : (fun ω : C(ℝ, ℝ) ↦ ENNReal.ofReal (ouNearSup α M (ω, π) ^ p)) =
          fun ω ↦ ENNReal.ofReal ((sSup ((fun t ↦
            |ω (coupledSubordinator α t π) - ω t|) '' Icc (-M) M)) ^ p) := by
        ext ω; simp only [ouNearSup, subordinatedBrownian_def, brownianCoord_def]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hhold.1
        (.of_forall fun ω ↦ Real.rpow_nonneg (by
          simpa [ouNearSup, subordinatedBrownian_def, brownianCoord_def] using
            hNear_nn (ω, π)) p)]
      simpa only [subDiffSup] using ENNReal.ofReal_le_ofReal hhold.2
    have hα_m8 : α ∈ Ioo (max 1 (2 * (p / 8))) 2 :=
      ⟨max_lt hα1 (by linarith [(max_lt_iff.mp hα₀.1).2, hα.1, hp1]), hα.2⟩
    have hα_m2 : α ∈ Ioo (max 1 (2 * (p / 2))) 2 :=
      ⟨max_lt hα1 (by linarith [(max_lt_iff.mp hα₀.1).2, hα.1]), hα.2⟩
    have hint8 : Integrable (fun π ↦ subDiffSup α M π ^ (p / 8)) prmMeasure :=
      integrable_sup_sub_coupledSubordinator_rpow hM_pos ⟨by linarith, by linarith⟩ hα_m8
    have hint2 : Integrable (fun π ↦ subDiffSup α M π ^ (p / 2)) prmMeasure :=
      integrable_sup_sub_coupledSubordinator_rpow hM_pos ⟨by linarith, by linarith⟩ hα_m2
    calc ∫⁻ π, ∫⁻ ω, ENNReal.ofReal (ouNearSup α M (ω, π) ^ p) ∂twoSidedWienerMeasure ∂prmMeasure
        ≤ ∫⁻ π, ENNReal.ofReal (Cw * (subDiffSup α M π ^ (p / 8) +
            subDiffSup α M π ^ (p / 2))) ∂prmMeasure := lintegral_mono hinner
      _ = ENNReal.ofReal (∫ π, Cw * (subDiffSup α M π ^ (p / 8) +
            subDiffSup α M π ^ (p / 2)) ∂prmMeasure) :=
          (ofReal_integral_eq_lintegral_ofReal ((hint8.add hint2).const_mul Cw)
            (.of_forall fun π ↦ mul_nonneg hCw_pos.le (add_nonneg
              (Real.rpow_nonneg (subDiffSup_nonneg α hM_pos π) _)
              (Real.rpow_nonneg (subDiffSup_nonneg α hM_pos π) _)))).symm
      _ = _ := by rw [integral_const_mul, integral_add hint8 hint2]
  have hpt_ae : ∀ᵐ ωπ ∂levyProbMeasure,
      ENNReal.ofReal (ouDiffSup α T ωπ ^ p) ≤
        ENNReal.ofReal ((4 : ℝ) ^ p) *
          (ENNReal.ofReal (ouNearSup α M ωπ ^ p) + (ouTailBound α T R ωπ) ^ p) := by
    filter_upwards [ae_mem_levyTemperedSet hα1 hα.2, ae_mem_brownianTemperedSet] with ωπ hL hB
    have hsup_le := ouDiffSup_le_near_add_tail hα1 hα.2 hT (le_trans (le_max_right _ _) hR) hL hB
    have h2ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two hp_pos.le)
    have h4 : ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal ((2 : ℝ) ^ p) =
        ENNReal.ofReal ((4 : ℝ) ^ p) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have h2p : (ENNReal.ofReal (2 * ouNearSup α M ωπ)) ^ p =
        ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal (ouNearSup α M ωπ ^ p) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (hNear_nn ωπ) hp_pos.le]
    calc ENNReal.ofReal (ouDiffSup α T ωπ ^ p)
        = (ENNReal.ofReal (ouDiffSup α T ωπ)) ^ p :=
          (ENNReal.ofReal_rpow_of_nonneg (ouDiffSup_nonneg hα1 hα.2 hT hL hB) hp_pos.le).symm
      _ ≤ (ENNReal.ofReal (2 * ouNearSup α M ωπ) + ouTailBound α T R ωπ) ^ p :=
          ENNReal.rpow_le_rpow hsup_le hp_pos.le
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            ((ENNReal.ofReal (2 * ouNearSup α M ωπ)) ^ p + (ouTailBound α T R ωπ) ^ p) :=
          ennreal_add_rpow_le _ _ hp_pos.le
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            (ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal (ouNearSup α M ωπ ^ p) +
              ENNReal.ofReal ((2 : ℝ) ^ p) * (ouTailBound α T R ωπ) ^ p) := by
          rw [h2p]; exact mul_le_mul_right (add_le_add_right (le_mul_of_one_le_left' h2ge1) _) _
      _ = ENNReal.ofReal ((4 : ℝ) ^ p) *
            (ENNReal.ofReal (ouNearSup α M ωπ ^ p) + (ouTailBound α T R ωπ) ^ p) := by
          rw [← mul_add, ← mul_assoc, h4]
  have hsum_m : Measurable (fun ωπ : LevySampleSpace ↦
      ENNReal.ofReal (ouNearSup α M ωπ ^ p) + (ouTailBound α T R ωπ) ^ p) :=
    hNear_meas.add hTail_meas
  calc ∫⁻ ωπ, ENNReal.ofReal (ouDiffSup α T ωπ ^ p) ∂levyProbMeasure
      ≤ ∫⁻ ωπ, ENNReal.ofReal ((4 : ℝ) ^ p) *
            (ENNReal.ofReal (ouNearSup α M ωπ ^ p) + (ouTailBound α T R ωπ) ^ p)
          ∂levyProbMeasure := lintegral_mono_ae hpt_ae
    _ = ENNReal.ofReal ((4 : ℝ) ^ p) *
          (∫⁻ ωπ, ENNReal.ofReal (ouNearSup α M ωπ ^ p) ∂levyProbMeasure +
            ∫⁻ ωπ, (ouTailBound α T R ωπ) ^ p ∂levyProbMeasure) := by
        rw [lintegral_const_mul _ hsum_m, lintegral_add_left hNear_meas]
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ p) *
          (ENNReal.ofReal (Cw * (∫ π, subDiffSup α M π ^ (p / 8) ∂prmMeasure +
            ∫ π, subDiffSup α M π ^ (p / 2) ∂prmMeasure)) +
          ENNReal.ofReal (Ct * Real.exp (-R / 2))) :=
        mul_le_mul_right (add_le_add hNear_bound (hTail_all R hR α hα)) _
    _ = ENNReal.ofReal ((4 : ℝ) ^ p * Cw * (∫ π, subDiffSup α M π ^ (p / 8) ∂prmMeasure +
          ∫ π, subDiffSup α M π ^ (p / 2) ∂prmMeasure) +
          (4 : ℝ) ^ p * Ct * Real.exp (-R / 2)) := by
        have hI_nn : 0 ≤ ∫ π, subDiffSup α M π ^ (p / 8) ∂prmMeasure +
            ∫ π, subDiffSup α M π ^ (p / 2) ∂prmMeasure :=
          add_nonneg (integral_nonneg fun π ↦ Real.rpow_nonneg (subDiffSup_nonneg α hM_pos π) _)
            (integral_nonneg fun π ↦ Real.rpow_nonneg (subDiffSup_nonneg α hM_pos π) _)
        rw [← ENNReal.ofReal_add (mul_nonneg hCw_pos.le hI_nn) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Integrability of $\sup_{t \in [-T, T]} |z_t^\alpha - z_t|^p$ under `levyProbMeasure` for all
$p \in (0, 2)$, $T > 0$, and $\alpha \in (\max(1, p), 2)$. -/
theorem integrable_sup_ouLevy_sub_ouBrownian_rpow {p T α : ℝ} (hp : p ∈ Ioo (0 : ℝ) 2)
    (hT : 0 < T) (hα : α ∈ Ioo (max 1 p) 2) :
    Integrable (fun ωπ ↦ (sSup ((fun t ↦
      |ouLevy α (levyShift α t ωπ) - ouBrownian (brownianShift t ωπ)|) '' Icc (-T) T)) ^ p)
      levyProbMeasure := by
  change Integrable (fun ωπ ↦ ouDiffSup α T ωπ ^ p) levyProbMeasure
  have hα1 : 1 < α := (max_lt_iff.mp hα.1).1
  have hge1 (q : ℝ) (hq1 : 1 ≤ q) (hq2 : q < 2) (hαq : α ∈ Ioo (max 1 q) 2) :
      Integrable (fun ωπ ↦ ouDiffSup α T ωπ ^ q) levyProbMeasure := by
    obtain ⟨C₂, _, hC₂⟩ := lintegral_ouDiffSup_rpow_le hq1 hq2 hT hαq
    obtain ⟨C₁, _, hbd⟩ := hC₂ (max 1 T) le_rfl
    refine ⟨((aemeasurable_ouDiffSup hα1 hα.2 hT).pow_const q).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae ((ae_ouDiffSup_nonneg hα1 hα.2 hT).mono fun _ h ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg h q))]
    exact lt_of_le_of_lt (hbd α ⟨le_rfl, hα.2⟩) ENNReal.ofReal_lt_top
  by_cases hp1 : 1 ≤ p
  · exact hge1 p hp1 hp.2 hα
  · push Not at hp1
    refine ((integrable_const (1 : ℝ)).add
        (hge1 1 le_rfl (by norm_num) ⟨by simp [hα1], hα.2⟩)).mono'
      ((aemeasurable_ouDiffSup hα1 hα.2 hT).pow_const p).aestronglyMeasurable ?_
    filter_upwards [ae_ouDiffSup_nonneg hα1 hα.2 hT] with ωπ hnn
    change ‖ouDiffSup α T ωπ ^ p‖ ≤ 1 + ouDiffSup α T ωπ ^ (1 : ℝ)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn p), Real.rpow_one]
    rcases le_or_gt (ouDiffSup α T ωπ) 1 with hle | hgt
    · linarith [Real.rpow_le_one hnn hle hp.1.le]
    · have h1 := Real.rpow_le_rpow_of_exponent_le hgt.le hp1.le
      rw [Real.rpow_one] at h1; linarith

/-- Lemma 3.2 (`\label{lem:3-2.2}`): for every $p \in (0, 2)$ and $T > 0$,
$\lim_{\alpha \to 2^-} \mathbb{E}\bigl[\sup_{t \in [-T, T]} |z(\theta_t^\alpha \omega_{\ell^\alpha})
- z(\theta_t \omega)|^p\bigr] = 0$. -/
theorem tendsto_integral_sup_ouLevy_sub_ouBrownian_rpow {p T : ℝ} (hp : p ∈ Ioo (0 : ℝ) 2)
    (hT : 0 < T) :
    Tendsto (fun α ↦ ∫ ωπ, (sSup ((fun t ↦
      |ouLevy α (levyShift α t ωπ) - ouBrownian (brownianShift t ωπ)|) '' Icc (-T) T)) ^ p
        ∂levyProbMeasure) (𝓝[<] 2) (𝓝 0) := by
  change Tendsto (fun α ↦ ∫ ωπ, ouDiffSup α T ωπ ^ p ∂levyProbMeasure) (𝓝[<] 2) (𝓝 0)
  have hge1 (q : ℝ) (hq1 : 1 ≤ q) (hq2 : q < 2) :
      Tendsto (fun α ↦ ∫ ωπ, ouDiffSup α T ωπ ^ q ∂levyProbMeasure) (𝓝[<] 2) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let α₀ : ℝ := (q + 2) / 2
    have hα₀ : α₀ ∈ Ioo (max 1 q) 2 := ⟨max_lt (by dsimp only [α₀]; linarith)
      (by dsimp only [α₀]; linarith), by dsimp only [α₀]; linarith⟩
    obtain ⟨C₂, hC₂_pos, hbd_R⟩ := lintegral_ouDiffSup_rpow_le hq1 hq2 hT hα₀
    have htail_lim : Tendsto (fun R : ℝ ↦ C₂ * Real.exp (-R / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 / 2 : ℝ) < 0) tendsto_id)
      have h2 : Tendsto (fun R : ℝ ↦ C₂ * Real.exp ((-1 / 2 : ℝ) * R)) atTop (𝓝 0) := by
        simpa only [mul_zero] using h1.const_mul C₂
      exact h2.congr fun R ↦ by congr 2; ring
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htail_lim (ε / 2) (half_pos hε))
    let R : ℝ := max (max 1 T) R₀
    have hR_tail : C₂ * Real.exp (-R / 2) < ε / 2 := by
      have h := hR₀ R (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h; exact h
    obtain ⟨C₁, hC₁_pos, hbd_α⟩ := hbd_R R (le_max_left _ _)
    have hM_pos : 0 < T + R := by linarith [le_trans (le_max_left 1 T) (le_max_left _ R₀)]
    have hlim_sum : Tendsto (fun α ↦ C₁ * (∫ π, subDiffSup α (T + R) π ^ (q / 8) ∂prmMeasure +
        ∫ π, subDiffSup α (T + R) π ^ (q / 2) ∂prmMeasure)) (𝓝[<] 2) (𝓝 0) := by
      simpa [subDiffSup] using ((tendsto_integral_sup_sub_coupledSubordinator_rpow hM_pos
        (q := q / 8) ⟨by linarith, by linarith⟩).add
        (tendsto_integral_sup_sub_coupledSubordinator_rpow hM_pos
          (q := q / 2) ⟨by linarith, by linarith⟩)).const_mul C₁
    filter_upwards [Ico_mem_nhdsLT hα₀.2,
      Metric.tendsto_nhds.mp hlim_sum (ε / 2) (half_pos hε)] with α hα hsmall
    have hα1 : 1 < α := lt_of_lt_of_le (max_lt_iff.mp hα₀.1).1 hα.1
    have hint : Integrable (fun ωπ ↦ ouDiffSup α T ωπ ^ q) levyProbMeasure :=
      integrable_sup_ouLevy_sub_ouBrownian_rpow ⟨by linarith, hq2⟩ hT
        ⟨lt_of_lt_of_le hα₀.1 hα.1, hα.2⟩
    have hnn_ae := (ae_ouDiffSup_nonneg hα1 hα.2 hT).mono fun _ h ↦ Real.rpow_nonneg h q
    have hle := hbd_α α hα
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn_ae] at hle
    have hR_nn : 0 ≤ C₁ * (∫ π, subDiffSup α (T + R) π ^ (q / 8) ∂prmMeasure +
        ∫ π, subDiffSup α (T + R) π ^ (q / 2) ∂prmMeasure) + C₂ * Real.exp (-R / 2) :=
      add_nonneg (mul_nonneg hC₁_pos.le (add_nonneg
        (integral_nonneg fun π ↦ Real.rpow_nonneg (subDiffSup_nonneg α hM_pos π) _)
        (integral_nonneg fun π ↦ Real.rpow_nonneg (subDiffSup_nonneg α hM_pos π) _)))
        (by positivity)
    have hle_real := (ENNReal.ofReal_le_ofReal_iff hR_nn).mp hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg_of_ae hnn_ae)]
    rw [Real.dist_eq, sub_zero] at hsmall
    linarith [(abs_lt.mp hsmall).2]
  by_cases hp1 : 1 ≤ p
  · exact hge1 p hp1 hp.2
  · push Not at hp1
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := (ε / 4) ^ (1 / p)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos (by linarith) _
    have hηp : η ^ p = ε / 4 := by
      dsimp only [η]; rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hp.1.ne', Real.rpow_one]
    have hlim_scaled : Tendsto (fun α ↦ η ^ (p - 1) *
        ∫ ωπ, ouDiffSup α T ωπ ^ (1 : ℝ) ∂levyProbMeasure) (𝓝[<] 2) (𝓝 0) := by
      simpa using (hge1 1 le_rfl (by norm_num)).const_mul (η ^ (p - 1))
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2),
      Metric.tendsto_nhds.mp hlim_scaled (ε / 2) (half_pos hε)] with α hα hsmall
    have hintp : Integrable (fun ωπ ↦ ouDiffSup α T ωπ ^ p) levyProbMeasure :=
      integrable_sup_ouLevy_sub_ouBrownian_rpow hp hT ⟨by rw [max_eq_left hp1.le]; exact hα.1, hα.2⟩
    have hint1 : Integrable (fun ωπ ↦ ouDiffSup α T ωπ ^ (1 : ℝ)) levyProbMeasure :=
      integrable_sup_ouLevy_sub_ouBrownian_rpow (p := 1) ⟨zero_lt_one, by norm_num⟩ hT
        ⟨by simp [hα.1], hα.2⟩
    have hnn_ae := ae_ouDiffSup_nonneg hα.1 hα.2 hT
    have hpt_le : ∀ᵐ ωπ ∂levyProbMeasure,
        ouDiffSup α T ωπ ^ p ≤ η ^ p + η ^ (p - 1) * ouDiffSup α T ωπ ^ (1 : ℝ) := by
      filter_upwards [hnn_ae] with ωπ hnn
      rw [Real.rpow_one]
      rcases le_or_gt (ouDiffSup α T ωπ) η with hle | hgt
      · linarith [Real.rpow_le_rpow hnn hle hp.1.le,
          mul_nonneg (Real.rpow_nonneg hη_pos.le (p - 1)) hnn]
      · have hx_pos : 0 < ouDiffSup α T ωπ := lt_trans hη_pos hgt
        have h1 := Real.rpow_le_rpow_of_nonpos hη_pos hgt.le (by linarith : p - 1 ≤ 0)
        have h2 : ouDiffSup α T ωπ ^ p = ouDiffSup α T ωπ ^ (p - 1) * ouDiffSup α T ωπ := by
          rw [← Real.rpow_add_one hx_pos.ne']; ring_nf
        have h3 := mul_le_mul_of_nonneg_right h1 hx_pos.le
        linarith [Real.rpow_nonneg hη_pos.le p]
    have hint_le : ∫ ωπ, ouDiffSup α T ωπ ^ p ∂levyProbMeasure ≤
        η ^ p + η ^ (p - 1) * ∫ ωπ, ouDiffSup α T ωπ ^ (1 : ℝ) ∂levyProbMeasure := by
      calc ∫ ωπ, ouDiffSup α T ωπ ^ p ∂levyProbMeasure
          ≤ ∫ ωπ, (η ^ p + η ^ (p - 1) * ouDiffSup α T ωπ ^ (1 : ℝ)) ∂levyProbMeasure :=
            integral_mono_ae hintp ((integrable_const _).add (hint1.const_mul _)) hpt_le
        _ = η ^ p + η ^ (p - 1) * ∫ ωπ, ouDiffSup α T ωπ ^ (1 : ℝ) ∂levyProbMeasure := by
            rw [integral_add (integrable_const _) (hint1.const_mul _), integral_const,
              probReal_univ, one_smul, integral_const_mul]
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg_of_ae (hnn_ae.mono fun _ h ↦ Real.rpow_nonneg h p))]
    rw [Real.dist_eq, sub_zero] at hsmall
    linarith [hηp, (abs_lt.mp hsmall).2]

/-- Convergence in probability (tail probability form) of the uniform OU discrepancy on $[-T, T]$
as $\alpha \to 2^-$. -/
theorem tendsto_prob_sup_ouLevy_sub_ouBrownian_ge {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    Tendsto (fun α ↦ levyProbMeasure {ωπ | ε ≤ sSup ((fun t ↦
      |ouLevy α (levyShift α t ωπ) - ouBrownian (brownianShift t ωπ)|) '' Icc (-T) T)})
      (𝓝[<] 2) (𝓝 0) := by
  change Tendsto (fun α ↦ levyProbMeasure {ωπ | ε ≤ ouDiffSup α T ωπ}) (𝓝[<] 2) (𝓝 0)
  have hlim1 : Tendsto (fun α ↦ ENNReal.ofReal
      ((∫ ωπ, ouDiffSup α T ωπ ^ (1 : ℝ) ∂levyProbMeasure) / ε)) (𝓝[<] 2) (𝓝 0) := by
    have h0 : Tendsto (fun α ↦ (∫ ωπ, ouDiffSup α T ωπ ^ (1 : ℝ) ∂levyProbMeasure) / ε)
        (𝓝[<] 2) (𝓝 0) := by
      have h1 := (tendsto_integral_sup_ouLevy_sub_ouBrownian_rpow (p := 1)
        ⟨zero_lt_one, by norm_num⟩ hT).div_const ε
      simpa only [zero_div, ← ouDiffSup_def] using h1
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rw [ENNReal.ofReal_zero] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim1
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with α hα
  have hint : Integrable (fun ωπ ↦ ouDiffSup α T ωπ) levyProbMeasure := by
    have h1 := integrable_sup_ouLevy_sub_ouBrownian_rpow (p := 1) ⟨zero_lt_one, by norm_num⟩ hT
      ⟨by simp [hα.1], hα.2⟩
    simp_rw [← ouDiffSup_def, Real.rpow_one] at h1
    exact h1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_ouDiffSup_nonneg hα.1 hα.2 hT) hint ε
  have hreal : levyProbMeasure.real {ωπ | ε ≤ ouDiffSup α T ωπ} ≤
      (∫ ωπ, ouDiffSup α T ωπ ^ (1 : ℝ) ∂levyProbMeasure) / ε := by
    rw [le_div_iff₀' hε]; simpa only [Real.rpow_one] using hmarkov
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Lemma 3.2 corollary: $\sup_{t \in [-T, T]} |z_t^\alpha - z_t| \to 0$ in probability as
$\alpha \to 2^-$. -/
theorem tendstoInMeasure_sup_ouLevy_sub_ouBrownian {T : ℝ} (hT : 0 < T) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ sSup ((fun t ↦
        |ouLevy α (levyShift α t ωπ) - ouBrownian (brownianShift t ωπ)|) '' Icc (-T) T))
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_prob_sup_ouLevy_sub_ouBrownian_ge hT hε) (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with α hα
  have hsub : {ωπ | ε ≤ ‖ouDiffSup α T ωπ - 0‖} ⊆
      {ωπ | ε ≤ ouDiffSup α T ωπ} ∪ ((levyTemperedSet α)ᶜ ∪ brownianTemperedSetᶜ) := by
    intro ωπ hω
    by_cases hL : ωπ ∈ levyTemperedSet α
    · by_cases hB : ωπ ∈ brownianTemperedSet
      · left
        simpa only [mem_ofPred_eq, sub_zero,
          Real.norm_of_nonneg (ouDiffSup_nonneg hα.1 hα.2 hT hL hB)] using hω
      · exact Or.inr (Or.inr hB)
    · exact Or.inr (Or.inl hL)
  calc levyProbMeasure {ωπ | ε ≤ ‖ouDiffSup α T ωπ - 0‖}
      ≤ levyProbMeasure {ωπ | ε ≤ ouDiffSup α T ωπ} +
        (levyProbMeasure (levyTemperedSet α)ᶜ + levyProbMeasure brownianTemperedSetᶜ) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_right (measure_union_le _ _) _))
    _ = levyProbMeasure {ωπ | ε ≤ ouDiffSup α T ωπ} := by
        rw [levyProbMeasure_compl_levyTemperedSet hα.1 hα.2,
          levyProbMeasure_compl_brownianTemperedSet, add_zero, add_zero]

end Lemma32

end Papers.arxiv_2511_18461
