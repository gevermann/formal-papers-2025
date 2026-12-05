module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2512_24367.GeneralizedGaussian
import Papers.arxiv_2512_24367.LpBallExpEquiv
import Papers.arxiv_2512_24367.SchechtmanZinn
import Papers.arxiv_2512_24367.StretchedExpLDP
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Uniform.Basic

import all Papers.arxiv_2512_24367.Defs

/-!
# Large Deviation Principles for $l_p^n$-Sphere and $l_p^n$-Ball Distances ($1 \le p < 2$)

Stretched exponential tail asymptotics for unit-scale $p$-generalized Gaussian random variables
(Section 6, Lemma `LemStretchedTail`, lines 1318–1329), goodness of the rate function
`lpLessTwoRate p`, and the boundary and solid-ball large deviation principles at speed
$(n + 1)^{p / 2}$ for normalized distances on $\partial B_p^{n+1}$ and $B_p^{n+1}$ when
$1 \le p < 2$ (Theorem 1.5, `ThmLDPpless2`, lines 309–325 and 1460–1672).

## Main declarations

- `Papers.arxiv_2512_24367.tendsto_log_prob_genGaussianV2_sub_gt`,
  `Papers.arxiv_2512_24367.tendsto_log_prob_genGaussianV2_sub_sq_ge`,
  `Papers.arxiv_2512_24367.tendsto_log_prob_genGaussianV2_sq_ge`: Lemma 6.1 (`LemStretchedTail`).
- `Papers.arxiv_2512_24367.isGoodRateFunction_lpLessTwoRate`,
  `Papers.arxiv_2512_24367.hasLDP_lpSphere_dist_less_two`,
  `Papers.arxiv_2512_24367.hasLDP_lpBall_dist_less_two`: Theorem 1.5 (`ThmLDPpless2`).

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 6, Lemma `LemStretchedTail` (lines 1318–1329):
    `tendsto_log_prob_genGaussianV2_sub_gt`, `tendsto_log_prob_genGaussianV2_sub_sq_ge`,
    `tendsto_log_prob_genGaussianV2_sq_ge`.
  - Section 1.2, Theorem `ThmLDPpless2` (lines 309–325) & Section 6 (lines 1460–1672):
    `isGoodRateFunction_lpLessTwoRate`, `hasLDP_lpSphere_dist_less_two`,
    `hasLDP_lpBall_dist_less_two`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367

/-! ### 1. Stretched Exponential Tail Asymptotics (`LemStretchedTail`) -/

section StretchedTail

private lemma genGaussianV2PDF_def' (p x : ℝ) :
    genGaussianV2PDF p x = (genGaussianV2Const p)⁻¹ * Real.exp (- |x| ^ p) := rfl

private lemma genGaussianV2Measure_def' (p : ℝ) :
    genGaussianV2Measure p =
      volume.withDensity (fun x ↦ ENNReal.ofReal (genGaussianV2PDF p x)) := rfl

private lemma lpLessTwoRate_def' (p z : ℝ) : lpLessTwoRate p z = if cltMean p ≤ z then
    ENNReal.ofReal ((2 ^ (1 - p) / p) * (z ^ 2 - (cltMean p) ^ 2) ^ (p / 2)) else ∞ := rfl

private lemma measurable_genGaussianV2PDF' (p : ℝ) : Measurable (genGaussianV2PDF p) := by
  rw [show genGaussianV2PDF p = fun x ↦ (genGaussianV2Const p)⁻¹ * Real.exp (- |x| ^ p) from rfl]
  fun_prop

private lemma genGaussianV2Measure_singleton (p a : ℝ) : genGaussianV2Measure p {a} = 0 := by
  rw [genGaussianV2Measure_def', withDensity_apply _ (measurableSet_singleton a),
    Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]

private lemma genGaussianV2Measure_map_neg (p : ℝ) :
    (genGaussianV2Measure p).map (fun x : ℝ ↦ -x) = genGaussianV2Measure p := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_neg hs, genGaussianV2Measure_def',
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  have hind : ((fun x : ℝ ↦ -x) ⁻¹' s).indicator
        (fun x : ℝ ↦ ENNReal.ofReal (genGaussianV2PDF p x)) =
      fun x : ℝ ↦ s.indicator (fun y : ℝ ↦ ENNReal.ofReal (genGaussianV2PDF p y)) (-x) := by
    ext x; by_cases hx : -x ∈ s
    · simp only [Set.indicator_of_mem (show x ∈ (fun x : ℝ ↦ -x) ⁻¹' s from hx),
        Set.indicator_of_mem hx, genGaussianV2PDF_def', abs_neg]
    · simp only [Set.indicator_of_notMem (show x ∉ (fun x : ℝ ↦ -x) ⁻¹' s from hx),
        Set.indicator_of_notMem hx]
  have hm : Measurable (fun y : ℝ ↦
      s.indicator (fun z : ℝ ↦ ENNReal.ofReal (genGaussianV2PDF p z)) y) :=
    (measurable_genGaussianV2PDF' p).ennreal_ofReal.indicator hs
  rw [hind, ← lintegral_map hm measurable_neg, (Measure.measurePreserving_neg volume).map_eq]

private lemma genGaussianV2Measure_prod_sub_eq_zero {p : ℝ} (hp1 : 1 ≤ p) (c : ℝ) :
    ((genGaussianV2Measure p).prod (genGaussianV2Measure p)) {q : ℝ × ℝ | q.1 - q.2 = c} = 0 := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 - q.2 = c} :=
    measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const
  rw [Measure.prod_apply hm]
  simp_rw [fun x : ℝ ↦ show (genGaussianV2Measure p) (Prod.mk x ⁻¹' {q | q.1 - q.2 = c}) = 0 by
    rw [show Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 - q.2 = c} = {x - c} from by
      ext y; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, genGaussianV2Measure_singleton]]
  exact lintegral_zero

private lemma rpow_add_ge_add_rpow {p a b : ℝ} (hp1 : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · simp [show a = 0 by linarith, show b = 0 by linarith, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hsum : (a / (a + b)) ^ p + (b / (a + b)) ^ p ≤ 1 :=
      (add_le_add (Real.rpow_le_self_of_le_one (div_nonneg ha hab.le)
        ((div_le_one hab).mpr (by linarith)) hp1)
        (Real.rpow_le_self_of_le_one (div_nonneg hb hab.le)
        ((div_le_one hab).mpr (by linarith)) hp1)).trans_eq (by field_simp [hab.ne'])
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hab.le p)
    rwa [one_mul, add_mul, Real.div_rpow ha hab.le, Real.div_rpow hb hab.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab p).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab p).ne'] at hmul

private lemma prob_genGaussianV2_gt_lower {p : ℝ} (hp1 : 1 ≤ p) {s : ℝ} (hs : 0 < s) :
    (genGaussianV2Const p)⁻¹ * Real.exp (-(s + 1) ^ p) ≤
      (genGaussianV2Measure p).real {x | s < x} := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  let c : ℝ := (genGaussianV2Const p)⁻¹ * Real.exp (-(s + 1) ^ p)
  refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    (le_trans ?_ (measure_mono (fun _ (hx : _ ∈ Set.Ioc s (s + 1)) ↦ hx.1)))
  rw [genGaussianV2Measure_def', withDensity_apply _ measurableSet_Ioc]
  calc ENNReal.ofReal c = ENNReal.ofReal c * volume (Set.Ioc s (s + 1)) := by
        rw [Real.volume_Ioc, show s + 1 - s = 1 by ring, ENNReal.ofReal_one, mul_one]
    _ = ∫⁻ _ in Set.Ioc s (s + 1), ENNReal.ofReal c := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Set.Ioc s (s + 1), ENNReal.ofReal (genGaussianV2PDF p x) :=
        setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ENNReal.ofReal_le_ofReal (by
          rw [genGaussianV2PDF_def']; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (inv_nonneg.mpr (genGaussianV2Const_pos hp1).le)
          rw [neg_le_neg_iff, abs_of_pos (hs.trans hx.1)]
          exact Real.rpow_le_rpow (hs.trans hx.1).le hx.2 hp0.le)

private lemma prob_genGaussianV2_gt_upper {p : ℝ} (hp1 : 1 ≤ p) {s : ℝ} (hs : 0 < s) :
    (genGaussianV2Measure p).real {x | s < x} ≤ Real.exp (-s ^ p) := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  rw [Measure.real_def, genGaussianV2Measure_def',
    show {x : ℝ | s < x} = Set.Ioi s from rfl, withDensity_apply _ measurableSet_Ioi]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  have huniv : ∫⁻ y : ℝ, ENNReal.ofReal (genGaussianV2PDF p y) = 1 := by
    have h1 := measure_univ (μ := genGaussianV2Measure p)
    rwa [genGaussianV2Measure_def', withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  rw [← (measurePreserving_add_right (volume : Measure ℝ) s).setLIntegral_comp_preimage_emb
    (Homeomorph.addRight s).measurableEmbedding (fun x ↦ ENNReal.ofReal (genGaussianV2PDF p x)),
    show (fun y : ℝ ↦ y + s) ⁻¹' Set.Ioi s = Set.Ioi 0 from by ext y; simp]
  calc ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (genGaussianV2PDF p (y + s))
      ≤ ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s ^ p) * genGaussianV2PDF p y) :=
        setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ENNReal.ofReal_le_ofReal (by
          rw [genGaussianV2PDF_def', genGaussianV2PDF_def']
          calc (genGaussianV2Const p)⁻¹ * Real.exp (- |y + s| ^ p)
              = (genGaussianV2Const p)⁻¹ * Real.exp (- (y + s) ^ p) := by
                rw [abs_of_pos (add_pos hy hs)]
            _ ≤ (genGaussianV2Const p)⁻¹ * Real.exp (-(s ^ p + y ^ p)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
                  (add_comm y s ▸ rpow_add_ge_add_rpow hp1 hs.le hy.le)))
                  (inv_nonneg.mpr (genGaussianV2Const_pos hp1).le)
            _ = Real.exp (-s ^ p) * ((genGaussianV2Const p)⁻¹ * Real.exp (- |y| ^ p)) := by
                rw [abs_of_pos hy, neg_add, Real.exp_add]; ring)
    _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s ^ p) * genGaussianV2PDF p y) :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp (-s ^ p)) * ∫⁻ y : ℝ, ENNReal.ofReal (genGaussianV2PDF p y) := by
        simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact lintegral_const_mul _ (measurable_genGaussianV2PDF' p).ennreal_ofReal
    _ = ENNReal.ofReal (Real.exp (-s ^ p)) := by rw [huniv, mul_one]

private lemma tendsto_log_prob_genGaussianV2_gt {p : ℝ} (hp1 : 1 ≤ p) :
    Tendsto (fun s : ℝ ↦ s ^ (-p) * Real.log ((genGaussianV2Measure p).real {x | s < x}))
      atTop (nhds (-1)) := by
  have hp0 : 0 < p := by linarith
  have hc_pos : 0 < (genGaussianV2Const p)⁻¹ := inv_pos.mpr (genGaussianV2Const_pos hp1)
  have hlower : ∀ᶠ s in atTop, s ^ (-p) * Real.log (genGaussianV2Const p)⁻¹ - (1 + 1 / s) ^ p ≤
      s ^ (-p) * Real.log ((genGaussianV2Measure p).real {x | s < x}) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs : 0 < s := zero_lt_one.trans_le hs1
    have hlog := Real.log_le_log (mul_pos hc_pos (Real.exp_pos _))
      (prob_genGaussianV2_gt_lower hp1 hs)
    rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hs.le (-p))
    rw [mul_add, mul_neg, show s ^ (-p) * (s + 1) ^ p = (1 + 1 / s) ^ p by
      rw [Real.rpow_neg hs.le, ← Real.inv_rpow hs.le,
        ← Real.mul_rpow (inv_nonneg.mpr hs.le) (by linarith)]; congr 1; field_simp [hs.ne']] at hmul
    linarith
  have hupper : ∀ᶠ s in atTop,
      s ^ (-p) * Real.log ((genGaussianV2Measure p).real {x | s < x}) ≤ -1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs : 0 < s := zero_lt_one.trans_le hs1
    have hlog := Real.log_le_log ((mul_pos hc_pos (Real.exp_pos _)).trans_le
      (prob_genGaussianV2_gt_lower hp1 hs)) (prob_genGaussianV2_gt_upper hp1 hs)
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hs.le (-p))
    rw [show s ^ (-p) * (-s ^ p) = -1 by
      rw [mul_neg, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]] at hmul; exact hmul
  have htend_low : Tendsto (fun s : ℝ ↦ s ^ (-p) * Real.log (genGaussianV2Const p)⁻¹ -
      (1 + 1 / s) ^ p) atTop (nhds (-1)) := by
    have h1 : Tendsto (fun s : ℝ ↦ s ^ (-p) * Real.log (genGaussianV2Const p)⁻¹) atTop (nhds 0) :=
      by simpa only [zero_mul] using
        (tendsto_rpow_neg_atTop hp0).mul_const (Real.log (genGaussianV2Const p)⁻¹)
    have h2 : Tendsto (fun s : ℝ ↦ (1 + 1 / s) ^ p) atTop (nhds 1) := by
      simpa only [Real.one_rpow, add_zero, id_eq] using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id)).rpow_const (Or.inl (by norm_num))
    simpa only [zero_sub] using h1.sub h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlower hupper

private lemma genGaussianV2_prod_sub_gt_lower {p : ℝ} (hp1 : 1 ≤ p) {t : ℝ} :
    ((genGaussianV2Measure p).real {x | t / 2 < x}) ^ 2 ≤
      ((genGaussianV2Measure p).prod (genGaussianV2Measure p)).real {q | t < q.1 - q.2} := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  let A : Set ℝ := {x | t / 2 < x}; let B : Set ℝ := {y | y < -t / 2}
  have hsub : A ×ˢ B ⊆ {q : ℝ × ℝ | t < q.1 - q.2} := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
    change t < x - y; change t / 2 < x at hx; change y < -t / 2 at hy; linarith
  have hsymm : (genGaussianV2Measure p) B = (genGaussianV2Measure p) A := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' B = A := by
      ext x; simp only [mem_preimage, B, A, mem_ofPred_eq]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hmB : MeasurableSet B := measurableSet_lt measurable_id measurable_const
    conv_lhs => rw [← genGaussianV2Measure_map_neg p]
    rw [Measure.map_apply measurable_neg hmB, hpre]
  have hle : (genGaussianV2Measure p) A * (genGaussianV2Measure p) A ≤
      ((genGaussianV2Measure p).prod (genGaussianV2Measure p)) {q | t < q.1 - q.2} := by
    nth_rw 2 [← hsymm]; rw [← Measure.prod_prod A B]; exact measure_mono hsub
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hle; rwa [ENNReal.toReal_mul,
    ← sq] at hreal

private lemma genGaussianV2_prod_sub_gt_upper {p : ℝ} (hp1 : 1 ≤ p) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {t : ℝ} (ht : 0 < t) :
    ((genGaussianV2Measure p).prod (genGaussianV2Measure p)).real {q | t < q.1 - q.2} ≤
      (1 - lam) ^ (-(2 / p)) * Real.exp (-lam * 2 ^ (1 - p) * t ^ p) := by
  have hp0 : 0 < p := by linarith
  let μ := genGaussianV2Measure p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_genGaussianV2Measure hp1
  let F : ℝ × ℝ → ℝ := fun q ↦ Real.exp (lam * (|q.1| ^ p + |q.2| ^ p))
  have hint1 := integrable_exp_mul_rpow_genGaussianV2 hp1 hlam1
  have hF_eq : F = fun q : ℝ × ℝ ↦ Real.exp (lam * |q.1| ^ p) * Real.exp (lam * |q.2| ^ p) := by
    ext q; simp only [F, mul_add, Real.exp_add]
  have hint_val : ∫ q : ℝ × ℝ, F q ∂(μ.prod μ) = (1 - lam) ^ (-(2 / p)) := by
    rw [hF_eq, integral_prod_mul (f := fun x : ℝ ↦ Real.exp (lam * |x| ^ p))
        (g := fun y : ℝ ↦ Real.exp (lam * |y| ^ p)), integral_exp_mul_rpow_genGaussianV2 hp1 hlam1,
      ← Real.rpow_add (sub_pos.mpr hlam1), show -(1 / p) + -(1 / p) = -(2 / p) by ring]
  let c : ℝ := Real.exp (lam * 2 ^ (1 - p) * t ^ p)
  have hsub : {q : ℝ × ℝ | t < q.1 - q.2} ⊆ {q : ℝ × ℝ | c ≤ F q} := by
    intro q hq; change c ≤ F q; rw [Real.exp_le_exp]
    have hconv : ((|q.1| + |q.2|) / 2) ^ p ≤ (|q.1| ^ p + |q.2| ^ p) / 2 := by
      simpa only [smul_eq_mul, div_eq_inv_mul, mul_add, mul_one] using (convexOn_rpow hp1).2
        (Set.mem_Ici.mpr (abs_nonneg q.1)) (Set.mem_Ici.mpr (abs_nonneg q.2))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have htri : t / 2 ≤ (|q.1| + |q.2|) / 2 := by
      linarith [hq.le.trans (le_abs_self (q.1 - q.2)), abs_sub q.1 q.2]
    have hp_le := (Real.rpow_le_rpow (by positivity) htri hp0.le).trans hconv
    rw [Real.div_rpow ht.le two_pos.le] at hp_le
    have hmul := mul_le_mul_of_nonneg_left hp_le (by norm_num : (0 : ℝ) ≤ 2)
    rw [show 2 * (t ^ p / 2 ^ p) = 2 ^ (1 - p) * t ^ p by rw [sub_eq_add_neg,
        Real.rpow_add two_pos, Real.rpow_one, Real.rpow_neg two_pos.le, div_eq_mul_inv]; ring,
      mul_div_cancel₀ _ two_ne_zero] at hmul
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul hlam0.le
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ.prod μ) fun _ ↦ (Real.exp_pos _).le)
    (hF_eq ▸ hint1.mul_prod hint1) c
  have hmul_inv := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (measureReal_mono hsub)
    (Real.exp_pos _).le).trans (hmk.trans_eq hint_val))
    (Real.exp_pos (-(lam * 2 ^ (1 - p) * t ^ p))).le
  rw [← mul_assoc, ← Real.exp_add, show -(lam * 2 ^ (1 - p) * t ^ p) +
    lam * 2 ^ (1 - p) * t ^ p = 0 by ring, Real.exp_zero, one_mul] at hmul_inv
  simpa only [neg_mul] using hmul_inv.trans_eq (mul_comm _ _)

/-- **Lemma 6.1 (`LemStretchedTail`, part 1)**: For $1 \le p < 2$,
$\lim_{t \to \infty} t^{-p} \log \mathbb{P}(g_1 - g'_1 > t) = -2^{1 - p}$. -/
theorem tendsto_log_prob_genGaussianV2_sub_gt {p : ℝ} (hp1 : 1 ≤ p) (_hp2 : p < 2) :
    Tendsto (fun t : ℝ ↦ t ^ (-p) * Real.log
        (((genGaussianV2Measure p).prod (genGaussianV2Measure p)).real {q | t < q.1 - q.2}))
      atTop (nhds (-2 ^ (1 - p))) := by
  have hp0 : 0 < p := by linarith
  have h2pos : (0 : ℝ) < 2 ^ (1 - p) := Real.rpow_pos_of_pos two_pos _
  have h2p : (2 : ℝ) * 2 ^ (-p) = 2 ^ (1 - p) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  rw [Metric.tendsto_atTop]; intro ε hε; let μ := genGaussianV2Measure p
  have hc_pos : 0 < (genGaussianV2Const p)⁻¹ := inv_pos.mpr (genGaussianV2Const_pos hp1)
  have htend_half : Tendsto (fun t : ℝ ↦ (t / 2) ^ (-p) * Real.log (μ.real {x | t / 2 < x}))
      atTop (nhds (-1)) :=
    (tendsto_log_prob_genGaussianV2_gt hp1).comp (tendsto_id.atTop_div_const two_pos)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (htend_half.eventually
    (Metric.ball_mem_nhds (-1) (div_pos hε (mul_pos two_pos h2pos))))
  let δ : ℝ := min (1 / 2) (ε / (2 * 2 ^ (1 - p))); let lam : ℝ := 1 - δ
  have hlam0 : 0 < lam := by
    dsimp [lam, δ]; linarith [min_le_left (1 / 2 : ℝ) (ε / (2 * 2 ^ (1 - p)))]
  have hlam1 : lam < 1 := by
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (mul_pos two_pos h2pos))
    dsimp [lam]; linarith
  have htend_c : Tendsto (fun t : ℝ ↦ t ^ (-p) * Real.log ((1 - lam) ^ (-(2 / p))))
      atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_rpow_neg_atTop hp0).mul_const (Real.log ((1 - lam) ^ (-(2 / p))))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (htend_c.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max (max T₁ T₂) 1, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  have hprob_half_pos : 0 < μ.real {x | t / 2 < x} :=
    (mul_pos hc_pos (Real.exp_pos _)).trans_le (prob_genGaussianV2_gt_lower hp1 (half_pos ht_pos))
  have hprob_sub_pos : 0 < (μ.prod μ).real {q | t < q.1 - q.2} :=
    (pow_pos hprob_half_pos 2).trans_le (genGaussianV2_prod_sub_gt_lower hp1)
  have herr : 2 ^ (1 - p) * (ε / (2 * 2 ^ (1 - p))) = ε / 2 := by field_simp [h2pos.ne']
  have hlow : -2 ^ (1 - p) - ε < t ^ (-p) * Real.log ((μ.prod μ).real {q | t < q.1 - q.2}) := by
    have hlog := Real.log_le_log (pow_pos hprob_half_pos 2) (genGaussianV2_prod_sub_gt_lower hp1)
    rw [Real.log_pow] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg ht_pos.le (-p))
    have hpow_t : t ^ (-p) * ((2 : ℕ) * Real.log (μ.real {x | t / 2 < x})) =
        2 ^ (1 - p) * ((t / 2) ^ (-p) * Real.log (μ.real {x | t / 2 < x})) := by
      rw [show t ^ (-p) = 2 ^ (-p) * (t / 2) ^ (-p) by
        rw [← Real.mul_rpow two_pos.le (half_pos ht_pos).le, mul_div_cancel₀ _ two_ne_zero],
        ← h2p]; push_cast; ring
    have hball := hT₁ t ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
    rw [Real.dist_eq, abs_lt] at hball
    have hmul2 := mul_lt_mul_of_pos_left hball.1 h2pos; rw [mul_sub, mul_neg] at hmul2
    linarith [hmul, hpow_t]
  have hup : t ^ (-p) * Real.log ((μ.prod μ).real {q | t < q.1 - q.2}) < -2 ^ (1 - p) + ε := by
    have hlog := Real.log_le_log hprob_sub_pos
      (genGaussianV2_prod_sub_gt_upper hp1 hlam0 hlam1 ht_pos)
    rw [Real.log_mul (Real.rpow_pos_of_pos (sub_pos.mpr hlam1) _).ne' (Real.exp_pos _).ne',
      Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg ht_pos.le (-p))
    rw [mul_add, show t ^ (-p) * (-lam * 2 ^ (1 - p) * t ^ p) = -lam * 2 ^ (1 - p) by
      have h1 : t ^ (-p) * t ^ p = 1 := by
        rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
      calc _ = (-lam * 2 ^ (1 - p)) * (t ^ (-p) * t ^ p) := by ring
        _ = -lam * 2 ^ (1 - p) := by rw [h1, mul_one]] at hmul
    have hT₂_lt := hT₂ t ((le_max_right _ _).trans ((le_max_left _ _).trans ht))
    have hlam_gap : -lam * 2 ^ (1 - p) ≤ -2 ^ (1 - p) + ε / 2 := by
      have hmul_δ := mul_le_mul_of_nonneg_right
        (min_le_right (1 / 2) (ε / (2 * 2 ^ (1 - p)))) h2pos.le
      rw [show (ε / (2 * 2 ^ (1 - p))) * 2 ^ (1 - p) = ε / 2 by field_simp [h2pos.ne']] at hmul_δ
      have : -lam * 2 ^ (1 - p) = -2 ^ (1 - p) + δ * 2 ^ (1 - p) := by dsimp [lam]; ring
      linarith
    linarith [hmul, hT₂_lt, hlam_gap]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_stretched_sq_of_gt {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {p κ : ℝ} (hp0 : 0 < p)
    (hsym : ∀ s : ℝ, ν {ω | s < -f ω} = ν {ω | s < f ω})
    (hnull : ∀ s : ℝ, 0 < s → ν {ω | f ω = s} = 0 ∧ ν {ω | f ω = -s} = 0)
    (hpos : ∀ s : ℝ, 0 < s → 0 < ν.real {ω | s < f ω})
    (htail : Tendsto (fun s : ℝ ↦ s ^ (-p) * Real.log (ν.real {ω | s < f ω}))
      atTop (nhds (-κ))) :
    Tendsto (fun t : ℝ ↦ t ^ (-(p / 2)) * Real.log (ν.real {ω | t ≤ (f ω) ^ 2}))
      atTop (nhds (-κ)) := by
  have hsqrt :
      Tendsto (fun t : ℝ ↦ (Real.sqrt t) ^ (-p) * Real.log (ν.real {ω | Real.sqrt t < f ω}))
        atTop (nhds (-κ)) := htail.comp Real.tendsto_sqrt_atTop
  have hlog2 : Tendsto (fun t : ℝ ↦ t ^ (-(p / 2)) * Real.log 2) atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_rpow_neg_atTop (half_pos hp0)).mul_const (Real.log 2)
  have hsum := hlog2.add hsqrt; rw [zero_add] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsplit_eq : {ω : Ω | t ≤ (f ω) ^ 2} = ({ω | Real.sqrt t < f ω} ∪ {ω | Real.sqrt t < -f ω}) ∪
      ({ω | f ω = Real.sqrt t} ∪ {ω | f ω = -Real.sqrt t}) := by
    ext ω; simp only [mem_ofPred_eq, mem_union]; constructor
    · intro hω
      have hsq : Real.sqrt t ≤ |f ω| := by
        rw [← Real.sqrt_sq (abs_nonneg (f ω)), Real.sqrt_le_sqrt_iff (sq_nonneg _),
          sq_abs]; exact hω
      rcases le_abs.mp hsq with h1 | h2
      · rcases h1.eq_or_lt with h | h <;> [exact Or.inr (Or.inl h.symm); exact Or.inl (Or.inl h)]
      · rcases h2.eq_or_lt with h | h <;>
          [exact Or.inr (Or.inr (by linarith)); exact Or.inl (Or.inr h)]
    · rintro ((h1 | h2) | (h3 | h4))
      · exact (Real.sq_sqrt ht.le).symm.trans_le (pow_le_pow_left₀ hs.le h1.le 2)
      · exact (Real.sq_sqrt ht.le).symm.trans_le
          ((pow_le_pow_left₀ hs.le h2.le 2).trans_eq (neg_sq _))
      · rw [h3, Real.sq_sqrt ht.le]
      · rw [h4, neg_sq, Real.sq_sqrt ht.le]
  have hdisj : Disjoint {ω | Real.sqrt t < f ω} {ω | Real.sqrt t < -f ω} :=
    Set.disjoint_left.mpr fun ω (h1 : Real.sqrt t < f ω) (h2 : Real.sqrt t < -f ω) ↦ by linarith
  have hmeas_eq : ν.real {ω | t ≤ (f ω) ^ 2} = 2 * ν.real {ω | Real.sqrt t < f ω} := by
    have h1 : ν {ω | t ≤ (f ω) ^ 2} = ν ({ω | Real.sqrt t < f ω} ∪ {ω | Real.sqrt t < -f ω}) := by
      rw [hsplit_eq]; exact le_antisymm ((measure_union_le _ _).trans_eq
        (by rw [measure_union_null (hnull _ hs).1 (hnull _ hs).2, add_zero]))
        (measure_mono Set.subset_union_left)
    rw [Measure.real_def, h1, measure_union hdisj (measurableSet_lt measurable_const hf.neg),
      hsym (Real.sqrt t), ← two_mul, ENNReal.toReal_mul]; simp [Measure.real_def]
  have hpow : (Real.sqrt t) ^ (-p) = t ^ (-(p / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; congr 1; ring
  rw [hmeas_eq, Real.log_mul two_ne_zero (hpos _ hs).ne', hpow, mul_add]

/-- **Lemma 6.1 (`LemStretchedTail`, part 2)**: For $1 \le p < 2$,
$\lim_{t \to \infty} t^{-p/2} \log \mathbb{P}((g_1 - g'_1)^2 \ge t) = -2^{1 - p}$. -/
theorem tendsto_log_prob_genGaussianV2_sub_sq_ge {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    Tendsto
      (fun t : ℝ ↦
        t ^ (-(p / 2)) * Real.log (((genGaussianV2Measure p).prod (genGaussianV2Measure p)).real
          {q | t ≤ (q.1 - q.2) ^ 2}))
      atTop (nhds (-2 ^ (1 - p))) := by
  let μ := genGaussianV2Measure p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_genGaussianV2Measure hp1
  refine tendsto_stretched_sq_of_gt (ν := μ.prod μ) (measurable_fst.sub measurable_snd)
    (by linarith : 0 < p) ?_ ?_ ?_ (tendsto_log_prob_genGaussianV2_sub_gt hp1 hp2)
  · intro s
    have hm : MeasurableSet {q : ℝ × ℝ | s < -(q.1 - q.2)} :=
      measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).neg
    change (μ.prod μ) {q : ℝ × ℝ | s < -(q.1 - q.2)} = (μ.prod μ) {q : ℝ × ℝ | s < q.1 - q.2}
    conv_lhs => rw [← Measure.prod_swap (μ := μ) (ν := μ)]
    rw [Measure.map_apply measurable_swap hm]
    congr 1; ext q; simp only [mem_preimage, Prod.fst_swap, Prod.snd_swap, mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact fun s _ ↦ ⟨genGaussianV2Measure_prod_sub_eq_zero hp1 s,
      genGaussianV2Measure_prod_sub_eq_zero hp1 (-s)⟩
  · intro s hs
    exact (pow_pos ((mul_pos (inv_pos.mpr (genGaussianV2Const_pos hp1))
      (Real.exp_pos _)).trans_le (prob_genGaussianV2_gt_lower hp1 (half_pos hs))) 2).trans_le
      (genGaussianV2_prod_sub_gt_lower hp1)

/-- **Lemma 6.1 (`LemStretchedTail`, part 3)**: For $1 \le p < 2$,
$\lim_{t \to \infty} t^{-p/2} \log \mathbb{P}(g_1^2 \ge t) = -1$. -/
theorem tendsto_log_prob_genGaussianV2_sq_ge {p : ℝ} (hp1 : 1 ≤ p) (_hp2 : p < 2) :
    Tendsto
      (fun t : ℝ ↦
        t ^ (-(p / 2)) * Real.log ((genGaussianV2Measure p).real {x | t ≤ x ^ 2}))
      atTop (nhds (-1)) := by
  let μ := genGaussianV2Measure p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_genGaussianV2Measure hp1
  refine tendsto_stretched_sq_of_gt (ν := μ) measurable_id (by linarith : 0 < p) ?_ ?_ ?_
    (tendsto_log_prob_genGaussianV2_gt hp1)
  · intro s
    have hm : MeasurableSet {x : ℝ | s < -x} := measurableSet_lt measurable_const measurable_neg
    change (genGaussianV2Measure p) {x : ℝ | s < -x} = (genGaussianV2Measure p) {x : ℝ | s < x}
    conv_lhs => rw [← genGaussianV2Measure_map_neg p]
    rw [Measure.map_apply measurable_neg hm]; congr 1; ext x; simp
  · exact fun s _ ↦ ⟨genGaussianV2Measure_singleton p s, genGaussianV2Measure_singleton p (-s)⟩
  · exact fun s hs ↦ (mul_pos (inv_pos.mpr (genGaussianV2Const_pos hp1))
      (Real.exp_pos _)).trans_le (prob_genGaussianV2_gt_lower hp1 hs)

end StretchedTail

/-! ### 2. Rate Function Goodness and LDP for $p^{1/p}\sqrt{T_n}$ -/

section BaseLDP

private def speedStretched (p : ℝ) (n : ℕ) : ℝ≥0 := ⟨((n + 1 : ℝ) ^ (p / 2))⁻¹, by positivity⟩

private lemma tendsto_speedStretched_zero {p : ℝ} (hp0 : 0 < p) :
    Tendsto (speedStretched p) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]; exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop
    (half_pos hp0)).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma iIndepFun_lpLDPMeasure5_snd {p : ℝ} (hp1 : 1 ≤ p) {γ : Type*} [MeasurableSpace γ]
    {f : ℝ × ℝ → γ} (hf : Measurable f) :
    iIndepFun (fun k (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) ↦ f (ω.2 k)) (lpLDPMeasure5 p) := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  have : IsProbabilityMeasure unif01 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hpi := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ (genGaussianV2Measure p).prod (genGaussianV2Measure p)) (fun _ ↦ hf)
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢; intro s sets hsets
  have hpre : (⋂ k ∈ s, (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ f (ω.2 k)) ⁻¹' sets k) =
      Prod.snd ⁻¹' (⋂ k ∈ s, (fun w : ℕ → ℝ × ℝ ↦ f (w k)) ⁻¹' sets k) := by ext ω; simp
  have hmeas_inter : MeasurableSet (⋂ k ∈ s, (fun w : ℕ → ℝ × ℝ ↦ f (w k)) ⁻¹' sets k) :=
    s.measurableSet_biInter fun k hk ↦ (hf.comp (measurable_pi_apply k)) (hsets k hk)
  rw [hpre, ← Measure.map_apply measurable_snd hmeas_inter, lpLDPMeasure5_map_snd hp1, hpi s hsets]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_meas : MeasurableSet ((fun w : ℕ → ℝ × ℝ ↦ f (w k)) ⁻¹' sets k) :=
    (hf.comp (measurable_pi_apply k)) (hsets k hk)
  calc (gpV2PairSeq p) ((fun w : ℕ → ℝ × ℝ ↦ f (w k)) ⁻¹' sets k)
      = ((lpLDPMeasure5 p).map Prod.snd) ((fun w : ℕ → ℝ × ℝ ↦ f (w k)) ⁻¹' sets k) := by
        rw [lpLDPMeasure5_map_snd hp1]
    _ = (lpLDPMeasure5 p) ((fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ f (ω.2 k)) ⁻¹' sets k) :=
        Measure.map_apply measurable_snd hk_meas

private lemma identDistrib_lpLDPMeasure5_coordFn {p : ℝ} (hp1 : 1 ≤ p) {γ : Type*}
    [MeasurableSpace γ] {f : ℝ × ℝ → γ} (hf : Measurable f) (k : ℕ) :
    IdentDistrib (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ f (ω.2 k))
      (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ f (ω.2 0)) (lpLDPMeasure5 p) (lpLDPMeasure5 p) := by
  have hm (j : ℕ) : Measurable (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ f (ω.2 j)) :=
    hf.comp ((measurable_pi_apply j).comp measurable_snd)
  refine ⟨(hm k).aemeasurable, (hm 0).aemeasurable, ?_⟩
  rw [show (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ f (ω.2 k)) = f ∘ (fun ω ↦ ω.2 k) from rfl,
    show (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ f (ω.2 0)) = f ∘ (fun ω ↦ ω.2 0) from rfl,
    ← Measure.map_map hf ((measurable_pi_apply k).comp measurable_snd),
    ← Measure.map_map hf ((measurable_pi_apply 0).comp measurable_snd),
    lpLDPMeasure5_map_coordPair hp1 k, lpLDPMeasure5_map_coordPair hp1 0]

private def sampleDiffSqMean (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : ℝ :=
  (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ((ω.2 k).1 - (ω.2 k).2) ^ 2

private lemma measurable_sampleDiffSqMean (n : ℕ) : Measurable (sampleDiffSqMean n) := by
  unfold sampleDiffSqMean; refine (Finset.measurable_sum _ fun k _ ↦ ?_).const_mul _
  exact ((measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)).sub
    (measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd))).pow_const 2

private lemma integral_diffSq_genGaussianV2 {p : ℝ} (hp1 : 1 ≤ p) :
    ∫ ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ), ((ω.2 0).1 - (ω.2 0).2) ^ 2 ∂(lpLDPMeasure5 p) =
      2 * momentRatio p 2 := by
  let μ := genGaussianV2Measure p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_genGaussianV2Measure hp1
  have : IsProbabilityMeasure (lpLDPMeasure5 p) := isProbabilityMeasure_lpLDPMeasure5 hp1
  let f : ℝ × ℝ → ℝ := fun q ↦ (q.1 - q.2) ^ 2
  have hf_meas : Measurable f := (measurable_fst.sub measurable_snd).pow_const 2
  let coord0 : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ × ℝ := fun ω ↦ ω.2 0
  have hcoord0 : Measurable coord0 := (measurable_pi_apply 0).comp measurable_snd
  have himg := MeasureTheory.integral_map hcoord0.aemeasurable
    (hf_meas.aestronglyMeasurable (μ := (lpLDPMeasure5 p).map coord0))
  rw [lpLDPMeasure5_map_coordPair hp1 0] at himg
  rw [show (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ ((ω.2 0).1 - (ω.2 0).2) ^ 2) =
    fun ω ↦ f (coord0 ω) from rfl, ← himg]
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa only [sq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast] using
      integrable_abs_rpow_genGaussianV2 hp1 (by norm_num : (0 : ℝ) ≤ 2)
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := by
    have h1 := integrable_abs_rpow_genGaussianV2 hp1 (by norm_num : (0 : ℝ) ≤ 1)
    simp only [Real.rpow_one] at h1
    exact h1.mono measurable_id.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp)
  have hint1 : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2) (μ.prod μ) :=
    (hint_sq.mul_prod (integrable_const (1 : ℝ))).congr (ae_of_all _ fun q ↦ by simp)
  have hint2 : Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2) (μ.prod μ) :=
    ((integrable_const (1 : ℝ)).mul_prod hint_sq).congr (ae_of_all _ fun q ↦ by simp)
  have hi_sub := integral_sub (hint1.add hint2) ((hint_id.mul_prod hint_id).const_mul 2)
  have hi_add := integral_add hint1 hint2; simp only [Pi.add_apply] at hi_sub hi_add
  rw [integral_congr_ae (ae_of_all _ fun q : ℝ × ℝ ↦ show f q = q.1 ^ 2 + q.2 ^ 2 - 2 * (q.1 * q.2)
    from by dsimp [f]; ring), hi_sub, hi_add, integral_const_mul]
  have hm2 : ∫ x : ℝ, x ^ 2 ∂μ = momentRatio p 2 := by
    simpa only [sq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast] using
      integral_abs_rpow_genGaussianV2 hp1 (by norm_num : (0 : ℝ) ≤ 2)
  have hodd := integral_odd_mul_abs_rpow_genGaussianV2 hp1 (α := 0) le_rfl
  simp only [Real.rpow_zero, mul_one] at hodd
  rw [show ∫ q : ℝ × ℝ, q.1 ^ 2 ∂(μ.prod μ) = momentRatio p 2 from by
      rw [show (fun q : ℝ × ℝ ↦ q.1 ^ 2) = fun q ↦ q.1 ^ 2 * (1 : ℝ) by ext; ring,
        integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
        integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one, hm2],
    show ∫ q : ℝ × ℝ, q.2 ^ 2 ∂(μ.prod μ) = momentRatio p 2 from by
      rw [show (fun q : ℝ × ℝ ↦ q.2 ^ 2) = fun q ↦ (1 : ℝ) * q.2 ^ 2 by ext; ring,
        integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y ^ 2),
        integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul, hm2],
    integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y), hodd]; ring

private lemma cramer_ldp_stretched_coordFn {p κ : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (hκ : 0 < κ)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ q, 0 ≤ f q) (meanVal : ℝ)
    (hmean : ∫ ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ), f (ω.2 0) ∂(lpLDPMeasure5 p) = meanVal)
    (htail : Tendsto (fun t : ℝ ↦
      t ^ (-(p / 2)) * Real.log ((lpLDPMeasure5 p).real {ω | t ≤ f (ω.2 0)}))
      atTop (nhds (-κ))) :
    HasLDP atTop (speedStretched p) (fun n ↦ (lpLDPMeasure5 p).map
        (fun ω ↦ (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (ω.2 k)))
        (fun z : ℝ ↦ if meanVal ≤ z then ENNReal.ofReal (κ * (z - meanVal) ^ (p / 2)) else ∞) ∧
      IsGoodRateFunction (fun z : ℝ ↦ if meanVal ≤ z
        then ENNReal.ofReal (κ * (z - meanVal) ^ (p / 2)) else ∞) := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (lpLDPMeasure5 p) := isProbabilityMeasure_lpLDPMeasure5 hp1
  have hcr := cramer_ldp_stretched_exp (half_pos hp0) (by linarith : p / 2 < 1) hκ
    (fun k ↦ hf.comp ((measurable_pi_apply k).comp measurable_snd)) (fun _ ω ↦ hf0 (ω.2 _))
    (iIndepFun_lpLDPMeasure5_snd hp1 hf) (identDistrib_lpLDPMeasure5_coordFn hp1 hf) htail
  have hldp := hcr.2.1; have hgood := hcr.2.2
  change (∫ ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ), f (ω.2 0) ∂(lpLDPMeasure5 p)) = meanVal at hmean
  rw [show (∫ ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ), (f ∘ (fun w : ℕ → ℝ × ℝ ↦ w 0) ∘ Prod.snd) ω
    ∂(lpLDPMeasure5 p)) = meanVal from hmean] at hldp hgood; exact ⟨hldp, hgood⟩

private lemma ldp_T_n {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    HasLDP atTop (speedStretched p) (fun n ↦ (lpLDPMeasure5 p).map (sampleDiffSqMean n))
        (fun z : ℝ ↦ if 2 * momentRatio p 2 ≤ z
          then ENNReal.ofReal (2 ^ (1 - p) * (z - 2 * momentRatio p 2) ^ (p / 2)) else ∞) ∧
      IsGoodRateFunction (fun z : ℝ ↦ if 2 * momentRatio p 2 ≤ z
          then ENNReal.ofReal (2 ^ (1 - p) * (z - 2 * momentRatio p 2) ^ (p / 2)) else ∞) := by
  have : IsProbabilityMeasure (lpLDPMeasure5 p) := isProbabilityMeasure_lpLDPMeasure5 hp1
  let f : ℝ × ℝ → ℝ := fun q ↦ (q.1 - q.2) ^ 2
  have hf : Measurable f := (measurable_fst.sub measurable_snd).pow_const 2
  have htail : Tendsto (fun t : ℝ ↦
      t ^ (-(p / 2)) * Real.log ((lpLDPMeasure5 p).real {ω | t ≤ f (ω.2 0)}))
      atTop (nhds (-2 ^ (1 - p))) := by
    let coord0 : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ × ℝ := fun ω ↦ ω.2 0
    have hcoord0 : Measurable coord0 := (measurable_pi_apply 0).comp measurable_snd
    have heq (t : ℝ) : (lpLDPMeasure5 p).real {ω | t ≤ f (ω.2 0)} =
        ((genGaussianV2Measure p).prod (genGaussianV2Measure p)).real
          {q | t ≤ (q.1 - q.2) ^ 2} := by
      rw [Measure.real_def, Measure.real_def, ← lpLDPMeasure5_map_coordPair hp1 0,
        Measure.map_apply hcoord0 (measurableSet_le measurable_const hf)]; rfl
    have htail0 := tendsto_log_prob_genGaussianV2_sub_sq_ge hp1 hp2
    simp_rw [← heq] at htail0; exact htail0
  exact cramer_ldp_stretched_coordFn hp1 hp2 (Real.rpow_pos_of_pos two_pos _) f hf
    (fun _ ↦ sq_nonneg _) (2 * momentRatio p 2) (integral_diffSq_genGaussianV2 hp1) htail

private lemma contractedRate_T_n_eq {p : ℝ} (hp1 : 1 ≤ p) :
    contractedRate (fun x : ℝ ↦ p ^ (1 / p) * Real.sqrt x)
        (fun z : ℝ ↦ if 2 * momentRatio p 2 ≤ z
          then ENNReal.ofReal (2 ^ (1 - p) * (z - 2 * momentRatio p 2) ^ (p / 2)) else ∞) =
      lpLessTwoRate p := by
  have hp0 : 0 < p := by linarith
  have hc_pos : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos hp0 _
  have hclt_sq : (cltMean p) ^ 2 = p ^ (2 / p) * (2 * momentRatio p 2) := by
    rw [cltMean_def, momentRatio_def, show ((2 : ℝ) + 1) / p = 3 / p by norm_num, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (div_nonneg (Real.Gamma_pos_of_pos
        (by positivity)).le (Real.Gamma_pos_of_pos (by positivity)).le),
      ← Real.rpow_natCast (p ^ (1 / p)) 2, ← Real.rpow_mul hp0.le]
    push_cast; rw [show (1 / p) * 2 = 2 / p by ring]; ring
  ext z; rw [contractedRate_apply, lpLessTwoRate_def']; split_ifs with hz
  · have hz_pos : 0 < z := (cltMean_pos hp1).trans_le hz
    let x₀ : ℝ := z ^ 2 * p ^ (-(2 / p))
    have hx₀_mem : p ^ (1 / p) * Real.sqrt x₀ = z := by
      dsimp only [x₀]; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hp0.le, show -(2 / p) * (1 / 2) = -(1 / p) by ring, ← mul_assoc,
        mul_comm (p ^ (1 / p)) z, mul_assoc, ← Real.rpow_add hp0, add_neg_cancel,
        Real.rpow_zero, mul_one]
    have hx₀_uniq (x : ℝ) (hx : p ^ (1 / p) * Real.sqrt x = z) : x = x₀ := by
      have hsq_pos : 0 < Real.sqrt x := by
        by_contra hle; rw [le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg x), mul_zero] at hx
        exact hz_pos.ne' hx.symm
      have hsq : Real.sqrt x = z * p ^ (-(1 / p)) := by
        rw [Real.rpow_neg hp0.le, ← div_eq_mul_inv, eq_div_iff hc_pos.ne']; linarith
      calc x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt (Real.sqrt_pos.mp hsq_pos).le).symm
        _ = (z * p ^ (-(1 / p))) ^ 2 := by rw [hsq]
        _ = x₀ := by dsimp only [x₀]; rw [mul_pow, ← Real.rpow_natCast (p ^ (-(1 / p))) 2,
            ← Real.rpow_mul hp0.le]; congr 2; push_cast; ring
    have hge_m : 2 * momentRatio p 2 ≤ x₀ := by
      have hmul := mul_le_mul_of_nonneg_right (hclt_sq ▸ pow_le_pow_left₀ (cltMean_pos hp1).le hz 2)
        (Real.rpow_nonneg hp0.le (-(2 / p)))
      rwa [show p ^ (2 / p) * (2 * momentRatio p 2) * p ^ (-(2 / p)) = 2 * momentRatio p 2 by
        rw [mul_comm (p ^ (2 / p)) _, mul_assoc, ← Real.rpow_add hp0, add_neg_cancel,
          Real.rpow_zero, mul_one]] at hmul
    have hrate_eq : 2 ^ (1 - p) * (x₀ - 2 * momentRatio p 2) ^ (p / 2) =
        (2 ^ (1 - p) / p) * (z ^ 2 - (cltMean p) ^ 2) ^ (p / 2) := by
      rw [show x₀ - 2 * momentRatio p 2 = p ^ (-(2 / p)) * (z ^ 2 - (cltMean p) ^ 2) by
          dsimp only [x₀]; rw [hclt_sq, mul_sub, ← mul_assoc, ← Real.rpow_add hp0,
            neg_add_cancel, Real.rpow_zero, one_mul]; ring,
        Real.mul_rpow (Real.rpow_nonneg hp0.le _)
          (sub_nonneg.mpr (pow_le_pow_left₀ (cltMean_pos hp1).le hz 2)),
        ← Real.rpow_mul hp0.le, show -(2 / p) * (p / 2) = -1 by field_simp [hp0.ne'],
        Real.rpow_neg_one]; ring
    refine le_antisymm ((iInf₂_le x₀ hx₀_mem).trans_eq
      (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hge_m h, hrate_eq])) (le_iInf₂ fun x hx ↦ ?_)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [hx₀_uniq x hx, ite_eq_left_iff.mpr fun h ↦ absurd hge_m h, hrate_eq]
  · refine eq_top_iff.mpr (le_iInf₂ fun x hx ↦ ?_)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hx_lt : x < 2 * momentRatio p 2 := by
      by_contra hge; push Not at hge
      have h2 : cltMean p ≤ p ^ (1 / p) * Real.sqrt x := by
        calc cltMean p = Real.sqrt (p ^ (2 / p) * (2 * momentRatio p 2)) := by
              rw [← hclt_sq, Real.sqrt_sq (cltMean_pos hp1).le]
          _ = p ^ (1 / p) * Real.sqrt (2 * momentRatio p 2) := by
              rw [Real.sqrt_mul (Real.rpow_nonneg hp0.le _), Real.sqrt_eq_rpow,
                ← Real.rpow_mul hp0.le, show (2 / p) * (1 / 2) = 1 / p by ring]
          _ ≤ p ^ (1 / p) * Real.sqrt x :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hge) hc_pos.le
      exact hz (hx ▸ h2)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_lt.not_ge]

private def scaledSqrtDiffMean (p : ℝ) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : ℝ :=
  p ^ (1 / p) * Real.sqrt (sampleDiffSqMean n ω)

private lemma measurable_scaledSqrtDiffMean (p : ℝ) (n : ℕ) : Measurable (scaledSqrtDiffMean p n) :=
  measurable_const.mul (measurable_sampleDiffSqMean n).sqrt

private lemma ldp_and_good_scaled_sqrt_T_n {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    HasLDP atTop (speedStretched p)
        (fun n ↦ (lpLDPMeasure5 p).map (scaledSqrtDiffMean p n)) (lpLessTwoRate p) ∧
      IsGoodRateFunction (lpLessTwoRate p) := by
  obtain ⟨hldp, hgood⟩ := ldp_T_n hp1 hp2
  have hcont : Continuous (fun x : ℝ ↦ p ^ (1 / p) * Real.sqrt x) :=
    continuous_const.mul continuous_sqrt
  have hcontr := ldp_contraction_principle hldp hgood hcont
  rw [contractedRate_T_n_eq hp1] at hcontr
  have hmap_eq :
      (fun n ↦ ((lpLDPMeasure5 p).map (sampleDiffSqMean n)).map
          (fun x : ℝ ↦ p ^ (1 / p) * Real.sqrt x)) =
        (fun n ↦ (lpLDPMeasure5 p).map (scaledSqrtDiffMean p n)) := by
    funext n; exact Measure.map_map hcont.measurable (measurable_sampleDiffSqMean n)
  rwa [hmap_eq] at hcontr

/-- **Goodness of the sub-Gaussian rate function `lpLessTwoRate p`**
(`20261026_distance.tex`, Theorem `ThmLDPpless2`, lines 309–325): `lpLessTwoRate p` is lower
semicontinuous with compact sublevel sets for $1 \le p < 2$. -/
theorem isGoodRateFunction_lpLessTwoRate {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    IsGoodRateFunction (lpLessTwoRate p) := (ldp_and_good_scaled_sqrt_T_n hp1 hp2).2

end BaseLDP

/-! ### 3. Super-Exponential Normalizer Control and Square-Mean Tail -/

section NormalizerAndSquareTail

private def coordSelect (useFst : Bool) (q : ℝ × ℝ) : ℝ := if useFst then q.1 else q.2

private def coordPowMean (p : ℝ) (useFst : Bool) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : ℝ :=
  (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |coordSelect useFst (ω.2 k)| ^ p

private def coordSqMean (useFst : Bool) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : ℝ :=
  (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (coordSelect useFst (ω.2 k)) ^ 2

private lemma measurable_coordSelect (useFst : Bool) : Measurable (coordSelect useFst) := by
  cases useFst <;> [exact measurable_snd; exact measurable_fst]

private lemma measurable_coordPowMean (p : ℝ) (useFst : Bool) (n : ℕ) :
    Measurable (coordPowMean p useFst n) :=
  ((Finset.measurable_sum _ fun k _ ↦ ((measurable_coordSelect useFst).comp
    ((measurable_pi_apply k).comp measurable_snd)).norm.pow_const p).const_mul _)

private lemma measurable_coordSqMean (useFst : Bool) (n : ℕ) :
    Measurable (coordSqMean useFst n) :=
  ((Finset.measurable_sum _ fun k _ ↦ ((measurable_coordSelect useFst).comp
    ((measurable_pi_apply k).comp measurable_snd)).pow_const 2).const_mul _)

private lemma lpLDPMeasure5_map_coordSelect {p : ℝ} (hp1 : 1 ≤ p) (useFst : Bool) (k : ℕ) :
    (lpLDPMeasure5 p).map (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ coordSelect useFst (ω.2 k)) =
      genGaussianV2Measure p := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  rw [show (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ coordSelect useFst (ω.2 k)) =
      coordSelect useFst ∘ (fun ω ↦ ω.2 k) from rfl,
    ← Measure.map_map (measurable_coordSelect useFst) ((measurable_pi_apply k).comp measurable_snd),
    lpLDPMeasure5_map_coordPair hp1 k]
  cases useFst <;> [exact Measure.snd_prod; exact Measure.fst_prod]

private lemma integral_map_coordSelect {p : ℝ} (hp1 : 1 ≤ p) (useFst : Bool) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ), f (coordSelect useFst (ω.2 0)) ∂(lpLDPMeasure5 p) =
      ∫ x : ℝ, f x ∂(genGaussianV2Measure p) := by
  let sel0 : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ coordSelect useFst (ω.2 0)
  have hsel0 : Measurable sel0 :=
    (measurable_coordSelect useFst).comp ((measurable_pi_apply 0).comp measurable_snd)
  have himg := MeasureTheory.integral_map hsel0.aemeasurable
    (hf.aestronglyMeasurable (μ := (lpLDPMeasure5 p).map sel0))
  rw [lpLDPMeasure5_map_coordSelect hp1 useFst 0] at himg; exact himg.symm

private lemma limsup_speedStretched_mul_exp_eq_bot {p c : ℝ} (hp2 : p < 2) (hc : 0 < c)
    {a : ℕ → ℝ≥0∞} (ha : ∀ᶠ n : ℕ in atTop, a n ≤ ENNReal.ofReal (Real.exp (-c * (n + 1 : ℝ)))) :
    limsup (fun n : ℕ ↦ ((speedStretched p n : ℝ) : EReal) * ENNReal.log (a n)) atTop = ⊥ := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      ((speedStretched p n : ℝ) : EReal) * ENNReal.log (a n) ≤
        ((-c * (n + 1 : ℝ) ^ (1 - p / 2) : ℝ) : EReal) := by
    filter_upwards [ha] with n hn
    have hlog := ENNReal.log_monotone hn
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    refine (mul_le_mul_of_nonneg_left hlog
      (EReal.coe_nonneg.mpr (speedStretched p n).2)).trans_eq ?_
    rw [← EReal.coe_mul]; congr 1
    change ((n + 1 : ℝ) ^ (p / 2))⁻¹ * (-c * (n + 1 : ℝ)) = -c * (n + 1 : ℝ) ^ (1 - p / 2)
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    rw [← Real.rpow_neg hn_pos.le]; nth_rw 2 [← Real.rpow_one (n + 1 : ℝ)]
    rw [show (n + 1 : ℝ) ^ (-(p / 2)) * (-c * (n + 1 : ℝ) ^ (1 : ℝ)) =
        -c * ((n + 1 : ℝ) ^ (1 : ℝ) * (n + 1 : ℝ) ^ (-(p / 2))) by ring,
      ← Real.rpow_add hn_pos, ← sub_eq_add_neg]
  have hpow : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (1 - p / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - p / 2)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend :
      Tendsto (fun n : ℕ ↦ ((-c * (n + 1 : ℝ) ^ (1 - p / 2) : ℝ) : EReal)) atTop (𝓝 ⊥) :=
    EReal.tendsto_coe_atBot.comp ((tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop hc)).congr
      (fun n ↦ by simp only [Function.comp_apply, neg_mul]))
  exact le_bot_iff.mp ((limsup_le_limsup hbound).trans_eq htend.limsup_eq)

private lemma eventually_prob_coordPowMean_ge {p : ℝ} (hp1 : 1 ≤ p) (useFst : Bool)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      lpLDPMeasure5 p {ω | η ≤ |coordPowMean p useFst n ω - 1 / p|} ≤
        ENNReal.ofReal (Real.exp (-c * (n + 1 : ℝ))) := by
  have : IsProbabilityMeasure (lpLDPMeasure5 p) := isProbabilityMeasure_lpLDPMeasure5 hp1
  let sel0 : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ coordSelect useFst (ω.2 0)
  have hsel0 : Measurable sel0 :=
    (measurable_coordSelect useFst).comp ((measurable_pi_apply 0).comp measurable_snd)
  let X : ℕ → (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ |coordSelect useFst (ω.2 k)| ^ p
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    ((measurable_coordSelect useFst).comp
      ((measurable_pi_apply k).comp measurable_snd)).norm.pow_const p
  have h0_int : 0 ∈ interior (integrableExpSet (X 0) (lpLDPMeasure5 p)) := by
    rw [mem_interior_integrableExpSet_zero_iff (hX_meas 0).aemeasurable]
    refine ⟨1 / 2, by norm_num, ?_⟩
    have hint1 := integrable_exp_mul_rpow_genGaussianV2 hp1 (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ Real.exp ((1 / 2 : ℝ) * |X 0 ω|)) =
        fun ω ↦ Real.exp ((1 / 2 : ℝ) * |sel0 ω| ^ p) from funext fun ω ↦ by
      simp only [X, sel0, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]]
    have hmg : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * |x| ^ p))
        ((lpLDPMeasure5 p).map sel0) := by
      rw [lpLDPMeasure5_map_coordSelect hp1 useFst 0]; exact hint1.aestronglyMeasurable
    refine (integrable_map_measure hmg hsel0.aemeasurable).mp ?_
    rwa [lpLDPMeasure5_map_coordSelect hp1 useFst 0]
  obtain ⟨hldp, _⟩ := cramer_ldp_1d
    (iIndepFun_lpLDPMeasure5_snd hp1 ((measurable_coordSelect useFst).norm.pow_const p))
    (identDistrib_lpLDPMeasure5_coordFn hp1 ((measurable_coordSelect useFst).norm.pow_const p))
    h0_int
  have hmean : (lpLDPMeasure5 p)[X 0] = 1 / p := by
    change ∫ ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ), |coordSelect useFst (ω.2 0)| ^ p ∂(lpLDPMeasure5 p) = _
    rw [integral_map_coordSelect hp1 useFst (f := fun x : ℝ ↦ |x| ^ p)
        (measurable_id.norm.pow_const p),
      integral_abs_rpow_genGaussianV2 hp1 (by linarith), momentRatio_self hp1]
  have hX0_int := integrable_of_mem_interior_integrableExpSet h0_int
  let I := ProbabilityTheory.cramerRate (X 0) (lpLDPMeasure5 p)
  let c₀ : ℝ≥0∞ := min (I (1 / p - η)) (I (1 / p + η))
  have hc₀_pos : 0 < c₀ := lt_min (cramerRate_pos_of_ne_integral h0_int (by rw [hmean]; linarith))
    (cramerRate_pos_of_ne_integral h0_int (by rw [hmean]; linarith))
  let c : ℝ := if c₀ = ∞ then 1 else c₀.toReal / 2
  have hc_pos : 0 < c := by
    dsimp [c]; split_ifs with h
    · exact one_pos
    · exact half_pos (ENNReal.toReal_pos hc₀_pos.ne' h)
  have hc_lt : ((c : ℝ) : EReal) < (c₀ : EReal) := by
    dsimp only [c]; split_ifs with h
    · rw [h]; exact EReal.coe_lt_top 1
    · have hc₀_eq : (c₀ : EReal) = (c₀.toReal : EReal) := by
        nth_rw 1 [← ENNReal.ofReal_toReal h]
        rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
      rw [hc₀_eq, EReal.coe_lt_coe_iff]; linarith [ENNReal.toReal_pos hc₀_pos.ne' h]
  let F : Set ℝ := (Set.Ioo (1 / p - η) (1 / p + η))ᶜ
  have hinf_ge : c₀ ≤ ⨅ x ∈ F, I x := by
    refine le_iInf₂ fun x hx ↦ ?_; simp only [F, mem_compl_iff, mem_Ioo, not_and, not_lt] at hx
    rcases le_or_gt x (1 / p - η) with hxl | hxr
    · exact (min_le_left _ _).trans (antitoneOn_cramerRate_Iic hX0_int
        (Set.mem_Iic.mpr (by rw [hmean]; linarith))
        (Set.mem_Iic.mpr (by rw [hmean]; linarith)) hxl)
    · exact (min_le_right _ _).trans (monotoneOn_cramerRate_Ici hX0_int
        (Set.mem_Ici.mpr (by rw [hmean]; linarith))
        (Set.mem_Ici.mpr (by rw [hmean]; linarith [hx hxr])) (hx hxr))
  have hsup_lt : limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ) : EReal) *
        ENNReal.log (((lpLDPMeasure5 p).map (coordPowMean p useFst n)) F)) atTop <
      ((-c : ℝ) : EReal) :=
    (hldp.upper_bound F isOpen_Ioo.isClosed_compl).trans_lt (by
      rw [show ((-c : ℝ) : EReal) = -((c : ℝ) : EReal) from rfl]
      exact EReal.neg_lt_neg_iff.mpr
        (hc_lt.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_ge)))
  refine ⟨c, hc_pos, (eventually_lt_of_limsup_lt hsup_lt).mono fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hpre_eq : coordPowMean p useFst n ⁻¹' F = {ω | η ≤ |coordPowMean p useFst n ω - 1 / p|} :=
    by ext ω; simp only [mem_preimage, F, mem_compl_iff, mem_Ioo, mem_ofPred_eq, not_and, not_lt]
       exact ⟨fun h ↦ by by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; linarith [h (by
         linarith)], fun h h1 ↦ by rw [le_abs'] at h; rcases h with h | h <;> linarith⟩
  rw [Measure.map_apply (measurable_coordPowMean p useFst n)
      isOpen_Ioo.isClosed_compl.measurableSet, hpre_eq] at hn
  rcases eq_or_ne (lpLDPMeasure5 p {ω | η ≤ |coordPowMean p useFst n ω - 1 / p|}) 0 with h0 | hne
  · rw [h0]; exact bot_le
  · have hlt_top := (measure_lt_top (lpLDPMeasure5 p)
      {ω | η ≤ |coordPowMean p useFst n ω - 1 / p|}).ne
    have hpos := ENNReal.toReal_pos hne hlt_top
    rw [← ENNReal.ofReal_toReal hlt_top, ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul,
      EReal.coe_lt_coe_iff] at hn
    rw [← ENNReal.ofReal_toReal hlt_top]
    refine ENNReal.ofReal_le_ofReal ((Real.log_le_iff_le_exp hpos).mp ?_)
    have hmul := (mul_lt_mul_of_pos_left hn hn_pos).le
    rw [show (n + 1 : ℝ) * ((((n + 1 : ℝ≥0))⁻¹ : ℝ) *
        Real.log (lpLDPMeasure5 p {ω | η ≤ |coordPowMean p useFst n ω - 1 / p|}).toReal) =
        Real.log (lpLDPMeasure5 p {ω | η ≤ |coordPowMean p useFst n ω - 1 / p|}).toReal by
      change (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹ * _) = _; rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne',
        one_mul]] at hmul
    exact hmul.trans (by linarith)

private lemma limsup_normalizer_err_eq_bot {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (useFst : Bool)
    {ε : ℝ} (hε : 0 < ε) :
    limsup (fun n : ℕ ↦ ((speedStretched p n : ℝ) : EReal) *
      ENNReal.log (lpLDPMeasure5 p {ω | ε < |(coordPowMean p useFst n ω) ^ (-(1 / p)) -
        p ^ (1 / p)|})) atTop = ⊥ := by
  have hp0 : 0 < p := by linarith
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-(1 / p))) (1 / p) :=
    continuousAt_id.rpow_const (Or.inl (one_div_pos.mpr hp0).ne')
  have hval : (1 / p) ^ (-(1 / p)) = p ^ (1 / p) := by
    rw [one_div, Real.inv_rpow hp0.le, Real.rpow_neg hp0.le, inv_inv]
  obtain ⟨η, hη, hη_close⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨c, hc, hev⟩ := eventually_prob_coordPowMean_ge hp1 useFst hη
  refine limsup_speedStretched_mul_exp_eq_bot hp2 hc
    (hev.mono fun n hn ↦ (measure_mono ?_).trans hn)
  intro ω hω; rw [mem_ofPred_eq] at hω ⊢; by_contra hlt; push Not at hlt
  have hlt_eps := hη_close (by simpa [Real.dist_eq] using hlt); rw [Real.dist_eq, hval] at hlt_eps
  linarith

private lemma limsup_radial_normalizer_err_eq_bot {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (useFst : Bool) {ε : ℝ} (hε : 0 < ε) :
    limsup (fun n : ℕ ↦ ((speedStretched p n : ℝ) : EReal) *
      ENNReal.log (lpLDPMeasure5 p {ω | ε < |coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹) *
        (coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p)|})) atTop = ⊥ := by
  have hp0 : 0 < p := by linarith
  have hc_pos : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos hp0 _
  let a : ℝ := ε / (2 * p ^ (1 / p)); have ha : 0 < a := div_pos hε (mul_pos two_pos hc_pos)
  let uSel : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ coordSelect useFst ω.1
  have huSel : Measurable uSel := (measurable_coordSelect useFst).comp measurable_fst
  have hmap_u : (lpLDPMeasure5 p).map uSel = unif01 := by
    simpa only [uSel, coordSelect] using lpLDPMeasure5_map_unifCoord hp1 useFst
  have h2 : limsup (fun n : ℕ ↦ ((speedStretched p n : ℝ) : EReal) *
      ENNReal.log (lpLDPMeasure5 p {ω | a < 1 - coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹)}))
      atTop = ⊥ := by
    have : IsProbabilityMeasure (lpLDPMeasure5 p) := isProbabilityMeasure_lpLDPMeasure5 hp1
    have hm_set (n : ℕ) : MeasurableSet {u : ℝ | a < 1 - u ^ ((n + 1 : ℝ)⁻¹)} :=
      measurableSet_lt measurable_const (measurable_const.sub (measurable_id.pow_const _))
    rcases le_or_gt 1 a with ha1 | ha1
    · have hzero (n : ℕ) :
          lpLDPMeasure5 p {ω | a < 1 - coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹)} = 0 := by
        rw [show {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) | a < 1 - coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹)} =
            uSel ⁻¹' {u : ℝ | a < 1 - u ^ ((n + 1 : ℝ)⁻¹)} from rfl,
          ← Measure.map_apply huSel (hm_set n), hmap_u, TauCeti.Probability.uniformMeasure_apply,
          show {u : ℝ | a < 1 - u ^ ((n + 1 : ℝ)⁻¹)} ∩ Set.Ioc 0 1 = ∅ from by
            ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false,
              not_and]; intro hlt hu0 _; linarith [Real.rpow_pos_of_pos hu0 ((n + 1 : ℝ)⁻¹)],
          measure_empty, mul_zero]
      have hbot : (fun n : ℕ ↦ ((speedStretched p n : ℝ) : EReal) *
          ENNReal.log (lpLDPMeasure5 p {ω | a < 1 - coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹)})) =
          fun _ ↦ (⊥ : EReal) := funext fun n ↦ by
        rw [hzero n, ENNReal.log_zero]; exact EReal.mul_bot_of_pos
          (EReal.coe_pos.mpr (NNReal.coe_pos.mpr (inv_pos.mpr (by positivity))))
      rw [hbot, limsup_const]
    · refine limsup_speedStretched_mul_exp_eq_bot hp2 ha (Eventually.of_forall fun n ↦ ?_)
      rw [show {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) | a < 1 - coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹)} =
          uSel ⁻¹' {u : ℝ | a < 1 - u ^ ((n + 1 : ℝ)⁻¹)} from rfl,
        ← Measure.map_apply huSel (hm_set n), hmap_u, TauCeti.Probability.uniformMeasure_apply,
        sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
      have hsub : {u : ℝ | a < 1 - u ^ ((n + 1 : ℝ)⁻¹)} ∩ Set.Ioc 0 1 ⊆
          Set.Ioc 0 ((1 - a) ^ (n + 1)) := fun u ⟨hlt, hu0, _⟩ ↦ ⟨hu0, by
        have hn_pos : (0 : ℝ) < n + 1 := by positivity
        change a < 1 - u ^ ((n + 1 : ℝ)⁻¹) at hlt
        calc u = (u ^ ((n + 1 : ℝ)⁻¹)) ^ (n + 1 : ℝ) := by
              rw [← Real.rpow_mul hu0.le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
          _ ≤ (1 - a) ^ (n + 1 : ℝ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hu0.le _) (by linarith) hn_pos.le
          _ = (1 - a) ^ (n + 1) := by
              rw [← Real.rpow_natCast (1 - a) (n + 1)]; push_cast; rfl⟩
      refine (measure_mono hsub).trans ?_; rw [Real.volume_Ioc, sub_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 - a) ^ (n + 1) ≤ (Real.exp (-a)) ^ (n + 1) :=
            pow_le_pow_left₀ (sub_pos.mpr ha1).le (by linarith [Real.add_one_le_exp (-a)]) _
        _ = Real.exp (-a * (n + 1 : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hnull_u : lpLDPMeasure5 p {ω | ¬ coordSelect useFst ω.1 ∈ Set.Ioc (0 : ℝ) 1} = 0 := by
    rw [show {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) | ¬ coordSelect useFst ω.1 ∈ Set.Ioc (0 : ℝ) 1} =
        uSel ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ from rfl, ← Measure.map_apply huSel measurableSet_Ioc.compl,
      hmap_u, TauCeti.Probability.uniformMeasure_apply, Set.compl_inter_self, measure_empty,
      mul_zero]
  have hsub (n : ℕ) :
      lpLDPMeasure5 p {ω | ε < |coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹) *
        (coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p)|} ≤
      lpLDPMeasure5 p {ω | ε / 2 < |(coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p)|} +
        lpLDPMeasure5 p {ω | a < 1 - coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹)} := by
    have hset : {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) | ε < |coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹) *
          (coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p)|} ⊆
        ({ω | ε / 2 < |(coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p)|} ∪
          {ω | a < 1 - coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹)}) ∪
          {ω | ¬ coordSelect useFst ω.1 ∈ Set.Ioc (0 : ℝ) 1} := by
      intro ω hω; rw [mem_ofPred_eq] at hω
      by_cases hu : coordSelect useFst ω.1 ∈ Set.Ioc (0 : ℝ) 1
      · refine Or.inl ?_; by_contra hcontr
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcontr
        let r : ℝ := coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹)
        have hr0 : 0 ≤ r := Real.rpow_nonneg hu.1.le _
        have hr1 : r ≤ 1 := Real.rpow_le_one hu.1.le hu.2 (by positivity)
        have htri : |r * (coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p)| ≤
            |(coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p)| + p ^ (1 / p) * (1 - r) := by
          rw [show r * (coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p) =
              r * ((coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p)) +
                p ^ (1 / p) * (r - 1) by ring]
          calc _ ≤ |r * ((coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p))| +
                  |p ^ (1 / p) * (r - 1)| := abs_add_le _ _
            _ = r * |(coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p)| +
                  p ^ (1 / p) * (1 - r) := by
                rw [abs_mul, abs_of_nonneg hr0, abs_mul, abs_of_pos hc_pos,
                  abs_of_nonpos (sub_nonpos.mpr hr1), neg_sub]
            _ ≤ _ := add_le_add (mul_le_of_le_one_left (abs_nonneg _) hr1) le_rfl
        have h2a : p ^ (1 / p) * (1 - r) ≤ ε / 2 := (mul_le_mul_of_nonneg_left hcontr.2
          hc_pos.le).trans_eq (by dsimp [a]; field_simp [hc_pos.ne'])
        linarith
      · exact Or.inr hu
    refine (measure_mono hset).trans
      ((measure_union_le _ _).trans (by rw [hnull_u, add_zero]; exact measure_union_le _ _))
  have hadd := limsup_mul_log_add (tendsto_speedStretched_zero hp0)
    (fun n ↦ lpLDPMeasure5 p {ω | ε / 2 < |(coordPowMean p useFst n ω) ^ (-(1 / p)) - p ^ (1 / p)|})
    (fun n ↦ lpLDPMeasure5 p {ω | a < 1 - coordSelect useFst ω.1 ^ ((n + 1 : ℝ)⁻¹)})
  refine le_bot_iff.mp ((limsup_le_limsup (Eventually.of_forall fun n ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hsub n))
      (EReal.coe_nonneg.mpr (speedStretched p n).2))).trans (hadd.le.trans ?_))
  rw [limsup_normalizer_err_eq_bot hp1 hp2 useFst (half_pos hε), h2, max_self]

private lemma limsup_sqMean_tail_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (useFst : Bool)
    {M : ℝ} (hM : momentRatio p 2 < M) :
    limsup (fun n : ℕ ↦ ((speedStretched p n : ℝ) : EReal) *
      ENNReal.log (lpLDPMeasure5 p {ω | M < coordSqMean useFst n ω})) atTop ≤
      -(((M - momentRatio p 2) ^ (p / 2) : ℝ) : EReal) := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (lpLDPMeasure5 p) := isProbabilityMeasure_lpLDPMeasure5 hp1
  let f : ℝ × ℝ → ℝ := fun q ↦ (coordSelect useFst q) ^ 2
  have hf : Measurable f := (measurable_coordSelect useFst).pow_const 2
  let sel0 : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ coordSelect useFst (ω.2 0)
  have hsel0 : Measurable sel0 :=
    (measurable_coordSelect useFst).comp ((measurable_pi_apply 0).comp measurable_snd)
  have htail : Tendsto (fun t : ℝ ↦
      t ^ (-(p / 2)) * Real.log ((lpLDPMeasure5 p).real {ω | t ≤
        f (ω.2 0)})) atTop (nhds (-1)) := by
    have heq (t : ℝ) : (lpLDPMeasure5 p).real {ω | t ≤ f (ω.2 0)} =
        (genGaussianV2Measure p).real {x | t ≤ x ^ 2} := by
      have hm_sq : MeasurableSet {x : ℝ | t ≤ x ^ 2} :=
        measurableSet_le measurable_const (measurable_id.pow_const 2)
      rw [Measure.real_def, Measure.real_def, ← lpLDPMeasure5_map_coordSelect hp1 useFst 0,
        Measure.map_apply hsel0 hm_sq]; rfl
    have htail0 := tendsto_log_prob_genGaussianV2_sq_ge hp1 hp2
    simp_rw [← heq] at htail0; exact htail0
  have hmean : ∫ ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ), f (ω.2 0) ∂(lpLDPMeasure5 p) = momentRatio p 2 := by
    change ∫ ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ), (coordSelect useFst (ω.2 0)) ^ 2 ∂(lpLDPMeasure5 p) = _
    rw [integral_map_coordSelect hp1 useFst (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2)]
    simpa only [sq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast] using
      integral_abs_rpow_genGaussianV2 hp1 (by norm_num : (0 : ℝ) ≤ 2)
  have hldp := (cramer_ldp_stretched_coordFn hp1 hp2 one_pos f hf (fun _ ↦ sq_nonneg _)
    (momentRatio p 2) hmean htail).1
  have hinf_eq :
      (⨅ z ∈ Set.Ici M, if momentRatio p 2 ≤ z
        then ENNReal.ofReal (1 * (z - momentRatio p 2) ^ (p / 2)) else ∞) =
      ENNReal.ofReal ((M - momentRatio p 2) ^ (p / 2)) := by
    refine le_antisymm ((iInf₂_le M (Set.mem_Ici.mpr le_rfl)).trans_eq
      (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hM.le h, one_mul])) (le_iInf₂ fun z hz ↦ ?_)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hM.le.trans hz) h, one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (sub_nonneg.mpr hM.le)
      (sub_le_sub_right hz _) (half_pos hp0).le)
  have hub := hldp.upper_bound (Set.Ici M) isClosed_Ici
  rw [hinf_eq, EReal.coe_ennreal_ofReal, max_eq_left (Real.rpow_nonneg (sub_nonneg.mpr hM.le) _),
    ← EReal.coe_neg] at hub
  exact (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (by
      rw [show (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ (n + 1 : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (n + 1), f (ω.2 k)) = coordSqMean useFst n from rfl,
        Measure.map_apply (measurable_coordSqMean useFst n) measurableSet_Ici]
      exact measure_mono fun ω hω ↦ hω.le))
    (EReal.coe_nonneg.mpr (speedStretched p n).2))).trans hub

end NormalizerAndSquareTail

/-! ### 4. Exponential Equivalence and Theorem 1.5 (`ThmLDPpless2`) -/

section MainLDP

private def gpV2VecSel (useFst : Bool) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    EuclideanSpace ℝ (Fin (n + 1)) := if useFst then gpV2VecFst n ω else gpV2VecSnd n ω

private lemma gpV2VecSel_apply (useFst : Bool) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ))
    (i : Fin (n + 1)) : gpV2VecSel useFst n ω i = coordSelect useFst (ω.2 i.1) := by
  cases useFst <;> simp [gpV2VecSel, coordSelect, gpV2VecFst_def, gpV2VecSnd_def]

private lemma coordPowMean_eq_sum_abs_rpow (p : ℝ) (useFst : Bool) (n : ℕ)
    (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : coordPowMean p useFst n ω =
      (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), |gpV2VecSel useFst n ω i| ^ p := by
  rw [coordPowMean, ← Fin.sum_univ_eq_sum_range]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [gpV2VecSel_apply]

private lemma coordSqMean_eq_rpow_norm (useFst : Bool) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    Real.sqrt (coordSqMean useFst n ω) =
      (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖gpV2VecSel useFst n ω‖ := by
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hsum : ∑ i : Fin (n + 1), ‖gpV2VecSel useFst n ω i‖ ^ 2 =
      (n + 1 : ℝ) * coordSqMean useFst n ω := by
    rw [coordSqMean, ← Fin.sum_univ_eq_sum_range, mul_inv_cancel_left₀ hn_pos.ne']
    exact Finset.sum_congr rfl fun i _ ↦ by rw [gpV2VecSel_apply, Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_eq, hsum, Real.sqrt_mul hn_pos.le, show (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt (n + 1 : ℝ))⁻¹ by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le],
    ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]

private lemma lpNorm_gpV2VecSel_inv {p : ℝ} (hp0 : 0 < p) (useFst : Bool) (n : ℕ)
    {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)} (h0 : coordSelect useFst (ω.2 0) ≠ 0) :
    (lpNorm p (gpV2VecSel useFst n ω))⁻¹ =
      (n + 1 : ℝ) ^ (-(1 / p)) * (coordPowMean p useFst n ω) ^ (-(1 / p)) := by
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hS := coordPowMean_eq_sum_abs_rpow p useFst n ω
  have hS_pos : 0 < coordPowMean p useFst n ω := hS ▸ mul_pos (inv_pos.mpr hn_pos)
    ((Real.rpow_pos_of_pos (abs_pos.mpr h0) p).trans_le (by
      simpa [gpV2VecSel_apply] using Finset.single_le_sum (f := fun i : Fin (n + 1) ↦
        |gpV2VecSel useFst n ω i| ^ p) (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (Finset.mem_univ 0)))
  rw [lpNorm_def hp0, show ∑ i : Fin (n + 1), |gpV2VecSel useFst n ω i| ^ p =
      (n + 1 : ℝ) * coordPowMean p useFst n ω by rw [hS, mul_inv_cancel_left₀ hn_pos.ne'],
    ← Real.rpow_neg_one, ← Real.rpow_mul (mul_pos hn_pos hS_pos).le, mul_neg_one,
    Real.mul_rpow hn_pos.le hS_pos.le]

private lemma normDist_sub_scaled_sqrt_T_le {p : ℝ} (hp0 : 0 < p) (n : ℕ)
    {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)} (h01 : (ω.2 0).1 ≠ 0) (h02 : (ω.2 0).2 ≠ 0) (r s : ℝ) :
    |normDist p (n + 1) (r • radialProj p (gpV2VecFst n ω))
        (s • radialProj p (gpV2VecSnd n ω)) -
      p ^ (1 / p) * Real.sqrt (sampleDiffSqMean n ω)| ≤
    |r * (coordPowMean p true n ω) ^ (-(1 / p)) - p ^ (1 / p)| *
        Real.sqrt (coordSqMean true n ω) +
      |s * (coordPowMean p false n ω) ^ (-(1 / p)) - p ^ (1 / p)| *
        Real.sqrt (coordSqMean false n ω) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let G := gpV2VecFst n ω; let G' := gpV2VecSnd n ω
  have hinv_n1 := lpNorm_gpV2VecSel_inv hp0 true n (ω := ω) (by simpa [coordSelect] using h01)
  have hinv_n2 := lpNorm_gpV2VecSel_inv hp0 false n (ω := ω) (by simpa [coordSelect] using h02)
  change (lpNorm p G)⁻¹ = _ at hinv_n1; change (lpNorm p G')⁻¹ = _ at hinv_n2
  let c₁ := r * (coordPowMean p true n ω) ^ (-(1 / p))
  let c₂ := s * (coordPowMean p false n ω) ^ (-(1 / p)); let c₀ := p ^ (1 / p)
  have hsqrt_inv : (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n + 1 : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
  have hT_eq : c₀ * Real.sqrt (sampleDiffSqMean n ω) =
      (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖c₀ • G - c₀ • G'‖ := by
    have hsumT : ∑ i : Fin (n + 1), ‖(G - G') i‖ ^ 2 = (n + 1 : ℝ) * sampleDiffSqMean n ω := by
      rw [sampleDiffSqMean, ← Fin.sum_univ_eq_sum_range, mul_inv_cancel_left₀ hn_pos.ne']
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [gpV2VecFst_def, gpV2VecSnd_def, G, G', Real.norm_eq_abs, sq_abs]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp0 _),
      EuclideanSpace.norm_eq, hsumT, Real.sqrt_mul hn_pos.le, hsqrt_inv]
    dsimp [c₀]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
  have hD_eq : normDist p (n + 1) (r • radialProj p G) (s • radialProj p G') =
      (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖c₁ • G - c₂ • G'‖ := by
    have hvec : r • radialProj p G - s • radialProj p G' =
        (n + 1 : ℝ) ^ (-(1 / p)) • (c₁ • G - c₂ • G') := by
      rw [radialProj_def, radialProj_def, smul_smul, smul_smul, hinv_n1, hinv_n2,
        smul_sub, smul_smul, smul_smul,
        show r * ((n + 1 : ℝ) ^ (-(1 / p)) * (coordPowMean p true n ω) ^ (-(1 / p))) =
          (n + 1 : ℝ) ^ (-(1 / p)) * c₁ by dsimp [c₁]; ring,
        show s * ((n + 1 : ℝ) ^ (-(1 / p)) * (coordPowMean p false n ω) ^ (-(1 / p))) =
          (n + 1 : ℝ) ^ (-(1 / p)) * c₂ by dsimp [c₂]; ring]
    rw [normDist_def, Nat.cast_add, Nat.cast_one, hvec, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hn_pos _), ← mul_assoc, ← Real.rpow_add hn_pos,
      show 1 / p - 1 / 2 + -(1 / p) = -(1 / 2 : ℝ) by ring]
  rw [hD_eq, hT_eq, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
  have htri : |‖c₁ • G - c₂ • G'‖ - ‖c₀ • G - c₀ • G'‖| ≤ |c₁ - c₀| * ‖G‖ + |c₂ - c₀| * ‖G'‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show (c₁ • G - c₂ • G') - (c₀ • G - c₀ • G') = (c₁ - c₀) • G - (c₂ - c₀) • G' by
      rw [sub_smul, sub_smul]; abel]
    exact (norm_sub_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])
  calc _ ≤ (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (|c₁ - c₀| * ‖G‖ + |c₂ - c₀| * ‖G'‖) :=
        mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hn_pos.le _)
    _ = |c₁ - c₀| * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖G‖) +
          |c₂ - c₀| * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖G'‖) := by ring
    _ = _ := by
        dsimp only [c₁, c₂, c₀]
        simp only [coordSqMean_eq_rpow_norm, gpV2VecSel, Bool.false_eq_true, ↓reduceIte, G, G']

private lemma areExponentiallyEquivalent_of_coeff_bounds {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {r s : ℕ → ((ℝ × ℝ) × (ℕ → ℝ × ℝ)) → ℝ}
    (hr_bot : ∀ ε : ℝ, 0 < ε → limsup (fun n : ℕ ↦ ((speedStretched p n : ℝ) : EReal) *
      ENNReal.log (lpLDPMeasure5 p {ω | ε < |r n ω * (coordPowMean p true n ω) ^ (-(1 / p)) -
        p ^ (1 / p)|})) atTop = ⊥)
    (hs_bot : ∀ ε : ℝ, 0 < ε → limsup (fun n : ℕ ↦ ((speedStretched p n : ℝ) : EReal) *
      ENNReal.log (lpLDPMeasure5 p {ω | ε < |s n ω * (coordPowMean p false n ω) ^ (-(1 / p)) -
        p ^ (1 / p)|})) atTop = ⊥) :
    AreExponentiallyEquivalent atTop (speedStretched p) (fun _ ↦ lpLDPMeasure5 p)
      (scaledSqrtDiffMean p)
      (fun n ω ↦ normDist p (n + 1) (r n ω • radialProj p (gpV2VecFst n ω))
        (s n ω • radialProj p (gpV2VecSnd n ω))) := by
  have hp0 : 0 < p := by linarith
  have hm2_pos : 0 < momentRatio p 2 := momentRatio_pos hp1 (by norm_num)
  have hnull0 (useFst : Bool) : lpLDPMeasure5 p {ω | coordSelect useFst (ω.2 0) = 0} = 0 := by
    have : IsProbabilityMeasure (genGaussianV2Measure p) :=
      isProbabilityMeasure_genGaussianV2Measure hp1
    let sel0 : (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ coordSelect useFst (ω.2 0)
    have hsel0 : Measurable sel0 :=
      (measurable_coordSelect useFst).comp ((measurable_pi_apply 0).comp measurable_snd)
    rw [show {ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) | coordSelect useFst (ω.2 0) = 0} = sel0 ⁻¹' {0} from rfl,
      ← Measure.map_apply hsel0 (measurableSet_singleton 0),
      lpLDPMeasure5_map_coordSelect hp1 useFst 0, genGaussianV2Measure_singleton]
  have hE₀_null : lpLDPMeasure5 p {ω | ¬ ((ω.2 0).1 ≠ 0 ∧ (ω.2 0).2 ≠ 0)} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null (hnull0 true) (hnull0 false))
    simp only [mem_ofPred_eq, not_and_or, not_ne_iff] at hω; simpa [coordSelect] using hω
  rw [areExponentiallyEquivalent_def]; intro δ hδ
  refine le_bot_iff.mp (EReal.le_of_forall_lt_iff_le.mp fun B _ ↦ ?_)
  let K : ℝ := (max (-B) 1) ^ (2 / p) + momentRatio p 2
  have hK_gt : momentRatio p 2 < K := by
    have hmax : 0 < max (-B) 1 := by linarith [le_max_right (-B) 1]
    dsimp [K]; linarith [Real.rpow_pos_of_pos hmax (2 / p)]
  have hK_pos : 0 < K := hm2_pos.trans hK_gt
  let ε : ℝ := δ / (2 * Real.sqrt K)
  have hε : 0 < ε := div_pos hδ (mul_pos two_pos (Real.sqrt_pos.mpr hK_pos))
  let M : ℝ := δ ^ 2 / (4 * ε ^ 2)
  have hM_eq : M = K := by
    dsimp [M, ε]; rw [div_pow, mul_pow, Real.sq_sqrt hK_pos.le]
    field_simp [hδ.ne', hK_pos.ne']; norm_num
  have hM_gt : momentRatio p 2 < M := hM_eq ▸ hK_gt
  let a1 (n : ℕ) :=
    lpLDPMeasure5 p {ω | ε < |r n ω * (coordPowMean p true n ω) ^ (-(1 / p)) - p ^ (1 / p)|}
  let a2 (n : ℕ) :=
    lpLDPMeasure5 p {ω | ε < |s n ω * (coordPowMean p false n ω) ^ (-(1 / p)) - p ^ (1 / p)|}
  let a3 (n : ℕ) := lpLDPMeasure5 p {ω | M < coordSqMean true n ω}
  let a4 (n : ℕ) := lpLDPMeasure5 p {ω | M < coordSqMean false n ω}
  have hae_n (n : ℕ) : lpLDPMeasure5 p {ω | δ < dist (scaledSqrtDiffMean p n ω) (normDist p (n + 1)
      (r n ω • radialProj p (gpV2VecFst n ω)) (s n ω • radialProj p (gpV2VecSnd n ω)))} ≤
      a1 n + a2 n + a3 n + a4 n := by
    have hsub : {ω | δ < dist (scaledSqrtDiffMean p n ω) (normDist p (n + 1)
          (r n ω • radialProj p (gpV2VecFst n ω)) (s n ω • radialProj p (gpV2VecSnd n ω)))} ⊆
        ({ω | ε < |r n ω * (coordPowMean p true n ω) ^ (-(1 / p)) - p ^ (1 / p)|} ∪
          {ω | ε < |s n ω * (coordPowMean p false n ω) ^ (-(1 / p)) - p ^ (1 / p)|} ∪
          {ω | M < coordSqMean true n ω} ∪ {ω | M < coordSqMean false n ω}) ∪
          {ω | ¬ ((ω.2 0).1 ≠ 0 ∧ (ω.2 0).2 ≠ 0)} := by
      intro ω hω; rw [mem_ofPred_eq, Real.dist_eq, abs_sub_comm] at hω
      by_cases hgood : (ω.2 0).1 ≠ 0 ∧ (ω.2 0).2 ≠ 0
      · refine Or.inl ?_; by_contra hcontr
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcontr
        rcases hcontr with ⟨⟨⟨hc1, hc2⟩, hs1⟩, hs2⟩
        have hM_sqrt : Real.sqrt M = δ / (2 * ε) := by
          dsimp [M]; rw [show δ ^ 2 / (4 * ε ^ 2) =
            (δ / (2 * ε)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        have hbound := normDist_sub_scaled_sqrt_T_le hp0 n hgood.1 hgood.2 (r n ω) (s n ω)
        have ht1 : |r n ω * (coordPowMean p true n ω) ^ (-(1 / p)) - p ^ (1 / p)| *
            Real.sqrt (coordSqMean true n ω) ≤ δ / 2 :=
          (mul_le_mul hc1 ((Real.sqrt_le_sqrt hs1).trans_eq hM_sqrt)
            (Real.sqrt_nonneg _) hε.le).trans_eq (by field_simp [hε.ne'])
        have ht2 : |s n ω * (coordPowMean p false n ω) ^ (-(1 / p)) - p ^ (1 / p)| *
            Real.sqrt (coordSqMean false n ω) ≤ δ / 2 :=
          (mul_le_mul hc2 ((Real.sqrt_le_sqrt hs2).trans_eq hM_sqrt)
            (Real.sqrt_nonneg _) hε.le).trans_eq (by field_simp [hε.ne'])
        change δ < |normDist p (n + 1) _ _ - p ^ (1 / p) * Real.sqrt (sampleDiffSqMean n ω)| at hω
        linarith
      · exact Or.inr hgood
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_); rw [hE₀_null, add_zero]
    exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
  have ht0 := tendsto_speedStretched_zero hp0
  have hlimsup_le :
      limsup (fun n ↦ ((speedStretched p n : ℝ) : EReal) * ENNReal.log (lpLDPMeasure5 p
          {ω | δ < dist (scaledSqrtDiffMean p n ω) (normDist p (n + 1)
            (r n ω • radialProj p (gpV2VecFst n ω)) (s n ω • radialProj p (gpV2VecSnd n ω)))}))
        atTop ≤ -(((M - momentRatio p 2) ^ (p / 2) : ℝ) : EReal) := by
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (hae_n n)) (EReal.coe_nonneg.mpr (speedStretched p n).2))).trans
      ((limsup_mul_log_add ht0 (fun n ↦ a1 n + a2 n + a3 n) a4).le.trans ?_)
    rw [limsup_mul_log_add ht0 (fun n ↦ a1 n + a2 n) a3, limsup_mul_log_add ht0 a1 a2,
      hr_bot ε hε, hs_bot ε hε, max_self, max_bot_left]
    exact max_le (limsup_sqMean_tail_le hp1 hp2 true hM_gt)
      (limsup_sqMean_tail_le hp1 hp2 false hM_gt)
  refine hlimsup_le.trans ?_
  rw [← EReal.coe_neg, EReal.coe_le_coe_iff, hM_eq, show K - momentRatio p 2 =
      (max (-B) 1) ^ (2 / p) by dsimp [K]; ring,
    ← Real.rpow_mul (by linarith [le_max_right (-B) 1]),
    show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'], Real.rpow_one]
  linarith [le_max_left (-B) 1]

private def gpV2ScaledPair (p : ℝ) (n : ℕ) (w : ℕ → ℝ × ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  (p ^ (1 / p) • WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (w i.1).1),
   p ^ (1 / p) • WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (w i.1).2))

private lemma measurable_gpV2ScaledPair (p : ℝ) (n : ℕ) : Measurable (gpV2ScaledPair p n) :=
  (((WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp (Measurable.of_eval fun i ↦
    measurable_fst.comp (measurable_pi_apply i.1))).const_smul (p ^ (1 / p))).prodMk
    (((WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp (Measurable.of_eval fun i ↦
      measurable_snd.comp (measurable_pi_apply i.1))).const_smul (p ^ (1 / p)))

private lemma gpV2PairSeq_map_scaledVecPair {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (gpV2PairSeq p).map (gpV2ScaledPair p n) =
      (genGaussianVecMeasure p (n + 1)).prod (genGaussianVecMeasure p (n + 1)) := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp
  have : IsProbabilityMeasure (genGaussianMeasure p) := isProbabilityMeasure_genGaussianMeasure hp
  let c : ℝ := p ^ (1 / p); let ι := Bool × Fin (n + 1)
  let π_g : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ : Fin (n + 1) ↦ genGaussianMeasure p)
  let ξ : ι → (ℕ → ℝ × ℝ) → ℝ := fun j w ↦ c * if j.1 then (w j.2.1).1 else (w j.2.1).2
  have hξ_meas (j : ι) : Measurable (ξ j) := by
    rcases j with ⟨_ | _, i⟩ <;> dsimp [ξ]
    · exact (measurable_const_mul c).comp (measurable_snd.comp (measurable_pi_apply i.1))
    · exact (measurable_const_mul c).comp (measurable_fst.comp (measurable_pi_apply i.1))
  have hpi_eq : (gpV2PairSeq p).map (fun w (j : ι) ↦ ξ j w) =
      Measure.pi (fun _ : ι ↦ genGaussianMeasure p) := by
    symm; refine Measure.pi_eq fun T hT ↦ ?_
    rw [Measure.map_apply (Measurable.of_eval hξ_meas) (MeasurableSet.univ_pi hT)]
    let B (k : ℕ) : Set (ℝ × ℝ) := if hk : k < n + 1 then
      ((fun x : ℝ ↦ c * x) ⁻¹' T (true, ⟨k, hk⟩)) ×ˢ
        ((fun x : ℝ ↦ c * x) ⁻¹' T (false, ⟨k, hk⟩)) else Set.univ
    have hB_meas (k : ℕ) : MeasurableSet (B k) := by
      dsimp [B]; split_ifs
      · exact ((measurable_const_mul c) (hT _)).prod ((measurable_const_mul c) (hT _))
      · exact MeasurableSet.univ
    have hpre : (fun w (j : ι) ↦ ξ j w) ⁻¹' (Set.univ.pi T) = Set.pi (Finset.range (n + 1)) B := by
      ext w; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, B, ξ]
      refine ⟨fun h k hk ↦ ?_, fun h ⟨b, i⟩ ↦ ?_⟩
      · have hk' := Finset.mem_range.mp hk; simp only [hk', ↓reduceDIte, Set.mem_prod, mem_preimage]
        exact ⟨h (true, ⟨k, hk'⟩), h (false, ⟨k, hk'⟩)⟩
      · have hi := h i.1 (Finset.mem_range.mpr i.2)
        simp only [i.2, ↓reduceDIte, Set.mem_prod, mem_preimage] at hi
        cases b <;> [exact hi.2; exact hi.1]
    rw [hpre, Measure.infinitePi_pi _ fun k _ ↦ hB_meas k, ← Fin.prod_univ_eq_prod_range,
      show (∏ i : Fin (n + 1), ((genGaussianV2Measure p).prod (genGaussianV2Measure p)) (B i.1)) =
        ∏ i : Fin (n + 1), genGaussianMeasure p (T (true, i)) *
          genGaussianMeasure p (T (false, i)) from Finset.prod_congr rfl fun i _ ↦ by
        dsimp [B]; simp only [i.2, ↓reduceIte, Measure.prod_prod]
        rw [← Measure.map_apply (measurable_const_mul c) (hT _),
          ← Measure.map_apply (measurable_const_mul c) (hT _), genGaussianV2Measure_map_mul hp],
      Finset.prod_mul_distrib, Fintype.prod_prod_type]
    exact (Fintype.prod_bool fun b ↦ ∏ i : Fin (n + 1), genGaussianMeasure p (T (b, i))).symm
  have hcoord := ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι ↦ genGaussianMeasure p)
    fun _ ↦ measurable_id.aemeasurable
  have hind := (hcoord.indepFun_set _ _ (Set.disjoint_left.mpr fun j h1 h2 ↦ by simp_all)
    fun j ↦ measurable_pi_apply j).comp (Measurable.of_eval fun i ↦ measurable_pi_apply
      (⟨(true, i), rfl⟩ : {j : ι | j.1 = true}))
    (Measurable.of_eval fun i ↦ measurable_pi_apply (⟨(false, i), rfl⟩ : {j : ι | j.1 = false}))
  have hmap_b (b : Bool) : (Measure.pi (fun _ : ι ↦ genGaussianMeasure p)).map
      (fun (w : ι → ℝ) (i : Fin (n + 1)) ↦ w (b, i)) = π_g := by
    rw [(hcoord.precomp (g := fun i : Fin (n + 1) ↦ (b, i)) fun i j h ↦ by
      injection h with _ h').map_fun_eq_pi_map (fun _ ↦ (measurable_pi_apply _).aemeasurable)]
    congr 1; funext i
    simpa [measure_univ] using Measure.pi_map_eval (μ := fun _ : ι ↦ genGaussianMeasure p) (b, i)
  let proj : (ι → ℝ) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
    fun w ↦ (fun i ↦ w (true, i), fun i ↦ w (false, i))
  have hproj : Measurable proj := (Measurable.of_eval fun i ↦ measurable_pi_apply (true, i)).prodMk
    (Measurable.of_eval fun i ↦ measurable_pi_apply (false, i))
  let Φ₁ : (ℕ → ℝ × ℝ) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
    fun w ↦ (fun i ↦ c * (w i.1).1, fun i ↦ c * (w i.1).2)
  have hΦ₁ : Measurable Φ₁ := (Measurable.of_eval fun i ↦ (measurable_const_mul c).comp
    (measurable_fst.comp (measurable_pi_apply i.1))).prodMk (Measurable.of_eval fun i ↦
      (measurable_const_mul c).comp (measurable_snd.comp (measurable_pi_apply i.1)))
  have hpair_pi : (gpV2PairSeq p).map Φ₁ = π_g.prod π_g := by
    have h1 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (Measurable.of_eval fun i ↦ measurable_pi_apply (true, i)).aemeasurable
      (Measurable.of_eval fun i ↦ measurable_pi_apply (false, i)).aemeasurable).mp hind
    rw [hmap_b true, hmap_b false] at h1
    rw [show Φ₁ = proj ∘ (fun w (j : ι) ↦ ξ j w) from by ext w <;> simp [Φ₁, proj, ξ],
      ← Measure.map_map hproj (Measurable.of_eval hξ_meas), hpi_eq]; exact h1
  let e := (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
  have he : Measurable e := WithLp.measurable_toLp 2 _
  rw [show gpV2ScaledPair p n = Prod.map e e ∘ Φ₁ from
      by ext w i <;> simp [gpV2ScaledPair, Φ₁, e, c],
    ← Measure.map_map (he.prodMap he) hΦ₁, hpair_pi, ← Measure.map_prod_map _ _ he he,
    genGaussianVecMeasure_def]

private def gpV2ScaledBlocks (p : ℝ) (n : ℕ) (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
    (ℝ × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × EuclideanSpace ℝ (Fin (n + 1))) :=
  ((ω.1.1, p ^ (1 / p) • gpV2VecFst n ω), (ω.1.2, p ^ (1 / p) • gpV2VecSnd n ω))

private lemma measurable_gpV2ScaledBlocks (p : ℝ) (n : ℕ) : Measurable (gpV2ScaledBlocks p n) :=
  ((measurable_fst.comp measurable_fst).prodMk ((measurable_gpV2VecFst n).const_smul
    (p ^ (1 / p)))).prodMk
    ((measurable_snd.comp measurable_fst).prodMk ((measurable_gpV2VecSnd n).const_smul
      (p ^ (1 / p))))

private lemma lpLDPMeasure5_indep_blocks_scaled {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (lpLDPMeasure5 p).map (gpV2ScaledBlocks p n) =
      (unif01.prod (genGaussianVecMeasure p (n + 1))).prod
        (unif01.prod (genGaussianVecMeasure p (n + 1))) := by
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp
  have : IsProbabilityMeasure unif01 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (genGaussianVecMeasure p (n + 1)) :=
    isProbabilityMeasure_genGaussianVecMeasure hp (n + 1)
  let G := genGaussianVecMeasure p (n + 1)
  let swapMid : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) →
      (ℝ × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × EuclideanSpace ℝ (Fin (n + 1))) :=
    fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hswapMid : Measurable swapMid :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hmid : ((unif01.prod unif01).prod (G.prod G)).map swapMid =
      (unif01.prod G).prod (unif01.prod G) := by
    symm; refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply hswapMid (hs.prod ht), Measure.prod_apply (hswapMid (hs.prod ht)),
      Measure.prod_apply hs, Measure.prod_apply ht]
    simp_rw [fun ab : ℝ × ℝ ↦ show (G.prod G) (Prod.mk ab ⁻¹' (swapMid ⁻¹' (s ×ˢ t))) =
        G (Prod.mk ab.1 ⁻¹' s) * G (Prod.mk ab.2 ⁻¹' t) from by
      rw [show Prod.mk ab ⁻¹' (swapMid ⁻¹' (s ×ˢ t)) = (Prod.mk ab.1 ⁻¹' s) ×ˢ
        (Prod.mk ab.2 ⁻¹' t) from by ext ⟨c, d⟩; simp [swapMid], Measure.prod_prod]]
    exact lintegral_prod_mul (μ := unif01) (ν := unif01)
      (measurable_measure_prodMk_left hs).aemeasurable
      (measurable_measure_prodMk_left ht).aemeasurable
  rw [show gpV2ScaledBlocks p n = swapMid ∘ Prod.map id (gpV2ScaledPair p n) from by
      ext ω <;> simp [gpV2ScaledBlocks, swapMid, gpV2ScaledPair, gpV2VecFst_def, gpV2VecSnd_def],
    ← Measure.map_map hswapMid (measurable_id.prodMap (measurable_gpV2ScaledPair p n)),
    lpLDPMeasure5_def, ← Measure.map_prod_map _ _ measurable_id (measurable_gpV2ScaledPair p n),
    Measure.map_id, gpV2PairSeq_map_scaledVecPair hp n, hmid]

private lemma radialProj_scale_self {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) : radialProj p (p ^ (1 / p) • x) = radialProj p x := by
  have hc : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
  rw [radialProj_def, radialProj_def, lpNorm_smul hp, abs_of_pos hc, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

private lemma lpLDPMeasure5_map_radialProj_pair' {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (lpLDPMeasure5 p).map (fun ω ↦ (radialProj p (gpV2VecFst n ω), radialProj p (gpV2VecSnd n ω))) =
      (coneMeasure p (n + 1)).prod (coneMeasure p (n + 1)) := by
  have : IsProbabilityMeasure (genGaussianVecMeasure p (n + 1)) :=
    isProbabilityMeasure_genGaussianVecMeasure hp (n + 1)
  have hproj_meas := measurable_radialProj p (n + 1)
  rw [show (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
        (radialProj p (gpV2VecFst n ω), radialProj p (gpV2VecSnd n ω))) =
      Prod.map (radialProj p ∘ Prod.snd) (radialProj p ∘ Prod.snd) ∘ gpV2ScaledBlocks p n from by
        ext ω : 1; simp only [Function.comp_apply, Prod.map_apply, gpV2ScaledBlocks]
        exact Prod.ext (radialProj_scale_self hp _).symm (radialProj_scale_self hp _).symm,
    ← Measure.map_map ((hproj_meas.comp measurable_snd).prodMap
      (hproj_meas.comp measurable_snd)) (measurable_gpV2ScaledBlocks p n),
    lpLDPMeasure5_indep_blocks_scaled hp n,
    ← Measure.map_prod_map _ _ (hproj_meas.comp measurable_snd) (hproj_meas.comp measurable_snd),
    ← Measure.map_map hproj_meas measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    schechtman_zinn_sphere hp (Nat.succ_pos n)]

private lemma lpLDPMeasure5_map_ball_pair' {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (lpLDPMeasure5 p).map (fun ω ↦
        ((ω.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecFst n ω),
         (ω.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecSnd n ω))) =
      (lpBallUniformMeasure p (n + 1)).prod (lpBallUniformMeasure p (n + 1)) := by
  have : IsProbabilityMeasure (genGaussianVecMeasure p (n + 1)) :=
    isProbabilityMeasure_genGaussianVecMeasure hp (n + 1)
  have : IsProbabilityMeasure unif01 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let sz : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun q ↦ (q.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p q.2
  have hsz : Measurable sz :=
    (measurable_fst.pow_const _).smul ((measurable_radialProj p (n + 1)).comp measurable_snd)
  rw [show (fun ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
        ((ω.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecFst n ω),
         (ω.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (gpV2VecSnd n ω))) =
      Prod.map sz sz ∘ gpV2ScaledBlocks p n from by
        ext ω : 1; simp only [Function.comp_apply, Prod.map_apply, sz, gpV2ScaledBlocks]
        exact Prod.ext
          (congrArg (fun v ↦ (ω.1.1 ^ ((n + 1 : ℝ)⁻¹)) • v) (radialProj_scale_self hp _).symm)
          (congrArg (fun v ↦ (ω.1.2 ^ ((n + 1 : ℝ)⁻¹)) • v) (radialProj_scale_self hp _).symm),
    ← Measure.map_map (hsz.prodMap hsz) (measurable_gpV2ScaledBlocks p n),
    lpLDPMeasure5_indep_blocks_scaled hp n, ← Measure.map_prod_map _ _ hsz hsz]
  dsimp only [sz]; have hsz_eq := schechtman_zinn_ball hp (Nat.succ_pos n)
  push_cast at hsz_eq; rw [hsz_eq]

private lemma measurable_normDist' (p : ℝ) (n : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      normDist p (n + 1) q.1 q.2) := by
  simp_rw [normDist_def]
  exact measurable_const.mul (continuous_fst.sub continuous_snd).norm.measurable

private def scaledProjDistRV (p : ℝ) (r s : ℕ → ((ℝ × ℝ) × (ℕ → ℝ × ℝ)) → ℝ) (n : ℕ)
    (ω : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : ℝ := normDist p (n + 1) (r n ω • radialProj p (gpV2VecFst n ω))
    (s n ω • radialProj p (gpV2VecSnd n ω))

private lemma hasLDP_scaledProjDist {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (r s : ℕ → ((ℝ × ℝ) × (ℕ → ℝ × ℝ)) → ℝ)
    {μ_pair : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))}
    (hr : ∀ n, Measurable (r n)) (hs : ∀ n, Measurable (s n))
    (hpair : ∀ n, (lpLDPMeasure5 p).map
      (fun ω ↦ (r n ω • radialProj p (gpV2VecFst n ω),
        s n ω • radialProj p (gpV2VecSnd n ω))) = μ_pair n)
    (hr_bot : ∀ ε : ℝ, 0 < ε → limsup (fun n ↦ ((speedStretched p n : ℝ) : EReal) *
      ENNReal.log (lpLDPMeasure5 p {ω | ε < |r n ω * (coordPowMean p true n ω) ^ (-(1 / p)) -
        p ^ (1 / p)|})) atTop = ⊥)
    (hs_bot : ∀ ε : ℝ, 0 < ε → limsup (fun n ↦ ((speedStretched p n : ℝ) : EReal) *
      ENNReal.log (lpLDPMeasure5 p {ω | ε < |s n ω * (coordPowMean p false n ω) ^ (-(1 / p)) -
        p ^ (1 / p)|})) atTop = ⊥) :
    HasLDP atTop (fun n : ℕ ↦ (⟨((n + 1 : ℝ) ^ (p / 2))⁻¹, by positivity⟩ : ℝ≥0))
      (fun n ↦ (μ_pair n).map (fun q ↦ normDist p (n + 1) q.1 q.2)) (lpLessTwoRate p) := by
  obtain ⟨hldp, hgood⟩ := ldp_and_good_scaled_sqrt_T_n hp1 hp2
  have hZ (n : ℕ) : Measurable (scaledProjDistRV p r s n) := by
    rw [show scaledProjDistRV p r s n = fun ω ↦ (n + 1 : ℝ) ^ (1 / p - 1 / 2) *
        ‖r n ω • radialProj p (gpV2VecFst n ω) - s n ω • radialProj p (gpV2VecSnd n ω)‖ from
      funext fun ω ↦ by simp only [scaledProjDistRV, normDist_def, Nat.cast_add, Nat.cast_one]]
    exact measurable_const.mul (((hr n).smul ((measurable_radialProj p (n + 1)).comp
      (measurable_gpV2VecFst n))).sub ((hs n).smul
        ((measurable_radialProj p (n + 1)).comp (measurable_gpV2VecSnd n)))).norm
  have hmap (n : ℕ) : (lpLDPMeasure5 p).map (scaledProjDistRV p r s n) =
      (μ_pair n).map (fun q ↦ normDist p (n + 1) q.1 q.2) := by
    let g : ((ℝ × ℝ) × (ℕ → ℝ × ℝ)) →
        EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
      fun ω ↦ (r n ω • radialProj p (gpV2VecFst n ω), s n ω • radialProj p (gpV2VecSnd n ω))
    have hg : Measurable g :=
      ((hr n).smul ((measurable_radialProj p (n + 1)).comp (measurable_gpV2VecFst n))).prodMk
        ((hs n).smul ((measurable_radialProj p (n + 1)).comp (measurable_gpV2VecSnd n)))
    rw [show scaledProjDistRV p r s n = (fun q ↦ normDist p (n + 1) q.1 q.2) ∘ g from rfl,
      ← Measure.map_map (measurable_normDist' p n) hg, hpair n]
  have heq := areExponentiallyEquivalent_of_coeff_bounds hp1 hp2 hr_bot hs_bot
  have hZ_ldp := ldp_of_exponentially_equivalent (tendsto_speedStretched_zero (by linarith))
    (measurable_scaledSqrtDiffMean p) hZ heq hgood hldp
  refine ⟨hZ_ldp.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · have h := hZ_ldp.lower_bound G hG; simp_rw [hmap] at h; exact h
  · have h := hZ_ldp.upper_bound F hF; simp_rw [hmap] at h; exact h

/-- **Boundary case of Theorem 1.5** (`20261026_distance.tex`, Theorem `ThmLDPpless2`, lines
309–325 and 1460–1672): for $1 \le p < 2$, the normalized Euclidean distances between two
independent cone-random points on $\partial B_p^{n+1}$ satisfy an LDP on $\mathbb{R}$ with speed
$(n + 1)^{p / 2}$ and good rate function `lpLessTwoRate p`. -/
theorem hasLDP_lpSphere_dist_less_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    HasLDP atTop (fun n : ℕ ↦ (⟨((n + 1 : ℝ) ^ (p / 2))⁻¹, by positivity⟩ : ℝ≥0))
      (fun n ↦ ((coneMeasure p (n + 1)).prod (coneMeasure p (n + 1))).map
        (fun q ↦ normDist p (n + 1) q.1 q.2))
      (lpLessTwoRate p) := hasLDP_scaledProjDist hp1 hp2 (fun _ _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun n ↦ by simpa only [one_smul] using lpLDPMeasure5_map_radialProj_pair' hp1 n)
    (fun _ hε ↦ by simpa only [one_mul] using limsup_normalizer_err_eq_bot hp1 hp2 true hε)
    (fun _ hε ↦ by simpa only [one_mul] using limsup_normalizer_err_eq_bot hp1 hp2 false hε)

/-- **Solid-ball case of Theorem 1.5** (`20261026_distance.tex`, Theorem `ThmLDPpless2`, lines
309–325 and 1460–1672): for $1 \le p < 2$, the normalized Euclidean distances between two
independent uniform points in $B_p^{n+1}$ satisfy an LDP on $\mathbb{R}$ with speed
$(n + 1)^{p / 2}$ and good rate function `lpLessTwoRate p`. -/
theorem hasLDP_lpBall_dist_less_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    HasLDP atTop (fun n : ℕ ↦ (⟨((n + 1 : ℝ) ^ (p / 2))⁻¹, by positivity⟩ : ℝ≥0))
      (fun n ↦ ((lpBallUniformMeasure p (n + 1)).prod (lpBallUniformMeasure p (n + 1))).map
        (fun q ↦ normDist p (n + 1) q.1 q.2))
      (lpLessTwoRate p) := hasLDP_scaledProjDist hp1 hp2
    (fun n ω ↦ ω.1.1 ^ ((n + 1 : ℝ)⁻¹)) (fun n ω ↦ ω.1.2 ^ ((n + 1 : ℝ)⁻¹))
    (fun _ ↦ (measurable_fst.comp measurable_fst).pow_const _)
    (fun _ ↦ (measurable_snd.comp measurable_fst).pow_const _)
    (fun n ↦ lpLDPMeasure5_map_ball_pair' hp1 n)
    (fun _ hε ↦ limsup_radial_normalizer_err_eq_bot hp1 hp2 true hε)
    (fun _ hε ↦ limsup_radial_normalizer_err_eq_bot hp1 hp2 false hε)

end MainLDP

end Papers.arxiv_2512_24367

