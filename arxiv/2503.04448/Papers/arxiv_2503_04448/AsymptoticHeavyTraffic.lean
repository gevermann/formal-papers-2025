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

public import Papers.arxiv_2503_04448.BatchSojourn
public import Papers.arxiv_2503_04448.HeavyTrafficSpread
public import Papers.arxiv_2503_04448.TimeToDelivery
public import Papers.arxiv_2503_04448.Witnesses

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2503_04448.CircleTransforms
import all Papers.arxiv_2503_04448.Witnesses

/-!
# Heavy-Traffic Performance Limits and Policy Comparison under Exhaustive Polling

Unconditional heavy-traffic limit theorem (`Theorem 14` / `main.tex` lines 1105–1182) for the
scaled exhaustive mean batch sojourn time $(1 - \rho)\mathbb{E}[S^B]$ and mean time to delivery
$(1 - \rho)\mathbb{E}[D]$, heavy-traffic comparisons between globally gated and exhaustive polling
(Remark `rem:heavy_comp`, `main.tex` lines 1183–1196), and the erratum counterexample separating
the printed delivery comparison formula from the repaired limit for Tim Engels, Ivo Adan, Onno
Boxma, and Jacques Resing, *Polling on a circle with non-uniform batch arrivals*
(`arXiv:2503.04448`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle`:
  `tendsto_heavyTraffic_meanEXBatchSojourn` and `tendsto_heavyTraffic_meanEXDelivery`
  (unconditional heavy-traffic limits under exhaustive polling);
  `tendsto_heavyTraffic_meanGGBatchSojourn_sub_meanEXBatchSojourn` and
  `tendsto_heavyTraffic_meanGGDelivery_sub_meanEXDelivery` (globally gated vs exhaustive
  comparisons);
  `printedHeavyCompDeliveryDiff`, `heavyTraffic_delivery_diff_lt_printed`,
  `not_tendsto_heavyTraffic_printedHeavyCompDeliveryDiff` (universal erratum separation).
* `Papers.«arxiv-2503.04448».uniformSingleCircle_heavyTraffic_delivery_diff`,
  `exists_pollingCircle_rem_heavy_comp_printed_counterexample`: concrete separation witness
  (`1 / 4` vs `3 / 8`) on `uniformSingleCircle`.

## Source correspondence

* Section 7.2 (`main.tex`, lines 1103–1182): heavy-traffic theorem
  for $\mathbb{E}[S^B]$ and $\mathbb{E}[D]$ under exhaustive service.
* Remark `rem:heavy_comp` (`main.tex`, lines 1183–1196): globally gated vs exhaustive comparison.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section Helpers

private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1
private abbrev unitSq : Set (ℝ × ℝ) := I01 ×ˢ I01
private lemma zero_mem_I01 : (0 : ℝ) ∈ I01 := ⟨le_rfl, zero_le_one⟩
private lemma one_mem_I01 : (1 : ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩
private lemma mem_I01_of_uIcc {x : ℝ} (hx : x ∈ Set.uIcc (0 : ℝ) 1) : x ∈ I01 :=
  show x ∈ Set.Icc (0 : ℝ) 1 from Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx
private lemma intervalIntegrable_of_mem_Icc {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) : IntervalIntegrable g volume a b :=
  hg.mono_set (Set.uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))
private lemma integral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Set.Icc a b, g x = ∫ x in a..b, g x :=
  integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le hab).symm
private lemma measurable_ind_Icc_of_eq {g gm : ℝ → ℝ} (hgm : Measurable gm)
    (heq : ∀ u ∈ I01, g u = gm u) : Measurable (I01.indicator g) :=
  (Set.indicator_congr heq).symm ▸ hgm.indicator measurableSet_Icc
private lemma measurable_ind_Icc2_of_eq {K : ℝ → ℝ → ℝ} {Km : ℝ × ℝ → ℝ} (hKm : Measurable Km)
    (heq : ∀ u ∈ I01, ∀ v ∈ I01, K u v = Km (u, v)) :
    Measurable (unitSq.indicator (Function.uncurry K)) :=
  (Set.indicator_congr (s := unitSq) (f := Function.uncurry K) fun _ h ↦
    heq _ h.1 _ h.2).symm ▸ hKm.indicator (measurableSet_Icc.prod measurableSet_Icc)
private lemma abs_integral_le_integral_abs {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| := by
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume) hab
private lemma abs_integral_01_le_of_le {C : ℝ} {f : ℝ → ℝ}
    (hbd : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖f x‖ ≤ C) : |∫ x in (0 : ℝ)..1, f x| ≤ C := by
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbd
private lemma abs_integral_01_mul_exp_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {w : ℝ → ℝ}
    (hw : ∀ x ∈ I01, |w x| ≤ 1) : |∫ x in (0 : ℝ)..1, w x * Real.exp (ρ * x)| ≤ Real.exp 1 :=
  abs_integral_01_le_of_le fun x hx ↦ by
    have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hw x ⟨hx'.1.le, hx'.2⟩) (Real.exp_le_exp.mpr
      ((mul_le_of_le_one_right hρ0 hx'.2).trans hρ1)) (Real.exp_pos _).le zero_le_one).trans_eq
      (one_mul _)

private def BddMeas1 (g : ℝ → ℝ) : Prop :=
  Measurable (I01.indicator g) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ I01, |g u| ≤ C

private lemma BddMeas1.congr_Icc {g h : ℝ → ℝ} (hg : BddMeas1 g) (heq : ∀ u ∈ I01, g u = h u) :
    BddMeas1 h := let ⟨C, h0, hC⟩ := hg.2
  ⟨measurable_ind_Icc_of_eq hg.1 fun u hu ↦ by rw [Set.indicator_of_mem hu, heq u hu],
    C, h0, fun u hu ↦ heq u hu ▸ hC u hu⟩
private lemma BddMeas1.const (c : ℝ) : BddMeas1 (fun _ ↦ c) :=
  ⟨measurable_const.indicator measurableSet_Icc, |c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩
private lemma BddMeas1.add {g h : ℝ → ℝ} (hg : BddMeas1 g) (hh : BddMeas1 h) :
    BddMeas1 (fun u ↦ g u + h u) := let ⟨Cg, h0g, hCg⟩ := hg.2; let ⟨Ch, h0h, hCh⟩ := hh.2
  ⟨(Set.indicator_add I01 g h).symm ▸ hg.1.add hh.1, Cg + Ch, add_nonneg h0g h0h,
    fun u hu ↦ (abs_add_le _ _).trans (add_le_add (hCg u hu) (hCh u hu))⟩
private lemma BddMeas1.mul {g h : ℝ → ℝ} (hg : BddMeas1 g) (hh : BddMeas1 h) :
    BddMeas1 (fun u ↦ g u * h u) := let ⟨Cg, h0g, hCg⟩ := hg.2; let ⟨Ch, h0h, hCh⟩ := hh.2
  ⟨(Set.indicator_mul I01 g h).symm ▸ hg.1.mul hh.1, Cg * Ch, mul_nonneg h0g h0h,
    fun u hu ↦ abs_mul (g u) (h u) ▸ mul_le_mul (hCg u hu) (hCh u hu) (abs_nonneg _) h0g⟩
private lemma BddMeas1.smul (c : ℝ) {g : ℝ → ℝ} (hg : BddMeas1 g) :
    BddMeas1 (fun u ↦ c * g u) := (BddMeas1.const c).mul hg
private lemma BddMeas1.sub {g h : ℝ → ℝ} (hg : BddMeas1 g) (hh : BddMeas1 h) :
    BddMeas1 (fun u ↦ g u - h u) := (hg.add (hh.smul (-1))).congr_Icc fun _ _ ↦ by ring
private lemma BddMeas1.abs {g : ℝ → ℝ} (hg : BddMeas1 g) : BddMeas1 (fun u ↦ |g u|) :=
  let ⟨C, h0, hC⟩ := hg.2
  ⟨measurable_ind_Icc_of_eq (continuous_abs.measurable.comp hg.1) fun _ hu ↦ by
      rw [Function.comp_apply, Set.indicator_of_mem hu],
    C, h0, fun u hu ↦ by simpa only [abs_abs] using hC u hu⟩
private lemma BddMeas1.intervalIntegrable {g : ℝ → ℝ} (hg : BddMeas1 g) :
    IntervalIntegrable g volume 0 1 := let ⟨C, _, hC⟩ := hg.2
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ⟨hg.1.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Icc).mono fun _ hu ↦
        Set.indicator_of_mem hu g) |>.mono_set Ioc_subset_Icc_self,
      HasFiniteIntegral.of_bounded (C := C)
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hC u (Ioc_subset_Icc_self hu))⟩
private lemma bm1_comp_continuousOn {g F : ℝ → ℝ} (hg : BddMeas1 g)
    (hg01 : ∀ u ∈ I01, g u ∈ I01) (hF : ContinuousOn F I01) : BddMeas1 (fun u ↦ F (g u)) := by
  let cl : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hFc : Continuous fun t ↦ F (cl t) := hF.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hcl : ∀ u ∈ I01, cl (I01.indicator g u) = g u := fun u hu ↦ by
    rw [Set.indicator_of_mem hu]; simp [cl, min_eq_right (hg01 u hu).2, max_eq_right (hg01 u hu).1]
  exact BddMeas1.congr_Icc (⟨(hFc.measurable.comp hg.1).indicator measurableSet_Icc, max 0 C,
    le_max_left _ _, fun u hu ↦ by
      dsimp only [Function.comp_apply]; rw [hcl u hu]
      exact (Real.norm_eq_abs _ ▸ hC (g u) (hg01 u hu)).trans (le_max_right _ _)⟩ :
    BddMeas1 _) fun u hu ↦ congrArg F (hcl u hu)

private lemma BddMeasIcc2.meas {K : ℝ → ℝ → ℝ} (hK : BddMeasIcc2 K) :
    Measurable (unitSq.indicator (Function.uncurry K)) := ((bddMeasIcc2_iff K).mp hK).1
private lemma BddMeasIcc2.nonneg_bound {K : ℝ → ℝ → ℝ} (hK : BddMeasIcc2 K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ I01, ∀ v ∈ I01, |K u v| ≤ C :=
  let ⟨_, C, hC⟩ := (bddMeasIcc2_iff K).mp hK
  ⟨max 0 C, le_max_left _ _, fun u hu v hv ↦ (hC u hu v hv).trans (le_max_right _ _)⟩
private lemma BddMeasIcc2.congr_Icc {K L : ℝ → ℝ → ℝ} (hK : BddMeasIcc2 K)
    (heq : ∀ u ∈ I01, ∀ v ∈ I01, K u v = L u v) : BddMeasIcc2 L :=
  let ⟨hm, C, hC⟩ := (bddMeasIcc2_iff K).mp hK
  (bddMeasIcc2_iff L).mpr ⟨measurable_ind_Icc2_of_eq hm fun u hu v hv ↦ by
      simp only [Set.indicator_of_mem (Set.mk_mem_prod hu hv), Function.uncurry, heq u hu v hv],
    C, fun u hu v hv ↦ heq u hu v hv ▸ hC u hu v hv⟩
private lemma BddMeasIcc2.mul {F G : ℝ → ℝ → ℝ} (hF : BddMeasIcc2 F) (hG : BddMeasIcc2 G) :
    BddMeasIcc2 (fun u v ↦ F u v * G u v) :=
  let ⟨CF, h0F, hCF⟩ := hF.nonneg_bound; let ⟨CG, _, hCG⟩ := hG.nonneg_bound
  (bddMeasIcc2_iff _).mpr ⟨(Set.indicator_mul unitSq (Function.uncurry F)
      (Function.uncurry G)).symm ▸ hF.meas.mul hG.meas,
    CF * CG, fun u hu v hv ↦ abs_mul (F u v) (G u v) ▸
      mul_le_mul (hCF u hu v hv) (hCG u hu v hv) (abs_nonneg _) h0F⟩
private lemma BddMeas1.fst {g : ℝ → ℝ} (hg : BddMeas1 g) : BddMeasIcc2 (fun u _ ↦ g u) :=
  let ⟨C, _, hC⟩ := hg.2
  (bddMeasIcc2_iff _).mpr ⟨measurable_ind_Icc2_of_eq (hg.1.comp measurable_fst) fun _ hu _ _ ↦
    by simp [hu], C, fun u hu _ _ ↦ hC u hu⟩
private lemma BddMeasIcc2.slice_left {K : ℝ → ℝ → ℝ} (hK : BddMeasIcc2 K) {v : ℝ} (hv : v ∈ I01) :
    BddMeas1 (fun u ↦ K u v) := let ⟨C, h0, hC⟩ := hK.nonneg_bound
  ⟨measurable_ind_Icc_of_eq (hK.meas.comp (measurable_id.prodMk (measurable_const (a := v))))
      fun u hu ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [Set.indicator_of_mem (Set.mk_mem_prod hu hv)]; rfl,
    C, h0, fun u hu ↦ hC u hu v hv⟩
private lemma bm1_slice_sub {K : ℝ → ℝ → ℝ} (hK : BddMeasIcc2 K) {a b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (ha01 : ∀ u ∈ I01, a u ∈ I01)
    (hb01 : ∀ u ∈ I01, b u ∈ I01) (hab : ∀ u ∈ I01, a u ≤ b u) :
    BddMeas1 (fun u ↦ ∫ z in a u..b u, K z u) := by
  obtain ⟨C, hC0, hC⟩ := hK.nonneg_bound
  have hPm : MeasurableSet {p : ℝ × ℝ | a p.1 ≤ p.2 ∧ p.2 ≤ b p.1} :=
    (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  let G : ℝ × ℝ → ℝ := fun p ↦ if a p.1 ≤ p.2 ∧ p.2 ≤ b p.1 then
    unitSq.indicator (Function.uncurry K) (p.2, p.1) else 0
  have hGm : Measurable G :=
    (hK.meas.comp (measurable_snd.prodMk measurable_fst)).ite hPm measurable_const
  have _ : IsFiniteMeasure (volume.restrict I01) := ⟨by simp [I01, Real.volume_Icc]⟩
  have hi : ∀ u ∈ I01, (∫ z, G (u, z) ∂(volume.restrict I01)) = ∫ z in a u..b u, K z u := by
    intro u hu
    rw [← integral_Icc_eq_interval (hab u hu), show (fun z ↦ G (u, z)) =
        (Set.Icc (a u) (b u)).indicator (fun z ↦ unitSq.indicator (Function.uncurry K) (z, u))
        from funext fun z ↦ by dsimp only [G]; by_cases h : a u ≤ z ∧ z ≤ b u <;> simp [h],
      setIntegral_indicator measurableSet_Icc, show I01 ∩ Set.Icc (a u) (b u) =
        Set.Icc (a u) (b u) from Set.inter_eq_right.mpr fun _ hz ↦
        ⟨(ha01 u hu).1.trans hz.1, hz.2.trans (hb01 u hu).2⟩]
    exact setIntegral_congr_fun measurableSet_Icc fun z hz ↦ by
      rw [Set.indicator_of_mem (Set.mk_mem_prod
        (⟨(ha01 u hu).1.trans hz.1, hz.2.trans (hb01 u hu).2⟩ : z ∈ I01) hu)]; rfl
  refine BddMeas1.congr_Icc (⟨(hGm.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict I01)).measurable.indicator measurableSet_Icc, C, hC0, fun u hu ↦ by
        dsimp only; rw [hi u hu]
        have hba : b u - a u ≤ 1 := by linarith [(ha01 u hu).1, (hb01 u hu).2]
        exact (abs_integral_le_integral_abs (hab u hu) _).trans ((intervalIntegral.integral_mono_on
          (hab u hu) (intervalIntegrable_of_mem_Icc (ha01 u hu) (hb01 u hu)
            (hK.slice_left hu).intervalIntegrable).norm (intervalIntegrable_const (c := C))
          fun z hz ↦ (Real.norm_eq_abs _ ▸ hC z ⟨(ha01 u hu).1.trans hz.1,
            hz.2.trans (hb01 u hu).2⟩ u hu)).trans (by
          rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [hba, hC0]))⟩ :
    BddMeas1 (fun u ↦ ∫ z, G (u, z) ∂(volume.restrict I01))) hi

private def arcMem (x u y : ℝ) : Prop := (x ≤ y ∧ x ≤ u ∧ u ≤ y) ∨ (y < x ∧ (x ≤ u ∨ u ≤ y))
private lemma circleIntegral_congr_arc_ne {u x : ℝ} (hu : u ∈ I01) (hx : x ∈ I01) {g h : ℝ → ℝ}
    (hgh : ∀ y ∈ I01, arcMem u y x → y ≠ u → g y = h y) :
    circleIntegral u x g = circleIntegral u x h := by
  rw [circleIntegral_def, circleIntegral_def]; split_ifs with hux
  · rw [intervalIntegral.integral_of_le hux, intervalIntegral.integral_of_le hux]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
      hgh y ⟨hu.1.trans hy.1.le, hy.2.trans hx.2⟩ (Or.inl ⟨hux, hy.1.le, hy.2⟩) (ne_of_gt hy.1)
  · have hxu : x < u := lt_of_not_ge hux
    congr 1 <;> rw [intervalIntegral.integral_of_le (by first | exact hu.2 | exact hx.1),
      intervalIntegral.integral_of_le (by first | exact hu.2 | exact hx.1)] <;>
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    · exact hgh y ⟨hu.1.trans hy.1.le, hy.2⟩ (Or.inr ⟨hxu, Or.inl hy.1.le⟩) (ne_of_gt hy.1)
    · exact hgh y ⟨hy.1.le, hy.2.trans hx.2⟩ (Or.inr ⟨hxu, Or.inr hy.2⟩)
        (ne_of_lt (hy.2.trans_lt hxu))

private lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp b - Real.exp a| ≤ |b - a| * Real.exp M := by
  have hlt {x y : ℝ} (hxy : x < y) (hy : y ≤ M) :
      |Real.exp y - Real.exp x| ≤ |y - x| * Real.exp M := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hxy
      Real.continuous_exp.continuousOn fun t _ ↦ Real.hasDerivAt_exp t
    have hdiff : Real.exp y - Real.exp x = (y - x) * Real.exp c := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'; field_simp [hne] at hslope; linarith
    rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos c)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hc.2.le.trans hy)) (abs_nonneg _)
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt hab hb
  · simp
  · rw [abs_sub_comm, abs_sub_comm b a]; exact hlt hba ha

private lemma continuousOn_primitive_01 {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun η ↦ ∫ ζ in (0 : ℝ)..η, f ζ) I01 := by
  simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
    intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
      hf.continuousOn.integrableOn_uIcc

private lemma continuousOn_weighted_primitive_0 {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun η ↦ ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * g ζ) I01 := by
  refine ((continuousOn_primitive_01 (continuous_id.mul hg)).add (((continuousOn_const
    (c := (1 : ℝ))).sub continuousOn_id).mul (continuousOn_primitive_01 hg))).congr fun η _ ↦ ?_
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((by fun_prop :
    Continuous fun ζ ↦ ζ * g ζ).intervalIntegrable (μ := volume) 0 η)
    ((hg.const_mul (1 - η)).intervalIntegrable (μ := volume) 0 η)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma continuousOn_weighted_primitive_1 {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun η ↦ ∫ ζ in η..1, (ζ - η) * g ζ) I01 := by
  refine (((continuousOn_const (c := ∫ ζ in (0 : ℝ)..1, ζ * g ζ)).sub
      (continuousOn_primitive_01 (continuous_id.mul hg))).sub (continuousOn_id.mul
    ((continuousOn_const (c := ∫ ζ in (0 : ℝ)..1, g ζ)).sub (continuousOn_primitive_01 hg)))).congr
    fun η _ ↦ ?_
  dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]
  have ha1 := intervalIntegral.integral_add_adjacent_intervals
    ((by fun_prop : Continuous fun ζ ↦ ζ * g ζ).intervalIntegrable (μ := volume) 0 η)
    ((by fun_prop : Continuous fun ζ ↦ ζ * g ζ).intervalIntegrable (μ := volume) η 1)
  have ha2 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 η) (hg.intervalIntegrable (μ := volume) η 1)
  rw [← ha1, ← ha2, add_sub_cancel_left, add_sub_cancel_left, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous fun ζ ↦
      ζ * g ζ).intervalIntegrable (μ := volume) η 1)
    ((hg.const_mul η).intervalIntegrable (μ := volume) η 1)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma tendsto_abs_zero_of_bound {f b : ℝ → ℝ} {x₀ : ℝ}
    (hb : Tendsto b (𝓝[<] x₀) (𝓝 0)) (hle : ∀ x : ℝ, |f x| ≤ b x) :
    Tendsto f (𝓝[<] x₀) (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun x ↦ by simpa only [sub_zero, Real.norm_eq_abs] using hle x) hb

private def nextCycleKer (ρ t : ℝ) : ℝ :=
  Real.exp (ρ * t + ρ) - ρ * t * Real.exp (ρ * t)

end Helpers

namespace PollingCircle

section ModelHelpers

private lemma piCirc_le_one (pc : PollingCircle) {u v : ℝ} (hu : u ∈ I01) (hv : v ∈ I01) :
    circleIntegral u v pc.pi ≤ 1 :=
  (circleIntegral_le_integral_zero_one hu hv pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
    pc.hpi_int
private lemma tailPi_mem_I01 (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01) : pc.tailPi u ∈ I01 :=
  ⟨pc.tailPi_nonneg hu, pc.tailPi_le_one hu⟩
private lemma withRate_tailPi (pc : PollingCircle) (lam' x : ℝ) :
    (pc.withRate lam').tailPi x = pc.tailPi x := by rw [tailPi_def, withRate_pi, ← tailPi_def]
private lemma bm1_pi (pc : PollingCircle) : BddMeas1 pc.pi :=
  let ⟨M, hM0, hM⟩ := pc.abs_pi_bdd; ⟨pc.hpi_meas.indicator measurableSet_Icc, M, hM0, hM⟩
private lemma bm1_serverDensity (pc : PollingCircle) : BddMeas1 pc.serverDensity :=
  ((pc.bm1_pi.smul pc.rho).add (BddMeas1.const (1 - pc.rho))).congr_Icc
    fun u _ ↦ (pc.serverDensity_def u).symm
private lemma bm1_arrivalCDF (pc : PollingCircle) : BddMeas1 pc.arrivalCDF :=
  ⟨pc.monotone_arrivalCDF.measurable.indicator measurableSet_Icc, 1, zero_le_one, fun z _ ↦ by
    rw [abs_of_nonneg (pc.arrivalCDF_nonneg z)]; exact pc.arrivalCDF_le_one z⟩
private lemma bm1_tailPi (pc : PollingCircle) : BddMeas1 pc.tailPi :=
  ((BddMeas1.const 1).sub pc.bm1_arrivalCDF).congr_Icc fun _ hx ↦ by
    rw [pc.tailPi_def, pc.arrivalCDF_eq_integral hx]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc zero_mem_I01 hx pc.pi_intervalIntegrable)
      (intervalIntegrable_of_mem_Icc hx one_mem_I01 pc.pi_intervalIntegrable), pc.hpi_int]
private lemma bm1_comp_tailPi (pc : PollingCircle) {F : ℝ → ℝ} (hF : ContinuousOn F I01) :
    BddMeas1 (fun u ↦ F (pc.tailPi u)) :=
  bm1_comp_continuousOn pc.bm1_tailPi (fun _ hu ↦ pc.tailPi_mem_I01 hu) hF
private lemma bm2_piCirc (pc : PollingCircle) :
    BddMeasIcc2 (fun u v ↦ circleIntegral u v pc.pi) :=
  (bddMeasIcc2_iff _).mpr ⟨measurable_indicator_circleIntegral pc.pi_intervalIntegrable, 1,
    fun _ hu _ hv ↦ (abs_of_nonneg (circleIntegral_nonneg hu hv pc.hpi_nonneg)).symm ▸
      pc.piCirc_le_one hu hv⟩
private lemma continuousOn_pgfK (pc : PollingCircle) : ContinuousOn pc.pgfK I01 :=
  fun _ hw ↦ (pc.hasDerivWithinAt_pgfK hw).continuousWithinAt
private lemma bm2_gDiff (q : PollingCircle) :
    BddMeasIcc2 (fun z u ↦ (1 - q.rho) * (q.gKSolution z u - q.gKUniformCoupled z u)) :=
  (q.bddMeasIcc2_gKSolution.sub q.bddMeasIcc2_gKUniformCoupled).const_mul (1 - q.rho)
private lemma bm2_piCirc_tail (q : PollingCircle) {F : ℝ → ℝ} (hF : Continuous F) :
    BddMeasIcc2 (fun z u ↦ q.pi z * circleIntegral z u q.pi * F (q.tailPi z)) :=
  (q.bm1_pi.fst.mul q.bm2_piCirc).mul (q.bm1_comp_tailPi hF.continuousOn).fst
private lemma bm2_gDiff_tail (q : PollingCircle) {F : ℝ → ℝ} (hF : Continuous F) :
    BddMeasIcc2 (fun z u ↦ q.pi z * ((1 - q.rho) * (q.gKSolution z u - q.gKUniformCoupled z u)) *
      q.meanService * F (q.tailPi z)) :=
  (((q.bm1_pi.fst.mul q.bm2_gDiff).const_mul q.meanService).mul
    (q.bm1_comp_tailPi hF.continuousOn).fst).congr_Icc fun _ _ _ _ ↦ by ring
private lemma pgfK_abs_le_one (pc : PollingCircle) {η : ℝ} (hη : η ∈ I01) : |pc.pgfK η| ≤ 1 := by
  rw [abs_of_nonneg (pc.pgfK_nonneg hη.1)]
  exact pc.pgfK_le_one (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩)
private lemma one_sub_pgfK_abs_le_one (pc : PollingCircle) {η : ℝ} (hη : η ∈ I01) :
    |1 - pc.pgfK η| ≤ 1 := by
  have hp1 := pc.pgfK_le_one (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hp1)]; linarith [pc.pgfK_nonneg hη.1]

private lemma circleIntegral_pi_symm_arc (pc : PollingCircle) {u x y : ℝ}
    (hu : u ∈ I01) (hx : x ∈ I01) (hy : y ∈ I01) (harc : arcMem u y x) (hyu : y ≠ u) :
    circleIntegral y u pc.pi = circleIntegral y x pc.pi + (1 - circleIntegral u x pc.pi) := by
  have hs := circleIntegral_split_of_mem hu hy hx ((circleDist_add_eq_iff u y x).mpr harc)
    pc.pi_intervalIntegrable
  have hsym := circleIntegral_add_symm hu hy hyu.symm pc.pi_intervalIntegrable
  rw [pc.hpi_int] at hsym; linarith

private lemma circleIntegral_pi_eq_tailPi (pc : PollingCircle) {z u : ℝ}
    (hz : z ∈ I01) (hu : u ∈ I01) :
    circleIntegral z u pc.pi =
      if z ≤ u then pc.tailPi z - pc.tailPi u else 1 + pc.tailPi z - pc.tailPi u := by
  have hsub {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01) :
      ∫ x in a..b, pc.pi x = pc.tailPi a - pc.tailPi b := by
    simp_rw [pc.tailPi_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc ha hb pc.pi_intervalIntegrable)
      (intervalIntegrable_of_mem_Icc hb one_mem_I01 pc.pi_intervalIntegrable)]
  by_cases hzu : z ≤ u
  · simp only [hzu, ↓reduceIte, circleIntegral_of_le hzu, hsub hz hu]
  · simp only [hzu, ↓reduceIte, circleIntegral_of_lt (lt_of_not_ge hzu)]
    rw [hsub hz one_mem_I01, hsub zero_mem_I01 hu, pc.tailPi_one, pc.tailPi_zero]; ring

private lemma integral_u_one_pi_mul_circleIntegral_comp (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01)
    {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ z in u..1, pc.pi z * circleIntegral z u pc.pi * F (pc.tailPi z) =
      ∫ ζ in (0 : ℝ)..(pc.tailPi u), (ζ + (1 - pc.tailPi u)) * F ζ := by
  let a := pc.tailPi u
  have hF' : Continuous fun ζ ↦ (ζ + (1 - a)) * F ζ := by fun_prop
  trans ∫ z in u..1, pc.pi z * ((pc.tailPi z + (1 - a)) * F (pc.tailPi z))
  · rw [intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_of_le hu.2]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    rw [pc.circleIntegral_pi_eq_tailPi ⟨hu.1.trans hz.1.le, hz.2⟩ hu]
    simp only [not_le.mpr hz.1, ↓reduceIte]; dsimp only [a]; ring
  change _ = ∫ ζ in (0 : ℝ)..a, (ζ + (1 - a)) * F ζ
  simp_rw [pc.tailPi_def]
  rw [pc.intervalIntegral_pi_mul_comp_tail hu one_mem_I01 hu.2 hF'.continuousOn,
    intervalIntegral.integral_same, ← pc.tailPi_def]

private lemma integral_zero_u_pi_mul_circleIntegral_comp (pc : PollingCircle) {u : ℝ} (hu : u ∈ I01)
    {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ z in (0 : ℝ)..u, pc.pi z * circleIntegral z u pc.pi * F (pc.tailPi z) =
      ∫ ζ in (pc.tailPi u)..1, (ζ - pc.tailPi u) * F ζ := by
  let a := pc.tailPi u
  have hF' : Continuous fun ζ ↦ (ζ - a) * F ζ := by fun_prop
  trans ∫ z in (0 : ℝ)..u, pc.pi z * ((pc.tailPi z - a) * F (pc.tailPi z))
  · refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hu.1] at hz; rw [pc.circleIntegral_pi_eq_tailPi ⟨hz.1, hz.2.trans hu.2⟩ hu]
    simp only [hz.2, ↓reduceIte]; dsimp only [a]; ring
  change _ = ∫ ζ in a..1, (ζ - a) * F ζ
  simp_rw [pc.tailPi_def]
  rw [pc.intervalIntegral_pi_mul_comp_tail zero_mem_I01 hu hu.1 hF'.continuousOn,
    ← pc.tailPi_def, pc.hpi_int]

private lemma one_sub_rho_mul_gKUniformCoupled_eq (q : PollingCircle) (x y : ℝ) :
    (1 - q.rho) * q.gKUniformCoupled x y =
      q.pi y * q.rho * (q.secondFactBatch / q.meanBatch) * circleIntegral x y q.pi := by
  rw [q.gKUniformCoupled_def]; field_simp [q.one_sub_rho_pos.ne']

private lemma abs_one_sub_rho_mul_g_diff_le (q : PollingCircle) {x y : ℝ}
    (hx : x ∈ I01) (hy : y ∈ I01) :
    |(1 - q.rho) * (q.gKSolution x y - q.gKUniformCoupled x y)| ≤
      2 * q.pi y * (q.secondFactBatch / q.meanBatch) * (1 - q.rho) := by
  rw [abs_mul, abs_of_pos q.one_sub_rho_pos]
  have hr0 : 0 ≤ q.secondFactBatch / q.meanBatch :=
    div_nonneg q.secondFactBatch_nonneg q.meanBatch_pos.le
  have h1 := mul_le_mul_of_nonneg_left (q.abs_gKSolution_sub_gKUniformCoupled_le hx hy)
    q.one_sub_rho_pos.le
  have h2 : (1 + q.rho) * q.pi y * (q.rho * q.secondFactBatch / q.meanBatch) ≤
      2 * q.pi y * (q.secondFactBatch / q.meanBatch) := by
    rw [mul_div_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [q.rho_lt_one]) (q.hpi_nonneg y hy))
      (mul_le_of_le_one_left hr0 q.rho_lt_one.le) (mul_nonneg q.rho_pos.le hr0)
      (mul_nonneg zero_le_two (q.hpi_nonneg y hy))
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 q.one_sub_rho_pos.le)).trans_eq (by ring)

end ModelHelpers

section ExhaustiveBatchSojournHeavyTraffic

private lemma integral_weighted_exp_eq (ρ ω : ℝ) (hρ : ρ ≠ 0) :
    ∫ ζ in (0 : ℝ)..ω, (ζ + (1 - ω)) * Real.exp (ρ * ζ) =
      (1 / ρ - 1 / ρ ^ 2) * (Real.exp (ρ * ω) - 1) + ω / ρ := by
  let G : ℝ → ℝ := fun ζ ↦ ((ζ + (1 - ω)) / ρ - 1 / ρ ^ 2) * Real.exp (ρ * ζ)
  have hd : ∀ ζ : ℝ, HasDerivAt G ((ζ + (1 - ω)) * Real.exp (ρ * ζ)) ζ := fun ζ ↦
    ((((((hasDerivAt_id ζ).add_const (1 - ω)).div_const ρ).sub_const (1 / ρ ^ 2)).mul
      (((hasDerivAt_id ζ).const_mul ρ).exp))).congr_deriv
      (by simp only [id_eq]; field_simp [hρ]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ ↦ hd ζ)
    ((by fun_prop : Continuous fun ζ ↦ (ζ + (1 - ω)) * Real.exp (ρ * ζ)).intervalIntegrable 0 ω)]
  dsimp only [G]; simp only [mul_zero, Real.exp_zero, mul_one, zero_add]; field_simp [hρ]; ring

private def batchSpreadMain (q : PollingCircle) : ℝ :=
  q.rho * (q.secondFactBatch / q.meanBatch) * q.meanService *
    ∫ ω in (0 : ℝ)..1, q.pgfKDeriv ω *
      ((1 / q.rho - 1 / q.rho ^ 2) * (Real.exp (q.rho * ω) - 1) + ω / q.rho)

private lemma one_sub_rho_mul_approxBatchSpread_eq (q : PollingCircle) :
    (1 - q.rho) * (∫ u in (0 : ℝ)..1, q.serverDensity u * ∫ x in (0 : ℝ)..1,
      q.pi x * q.pgfKDeriv (circleIntegral u x q.pi) *
        circleIntegral u x (fun y ↦ q.fOfG q.gKUniformCoupled y u * q.meanService *
          Real.exp (q.rho * circleIntegral y x q.pi))) = q.batchSpreadMain := by
  let cK := q.rho * (q.secondFactBatch / q.meanBatch) * q.meanService
  have hinner : ∀ u ∈ I01, (1 - q.rho) * (q.serverDensity u * ∫ x in (0 : ℝ)..1,
      q.pi x * q.pgfKDeriv (circleIntegral u x q.pi) *
        circleIntegral u x (fun y ↦ q.fOfG q.gKUniformCoupled y u * q.meanService *
          Real.exp (q.rho * circleIntegral y x q.pi))) = q.pi u * q.batchSpreadMain := by
    intro u hu
    have hre : ((1 - q.rho) * q.serverDensity u) * (∫ x in (0 : ℝ)..1,
        q.pi x * q.pgfKDeriv (circleIntegral u x q.pi) *
          circleIntegral u x (fun y ↦ q.fOfG q.gKUniformCoupled y u * q.meanService *
            Real.exp (q.rho * circleIntegral y x q.pi))) =
      (cK * q.pi u) * ∫ x in (0 : ℝ)..1, q.pi x * (q.pgfKDeriv (circleIntegral u x q.pi) *
        ((1 / q.rho - 1 / q.rho ^ 2) * (Real.exp (q.rho * circleIntegral u x q.pi) - 1) +
          circleIntegral u x q.pi / q.rho)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hx' := mem_I01_of_uIcc hx
      have hci : ((1 - q.rho) * q.serverDensity u) * circleIntegral u x (fun y ↦
            q.fOfG q.gKUniformCoupled y u * q.meanService *
              Real.exp (q.rho * circleIntegral y x q.pi)) =
          (cK * q.pi u) * circleIntegral u x (fun y ↦ q.pi y *
            ((circleIntegral y x q.pi + (1 - circleIntegral u x q.pi)) *
              Real.exp (q.rho * circleIntegral y x q.pi))) := by
        rw [← circleIntegral_smul, ← circleIntegral_smul]
        refine circleIntegral_congr_arc_ne hu hx' fun y hy harc hyu ↦ ?_
        have hsd := q.serverDensity_mul_fOfG q.gKUniformCoupled y hu
        have hcp := q.one_sub_rho_mul_gKUniformCoupled_eq y u
        have hsym := q.circleIntegral_pi_symm_arc hu hx' hy harc hyu
        calc ((1 - q.rho) * q.serverDensity u) * (q.fOfG q.gKUniformCoupled y u *
              q.meanService * Real.exp (q.rho * circleIntegral y x q.pi))
            = (1 - q.rho) * (q.serverDensity u * q.fOfG q.gKUniformCoupled y u) *
                q.meanService * Real.exp (q.rho * circleIntegral y x q.pi) := by ring
          _ = q.pi y * ((1 - q.rho) * q.gKUniformCoupled y u) *
                q.meanService * Real.exp (q.rho * circleIntegral y x q.pi) := by rw [hsd]; ring
          _ = _ := by rw [hcp, hsym]; dsimp only [cK]; ring
      have hF : ContinuousOn (fun ζ ↦ (ζ + (1 - circleIntegral u x q.pi)) *
          Real.exp (q.rho * ζ)) I01 := (by fun_prop : Continuous _).continuousOn
      rw [show (1 - q.rho) * q.serverDensity u * (q.pi x * q.pgfKDeriv (circleIntegral u x q.pi) *
          circleIntegral u x _) = q.pi x * q.pgfKDeriv (circleIntegral u x q.pi) *
          (((1 - q.rho) * q.serverDensity u) * circleIntegral u x _) by ring,
        hci, q.circleIntegral_pi_mul_comp_circleIntegral_right hu hx' hF,
        integral_weighted_exp_eq q.rho (circleIntegral u x q.pi) q.rho_pos.ne']
      ring
    have hFc : ContinuousOn (fun ω ↦ q.pgfKDeriv ω * ((1 / q.rho - 1 / q.rho ^ 2) *
        (Real.exp (q.rho * ω) - 1) + ω / q.rho)) I01 :=
      q.continuousOn_pgfKDeriv.mul (Continuous.continuousOn (by fun_prop))
    rw [← mul_assoc, hre, integral_pi_mul_comp_circleIntegral_eq hu q.pi_intervalIntegrable
      q.hpi_nonneg q.hpi_int hFc, batchSpreadMain]
    dsimp only [cK]; ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr fun u hu ↦ hinner u (mem_I01_of_uIcc hu),
    intervalIntegral.integral_mul_const, q.hpi_int, one_mul]

/-- Unconditional heavy-traffic limit of the scaled mean batch sojourn time
$(1 - \rho)\mathbb{E}[S^B]$ under exhaustive polling on `pc : PollingCircle`. -/
theorem tendsto_heavyTraffic_meanEXBatchSojourn (pc : PollingCircle) :
    Tendsto
      (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanEXBatchSojourn)
      (𝓝[<] pc.critLam)
      (𝓝 ((pc.α + pc.secondService / pc.meanService +
        pc.meanService * pc.secondFactBatch / pc.meanBatch) * pc.batchRatioMean)) := by
  let I_pgf := ∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)
  let A_fn : ℝ → ℝ := fun lam' ↦ let ρ := (pc.withRate lam').rho
    pc.α - pc.α * (2 * ρ - ρ ^ 2) * pc.invBatchSuccMean - (1 - ρ) ^ 2 * pc.α * I_pgf
  let B_fn : ℝ → ℝ := fun lam' ↦ let ρ := (pc.withRate lam').rho
    ρ * (1 + ρ) * pc.secondService / (2 * pc.meanService) -
      ρ ^ 2 * pc.secondService / pc.meanService * pc.invBatchSuccMean
  let C_fn : ℝ → ℝ := fun lam' ↦ let q := pc.withRate lam'
    (1 - q.rho) * (pc.meanService + q.lam⁻¹ * (Real.exp q.rho - 1) -
      pc.meanService * Real.exp q.rho +
      q.rho * pc.meanService * ∫ x in (0 : ℝ)..1, pc.pgfK x * Real.exp (q.rho * x))
  let M_fn : ℝ → ℝ := fun lam' ↦ (pc.withRate lam').batchSpreadMain
  let E_fn : ℝ → ℝ := fun lam' ↦ let q := pc.withRate lam'
    (1 - q.rho) * (q.meanEXBatchSojourn - q.approxBatchSojourn (q.fOfG q.gKUniformCoupled))
  have heq : (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanEXBatchSojourn) =
      fun lam' ↦ A_fn lam' + B_fn lam' + C_fn lam' + (M_fn lam' + E_fn lam') := by
    ext lam'
    have h1 := (pc.withRate lam').one_sub_rho_pos.ne'
    have ha := (pc.withRate lam').alpha_term_batchSojourn_eq
    have hp := (pc.withRate lam').integral_pgfK_eq_invBatchSuccMean
    have hs := (pc.withRate lam').one_sub_rho_mul_approxBatchSpread_eq
    rw [show (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanEXBatchSojourn =
        (1 - (pc.withRate lam').rho) * (pc.withRate lam').approxBatchSojourn
          ((pc.withRate lam').fOfG (pc.withRate lam').gKUniformCoupled) + E_fn lam' by
        dsimp only [E_fn]; ring,
      (pc.withRate lam').approxBatchSojourn_def, mul_add _ _ (∫ u in (0 : ℝ)..1, _), hs, ha, hp]
    simp only [withRate_α, withRate_meanService, withRate_secondService, withRate_pgfK,
      withRate_pi, withRate_invBatchSuccMean]
    dsimp only [A_fn, B_fn, C_fn, M_fn, I_pgf]
    rw [one_div]; field_simp [h1, pc.meanService_pos.ne']; ring
  have hρ := pc.tendsto_withRate_rho_nhdsLT_critLam
  have h1ρ := pc.tendsto_one_sub_withRate_rho_nhdsLT_critLam
  have hA : Tendsto A_fn (𝓝[<] pc.critLam) (𝓝 (pc.α * pc.batchRatioMean)) := by
    have hlim : Tendsto A_fn (𝓝[<] pc.critLam)
        (𝓝 (pc.α - pc.α * (2 * 1 - 1 ^ 2) * pc.invBatchSuccMean - 0 ^ 2 * pc.α * I_pgf)) :=
      ((tendsto_const_nhds.sub ((tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul hρ).sub (hρ.pow 2))).mul_const pc.invBatchSuccMean)).sub
        (((h1ρ.pow 2).mul_const pc.α).mul_const I_pgf))
    rwa [show pc.α - pc.α * (2 * (1 : ℝ) - 1 ^ 2) * pc.invBatchSuccMean - 0 ^ 2 * pc.α * I_pgf =
      pc.α * pc.batchRatioMean by linear_combination -pc.α * pc.invBatchSuccMean_add_batchRatioMean]
      at hlim
  have hB : Tendsto B_fn (𝓝[<] pc.critLam)
      (𝓝 ((pc.secondService / pc.meanService) * pc.batchRatioMean)) := by
    have hlim := (((hρ.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hρ)).mul_const
        pc.secondService).div_const (2 * pc.meanService)).sub
      ((((hρ.pow 2).mul_const pc.secondService).div_const pc.meanService).mul_const
        pc.invBatchSuccMean)
    have hev : (1 : ℝ) * (1 + 1) * pc.secondService / (2 * pc.meanService) -
        1 ^ 2 * pc.secondService / pc.meanService * pc.invBatchSuccMean =
        (pc.secondService / pc.meanService) * pc.batchRatioMean := by
      rw [show pc.batchRatioMean = 1 - pc.invBatchSuccMean by
        linarith [pc.invBatchSuccMean_add_batchRatioMean]]
      field_simp [pc.meanService_pos.ne']; ring
    rwa [hev] at hlim
  have hC : Tendsto C_fn (𝓝[<] pc.critLam) (𝓝 0) := by
    let B₀ : ℝ → ℝ := fun lam' ↦ (1 - (pc.withRate lam').rho) *
      (pc.meanService + ((pc.withRate lam').lam)⁻¹ * (Real.exp 1 - 1) +
        pc.meanService * Real.exp 1 + pc.meanService * Real.exp 1)
    have hli := pc.tendsto_withRate_lam_nhdsLT_critLam.inv₀ pc.critLam_pos.ne'
    have hB₀ : Tendsto B₀ (𝓝[<] pc.critLam) (𝓝 0) := by
      simpa only [zero_mul] using h1ρ.mul (((tendsto_const_nhds.add
        (hli.mul_const (Real.exp 1 - 1))).add tendsto_const_nhds).add tendsto_const_nhds)
    refine tendsto_abs_zero_of_bound hB₀ fun lam' ↦ ?_
    let q := pc.withRate lam'
    have hexp_le : Real.exp q.rho ≤ Real.exp 1 := Real.exp_le_exp.mpr q.rho_lt_one.le
    have hint_bd := abs_integral_01_mul_exp_le q.rho_pos.le q.rho_lt_one.le
      fun _ hx ↦ pc.pgfK_abs_le_one hx
    have h2 : |q.lam⁻¹ * (Real.exp q.rho - 1)| ≤ q.lam⁻¹ * (Real.exp 1 - 1) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr q.hlam),
        abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp q.rho_pos.le))]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_le 1) (inv_pos.mpr q.hlam).le
    have h3 : |pc.meanService * Real.exp q.rho| ≤ pc.meanService * Real.exp 1 := by
      rw [abs_mul, abs_of_pos pc.meanService_pos, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hexp_le pc.meanService_pos.le
    have h4 : |q.rho * pc.meanService * ∫ x in (0 : ℝ)..1, pc.pgfK x * Real.exp (q.rho * x)| ≤
        pc.meanService * Real.exp 1 := by
      rw [abs_mul, abs_mul, abs_of_pos q.rho_pos, abs_of_pos pc.meanService_pos]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right q.rho_lt_one.le pc.meanService_pos.le)
        hint_bd (abs_nonneg _) (mul_nonneg zero_le_one pc.meanService_pos.le)).trans_eq (by ring)
    have h1 := abs_of_pos pc.meanService_pos
    have ht1 := abs_add_le
      (pc.meanService + q.lam⁻¹ * (Real.exp q.rho - 1) - pc.meanService * Real.exp q.rho)
      (q.rho * pc.meanService * ∫ x in (0 : ℝ)..1, pc.pgfK x * Real.exp (q.rho * x))
    have ht2 := abs_sub (pc.meanService + q.lam⁻¹ * (Real.exp q.rho - 1))
      (pc.meanService * Real.exp q.rho)
    have ht3 := abs_add_le pc.meanService (q.lam⁻¹ * (Real.exp q.rho - 1))
    dsimp only [C_fn, B₀]; rw [abs_mul, abs_of_pos q.one_sub_rho_pos]
    exact mul_le_mul_of_nonneg_left (by linarith) q.one_sub_rho_pos.le
  have hM : Tendsto M_fn (𝓝[<] pc.critLam)
      (𝓝 ((pc.meanService * pc.secondFactBatch / pc.meanBatch) * pc.batchRatioMean)) := by
    let rK : ℝ := pc.meanService * pc.secondFactBatch / pc.meanBatch
    let M_rem : ℝ → ℝ := fun lam' ↦ let ρ := (pc.withRate lam').rho
      rK * ρ * (1 / ρ - 1 / ρ ^ 2) *
        ∫ ω in (0 : ℝ)..1, pc.pgfKDeriv ω * (Real.exp (ρ * ω) - 1)
    have hM_eq : M_fn = fun lam' ↦ M_rem lam' + rK * pc.batchRatioMean := by
      ext lam'; let ρ := (pc.withRate lam').rho
      have hi1 : IntervalIntegrable
          (fun ω ↦ pc.pgfKDeriv ω * ((1 / ρ - 1 / ρ ^ 2) * (Real.exp (ρ * ω) - 1))) volume 0 1 :=
        (pc.continuousOn_pgfKDeriv.mul
          (Continuous.continuousOn (by fun_prop))).intervalIntegrable_of_Icc zero_le_one
      have hi2 : IntervalIntegrable (fun ω ↦ pc.pgfKDeriv ω * (ω / ρ)) volume 0 1 :=
        (pc.continuousOn_pgfKDeriv.mul
          (Continuous.continuousOn (by fun_prop))).intervalIntegrable_of_Icc zero_le_one
      have hsplit : (∫ ω in (0 : ℝ)..1, pc.pgfKDeriv ω *
            ((1 / ρ - 1 / ρ ^ 2) * (Real.exp (ρ * ω) - 1) + ω / ρ)) =
          (1 / ρ - 1 / ρ ^ 2) * (∫ ω in (0 : ℝ)..1, pc.pgfKDeriv ω * (Real.exp (ρ * ω) - 1)) +
          (1 / ρ) * ∫ ω in (0 : ℝ)..1, ω * pc.pgfKDeriv ω := by
        rw [intervalIntegral.integral_congr (g := fun ω ↦ pc.pgfKDeriv ω *
            ((1 / ρ - 1 / ρ ^ 2) * (Real.exp (ρ * ω) - 1)) + pc.pgfKDeriv ω * (ω / ρ))
            (fun _ _ ↦ by ring), intervalIntegral.integral_add hi1 hi2,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1 <;> exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      dsimp only [M_fn, M_rem, batchSpreadMain, rK]
      simp only [withRate_secondFactBatch, withRate_meanBatch, withRate_meanService,
        withRate_pgfKDeriv]
      change ρ * (pc.secondFactBatch / pc.meanBatch) * pc.meanService * _ = _
      rw [hsplit, pc.integral_mul_pgfKDeriv_eq_batchRatioMean]
      dsimp only [ρ]; field_simp [(pc.withRate lam').rho_pos.ne']
    have hrem : Tendsto M_rem (𝓝[<] pc.critLam) (𝓝 0) := by
      have hB_rem : Tendsto (fun lam' ↦ |rK| *
          ((1 - (pc.withRate lam').rho) / (pc.withRate lam').rho) *
          (pc.meanBatch * (Real.exp 1 - 1))) (𝓝[<] pc.critLam) (𝓝 0) := by
        simpa using ((tendsto_const_nhds.mul (h1ρ.div hρ one_ne_zero)).mul_const
          (pc.meanBatch * (Real.exp 1 - 1)))
      refine tendsto_abs_zero_of_bound hB_rem fun lam' ↦ ?_
      let q := pc.withRate lam'
      have hcoef : |rK * q.rho * (1 / q.rho - 1 / q.rho ^ 2)| = |rK| * ((1 - q.rho) / q.rho) := by
        rw [show rK * q.rho * (1 / q.rho - 1 / q.rho ^ 2) = -rK * ((1 - q.rho) / q.rho) by
            field_simp [q.rho_pos.ne']; ring,
          abs_mul, abs_neg, abs_of_pos (div_pos q.one_sub_rho_pos q.rho_pos)]
      have hint_b : |∫ ω in (0 : ℝ)..1, pc.pgfKDeriv ω * (Real.exp (q.rho * ω) - 1)| ≤
          pc.meanBatch * (Real.exp 1 - 1) := abs_integral_01_le_of_le fun ω hω ↦ by
        rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hω
        have hω01 : ω ∈ I01 := ⟨hω.1.le, hω.2⟩
        have hexp_nn : 0 ≤ Real.exp (q.rho * ω) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg q.rho_pos.le hω01.1))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pc.pgfKDeriv_nonneg hω01.1),
          abs_of_nonneg hexp_nn]
        exact mul_le_mul (pc.pgfKDeriv_le_meanBatch hω01.1 hω01.2)
          (sub_le_sub_right (Real.exp_le_exp.mpr ((mul_le_of_le_one_right q.rho_pos.le
            hω01.2).trans q.rho_lt_one.le)) 1) hexp_nn pc.meanBatch_pos.le
      dsimp only [M_rem]; rw [abs_mul, hcoef]
      exact mul_le_mul_of_nonneg_left hint_b
        (mul_nonneg (abs_nonneg _) (div_nonneg q.one_sub_rho_pos.le q.rho_pos.le))
    rw [hM_eq]; simpa [rK] using hrem.add tendsto_const_nhds
  have hE : Tendsto E_fn (𝓝[<] pc.critLam) (𝓝 0) := by
    let cE := 2 * pc.meanService * (pc.secondFactBatch / pc.meanBatch) * (Real.exp 1 - 1)
    have hBE : Tendsto (fun lam' ↦ cE * (1 - (pc.withRate lam').rho)) (𝓝[<] pc.critLam) (𝓝 0) :=
      by simpa only [mul_zero] using tendsto_const_nhds.mul h1ρ
    refine tendsto_abs_zero_of_bound hBE fun lam' ↦ ?_
    let q := pc.withRate lam'
    let ζ := (1 + q.rho) * (q.rho * q.secondFactBatch / q.meanBatch)
    have hrK0 : 0 ≤ pc.secondFactBatch / pc.meanBatch :=
      div_nonneg pc.secondFactBatch_nonneg pc.meanBatch_pos.le
    have hζ : 0 ≤ ζ := mul_nonneg (by linarith [q.rho_pos])
      (div_nonneg (mul_nonneg q.rho_pos.le q.secondFactBatch_nonneg) q.meanBatch_pos.le)
    have herr := q.abs_meanEXBatchSojourn_sub_approxBatchSojourn_fOfG_le
      q.bddMeasIcc2_gKUniformCoupled hζ fun x hx y hy ↦ by
        rw [abs_sub_comm]
        exact (q.abs_gKSolution_sub_gKUniformCoupled_le hx hy).trans_eq (by dsimp only [ζ]; ring)
    have hbd1 : q.meanService * ζ / q.rho ≤
        2 * pc.meanService * (pc.secondFactBatch / pc.meanBatch) := by
      have hq : q.meanService * ζ / q.rho =
          pc.meanService * ((1 + q.rho) * (pc.secondFactBatch / pc.meanBatch)) := by
        dsimp only [ζ, q]; simp only [withRate_meanService, withRate_secondFactBatch,
          withRate_meanBatch]; field_simp [(pc.withRate lam').rho_pos.ne']
      rw [hq, show 2 * pc.meanService * (pc.secondFactBatch / pc.meanBatch) =
        pc.meanService * (2 * (pc.secondFactBatch / pc.meanBatch)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [q.rho_lt_one])
        hrK0) pc.meanService_pos.le
    have hexp : Real.exp q.rho - 1 ≤ Real.exp 1 - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr q.rho_lt_one.le) 1
    dsimp only [E_fn]; rw [abs_mul, abs_of_pos q.one_sub_rho_pos, mul_comm cE]
    exact mul_le_mul_of_nonneg_left (herr.trans (mul_le_mul hbd1 hexp
      (sub_nonneg.mpr (Real.one_le_exp q.rho_pos.le))
      (mul_nonneg (mul_nonneg zero_le_two pc.meanService_pos.le) hrK0))) q.one_sub_rho_pos.le
  rw [heq]
  have htot := ((hA.add hB).add hC).add (hM.add hE)
  rwa [show pc.α * pc.batchRatioMean + pc.secondService / pc.meanService * pc.batchRatioMean +
      0 + (pc.meanService * pc.secondFactBatch / pc.meanBatch * pc.batchRatioMean + 0) =
      (pc.α + pc.secondService / pc.meanService +
        pc.meanService * pc.secondFactBatch / pc.meanBatch) * pc.batchRatioMean by ring] at htot

end ExhaustiveBatchSojournHeavyTraffic

section ExhaustiveDeliveryHeavyTraffic

private def delErr (q : PollingCircle) (W F : ℝ → ℝ) (a b : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, W (q.tailPi u) * ∫ z in a u..b u, q.pi z *
    ((1 - q.rho) * (q.gKSolution z u - q.gKUniformCoupled z u)) * q.meanService * F (q.tailPi z)

private lemma delivery_outer_split (q : PollingCircle) {W F : ℝ → ℝ}
    (hW : ContinuousOn W I01) (hF : Continuous F) (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (ha01 : ∀ u ∈ I01, a u ∈ I01)
    (hb01 : ∀ u ∈ I01, b u ∈ I01) (hab : ∀ u ∈ I01, a u ≤ b u) :
    (1 - q.rho) * ∫ u in (0 : ℝ)..1, q.serverDensity u * W (q.tailPi u) *
        ∫ z in a u..b u, q.fKSolution z u * q.meanService * F (q.tailPi z) =
      (q.rho * (q.secondFactBatch / q.meanBatch) * q.meanService) *
          (∫ u in (0 : ℝ)..1, q.pi u * (W (q.tailPi u) *
            ∫ z in a u..b u, q.pi z * circleIntegral z u q.pi * F (q.tailPi z))) +
        q.delErr W F a b := by
  let cK := q.rho * (q.secondFactBatch / q.meanBatch) * q.meanService
  have bW := q.bm1_comp_tailPi hW
  have bm_M := q.bm2_piCirc_tail hF; have bm_E := q.bm2_gDiff_tail hF
  have bm_M_u := (q.bm1_pi.mul (bW.mul (bm1_slice_sub bm_M ha hb ha01 hb01 hab))).smul cK
  have bm_E_u := bW.mul (bm1_slice_sub bm_E ha hb ha01 hb01 hab)
  dsimp only [delErr]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul cK,
    ← intervalIntegral.integral_add bm_M_u.intervalIntegrable bm_E_u.intervalIntegrable]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hu' := mem_I01_of_uIcc hu
  have hi_M := intervalIntegrable_of_mem_Icc (ha01 u hu') (hb01 u hu')
    ((bm_M.slice_left hu').smul (cK * q.pi u)).intervalIntegrable
  have hi_E := intervalIntegrable_of_mem_Icc (ha01 u hu') (hb01 u hu')
    (bm_E.slice_left hu').intervalIntegrable
  have hinner : (1 - q.rho) * q.serverDensity u *
        ∫ z in a u..b u, q.fKSolution z u * q.meanService * F (q.tailPi z) =
      (cK * q.pi u) * (∫ z in a u..b u, q.pi z * circleIntegral z u q.pi * F (q.tailPi z)) +
        ∫ z in a u..b u, q.pi z * ((1 - q.rho) * (q.gKSolution z u - q.gKUniformCoupled z u)) *
          q.meanService * F (q.tailPi z) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul (cK * q.pi u),
      ← intervalIntegral.integral_add hi_M hi_E]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    have hsd : q.serverDensity u * q.fKSolution z u = q.pi z * q.gKSolution z u := by
      rw [q.fKSolution_def, q.serverDensity_mul_fOfG _ z hu']
    have hcp := q.one_sub_rho_mul_gKUniformCoupled_eq z u
    calc ((1 - q.rho) * q.serverDensity u) * (q.fKSolution z u * q.meanService * F (q.tailPi z))
        = (q.pi z * ((1 - q.rho) * q.gKUniformCoupled z u) * q.meanService * F (q.tailPi z)) +
          (q.pi z * ((1 - q.rho) * (q.gKSolution z u - q.gKUniformCoupled z u)) *
            q.meanService * F (q.tailPi z)) := by
            have := congrArg (· * (1 - q.rho) * q.meanService * F (q.tailPi z)) hsd
            linarith
      _ = _ := by rw [hcp]; dsimp only [cK]; ring
  calc (1 - q.rho) * (q.serverDensity u * W (q.tailPi u) *
        ∫ z in a u..b u, q.fKSolution z u * q.meanService * F (q.tailPi z))
      = W (q.tailPi u) * ((1 - q.rho) * q.serverDensity u *
          ∫ z in a u..b u, q.fKSolution z u * q.meanService * F (q.tailPi z)) := by ring
    _ = _ := by rw [hinner]; ring

private lemma delivery_u_one_split (q : PollingCircle) {W F : ℝ → ℝ}
    (hW : ContinuousOn W I01) (hF : Continuous F) :
    (1 - q.rho) * ∫ u in (0 : ℝ)..1, q.serverDensity u * W (q.tailPi u) *
        ∫ z in u..1, q.fKSolution z u * q.meanService * F (q.tailPi z) =
      q.rho * (q.secondFactBatch / q.meanBatch) * q.meanService *
          (∫ η in (0 : ℝ)..1, W η * ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * F ζ) +
        q.delErr W F (fun u ↦ u) (fun _ ↦ 1) := by
  rw [q.delivery_outer_split hW hF (fun u ↦ u) (fun _ ↦ 1) measurable_id measurable_const
      (fun _ hu ↦ hu) (fun _ _ ↦ one_mem_I01) (fun _ hu ↦ hu.2)]
  congr 2
  rw [intervalIntegral.integral_congr fun u hu ↦ by
    rw [q.integral_u_one_pi_mul_circleIntegral_comp (mem_I01_of_uIcc hu) hF]]
  simp_rw [q.tailPi_def]
  rw [q.intervalIntegral_pi_mul_comp_tail zero_mem_I01 one_mem_I01 zero_le_one
      (F := fun η ↦ W η * ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * F ζ)
      (hW.mul (continuousOn_weighted_primitive_0 hF)), q.hpi_int, intervalIntegral.integral_same]

private lemma delivery_zero_u_split (q : PollingCircle) {W F : ℝ → ℝ}
    (hW : ContinuousOn W I01) (hF : Continuous F) :
    (1 - q.rho) * ∫ u in (0 : ℝ)..1, q.serverDensity u * W (q.tailPi u) *
        ∫ z in (0 : ℝ)..u, q.fKSolution z u * q.meanService * F (q.tailPi z) =
      q.rho * (q.secondFactBatch / q.meanBatch) * q.meanService *
          (∫ η in (0 : ℝ)..1, W η * ∫ ζ in η..1, (ζ - η) * F ζ) +
        q.delErr W F (fun _ ↦ 0) (fun u ↦ u) := by
  rw [q.delivery_outer_split hW hF (fun _ ↦ 0) (fun u ↦ u) measurable_const measurable_id
      (fun _ _ ↦ zero_mem_I01) (fun _ hu ↦ hu) (fun _ hu ↦ hu.1)]
  congr 2
  rw [intervalIntegral.integral_congr fun u hu ↦ by
    rw [q.integral_zero_u_pi_mul_circleIntegral_comp (mem_I01_of_uIcc hu) hF]]
  simp_rw [q.tailPi_def]
  rw [q.intervalIntegral_pi_mul_comp_tail zero_mem_I01 one_mem_I01 zero_le_one
      (F := fun η ↦ W η * ∫ ζ in η..1, (ζ - η) * F ζ)
      (hW.mul (continuousOn_weighted_primitive_1 hF)), q.hpi_int, intervalIntegral.integral_same]

private lemma abs_delivery_err_le (q : PollingCircle) {W F : ℝ → ℝ}
    (hW : ContinuousOn W I01) (hF : Continuous F) {C_F : ℝ} (hCF0 : 0 ≤ C_F)
    (hW1 : ∀ η ∈ I01, |W η| ≤ 1) (hFC : ∀ ζ ∈ I01, |F ζ| ≤ C_F) (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (ha01 : ∀ u ∈ I01, a u ∈ I01)
    (hb01 : ∀ u ∈ I01, b u ∈ I01) (hab : ∀ u ∈ I01, a u ≤ b u) :
    |q.delErr W F a b| ≤
      2 * (q.secondFactBatch / q.meanBatch) * q.meanService * C_F * (1 - q.rho) := by
  let B : ℝ := 2 * (q.secondFactBatch / q.meanBatch) * q.meanService * C_F * (1 - q.rho)
  have hr0 : 0 ≤ q.secondFactBatch / q.meanBatch :=
    div_nonneg q.secondFactBatch_nonneg q.meanBatch_pos.le
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr0)
    q.meanService_pos.le) hCF0) q.one_sub_rho_pos.le
  have bm_E_in := q.bm2_gDiff_tail hF
  have bm_out := (q.bm1_comp_tailPi hW).mul (bm1_slice_sub bm_E_in ha hb ha01 hb01 hab)
  dsimp only [delErr]
  refine (abs_integral_le_integral_abs zero_le_one _).trans ((intervalIntegral.integral_mono_on
    zero_le_one bm_out.abs.intervalIntegrable (q.pi_intervalIntegrable.const_mul B)
    fun u hu ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const_mul, q.hpi_int, mul_one]))
  have hi_L := intervalIntegrable_of_mem_Icc (ha01 u hu) (hb01 u hu)
    (bm_E_in.slice_left hu).intervalIntegrable
  have hi_R := intervalIntegrable_of_mem_Icc (ha01 u hu) (hb01 u hu)
    (q.pi_intervalIntegrable.const_mul (q.pi u * B))
  have hinner_n : |∫ z in a u..b u, q.pi z * ((1 - q.rho) *
        (q.gKSolution z u - q.gKUniformCoupled z u)) * q.meanService * F (q.tailPi z)| ≤
      (q.pi u * B) * ∫ z in a u..b u, q.pi z := by
    rw [← intervalIntegral.integral_const_mul]
    refine (abs_integral_le_integral_abs (hab u hu) _).trans (intervalIntegral.integral_mono_on
      (hab u hu) (by simpa only [Real.norm_eq_abs] using hi_L.norm) hi_R fun z hz ↦ ?_)
    have hz01 : z ∈ I01 := ⟨(ha01 u hu).1.trans hz.1, hz.2.trans (hb01 u hu).2⟩
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (q.hpi_nonneg z hz01),
      abs_of_pos q.meanService_pos]
    calc q.pi z * |(1 - q.rho) * (q.gKSolution z u - q.gKUniformCoupled z u)| *
          q.meanService * |F (q.tailPi z)|
        ≤ q.pi z * (2 * q.pi u * (q.secondFactBatch / q.meanBatch) * (1 - q.rho)) *
            q.meanService * C_F :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (q.abs_one_sub_rho_mul_g_diff_le hz01 hu) (q.hpi_nonneg z hz01))
            q.meanService_pos.le) (hFC _ (q.tailPi_mem_I01 hz01)) (abs_nonneg _) (mul_nonneg
            (mul_nonneg (q.hpi_nonneg z hz01) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
              (q.hpi_nonneg u hu)) hr0) q.one_sub_rho_pos.le)) q.meanService_pos.le)
      _ = (q.pi u * B) * q.pi z := by dsimp only [B]; ring
  have hpi_ab : ∫ z in a u..b u, q.pi z ≤ 1 := by
    have h0a : 0 ≤ ∫ z in (0 : ℝ)..(a u), q.pi z :=
      intervalIntegral.integral_nonneg (μ := volume) (ha01 u hu).1 fun z hz ↦
        q.hpi_nonneg z ⟨hz.1, hz.2.trans (ha01 u hu).2⟩
    have hb1 : 0 ≤ ∫ z in (b u)..1, q.pi z :=
      intervalIntegral.integral_nonneg (μ := volume) (hb01 u hu).2 fun z hz ↦
        q.hpi_nonneg z ⟨(hb01 u hu).1.trans hz.1, hz.2⟩
    linarith [q.hpi_int, intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc zero_mem_I01 (ha01 u hu) q.pi_intervalIntegrable)
        (intervalIntegrable_of_mem_Icc (ha01 u hu) (hb01 u hu) q.pi_intervalIntegrable),
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc zero_mem_I01 (hb01 u hu) q.pi_intervalIntegrable)
        (intervalIntegrable_of_mem_Icc (hb01 u hu) one_mem_I01 q.pi_intervalIntegrable)]
  rw [abs_mul]
  exact (mul_le_mul (hW1 _ (q.tailPi_mem_I01 hu)) (hinner_n.trans (mul_le_mul_of_nonneg_left
    hpi_ab (mul_nonneg (q.hpi_nonneg u hu) hB0))) (abs_nonneg _) zero_le_one).trans_eq (by ring)

private def delMain1 (q : PollingCircle) : ℝ :=
  ∫ η in (0 : ℝ)..1, q.pgfK η * ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * Real.exp (q.rho * ζ)
private def delMain2 (q : PollingCircle) : ℝ :=
  ∫ η in (0 : ℝ)..1, (1 - q.pgfK η) * ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * nextCycleKer q.rho ζ
private def delMain3 (q : PollingCircle) : ℝ :=
  ∫ η in (0 : ℝ)..1, (1 - q.pgfK η) * ∫ ζ in η..1, (ζ - η) * Real.exp (q.rho * ζ)
private def delLim1 (pc : PollingCircle) : ℝ :=
  ∫ η in (0 : ℝ)..1, pc.pgfK η * ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * Real.exp ζ
private def delLim2 (pc : PollingCircle) : ℝ :=
  ∫ η in (0 : ℝ)..1, (1 - pc.pgfK η) * ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * nextCycleKer 1 ζ
private def delLim3 (pc : PollingCircle) : ℝ :=
  ∫ η in (0 : ℝ)..1, (1 - pc.pgfK η) * ∫ ζ in η..1, (ζ - η) * Real.exp ζ

private lemma delLim_sum_eq (pc : PollingCircle) :
    pc.delLim1 + pc.delLim2 + pc.delLim3 = pc.batchRatioMean + 1 / 2 := by
  have hi1 : ∀ η : ℝ, ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * Real.exp ζ = η := fun η ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ζ ↦ (ζ - η) * Real.exp ζ)
      (fun ζ _ ↦ (((hasDerivAt_id ζ).sub_const η).mul (Real.hasDerivAt_exp ζ)).congr_deriv
        (by simp only [id_eq]; ring)) ((by fun_prop : Continuous _).intervalIntegrable 0 η)]
    simp
  have hi2 : ∀ η : ℝ, ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * nextCycleKer 1 ζ =
      1 - Real.exp η + η + Real.exp 1 * η := fun η ↦ by
    let G : ℝ → ℝ := fun ζ ↦
      Real.exp 1 * (ζ - η) * Real.exp ζ + (-ζ ^ 2 + (1 + η) * ζ - (1 + η)) * Real.exp ζ
    have hd : ∀ ζ : ℝ, HasDerivAt G ((ζ + (1 - η)) * nextCycleKer 1 ζ) ζ := fun ζ ↦ by
      have hd2 : HasDerivAt (fun x ↦ -x ^ 2 + (1 + η) * x - (1 + η)) (-(2 * ζ) + (1 + η)) ζ := by
        simpa using (((hasDerivAt_pow 2 ζ).neg).add
          ((hasDerivAt_id ζ).const_mul (1 + η))).sub_const (1 + η)
      refine ((((hasDerivAt_id ζ).sub_const η).const_mul (Real.exp 1) |>.mul
        (Real.hasDerivAt_exp ζ)).add (hd2.mul (Real.hasDerivAt_exp ζ))).congr_deriv ?_
      dsimp only [nextCycleKer]
      rw [show (1 : ℝ) * ζ + 1 = ζ + 1 by ring, Real.exp_add]; simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ ↦ hd ζ)
      ((by unfold nextCycleKer; fun_prop : Continuous _).intervalIntegrable 0 η)]
    dsimp only [G]; simp; ring
  have hi3 : ∀ η : ℝ, ∫ ζ in η..1, (ζ - η) * Real.exp ζ = Real.exp η - Real.exp 1 * η := fun η ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ζ ↦ (ζ - η - 1) * Real.exp ζ)
      (fun ζ _ ↦ ((((hasDerivAt_id ζ).sub_const η).sub_const 1).mul
        (Real.hasDerivAt_exp ζ)).congr_deriv (by simp only [id_eq]; ring))
      ((by fun_prop : Continuous _).intervalIntegrable η 1)]; ring
  have hc1 : IntervalIntegrable (fun η ↦ pc.pgfK η * η) volume 0 1 :=
    (pc.continuousOn_pgfK.mul continuousOn_id).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hc2 : IntervalIntegrable (fun η ↦ (1 - pc.pgfK η) *
      (1 - Real.exp η + η + Real.exp 1 * η)) volume 0 1 := ((continuousOn_const.sub
    pc.continuousOn_pgfK).mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hc3 : IntervalIntegrable (fun η ↦ (1 - pc.pgfK η) *
      (Real.exp η - Real.exp 1 * η)) volume 0 1 := ((continuousOn_const.sub
    pc.continuousOn_pgfK).mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hc_1p : IntervalIntegrable (fun η ↦ 1 - pc.pgfK η) volume 0 1 := ((continuousOn_const
    (c := (1 : ℝ))).sub pc.continuousOn_pgfK).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [show pc.delLim1 = ∫ η in (0 : ℝ)..1, pc.pgfK η * η from
      intervalIntegral.integral_congr fun η _ ↦ by rw [hi1 η],
    show pc.delLim2 = ∫ η in (0 : ℝ)..1, (1 - pc.pgfK η) * (1 - Real.exp η + η + Real.exp 1 * η)
      from intervalIntegral.integral_congr fun η _ ↦ by rw [hi2 η],
    show pc.delLim3 = ∫ η in (0 : ℝ)..1, (1 - pc.pgfK η) * (Real.exp η - Real.exp 1 * η) from
      intervalIntegral.integral_congr fun η _ ↦ by rw [hi3 η],
    ← intervalIntegral.integral_add hc1 hc2, ← intervalIntegral.integral_add (hc1.add hc2) hc3,
    intervalIntegral.integral_congr (g := fun η ↦ (1 - pc.pgfK η) + η) (fun _ _ ↦ by ring),
    intervalIntegral.integral_add hc_1p
      ((by fun_prop : Continuous fun η : ℝ ↦ η).intervalIntegrable (μ := volume) 0 1),
    pc.integral_one_sub_pgfK_eq_batchRatioMean, integral_id]
  norm_num

private lemma abs_nextCycleKer_sub_one_le (q : PollingCircle) {ζ : ℝ} (hζ : ζ ∈ I01) :
    |nextCycleKer q.rho ζ - nextCycleKer 1 ζ| ≤
      (2 * Real.exp 2 + 2 * Real.exp 1) * (1 - q.rho) := by
  have h1ρ : 0 ≤ 1 - q.rho := q.one_sub_rho_pos.le
  have he1 := abs_exp_sub_exp_le (a := 1 * ζ + 1) (b := q.rho * ζ + q.rho) (M := 2)
    (by linarith [hζ.2]) (by nlinarith [q.rho_lt_one, q.rho_pos, hζ.1, hζ.2])
  have he2 := abs_exp_sub_exp_le (a := ζ) (b := q.rho * ζ) (M := 1) hζ.2
    ((mul_le_of_le_one_right q.rho_pos.le hζ.2).trans q.rho_lt_one.le)
  have hd1 : |q.rho * ζ + q.rho - (1 * ζ + 1)| ≤ 2 * (1 - q.rho) := by
    rw [show q.rho * ζ + q.rho - (1 * ζ + 1) = -((1 - q.rho) * (ζ + 1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg h1ρ (by linarith [hζ.1]))]; nlinarith [q.one_sub_rho_pos, hζ.2]
  have hd2 : |q.rho * ζ - ζ| ≤ 1 - q.rho := by
    rw [show q.rho * ζ - ζ = -((1 - q.rho) * ζ) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg h1ρ hζ.1)]; exact mul_le_of_le_one_right h1ρ hζ.2
  have ht1 : |Real.exp (q.rho * ζ + q.rho) - Real.exp (1 * ζ + 1)| ≤ 2 * Real.exp 2 * (1 - q.rho) :=
    he1.trans ((mul_le_mul_of_nonneg_right hd1 (Real.exp_pos _).le).trans_eq (by ring))
  have ht2 : |q.rho * ζ * (Real.exp (q.rho * ζ) - Real.exp ζ)| ≤ Real.exp 1 * (1 - q.rho) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg q.rho_pos.le hζ.1)]
    exact (mul_le_mul ((mul_le_of_le_one_right q.rho_pos.le hζ.2).trans q.rho_lt_one.le)
      (he2.trans (mul_le_mul_of_nonneg_right hd2 (Real.exp_pos _).le))
      (abs_nonneg _) zero_le_one).trans_eq (by ring)
  have ht3 : |(q.rho - 1) * ζ * Real.exp ζ| ≤ Real.exp 1 * (1 - q.rho) := by
    rw [show (q.rho - 1) * ζ * Real.exp ζ = -((1 - q.rho) * ζ * Real.exp ζ) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg h1ρ hζ.1) (Real.exp_pos _).le)]
    exact (mul_le_mul (mul_le_of_le_one_right h1ρ hζ.2) (Real.exp_le_exp.mpr hζ.2)
      (Real.exp_pos _).le h1ρ).trans_eq (by ring)
  have hsp : nextCycleKer q.rho ζ - nextCycleKer 1 ζ =
      (Real.exp (q.rho * ζ + q.rho) - Real.exp (1 * ζ + 1)) -
        (q.rho * ζ * (Real.exp (q.rho * ζ) - Real.exp ζ) + (q.rho - 1) * ζ * Real.exp ζ) := by
    dsimp only [nextCycleKer]; ring
  linarith [hsp ▸ abs_sub (Real.exp (q.rho * ζ + q.rho) - Real.exp (1 * ζ + 1))
    (q.rho * ζ * (Real.exp (q.rho * ζ) - Real.exp ζ) + (q.rho - 1) * ζ * Real.exp ζ),
    (abs_add_le (q.rho * ζ * (Real.exp (q.rho * ζ) - Real.exp ζ))
      ((q.rho - 1) * ζ * Real.exp ζ)).trans (add_le_add ht2 ht3)]

private lemma abs_del_outer_diff_le {W K₁ K₂ : ℝ → ℝ} (hW : ContinuousOn W I01)
    (hK₁ : ContinuousOn K₁ I01) (hK₂ : ContinuousOn K₂ I01)
    (hW1 : ∀ η ∈ I01, |W η| ≤ 1) {C : ℝ} (hKC : ∀ η ∈ I01, |K₁ η - K₂ η| ≤ C) :
    |(∫ η in (0 : ℝ)..1, W η * K₁ η) - ∫ η in (0 : ℝ)..1, W η * K₂ η| ≤ C := by
  have ha : IntervalIntegrable (fun η ↦ W η * K₁ η) volume 0 1 :=
    (hW.mul hK₁).intervalIntegrable_of_Icc zero_le_one
  have hb : IntervalIntegrable (fun η ↦ W η * K₂ η) volume 0 1 :=
    (hW.mul hK₂).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub ha hb]
  refine (abs_integral_le_integral_abs zero_le_one _).trans ((intervalIntegral.integral_mono_on
    zero_le_one (ha.sub hb).norm (intervalIntegrable_const (c := C)) fun η hη ↦ by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact (mul_le_mul (hW1 η hη) (hKC η hη) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)).trans_eq (by simp))

private lemma abs_del_zero_eta_diff_le {W F₁ F₂ : ℝ → ℝ} (hW : ContinuousOn W I01)
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (hW1 : ∀ η ∈ I01, |W η| ≤ 1)
    {C : ℝ} (hC0 : 0 ≤ C) (hFC : ∀ ζ ∈ I01, |F₁ ζ - F₂ ζ| ≤ C) :
    |(∫ η in (0 : ℝ)..1, W η * ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * F₁ ζ) -
      ∫ η in (0 : ℝ)..1, W η * ∫ ζ in (0 : ℝ)..η, (ζ + (1 - η)) * F₂ ζ| ≤ C :=
  abs_del_outer_diff_le hW (continuousOn_weighted_primitive_0 hF₁)
    (continuousOn_weighted_primitive_0 hF₂) hW1 fun η hη ↦ by
      rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 η)
        ((by fun_prop : Continuous _).intervalIntegrable 0 η)]
      have hi_d : IntervalIntegrable (fun ζ ↦ (ζ + (1 - η)) * F₁ ζ - (ζ + (1 - η)) * F₂ ζ)
          volume 0 η := (by fun_prop : Continuous _).intervalIntegrable 0 η
      refine (abs_integral_le_integral_abs hη.1 _).trans ((intervalIntegral.integral_mono_on
        hη.1 hi_d.norm (intervalIntegrable_const (c := C)) fun ζ hζ ↦ ?_).trans ?_)
      · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (by linarith [hζ.1, hη.2])]
        exact (mul_le_mul (by linarith [hζ.2]) (hFC ζ ⟨hζ.1, hζ.2.trans hη.2⟩)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        exact mul_le_of_le_one_left hC0 hη.2

private lemma abs_delMain_sub_delLim_le (q : PollingCircle) :
    |(q.delMain1 + q.delMain2 + q.delMain3) - (q.delLim1 + q.delLim2 + q.delLim3)| ≤
      (4 * Real.exp 1 + 2 * Real.exp 2) * (1 - q.rho) := by
  have hexp_d : ∀ ζ ∈ I01, |Real.exp (q.rho * ζ) - Real.exp ζ| ≤ Real.exp 1 * (1 - q.rho) :=
    fun ζ hζ ↦ by
      have hd : |q.rho * ζ - ζ| ≤ 1 - q.rho := by
        rw [show q.rho * ζ - ζ = -((1 - q.rho) * ζ) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg q.one_sub_rho_pos.le hζ.1)]
        exact mul_le_of_le_one_right q.one_sub_rho_pos.le hζ.2
      exact (abs_exp_sub_exp_le hζ.2 ((mul_le_of_le_one_right q.rho_pos.le hζ.2).trans
        q.rho_lt_one.le)).trans ((mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans_eq
        (by ring))
  have h1 : |q.delMain1 - q.delLim1| ≤ Real.exp 1 * (1 - q.rho) :=
    abs_del_zero_eta_diff_le q.continuousOn_pgfK (by fun_prop) Real.continuous_exp
      (fun _ hη ↦ q.pgfK_abs_le_one hη) (mul_nonneg (Real.exp_pos _).le q.one_sub_rho_pos.le)
      hexp_d
  have h2 : |q.delMain2 - q.delLim2| ≤ (2 * Real.exp 2 + 2 * Real.exp 1) * (1 - q.rho) :=
    abs_del_zero_eta_diff_le ((continuousOn_const (c := (1 : ℝ))).sub q.continuousOn_pgfK)
      (by unfold nextCycleKer; fun_prop) (by unfold nextCycleKer; fun_prop)
      (fun _ hη ↦ q.one_sub_pgfK_abs_le_one hη)
      (mul_nonneg (by positivity) q.one_sub_rho_pos.le)
      (fun _ hζ ↦ q.abs_nextCycleKer_sub_one_le hζ)
  have h3 : |q.delMain3 - q.delLim3| ≤ Real.exp 1 * (1 - q.rho) :=
    abs_del_outer_diff_le ((continuousOn_const (c := (1 : ℝ))).sub q.continuousOn_pgfK)
      (continuousOn_weighted_primitive_1 (by fun_prop))
      (continuousOn_weighted_primitive_1 Real.continuous_exp)
      (fun _ hη ↦ q.one_sub_pgfK_abs_le_one hη) fun η hη ↦ by
        rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable η 1)
          ((by fun_prop : Continuous _).intervalIntegrable η 1)]
        have hi_d : IntervalIntegrable (fun ζ ↦ (ζ - η) * Real.exp (q.rho * ζ) -
            (ζ - η) * Real.exp ζ) volume η 1 := (by fun_prop : Continuous _).intervalIntegrable η 1
        refine (abs_integral_le_integral_abs hη.2 _).trans ((intervalIntegral.integral_mono_on
          hη.2 hi_d.norm (intervalIntegrable_const (c := Real.exp 1 * (1 - q.rho)))
          fun ζ hζ ↦ ?_).trans ?_)
        · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hζ.1)]
          exact (mul_le_mul (by linarith [hζ.2, hη.1]) (hexp_d ζ ⟨hη.1.trans hζ.1, hζ.2⟩)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [intervalIntegral.integral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le q.one_sub_rho_pos.le)
            (by linarith [hη.1])
  rw [show (q.delMain1 + q.delMain2 + q.delMain3) - (q.delLim1 + q.delLim2 + q.delLim3) =
      (q.delMain1 - q.delLim1) + (q.delMain2 - q.delLim2) + (q.delMain3 - q.delLim3) by ring]
  linarith [abs_add_le ((q.delMain1 - q.delLim1) + (q.delMain2 - q.delLim2))
    (q.delMain3 - q.delLim3), abs_add_le (q.delMain1 - q.delLim1) (q.delMain2 - q.delLim2)]

private lemma tendsto_delMain_sum (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').delMain1 + (pc.withRate lam').delMain2 +
      (pc.withRate lam').delMain3) (𝓝[<] pc.critLam) (𝓝 (pc.batchRatioMean + 1 / 2)) := by
  rw [← pc.delLim_sum_eq]
  have hsub_z : Tendsto (fun lam' ↦
      ((pc.withRate lam').delMain1 + (pc.withRate lam').delMain2 + (pc.withRate lam').delMain3) -
        (pc.delLim1 + pc.delLim2 + pc.delLim3)) (𝓝[<] pc.critLam) (𝓝 0) := by
    have hBd : Tendsto (fun lam' ↦
        (4 * Real.exp 1 + 2 * Real.exp 2) * (1 - (pc.withRate lam').rho))
        (𝓝[<] pc.critLam) (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul pc.tendsto_one_sub_withRate_rho_nhdsLT_critLam
    refine tendsto_abs_zero_of_bound hBd fun lam' ↦ ?_
    have hlim_eq : pc.delLim1 + pc.delLim2 + pc.delLim3 =
        (pc.withRate lam').delLim1 + (pc.withRate lam').delLim2 + (pc.withRate lam').delLim3 := by
      dsimp only [delLim1, delLim2, delLim3]; simp only [withRate_pgfK]
    rw [hlim_eq]; exact (pc.withRate lam').abs_delMain_sub_delLim_le
  simpa only [zero_add] using (hsub_z.add (tendsto_const_nhds (x :=
    pc.delLim1 + pc.delLim2 + pc.delLim3))).congr fun _ ↦ sub_add_cancel _ _

/-- Unconditional heavy-traffic limit of the scaled mean time to delivery
$(1 - \rho)\mathbb{E}[D]$ under exhaustive polling on `pc : PollingCircle`. -/
theorem tendsto_heavyTraffic_meanEXDelivery (pc : PollingCircle) :
    Tendsto
      (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanEXDelivery)
      (𝓝[<] pc.critLam)
      (𝓝 ((pc.α + pc.secondService / pc.meanService +
        pc.meanService * pc.secondFactBatch / pc.meanBatch) * (pc.batchRatioMean + 1 / 2))) := by
  let I_1sub := ∫ u in (0 : ℝ)..1, (1 - pc.pgfK (pc.tailPi u))
  let T12_fn : ℝ → ℝ := fun lam' ↦ let q := pc.withRate lam'
    (1 - q.rho) * ((q.lam * pc.meanBatch)⁻¹ * (Real.exp q.rho - 1) *
        (∫ u in (0 : ℝ)..1, q.serverDensity u * pc.pgfKDeriv (pc.tailPi u)) +
      (q.lam * pc.meanBatch)⁻¹ * (∫ u in (0 : ℝ)..1, q.serverDensity u *
        (pc.meanBatch - pc.pgfKDeriv (pc.tailPi u)) * (nextCycleKer q.rho (pc.tailPi u) - 1)))
  let A_fn : ℝ → ℝ := fun lam' ↦ let ρ := (pc.withRate lam').rho
    pc.α / 2 + pc.α * (ρ * pc.batchRatioMean + (1 - ρ) * I_1sub)
  let B_fn : ℝ → ℝ := fun lam' ↦ let ρ := (pc.withRate lam').rho
    (1 - ρ) * (ρ * pc.secondService / (2 * pc.meanService)) +
      ρ ^ 2 * pc.secondService / (2 * pc.meanService) +
      (ρ * pc.secondService / pc.meanService) * pc.batchRatioMean -
      (1 - ρ) * ((ρ * pc.secondService / pc.meanService) *
        ∫ ω in (0 : ℝ)..1, Real.exp (ρ * ω) * (1 - pc.pgfK ω))
  let D_main : ℝ → ℝ := fun lam' ↦ let q := pc.withRate lam'
    q.rho * (pc.secondFactBatch / pc.meanBatch) * pc.meanService *
      (q.delMain1 + q.delMain2 + q.delMain3)
  let D_err : ℝ → ℝ := fun lam' ↦ let q := pc.withRate lam'
    q.delErr q.pgfK (fun t ↦ Real.exp (q.rho * t)) (fun u ↦ u) (fun _ ↦ 1) +
      q.delErr (fun η ↦ 1 - q.pgfK η) (nextCycleKer q.rho) (fun u ↦ u) (fun _ ↦ 1) +
      q.delErr (fun η ↦ 1 - q.pgfK η) (fun t ↦ Real.exp (q.rho * t)) (fun _ ↦ 0) (fun u ↦ u)
  have hpi_tail : (∫ u in (0 : ℝ)..1, pc.pi u * (1 - pc.pgfK (pc.tailPi u))) =
      pc.batchRatioMean := by
    simp_rw [pc.tailPi_def]
    rw [pc.intervalIntegral_pi_mul_comp_tail zero_mem_I01 one_mem_I01 zero_le_one
        (F := fun x ↦ 1 - pc.pgfK x) (continuousOn_const.sub pc.continuousOn_pgfK),
      pc.hpi_int, intervalIntegral.integral_same, pc.integral_one_sub_pgfK_eq_batchRatioMean]
  have heq : (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanEXDelivery) =
      fun lam' ↦ T12_fn lam' + A_fn lam' + B_fn lam' + (D_main lam' + D_err lam') := by
    ext lam'
    let q := pc.withRate lam'
    have h1 := q.one_sub_rho_pos.ne'
    have hm := q.meanEXDelivery_eq
    have hc1sub : ContinuousOn (fun η ↦ 1 - q.pgfK η) I01 :=
      continuousOn_const.sub q.continuousOn_pgfK
    have hsp1 := q.delivery_u_one_split q.continuousOn_pgfK
      (by fun_prop : Continuous fun t ↦ Real.exp (q.rho * t))
    have hsp2 := q.delivery_u_one_split hc1sub
      (by unfold nextCycleKer; fun_prop : Continuous (nextCycleKer q.rho))
    have hsp3 := q.delivery_zero_u_split hc1sub
      (by fun_prop : Continuous fun t ↦ Real.exp (q.rho * t))
    have hnc_fold : ∀ r t : ℝ, Real.exp (r * t + r) - r * t * Real.exp (r * t) =
        nextCycleKer r t := fun _ _ ↦ rfl
    have hsp_tot : (1 - q.rho) * q.deliverySpreadTerm q.fKSolution = D_main lam' + D_err lam' := by
      rw [q.deliverySpreadTerm_def]; simp_rw [← q.tailPi_def, hnc_fold]
      rw [mul_add, mul_add, hsp1, hsp2, hsp3, pc.withRate_secondFactBatch lam',
        pc.withRate_meanBatch lam', pc.withRate_meanService lam']
      dsimp only [D_main, D_err, delMain1, delMain2, delMain3, q]; ring
    have hsd_int : (∫ u in (0 : ℝ)..1, q.serverDensity u * (1 - pc.pgfK (pc.tailPi u))) =
        q.rho * pc.batchRatioMean + (1 - q.rho) * I_1sub := by
      have hi2 := (BddMeas1.const 1).sub (pc.bm1_comp_tailPi pc.continuousOn_pgfK)
      rw [intervalIntegral.integral_congr (g := fun u ↦ q.rho * (pc.pi u *
            (1 - pc.pgfK (pc.tailPi u))) + (1 - q.rho) * (1 - pc.pgfK (pc.tailPi u)))
          (fun _ _ ↦ by rw [q.serverDensity_def, withRate_pi]; ring),
        intervalIntegral.integral_add ((pc.bm1_pi.mul hi2).smul q.rho).intervalIntegrable
          (hi2.smul (1 - q.rho)).intervalIntegrable,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hpi_tail]
    simp_rw [← q.tailPi_def, hnc_fold] at hm
    simp only [q, withRate_α, withRate_meanBatch, withRate_meanService, withRate_secondService,
      withRate_batchRatioMean, withRate_pgfK, withRate_pgfKDeriv, pc.withRate_tailPi] at hm
    change (1 - q.rho) * q.meanEXDelivery = _
    rw [hm, mul_add _ _ (q.deliverySpreadTerm q.fKSolution), hsp_tot]
    have halg : (1 - q.rho) * (pc.α / (2 * (1 - q.rho)) + (pc.α / (1 - q.rho)) * ∫ u in (0 : ℝ)..1,
          q.serverDensity u * (1 - pc.pgfK (pc.tailPi u))) = A_fn lam' := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1, hsd_int]
      dsimp only [A_fn, q] at h1 ⊢; field_simp [h1]
    calc (1 - q.rho) * _ + (D_main lam' + D_err lam')
        = T12_fn lam' + (1 - q.rho) * (pc.α / (2 * (1 - q.rho)) + (pc.α / (1 - q.rho)) *
            ∫ u in (0 : ℝ)..1, q.serverDensity u * (1 - pc.pgfK (pc.tailPi u))) +
          (1 - q.rho) * (q.rho * pc.secondService / (2 * pc.meanService) +
            q.rho ^ 2 * pc.secondService / (2 * (1 - q.rho) * pc.meanService) +
            (q.rho * pc.secondService / ((1 - q.rho) * pc.meanService)) * pc.batchRatioMean -
            (q.rho * pc.secondService / pc.meanService) *
              ∫ ω in (0 : ℝ)..1, Real.exp (q.rho * ω) * (1 - pc.pgfK ω)) +
          (D_main lam' + D_err lam') := by dsimp only [T12_fn, q]; simp_rw [one_div]; ring
      _ = _ := by rw [halg]; dsimp only [B_fn, q]; dsimp only [q] at h1; field_simp [h1,
          pc.meanService_pos.ne']
  have hρ := pc.tendsto_withRate_rho_nhdsLT_critLam
  have h1ρ := pc.tendsto_one_sub_withRate_rho_nhdsLT_critLam
  have hnext_bd : ∀ (q : PollingCircle) {ζ : ℝ}, ζ ∈ I01 →
      |nextCycleKer q.rho ζ| ≤ Real.exp 2 + Real.exp 1 := fun q ζ hζ ↦ by
    have htri := abs_sub (Real.exp (q.rho * ζ + q.rho)) (q.rho * ζ * Real.exp (q.rho * ζ))
    rw [abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (mul_nonneg (mul_nonneg q.rho_pos.le hζ.1) (Real.exp_pos _).le)] at htri
    have he1 : Real.exp (q.rho * ζ + q.rho) ≤ Real.exp 2 := Real.exp_le_exp.mpr <| by
      linarith [mul_le_of_le_one_right q.rho_pos.le hζ.2, q.rho_lt_one]
    have he2 : q.rho * ζ * Real.exp (q.rho * ζ) ≤ Real.exp 1 :=
      (mul_le_mul ((mul_le_of_le_one_right q.rho_pos.le hζ.2).trans q.rho_lt_one.le)
        (Real.exp_le_exp.mpr ((mul_le_of_le_one_right q.rho_pos.le hζ.2).trans q.rho_lt_one.le))
        (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
    dsimp only [nextCycleKer]; linarith
  have hT12 : Tendsto T12_fn (𝓝[<] pc.critLam) (𝓝 0) := by
    have hlam_inv := (pc.tendsto_withRate_lam_nhdsLT_critLam.mul_const pc.meanBatch).inv₀
      (mul_pos pc.critLam_pos pc.meanBatch_pos).ne'
    have hB₁₂ : Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) *
        (((pc.withRate lam').lam * pc.meanBatch)⁻¹ * (Real.exp 1 - 1) * pc.meanBatch +
          ((pc.withRate lam').lam * pc.meanBatch)⁻¹ *
            (pc.meanBatch * (Real.exp 2 + Real.exp 1 + 1)))) (𝓝[<] pc.critLam) (𝓝 0) := by
      simpa only [zero_mul] using h1ρ.mul (((hlam_inv.mul_const (Real.exp 1 - 1)).mul_const
        pc.meanBatch).add (hlam_inv.mul_const (pc.meanBatch * (Real.exp 2 + Real.exp 1 + 1))))
    refine tendsto_abs_zero_of_bound hB₁₂ fun lam' ↦ ?_
    let q := pc.withRate lam'
    have hI1 : |∫ u in (0 : ℝ)..1, q.serverDensity u * pc.pgfKDeriv (pc.tailPi u)| ≤
        pc.meanBatch := by
      have hb1 := q.bm1_serverDensity.mul (pc.bm1_comp_tailPi pc.continuousOn_pgfKDeriv)
      refine (abs_integral_le_integral_abs zero_le_one _).trans
        ((intervalIntegral.integral_mono_on zero_le_one hb1.abs.intervalIntegrable
          (q.serverDensity_intervalIntegrable.const_mul pc.meanBatch) fun u hu ↦ by
            have ht := pc.tailPi_mem_I01 hu
            rw [abs_mul, abs_of_nonneg (q.serverDensity_nonneg hu),
              abs_of_nonneg (pc.pgfKDeriv_nonneg ht.1)]
            exact (mul_le_mul_of_nonneg_left (pc.pgfKDeriv_le_meanBatch ht.1 ht.2)
              (q.serverDensity_nonneg hu)).trans_eq (mul_comm _ _)).trans_eq
          (by rw [intervalIntegral.integral_const_mul, q.integral_serverDensity, mul_one]))
    have hI2 : |∫ u in (0 : ℝ)..1, q.serverDensity u * (pc.meanBatch - pc.pgfKDeriv (pc.tailPi u)) *
          (nextCycleKer q.rho (pc.tailPi u) - 1)| ≤
        pc.meanBatch * (Real.exp 2 + Real.exp 1 + 1) := by
      have hnc_bm := pc.bm1_comp_tailPi (Continuous.continuousOn (f := nextCycleKer q.rho)
        (by unfold nextCycleKer; fun_prop))
      have hb2 := (q.bm1_serverDensity.mul ((BddMeas1.const pc.meanBatch).sub
        (pc.bm1_comp_tailPi pc.continuousOn_pgfKDeriv))).mul (hnc_bm.sub (BddMeas1.const 1))
      refine (abs_integral_le_integral_abs zero_le_one _).trans
        ((intervalIntegral.integral_mono_on zero_le_one hb2.abs.intervalIntegrable
          (q.serverDensity_intervalIntegrable.const_mul
            (pc.meanBatch * (Real.exp 2 + Real.exp 1 + 1))) fun u hu ↦ by
            have ht := pc.tailPi_mem_I01 hu
            have hnc : |nextCycleKer q.rho (pc.tailPi u) - 1| ≤ Real.exp 2 + Real.exp 1 + 1 :=
              (abs_sub _ _).trans (by rw [abs_one]; linarith [hnext_bd q ht])
            rw [abs_mul, abs_mul, abs_of_nonneg (q.serverDensity_nonneg hu),
              abs_of_nonneg (sub_nonneg.mpr (pc.pgfKDeriv_le_meanBatch ht.1 ht.2))]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [pc.pgfKDeriv_nonneg ht.1])
              (q.serverDensity_nonneg hu)) hnc (abs_nonneg _)
              (mul_nonneg (q.serverDensity_nonneg hu) pc.meanBatch_pos.le)).trans_eq
              (by ring)).trans_eq
          (by rw [intervalIntegral.integral_const_mul, q.integral_serverDensity, mul_one]))
    have hlam_pos : 0 < (q.lam * pc.meanBatch)⁻¹ := inv_pos.mpr (mul_pos q.hlam pc.meanBatch_pos)
    have ht1 : |(q.lam * pc.meanBatch)⁻¹ * (Real.exp q.rho - 1) *
          ∫ u in (0 : ℝ)..1, q.serverDensity u * pc.pgfKDeriv (pc.tailPi u)| ≤
        (q.lam * pc.meanBatch)⁻¹ * (Real.exp 1 - 1) * pc.meanBatch := by
      rw [abs_mul, abs_mul, abs_of_pos hlam_pos,
        abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp q.rho_pos.le))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.exp_le_exp.mpr q.rho_lt_one.le) 1) hlam_pos.le) hI1
        (abs_nonneg _) (mul_nonneg hlam_pos.le (sub_nonneg.mpr (Real.one_le_exp zero_le_one)))
    have ht2 : |(q.lam * pc.meanBatch)⁻¹ * ∫ u in (0 : ℝ)..1, q.serverDensity u *
          (pc.meanBatch - pc.pgfKDeriv (pc.tailPi u)) * (nextCycleKer q.rho (pc.tailPi u) - 1)| ≤
        (q.lam * pc.meanBatch)⁻¹ * (pc.meanBatch * (Real.exp 2 + Real.exp 1 + 1)) := by
      rw [abs_mul, abs_of_pos hlam_pos]; exact mul_le_mul_of_nonneg_left hI2 hlam_pos.le
    dsimp only [T12_fn]; rw [abs_mul, abs_of_pos q.one_sub_rho_pos]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      q.one_sub_rho_pos.le
  have hA : Tendsto A_fn (𝓝[<] pc.critLam) (𝓝 (pc.α * (pc.batchRatioMean + 1 / 2))) := by
    have hlim := (tendsto_const_nhds (x := pc.α / 2)).add ((tendsto_const_nhds (x := pc.α)).mul
      ((hρ.mul_const pc.batchRatioMean).add (h1ρ.mul_const I_1sub)))
    rwa [show pc.α / 2 + pc.α * (1 * pc.batchRatioMean + 0 * I_1sub) =
      pc.α * (pc.batchRatioMean + 1 / 2) by ring] at hlim
  have hB : Tendsto B_fn (𝓝[<] pc.critLam)
      (𝓝 ((pc.secondService / pc.meanService) * (pc.batchRatioMean + 1 / 2))) := by
    let B_tail : ℝ → ℝ := fun lam' ↦ let ρ := (pc.withRate lam').rho
      (1 - ρ) * ((ρ * pc.secondService / pc.meanService) *
        ∫ ω in (0 : ℝ)..1, Real.exp (ρ * ω) * (1 - pc.pgfK ω))
    have hB_tail : Tendsto B_tail (𝓝[<] pc.critLam) (𝓝 0) := by
      have hBB : Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) *
          ((pc.secondService / pc.meanService) * Real.exp 1)) (𝓝[<] pc.critLam) (𝓝 0) := by
        simpa only [zero_mul] using h1ρ.mul tendsto_const_nhds
      refine tendsto_abs_zero_of_bound hBB fun lam' ↦ ?_
      let q := pc.withRate lam'
      have hint_bd : |∫ ω in (0 : ℝ)..1, Real.exp (q.rho * ω) * (1 - pc.pgfK ω)| ≤ Real.exp 1 := by
        simpa only [mul_comm] using abs_integral_01_mul_exp_le q.rho_pos.le q.rho_lt_one.le
          fun _ hω ↦ pc.one_sub_pgfK_abs_le_one hω
      dsimp only [B_tail]; rw [abs_mul, abs_mul, abs_of_pos q.one_sub_rho_pos, abs_of_nonneg
        (div_nonneg (mul_nonneg q.rho_pos.le pc.secondService_nonneg) pc.meanService_pos.le)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left pc.secondService_nonneg q.rho_lt_one.le) pc.meanService_pos.le)
        hint_bd (abs_nonneg _) (div_nonneg pc.secondService_nonneg pc.meanService_pos.le))
        q.one_sub_rho_pos.le
    have hmain := (((h1ρ.mul ((hρ.mul_const pc.secondService).div_const
        (2 * pc.meanService))).add (((hρ.pow 2).mul_const pc.secondService).div_const
        (2 * pc.meanService))).add (((hρ.mul_const pc.secondService).div_const
        pc.meanService).mul_const pc.batchRatioMean)).sub hB_tail
    rwa [show 0 * (1 * pc.secondService / (2 * pc.meanService)) +
        1 ^ 2 * pc.secondService / (2 * pc.meanService) +
        1 * pc.secondService / pc.meanService * pc.batchRatioMean - 0 =
        (pc.secondService / pc.meanService) * (pc.batchRatioMean + 1 / 2) by ring] at hmain
  have hDm : Tendsto D_main (𝓝[<] pc.critLam)
      (𝓝 ((pc.meanService * pc.secondFactBatch / pc.meanBatch) * (pc.batchRatioMean + 1 / 2))) := by
    let cK := pc.meanService * pc.secondFactBatch / pc.meanBatch
    have hev_fn : D_main = fun lam' ↦ (pc.withRate lam').rho * cK *
        ((pc.withRate lam').delMain1 + (pc.withRate lam').delMain2 +
          (pc.withRate lam').delMain3) := by ext lam'; dsimp only [D_main, cK]; ring
    rw [hev_fn]; simpa [cK] using ((hρ.mul_const cK).mul pc.tendsto_delMain_sum)
  have hDe : Tendsto D_err (𝓝[<] pc.critLam) (𝓝 0) := by
    let cE := 2 * (pc.secondFactBatch / pc.meanBatch) * pc.meanService
    refine tendsto_abs_zero_of_bound (by simpa only [mul_zero] using
      (tendsto_const_nhds (x :=
        cE * Real.exp 1 + cE * (Real.exp 2 + Real.exp 1) + cE * Real.exp 1)).mul h1ρ)
      fun lam' ↦ ?_
    let q := pc.withRate lam'
    have hexp_1 : ∀ ζ ∈ I01, |Real.exp (q.rho * ζ)| ≤ Real.exp 1 := fun ζ hζ ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((mul_le_of_le_one_right q.rho_pos.le hζ.2).trans q.rho_lt_one.le)
    have hc1sub : ContinuousOn (fun η ↦ 1 - q.pgfK η) I01 :=
      continuousOn_const.sub q.continuousOn_pgfK
    have he1 := q.abs_delivery_err_le q.continuousOn_pgfK
      (by fun_prop : Continuous fun t ↦ Real.exp (q.rho * t)) (Real.exp_pos _).le
      (fun _ hη ↦ q.pgfK_abs_le_one hη) hexp_1 (fun u ↦ u) (fun _ ↦ 1)
      measurable_id measurable_const (fun _ hu ↦ hu) (fun _ _ ↦ one_mem_I01) (fun _ hu ↦ hu.2)
    have he2 := q.abs_delivery_err_le hc1sub
      (by unfold nextCycleKer; fun_prop : Continuous (nextCycleKer q.rho))
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (fun _ hη ↦ q.one_sub_pgfK_abs_le_one hη) (fun _ hζ ↦ hnext_bd q hζ)
      (fun u ↦ u) (fun _ ↦ 1) measurable_id measurable_const
      (fun _ hu ↦ hu) (fun _ _ ↦ one_mem_I01) (fun _ hu ↦ hu.2)
    have he3 := q.abs_delivery_err_le hc1sub
      (by fun_prop : Continuous fun t ↦ Real.exp (q.rho * t)) (Real.exp_pos _).le
      (fun _ hη ↦ q.one_sub_pgfK_abs_le_one hη) hexp_1 (fun _ ↦ 0) (fun u ↦ u)
      measurable_const measurable_id (fun _ _ ↦ zero_mem_I01) (fun _ hu ↦ hu) (fun _ hu ↦ hu.1)
    rw [pc.withRate_secondFactBatch lam', pc.withRate_meanBatch lam',
      pc.withRate_meanService lam'] at he1 he2 he3
    dsimp only [D_err, cE]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add he1 he2))
      he3).trans_eq (by ring))
  rw [heq]
  have htot := ((hT12.add hA).add hB).add (hDm.add hDe)
  rwa [show 0 + pc.α * (pc.batchRatioMean + 1 / 2) +
      pc.secondService / pc.meanService * (pc.batchRatioMean + 1 / 2) +
      (pc.meanService * pc.secondFactBatch / pc.meanBatch * (pc.batchRatioMean + 1 / 2) + 0) =
      (pc.α + pc.secondService / pc.meanService +
        pc.meanService * pc.secondFactBatch / pc.meanBatch) * (pc.batchRatioMean + 1 / 2) by
      ring] at htot

end ExhaustiveDeliveryHeavyTraffic

section HeavyTrafficComparisonAndErrata

/-- Heavy-traffic comparison of the mean batch sojourn time under globally gated and exhaustive
polling (`Remark rem:heavy_comp`, `main.tex:1187`):
$\lim_{\rho \uparrow 1}(1 - \rho)(\mathbb{E}[S_{\mathrm{GG}}^B] - \mathbb{E}[S_{\mathrm{EX}}^B]) =
\frac{\alpha}{2} + \left[\frac{\mathbb{E}[B^2]}{2\mathbb{E}[B]} +
\frac{\mathbb{E}[B]\mathbb{E}[K(K-1)]}{2\mathbb{E}[K]}\right]\left(\frac{1}{2} -
\mathbb{E}\left[\frac{K}{K+1}\right]\right)$. -/
theorem tendsto_heavyTraffic_meanGGBatchSojourn_sub_meanEXBatchSojourn (pc : PollingCircle) :
    Tendsto
      (fun lam' ↦ (1 - (pc.withRate lam').rho) *
        ((pc.withRate lam').meanGGBatchSojourn - (pc.withRate lam').meanEXBatchSojourn))
      (𝓝[<] pc.critLam)
      (𝓝 (pc.α / 2 +
        (pc.secondService / (2 * pc.meanService) +
          pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch)) *
        (1 / 2 - pc.batchRatioMean))) := by
  rw [show (fun lam' ↦ (1 - (pc.withRate lam').rho) *
        ((pc.withRate lam').meanGGBatchSojourn - (pc.withRate lam').meanEXBatchSojourn)) =
      fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanGGBatchSojourn -
        (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanEXBatchSojourn from
      funext fun _ ↦ by ring]
  have hsub := pc.tendsto_heavyTraffic_meanGGBatchSojourn.sub
    pc.tendsto_heavyTraffic_meanEXBatchSojourn
  rwa [show (pc.α + pc.secondService / (2 * pc.meanService) +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch)) * (1 / 2 + pc.batchRatioMean) -
      (pc.α + pc.secondService / pc.meanService +
        pc.meanService * pc.secondFactBatch / pc.meanBatch) * pc.batchRatioMean =
      pc.α / 2 + (pc.secondService / (2 * pc.meanService) +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch)) *
        (1 / 2 - pc.batchRatioMean) by ring] at hsub

/-- Repaired heavy-traffic comparison of the mean time to delivery under globally gated and
exhaustive polling (`Remark rem:heavy_comp`, `main.tex:1192–1193` without the spurious factors of
`2` in the denominators):
$\lim_{\rho \uparrow 1}(1 - \rho)(\mathbb{E}[D_{\mathrm{GG}}] - \mathbb{E}[D_{\mathrm{EX}}]) =
\alpha\mathbb{E}\left[\frac{1}{K+1}\right] + \left[\frac{\mathbb{E}[B^2]}{\mathbb{E}[B]} +
\frac{\mathbb{E}[B]\mathbb{E}[K(K-1)]}{\mathbb{E}[K]}\right]\left(\frac{1}{4} -
\mathbb{E}\left[\frac{K}{K+1}\right]\right)$. -/
theorem tendsto_heavyTraffic_meanGGDelivery_sub_meanEXDelivery (pc : PollingCircle) :
    Tendsto
      (fun lam' ↦ (1 - (pc.withRate lam').rho) *
        ((pc.withRate lam').meanGGDelivery - (pc.withRate lam').meanEXDelivery))
      (𝓝[<] pc.critLam)
      (𝓝 (pc.α * pc.invBatchSuccMean +
        (pc.secondService / pc.meanService +
          pc.meanService * pc.secondFactBatch / pc.meanBatch) *
        (1 / 4 - pc.batchRatioMean))) := by
  rw [show (fun lam' ↦ (1 - (pc.withRate lam').rho) *
      ((pc.withRate lam').meanGGDelivery - (pc.withRate lam').meanEXDelivery)) =
    fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanGGDelivery -
      (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanEXDelivery from funext fun _ ↦ by ring]
  have hsub := pc.tendsto_heavyTraffic_meanGGDelivery.sub pc.tendsto_heavyTraffic_meanEXDelivery
  rwa [show (3 / 2 : ℝ) * (pc.α + pc.secondService / (2 * pc.meanService) +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch)) -
      (pc.α + pc.secondService / pc.meanService +
        pc.meanService * pc.secondFactBatch / pc.meanBatch) * (pc.batchRatioMean + 1 / 2) =
      pc.α * pc.invBatchSuccMean + (pc.secondService / pc.meanService +
        pc.meanService * pc.secondFactBatch / pc.meanBatch) * (1 / 4 - pc.batchRatioMean) by
      linear_combination -pc.α * pc.invBatchSuccMean_add_batchRatioMean] at hsub

/-- Printed delivery comparison formula from `Remark rem:heavy_comp` (`main.tex:1193`), which
carries extraneous factors of `2` in the denominators multiplying
`(1 / 4 - pc.batchRatioMean)`. -/
def printedHeavyCompDeliveryDiff (pc : PollingCircle) : ℝ :=
  pc.α * pc.invBatchSuccMean +
    (pc.secondService / (2 * pc.meanService) +
      pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch)) *
    (1 / 4 - pc.batchRatioMean)

/-- Definitional formula for `PollingCircle.printedHeavyCompDeliveryDiff`. -/
theorem printedHeavyCompDeliveryDiff_def (pc : PollingCircle) :
    pc.printedHeavyCompDeliveryDiff =
      pc.α * pc.invBatchSuccMean +
        (pc.secondService / (2 * pc.meanService) +
          pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch)) *
        (1 / 4 - pc.batchRatioMean) := (rfl)

/-- For every `PollingCircle`, `1 / 2 ≤ pc.batchRatioMean` since $K \ge 1$ almost surely. -/
theorem half_le_batchRatioMean (pc : PollingCircle) : 1 / 2 ≤ pc.batchRatioMean := by
  have hae : ∀ᵐ k : ℕ ∂pc.batchLaw, (1 / 2 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) :=
    ae_iff.mpr <| measure_mono_null (t := {(0 : ℕ)}) (fun k hk ↦ by
      rcases k with _ | k
      · simp
      · exfalso; apply hk; have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
        rw [le_div_iff₀ (by linarith)]; linarith) pc.hbatch_pos
  rw [batchRatioMean_def]
  simpa using integral_mono_ae (integrable_const _) pc.integrable_batchRatio_batchLaw hae

/-- For every `PollingCircle`, `0 < pc.secondService` since
$\mathbb{E}[B^2] \ge \mathbb{E}[B]^2 > 0$. -/
theorem secondService_pos (pc : PollingCircle) : 0 < pc.secondService := by
  have hvar : 0 ≤ ∫ b : ℝ≥0, ((b : ℝ) - pc.meanService) ^ 2 ∂pc.serviceLaw :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun b : ℝ≥0 ↦ (b : ℝ) ^ 2 - 2 * pc.meanService * (b : ℝ)) pc.serviceLaw :=
    pc.hservice_sq.sub (pc.integrable_coe_serviceLaw.const_mul _)
  have heq : (fun b : ℝ≥0 ↦ ((b : ℝ) - pc.meanService) ^ 2) =
      fun b : ℝ≥0 ↦ ((b : ℝ) ^ 2 - 2 * pc.meanService * (b : ℝ)) + pc.meanService ^ 2 := by
    ext b; ring
  rw [heq, integral_add h1 (integrable_const _),
    integral_sub pc.hservice_sq (pc.integrable_coe_serviceLaw.const_mul _), integral_const_mul,
    ← secondService_def, ← meanService_def, integral_const, smul_eq_mul, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_mul] at hvar
  nlinarith [sq_pos_of_pos pc.meanService_pos]

/-- For every `PollingCircle`, the repaired heavy-traffic delivery comparison limit is strictly
smaller than `pc.printedHeavyCompDeliveryDiff`. -/
theorem heavyTraffic_delivery_diff_lt_printed (pc : PollingCircle) :
    pc.α * pc.invBatchSuccMean +
        (pc.secondService / pc.meanService +
          pc.meanService * pc.secondFactBatch / pc.meanBatch) *
        (1 / 4 - pc.batchRatioMean) <
      pc.printedHeavyCompDeliveryDiff := by
  have hpos1 : 0 < pc.secondService / (2 * pc.meanService) +
      pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch) :=
    add_pos_of_pos_of_nonneg (div_pos pc.secondService_pos (mul_pos two_pos pc.meanService_pos))
      (div_nonneg (mul_nonneg pc.meanService_pos.le pc.secondFactBatch_nonneg)
        (mul_pos two_pos pc.meanBatch_pos).le)
  have hpos2 : 0 < pc.batchRatioMean - 1 / 4 := by linarith [pc.half_le_batchRatioMean]
  have hdiff : pc.printedHeavyCompDeliveryDiff -
      (pc.α * pc.invBatchSuccMean + (pc.secondService / pc.meanService +
        pc.meanService * pc.secondFactBatch / pc.meanBatch) * (1 / 4 - pc.batchRatioMean)) =
      (pc.secondService / (2 * pc.meanService) +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch)) *
        (pc.batchRatioMean - 1 / 4) := by rw [printedHeavyCompDeliveryDiff_def]; ring
  linarith [mul_pos hpos1 hpos2]

/-- For every `PollingCircle`, `(1 - ρ) * (meanGGDelivery - meanEXDelivery)` cannot converge to
`pc.printedHeavyCompDeliveryDiff` in heavy traffic. -/
theorem not_tendsto_heavyTraffic_printedHeavyCompDeliveryDiff (pc : PollingCircle) :
    ¬ Tendsto
      (fun lam' ↦ (1 - (pc.withRate lam').rho) *
        ((pc.withRate lam').meanGGDelivery - (pc.withRate lam').meanEXDelivery))
      (𝓝[<] pc.critLam) (𝓝 pc.printedHeavyCompDeliveryDiff) := by
  intro hprint
  have : NeBot (𝓝[<] pc.critLam) := nhdsLT_neBot pc.critLam
  exact pc.heavyTraffic_delivery_diff_lt_printed.ne
    (tendsto_nhds_unique pc.tendsto_heavyTraffic_meanGGDelivery_sub_meanEXDelivery hprint)

end HeavyTrafficComparisonAndErrata

end PollingCircle

section ErrataWitness

/-- Concrete heavy-traffic delivery comparison witness on `uniformSingleCircle`: the true limit
of $(1 - \rho)(\mathbb{E}[D_{\mathrm{GG}}] - \mathbb{E}[D_{\mathrm{EX}}])$ equals `1 / 4`,
whereas `uniformSingleCircle.printedHeavyCompDeliveryDiff` evaluates to `3 / 8 ≠ 1 / 4`. -/
theorem uniformSingleCircle_heavyTraffic_delivery_diff :
    Tendsto
      (fun lam' ↦ (1 - (uniformSingleCircle.withRate lam').rho) *
        ((uniformSingleCircle.withRate lam').meanGGDelivery -
          (uniformSingleCircle.withRate lam').meanEXDelivery))
      (𝓝[<] uniformSingleCircle.critLam) (𝓝 (1 / 4)) ∧
      uniformSingleCircle.printedHeavyCompDeliveryDiff = 3 / 8 ∧
      (1 / 4 : ℝ) ≠ 3 / 8 ∧
      ¬ Tendsto
        (fun lam' ↦ (1 - (uniformSingleCircle.withRate lam').rho) *
          ((uniformSingleCircle.withRate lam').meanGGDelivery -
            (uniformSingleCircle.withRate lam').meanEXDelivery))
        (𝓝[<] uniformSingleCircle.critLam)
        (𝓝 uniformSingleCircle.printedHeavyCompDeliveryDiff) := by
  have h1 : ∀ f : ℕ → ℝ, ∫ k : ℕ, f k ∂uniformSingleCircle.batchLaw = f 1 := fun f ↦ by
    change ∫ k : ℕ, f k ∂Measure.dirac 1 = f 1; simp
  have h2 : ∀ f : ℝ≥0 → ℝ, ∫ b : ℝ≥0, f b ∂uniformSingleCircle.serviceLaw = f 1 := fun f ↦ by
    change ∫ b : ℝ≥0, f b ∂Measure.dirac (1 : ℝ≥0) = f 1; simp
  have hmK : uniformSingleCircle.meanBatch = 1 := by rw [PollingCircle.meanBatch_def, h1]; norm_num
  have hsK : uniformSingleCircle.secondFactBatch = 0 := by
    rw [PollingCircle.secondFactBatch_def, h1]; norm_num
  have hiK : uniformSingleCircle.invBatchSuccMean = 1 / 2 := by
    rw [PollingCircle.invBatchSuccMean_def, h1]; norm_num
  have hrK : uniformSingleCircle.batchRatioMean = 1 / 2 := by
    rw [PollingCircle.batchRatioMean_def, h1]; norm_num
  have hmB : uniformSingleCircle.meanService = 1 := by
    rw [PollingCircle.meanService_def, h2]; norm_num
  have hsB : uniformSingleCircle.secondService = 1 := by
    rw [PollingCircle.secondService_def, h2]; norm_num
  have hlim := uniformSingleCircle.tendsto_heavyTraffic_meanGGDelivery_sub_meanEXDelivery
  rw [show uniformSingleCircle.α * uniformSingleCircle.invBatchSuccMean +
      (uniformSingleCircle.secondService / uniformSingleCircle.meanService +
        uniformSingleCircle.meanService * uniformSingleCircle.secondFactBatch /
          uniformSingleCircle.meanBatch) * (1 / 4 - uniformSingleCircle.batchRatioMean) =
      1 / 4 by rw [uniformSingleCircle_α, hiK, hrK, hmK, hsK, hmB, hsB]; norm_num] at hlim
  exact ⟨hlim, by rw [PollingCircle.printedHeavyCompDeliveryDiff_def, uniformSingleCircle_α, hiK,
    hrK, hmK, hsK, hmB, hsB]; norm_num, by norm_num,
    uniformSingleCircle.not_tendsto_heavyTraffic_printedHeavyCompDeliveryDiff⟩

/-- Existence of a genuine `PollingCircle` witness showing that the printed formula for
$\lim_{\rho \uparrow 1}(1 - \rho)(\mathbb{E}[D_{\mathrm{GG}}] - \mathbb{E}[D_{\mathrm{EX}}])$
in Remark `rem:heavy_comp` disagrees with the true heavy-traffic limit. -/
theorem exists_pollingCircle_rem_heavy_comp_printed_counterexample :
    ∃ pc : PollingCircle, ¬ Tendsto
      (fun lam' ↦ (1 - (pc.withRate lam').rho) *
        ((pc.withRate lam').meanGGDelivery - (pc.withRate lam').meanEXDelivery))
      (𝓝[<] pc.critLam) (𝓝 pc.printedHeavyCompDeliveryDiff) :=
  ⟨uniformSingleCircle, uniformSingleCircle.not_tendsto_heavyTraffic_printedHeavyCompDeliveryDiff⟩

end ErrataWitness

end Papers.arxiv_2503_04448
