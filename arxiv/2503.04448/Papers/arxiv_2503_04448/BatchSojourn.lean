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

public import Papers.arxiv_2503_04448.ExhaustiveFPE

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2503_04448.CircleTransforms

/-!
# Mean Batch Sojourn Time under Exhaustive Polling

Conditional and deconditioned mean batch sojourn time $\mathbb{E}[S^B]$ under exhaustive polling
on the unit circle, exact closed-form integral formula in terms of the batch-size PGF $\tilde{K}$
and batch-excess customer-spread density $f_K$, algebraic rewriting of the travel-time
($\alpha$) contribution, and perturbation sensitivity bound with respect to approximations of
$f_K$ and $g_K^*$ for Tim Engels, Ivo Adan, Onno Boxma, and Jacques Resing, *Polling on a circle
with non-uniform batch arrivals* (`arXiv:2503.04448`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle.condBatchSojourn`, `expectedBatchSojournOfSpread`,
  `meanEXBatchSojourn`, `approxBatchSojourn`: conditional batch sojourn time, deconditioning
  functional, exact mean batch sojourn time, and surrogate formula.
* `Papers.«arxiv-2503.04448».PollingCircle.circleIntegral_fAlpha_mul_expectedS`,
  `serverDensity_mul_circleIntegral_fBR_mul_expectedS`: circular integral reductions for
  $f_\alpha$ and $f_{B^R}$ against $\mathbb{E}[S(y, x)]$.
* `Papers.«arxiv-2503.04448».PollingCircle.meanEXBatchSojourn_eq_deconditioned`,
  `batchSojourn_alpha_part_eq`, `batchSojourn_residual_part_eq`, `batchSojourn_batch_part_eq`,
  `meanEXBatchSojourn_eq_approxBatchSojourn`, `meanEXBatchSojourn_eq`: deconditioned expansion
  and exact mean batch sojourn time theorem.
* `Papers.«arxiv-2503.04448».PollingCircle.alpha_term_batchSojourn_expand`,
  `alpha_term_batchSojourn_eq`: expansion and simplification of the $\alpha$-term.
* `Papers.«arxiv-2503.04448».PollingCircle.abs_meanEXBatchSojourn_sub_approxBatchSojourn_le`,
  `abs_meanEXBatchSojourn_sub_approxBatchSojourn_fOfG_le`: approximation error bounds for the mean
  batch sojourn time.

## Source correspondence

* Section 5 (`main.tex`, `sec:sojourn`, lines 815–860):
  conditioning `\eqref{eq:batchsojourn_conditioning}`–`\eqref{eq:condbatchsojourn}`, Theorem
  `thm:batchsojourn` (`\eqref{eq:batchsojourn}`), and the $\alpha$-term remark.
* Appendix A (`main.tex`, `app:proofs`, lines 1465–1581): integral identities
  `\eqref{eq:intfalpha_sb}`–`\eqref{eq:intfbr_sb}`, deconditioned representation
  `\eqref{eq:thisformulaislong_buthasbraces}`, and simplifications `(i)`–`(iii)`.
* Appendix C.2 (`main.tex`, `sec:5sojournerror`, lines 2456–2483): error bound for
  $\hat{\mathbb{E}}[S^B]$.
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
private lemma mem_I01_of_uIcc {x : ℝ} (hx : x ∈ Set.uIcc (0 : ℝ) 1) : x ∈ I01 :=
  (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx : x ∈ Set.Icc (0 : ℝ) 1)

private lemma ii_iff_iIcc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} :
    IntervalIntegrable g volume a b ↔ Integrable g (volume.restrict (Set.Icc a b)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Set.Icc a b, g x = ∫ x in a..b, g x :=
  integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le hab).symm

private lemma measurable_ind_Icc_of_eq {g gm : ℝ → ℝ} (hgm : Measurable gm)
    (heq : ∀ u ∈ I01, g u = gm u) : Measurable (I01.indicator g) :=
  (Set.indicator_congr heq).symm ▸ hgm.indicator measurableSet_Icc

private lemma measurable_ind_Icc2_of_eq {K : ℝ → ℝ → ℝ} {Km : ℝ × ℝ → ℝ} (hKm : Measurable Km)
    (heq : ∀ u ∈ I01, ∀ v ∈ I01, K u v = Km (u, v)) :
    Measurable ((I01 ×ˢ I01).indicator (Function.uncurry K)) :=
  (Set.indicator_congr (s := I01 ×ˢ I01) (f := Function.uncurry K) fun _ h ↦
    heq _ h.1 _ h.2).symm ▸ hKm.indicator (measurableSet_Icc.prod measurableSet_Icc)

private structure BddMeas1 (g : ℝ → ℝ) : Prop where
  meas : Measurable (I01.indicator g)
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ I01, |g u| ≤ C

private structure BddMeas2 (K : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable ((I01 ×ˢ I01).indicator (Function.uncurry K))
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ I01, ∀ v ∈ I01, |K u v| ≤ C

private lemma BddMeas1.congr_Icc {g h : ℝ → ℝ} (hg : BddMeas1 g) (heq : ∀ u ∈ I01, g u = h u) :
    BddMeas1 h := let ⟨C, h0, hC⟩ := hg.bdd
  ⟨measurable_ind_Icc_of_eq hg.meas fun u hu ↦ by rw [Set.indicator_of_mem hu, heq u hu],
    C, h0, fun u hu ↦ heq u hu ▸ hC u hu⟩
private lemma BddMeas1.const (c : ℝ) : BddMeas1 (fun _ ↦ c) :=
  ⟨measurable_const.indicator measurableSet_Icc, |c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩
private lemma BddMeas1.add {g h : ℝ → ℝ} (hg : BddMeas1 g) (hh : BddMeas1 h) :
    BddMeas1 (fun u ↦ g u + h u) := let ⟨Cg, h0g, hCg⟩ := hg.bdd; let ⟨Ch, h0h, hCh⟩ := hh.bdd
  ⟨(Set.indicator_add I01 g h).symm ▸ hg.meas.add hh.meas, Cg + Ch, add_nonneg h0g h0h,
    fun u hu ↦ (abs_add_le _ _).trans (add_le_add (hCg u hu) (hCh u hu))⟩
private lemma BddMeas1.mul {g h : ℝ → ℝ} (hg : BddMeas1 g) (hh : BddMeas1 h) :
    BddMeas1 (fun u ↦ g u * h u) := let ⟨Cg, h0g, hCg⟩ := hg.bdd; let ⟨Ch, h0h, hCh⟩ := hh.bdd
  ⟨(Set.indicator_mul I01 g h).symm ▸ hg.meas.mul hh.meas, Cg * Ch, mul_nonneg h0g h0h,
    fun u hu ↦ abs_mul (g u) (h u) ▸ mul_le_mul (hCg u hu) (hCh u hu) (abs_nonneg _) h0g⟩
private lemma BddMeas1.smul (c : ℝ) {g : ℝ → ℝ} (hg : BddMeas1 g) :
    BddMeas1 (fun u ↦ c * g u) := (BddMeas1.const c).mul hg
private lemma BddMeas1.sub {g h : ℝ → ℝ} (hg : BddMeas1 g) (hh : BddMeas1 h) :
    BddMeas1 (fun u ↦ g u - h u) := (hg.add (hh.smul (-1))).congr_Icc fun _ _ ↦ by ring
private lemma BddMeas1.abs {g : ℝ → ℝ} (hg : BddMeas1 g) :
    BddMeas1 (fun u ↦ |g u|) := let ⟨C, h0, hC⟩ := hg.bdd
  ⟨measurable_ind_Icc_of_eq (continuous_abs.measurable.comp hg.meas) fun u hu ↦ by
      rw [Function.comp_apply, Set.indicator_of_mem hu],
    C, h0, fun u hu ↦ by simpa only [abs_abs] using hC u hu⟩
private lemma BddMeas1.intervalIntegrable {g : ℝ → ℝ} (hg : BddMeas1 g) :
    IntervalIntegrable g volume 0 1 := let ⟨C, _, hC⟩ := hg.bdd
  (ii_iff_iIcc zero_le_one).mpr ⟨hg.meas.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hu ↦ Set.indicator_of_mem hu g),
    HasFiniteIntegral.of_bounded (C := C) ((ae_restrict_mem measurableSet_Icc).mono hC)⟩

private lemma BddMeas2.congr_Icc {K L : ℝ → ℝ → ℝ} (hK : BddMeas2 K)
    (heq : ∀ u ∈ I01, ∀ v ∈ I01, K u v = L u v) : BddMeas2 L := let ⟨C, h0, hC⟩ := hK.bdd
  ⟨measurable_ind_Icc2_of_eq hK.meas fun u hu v hv ↦ by
      simp only [Set.indicator_of_mem (Set.mk_mem_prod hu hv), Function.uncurry, heq u hu v hv],
    C, h0, fun u hu v hv ↦ heq u hu v hv ▸ hC u hu v hv⟩
private lemma BddMeas2.add {F G : ℝ → ℝ → ℝ} (hF : BddMeas2 F) (hG : BddMeas2 G) :
    BddMeas2 (fun u v ↦ F u v + G u v) :=
  let ⟨CF, h0F, hCF⟩ := hF.bdd; let ⟨CG, h0G, hCG⟩ := hG.bdd
  ⟨(Set.indicator_add (I01 ×ˢ I01) (Function.uncurry F) (Function.uncurry G)).symm ▸
      hF.meas.add hG.meas, CF + CG, add_nonneg h0F h0G,
    fun u hu v hv ↦ (abs_add_le _ _).trans (add_le_add (hCF u hu v hv) (hCG u hu v hv))⟩
private lemma BddMeas2.mul {F G : ℝ → ℝ → ℝ} (hF : BddMeas2 F) (hG : BddMeas2 G) :
    BddMeas2 (fun u v ↦ F u v * G u v) :=
  let ⟨CF, h0F, hCF⟩ := hF.bdd; let ⟨CG, h0G, hCG⟩ := hG.bdd
  ⟨(Set.indicator_mul (I01 ×ˢ I01) (Function.uncurry F) (Function.uncurry G)).symm ▸
      hF.meas.mul hG.meas, CF * CG, mul_nonneg h0F h0G, fun u hu v hv ↦ abs_mul (F u v) (G u v) ▸
      mul_le_mul (hCF u hu v hv) (hCG u hu v hv) (abs_nonneg _) h0F⟩
private lemma BddMeas2.swap {F : ℝ → ℝ → ℝ} (hF : BddMeas2 F) : BddMeas2 (fun u v ↦ F v u) :=
  let ⟨C, h0, hC⟩ := hF.bdd
  ⟨measurable_ind_Icc2_of_eq (hF.meas.comp (measurable_snd.prodMk measurable_fst)) fun _ hu _ hv ↦
      by simp only [Function.comp_apply, Set.indicator_of_mem (Set.mk_mem_prod hv hu)]; rfl,
    C, h0, fun u hu v hv ↦ hC v hv u hu⟩
private lemma BddMeas1.fst {g : ℝ → ℝ} (hg : BddMeas1 g) : BddMeas2 (fun u _ ↦ g u) :=
  let ⟨C, h0, hC⟩ := hg.bdd
  ⟨measurable_ind_Icc2_of_eq (hg.meas.comp measurable_fst) fun _ hu _ _ ↦ by simp [hu],
    C, h0, fun u hu _ _ ↦ hC u hu⟩
private lemma BddMeas1.snd {g : ℝ → ℝ} (hg : BddMeas1 g) : BddMeas2 (fun _ v ↦ g v) := hg.fst.swap
private lemma BddMeas2.const (c : ℝ) : BddMeas2 (fun _ _ ↦ c) := (BddMeas1.const c).fst
private lemma BddMeas2.smul (c : ℝ) {F : ℝ → ℝ → ℝ} (hF : BddMeas2 F) :
    BddMeas2 (fun u v ↦ c * F u v) := (BddMeas2.const c).mul hF
private lemma BddMeas2.sub {F G : ℝ → ℝ → ℝ} (hF : BddMeas2 F) (hG : BddMeas2 G) :
    BddMeas2 (fun u v ↦ F u v - G u v) := (hF.add (hG.smul (-1))).congr_Icc fun _ _ _ _ ↦ by ring
private lemma BddMeas2.abs {F : ℝ → ℝ → ℝ} (hF : BddMeas2 F) :
    BddMeas2 (fun u v ↦ |F u v|) := let ⟨C, h0, hC⟩ := hF.bdd
  ⟨measurable_ind_Icc2_of_eq (continuous_abs.measurable.comp hF.meas) fun u hu v hv ↦ by
      simp only [Function.comp_apply, Set.indicator_of_mem (Set.mk_mem_prod hu hv),
        Function.uncurry],
    C, h0, fun u hu v hv ↦ by simpa only [abs_abs] using hC u hu v hv⟩
private lemma BddMeas2.slice_left {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) {v : ℝ} (hv : v ∈ I01) :
    BddMeas1 (fun u ↦ K u v) := let ⟨C, h0, hC⟩ := hK.bdd
  ⟨measurable_ind_Icc_of_eq (hK.meas.comp (measurable_id.prodMk (measurable_const (a := v))))
      fun _ hu ↦ by
        simp only [Function.comp_apply, id_eq, Set.indicator_of_mem (Set.mk_mem_prod hu hv)]; rfl,
    C, h0, fun u hu ↦ hC u hu v hv⟩
private lemma BddMeas2.slice_right {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) {u : ℝ} (hu : u ∈ I01) :
    BddMeas1 (fun v ↦ K u v) := hK.swap.slice_left hu
private lemma BddMeas2.comp_Icc {F : ℝ → ℝ} (hF : ContinuousOn F I01) {w : ℝ → ℝ → ℝ}
    (hw : BddMeas2 w) (hw_mem : ∀ u ∈ I01, ∀ v ∈ I01, w u v ∈ I01) :
    BddMeas2 (fun u v ↦ F (w u v)) := by
  let cl : ℝ → ℝ := fun z ↦ max 0 (min 1 z)
  have hcl_mem : ∀ z : ℝ, cl z ∈ I01 := fun z ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hFcl : Continuous (fun z ↦ F (cl z)) :=
    hF.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcl_mem
  obtain ⟨w₀, _, hw₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), zero_mem_I01⟩ hF.norm
  refine ⟨measurable_ind_Icc2_of_eq (hFcl.measurable.comp hw.meas) fun u hu v hv ↦ ?_,
    ‖F w₀‖, norm_nonneg _, fun u hu v hv ↦ ?_⟩
  · simp only [Function.comp_apply, Set.indicator_of_mem (Set.mk_mem_prod hu hv),
      Function.uncurry, cl, min_eq_right (hw_mem u hu v hv).2, max_eq_right (hw_mem u hu v hv).1]
  · have hmax : ‖F (w u v)‖ ≤ ‖F w₀‖ := hw₀ (hw_mem u hu v hv)
    simpa only [Real.norm_eq_abs] using hmax
private lemma BddMeas2.of_bddMeasIcc2 {g : ℝ → ℝ → ℝ} (hg : BddMeasIcc2 g) : BddMeas2 g :=
  let ⟨hm, C, hC⟩ := (bddMeasIcc2_iff g).mp hg
  ⟨hm, max 0 C, le_max_left _ _, fun x hx y hy ↦ (hC x hx y hy).trans (le_max_right _ _)⟩
private lemma BddMeas2.integrable_uncurry_prod {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) :
    Integrable (Function.uncurry K) ((volume.restrict I01).prod (volume.restrict I01)) := by
  have : IsFiniteMeasure (volume.restrict I01) := ⟨by simp [I01, Real.volume_Icc]⟩
  obtain ⟨C, _, hC⟩ := hK.bdd
  refine ⟨hK.meas.aestronglyMeasurable.congr ?_, HasFiniteIntegral.of_bounded (C := C) ?_⟩ <;>
    rw [Measure.prod_restrict] <;>
    refine (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p h ↦ ?_
  · exact Set.indicator_of_mem h _
  · exact hC p.1 h.1 p.2 h.2
private lemma BddMeas2.integral_01 {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) :
    BddMeas1 (fun x ↦ ∫ y in (0 : ℝ)..1, K x y) := by
  obtain ⟨C, hC0, hC⟩ := hK.bdd
  have : IsFiniteMeasure (volume.restrict I01) := ⟨by simp [I01, Real.volume_Icc]⟩
  have hsm : StronglyMeasurable (Function.uncurry fun x y ↦
      (I01 ×ˢ I01).indicator (Function.uncurry K) (x, y)) :=
    (hK.meas.comp (measurable_fst.prodMk measurable_snd)).stronglyMeasurable
  refine ⟨measurable_ind_Icc_of_eq (hsm.integral_prod_right (ν := volume.restrict I01)).measurable
      fun x hx ↦ ?_, C, hC0, fun x hx ↦ ?_⟩
  · rw [← integral_Icc_eq_interval zero_le_one]
    exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [Set.indicator_of_mem (Set.mk_mem_prod hx hy)]; rfl
  · calc |∫ y in (0 : ℝ)..1, K x y| = ‖∫ y in (0 : ℝ)..1, K x y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ _ in (0 : ℝ)..1, C := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (ae_of_all _ fun y hy ↦ (Real.norm_eq_abs _).trans_le (hC x hx y ⟨hy.1.le, hy.2⟩))
          intervalIntegrable_const
      _ = C := by simp
private lemma BddMeas2.ite_set {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    {A : ℝ → ℝ → ℝ} (hA : BddMeas2 A) :
    BddMeas2 (fun x y ↦ s.indicator (Function.uncurry A) (x, y)) :=
  let ⟨C, hC0, hC⟩ := hA.bdd
  ⟨measurable_ind_Icc2_of_eq (hA.meas.indicator hs) fun x hx y hy ↦ by
      by_cases h : (x, y) ∈ s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
          Set.indicator_of_mem (Set.mk_mem_prod hx hy)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h],
    C, hC0, fun x hx y hy ↦ by
      classical
      by_cases h : (x, y) ∈ s <;> simp [h, hC x hx y hy, hC0]⟩

private def arcMem (x u y : ℝ) : Prop := (x ≤ y ∧ x ≤ u ∧ u ≤ y) ∨ (y < x ∧ (x ≤ u ∨ u ≤ y))
private lemma measurableSet_arcMem {α : Type*} [MeasurableSpace α] {a b c : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    MeasurableSet {t : α | arcMem (a t) (b t) (c t)} :=
  ((measurableSet_le ha hc).inter ((measurableSet_le ha hb).inter (measurableSet_le hb hc))).union
    ((measurableSet_lt hc ha).inter ((measurableSet_le ha hb).union (measurableSet_le hb hc)))
private lemma arcMem_cycle {u y x : ℝ} (hyu : y ≠ u) (hxu : x ≠ u) :
    arcMem u y x ↔ arcMem y x u := by dsimp only [arcMem]; grind
private lemma indicator_eq_indicator_of_iff {α β : Type*} {s : Set α} {t : Set β}
    {f : α → ℝ} {g : β → ℝ} {a : α} {b : β}
    (hst : a ∈ s ↔ b ∈ t) (hfg : a ∈ s → f a = g b) : s.indicator f a = t.indicator g b := by
  by_cases ha : a ∈ s <;> simp [ha, hst.mp, mt hst.mpr, hfg]
private lemma circleIntegral_eq_setIntegral_arcMem {x y : ℝ} (hx : x ∈ I01) (hy : y ∈ I01)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) : circleIntegral x y g =
      ∫ v, ({v | arcMem x v y} : Set ℝ).indicator g v ∂(volume.restrict I01) := by
  let s : Set ℝ := {v | arcMem x v y}
  rw [setIntegral_indicator (t := s) (measurableSet_arcMem measurable_const measurable_id
    measurable_const), Set.inter_comm]
  rcases le_or_gt x y with hxy | hyx
  · rw [show s ∩ I01 = Set.Icc x y from Set.ext fun _ ↦ by simp [s, arcMem, I01]; grind,
      integral_Icc_eq_interval hxy, circleIntegral_of_le hxy]
  · have hi : IntegrableOn g I01 volume := (ii_iff_iIcc zero_le_one).mp hg
    rw [show s ∩ I01 = Set.Icc x 1 ∪ Set.Icc 0 y from
        Set.ext fun _ ↦ by simp [s, arcMem, I01]; grind,
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.2])
        measurableSet_Icc (hi.mono_set (Set.Icc_subset_Icc hx.1 le_rfl))
        (hi.mono_set (Set.Icc_subset_Icc le_rfl hy.2)),
      integral_Icc_eq_interval hx.2, integral_Icc_eq_interval hy.1, circleIntegral_of_lt hyx]
private lemma abs_circleIntegral_le_circleIntegral_abs {a b : ℝ}
    (ha : a ∈ I01) (hb : b ∈ I01) (f : ℝ → ℝ) :
    |circleIntegral a b f| ≤ circleIntegral a b (fun u ↦ |f u|) := by
  have hstep {c d : ℝ} (hcd : c ≤ d) : |∫ x in c..d, f x| ≤ ∫ x in c..d, |f x| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume) hcd
  rw [circleIntegral_def, circleIntegral_def]; split_ifs with hab
  · exact hstep hab
  · exact (abs_add_le _ _).trans (add_le_add (hstep ha.2) (hstep hb.1))
private lemma BddMeas2.circleIntegral_prod {A B : ℝ → ℝ → ℝ} (hA : BddMeas2 A) (hB : BddMeas2 B) :
    BddMeas2 (fun u y ↦ circleIntegral u y (fun z ↦ A z y * B z u)) := by
  obtain ⟨CA, hCA0, hCA⟩ := hA.bdd; obtain ⟨CB, hCB0, hCB⟩ := hB.bdd
  have : IsFiniteMeasure (volume.restrict I01) := ⟨by simp [I01, Real.volume_Icc]⟩
  have hsm : StronglyMeasurable (Function.uncurry fun (q : ℝ × ℝ) (z : ℝ) ↦
      ({r : (ℝ × ℝ) × ℝ | arcMem r.1.1 r.2 r.1.2}).indicator (fun r : (ℝ × ℝ) × ℝ ↦
        (I01 ×ˢ I01).indicator (Function.uncurry A) (r.2, r.1.2) *
        (I01 ×ˢ I01).indicator (Function.uncurry B) (r.2, r.1.1)) (q, z)) :=
    (((hA.meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
        (hB.meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).indicator
      (measurableSet_arcMem (measurable_fst.comp measurable_fst) measurable_snd
        (measurable_snd.comp measurable_fst))).stronglyMeasurable
  refine ⟨measurable_ind_Icc2_of_eq (hsm.integral_prod_right (ν := volume.restrict I01)).measurable
    fun u hu y hy ↦ ?_, CA * CB, mul_nonneg hCA0 hCB0, fun u hu y hy ↦
      abs_circleIntegral_le_of_bound hu hy (mul_nonneg hCA0 hCB0)
        ((hA.slice_left hy).mul (hB.slice_left hu)).intervalIntegrable fun z hz ↦
        abs_mul (A z y) (B z u) ▸ mul_le_mul (hCA z hz y hy) (hCB z hz u hu) (abs_nonneg _) hCA0⟩
  rw [circleIntegral_eq_setIntegral_arcMem hu hy
    ((hA.slice_left hy).mul (hB.slice_left hu)).intervalIntegrable]
  exact setIntegral_congr_fun measurableSet_Icc fun z hz ↦
    indicator_eq_indicator_of_iff Iff.rfl fun _ ↦ by
      simp only [Set.indicator_of_mem (Set.mk_mem_prod hz hy),
        Set.indicator_of_mem (Set.mk_mem_prod hz hu), Function.uncurry]
private lemma BddMeas2.circleIntegral_snd {A : ℝ → ℝ → ℝ} (hA : BddMeas2 A) :
    BddMeas2 (fun u y ↦ circleIntegral u y (fun z ↦ A z y)) :=
  by simpa only [mul_one] using hA.circleIntegral_prod (BddMeas2.const 1)
private lemma BddMeas2.circleIntegral_fst {B : ℝ → ℝ → ℝ} (hB : BddMeas2 B) :
    BddMeas2 (fun u y ↦ circleIntegral u y (fun z ↦ B u z)) :=
  by simpa only [one_mul] using (BddMeas2.const 1).circleIntegral_prod hB.swap

private lemma integral_ibp_I01 {F F' G G' : ℝ → ℝ}
    (hFc : ContinuousOn F I01) (hGc : ContinuousOn G I01)
    (hFd : ∀ w ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' w) w)
    (hGd : ∀ w ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (G' w) w)
    (hF'c : ContinuousOn F' I01) (hG'c : ContinuousOn G' I01) :
    (∫ w in (0 : ℝ)..1, F' w * G w) + ∫ w in (0 : ℝ)..1, F w * G' w =
      F 1 * G 1 - F 0 * G 0 := by
  have hi1 : IntervalIntegrable (fun w ↦ F' w * G w) volume 0 1 :=
    (hF'c.mul hGc).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun w ↦ F w * G' w) volume 0 1 :=
    (hFc.mul hG'c).intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hFc.mul hGc)
    (fun w hw ↦ (hFd w hw).mul (hGd w hw)) (hi1.add hi2)

end Helpers

namespace PollingCircle

section ModelHelpers

private lemma piCirc_le_one (pc : PollingCircle) {u v : ℝ} (hu : u ∈ I01) (hv : v ∈ I01) :
    circleIntegral u v pc.pi ≤ 1 :=
  (circleIntegral_le_integral_zero_one hu hv pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
    pc.hpi_int
private lemma piCirc_mem_I01 (pc : PollingCircle) {u v : ℝ} (hu : u ∈ I01) (hv : v ∈ I01) :
    circleIntegral u v pc.pi ∈ I01 :=
  ⟨circleIntegral_nonneg hu hv pc.hpi_nonneg, pc.piCirc_le_one hu hv⟩
private lemma bm1_pi (pc : PollingCircle) : BddMeas1 pc.pi :=
  let ⟨M, hM0, hM⟩ := pc.abs_pi_bdd; ⟨pc.hpi_meas.indicator measurableSet_Icc, M, hM0, hM⟩
private lemma bm1_serverDensity (pc : PollingCircle) : BddMeas1 pc.serverDensity :=
  ((pc.bm1_pi.smul pc.rho).add (BddMeas1.const (1 - pc.rho))).congr_Icc
    fun u _ ↦ (pc.serverDensity_def u).symm
private lemma bm2_piCirc (pc : PollingCircle) : BddMeas2 (fun u v ↦ circleIntegral u v pc.pi) :=
  ⟨measurable_indicator_circleIntegral pc.pi_intervalIntegrable, 1, zero_le_one, fun _ hu _ hv ↦
    (abs_of_nonneg (circleIntegral_nonneg hu hv pc.hpi_nonneg)).symm ▸ pc.piCirc_le_one hu hv⟩
private lemma bm2_expCirc (pc : PollingCircle) :
    BddMeas2 (fun u v ↦ Real.exp (pc.rho * circleIntegral u v pc.pi)) :=
  pc.bm2_piCirc.comp_Icc
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    fun _ hu _ hv ↦ pc.piCirc_mem_I01 hu hv
private lemma bm2_expectedS (pc : PollingCircle) : BddMeas2 pc.expectedS :=
  (pc.bm2_expCirc.smul pc.meanService).congr_Icc fun _ _ _ _ ↦ (pc.expectedS_def _ _).symm
private lemma bm2_of_inCPi (pc : PollingCircle) {f : ℝ → ℝ → ℝ} (hf : InCPi pc f) : BddMeas2 f :=
  let ⟨hm, hnn, C, hC0, hbd⟩ := (inCPi_iff pc f).mp hf; let ⟨M, hM0, hM⟩ := pc.abs_pi_bdd
  ⟨hm, C * M, mul_nonneg hC0 hM0, fun u hu v hv ↦ (abs_of_nonneg (hnn u hu v hv)).symm ▸
    (hbd u hu v hv).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM u hu)) hC0)⟩
private lemma continuousOn_pgfK (pc : PollingCircle) : ContinuousOn pc.pgfK I01 :=
  fun _ hw ↦ (pc.hasDerivWithinAt_pgfK hw).continuousWithinAt
private lemma bm2_pgfK_circ (pc : PollingCircle) :
    BddMeas2 (fun u x ↦ pc.pgfK (circleIntegral u x pc.pi)) :=
  pc.bm2_piCirc.comp_Icc pc.continuousOn_pgfK fun _ hu _ hx ↦ pc.piCirc_mem_I01 hu hx
private lemma bm2_pgfKDeriv_circ (pc : PollingCircle) :
    BddMeas2 (fun u x ↦ pc.pgfKDeriv (circleIntegral u x pc.pi)) :=
  pc.bm2_piCirc.comp_Icc pc.continuousOn_pgfKDeriv fun _ hu _ hx ↦ pc.piCirc_mem_I01 hu hx
private lemma bm2_pgfKDeriv2_circ (pc : PollingCircle) :
    BddMeas2 (fun u x ↦ pc.pgfKDeriv2 (circleIntegral u x pc.pi)) :=
  pc.bm2_piCirc.comp_Icc pc.continuousOn_pgfKDeriv2 fun _ hu _ hx ↦ pc.piCirc_mem_I01 hu hx
private lemma integral_pgfKDeriv_eq (pc : PollingCircle) {a b : ℝ} (ha : a ∈ I01)
    (hb : b ∈ I01) (hab : a ≤ b) :
    ∫ w in a..b, pc.pgfKDeriv w = pc.pgfK b - pc.pgfK a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (pc.continuousOn_pgfK.mono (Set.Icc_subset_Icc ha.1 hb.2))
    (fun _ hw ↦ pc.hasDerivAt_pgfK ⟨by linarith [ha.1, hw.1], lt_of_lt_of_le hw.2 hb.2⟩)
    ((Set.uIcc_of_le hab ▸ pc.continuousOn_pgfKDeriv.mono
      (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable)
private lemma circleIntegral_pi_mul_expectedS_eq (pc : PollingCircle) {u x : ℝ}
    (hu : u ∈ I01) (hx : x ∈ I01) :
    circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x) =
      (pc.meanService / pc.rho) * (Real.exp (pc.rho * circleIntegral u x pc.pi) - 1) := by
  have h1 : circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x) =
      pc.meanService * circleIntegral u x
        (fun y ↦ pc.pi y * Real.exp (pc.rho * circleIntegral y x pc.pi)) := by
    rw [← circleIntegral_smul]
    exact circleIntegral_congr_Icc hu hx fun y _ ↦ by rw [pc.expectedS_def]; ring
  rw [h1, show pc.meanService * circleIntegral u x
      (fun y ↦ pc.pi y * Real.exp (pc.rho * circleIntegral y x pc.pi)) =
      (pc.meanService / pc.rho) * (pc.rho * circleIntegral u x
        (fun y ↦ pc.pi y * Real.exp (pc.rho * circleIntegral y x pc.pi))) by
      field_simp [pc.rho_pos.ne'],
    pc.circleIntegral_pi_mul_exp_rho_circleIntegral_right hu hx]
private lemma circleIntegral_serverDensity (pc : PollingCircle) {u x : ℝ}
    (hu : u ∈ I01) (hx : x ∈ I01) :
    circleIntegral u x pc.serverDensity =
      pc.rho * circleIntegral u x pc.pi + (1 - pc.rho) * circleDist u x := by
  have hcongr : circleIntegral u x pc.serverDensity =
      circleIntegral u x (fun z ↦ pc.rho * pc.pi z + (1 - pc.rho)) :=
    circleIntegral_congr_Icc hu hx fun z _ ↦ pc.serverDensity_def z
  rw [hcongr, circleIntegral_add hu hx (pc.pi_intervalIntegrable.const_mul pc.rho)
      intervalIntegrable_const,
    circleIntegral_smul, show (fun _ : ℝ ↦ 1 - pc.rho) = fun _ ↦ (1 - pc.rho) * (1 : ℝ) from
      funext fun _ ↦ (mul_one _).symm,
    circleIntegral_smul, circleIntegral_const_one]
private lemma circleIntegral_rho_pi_exp (pc : PollingCircle) {u x : ℝ}
    (hu : u ∈ I01) (hx : x ∈ I01) :
    circleIntegral u x (fun y ↦ pc.rho * pc.pi y *
        Real.exp (pc.rho * circleIntegral y x pc.pi)) =
      Real.exp (pc.rho * circleIntegral u x pc.pi) - 1 := by
  rw [circleIntegral_congr_Icc hu hx fun _ _ ↦ mul_assoc _ _ _,
    circleIntegral_smul, pc.circleIntegral_pi_mul_exp_rho_circleIntegral_right hu hx]

end ModelHelpers

section ConditionalAndApproximateDefinitions

/-- Conditional expected batch sojourn time
$\mathbb{E}[S^B \mid X^B = x, K = k, S = u]$ as the sum of the furthest customer's service
time and the four extra waiting contributions: server travel, possible residual service at $u$,
the remaining $k - 1$ customers in the batch, and existing customers on the arc $(u, x)$. -/
def condBatchSojourn (pc : PollingCircle) (f : ℝ → ℝ → ℝ) (u x : ℝ) (k : ℕ) : ℝ :=
  pc.meanService + pc.expectedT u x +
    (pc.rho * pc.pi u / pc.serverDensity u) * pc.expectedSR u x +
    (((k : ℝ) - 1) / circleIntegral u x pc.pi) *
      circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x) +
    circleIntegral u x (fun y ↦ f y u * pc.expectedS y x)

/-- Definitional formula for `PollingCircle.condBatchSojourn`. -/
theorem condBatchSojourn_def (pc : PollingCircle) (f : ℝ → ℝ → ℝ) (u x : ℝ) (k : ℕ) :
    pc.condBatchSojourn f u x k =
      pc.meanService + pc.expectedT u x +
        (pc.rho * pc.pi u / pc.serverDensity u) * pc.expectedSR u x +
        (((k : ℝ) - 1) / circleIntegral u x pc.pi) *
          circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x) +
        circleIntegral u x (fun y ↦ f y u * pc.expectedS y x) := (rfl)

private lemma clear_denom_pow {w D : ℝ} {k : ℕ} (hk : 1 ≤ k) (hw0 : w = 0 → D = 0) :
    w ^ (k - 1) * ((((k : ℝ) - 1) / w) * D) = ((k : ℝ) - 1) * w ^ (k - 2) * D := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' hk
  rcases m with _ | n
  · simp
  · by_cases hw : w = 0
    · rw [hw0 hw, hw]; simp
    · rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 1 - 2 = n by omega, pow_succ]
      field_simp [hw]

/-- Denominator-cleared form of `(circleIntegral u x pc.pi) ^ (k - 1) * condBatchSojourn` on
`[0, 1]^2` for all `1 ≤ k`, holding without assuming `circleIntegral u x pc.pi ≠ 0`. -/
theorem pow_mul_condBatchSojourn_eq (pc : PollingCircle) (f : ℝ → ℝ → ℝ) {u x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    (circleIntegral u x pc.pi) ^ (k - 1) * pc.condBatchSojourn f u x k =
      (circleIntegral u x pc.pi) ^ (k - 1) *
          (pc.meanService + pc.expectedT u x +
            (pc.rho * pc.pi u / pc.serverDensity u) * pc.expectedSR u x +
            circleIntegral u x (fun y ↦ f y u * pc.expectedS y x)) +
        ((k : ℝ) - 1) * (circleIntegral u x pc.pi) ^ (k - 2) *
          circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x) := by
  have hclear := clear_denom_pow (w := circleIntegral u x pc.pi)
    (D := circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x)) hk fun hw0 ↦ by
    rw [pc.circleIntegral_pi_mul_expectedS_eq hu hx, hw0, mul_zero, Real.exp_zero, sub_self,
      mul_zero]
  rw [pc.condBatchSojourn_def]; linear_combination hclear

/-- Unconditional expected batch sojourn time $\mathbb{E}[S^B]$ associated with a
customer-spread density `f`, integrating over stationary server location `u`, furthest customer
location `x`, and batch size `k ≥ 1`. -/
def expectedBatchSojournOfSpread (pc : PollingCircle) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
    (∑' k : ℕ, if k = 0 then 0 else
      pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
        (circleIntegral u x pc.pi) ^ (k - 1) * pc.condBatchSojourn f u x k)

/-- Definitional formula for `PollingCircle.expectedBatchSojournOfSpread`. -/
theorem expectedBatchSojournOfSpread_def (pc : PollingCircle) (f : ℝ → ℝ → ℝ) :
    pc.expectedBatchSojournOfSpread f =
      ∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
        (∑' k : ℕ, if k = 0 then 0 else
          pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
            (circleIntegral u x pc.pi) ^ (k - 1) * pc.condBatchSojourn f u x k) := (rfl)

/-- Exact mean batch sojourn time $\mathbb{E}[S^B]$ under exhaustive polling, evaluated at the
canonical customer-spread fixed-point solution `pc.fSolution`. -/
def meanEXBatchSojourn (pc : PollingCircle) : ℝ :=
  pc.expectedBatchSojournOfSpread pc.fSolution

/-- Definitional formula for `PollingCircle.meanEXBatchSojourn`. -/
theorem meanEXBatchSojourn_def (pc : PollingCircle) :
    pc.meanEXBatchSojourn = pc.expectedBatchSojournOfSpread pc.fSolution := (rfl)

/-- Surrogate closed-form mean batch sojourn time formula evaluated at an approximation `fKHat`
of the batch-excess customer-spread component $f_K$. -/
def approxBatchSojourn (pc : PollingCircle) (fKHat : ℝ → ℝ → ℝ) : ℝ :=
  pc.meanService + pc.α / (1 - pc.rho) -
    (pc.α / (1 - pc.rho)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
      ∫ x in (0 : ℝ)..1, pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) +
    pc.rho * (1 + pc.rho) * pc.secondService / (2 * (1 - pc.rho) * pc.meanService) -
    (pc.rho ^ 2 * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
      (∫ x in (0 : ℝ)..1, pc.pgfK x) +
    (1 / pc.lam) * (Real.exp pc.rho - 1) - pc.meanService * Real.exp pc.rho +
    pc.rho * pc.meanService * (∫ x in (0 : ℝ)..1, pc.pgfK x * Real.exp (pc.rho * x)) +
    (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
      pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
        circleIntegral u x
          (fun y ↦ fKHat y u * pc.meanService * Real.exp (pc.rho * circleIntegral y x pc.pi)))

/-- Definitional formula for `PollingCircle.approxBatchSojourn`. -/
theorem approxBatchSojourn_def (pc : PollingCircle) (fKHat : ℝ → ℝ → ℝ) :
    pc.approxBatchSojourn fKHat =
      pc.meanService + pc.α / (1 - pc.rho) -
        (pc.α / (1 - pc.rho)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
          ∫ x in (0 : ℝ)..1, pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) +
        pc.rho * (1 + pc.rho) * pc.secondService / (2 * (1 - pc.rho) * pc.meanService) -
        (pc.rho ^ 2 * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
          (∫ x in (0 : ℝ)..1, pc.pgfK x) +
        (1 / pc.lam) * (Real.exp pc.rho - 1) - pc.meanService * Real.exp pc.rho +
        pc.rho * pc.meanService * (∫ x in (0 : ℝ)..1, pc.pgfK x * Real.exp (pc.rho * x)) +
        (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
          pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
            circleIntegral u x
              (fun y ↦ fKHat y u * pc.meanService *
                Real.exp (pc.rho * circleIntegral y x pc.pi))) := (rfl)

end ConditionalAndApproximateDefinitions

section AppendixALemmas

/-- Circular integral identity for the travel-time spread component $f_\alpha$: for all
$u, x \in [0, 1]$,
$\int_u^{x*} f_\alpha(y, u) \mathbb{E}[S(y, x)]\,\mathrm{d}y =
\frac{\alpha}{1 - \rho} \int_u^{x*} [\rho \pi(y) + 1 - \rho]\,\mathrm{d}y -
\mathbb{E}[T(u, x)]$. -/
theorem circleIntegral_fAlpha_mul_expectedS (pc : PollingCircle) {u x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    circleIntegral u x (fun y ↦ pc.fAlpha y u * pc.expectedS y x) =
      (pc.α / (1 - pc.rho)) * circleIntegral u x pc.serverDensity - pc.expectedT u x := by
  let g : ℝ → ℝ := fun y ↦ pc.rho * pc.pi y * Real.exp (pc.rho * circleIntegral y x pc.pi)
  have hg : BddMeas1 g :=
    ((pc.bm1_pi.smul pc.rho).mul (pc.bm2_expCirc.slice_left hx)).congr_Icc fun _ _ ↦ rfl
  have hsd_u : BddMeas1 (fun y ↦ circleIntegral u y pc.serverDensity) :=
    pc.bm1_serverDensity.snd.circleIntegral_fst.slice_right hu
  have hg_sd : BddMeas1 (fun y ↦ g y * circleIntegral u y pc.serverDensity) := hg.mul hsd_u
  have hfub : circleIntegral u x (fun y ↦ g y * circleIntegral u y pc.serverDensity) =
      circleIntegral u x (fun z ↦ pc.serverDensity z *
        (Real.exp (pc.rho * circleIntegral z x pc.pi) - 1)) := by
    rw [circleIntegral_fubini_triangle hu hx hg.intervalIntegrable
      pc.serverDensity_intervalIntegrable]
    exact circleIntegral_congr_Icc hu hx fun z hz ↦ by
      rw [pc.circleIntegral_rho_pi_exp hz hx]
  have hexp_split : circleIntegral u x
      (fun z ↦ pc.serverDensity z * (Real.exp (pc.rho * circleIntegral z x pc.pi) - 1)) =
      (circleIntegral u x g - pc.rho * circleIntegral u x pc.pi) +
        ((1 - pc.rho) * circleIntegral u x (fun z ↦ Real.exp (pc.rho * circleIntegral z x pc.pi)) -
          (1 - pc.rho) * circleDist u x) := by
    have h1 := (hg.sub (pc.bm1_pi.smul pc.rho)).intervalIntegrable
    have h2 := ((pc.bm2_expCirc.slice_left hx).smul (1 - pc.rho)).sub
      (BddMeas1.const (1 - pc.rho)) |>.intervalIntegrable
    rw [circleIntegral_congr_Icc hu hx (fun z _ ↦ by
        rw [pc.serverDensity_def]; dsimp only [g]; ring : ∀ z ∈ I01,
        pc.serverDensity z * (Real.exp (pc.rho * circleIntegral z x pc.pi) - 1) =
          (g z - pc.rho * pc.pi z) +
            ((1 - pc.rho) * Real.exp (pc.rho * circleIntegral z x pc.pi) - (1 - pc.rho))),
      circleIntegral_add hu hx h1 h2,
      circleIntegral_sub hu hx hg.intervalIntegrable (pc.bm1_pi.smul pc.rho).intervalIntegrable,
      circleIntegral_sub hu hx ((pc.bm2_expCirc.slice_left hx).smul (1 - pc.rho)).intervalIntegrable
        intervalIntegrable_const,
      circleIntegral_smul, circleIntegral_smul,
      show (fun _ : ℝ ↦ 1 - pc.rho) = fun _ ↦ (1 - pc.rho) * (1 : ℝ) from funext fun _ ↦ by ring,
      circleIntegral_smul, circleIntegral_const_one]
  have hae : ∀ᵐ y ∂(volume.restrict I01), pc.fAlpha y u * pc.expectedS y x =
      (pc.α / (1 - pc.rho)) * (g y - g y * circleIntegral u y pc.serverDensity) := by
    filter_upwards [ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton u)),
      ae_restrict_mem measurableSet_Icc] with y hyu hy
    have hsym := circleIntegral_add_symm hy hu hyu pc.serverDensity_intervalIntegrable
    rw [pc.integral_serverDensity] at hsym
    have hcyu : circleIntegral y u pc.serverDensity = 1 - circleIntegral u y pc.serverDensity := by
      linarith
    rw [pc.fAlpha_def, pc.expectedS_def, hcyu, pc.rho_def]
    dsimp only [g]; rw [pc.rho_def]; field_simp [pc.one_sub_rho_pos.ne']
  rw [circleIntegral_congr_ae_Icc hu hx hae, circleIntegral_smul,
    circleIntegral_sub hu hx hg.intervalIntegrable hg_sd.intervalIntegrable,
    hfub, hexp_split, pc.expectedT_def, pc.circleIntegral_serverDensity hu hx]
  field_simp [pc.one_sub_rho_pos.ne']; ring

/-- Circular integral identity for the residual-service spread component $f_{B^R}$: for all
$u, x \in [0, 1]$,
$[\rho \pi(u) + 1 - \rho] \int_u^{x*} f_{B^R}(y, u) \mathbb{E}[S(y, x)]\,\mathrm{d}y =
\frac{\rho \mathbb{E}[B^2] \pi(u)}{2 \mathbb{E}[B]} +
\frac{\rho^2 \mathbb{E}[B^2] \pi(u)}{(1 - \rho) \mathbb{E}[B]} \int_u^{x*} \pi(\nu)\,\mathrm{d}\nu -
\rho \pi(u) \mathbb{E}[S^R(u, x)]$. -/
theorem serverDensity_mul_circleIntegral_fBR_mul_expectedS (pc : PollingCircle) {u x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pc.serverDensity u * circleIntegral u x (fun y ↦ pc.fBR y u * pc.expectedS y x) =
      pc.rho * pc.secondService * pc.pi u / (2 * pc.meanService) +
        (pc.rho ^ 2 * pc.secondService * pc.pi u / ((1 - pc.rho) * pc.meanService)) *
          circleIntegral u x pc.pi -
        pc.rho * pc.pi u * pc.expectedSR u x := by
  let g : ℝ → ℝ := fun y ↦ pc.rho * pc.pi y * Real.exp (pc.rho * circleIntegral y x pc.pi)
  have hg : BddMeas1 g :=
    ((pc.bm1_pi.smul pc.rho).mul (pc.bm2_expCirc.slice_left hx)).congr_Icc fun _ _ ↦ rfl
  have hpi_u : BddMeas1 (fun y ↦ circleIntegral u y pc.pi) := pc.bm2_piCirc.slice_right hu
  have hg_pi : BddMeas1 (fun y ↦ g y * circleIntegral u y pc.pi) := hg.mul hpi_u
  have hgu : circleIntegral u x g = Real.exp (pc.rho * circleIntegral u x pc.pi) - 1 :=
    pc.circleIntegral_rho_pi_exp hu hx
  have hfub : circleIntegral u x (fun y ↦ g y * circleIntegral u y pc.pi) =
      (1 / pc.rho) * circleIntegral u x g - circleIntegral u x pc.pi := by
    rw [circleIntegral_fubini_triangle hu hx hg.intervalIntegrable pc.pi_intervalIntegrable]
    have hcongr : circleIntegral u x (fun z ↦ pc.pi z * circleIntegral z x g) =
        circleIntegral u x (fun z ↦ (1 / pc.rho) * g z - pc.pi z) :=
      circleIntegral_congr_Icc hu hx fun z hz ↦ by
        rw [pc.circleIntegral_rho_pi_exp hz hx]; dsimp only [g]; field_simp [pc.rho_pos.ne']
    rw [hcongr, circleIntegral_sub hu hx (hg.smul (1 / pc.rho)).intervalIntegrable
      pc.pi_intervalIntegrable, circleIntegral_smul]
  let c₁ : ℝ := pc.rho * pc.secondService * pc.pi u / (2 * pc.meanService)
  let c₂ : ℝ := pc.rho ^ 2 * pc.secondService * pc.pi u / ((1 - pc.rho) * pc.meanService)
  have hae : ∀ᵐ y ∂(volume.restrict I01), pc.serverDensity u * (pc.fBR y u * pc.expectedS y x) =
      c₁ * g y + c₂ * (g y - g y * circleIntegral u y pc.pi) := by
    filter_upwards [ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton u)),
      ae_restrict_mem measurableSet_Icc] with y hyu hy
    have hsym := circleIntegral_add_symm hy hu hyu pc.pi_intervalIntegrable
    rw [pc.hpi_int] at hsym
    have hcyu : circleIntegral y u pc.pi = 1 - circleIntegral u y pc.pi := by linarith
    rw [pc.fBR_def, pc.expectedS_def, hcyu]
    dsimp only [g, c₁, c₂]
    field_simp [(pc.serverDensity_pos hu).ne', pc.one_sub_rho_pos.ne', pc.meanService_pos.ne']
    rw [pc.rho_def]; ring
  rw [← circleIntegral_smul, circleIntegral_congr_ae_Icc hu hx hae,
    circleIntegral_add hu hx (hg.smul c₁).intervalIntegrable
      ((hg.sub hg_pi).smul c₂).intervalIntegrable,
    circleIntegral_smul, circleIntegral_smul,
    circleIntegral_sub hu hx hg.intervalIntegrable hg_pi.intervalIntegrable,
    hfub, hgu, pc.expectedSR_def, pc.residualServiceMean_def]
  dsimp only [c₁, c₂]
  field_simp [pc.rho_pos.ne', pc.one_sub_rho_pos.ne', pc.meanService_pos.ne']; ring

private lemma integrable_secondFact_pow (pc : PollingCircle) {w : ℝ} (hw : w ∈ I01) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2)) pc.batchLaw := by
  refine pc.integrable_secondFact_batchLaw.mono' (by fun_prop) (ae_of_all _ fun k ↦ ?_)
  rcases k with _ | k
  · norm_num
  · have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
      nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg hk0 (pow_nonneg hw.1 _))]
    exact mul_le_of_le_one_right hk0 (pow_le_one₀ hw.1 hw.2)

private lemma tsum_pi_pow_cond (pc : PollingCircle) {u x A B : ℝ} (hu : u ∈ I01) (hx : x ∈ I01)
    {c : ℕ → ℝ} (hc : ∀ k : ℕ, 1 ≤ k →
      (circleIntegral u x pc.pi) ^ (k - 1) * c k =
        (circleIntegral u x pc.pi) ^ (k - 1) * A +
          ((k : ℝ) - 1) * (circleIntegral u x pc.pi) ^ (k - 2) * B) :
    (∑' k : ℕ, if k = 0 then 0 else pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
        (circleIntegral u x pc.pi) ^ (k - 1) * c k) =
      pc.pi x * (pc.pgfKDeriv (circleIntegral u x pc.pi) * A +
        pc.pgfKDeriv2 (circleIntegral u x pc.pi) * B) := by
  let w := circleIntegral u x pc.pi
  have hw : w ∈ I01 := pc.piCirc_mem_I01 hu hx
  have hi1 : Integrable (fun k : ℕ ↦ (k : ℝ) * w ^ (k - 1)) pc.batchLaw :=
    pc.integrable_natCast_batchLaw.mono' (by fun_prop) (ae_of_all _ fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
        abs_of_nonneg (pow_nonneg hw.1 _)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) (pow_le_one₀ hw.1 hw.2))
  have hi2 := pc.integrable_secondFact_pow hw
  let c1 := pc.pi x * A; let c2 := pc.pi x * B
  have hi_sum : Integrable (fun k : ℕ ↦
      c1 * ((k : ℝ) * w ^ (k - 1)) + c2 * ((k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2))) pc.batchLaw :=
    (hi1.const_mul c1).add (hi2.const_mul c2)
  have hcongr : (fun k : ℕ ↦ if k = 0 then 0 else
        pc.batchLaw.real {k} * (k : ℝ) * pc.pi x * w ^ (k - 1) * c k) =
      fun k : ℕ ↦ pc.batchLaw.real {k} •
        (c1 * ((k : ℝ) * w ^ (k - 1)) + c2 * ((k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2))) := by
    ext k; rcases k with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, smul_eq_mul]
      linear_combination pc.batchLaw.real {m + 1} * ((m + 1 : ℕ) : ℝ) * pc.pi x *
        hc (m + 1) (Nat.succ_pos m)
  dsimp only [w] at hcongr hi_sum hi1 hi2
  rw [hcongr, ← integral_countable hi_sum, integral_add (hi1.const_mul c1) (hi2.const_mul c2),
    integral_const_mul, integral_const_mul, ← pc.pgfKDeriv_def, ← pc.pgfKDeriv2_def]
  dsimp only [c1, c2]; ring

private lemma serverDensity_mul_circleIntegral_fSolution_mul_expectedS (pc : PollingCircle)
    {u x : ℝ} (hu : u ∈ I01) (hx : x ∈ I01) :
    pc.serverDensity u * circleIntegral u x (fun y ↦ pc.fSolution y u * pc.expectedS y x) =
      pc.serverDensity u * ((pc.α / (1 - pc.rho)) * circleIntegral u x pc.serverDensity -
        pc.expectedT u x) +
      (pc.rho * pc.secondService * pc.pi u / (2 * pc.meanService) +
        (pc.rho ^ 2 * pc.secondService * pc.pi u / ((1 - pc.rho) * pc.meanService)) *
          circleIntegral u x pc.pi - pc.rho * pc.pi u * pc.expectedSR u x) +
      pc.serverDensity u * circleIntegral u x (fun y ↦ pc.fKSolution y u * pc.expectedS y x) := by
  have hiA := (((pc.bm2_of_inCPi pc.inCPi_fAlpha).slice_left hu).mul
    (pc.bm2_expectedS.slice_left hx)).intervalIntegrable
  have hiBR := (((pc.bm2_of_inCPi pc.inCPi_fBR).slice_left hu).mul
    (pc.bm2_expectedS.slice_left hx)).intervalIntegrable
  have hiK := (((pc.bm2_of_inCPi pc.inCPi_fKSolution).slice_left hu).mul
    (pc.bm2_expectedS.slice_left hx)).intervalIntegrable
  have hsplit : circleIntegral u x (fun y ↦ pc.fSolution y u * pc.expectedS y x) =
      circleIntegral u x (fun y ↦ pc.fAlpha y u * pc.expectedS y x) +
        circleIntegral u x (fun y ↦ pc.fBR y u * pc.expectedS y x) +
        circleIntegral u x (fun y ↦ pc.fKSolution y u * pc.expectedS y x) := by
    have hc : circleIntegral u x (fun y ↦ pc.fSolution y u * pc.expectedS y x) =
        circleIntegral u x (fun y ↦ (pc.fAlpha y u * pc.expectedS y x +
          pc.fBR y u * pc.expectedS y x) + pc.fKSolution y u * pc.expectedS y x) :=
      circleIntegral_congr_Icc hu hx fun y _ ↦ by rw [pc.fSolution_def]; ring
    rw [hc, circleIntegral_add hu hx (hiA.add hiBR) hiK, circleIntegral_add hu hx hiA hiBR]
  rw [hsplit, mul_add, mul_add, pc.circleIntegral_fAlpha_mul_expectedS hu hx,
    pc.serverDensity_mul_circleIntegral_fBR_mul_expectedS hu hx]

/-- Deconditioned integral expansion of `PollingCircle.meanEXBatchSojourn` obtained by
substituting $f = f_\alpha + f_{B^R} + f_K$ and summing the batch-size series into `pgfKDeriv`
and `pgfKDeriv2`. -/
theorem meanEXBatchSojourn_eq_deconditioned (pc : PollingCircle) :
    pc.meanEXBatchSojourn =
      pc.meanService +
        (pc.α / (1 - pc.rho)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
          ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
            circleIntegral u x pc.serverDensity) +
        (pc.rho * pc.secondService / (2 * pc.meanService)) * (∫ u in (0 : ℝ)..1, pc.pi u *
          ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi)) +
        (pc.rho ^ 2 * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
          (∫ u in (0 : ℝ)..1, pc.pi u * ∫ x in (0 : ℝ)..1,
            pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) * circleIntegral u x pc.pi) +
        (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
          pc.pi x * pc.pgfKDeriv2 (circleIntegral u x pc.pi) *
            circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x)) +
        (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
          pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
            circleIntegral u x (fun y ↦ pc.fKSolution y u * pc.expectedS y x)) := by
  have hfK := pc.bm2_of_inCPi pc.inCPi_fKSolution
  let K0 : ℝ → ℝ → ℝ := fun u x ↦ pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi)
  let K1 : ℝ → ℝ → ℝ := fun u x ↦ K0 u x * circleIntegral u x pc.serverDensity
  let K2 : ℝ → ℝ → ℝ := fun u x ↦ K0 u x * circleIntegral u x pc.pi
  let K3 : ℝ → ℝ → ℝ := fun u x ↦
    pc.pi x * pc.pgfKDeriv2 (circleIntegral u x pc.pi) *
      circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x)
  let K4 : ℝ → ℝ → ℝ := fun u x ↦
    K0 u x * circleIntegral u x (fun y ↦ pc.fKSolution y u * pc.expectedS y x)
  have hK0 : BddMeas2 K0 := pc.bm1_pi.snd.mul pc.bm2_pgfKDeriv_circ
  have hK1 : BddMeas2 K1 := hK0.mul pc.bm1_serverDensity.snd.circleIntegral_fst
  have hK2 : BddMeas2 K2 := hK0.mul pc.bm2_piCirc
  have hK3 : BddMeas2 K3 := (pc.bm1_pi.snd.mul pc.bm2_pgfKDeriv2_circ).mul
    (pc.bm1_pi.fst.mul pc.bm2_expectedS).circleIntegral_snd
  have hK4 : BddMeas2 K4 := hK0.mul ((pc.bm2_expectedS.circleIntegral_prod hfK).congr_Icc
    fun u hu x hx ↦ circleIntegral_congr_Icc hu hx fun _ _ ↦ mul_comm _ _)
  let c₁ := pc.α / (1 - pc.rho)
  let c₂ := pc.rho * pc.secondService / (2 * pc.meanService)
  let c₃ := pc.rho ^ 2 * pc.secondService / ((1 - pc.rho) * pc.meanService)
  let T0 : ℝ → ℝ → ℝ := fun u x ↦ pc.serverDensity u * (pc.meanService * K0 u x)
  let T1 : ℝ → ℝ → ℝ := fun u x ↦ c₁ * (pc.serverDensity u * K1 u x)
  let T2 : ℝ → ℝ → ℝ := fun u x ↦ c₂ * (pc.pi u * K0 u x)
  let T3 : ℝ → ℝ → ℝ := fun u x ↦ c₃ * (pc.pi u * K2 u x)
  let T4 : ℝ → ℝ → ℝ := fun u x ↦ pc.serverDensity u * K3 u x
  let T5 : ℝ → ℝ → ℝ := fun u x ↦ pc.serverDensity u * K4 u x
  have hT0 : (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
      pc.meanService * K0 u x) = pc.meanService := by
    have hinner : ∀ u ∈ I01, (∫ x in (0 : ℝ)..1, pc.meanService * K0 u x) = pc.meanService :=
      fun u hu ↦ by
        dsimp only [K0]
        rw [intervalIntegral.integral_const_mul, integral_pi_mul_comp_circleIntegral_eq hu
            pc.pi_intervalIntegrable pc.hpi_nonneg pc.hpi_int pc.continuousOn_pgfKDeriv,
          pc.integral_pgfKDeriv_eq zero_mem_I01 one_mem_I01 zero_le_one,
          pc.pgfK_one, pc.pgfK_zero, sub_zero, mul_one]
    have hcongr : (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
          pc.meanService * K0 u x) = ∫ u in (0 : ℝ)..1, pc.serverDensity u * pc.meanService :=
      intervalIntegral.integral_congr fun u hu ↦ by rw [hinner u (mem_I01_of_uIcc hu)]
    rw [hcongr, intervalIntegral.integral_mul_const, pc.integral_serverDensity, one_mul]
  have hpt : ∀ u ∈ I01, ∀ x ∈ I01,
      pc.serverDensity u * (∑' k : ℕ, if k = 0 then 0 else pc.batchLaw.real {k} * (k : ℝ) *
        pc.pi x * (circleIntegral u x pc.pi) ^ (k - 1) *
        pc.condBatchSojourn pc.fSolution u x k) =
      T0 u x + T1 u x + T2 u x + T3 u x + T4 u x + T5 u x := by
    intro u hu x hx
    rw [pc.tsum_pi_pow_cond hu hx fun _ hk ↦ pc.pow_mul_condBatchSojourn_eq pc.fSolution hu hx hk]
    have hsol := pc.serverDensity_mul_circleIntegral_fSolution_mul_expectedS hu hx
    have hsd_ne : pc.serverDensity u ≠ 0 := (pc.serverDensity_pos hu).ne'
    dsimp only [T0, T1, T2, T3, T4, T5, K0, K1, K2, K3, K4, c₁, c₂, c₃]
    have h0 : pc.serverDensity u * (pc.pi x * (pc.pgfKDeriv (circleIntegral u x pc.pi) *
          (pc.meanService + pc.expectedT u x +
            (pc.rho * pc.pi u / pc.serverDensity u) * pc.expectedSR u x +
            circleIntegral u x (fun y ↦ pc.fSolution y u * pc.expectedS y x)) +
          pc.pgfKDeriv2 (circleIntegral u x pc.pi) *
            circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x))) =
        pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
          (pc.serverDensity u * pc.meanService + pc.serverDensity u * pc.expectedT u x +
            pc.rho * pc.pi u * pc.expectedSR u x +
            pc.serverDensity u *
              circleIntegral u x (fun y ↦ pc.fSolution y u * pc.expectedS y x)) +
          pc.serverDensity u * (pc.pi x * pc.pgfKDeriv2 (circleIntegral u x pc.pi) *
            circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x)) := by
      field_simp [hsd_ne]
    rw [h0, hsol]; ring
  have hint_x : ∀ u ∈ I01,
      pc.serverDensity u * (∫ x in (0 : ℝ)..1, (∑' k : ℕ, if k = 0 then 0 else
        pc.batchLaw.real {k} * (k : ℝ) * pc.pi x * (circleIntegral u x pc.pi) ^ (k - 1) *
          pc.condBatchSojourn pc.fSolution u x k)) =
      pc.serverDensity u * (∫ x in (0 : ℝ)..1, pc.meanService * K0 u x) +
        c₁ * (pc.serverDensity u * ∫ x in (0 : ℝ)..1, K1 u x) +
        c₂ * (pc.pi u * ∫ x in (0 : ℝ)..1, K0 u x) +
        c₃ * (pc.pi u * ∫ x in (0 : ℝ)..1, K2 u x) +
        pc.serverDensity u * (∫ x in (0 : ℝ)..1, K3 u x) +
        pc.serverDensity u * (∫ x in (0 : ℝ)..1, K4 u x) := by
    intro u hu
    have hi0 := ((hK0.slice_right hu).smul pc.meanService).smul (pc.serverDensity u)
      |>.intervalIntegrable
    have hi1 := ((hK1.slice_right hu).smul (pc.serverDensity u)).smul c₁ |>.intervalIntegrable
    have hi2 := ((hK0.slice_right hu).smul (pc.pi u)).smul c₂ |>.intervalIntegrable
    have hi3 := ((hK2.slice_right hu).smul (pc.pi u)).smul c₃ |>.intervalIntegrable
    have hi4 := (hK3.slice_right hu).smul (pc.serverDensity u) |>.intervalIntegrable
    have hi5 := (hK4.slice_right hu).smul (pc.serverDensity u) |>.intervalIntegrable
    have hcongr : (∫ x in (0 : ℝ)..1, pc.serverDensity u * (∑' k : ℕ, if k = 0 then 0 else
          pc.batchLaw.real {k} * (k : ℝ) * pc.pi x * (circleIntegral u x pc.pi) ^ (k - 1) *
            pc.condBatchSojourn pc.fSolution u x k)) =
        ∫ x in (0 : ℝ)..1, T0 u x + T1 u x + T2 u x + T3 u x + T4 u x + T5 u x :=
      intervalIntegral.integral_congr fun x hx ↦ hpt u hu x (mem_I01_of_uIcc hx)
    rw [← intervalIntegral.integral_const_mul, hcongr,
      intervalIntegral.integral_add ((((hi0.add hi1).add hi2).add hi3).add hi4) hi5,
      intervalIntegral.integral_add (((hi0.add hi1).add hi2).add hi3) hi4,
      intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1]
    simp only [intervalIntegral.integral_const_mul]
  have hI0 := (pc.bm1_serverDensity.mul (hK0.smul pc.meanService).integral_01).intervalIntegrable
  have hI1 := ((pc.bm1_serverDensity.mul hK1.integral_01).smul c₁).intervalIntegrable
  have hI2 := ((pc.bm1_pi.mul hK0.integral_01).smul c₂).intervalIntegrable
  have hI3 := ((pc.bm1_pi.mul hK2.integral_01).smul c₃).intervalIntegrable
  have hI4 := (pc.bm1_serverDensity.mul hK3.integral_01).intervalIntegrable
  have hI5 := (pc.bm1_serverDensity.mul hK4.integral_01).intervalIntegrable
  have houter : (∫ u in (0 : ℝ)..1, pc.serverDensity u * (∫ x in (0 : ℝ)..1, (∑' k : ℕ,
        if k = 0 then 0 else pc.batchLaw.real {k} * (k : ℝ) * pc.pi x *
          (circleIntegral u x pc.pi) ^ (k - 1) * pc.condBatchSojourn pc.fSolution u x k))) =
      ∫ u in (0 : ℝ)..1,
        pc.serverDensity u * (∫ x in (0 : ℝ)..1, pc.meanService * K0 u x) +
          c₁ * (pc.serverDensity u * ∫ x in (0 : ℝ)..1, K1 u x) +
          c₂ * (pc.pi u * ∫ x in (0 : ℝ)..1, K0 u x) +
          c₃ * (pc.pi u * ∫ x in (0 : ℝ)..1, K2 u x) +
          pc.serverDensity u * (∫ x in (0 : ℝ)..1, K3 u x) +
          pc.serverDensity u * (∫ x in (0 : ℝ)..1, K4 u x) :=
    intervalIntegral.integral_congr fun u hu ↦ hint_x u (mem_I01_of_uIcc hu)
  rw [pc.meanEXBatchSojourn_def, pc.expectedBatchSojournOfSpread_def, houter,
    intervalIntegral.integral_add ((((hI0.add hI1).add hI2).add hI3).add hI4) hI5,
    intervalIntegral.integral_add (((hI0.add hI1).add hI2).add hI3) hI4,
    intervalIntegral.integral_add ((hI0.add hI1).add hI2) hI3,
    intervalIntegral.integral_add (hI0.add hI1) hI2,
    intervalIntegral.integral_add hI0 hI1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hT0]

end AppendixALemmas

section BatchSojournFormula

private lemma integral_pi_mul_pgfKDeriv_mul_circleDist (pc : PollingCircle) {u : ℝ}
    (hu : u ∈ I01) :
    ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) * circleDist u x =
      ∫ y in (0 : ℝ)..1, (1 - pc.pgfK (circleIntegral u y pc.pi)) := by
  classical
  let μ₀ : Measure ℝ := volume.restrict I01
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, I01, Real.volume_Icc]⟩
  let g : ℝ → ℝ := fun x ↦ pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi)
  have hg : BddMeas1 g := pc.bm1_pi.mul (pc.bm2_pgfKDeriv_circ.slice_right hu)
  let s : Set (ℝ × ℝ) := {p | arcMem u p.2 p.1}
  have hs : MeasurableSet s :=
    measurableSet_arcMem measurable_const measurable_snd measurable_fst
  let K : ℝ → ℝ → ℝ := fun x y ↦ s.indicator (fun p : ℝ × ℝ ↦ g p.1) (x, y)
  have hK : BddMeas2 K := hg.fst.ite_set hs
  have hlhs : ∫ x in (0 : ℝ)..1, g x * circleDist u x = ∫ x, ∫ y, K x y ∂μ₀ ∂μ₀ := by
    rw [← integral_Icc_eq_interval zero_le_one]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have heq : (∫ y, K x y ∂μ₀) =
        g x * ∫ y, ({y | arcMem u y x} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) y ∂μ₀ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      dsimp only [K, s]; by_cases h : arcMem u y x <;> simp [h]
    rw [heq, ← circleIntegral_eq_setIntegral_arcMem hu hx intervalIntegrable_const,
      circleIntegral_const_one]
  have hrhs : ∫ y, ∫ x, K x y ∂μ₀ ∂μ₀ =
      ∫ y in (0 : ℝ)..1, (1 - pc.pgfK (circleIntegral u y pc.pi)) := by
    rw [← integral_Icc_eq_interval zero_le_one]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with y hyu hy
    have heq_y : (fun x ↦ K x y) =ᵐ[μ₀] ({x | arcMem y x u} : Set ℝ).indicator g := by
      filter_upwards [ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton u))]
        with x hxu
      dsimp only [K, s]
      by_cases h1 : arcMem u y x
      · simp [h1, (arcMem_cycle hyu hxu).mp h1]
      · simp [h1, show ¬ arcMem y x u from fun h ↦ h1 ((arcMem_cycle hyu hxu).mpr h)]
    have hcomp_ae : ∀ᵐ x ∂μ₀, g x = pc.pi x * pc.pgfKDeriv (1 - circleIntegral x u pc.pi) := by
      filter_upwards [ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton u)),
        ae_restrict_mem measurableSet_Icc] with x hxu hx
      have hsym := circleIntegral_add_symm hu hx (Ne.symm hxu) pc.pi_intervalIntegrable
      rw [pc.hpi_int] at hsym
      dsimp only [g]; rw [show circleIntegral u x pc.pi = 1 - circleIntegral x u pc.pi by linarith]
    have hF_cont : ContinuousOn (fun w : ℝ ↦ pc.pgfKDeriv (1 - w)) I01 :=
      pc.continuousOn_pgfKDeriv.comp (continuous_const.sub continuous_id).continuousOn
        fun w hw ↦ ⟨sub_nonneg.mpr hw.2, by linarith [hw.1]⟩
    have hsym_y := circleIntegral_add_symm hy hu hyu pc.pi_intervalIntegrable
    rw [pc.hpi_int] at hsym_y
    have hmem_c : 1 - circleIntegral y u pc.pi ∈ I01 :=
      ⟨sub_nonneg.mpr (pc.piCirc_le_one hy hu),
        by linarith [circleIntegral_nonneg hy hu pc.hpi_nonneg]⟩
    rw [integral_congr_ae heq_y, ← circleIntegral_eq_setIntegral_arcMem hy hu hg.intervalIntegrable,
      circleIntegral_congr_ae_Icc hy hu hcomp_ae,
      pc.circleIntegral_pi_mul_comp_circleIntegral_right hy hu hF_cont,
      intervalIntegral.integral_comp_sub_left pc.pgfKDeriv 1,
      sub_zero, pc.integral_pgfKDeriv_eq hmem_c one_mem_I01 hmem_c.2, pc.pgfK_one,
      show 1 - circleIntegral y u pc.pi = circleIntegral u y pc.pi by linarith]
  rw [hlhs, MeasureTheory.integral_integral_swap hK.integrable_uncurry_prod, hrhs]

/-- Reduction of the travel-time ($\alpha$) integral term in the deconditioned batch sojourn
expansion via circular Fubini and the probability-integral transformation. -/
theorem batchSojourn_alpha_part_eq (pc : PollingCircle) :
    (pc.α / (1 - pc.rho)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
        ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
          circleIntegral u x pc.serverDensity) =
      pc.α / (1 - pc.rho) -
        (pc.α / (1 - pc.rho)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
          ∫ x in (0 : ℝ)..1, pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) := by
  have hinner : ∀ u ∈ I01,
      (∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
          circleIntegral u x pc.serverDensity) =
        1 - ∫ x in (0 : ℝ)..1, pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi) := by
    intro u hu
    have hK_p : BddMeas1 (fun x ↦ pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
        circleIntegral u x pc.pi) :=
      (pc.bm1_pi.mul (pc.bm2_pgfKDeriv_circ.slice_right hu)).mul (pc.bm2_piCirc.slice_right hu)
    have hK_d : BddMeas1 (fun x ↦ pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
        circleDist u x) :=
      ((pc.bm1_pi.mul (pc.bm2_pgfKDeriv_circ.slice_right hu)).mul
        ((BddMeas1.const (1 : ℝ)).snd.circleIntegral_fst.slice_right hu)).congr_Icc
        fun _ _ ↦ by rw [circleIntegral_const_one]
    have hp_eq : ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
        circleIntegral u x pc.pi = pc.batchRatioMean := by
      have hcongr : (∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
            circleIntegral u x pc.pi) =
          ∫ x in (0 : ℝ)..1, pc.pi x * (circleIntegral u x pc.pi *
            pc.pgfKDeriv (circleIntegral u x pc.pi)) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hcm : ContinuousOn (fun w ↦ w * pc.pgfKDeriv w) I01 :=
        continuousOn_id.mul pc.continuousOn_pgfKDeriv
      rw [hcongr, integral_pi_mul_comp_circleIntegral_eq hu pc.pi_intervalIntegrable pc.hpi_nonneg
          pc.hpi_int hcm, pc.integral_mul_pgfKDeriv_eq_batchRatioMean]
    have hK_pi_f : BddMeas1 (fun x ↦ pc.pi x * pc.pgfK (circleIntegral u x pc.pi)) :=
      pc.bm1_pi.mul (pc.bm2_pgfK_circ.slice_right hu)
    have hK_f : BddMeas1 (fun x ↦ pc.pgfK (circleIntegral u x pc.pi)) :=
      pc.bm2_pgfK_circ.slice_right hu
    have hpf_eq : ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfK (circleIntegral u x pc.pi) =
        pc.invBatchSuccMean := by
      rw [integral_pi_mul_comp_circleIntegral_eq hu pc.pi_intervalIntegrable pc.hpi_nonneg
          pc.hpi_int pc.continuousOn_pgfK, pc.integral_pgfK_eq_invBatchSuccMean]
    have hrhs_split : ∫ x in (0 : ℝ)..1, pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi) =
        pc.rho * pc.invBatchSuccMean +
          (1 - pc.rho) * ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi) := by
      have hcongr : (∫ x in (0 : ℝ)..1, pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) =
          ∫ x in (0 : ℝ)..1, pc.rho * (pc.pi x * pc.pgfK (circleIntegral u x pc.pi)) +
            (1 - pc.rho) * pc.pgfK (circleIntegral u x pc.pi) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [pc.serverDensity_def]; ring
      rw [hcongr, intervalIntegral.integral_add (hK_pi_f.smul pc.rho).intervalIntegrable
          (hK_f.smul (1 - pc.rho)).intervalIntegrable,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hpf_eq]
    have hlhs_split : (∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
          circleIntegral u x pc.serverDensity) =
        ∫ x in (0 : ℝ)..1, pc.rho * (pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
            circleIntegral u x pc.pi) +
          (1 - pc.rho) * (pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) * circleDist u x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [pc.circleIntegral_serverDensity hu (mem_I01_of_uIcc hx)]; ring
    rw [hlhs_split, intervalIntegral.integral_add (hK_p.smul pc.rho).intervalIntegrable
        (hK_d.smul (1 - pc.rho)).intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hp_eq, pc.integral_pi_mul_pgfKDeriv_mul_circleDist hu,
      intervalIntegral.integral_sub intervalIntegrable_const hK_f.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, hrhs_split]
    linear_combination pc.rho * pc.invBatchSuccMean_add_batchRatioMean
  have hsd_K : BddMeas1 (fun u ↦ ∫ x in (0 : ℝ)..1,
      pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) :=
    (pc.bm1_serverDensity.snd.mul pc.bm2_pgfK_circ).integral_01
  have houter : (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
        pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) * circleIntegral u x pc.serverDensity) =
      ∫ u in (0 : ℝ)..1, pc.serverDensity u -
        pc.serverDensity u * ∫ x in (0 : ℝ)..1,
          pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [hinner u (mem_I01_of_uIcc hu), mul_sub, mul_one]
  rw [houter, intervalIntegral.integral_sub pc.serverDensity_intervalIntegrable
      (pc.bm1_serverDensity.mul hsd_K).intervalIntegrable, pc.integral_serverDensity]
  ring

/-- Reduction of the residual-service integral terms in the deconditioned batch sojourn
expansion via the probability-integral transformation. -/
theorem batchSojourn_residual_part_eq (pc : PollingCircle) :
    (pc.rho * pc.secondService / (2 * pc.meanService)) * (∫ u in (0 : ℝ)..1, pc.pi u *
        ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi)) +
      (pc.rho ^ 2 * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
        (∫ u in (0 : ℝ)..1, pc.pi u * ∫ x in (0 : ℝ)..1,
          pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) * circleIntegral u x pc.pi) =
      pc.rho * (1 + pc.rho) * pc.secondService / (2 * (1 - pc.rho) * pc.meanService) -
        (pc.rho ^ 2 * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
          (∫ x in (0 : ℝ)..1, pc.pgfK x) := by
  have hi1 : ∀ u ∈ I01,
      (∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi)) = 1 := fun u hu ↦ by
    rw [integral_pi_mul_comp_circleIntegral_eq hu pc.pi_intervalIntegrable pc.hpi_nonneg pc.hpi_int
        pc.continuousOn_pgfKDeriv,
      pc.integral_pgfKDeriv_eq zero_mem_I01 one_mem_I01 zero_le_one, pc.pgfK_one, pc.pgfK_zero,
      sub_zero]
  have hi2 : ∀ u ∈ I01,
      (∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
          circleIntegral u x pc.pi) = 1 - ∫ x in (0 : ℝ)..1, pc.pgfK x := fun u hu ↦ by
    have hcongr : (∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
          circleIntegral u x pc.pi) =
        ∫ x in (0 : ℝ)..1, pc.pi x * (circleIntegral u x pc.pi *
          pc.pgfKDeriv (circleIntegral u x pc.pi)) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hcm : ContinuousOn (fun w ↦ w * pc.pgfKDeriv w) I01 :=
      continuousOn_id.mul pc.continuousOn_pgfKDeriv
    rw [hcongr, integral_pi_mul_comp_circleIntegral_eq hu pc.pi_intervalIntegrable pc.hpi_nonneg
        pc.hpi_int hcm, pc.integral_mul_pgfKDeriv_eq_batchRatioMean,
      pc.integral_pgfK_eq_invBatchSuccMean]
    linarith [pc.invBatchSuccMean_add_batchRatioMean]
  have h1 : (∫ u in (0 : ℝ)..1, pc.pi u *
        ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi)) =
      ∫ u in (0 : ℝ)..1, pc.pi u :=
    intervalIntegral.integral_congr fun u hu ↦ by rw [hi1 u (mem_I01_of_uIcc hu), mul_one]
  have h2 : (∫ u in (0 : ℝ)..1, pc.pi u * ∫ x in (0 : ℝ)..1,
        pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) * circleIntegral u x pc.pi) =
      ∫ u in (0 : ℝ)..1, pc.pi u * (1 - ∫ x in (0 : ℝ)..1, pc.pgfK x) :=
    intervalIntegral.integral_congr fun u hu ↦ by rw [hi2 u (mem_I01_of_uIcc hu)]
  rw [h1, h2, intervalIntegral.integral_mul_const, pc.hpi_int]
  field_simp [pc.one_sub_rho_pos.ne', pc.meanService_pos.ne']; ring

/-- Reduction of the batch-size second-derivative term in the deconditioned batch sojourn
expansion via the probability-integral transformation and two integrations by parts on `[0, 1]`. -/
theorem batchSojourn_batch_part_eq (pc : PollingCircle) :
    (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
        pc.pi x * pc.pgfKDeriv2 (circleIntegral u x pc.pi) *
          circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x)) =
      (1 / pc.lam) * (Real.exp pc.rho - 1) - pc.meanService * Real.exp pc.rho +
        pc.rho * pc.meanService * (∫ x in (0 : ℝ)..1, pc.pgfK x * Real.exp (pc.rho * x)) := by
  let e1 : ℝ → ℝ := fun w ↦ Real.exp (pc.rho * w) - 1
  let e2 : ℝ → ℝ := fun w ↦ Real.exp (pc.rho * w)
  let de : ℝ → ℝ := fun w ↦ pc.rho * Real.exp (pc.rho * w)
  have he2_c : ContinuousOn e2 I01 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have he1_c : ContinuousOn e1 I01 := he2_c.sub continuousOn_const
  have hde_c : ContinuousOn de I01 := continuousOn_const.mul he2_c
  have hde_d : ∀ w : ℝ, HasDerivAt e2 (de w) w := fun w ↦
    (((hasDerivAt_id w).const_mul pc.rho).exp).congr_deriv (by dsimp only [de, id_eq]; ring)
  have hinner : ∀ u ∈ I01,
      (∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv2 (circleIntegral u x pc.pi) *
          circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x)) =
        (pc.meanService / pc.rho) * ∫ w in (0 : ℝ)..1, pc.pgfKDeriv2 w * e1 w := fun u hu ↦ by
    have hcongr : (∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv2 (circleIntegral u x pc.pi) *
          circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x)) =
        (pc.meanService / pc.rho) * ∫ x in (0 : ℝ)..1, pc.pi x *
          (pc.pgfKDeriv2 (circleIntegral u x pc.pi) * e1 (circleIntegral u x pc.pi)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [pc.circleIntegral_pi_mul_expectedS_eq hu (mem_I01_of_uIcc hx)]
      dsimp only [e1]; ring
    have hcm : ContinuousOn (fun w ↦ pc.pgfKDeriv2 w * e1 w) I01 :=
      pc.continuousOn_pgfKDeriv2.mul he1_c
    rw [hcongr, integral_pi_mul_comp_circleIntegral_eq hu pc.pi_intervalIntegrable pc.hpi_nonneg
      pc.hpi_int hcm]
  have hibp1 :
      (∫ w in (0 : ℝ)..1, pc.pgfKDeriv2 w * e1 w) +
        ∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * de w = pc.meanBatch * (Real.exp pc.rho - 1) := by
    have h : (∫ w in (0 : ℝ)..1, pc.pgfKDeriv2 w * e1 w) +
        ∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * de w =
        pc.pgfKDeriv 1 * e1 1 - pc.pgfKDeriv 0 * e1 0 :=
      integral_ibp_I01 pc.continuousOn_pgfKDeriv he1_c
        (fun w hw ↦ pc.hasDerivAt_pgfKDeriv ⟨by linarith [hw.1], hw.2⟩)
        (fun w _ ↦ ((hde_d w).sub_const 1)) pc.continuousOn_pgfKDeriv2 hde_c
    simpa [e1, pc.pgfKDeriv_one] using h
  have hibp2 :
      (∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * e2 w) +
        ∫ w in (0 : ℝ)..1, pc.pgfK w * de w = Real.exp pc.rho := by
    have h : (∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * e2 w) +
        ∫ w in (0 : ℝ)..1, pc.pgfK w * de w = pc.pgfK 1 * e2 1 - pc.pgfK 0 * e2 0 :=
      integral_ibp_I01 pc.continuousOn_pgfK he2_c
        (fun w hw ↦ pc.hasDerivAt_pgfK ⟨by linarith [hw.1], hw.2⟩)
        (fun w _ ↦ hde_d w) pc.continuousOn_pgfKDeriv hde_c
    simpa [e2, pc.pgfK_one, pc.pgfK_zero] using h
  have hmul1 : (∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * de w) =
      pc.rho * ∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * e2 w := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [de, e2]; ring
  have hmul2 : (∫ w in (0 : ℝ)..1, pc.pgfK w * de w) =
      pc.rho * ∫ w in (0 : ℝ)..1, pc.pgfK w * e2 w := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [de, e2]; ring
  rw [hmul1] at hibp1; rw [hmul2] at hibp2
  have houter : (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
        pc.pi x * pc.pgfKDeriv2 (circleIntegral u x pc.pi) *
          circleIntegral u x (fun y ↦ pc.pi y * pc.expectedS y x)) =
      ∫ u in (0 : ℝ)..1, pc.serverDensity u *
        ((pc.meanService / pc.rho) * ∫ w in (0 : ℝ)..1, pc.pgfKDeriv2 w * e1 w) :=
    intervalIntegral.integral_congr fun u hu ↦ by rw [hinner u (mem_I01_of_uIcc hu)]
  rw [houter, intervalIntegral.integral_mul_const, pc.integral_serverDensity, one_mul]
  have hval : (∫ w in (0 : ℝ)..1, pc.pgfKDeriv2 w * e1 w) = pc.meanBatch * (Real.exp pc.rho - 1) -
      pc.rho * (Real.exp pc.rho - pc.rho * ∫ w in (0 : ℝ)..1, pc.pgfK w * e2 w) := by
    linear_combination hibp1 - pc.rho * hibp2
  dsimp only [e2] at hval; rw [hval, pc.rho_def]
  field_simp [pc.hlam.ne', pc.meanBatch_pos.ne', pc.meanService_pos.ne']; ring

/-- Exact mean batch sojourn time `PollingCircle.meanEXBatchSojourn` equals the closed-form
surrogate expression `PollingCircle.approxBatchSojourn` evaluated at `pc.fKSolution`. -/
theorem meanEXBatchSojourn_eq_approxBatchSojourn (pc : PollingCircle) :
    pc.meanEXBatchSojourn = pc.approxBatchSojourn pc.fKSolution := by
  rw [pc.meanEXBatchSojourn_eq_deconditioned, pc.batchSojourn_alpha_part_eq,
    add_assoc (pc.meanService + _), pc.batchSojourn_residual_part_eq,
    pc.batchSojourn_batch_part_eq, pc.approxBatchSojourn_def]
  have htail : (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
      pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
        circleIntegral u x (fun y ↦ pc.fKSolution y u * pc.expectedS y x)) =
      ∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
        pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
          circleIntegral u x (fun y ↦ pc.fKSolution y u * pc.meanService *
            Real.exp (pc.rho * circleIntegral y x pc.pi)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ congr_arg _ ?_
    refine intervalIntegral.integral_congr fun x hx ↦ congr_arg _ ?_
    exact circleIntegral_congr_Icc (mem_I01_of_uIcc hu) (mem_I01_of_uIcc hx)
      fun _ _ ↦ by rw [pc.expectedS_def]; ring
  rw [htail]; ring

/-- Closed-form expression for the exact mean batch sojourn time $\mathbb{E}[S^B]$ under
exhaustive polling in terms of the batch-size PGF $\tilde{K}$ and the batch-excess
customer-spread component $f_K$. -/
theorem meanEXBatchSojourn_eq (pc : PollingCircle) :
    pc.meanEXBatchSojourn =
      pc.meanService + pc.α / (1 - pc.rho) -
        (pc.α / (1 - pc.rho)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
          ∫ x in (0 : ℝ)..1, pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) +
        pc.rho * (1 + pc.rho) * pc.secondService / (2 * (1 - pc.rho) * pc.meanService) -
        (pc.rho ^ 2 * pc.secondService / ((1 - pc.rho) * pc.meanService)) *
          (∫ x in (0 : ℝ)..1, pc.pgfK x) +
        (1 / pc.lam) * (Real.exp pc.rho - 1) - pc.meanService * Real.exp pc.rho +
        pc.rho * pc.meanService * (∫ x in (0 : ℝ)..1, pc.pgfK x * Real.exp (pc.rho * x)) +
        (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
          pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
            circleIntegral u x
              (fun y ↦ pc.fKSolution y u * pc.meanService *
                Real.exp (pc.rho * circleIntegral y x pc.pi))) :=
  pc.meanEXBatchSojourn_eq_approxBatchSojourn

end BatchSojournFormula

section AlphaTermRemark

/-- Four-term expansion of the $\alpha$-dependent integral appearing in
`PollingCircle.meanEXBatchSojourn_eq`, obtained by distributing
$[\rho \pi(u) + 1 - \rho] [\rho \pi(x) + 1 - \rho]$. -/
theorem alpha_term_batchSojourn_expand (pc : PollingCircle) :
    (pc.α / (1 - pc.rho)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
        ∫ x in (0 : ℝ)..1, pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) =
      (pc.rho ^ 2 * pc.α / (1 - pc.rho)) * (∫ u in (0 : ℝ)..1, pc.pi u *
          ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfK (circleIntegral u x pc.pi)) +
        pc.rho * pc.α * (∫ u in (0 : ℝ)..1,
          ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfK (circleIntegral u x pc.pi)) +
        pc.rho * pc.α * (∫ u in (0 : ℝ)..1, pc.pi u *
          ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)) +
        (1 - pc.rho) * pc.α * (∫ u in (0 : ℝ)..1,
          ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)) := by
  let K₁ := pc.bm1_pi.snd.mul pc.bm2_pgfK_circ
  let K₂ := pc.bm2_pgfK_circ
  let g1 : ℝ → ℝ := fun u ↦ ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfK (circleIntegral u x pc.pi)
  let g2 : ℝ → ℝ := fun u ↦ ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)
  have h1 := (pc.bm1_pi.mul K₁.integral_01).intervalIntegrable
  have h2 := K₁.integral_01.intervalIntegrable
  have h3 := (pc.bm1_pi.mul K₂.integral_01).intervalIntegrable
  have h4 := K₂.integral_01.intervalIntegrable
  have hinner : ∀ u ∈ I01,
      pc.serverDensity u * (∫ x in (0 : ℝ)..1,
          pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) =
        pc.rho ^ 2 * (pc.pi u * g1 u) + pc.rho * (1 - pc.rho) * g1 u +
          pc.rho * (1 - pc.rho) * (pc.pi u * g2 u) + (1 - pc.rho) ^ 2 * g2 u := by
    intro u hu
    have hcongr : (∫ x in (0 : ℝ)..1, pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) =
        ∫ x in (0 : ℝ)..1, pc.rho * (pc.pi x * pc.pgfK (circleIntegral u x pc.pi)) +
          (1 - pc.rho) * pc.pgfK (circleIntegral u x pc.pi) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [pc.serverDensity_def]; ring
    rw [hcongr, intervalIntegral.integral_add ((K₁.slice_right hu).smul pc.rho).intervalIntegrable
        ((K₂.slice_right hu).smul (1 - pc.rho)).intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      pc.serverDensity_def]
    dsimp only [g1, g2]; ring
  have houter : (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
        pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) =
      ∫ u in (0 : ℝ)..1,
        pc.rho ^ 2 * (pc.pi u * g1 u) + pc.rho * (1 - pc.rho) * g1 u +
          pc.rho * (1 - pc.rho) * (pc.pi u * g2 u) + (1 - pc.rho) ^ 2 * g2 u :=
    intervalIntegral.integral_congr fun u hu ↦ hinner u (mem_I01_of_uIcc hu)
  rw [houter, intervalIntegral.integral_add
      (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)) (h4.const_mul _),
    intervalIntegral.integral_add ((h1.const_mul _).add (h2.const_mul _)) (h3.const_mul _),
    intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  field_simp [pc.one_sub_rho_pos.ne']

/-- Simplified representation of the $\alpha$-dependent integral in
`PollingCircle.meanEXBatchSojourn_eq`, showing that all dependence on the arrival density $\pi$
collapses to the single double integral
$\int_0^1 \int_0^1 \tilde{K}(\int_u^{x*} \pi)\,\mathrm{d}x\,\mathrm{d}u$. -/
theorem alpha_term_batchSojourn_eq (pc : PollingCircle) :
    (pc.α / (1 - pc.rho)) * (∫ u in (0 : ℝ)..1, pc.serverDensity u *
        ∫ x in (0 : ℝ)..1, pc.serverDensity x * pc.pgfK (circleIntegral u x pc.pi)) =
      pc.α * ((2 * pc.rho - pc.rho ^ 2) / (1 - pc.rho)) * pc.invBatchSuccMean +
        (1 - pc.rho) * pc.α *
          (∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)) := by
  have hpi_x : ∀ u ∈ I01,
      (∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfK (circleIntegral u x pc.pi)) =
        pc.invBatchSuccMean := fun u hu ↦ by
    rw [integral_pi_mul_comp_circleIntegral_eq hu pc.pi_intervalIntegrable pc.hpi_nonneg pc.hpi_int
        pc.continuousOn_pgfK, pc.integral_pgfK_eq_invBatchSuccMean]
  have hterm1 : (∫ u in (0 : ℝ)..1, pc.pi u *
      ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfK (circleIntegral u x pc.pi)) = pc.invBatchSuccMean := by
    have hcongr : (∫ u in (0 : ℝ)..1, pc.pi u *
          ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfK (circleIntegral u x pc.pi)) =
        ∫ u in (0 : ℝ)..1, pc.pi u * pc.invBatchSuccMean :=
      intervalIntegral.integral_congr fun u hu ↦ by rw [hpi_x u (mem_I01_of_uIcc hu)]
    rw [hcongr, intervalIntegral.integral_mul_const, pc.hpi_int, one_mul]
  have hterm2 : (∫ u in (0 : ℝ)..1,
      ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfK (circleIntegral u x pc.pi)) = pc.invBatchSuccMean := by
    have hcongr : (∫ u in (0 : ℝ)..1,
          ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfK (circleIntegral u x pc.pi)) =
        ∫ _ in (0 : ℝ)..1, pc.invBatchSuccMean :=
      intervalIntegral.integral_congr fun u hu ↦ hpi_x u (mem_I01_of_uIcc hu)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  have hterm3 : (∫ u in (0 : ℝ)..1, pc.pi u *
      ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi)) = pc.invBatchSuccMean := by
    let μ₀ : Measure ℝ := volume.restrict I01
    have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, I01, Real.volume_Icc]⟩
    let K : ℝ → ℝ → ℝ := fun u x ↦ pc.pi u * pc.pgfK (circleIntegral u x pc.pi)
    have hK : BddMeas2 K := pc.bm1_pi.fst.mul pc.bm2_pgfK_circ
    have hcongr : ∫ u in (0 : ℝ)..1, pc.pi u *
        ∫ x in (0 : ℝ)..1, pc.pgfK (circleIntegral u x pc.pi) =
        ∫ u, ∫ x, K u x ∂μ₀ ∂μ₀ := by
      rw [← integral_Icc_eq_interval zero_le_one]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul, ← integral_Icc_eq_interval zero_le_one]
    have hswap_eval : ∀ x ∈ I01, (∫ u, K u x ∂μ₀) = pc.invBatchSuccMean := fun x hx ↦ by
      have hae : ∀ᵐ u ∂μ₀, K u x = pc.pi u * pc.pgfK (1 - circleIntegral x u pc.pi) := by
        filter_upwards
          [ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton x)),
            ae_restrict_mem measurableSet_Icc] with u hux hu
        have hsym := circleIntegral_add_symm hu hx hux pc.pi_intervalIntegrable
        rw [pc.hpi_int] at hsym
        dsimp only [K]
        rw [show circleIntegral u x pc.pi = 1 - circleIntegral x u pc.pi by linarith]
      have hF_cont : ContinuousOn (fun w : ℝ ↦ pc.pgfK (1 - w)) I01 :=
        pc.continuousOn_pgfK.comp (continuous_const.sub continuous_id).continuousOn
          fun w hw ↦ ⟨sub_nonneg.mpr hw.2, by linarith [hw.1]⟩
      rw [integral_congr_ae hae, integral_Icc_eq_interval zero_le_one,
        integral_pi_mul_comp_circleIntegral_eq hx pc.pi_intervalIntegrable pc.hpi_nonneg
          pc.hpi_int hF_cont,
        intervalIntegral.integral_comp_sub_left pc.pgfK 1, sub_zero, sub_self,
        pc.integral_pgfK_eq_invBatchSuccMean]
    rw [hcongr, MeasureTheory.integral_integral_swap hK.integrable_uncurry_prod,
      setIntegral_congr_fun measurableSet_Icc hswap_eval, integral_const]
    simp
  rw [pc.alpha_term_batchSojourn_expand, hterm1, hterm2, hterm3]
  field_simp [pc.one_sub_rho_pos.ne']; ring

end AlphaTermRemark

section ApproximationError

private lemma abs_circleIntegral_fK_diff_mul_expectedS_le (pc : PollingCircle)
    {fKHat : ℝ → ℝ → ℝ} (hfHat : BddMeas2 fKHat) {ζ : ℝ}
    (herr : ∀ x ∈ I01, ∀ y ∈ I01,
      |fKHat x y - pc.fKSolution x y| ≤ pc.pi x * pc.pi y / pc.serverDensity y * ζ)
    {u x : ℝ} (hu : u ∈ I01) (hx : x ∈ I01) :
    |circleIntegral u x (fun y ↦ pc.fKSolution y u * pc.meanService *
          Real.exp (pc.rho * circleIntegral y x pc.pi)) -
        circleIntegral u x (fun y ↦ fKHat y u * pc.meanService *
          Real.exp (pc.rho * circleIntegral y x pc.pi))| ≤
      (pc.pi u / pc.serverDensity u) * pc.meanService * ζ *
        ((Real.exp (pc.rho * circleIntegral u x pc.pi) - 1) / pc.rho) := by
  have hfK : BddMeas2 pc.fKSolution := pc.bm2_of_inCPi pc.inCPi_fKSolution
  have hc (f : ℝ → ℝ → ℝ) : circleIntegral u x (fun y ↦ f y u * pc.meanService *
        Real.exp (pc.rho * circleIntegral y x pc.pi)) =
      circleIntegral u x (fun y ↦ f y u * pc.expectedS y x) :=
    circleIntegral_congr_Icc hu hx fun _ _ ↦ by rw [pc.expectedS_def]; ring
  have hi1 := ((hfK.slice_left hu).mul (pc.bm2_expectedS.slice_left hx)).intervalIntegrable
  have hi2 := ((hfHat.slice_left hu).mul (pc.bm2_expectedS.slice_left hx)).intervalIntegrable
  have hsub : circleIntegral u x (fun y ↦ pc.fKSolution y u * pc.meanService *
        Real.exp (pc.rho * circleIntegral y x pc.pi)) -
      circleIntegral u x (fun y ↦ fKHat y u * pc.meanService *
        Real.exp (pc.rho * circleIntegral y x pc.pi)) =
      circleIntegral u x (fun y ↦ (pc.fKSolution y u - fKHat y u) * pc.expectedS y x) := by
    rw [hc pc.fKSolution, hc fKHat, ← circleIntegral_sub hu hx hi1 hi2]
    exact circleIntegral_congr_Icc hu hx fun _ _ ↦ by ring
  have hi_l := (((hfK.sub hfHat).slice_left hu).mul
    (pc.bm2_expectedS.slice_left hx)).intervalIntegrable
  have hc_rhs : circleIntegral u x (fun y ↦ (pc.pi y * pc.pi u / pc.serverDensity u * ζ) *
        pc.expectedS y x) =
      circleIntegral u x (fun y ↦ ((pc.pi u / pc.serverDensity u) * ζ) *
        (pc.pi y * pc.expectedS y x)) :=
    circleIntegral_congr_Icc hu hx fun _ _ ↦ by ring
  have h_rhs_eq : circleIntegral u x (fun y ↦ (pc.pi y * pc.pi u / pc.serverDensity u * ζ) *
        pc.expectedS y x) =
      (pc.pi u / pc.serverDensity u) * pc.meanService * ζ *
        ((Real.exp (pc.rho * circleIntegral u x pc.pi) - 1) / pc.rho) := by
    rw [hc_rhs, circleIntegral_smul, pc.circleIntegral_pi_mul_expectedS_eq hu hx]; ring
  rw [hsub]
  refine (abs_circleIntegral_le_circleIntegral_abs hu hx _).trans ?_
  refine (circleIntegral_mono hu hx hi_l.norm
    ((pc.bm1_pi.mul (pc.bm2_expectedS.slice_left hx)).smul
      ((pc.pi u / pc.serverDensity u) * ζ) |>.congr_Icc fun _ _ ↦ by ring).intervalIntegrable
    fun y hy ↦ ?_).trans_eq h_rhs_eq
  have hS_nn : 0 ≤ pc.expectedS y x := by
    rw [pc.expectedS_def]; exact mul_nonneg pc.meanService_pos.le (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, abs_of_nonneg hS_nn]
  exact mul_le_mul_of_nonneg_right (herr y hy u hu) hS_nn

/-- Perturbation error bound for the mean batch sojourn time under an approximation `fKHat`
of the batch-excess customer-spread density $f_K$: if
$| \hat{f}_K(x, y) - f_K(x, y) | \le \frac{\pi(x) \pi(y)}{\rho \pi(y) + 1 - \rho} \zeta$ on
$[0, 1]^2$, then
$| \mathbb{E}[S^B] - \hat{\mathbb{E}}[S^B] | \le \frac{\mathbb{E}[B] \zeta}{\rho} (e^\rho - 1)$. -/
theorem abs_meanEXBatchSojourn_sub_approxBatchSojourn_le (pc : PollingCircle)
    {fKHat : ℝ → ℝ → ℝ} (hm : BddMeasIcc2 fKHat) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (herr : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |fKHat x y - pc.fKSolution x y| ≤ pc.pi x * pc.pi y / pc.serverDensity y * ζ) :
    |pc.meanEXBatchSojourn - pc.approxBatchSojourn fKHat| ≤
      pc.meanService * ζ / pc.rho * (Real.exp pc.rho - 1) := by
  have hfK : BddMeas2 pc.fKSolution := pc.bm2_of_inCPi pc.inCPi_fKSolution
  have hfHat : BddMeas2 fKHat := BddMeas2.of_bddMeasIcc2 hm
  let I_fn : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun f u x ↦
    pc.serverDensity u * (pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
      circleIntegral u x (fun y ↦ f y u * pc.meanService *
        Real.exp (pc.rho * circleIntegral y x pc.pi)))
  have hI_bm : ∀ {f : ℝ → ℝ → ℝ}, BddMeas2 f → BddMeas2 (I_fn f) := fun hf ↦
    pc.bm1_serverDensity.fst.mul ((pc.bm1_pi.snd.mul pc.bm2_pgfKDeriv_circ).mul
      ((pc.bm2_expectedS.circleIntegral_prod hf).congr_Icc fun u hu x hx ↦
        circleIntegral_congr_Icc hu hx fun _ _ ↦ by rw [pc.expectedS_def]; ring))
  have hIK := hI_bm hfK
  have hIH := hI_bm hfHat
  have hdiff_eq : pc.meanEXBatchSojourn - pc.approxBatchSojourn fKHat =
      ∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (I_fn pc.fKSolution u x - I_fn fKHat u x) := by
    rw [pc.meanEXBatchSojourn_eq_approxBatchSojourn, pc.approxBatchSojourn_def,
      pc.approxBatchSojourn_def]
    have hcongr_in : ∀ (f : ℝ → ℝ → ℝ),
        (∫ u in (0 : ℝ)..1, pc.serverDensity u * ∫ x in (0 : ℝ)..1,
          pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) * circleIntegral u x
            (fun y ↦ f y u * pc.meanService * Real.exp (pc.rho * circleIntegral y x pc.pi))) =
        ∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, I_fn f u x := fun _ ↦
      intervalIntegral.integral_congr fun _ _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [add_sub_add_left_eq_sub, hcongr_in pc.fKSolution, hcongr_in fKHat,
      ← intervalIntegral.integral_sub hIK.integral_01.intervalIntegrable
        hIH.integral_01.intervalIntegrable]
    exact intervalIntegral.integral_congr fun u hu ↦
      (intervalIntegral.integral_sub (hIK.slice_right (mem_I01_of_uIcc hu)).intervalIntegrable
        (hIH.slice_right (mem_I01_of_uIcc hu)).intervalIntegrable).symm
  let Δ : ℝ → ℝ → ℝ := fun u x ↦ I_fn pc.fKSolution u x - I_fn fKHat u x
  have hΔ : BddMeas2 Δ := hIK.sub hIH
  have hΔ_bd : ∀ u ∈ I01, ∀ x ∈ I01, |Δ u x| ≤ (pc.meanService * ζ / pc.rho) *
      (pc.pi u * (pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
        (Real.exp (pc.rho * circleIntegral u x pc.pi) - 1))) := by
    intro u hu x hx
    have hcoef_nn : 0 ≤ pc.serverDensity u * pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) :=
      mul_nonneg (mul_nonneg (pc.serverDensity_nonneg hu) (pc.hpi_nonneg x hx))
        (pc.pgfKDeriv_nonneg (circleIntegral_nonneg hu hx pc.hpi_nonneg))
    have hΔ_eq : Δ u x = pc.serverDensity u * pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
        (circleIntegral u x (fun y ↦ pc.fKSolution y u * pc.meanService *
            Real.exp (pc.rho * circleIntegral y x pc.pi)) -
          circleIntegral u x (fun y ↦ fKHat y u * pc.meanService *
            Real.exp (pc.rho * circleIntegral y x pc.pi))) := by
      dsimp only [Δ, I_fn]; ring
    rw [hΔ_eq, abs_mul, abs_of_nonneg hcoef_nn]
    calc _ ≤ pc.serverDensity u * pc.pi x * pc.pgfKDeriv (circleIntegral u x pc.pi) *
          ((pc.pi u / pc.serverDensity u) * pc.meanService * ζ *
            ((Real.exp (pc.rho * circleIntegral u x pc.pi) - 1) / pc.rho)) :=
          mul_le_mul_of_nonneg_left
            (pc.abs_circleIntegral_fK_diff_mul_expectedS_le hfHat herr hu hx) hcoef_nn
      _ = _ := by field_simp [(pc.serverDensity_pos hu).ne', pc.rho_pos.ne']
  let W : ℝ → ℝ → ℝ := fun u x ↦ pc.pi u * (pc.pi x *
    pc.pgfKDeriv (circleIntegral u x pc.pi) * (Real.exp (pc.rho * circleIntegral u x pc.pi) - 1))
  have hW : BddMeas2 W := pc.bm1_pi.fst.mul ((pc.bm1_pi.snd.mul pc.bm2_pgfKDeriv_circ).mul
    (pc.bm2_expCirc.sub (BddMeas2.const 1)))
  have he1_c : ContinuousOn (fun w : ℝ ↦ Real.exp (pc.rho * w) - 1) I01 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.sub
      continuousOn_const
  have hF_cont : ContinuousOn (fun w : ℝ ↦ pc.pgfKDeriv w * (Real.exp (pc.rho * w) - 1)) I01 :=
    pc.continuousOn_pgfKDeriv.mul he1_c
  have hW_int : (∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, W u x) =
      ∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * (Real.exp (pc.rho * w) - 1) := by
    have hinner : ∀ u ∈ I01, (∫ x in (0 : ℝ)..1, W u x) =
        pc.pi u * ∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * (Real.exp (pc.rho * w) - 1) := fun u hu ↦ by
      have hre : (∫ x in (0 : ℝ)..1, W u x) = pc.pi u * ∫ x in (0 : ℝ)..1,
          pc.pi x * (pc.pgfKDeriv (circleIntegral u x pc.pi) *
            (Real.exp (pc.rho * circleIntegral u x pc.pi) - 1)) := by
        dsimp only [W]; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hre, integral_pi_mul_comp_circleIntegral_eq hu pc.pi_intervalIntegrable pc.hpi_nonneg
        pc.hpi_int hF_cont]
    have houter : (∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, W u x) =
        ∫ u in (0 : ℝ)..1,
          pc.pi u * ∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * (Real.exp (pc.rho * w) - 1) :=
      intervalIntegral.integral_congr fun u hu ↦ hinner u (mem_I01_of_uIcc hu)
    rw [houter, intervalIntegral.integral_mul_const, pc.hpi_int, one_mul]
  have hW_le : (∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * (Real.exp (pc.rho * w) - 1)) ≤
      Real.exp pc.rho - 1 := by
    have hi1 : IntervalIntegrable (fun w ↦ pc.pgfKDeriv w * (Real.exp (pc.rho * w) - 1))
        volume 0 1 := hF_cont.intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun w ↦ pc.pgfKDeriv w * (Real.exp pc.rho - 1)) volume 0 1 :=
      (pc.continuousOn_pgfKDeriv.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    calc ∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * (Real.exp (pc.rho * w) - 1)
        ≤ ∫ w in (0 : ℝ)..1, pc.pgfKDeriv w * (Real.exp pc.rho - 1) :=
          intervalIntegral.integral_mono_on zero_le_one hi1 hi2 fun w hw ↦
            mul_le_mul_of_nonneg_left
              (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right pc.rho_pos.le hw.2)) 1)
              (pc.pgfKDeriv_nonneg hw.1)
      _ = (Real.exp pc.rho - 1) * ∫ w in (0 : ℝ)..1, pc.pgfKDeriv w := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      _ = Real.exp pc.rho - 1 := by
          rw [pc.integral_pgfKDeriv_eq zero_mem_I01 one_mem_I01 zero_le_one,
            pc.pgfK_one, pc.pgfK_zero, sub_zero, mul_one]
  have hnorm1 : |∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, Δ u x| ≤
      ∫ u in (0 : ℝ)..1, |∫ x in (0 : ℝ)..1, Δ u x| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun u ↦ ∫ x in (0 : ℝ)..1, Δ u x) (μ := volume) zero_le_one
  have hnorm2 : ∫ u in (0 : ℝ)..1, |∫ x in (0 : ℝ)..1, Δ u x| ≤
      ∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, |Δ u x| :=
    intervalIntegral.integral_mono_on zero_le_one hΔ.integral_01.abs.intervalIntegrable
      hΔ.abs.integral_01.intervalIntegrable fun u _ ↦ by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (f := fun x ↦ Δ u x) (μ := volume) zero_le_one
  have hconst_nn : 0 ≤ pc.meanService * ζ / pc.rho :=
    div_nonneg (mul_nonneg pc.meanService_pos.le hζ) pc.rho_pos.le
  have hbd_int : ∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, |Δ u x| ≤
      (pc.meanService * ζ / pc.rho) * ∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, W u x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one hΔ.abs.integral_01.intervalIntegrable
      (hW.integral_01.smul _).intervalIntegrable fun u hu ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hΔ.abs.slice_right hu).intervalIntegrable
      ((hW.slice_right hu).smul _).intervalIntegrable fun x hx ↦ hΔ_bd u hu x hx
  calc |pc.meanEXBatchSojourn - pc.approxBatchSojourn fKHat|
      = |∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, Δ u x| := by rw [hdiff_eq]
    _ ≤ (pc.meanService * ζ / pc.rho) * ∫ u in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, W u x :=
        hnorm1.trans (hnorm2.trans hbd_int)
    _ ≤ pc.meanService * ζ / pc.rho * (Real.exp pc.rho - 1) :=
        mul_le_mul_of_nonneg_left (hW_int.trans_le hW_le) hconst_nn

/-- Perturbation error bound for `PollingCircle.approxBatchSojourn` evaluated at
`pc.fOfG gHat` for any bounded measurable approximation `gHat` of `pc.gKSolution` satisfying
$| \hat{g}(x, y) - g_K^*(x, y) | \le \pi(y) \zeta$ on $[0, 1]^2$. -/
theorem abs_meanEXBatchSojourn_sub_approxBatchSojourn_fOfG_le (pc : PollingCircle)
    {gHat : ℝ → ℝ → ℝ} (hm : BddMeasIcc2 gHat) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (herr : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |gHat x y - pc.gKSolution x y| ≤ pc.pi y * ζ) :
    |pc.meanEXBatchSojourn - pc.approxBatchSojourn (pc.fOfG gHat)| ≤
      pc.meanService * ζ / pc.rho * (Real.exp pc.rho - 1) := by
  obtain ⟨hm_g, C, hC⟩ := (bddMeasIcc2_iff gHat).mp hm
  obtain ⟨M, hM0, hM⟩ := pc.abs_pi_bdd
  have hm_f : BddMeasIcc2 (pc.fOfG gHat) := by
    refine (bddMeasIcc2_iff _).mpr ⟨measurable_ind_Icc2_of_eq
        (((pc.hpi_meas.comp measurable_fst).mul hm_g).div
          (pc.measurable_serverDensity.comp measurable_snd)) fun x hx y hy ↦ by
          rw [pc.fOfG_def]
          exact congrArg (fun t ↦ pc.pi x * t / pc.serverDensity y)
            (Set.indicator_of_mem (Set.mk_mem_prod hx hy) (Function.uncurry gHat)).symm,
      M * max 0 C / (1 - pc.rho), fun x hx y hy ↦ ?_⟩
    have hs_ge : 1 - pc.rho ≤ pc.serverDensity y := by
      rw [pc.serverDensity_def]; linarith [mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy)]
    rw [pc.fOfG_def, abs_div, abs_mul, abs_of_pos (pc.serverDensity_pos hy)]
    exact div_le_div₀ (mul_nonneg hM0 (le_max_left 0 C))
      (mul_le_mul (hM x hx) ((hC x hx y hy).trans (le_max_right 0 C)) (abs_nonneg _) hM0)
      pc.one_sub_rho_pos hs_ge
  refine pc.abs_meanEXBatchSojourn_sub_approxBatchSojourn_le hm_f hζ fun x hx y hy ↦ ?_
  have heq : pc.fOfG gHat x y - pc.fKSolution x y =
      pc.pi x * (gHat x y - pc.gKSolution x y) / pc.serverDensity y := by
    rw [pc.fKSolution_def, pc.fOfG_def, pc.fOfG_def]; ring
  rw [heq, abs_div, abs_mul, abs_of_nonneg (pc.hpi_nonneg x hx),
    abs_of_pos (pc.serverDensity_pos hy)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (herr x hx y hy)
    (pc.hpi_nonneg x hx)) (pc.serverDensity_pos hy).le).trans_eq (by ring)

end ApproximationError

end PollingCircle

end Papers.arxiv_2503_04448
