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

public import Papers.arxiv_2503_04448.ModelTransforms

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2503_04448.CircleTransforms
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Exhaustive Polling Waiting Times, Branching Series, and General Little's Law

Partial-arc CDF substitutions, FCFS coupling (`lemma:ncust`), branching generation series and
extra waiting times `expectedS`, `expectedSR`, `expectedT` (`lemma:generatedwaiting`, `rem:SR`),
conditional waiting time `condWait` (`eq:condwait`), and the Fubini–Volterra equivalence between
`SatisfiesLittleLawGeneral` (`lemma:LittlesLaw_general`) and `IsFPESolution` (`prop:FPE`) for
`PollingCircle` (`arXiv:2503.04448`, Sections 4.1–4.2, `main.tex` lines 316–332, 366–382, 463–538).

## Formalization notes

None.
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
private lemma intervalIntegrable_of_mem_Icc {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) : IntervalIntegrable g volume a b :=
  hg.mono_set (Set.uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))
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
private lemma BddMeas2.slice_left {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) {v : ℝ} (hv : v ∈ I01) :
    BddMeas1 (fun u ↦ K u v) := let ⟨C, h0, hC⟩ := hK.bdd
  ⟨measurable_ind_Icc_of_eq (hK.meas.comp (measurable_id.prodMk (measurable_const (a := v))))
      fun _ hu ↦ by
        simp only [Function.comp_apply, id_eq, Set.indicator_of_mem (Set.mk_mem_prod hu hv)]; rfl,
    C, h0, fun u hu ↦ hC u hu v hv⟩
private lemma BddMeas2.slice_right {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) {u : ℝ} (hu : u ∈ I01) :
    BddMeas1 (fun v ↦ K u v) := hK.swap.slice_left hu
private lemma BddMeas2.integrable_uncurry_prod {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) :
    Integrable (Function.uncurry K) ((volume.restrict I01).prod (volume.restrict I01)) := by
  have _ : IsFiniteMeasure (volume.restrict I01) := ⟨by simp [I01, Real.volume_Icc]⟩
  obtain ⟨C, _, hC⟩ := hK.bdd
  refine ⟨hK.meas.aestronglyMeasurable.congr ?_, HasFiniteIntegral.of_bounded (C := C) ?_⟩ <;>
    rw [Measure.prod_restrict] <;>
    refine (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p h ↦ ?_
  · exact Set.indicator_of_mem h _
  · exact hC p.1 h.1 p.2 h.2
private lemma BddMeas2.intbl_right {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) :
    IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, K x y) volume 0 1 :=
  (ii_iff_iIcc zero_le_one).mpr (hK.integrable_uncurry_prod.integral_prod_left.congr
    (ae_of_all _ fun _ ↦ by
      dsimp only [Function.uncurry]; rw [integral_Icc_eq_interval zero_le_one]))

private def arcMem (x u y : ℝ) : Prop := (x ≤ y ∧ x ≤ u ∧ u ≤ y) ∨ (y < x ∧ (x ≤ u ∨ u ≤ y))
private lemma measurableSet_arcMem {α : Type*} [MeasurableSpace α] {a b c : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    MeasurableSet {t : α | arcMem (a t) (b t) (c t)} :=
  ((measurableSet_le ha hc).inter ((measurableSet_le ha hb).inter (measurableSet_le hb hc))).union
    ((measurableSet_lt hc ha).inter ((measurableSet_le ha hb).union (measurableSet_le hb hc)))
private lemma arcMem_swap (x u v y : ℝ) :
    arcMem x u y ∧ arcMem u v y ↔ arcMem x v y ∧ arcMem x u v := by dsimp only [arcMem]; grind
private lemma indicator_eq_indicator_of_iff {α β : Type*} {s : Set α} {t : Set β}
    {f : α → ℝ} {g : β → ℝ} {a : α} {b : β}
    (hst : a ∈ s ↔ b ∈ t) (hfg : a ∈ s → f a = g b) : s.indicator f a = t.indicator g b := by
  by_cases ha : a ∈ s <;> simp [ha, hst.mp, mt hst.mpr, hfg]

private lemma circleIntegral_congr_arc {x y : ℝ} (hx : x ∈ I01) (hy : y ∈ I01) {g h : ℝ → ℝ}
    (hgh : ∀ u ∈ I01, arcMem x u y → g u = h u) : circleIntegral x y g = circleIntegral x y h := by
  rw [circleIntegral_def, circleIntegral_def]; split_ifs with hxy
  · exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hxy] at hu
      exact hgh u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ (Or.inl ⟨hxy, hu⟩)
  · have hyx := lt_of_not_ge hxy
    congr 1 <;> refine intervalIntegral.integral_congr fun u hu ↦ ?_
    · rw [Set.uIcc_of_le hx.2] at hu
      exact hgh u ⟨hx.1.trans hu.1, hu.2⟩ (Or.inr ⟨hyx, Or.inl hu.1⟩)
    · rw [Set.uIcc_of_le hy.1] at hu
      exact hgh u ⟨hu.1, hu.2.trans hy.2⟩ (Or.inr ⟨hyx, Or.inr hu.2⟩)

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

private lemma BddMeas2.circleIntegral_prod {A B : ℝ → ℝ → ℝ} (hA : BddMeas2 A) (hB : BddMeas2 B) :
    BddMeas2 (fun u y ↦ circleIntegral u y (fun z ↦ A z y * B z u)) := by
  obtain ⟨CA, hCA0, hCA⟩ := hA.bdd; obtain ⟨CB, hCB0, hCB⟩ := hB.bdd
  have _ : IsFiniteMeasure (volume.restrict I01) := ⟨by simp [I01, Real.volume_Icc]⟩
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
private lemma BddMeas2.intbl_ci_right {y : ℝ} (hy : y ∈ I01) {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) :
    IntervalIntegrable (fun u ↦ circleIntegral u y (fun v ↦ K u v)) volume 0 1 :=
  (hK.circleIntegral_fst.slice_left hy).intervalIntegrable
private lemma BddMeas2.intbl_ci_left {x : ℝ} (hx : x ∈ I01) {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) :
    IntervalIntegrable (fun v ↦ circleIntegral x v (fun u ↦ K u v)) volume 0 1 :=
  (hK.circleIntegral_snd.slice_right hx).intervalIntegrable

private lemma BddMeas2.circleIntegral_fubini_triangle {x y : ℝ} (hx : x ∈ I01) (hy : y ∈ I01)
    {K : ℝ → ℝ → ℝ} (hK : BddMeas2 K) :
    circleIntegral x y (fun u ↦ circleIntegral u y (fun v ↦ K u v)) =
      circleIntegral x y (fun v ↦ circleIntegral x v (fun u ↦ K u v)) := by
  let μ₀ := volume.restrict I01
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, I01, Real.volume_Icc]⟩
  let s : Set (ℝ × ℝ) := {p | arcMem x p.1 y ∧ arcMem p.1 p.2 y}
  have hs : MeasurableSet s := (measurableSet_arcMem measurable_const measurable_fst
    measurable_const).inter (measurableSet_arcMem measurable_fst measurable_snd measurable_const)
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun u v ↦ s.indicator (Function.uncurry K) (u, v))
    ((hK.integrable_uncurry_prod.indicator hs).congr (ae_of_all _ fun _ ↦ rfl))
  have hSl (s' : Set ℝ) (Q : ℝ → Prop) (fn g : ℝ → ℝ) (pr : ℝ → ℝ × ℝ) (w : ℝ)
      (hp : w ∈ s' → fn w = ∫ z, ({z | Q z} : Set ℝ).indicator g z ∂μ₀)
      (hg : ∀ z, g z = Function.uncurry K (pr z)) (hS : ∀ z, pr z ∈ s ↔ w ∈ s' ∧ Q z) :
      s'.indicator fn w = ∫ z, s.indicator (Function.uncurry K) (pr z) ∂μ₀ := by
    by_cases h : w ∈ s'
    · rw [Set.indicator_of_mem h, hp h]
      exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦
        indicator_eq_indicator_of_iff (by simp [h, hS]) fun _ ↦ hg z
    · rw [Set.indicator_of_notMem h]
      exact (integral_eq_zero_of_ae (ae_of_all _ fun z ↦
        Set.indicator_of_notMem (fun hz ↦ h ((hS z).mp hz).1) _)).symm
  rw [circleIntegral_eq_setIntegral_arcMem hx hy (hK.intbl_ci_right hy),
    circleIntegral_eq_setIntegral_arcMem hx hy (hK.intbl_ci_left hx),
    setIntegral_congr_fun measurableSet_Icc fun u hu ↦ hSl {u | arcMem x u y} (arcMem u · y)
      _ (K u) (u, ·) u (fun _ ↦ circleIntegral_eq_setIntegral_arcMem hu hy
        (hK.slice_right hu).intervalIntegrable) (fun _ ↦ rfl) (fun _ ↦ Iff.rfl), hswap]
  exact setIntegral_congr_fun measurableSet_Icc fun v hv ↦ (hSl {v | arcMem x v y} (arcMem x · v)
    _ (K · v) (·, v) v (fun _ ↦ circleIntegral_eq_setIntegral_arcMem hx hv
      (hK.slice_left hv).intervalIntegrable) (fun _ ↦ rfl) (fun _ ↦ arcMem_swap x _ v y)).symm

private lemma ae_eq_of_forall_intervalIntegral_eq_nonneg {g h : ℝ → ℝ}
    (hg_nn : ∀ v ∈ I01, 0 ≤ g v) (hh_nn : ∀ v ∈ I01, 0 ≤ h v)
    (hg_int : Integrable g (volume.restrict I01)) (hh_int : Integrable h (volume.restrict I01))
    (heq : ∀ y ∈ I01, ∫ v in (0 : ℝ)..y, g v = ∫ v in (0 : ℝ)..y, h v) :
    g =ᵐ[volume.restrict I01] h := by
  let μ₀ := volume.restrict I01
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, I01, Real.volume_Icc]⟩
  have hEval (k : ℝ → ℝ) (hk : ∀ v ∈ I01, 0 ≤ k v) (hki : Integrable k μ₀) {s}
      (hs : MeasurableSet s) :
      μ₀.withDensity (fun v ↦ ENNReal.ofReal (k v)) s = ENNReal.ofReal (∫ v in s, k v ∂μ₀) := by
    rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hki.restrict
      (by dsimp only [μ₀]; rw [Measure.restrict_restrict hs]
          exact (ae_restrict_mem (hs.inter measurableSet_Icc)).mono fun v hv ↦ hk v hv.2)]
  have _ : IsFiniteMeasure (μ₀.withDensity fun v ↦ ENNReal.ofReal (g v)) :=
    ⟨(hEval g hg_nn hg_int MeasurableSet.univ).symm ▸ ENNReal.ofReal_lt_top⟩
  have hμ : μ₀.withDensity (fun v ↦ ENNReal.ofReal (g v)) =
      μ₀.withDensity (fun v ↦ ENNReal.ofReal (h v)) := Measure.ext_of_Iic _ _ fun a ↦ by
    rw [hEval g hg_nn hg_int measurableSet_Iic, hEval h hh_nn hh_int measurableSet_Iic]
    dsimp only [μ₀]; rw [Measure.restrict_restrict measurableSet_Iic]
    rcases lt_or_ge a 0 with ha0 | ha0
    · have hem : Set.Iic a ∩ I01 = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2, _⟩ ↦ by
        linarith [Set.mem_Iic.mp h1]
      simp [hem]
    · rw [show Set.Iic a ∩ I01 = Set.Icc 0 (min a 1) from Set.ext fun _ ↦ by simp [I01]; grind,
        integral_Icc_eq_interval (le_min ha0 zero_le_one),
        integral_Icc_eq_interval (le_min ha0 zero_le_one),
        heq (min a 1) ⟨le_min ha0 zero_le_one, min_le_right _ _⟩]
  filter_upwards [ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hh_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal fun s hs _ ↦ by
      rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, hμ],
    ae_restrict_mem measurableSet_Icc] with v hv hvI
  exact (ENNReal.ofReal_eq_ofReal_iff (hg_nn v hvI) (hh_nn v hvI)).mp hv

private lemma forall_intervalIntegral_eq_of_circleIntegral_eq {x : ℝ} (hx : x ∈ I01) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hh : IntervalIntegrable h volume 0 1)
    (hce : ∀ y ∈ I01, circleIntegral x y g = circleIntegral x y h) :
    ∀ y ∈ I01, ∫ v in (0 : ℝ)..y, g v = ∫ v in (0 : ℝ)..y, h v := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact fun y hy ↦ by simpa only [circleIntegral_of_le hy.1] using hce y hy
  · have htail : ∫ v in x..1, g v = ∫ v in x..1, h v := by
      simpa only [circleIntegral_of_lt hx0, intervalIntegral.integral_same, add_zero] using
        hce 0 zero_mem_I01
    have hlt : ∀ y ∈ I01, y < x → ∫ v in (0 : ℝ)..y, g v = ∫ v in (0 : ℝ)..y, h v :=
      fun y hy hyx ↦ by
        have he := hce y hy; rw [circleIntegral_of_lt hyx, circleIntegral_of_lt hyx, htail] at he
        linarith
    have hmem : ∀ᶠ y in 𝓝[<] x, y ∈ I01 ∧ y < x :=
      Filter.Eventually.mono (Ico_mem_nhdsLT hx0) fun y hy ↦ ⟨⟨hy.1, hy.2.le.trans hx.2⟩, hy.2⟩
    have hLim {k : ℝ → ℝ} (hk : IntervalIntegrable k volume 0 1) :
        Tendsto (fun y ↦ ∫ v in (0 : ℝ)..y, k v) (𝓝[<] x) (𝓝 (∫ v in (0 : ℝ)..x, k v)) :=
      ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
          (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
            (ii_iff_iIcc zero_le_one).mp hk)) x hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds) (hmem.mono fun _ h ↦ h.1))
    have hGx := tendsto_nhds_unique (hLim hg)
      ((hLim hh).congr' (hmem.mono fun y hy ↦ (hlt y hy.1 hy.2).symm))
    intro y hy; rcases lt_or_ge y x with hyx | hxy
    · exact hlt y hy hyx
    · have hi {k : ℝ → ℝ} (hk : IntervalIntegrable k volume 0 1) :
          ∫ v in (0 : ℝ)..y, k v = (∫ v in (0 : ℝ)..x, k v) + ∫ v in x..y, k v :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_mem_Icc zero_mem_I01 hx hk)
          (intervalIntegrable_of_mem_Icc hx hy hk)).symm
      have he := hce y hy; rw [circleIntegral_of_le hxy, circleIntegral_of_le hxy] at he
      rw [hi hg, hi hh, hGx, he]

end Helpers

namespace PollingCircle

section CircleTransformsPC

private lemma ae_arrivalCDF_ne (pc : PollingCircle) (c : ℝ) :
    ∀ᵐ z ∂pc.arrivalMeasure, pc.arrivalCDF z ≠ c := ae_iff.mpr <| by
  have hz : pc.arrivalMeasure (ProbabilityTheory.cdf pc.arrivalMeasure ⁻¹' {c}) = 0 := by
    rw [← Measure.map_apply (ProbabilityTheory.cdf pc.arrivalMeasure).mono.measurable
      (measurableSet_singleton c), @Measure.cdf_map_eq_volume_restrict pc.arrivalMeasure
      inferInstance inferInstance, Measure.restrict_apply (measurableSet_singleton c)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton c)
  simpa [arrivalCDF_def, Set.preimage] using hz

private lemma ii_pi_comp_cdf_on (pc : PollingCircle) {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01)
    (hab : a ≤ b) {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc (pc.arrivalCDF a) (pc.arrivalCDF b))) :
    ∫ z in a..b, pc.pi z * F (pc.arrivalCDF z) =
      ∫ w in (pc.arrivalCDF a)..(pc.arrivalCDF b), F w := by
  let ν := pc.arrivalMeasure; have hcdf : pc.arrivalCDF = ProbabilityTheory.cdf ν :=
    funext pc.arrivalCDF_def
  have hmap : Measure.map pc.arrivalCDF ν = volume.restrict I01 :=
    hcdf ▸ @Measure.cdf_map_eq_volume_restrict ν inferInstance inferInstance
  have hae : ∀ᵐ z ∂ν, z ∈ Set.Icc a b ↔
      pc.arrivalCDF z ∈ Set.Icc (pc.arrivalCDF a) (pc.arrivalCDF b) := by
    filter_upwards [pc.ae_arrivalCDF_ne (pc.arrivalCDF a),
      pc.ae_arrivalCDF_ne (pc.arrivalCDF b)] with z hz1 hz2
    refine ⟨fun hz ↦ ⟨pc.monotone_arrivalCDF hz.1, pc.monotone_arrivalCDF hz.2⟩, fun hw ↦ ⟨?_, ?_⟩⟩
    · by_contra! h; exact (lt_of_le_of_ne hw.1 hz1.symm).not_ge (pc.monotone_arrivalCDF h.le)
    · by_contra! h; exact (lt_of_le_of_ne hw.2 hz2).not_ge (pc.monotone_arrivalCDF h.le)
  have hlhs : ∫ z in a..b, pc.pi z * F (pc.arrivalCDF z) =
      ∫ z, (Set.Icc a b).indicator (fun z ↦ F (pc.arrivalCDF z)) z ∂ν := by
    have hs : ∫ z in Set.Icc a b, pc.pi z * F (pc.arrivalCDF z) =
        ∫ z in I01, (Set.Icc a b).indicator (fun z ↦ pc.pi z * F (pc.arrivalCDF z)) z := by
      rw [setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc ha.1 hb.2)]
    rw [show ν = (volume.restrict I01).withDensity (ENNReal.ofReal ∘ pc.pi) from
        pc.arrivalMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
      (ENNReal.measurable_ofReal.comp pc.hpi_meas).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_Icc_eq_interval hab, hs]
    refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
    by_cases hzab : z ∈ Set.Icc a b <;> simp [hzab, ENNReal.toReal_ofReal (pc.hpi_nonneg z hz)]
  rw [hlhs, integral_congr_ae (hae.mono fun _ hz ↦ indicator_eq_indicator_of_iff hz fun _ ↦ rfl),
    ← integral_map (hcdf ▸ (ProbabilityTheory.cdf ν).mono.measurable.aemeasurable)
      (hmap ▸ ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hF.aestronglyMeasurable measurableSet_Icc)).restrict),
    hmap, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc (pc.arrivalCDF_nonneg a) (pc.arrivalCDF_le_one b)),
    integral_Icc_eq_interval (pc.monotone_arrivalCDF hab)]

/-- Partial-arc CDF substitution for `pc.arrivalMeasure`:
$\int_a^b \pi(z) F(\Pi(z))\,\mathrm{d}z = \int_{\Pi(a)}^{\Pi(b)} F(w)\,\mathrm{d}w$. -/
theorem intervalIntegral_pi_mul_comp_arrivalCDF (pc : PollingCircle) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1)) :
    ∫ z in a..b, pc.pi z * F (pc.arrivalCDF z) =
      ∫ w in (pc.arrivalCDF a)..(pc.arrivalCDF b), F w :=
  pc.ii_pi_comp_cdf_on ha hb hab
    (hF.mono (Set.Icc_subset_Icc (pc.arrivalCDF_nonneg a) (pc.arrivalCDF_le_one b)))

private lemma circleIntegral_pi_sub_right (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ I01) (hy : y ∈ I01) (hxy : x ≤ y) :
    circleIntegral x y pc.pi = pc.arrivalCDF y - pc.arrivalCDF x := by
  rw [circleIntegral_of_le hxy, pc.arrivalCDF_eq_integral hx, pc.arrivalCDF_eq_integral hy]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc zero_mem_I01 hx pc.pi_intervalIntegrable)
    (intervalIntegrable_of_mem_Icc hx hy pc.pi_intervalIntegrable)]
private lemma circleIntegral_pi_sub_left (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ I01) (hy : y ∈ I01) (hyx : y < x) :
    circleIntegral x y pc.pi = 1 - pc.arrivalCDF x + pc.arrivalCDF y := by
  rw [circleIntegral_of_lt hyx, pc.arrivalCDF_eq_integral hx, pc.arrivalCDF_eq_integral hy]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc zero_mem_I01 hx pc.pi_intervalIntegrable)
    (intervalIntegrable_of_mem_Icc hx one_mem_I01 pc.pi_intervalIntegrable), pc.hpi_int]
private lemma ii_pi_sub (pc : PollingCircle) {a b c : ℝ} (ha : a ∈ I01) (hb : b ∈ I01)
    (hab : a ≤ b) (hc1 : c - pc.arrivalCDF b ∈ I01) (hc2 : c - pc.arrivalCDF a ∈ I01)
    {F : ℝ → ℝ} (hF : ContinuousOn F I01) :
    ∫ u in a..b, pc.pi u * F (c - pc.arrivalCDF u) =
      ∫ w in (c - pc.arrivalCDF b)..(c - pc.arrivalCDF a), F w := by
  rw [pc.ii_pi_comp_cdf_on ha hb hab (F := fun w ↦ F (c - w))
    (hF.comp (continuous_const.sub continuous_id).continuousOn
      fun _ hw ↦ ⟨by linarith [hw.2, hc1.1], by linarith [hw.1, hc2.2]⟩),
    intervalIntegral.integral_comp_sub_left F _]
private lemma ii_pi_circRight_le (pc : PollingCircle) {a y : ℝ} (ha : a ∈ I01) (hy : y ∈ I01)
    (hay : a ≤ y) {F : ℝ → ℝ} (hF : ContinuousOn F I01) :
    ∫ u in a..y, pc.pi u * F (circleIntegral u y pc.pi) =
      ∫ w in (0 : ℝ)..(pc.arrivalCDF y - pc.arrivalCDF a), F w := by
  rw [intervalIntegral.integral_congr (fun u hu ↦ by
      rw [Set.uIcc_of_le hay] at hu
      rw [pc.circleIntegral_pi_sub_right ⟨ha.1.trans hu.1, hu.2.trans hy.2⟩ hy hu.2] :
      ∀ u ∈ Set.uIcc a y, _ = pc.pi u * F (pc.arrivalCDF y - pc.arrivalCDF u)),
    pc.ii_pi_sub ha hy hay (by simp) ⟨sub_nonneg.mpr (pc.monotone_arrivalCDF hay),
      by linarith [pc.arrivalCDF_le_one y, pc.arrivalCDF_nonneg a]⟩ hF, sub_self]

/-- Right-anchored circular substitution for `pc.pi`:
$\int_x^{y*} \pi(u) F(\int_u^{y*} \pi(\xi)\,\mathrm{d}\xi)\,\mathrm{d}u =
\int_0^{\int_x^{y*} \pi} F(w)\,\mathrm{d}w$. -/
theorem circleIntegral_pi_mul_comp_circleIntegral_right (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1)) :
    circleIntegral x y (fun u ↦ pc.pi u * F (circleIntegral u y pc.pi)) =
      ∫ w in (0 : ℝ)..(circleIntegral x y pc.pi), F w := by
  by_cases hxy : x ≤ y
  · rw [circleIntegral_of_le hxy, pc.circleIntegral_pi_sub_right hx hy hxy]
    exact pc.ii_pi_circRight_le hx hy hxy hF
  · have hyx := lt_of_not_ge hxy
    have hm1 : 1 - pc.arrivalCDF x + pc.arrivalCDF y ∈ I01 :=
      ⟨by linarith [pc.arrivalCDF_le_one x, pc.arrivalCDF_nonneg y],
       by linarith [pc.monotone_arrivalCDF hyx.le]⟩
    have hF01 := (ii_iff_iIcc zero_le_one).mpr hF.integrableOn_Icc
    rw [circleIntegral_of_lt hyx, pc.circleIntegral_pi_sub_left hx hy hyx,
      intervalIntegral.integral_congr (fun u hu ↦ by
        rw [Set.uIcc_of_le hx.2] at hu
        rw [pc.circleIntegral_pi_sub_left ⟨hx.1.trans hu.1, hu.2⟩ hy (lt_of_lt_of_le hyx hu.1)]
        ring_nf : ∀ u ∈ Set.uIcc x 1, _ = pc.pi u * F (1 + pc.arrivalCDF y - pc.arrivalCDF u)),
      pc.ii_pi_circRight_le zero_mem_I01 hy hy.1 hF,
      pc.ii_pi_sub hx one_mem_I01 hx.2
        ⟨by rw [pc.arrivalCDF_one]; linarith [pc.arrivalCDF_nonneg y],
          by rw [pc.arrivalCDF_one]; linarith [pc.arrivalCDF_le_one y]⟩
        ⟨by linarith [hm1.1], by linarith [hm1.2]⟩ hF,
      pc.arrivalCDF_one, pc.arrivalCDF_zero, sub_zero, add_sub_cancel_left,
      show 1 + pc.arrivalCDF y - pc.arrivalCDF x = 1 - pc.arrivalCDF x + pc.arrivalCDF y by ring,
      add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc zero_mem_I01
        ⟨pc.arrivalCDF_nonneg y, pc.arrivalCDF_le_one y⟩ hF01)
      (intervalIntegrable_of_mem_Icc ⟨pc.arrivalCDF_nonneg y, pc.arrivalCDF_le_one y⟩ hm1 hF01)

/-- Left-anchored circular substitution for `pc.pi`:
$\int_x^{y*} \pi(u) F(\int_x^{u*} \pi(\xi)\,\mathrm{d}\xi)\,\mathrm{d}u =
\int_0^{\int_x^{y*} \pi} F(w)\,\mathrm{d}w$. -/
theorem circleIntegral_pi_mul_comp_circleIntegral_left (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1)) :
    circleIntegral x y (fun u ↦ pc.pi u * F (circleIntegral x u pc.pi)) =
      ∫ w in (0 : ℝ)..(circleIntegral x y pc.pi), F w := by
  let I := circleIntegral x y pc.pi
  have hI0 : 0 ≤ I := circleIntegral_nonneg hx hy pc.hpi_nonneg
  have hI1 : I ≤ 1 := (circleIntegral_le_integral_zero_one hx hy
    pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq pc.hpi_int
  rw [circleIntegral_congr_arc hx hy fun u hu harc ↦ by
      have hs := circleIntegral_split_of_mem hx hu hy
        ((circleDist_add_eq_iff x u y).mpr harc) pc.pi_intervalIntegrable
      have h0 : 0 ≤ circleIntegral x u pc.pi := circleIntegral_nonneg hx hu pc.hpi_nonneg
      rw [show circleIntegral x u pc.pi = I - min (circleIntegral u y pc.pi) I by
        rw [min_eq_left (by linarith)]; linarith],
    pc.circleIntegral_pi_mul_comp_circleIntegral_right (F := fun w ↦ F (I - min w I)) hx hy
      (hF.comp (continuous_const.sub (continuous_id.min continuous_const)).continuousOn
        fun _ hw ↦ ⟨sub_nonneg.mpr (min_le_right _ _),
          by linarith [le_min hw.1 hI0, hI1]⟩),
    intervalIntegral.integral_congr (fun w hw ↦ by
      rw [Set.uIcc_of_le hI0] at hw; rw [min_eq_left hw.2] :
      ∀ w ∈ Set.uIcc (0 : ℝ) I, F (I - min w I) = F (I - w)),
    intervalIntegral.integral_comp_sub_left F I, sub_self, sub_zero]

/-- Tail-mass CDF substitution for `pc.pi`:
$\int_a^b \pi(z) F(\int_z^1 \pi(\xi)\,\mathrm{d}\xi)\,\mathrm{d}z =
\int_{\int_b^1 \pi}^{\int_a^1 \pi} F(w)\,\mathrm{d}w$. -/
theorem intervalIntegral_pi_mul_comp_tail (pc : PollingCircle) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1)) :
    ∫ z in a..b, pc.pi z * F (∫ ξ in z..1, pc.pi ξ) =
      ∫ w in (∫ ξ in b..1, pc.pi ξ)..(∫ ξ in a..1, pc.pi ξ), F w := by
  have htail : ∀ z ∈ I01, ∫ ξ in z..1, pc.pi ξ = 1 - pc.arrivalCDF z := fun z hz ↦ by
    rw [pc.arrivalCDF_eq_integral hz]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc zero_mem_I01 hz pc.pi_intervalIntegrable)
      (intervalIntegrable_of_mem_Icc hz one_mem_I01 pc.pi_intervalIntegrable), pc.hpi_int]
  rw [intervalIntegral.integral_congr (fun z hz ↦ by
      rw [Set.uIcc_of_le hab] at hz; rw [htail z ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩] :
      ∀ z ∈ Set.uIcc a b, _ = pc.pi z * F (1 - pc.arrivalCDF z)),
    pc.ii_pi_sub ha hb hab
      ⟨sub_nonneg.mpr (pc.arrivalCDF_le_one b), by linarith [pc.arrivalCDF_nonneg b]⟩
      ⟨sub_nonneg.mpr (pc.arrivalCDF_le_one a), by linarith [pc.arrivalCDF_nonneg a]⟩ hF,
    htail a ha, htail b hb]

private lemma mul_integral_exp_mul (c I : ℝ) (hc : c ≠ 0) :
    c * (∫ w in (0 : ℝ)..I, Real.exp (c * w)) = Real.exp (c * I) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.exp (c * t) / c)
    (f' := fun w ↦ Real.exp (c * w))
    (fun w _ ↦ by simpa [hc] using ((by simpa using (hasDerivAt_id w).const_mul c :
      HasDerivAt (fun t : ℝ ↦ c * t) c w).exp.div_const c))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 I)]
  simp only [mul_zero, Real.exp_zero]; field_simp [hc]

/-- Exponential circular integral identity (right-anchored):
$\rho \int_x^{y*} \pi(u) \exp(\rho \int_u^{y*} \pi)\,\mathrm{d}u =
\exp(\rho \int_x^{y*} \pi) - 1$. -/
theorem circleIntegral_pi_mul_exp_rho_circleIntegral_right (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.rho * circleIntegral x y
        (fun u ↦ pc.pi u * Real.exp (pc.rho * circleIntegral u y pc.pi)) =
      Real.exp (pc.rho * circleIntegral x y pc.pi) - 1 :=
  (pc.circleIntegral_pi_mul_comp_circleIntegral_right
    (F := fun w ↦ Real.exp (pc.rho * w)) hx hy (by fun_prop)).symm ▸
    mul_integral_exp_mul pc.rho (circleIntegral x y pc.pi) pc.rho_pos.ne'

/-- Exponential circular integral identity (left-anchored):
$\rho \int_x^{y*} \pi(v) \exp(\rho \int_x^{v*} \pi)\,\mathrm{d}v =
\exp(\rho \int_x^{y*} \pi) - 1$. -/
theorem circleIntegral_pi_mul_exp_rho_circleIntegral_left (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.rho * circleIntegral x y
        (fun v ↦ pc.pi v * Real.exp (pc.rho * circleIntegral x v pc.pi)) =
      Real.exp (pc.rho * circleIntegral x y pc.pi) - 1 :=
  (pc.circleIntegral_pi_mul_comp_circleIntegral_left
    (F := fun w ↦ Real.exp (pc.rho * w)) hx hy (by fun_prop)).symm ▸
    mul_integral_exp_mul pc.rho (circleIntegral x y pc.pi) pc.rho_pos.ne'

end CircleTransformsPC

private lemma piCirc_le_one (pc : PollingCircle) {u v : ℝ} (hu : u ∈ I01) (hv : v ∈ I01) :
    circleIntegral u v pc.pi ≤ 1 :=
  (circleIntegral_le_integral_zero_one hu hv pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
    pc.hpi_int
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
  ⟨measurable_ind_Icc2_of_eq (pc.bm2_piCirc.meas.const_mul pc.rho).exp fun _ hu _ hv ↦ by
      simp only [Set.indicator_of_mem (Set.mk_mem_prod hu hv), Function.uncurry],
    Real.exp pc.rho, (Real.exp_pos _).le, fun _ hu _ hv ↦ (abs_of_pos (Real.exp_pos _)).symm ▸
      Real.exp_le_exp.mpr (mul_le_of_le_one_right pc.rho_pos.le (pc.piCirc_le_one hu hv))⟩

section FCFSCoupling

/-- Expected travel time $\mathbb{E}[T]$ to a tagged customer under stationary server and arrival
distributions. -/
def expectedTravelToCustomer (pc : PollingCircle) : ℝ :=
  pc.α * ∫ x in (0 : ℝ)..1, pc.serverDensity x * ∫ y in (0 : ℝ)..1, pc.pi y * circleDist x y

/-- Definitional formula for `PollingCircle.expectedTravelToCustomer`. -/
theorem expectedTravelToCustomer_def (pc : PollingCircle) : pc.expectedTravelToCustomer =
    pc.α * ∫ x in (0 : ℝ)..1, pc.serverDensity x * ∫ y in (0 : ℝ)..1, pc.pi y * circleDist x y :=
  (rfl)

private lemma bm2_circleDist : BddMeas2 circleDist :=
  ⟨measurable_ind_Icc2_of_eq ((measurable_snd.sub measurable_fst).ite
      (measurableSet_le measurable_fst measurable_snd)
      ((measurable_const.sub measurable_fst).add measurable_snd)) fun _ _ _ _ ↦ circleDist_def _ _,
    1, zero_le_one, fun _ hu _ hv ↦ (abs_of_nonneg (circleDist_nonneg hu hv)).symm ▸
      circleDist_le_one hu hv⟩

private lemma integral_circleDist_left_eq_half {y : ℝ} (hy : y ∈ I01) :
    ∫ x in (0 : ℝ)..1, circleDist x y = 1 / 2 := by
  have hint := (bm2_circleDist.slice_left hy).intervalIntegrable
  have hi (a b c : ℝ) (hc : ∀ x ∈ Set.uIoc a b, circleDist x y = c - x) :
      ∫ x in a..b, circleDist x y = c * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hc), intervalIntegral.integral_sub
        (f := fun _ ↦ c) (g := fun x ↦ x) intervalIntegrable_const
        (continuous_id.intervalIntegrable a b), intervalIntegral.integral_const, integral_id,
      smul_eq_mul, mul_comm]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc zero_mem_I01 hy hint)
      (intervalIntegrable_of_mem_Icc hy one_mem_I01 hint),
    hi 0 y y fun _ hx ↦ circleDist_of_le (Set.uIoc_of_le hy.1 ▸ hx).2,
    hi y 1 (1 + y) fun _ hx ↦ by rw [circleDist_of_lt (Set.uIoc_of_le hy.2 ▸ hx).1]; ring]; ring

/-- Uniform–arrival expected clockwise distance $\mathbb{E}[d(U, X_1)] = 1/2$. -/
theorem integral_pi_mul_circleDist_eq_half (pc : PollingCircle) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pc.pi y * circleDist x y = 1 / 2 := by
  let μ₀ := volume.restrict I01
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, I01, Real.volume_Icc]⟩
  rw [← integral_Icc_eq_interval zero_le_one]; simp_rw [← integral_Icc_eq_interval zero_le_one]
  change (∫ x, ∫ y, pc.pi y * circleDist x y ∂μ₀ ∂μ₀) = 1 / 2
  rw [MeasureTheory.integral_integral_swap
      (pc.bm1_pi.snd.mul bm2_circleDist).integrable_uncurry_prod,
    setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [integral_const_mul, integral_Icc_eq_interval zero_le_one,
        integral_circleDist_left_eq_half hy],
    integral_mul_const, integral_Icc_eq_interval zero_le_one, pc.hpi_int, one_mul]

/-- Independent-arrival expected clockwise distance $\mathbb{E}[d(X_2, X_1)] = 1/2$. -/
theorem integral_pi_mul_pi_mul_circleDist_eq_half (pc : PollingCircle) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pc.pi x * pc.pi y * circleDist x y = 1 / 2 := by
  let μ₀ := volume.restrict I01
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, I01, Real.volume_Icc]⟩
  have hi := ((pc.bm1_pi.fst.mul pc.bm1_pi.snd).mul bm2_circleDist).integrable_uncurry_prod
  have his := ((pc.bm1_pi.fst.mul pc.bm1_pi.snd).mul bm2_circleDist.swap).integrable_uncurry_prod
  have hswap : (∫ x, ∫ y, pc.pi x * pc.pi y * circleDist x y ∂μ₀ ∂μ₀) =
      ∫ x, ∫ y, pc.pi x * pc.pi y * circleDist y x ∂μ₀ ∂μ₀ :=
    (MeasureTheory.integral_integral_swap hi).trans <| setIntegral_congr_fun measurableSet_Icc
      fun _ _ ↦ setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
  have hsum : (∫ x, ∫ y, pc.pi x * pc.pi y * circleDist x y ∂μ₀ ∂μ₀) +
      (∫ x, ∫ y, pc.pi x * pc.pi y * circleDist y x ∂μ₀ ∂μ₀) = 1 := by
    have hadd := MeasureTheory.integral_add hi.integral_prod_left his.integral_prod_left
    dsimp only [Function.uncurry] at hadd
    rw [← hadd]; refine (integral_congr_ae ?_).trans
      ((integral_Icc_eq_interval zero_le_one _).trans pc.hpi_int)
    filter_upwards [hi.prod_right_ae, his.prod_right_ae] with x h1 h2
    dsimp only [Function.uncurry] at h1 h2
    rw [← integral_add h1 h2, integral_congr_ae (Filter.Eventually.mono
        (ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton x)))
        fun y hy ↦ by rw [← mul_add, circleDist_add_symm (Ne.symm hy), mul_one]),
      integral_Icc_eq_interval zero_le_one, intervalIntegral.integral_const_mul,
      pc.hpi_int, mul_one]
  rw [← integral_Icc_eq_interval zero_le_one]; simp_rw [← integral_Icc_eq_interval zero_le_one]
  change (∫ x, ∫ y, pc.pi x * pc.pi y * circleDist x y ∂μ₀ ∂μ₀) = 1 / 2; linarith

/-- Expected travel time to a tagged customer equals $\alpha / 2$. -/
theorem expectedTravelToCustomer_eq_half_alpha (pc : PollingCircle) :
    pc.expectedTravelToCustomer = pc.α / 2 := by
  rw [expectedTravelToCustomer_def, intervalIntegral.integral_congr (fun x _ ↦ by
      rw [serverDensity_def, add_mul, mul_assoc, ← intervalIntegral.integral_const_mul]
      simp_rw [mul_assoc] : ∀ x ∈ Set.uIcc 0 1,
      pc.serverDensity x * ∫ y in (0 : ℝ)..1, pc.pi y * circleDist x y =
        pc.rho * (∫ y in (0 : ℝ)..1, pc.pi x * pc.pi y * circleDist x y) +
          (1 - pc.rho) * (∫ y in (0 : ℝ)..1, pc.pi y * circleDist x y)),
    intervalIntegral.integral_add
      (((pc.bm1_pi.fst.mul pc.bm1_pi.snd).mul bm2_circleDist).intbl_right.const_mul pc.rho)
      ((pc.bm1_pi.snd.mul bm2_circleDist).intbl_right.const_mul (1 - pc.rho)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    pc.integral_pi_mul_pi_mul_circleDist_eq_half, pc.integral_pi_mul_circleDist_eq_half]; ring

/-- Mean number of waiting customers $\mathbb{E}[L]$ under exhaustive polling (`lemma:ncust`). -/
def expectedQueueLength (pc : PollingCircle) : ℝ :=
  pc.lam * pc.meanBatch / (2 * (1 - pc.rho)) *
    (pc.α + pc.rho * pc.secondService / pc.meanService +
      pc.meanService * pc.secondFactBatch / pc.meanBatch)

/-- Definitional formula for `PollingCircle.expectedQueueLength`. -/
theorem expectedQueueLength_def (pc : PollingCircle) : pc.expectedQueueLength =
    pc.lam * pc.meanBatch / (2 * (1 - pc.rho)) *
      (pc.α + pc.rho * pc.secondService / pc.meanService +
        pc.meanService * pc.secondFactBatch / pc.meanBatch) := (rfl)

/-- Expected waiting time $\mathbb{E}[W^{\mathrm{FCFS}}]$ in the coupled FCFS system. -/
def expectedWaitingFCFS (pc : PollingCircle) : ℝ :=
  pc.expectedTravelToCustomer + pc.rho * pc.residualServiceMean +
    pc.expectedQueueLength * pc.meanService +
    pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch)

/-- Definitional formula for `PollingCircle.expectedWaitingFCFS`. -/
theorem expectedWaitingFCFS_def (pc : PollingCircle) : pc.expectedWaitingFCFS =
    pc.expectedTravelToCustomer + pc.rho * pc.residualServiceMean +
      pc.expectedQueueLength * pc.meanService +
      pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch) := (rfl)

/-- Existence and uniqueness for the FCFS waiting-time / Little's law linear system
(`lemma:ncust`). -/
theorem fcfs_little_law_unique (pc : PollingCircle) :
    (pc.expectedWaitingFCFS = pc.expectedTravelToCustomer + pc.rho * pc.residualServiceMean +
        pc.expectedQueueLength * pc.meanService +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch) ∧
      pc.expectedQueueLength = pc.lam * pc.meanBatch * pc.expectedWaitingFCFS) ∧
    ∀ W L : ℝ,
      W = pc.expectedTravelToCustomer + pc.rho * pc.residualServiceMean + L * pc.meanService +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch) →
      L = pc.lam * pc.meanBatch * W →
      L = pc.expectedQueueLength ∧ W = pc.expectedWaitingFCFS := by
  have h1ρ := pc.one_sub_rho_pos.ne'; have hB := pc.meanService_pos.ne'
  have hK := pc.meanBatch_pos.ne'; have hT := pc.expectedTravelToCustomer_eq_half_alpha
  refine ⟨⟨rfl, by rw [expectedWaitingFCFS_def, hT, pc.residualServiceMean_def,
    expectedQueueLength_def, pc.rho_def]; field_simp [pc.rho_def ▸ h1ρ, hB, hK]; ring⟩,
    fun W L hW hL ↦ ?_⟩
  have hW_eq : (1 - pc.rho) * W = pc.α / 2 + pc.rho * pc.secondService / (2 * pc.meanService) +
      pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch) := by
    rw [hT, pc.residualServiceMean_def, ← mul_div_assoc,
      show L * pc.meanService = pc.rho * W by rw [hL, pc.rho_def]; ring] at hW; linarith
  have hL_sol : L = pc.expectedQueueLength := by
    have hL1 : (1 - pc.rho) * L = pc.lam * pc.meanBatch * ((1 - pc.rho) * W) := by rw [hL]; ring
    rw [hW_eq] at hL1; rw [expectedQueueLength_def]; field_simp [h1ρ, hB, hK] at hL1 ⊢; linarith
  exact ⟨hL_sol, by rw [expectedWaitingFCFS_def, hW, hL_sol]⟩

end FCFSCoupling

section BranchingSeries

/-- Expected extra waiting time generated at generation `n` of the trimmed branching process with
base mean `m₀` when an ancestor at `x` produces offspring preceding a tagged customer at `y`. -/
def branchingGenMean (pc : PollingCircle) (m₀ : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => m₀
  | n + 1, x, y => pc.rho * circleIntegral x y (fun u ↦ pc.pi u * pc.branchingGenMean m₀ n u y)

/-- Base generation `n = 0` of `PollingCircle.branchingGenMean`. -/
@[simp] theorem branchingGenMean_zero (pc : PollingCircle) (m₀ x y : ℝ) :
    pc.branchingGenMean m₀ 0 x y = m₀ := (rfl)

/-- Recursive step `n + 1` of `PollingCircle.branchingGenMean`. -/
theorem branchingGenMean_succ (pc : PollingCircle) (m₀ : ℝ) (n : ℕ) (x y : ℝ) :
    pc.branchingGenMean m₀ (n + 1) x y =
      pc.rho * circleIntegral x y (fun u ↦ pc.pi u * pc.branchingGenMean m₀ n u y) := (rfl)

/-- Closed-form formula for the `n`-th generation mean `branchingGenMean`:
$m_0 (\rho \int_x^{y*} \pi)^n / n!$. -/
theorem branchingGenMean_eq (pc : PollingCircle) (m₀ : ℝ) (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.branchingGenMean m₀ n x y =
      m₀ * (pc.rho * circleIntegral x y pc.pi) ^ n / (n.factorial : ℝ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [branchingGenMean_succ, circleIntegral_congr_Icc hx hy (fun u hu ↦ by rw [ih hu]; ring :
          ∀ u ∈ I01, pc.pi u * pc.branchingGenMean m₀ n u y =
            (m₀ * pc.rho ^ n / (n.factorial : ℝ)) * (pc.pi u * (circleIntegral u y pc.pi) ^ n)),
        circleIntegral_smul, pc.circleIntegral_pi_mul_comp_circleIntegral_right hx hy
          (continuous_pow n).continuousOn,
        integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
      push_cast; field_simp; ring

/-- Expected extra waiting time $\mathbb{E}[S(x, y)]$ generated by a customer at `x` for a
tagged customer at `y` (`eq:genwaitservice`). -/
def expectedS (pc : PollingCircle) (x y : ℝ) : ℝ :=
  pc.meanService * Real.exp (pc.rho * circleIntegral x y pc.pi)

/-- Definitional formula for `PollingCircle.expectedS`. -/
theorem expectedS_def (pc : PollingCircle) (x y : ℝ) :
    pc.expectedS x y = pc.meanService * Real.exp (pc.rho * circleIntegral x y pc.pi) := (rfl)

@[simp] theorem expectedS_self (pc : PollingCircle) (y : ℝ) :
    pc.expectedS y y = pc.meanService := by simp [expectedS_def]

/-- Expected extra waiting time $\mathbb{E}[S^R(x, y)]$ generated by the residual service time of
a customer at `x` for a tagged customer at `y` (`rem:SR`). -/
def expectedSR (pc : PollingCircle) (x y : ℝ) : ℝ :=
  pc.residualServiceMean * Real.exp (pc.rho * circleIntegral x y pc.pi)

/-- Definitional formula for `PollingCircle.expectedSR`. -/
theorem expectedSR_def (pc : PollingCircle) (x y : ℝ) :
    pc.expectedSR x y = pc.residualServiceMean * Real.exp (pc.rho * circleIntegral x y pc.pi) :=
  (rfl)

@[simp] theorem expectedSR_self (pc : PollingCircle) (y : ℝ) :
    pc.expectedSR y y = pc.residualServiceMean := by simp [expectedSR_def]

/-- Expected extra waiting time $\mathbb{E}[T(x, y)]$ generated by the server travelling from `x`
to `y` (`eq:genwaittravel`). -/
def expectedT (pc : PollingCircle) (x y : ℝ) : ℝ :=
  pc.α * circleIntegral x y (fun u ↦ Real.exp (pc.rho * circleIntegral u y pc.pi))

/-- Definitional formula for `PollingCircle.expectedT`. -/
theorem expectedT_def (pc : PollingCircle) (x y : ℝ) : pc.expectedT x y =
    pc.α * circleIntegral x y (fun u ↦ Real.exp (pc.rho * circleIntegral u y pc.pi)) := (rfl)

@[simp] theorem expectedT_self (pc : PollingCircle) (y : ℝ) :
    pc.expectedT y y = 0 := by simp [expectedT_def]

private lemma hasSum_branchingGenMean (pc : PollingCircle) (m₀ : ℝ) {x y : ℝ}
    (hx : x ∈ I01) (hy : y ∈ I01) : HasSum (fun n : ℕ ↦ pc.branchingGenMean m₀ n x y)
      (m₀ * Real.exp (pc.rho * circleIntegral x y pc.pi)) :=
  (Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp
    (pc.rho * circleIntegral x y pc.pi)).mul_left m₀).congr_fun fun n ↦ by
    rw [pc.branchingGenMean_eq m₀ n hx hy, mul_div_assoc]

/-- The branching generation series with $m_0 = \mathbb{E}[B]$ sums to `pc.expectedS x y`. -/
theorem hasSum_branchingGenMean_expectedS (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ pc.branchingGenMean pc.meanService n x y) (pc.expectedS x y) :=
  pc.hasSum_branchingGenMean pc.meanService hx hy

/-- The branching generation series with $m_0 = \mathbb{E}[B^R]$ sums to `pc.expectedSR x y`. -/
theorem hasSum_branchingGenMean_expectedSR (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ pc.branchingGenMean pc.residualServiceMean n x y) (pc.expectedSR x y) :=
  pc.hasSum_branchingGenMean pc.residualServiceMean hx hy

private lemma volterra_exp_right (pc : PollingCircle) (m₀ : ℝ) {x y : ℝ}
    (hx : x ∈ I01) (hy : y ∈ I01) :
    m₀ * Real.exp (pc.rho * circleIntegral x y pc.pi) = m₀ + pc.rho * circleIntegral x y
      (fun u ↦ pc.pi u * (m₀ * Real.exp (pc.rho * circleIntegral u y pc.pi))) := by
  rw [circleIntegral_congr_Icc hx hy fun u _ ↦ mul_left_comm (pc.pi u) m₀ _, circleIntegral_smul,
    ← mul_assoc, mul_comm pc.rho m₀, mul_assoc,
    pc.circleIntegral_pi_mul_exp_rho_circleIntegral_right hx hy]; ring

private lemma volterra_exp_left (pc : PollingCircle) (m₀ : ℝ) {x y : ℝ}
    (hx : x ∈ I01) (hy : y ∈ I01) :
    m₀ * Real.exp (pc.rho * circleIntegral x y pc.pi) = m₀ + pc.rho * circleIntegral x y
      (fun v ↦ pc.pi v * (m₀ * Real.exp (pc.rho * circleIntegral x v pc.pi))) := by
  rw [circleIntegral_congr_Icc hx hy fun v _ ↦ mul_left_comm (pc.pi v) m₀ _, circleIntegral_smul,
    ← mul_assoc, mul_comm pc.rho m₀, mul_assoc,
    pc.circleIntegral_pi_mul_exp_rho_circleIntegral_left hx hy]; ring

/-- Volterra integral equation (right-anchored) for `pc.expectedS` (`lemma:generatedwaiting`). -/
theorem expectedS_volterra (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.expectedS x y =
      pc.meanService + pc.rho * circleIntegral x y (fun u ↦ pc.pi u * pc.expectedS u y) :=
  pc.volterra_exp_right pc.meanService hx hy

/-- Volterra integral equation (right-anchored) for `pc.expectedSR` (`rem:SR`). -/
theorem expectedSR_volterra (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.expectedSR x y = pc.residualServiceMean +
      pc.rho * circleIntegral x y (fun u ↦ pc.pi u * pc.expectedSR u y) :=
  pc.volterra_exp_right pc.residualServiceMean hx hy

/-- Left-anchored Volterra integral equation for `pc.expectedS`. -/
theorem expectedS_volterra_left (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.expectedS x y =
      pc.meanService + pc.rho * circleIntegral x y (fun v ↦ pc.pi v * pc.expectedS x v) :=
  pc.volterra_exp_left pc.meanService hx hy

/-- Left-anchored Volterra integral equation for `pc.expectedSR`. -/
theorem expectedSR_volterra_left (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.expectedSR x y = pc.residualServiceMean +
      pc.rho * circleIntegral x y (fun v ↦ pc.pi v * pc.expectedSR x v) :=
  pc.volterra_exp_left pc.residualServiceMean hx hy

/-- Branching representation and exponential representation of `pc.expectedT`
(`lemma:generatedwaiting`). -/
theorem expectedT_eq_branching (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.expectedT x y =
        pc.α * circleDist x y + pc.lam * pc.meanBatch * pc.α *
          circleIntegral x y (fun u ↦ circleIntegral u y (fun z ↦ pc.pi z * pc.expectedS z y)) ∧
      pc.expectedT x y =
        pc.α * circleDist x y +
          pc.α * circleIntegral x y (fun u ↦ Real.exp (pc.rho * circleIntegral u y pc.pi) - 1) := by
  have h2 : pc.expectedT x y = pc.α * circleDist x y +
      pc.α * circleIntegral x y (fun u ↦ Real.exp (pc.rho * circleIntegral u y pc.pi) - 1) := by
    rw [expectedT_def, ← circleIntegral_const_one x y, ← mul_add, ← circleIntegral_add hx hy
      (intervalIntegrable_const (c := (1 : ℝ)))
      ((pc.bm2_expCirc.slice_left hy).sub (BddMeas1.const 1)).intervalIntegrable]
    exact congr_arg (pc.α * ·) (circleIntegral_congr_Icc hx hy fun _ _ ↦ by ring)
  refine ⟨?_, h2⟩; rw [h2, add_right_inj, mul_assoc (pc.lam * pc.meanBatch),
    mul_left_comm (pc.lam * pc.meanBatch) pc.α]
  congr 1; rw [← circleIntegral_smul]; refine circleIntegral_congr_Icc hx hy fun u hu ↦ ?_
  rw [← pc.circleIntegral_pi_mul_exp_rho_circleIntegral_right hu hy, ← circleIntegral_smul,
    ← circleIntegral_smul]
  exact circleIntegral_congr_Icc hu hy fun _ _ ↦ by rw [expectedS_def, pc.rho_def]; ring

end BranchingSeries

section ConditionalWaiting

/-- Conditional expected waiting time $\mathbb{E}[W_y \mid S = u]$ of a customer arriving at
location `y` when the server is at location `u` (`eq:condwait`). -/
def condWait (pc : PollingCircle) (f : ℝ → ℝ → ℝ) (u y : ℝ) : ℝ :=
  pc.expectedT u y + (pc.rho * pc.pi u / pc.serverDensity u) * pc.expectedSR u y +
    (pc.secondFactBatch / pc.meanBatch) * circleIntegral u y (fun z ↦ pc.pi z * pc.expectedS z y) +
    circleIntegral u y (fun z ↦ pc.expectedS z y * f z u)

/-- Definitional formula for `PollingCircle.condWait`. -/
theorem condWait_def (pc : PollingCircle) (f : ℝ → ℝ → ℝ) (u y : ℝ) :
    pc.condWait f u y =
      pc.expectedT u y + (pc.rho * pc.pi u / pc.serverDensity u) * pc.expectedSR u y +
        (pc.secondFactBatch / pc.meanBatch) *
          circleIntegral u y (fun z ↦ pc.pi z * pc.expectedS z y) +
        circleIntegral u y (fun z ↦ pc.expectedS z y * f z u) := (rfl)

/-- Evaluating `condWait` at `u = y` gives the expected residual service time encountered at
location `y`. -/
@[simp] theorem condWait_self (pc : PollingCircle) (f : ℝ → ℝ → ℝ) (y : ℝ) :
    pc.condWait f y y = (pc.rho * pc.pi y / pc.serverDensity y) * pc.residualServiceMean := by
  simp [condWait_def]

end ConditionalWaiting

end PollingCircle

section GeneralLittleLaw

/-- General Little's law identity (`lemma:LittlesLaw_general`, `eq:gen_Little`): for all
$x, y \in [0, 1]$, the circular backlog integral equals $\lambda\mathbb{E}[K]\pi(x)$ times the
server-weighted conditional waiting integral. -/
def SatisfiesLittleLawGeneral (pc : PollingCircle) (f condW : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    circleIntegral x y (fun u ↦ pc.serverDensity u * f x u) =
      pc.lam * pc.meanBatch * pc.pi x *
        circleIntegral x y (fun u ↦ pc.serverDensity u * condW u y)

/-- Unfolding equivalence for `SatisfiesLittleLawGeneral`. -/
theorem satisfiesLittleLawGeneral_iff (pc : PollingCircle) (f condW : ℝ → ℝ → ℝ) :
    SatisfiesLittleLawGeneral pc f condW ↔
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        circleIntegral x y (fun u ↦ pc.serverDensity u * f x u) =
          pc.lam * pc.meanBatch * pc.pi x *
            circleIntegral x y (fun u ↦ pc.serverDensity u * condW u y) := Iff.rfl

namespace PollingCircle

private lemma bm1_rho_pi_div_sd (pc : PollingCircle) :
    BddMeas1 (fun u ↦ pc.rho * pc.pi u / pc.serverDensity u) :=
  ⟨((measurable_const.mul pc.hpi_meas).div pc.measurable_serverDensity).indicator
      measurableSet_Icc, 1, zero_le_one, fun u hu ↦ by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg u hu))
      (pc.serverDensity_pos hu).le)]
    exact (div_le_one (pc.serverDensity_pos hu)).mpr
      (by rw [pc.serverDensity_def]; linarith [pc.one_sub_rho_pos])⟩
private lemma bm2_expectedS (pc : PollingCircle) : BddMeas2 pc.expectedS :=
  (pc.bm2_expCirc.smul pc.meanService).congr_Icc fun _ _ _ _ ↦ rfl
private lemma bm2_expectedSR (pc : PollingCircle) : BddMeas2 pc.expectedSR :=
  (pc.bm2_expCirc.smul pc.residualServiceMean).congr_Icc fun _ _ _ _ ↦ rfl
private lemma bm2_expectedT (pc : PollingCircle) : BddMeas2 pc.expectedT :=
  (pc.bm2_expCirc.circleIntegral_snd.smul pc.α).congr_Icc fun _ _ _ _ ↦ rfl
private lemma bm2_of_inCPi (pc : PollingCircle) {f : ℝ → ℝ → ℝ} (hf : InCPi pc f) : BddMeas2 f :=
  let ⟨hm, hnn, C, hC0, hbd⟩ := (inCPi_iff pc f).mp hf; let ⟨M, hM0, hM⟩ := pc.abs_pi_bdd
  ⟨hm, C * M, mul_nonneg hC0 hM0, fun u hu v hv ↦ (abs_of_nonneg (hnn u hu v hv)).symm ▸
    (hbd u hu v hv).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM u hu)) hC0)⟩
private lemma bm2_condWait (pc : PollingCircle) {f : ℝ → ℝ → ℝ} (hf : InCPi pc f) :
    BddMeas2 (pc.condWait f) :=
  (((pc.bm2_expectedT.add (pc.bm1_rho_pi_div_sd.fst.mul pc.bm2_expectedSR)).add
    ((pc.bm1_pi.fst.mul pc.bm2_expectedS).circleIntegral_snd.smul
      (pc.secondFactBatch / pc.meanBatch))).add
    (pc.bm2_expectedS.circleIntegral_prod (pc.bm2_of_inCPi hf))).congr_Icc fun _ _ _ _ ↦ rfl

private lemma expectedT_volterra_left (pc : PollingCircle) {u y : ℝ} (hu : u ∈ I01) (hy : y ∈ I01) :
    pc.expectedT u y = pc.α * circleDist u y +
      circleIntegral u y (fun v ↦ pc.rho * pc.pi v * pc.expectedT u v) := by
  let K : ℝ → ℝ → ℝ := fun z v ↦ pc.pi v * Real.exp (pc.rho * circleIntegral z v pc.pi)
  have hK : BddMeas2 K := pc.bm1_pi.snd.mul pc.bm2_expCirc
  rw [show pc.expectedT u y = pc.α * circleDist u y +
      pc.α * pc.rho * circleIntegral u y (fun z ↦ circleIntegral z y (fun v ↦ K z v)) by
      rw [pc.expectedT_def, circleIntegral_congr_Icc hu hy fun z hz ↦
          sub_eq_iff_eq_add'.mp (pc.circleIntegral_pi_mul_exp_rho_circleIntegral_left hz hy).symm,
        circleIntegral_add hu hy intervalIntegrable_const ((hK.intbl_ci_right hy).const_mul pc.rho),
        circleIntegral_const_one, circleIntegral_smul]; ring,
    hK.circleIntegral_fubini_triangle hu hy, ← circleIntegral_smul]
  exact congr_arg (_ + ·) (circleIntegral_congr_Icc hu hy fun v _ ↦ by
    dsimp only [K]; rw [pc.expectedT_def, circleIntegral_smul]; ring)

private lemma circleIntegral_expectedS_volterra_left (pc : PollingCircle) {u y : ℝ}
    (hu : u ∈ I01) (hy : y ∈ I01) {g : ℝ → ℝ} (hg : BddMeas1 g) :
    circleIntegral u y (fun z ↦ g z * pc.expectedS z y) =
      circleIntegral u y (fun v ↦ pc.meanService * g v +
        pc.rho * pc.pi v * circleIntegral u v (fun z ↦ g z * pc.expectedS z v)) := by
  let K : ℝ → ℝ → ℝ := fun z v ↦ g z * (pc.pi v * pc.expectedS z v)
  have hK : BddMeas2 K := hg.fst.mul (pc.bm1_pi.snd.mul pc.bm2_expectedS)
  have hi_g := (hg.smul pc.meanService).intervalIntegrable
  rw [circleIntegral_congr_Icc hu hy (fun z hz ↦ by
        rw [pc.expectedS_volterra_left hz hy, mul_add, mul_comm (g z) pc.meanService,
          mul_left_comm (g z), ← circleIntegral_smul] : ∀ z ∈ I01, g z * pc.expectedS z y =
          pc.meanService * g z + pc.rho * circleIntegral z y (fun v ↦ K z v)),
    circleIntegral_add hu hy hi_g ((hK.intbl_ci_right hy).const_mul pc.rho),
    circleIntegral_smul (c := pc.rho), hK.circleIntegral_fubini_triangle hu hy,
    ← circleIntegral_smul (c := pc.rho),
    ← circleIntegral_add hu hy hi_g ((hK.intbl_ci_left hu).const_mul pc.rho)]
  refine circleIntegral_congr_Icc hu hy fun v hv ↦ ?_
  rw [show circleIntegral u v (fun z ↦ K z v) =
      pc.pi v * circleIntegral u v (fun z ↦ g z * pc.expectedS z v) by
    rw [← circleIntegral_smul]; exact circleIntegral_congr_Icc hu hv fun _ _ ↦ by ring]; ring

private lemma condWait_volterra_left (pc : PollingCircle) {f : ℝ → ℝ → ℝ} (hf_cpi : InCPi pc f)
    {u y : ℝ} (hu : u ∈ I01) (hy : y ∈ I01) :
    pc.condWait f u y = (pc.rho * pc.pi u / pc.serverDensity u) * pc.residualServiceMean +
      circleIntegral u y (fun v ↦ pc.α + (pc.secondFactBatch / pc.meanBatch) * pc.meanService *
        pc.pi v + pc.meanService * f v u + pc.rho * pc.pi v * pc.condWait f u v) := by
  let c₃ := pc.secondFactBatch / pc.meanBatch; let r0 := pc.rho * pc.pi u / pc.serverDensity u
  have hpiρ := pc.bm1_pi.smul pc.rho; have hfu := (pc.bm2_of_inCPi hf_cpi).slice_left hu
  have hi1 := (BddMeas1.const pc.α).add (hpiρ.mul (pc.bm2_expectedT.slice_right hu))
  have hi2 := hpiρ.mul ((pc.bm2_expectedSR.slice_right hu).smul r0)
  have hi3 := (pc.bm1_pi.smul (c₃ * pc.meanService)).add (hpiρ.mul
    (((pc.bm1_pi.fst.mul pc.bm2_expectedS).circleIntegral_snd.slice_right hu).smul c₃))
  have hi4 := (hfu.smul pc.meanService).add (hpiρ.mul
    ((pc.bm2_expectedS.circleIntegral_prod (pc.bm2_of_inCPi hf_cpi)).slice_right hu))
  rw [pc.condWait_def, show pc.expectedT u y =
      circleIntegral u y (fun v ↦ pc.α + pc.rho * pc.pi v * pc.expectedT u v) from by
      rw [pc.expectedT_volterra_left hu hy, ← circleIntegral_const_one u y, ← circleIntegral_smul,
        ← circleIntegral_add hu hy intervalIntegrable_const
          (hpiρ.mul (pc.bm2_expectedT.slice_right hu)).intervalIntegrable]
      exact circleIntegral_congr_Icc hu hy fun _ _ ↦ by ring,
    show r0 * pc.expectedSR u y = r0 * pc.residualServiceMean +
      circleIntegral u y (fun v ↦ pc.rho * pc.pi v * (r0 * pc.expectedSR u v)) from by
      rw [pc.expectedSR_volterra_left hu hy, mul_add, ← circleIntegral_smul (c := pc.rho),
        ← circleIntegral_smul (c := r0)]
      exact congr_arg (_ + ·) (circleIntegral_congr_Icc hu hy fun _ _ ↦ by ring),
    show c₃ * circleIntegral u y (fun z ↦ pc.pi z * pc.expectedS z y) =
      circleIntegral u y (fun v ↦ c₃ * pc.meanService * pc.pi v +
        pc.rho * pc.pi v * (c₃ * circleIntegral u v (fun z ↦ pc.pi z * pc.expectedS z v))) from by
      rw [pc.circleIntegral_expectedS_volterra_left hu hy pc.bm1_pi, ← circleIntegral_smul]
      exact circleIntegral_congr_Icc hu hy fun _ _ ↦ by ring,
    show circleIntegral u y (fun z ↦ pc.expectedS z y * f z u) =
      circleIntegral u y (fun v ↦ pc.meanService * f v u +
        pc.rho * pc.pi v * circleIntegral u v (fun z ↦ pc.expectedS z v * f z u)) from by
      rw [circleIntegral_congr_Icc hu hy (fun _ _ ↦ mul_comm _ _),
        pc.circleIntegral_expectedS_volterra_left hu hy hfu]
      exact circleIntegral_congr_Icc hu hy
        fun v hv ↦ by rw [circleIntegral_congr_Icc hu hv (fun _ _ ↦ mul_comm _ _)],
    show ∀ a b c d e : ℝ, a + (b + c) + d + e = b + (a + c + d + e) from fun _ _ _ _ _ ↦ by
      ring, ← circleIntegral_add hu hy hi1.intervalIntegrable hi2.intervalIntegrable,
    ← circleIntegral_add hu hy (hi1.add hi2).intervalIntegrable hi3.intervalIntegrable,
    ← circleIntegral_add hu hy ((hi1.add hi2).add hi3).intervalIntegrable hi4.intervalIntegrable]
  exact congr_arg (_ + ·) (circleIntegral_congr_Icc hu hy fun _ _ ↦ by rw [pc.condWait_def]; ring)

/-- Integral-form Fubini–Volterra identity linking the weighted conditional waiting integral to
the customer-spread fixed-point integral equation (`main.tex:522–537`). -/
theorem lam_mul_meanBatch_mul_pi_mul_circleIntegral_condWait_eq (pc : PollingCircle)
    {f : ℝ → ℝ → ℝ} (hf_cpi : InCPi pc f) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.lam * pc.meanBatch * pc.pi x *
        circleIntegral x y (fun u ↦ pc.serverDensity u * pc.condWait f u y) =
      circleIntegral x y (fun v ↦
        pc.rho * pc.pi v * (pc.lam * pc.meanBatch * pc.pi x *
          circleIntegral x v (fun u ↦ pc.serverDensity u * pc.condWait f u v)) +
        pc.rho * pc.pi x * circleIntegral x v (fun u ↦ pc.serverDensity u * f v u) +
        pc.fpeInhomog x v) := by
  let c₃ := pc.secondFactBatch / pc.meanBatch
  have hbf := pc.bm2_of_inCPi hf_cpi; have hcw := pc.bm2_condWait hf_cpi
  let K : ℝ → ℝ → ℝ := fun u v ↦ pc.serverDensity u * (pc.α + c₃ * pc.meanService * pc.pi v +
    pc.meanService * f v u + pc.rho * pc.pi v * pc.condWait f u v)
  have hK : BddMeas2 K := pc.bm1_serverDensity.fst.mul
    ((((BddMeas2.const pc.α).add (pc.bm1_pi.snd.smul (c₃ * pc.meanService))).add
      (hbf.swap.smul pc.meanService)).add
      ((pc.bm1_pi.snd.mul hcw).smul pc.rho |>.congr_Icc fun _ _ _ _ ↦ by ring))
  have hi_pi := (pc.bm1_pi.smul (pc.rho * pc.residualServiceMean)).intervalIntegrable
  rw [circleIntegral_congr_Icc hx hy (fun u hu ↦ by
        rw [pc.condWait_volterra_left hf_cpi hu hy, mul_add, ← circleIntegral_smul]
        congr 1; field_simp [(pc.serverDensity_pos hu).ne'] : ∀ u ∈ I01,
        pc.serverDensity u * pc.condWait f u y =
          pc.rho * pc.residualServiceMean * pc.pi u + circleIntegral u y (fun v ↦ K u v)),
    circleIntegral_add hx hy hi_pi (hK.intbl_ci_right hy), hK.circleIntegral_fubini_triangle hx hy,
    ← circleIntegral_add hx hy hi_pi (hK.intbl_ci_left hx), ← circleIntegral_smul]
  refine circleIntegral_congr_Icc hx hy fun v hv ↦ ?_
  let i1 := pc.bm1_serverDensity.smul (pc.α + c₃ * pc.meanService * pc.pi v)
  let i2 := ((pc.bm1_serverDensity.fst.mul hbf.swap).slice_left hv).smul pc.meanService
  let i3 := ((pc.bm1_serverDensity.fst.mul hcw).slice_left hv).smul (pc.rho * pc.pi v)
  rw [circleIntegral_congr_Icc hx hv (fun u _ ↦ by dsimp only [K]; ring : ∀ u ∈ I01, K u v =
      ((pc.α + c₃ * pc.meanService * pc.pi v) * pc.serverDensity u +
        pc.meanService * (pc.serverDensity u * f v u)) +
        (pc.rho * pc.pi v) * (pc.serverDensity u * pc.condWait f u v)),
    circleIntegral_add hx hv (i1.add i2).intervalIntegrable i3.intervalIntegrable,
    circleIntegral_add hx hv i1.intervalIntegrable i2.intervalIntegrable,
    circleIntegral_smul, circleIntegral_smul, circleIntegral_smul,
    pc.fpeInhomog_def, pc.residualServiceMean_def, pc.rho_def]; dsimp only [c₃]; ring

private lemma fpeKernel_eq_split (pc : PollingCircle) {f : ℝ → ℝ → ℝ} (hf_cpi : InCPi pc f)
    {x v : ℝ} (hx : x ∈ I01) (hv : v ∈ I01) :
    pc.fpeKernel f x v =
      pc.rho * pc.pi v * circleIntegral x v (fun u ↦ pc.serverDensity u * f x u) +
      pc.rho * pc.pi x * circleIntegral x v (fun u ↦ pc.serverDensity u * f v u) := by
  have hbf := pc.bm2_of_inCPi hf_cpi
  rw [pc.fpeKernel_def, circleIntegral_congr_Icc hx hv (fun u _ ↦ by ring :
      ∀ u ∈ I01, pc.serverDensity u * (pc.pi v * f x u + pc.pi x * f v u) =
        pc.pi v * (pc.serverDensity u * f x u) + pc.pi x * (pc.serverDensity u * f v u)),
    circleIntegral_add hx hv
      (((pc.bm1_serverDensity.snd.mul hbf).slice_right hx).smul (pc.pi v)).intervalIntegrable
      (((pc.bm1_serverDensity.fst.mul hbf.swap).slice_left hv).smul (pc.pi x)).intervalIntegrable,
    circleIntegral_smul, circleIntegral_smul]; ring

private lemma fpeRHS_intervalIntegrable_and_nonneg (pc : PollingCircle) {f : ℝ → ℝ → ℝ}
    (hf_cpi : InCPi pc f) {x : ℝ} (hx : x ∈ I01) :
    IntervalIntegrable (fun v ↦ pc.fpeKernel f x v + pc.fpeInhomog x v) volume 0 1 ∧
    (∀ v ∈ I01, 0 ≤ pc.fpeKernel f x v + pc.fpeInhomog x v) := by
  obtain ⟨_, hf_nn, _⟩ := (inCPi_iff pc f).mp hf_cpi; have hbf := pc.bm2_of_inCPi hf_cpi
  have hsd := pc.bm1_serverDensity.snd.circleIntegral_fst.slice_right hx
  have h1 := ((pc.bm1_pi.smul pc.rho).mul
    ((pc.bm1_serverDensity.snd.mul hbf).circleIntegral_fst.slice_right hx)).intervalIntegrable
  have h2 := ((pc.bm1_serverDensity.fst.mul hbf.swap).intbl_ci_left hx).const_mul (pc.rho * pc.pi x)
  have hInh : BddMeas1 (fun v ↦ pc.fpeInhomog x v) :=
    (((hsd.smul pc.α).add (pc.bm1_pi.smul (pc.rho * pc.secondService / (2 * pc.meanService)))).add
      ((pc.bm1_pi.mul hsd).smul (pc.meanService * (pc.secondFactBatch / pc.meanBatch)))).smul
      (pc.lam * pc.meanBatch * pc.pi x) |>.congr_Icc fun v _ ↦ by rw [pc.fpeInhomog_def]; ring
  refine ⟨((h1.add h2).congr fun v hv ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hv
      exact (pc.fpeKernel_eq_split hf_cpi hx ⟨hv.1.le, hv.2⟩).symm).add
    hInh.intervalIntegrable, fun v hv ↦ ?_⟩
  have := circleIntegral_nonneg hx hv fun _ hu ↦ pc.serverDensity_nonneg hu
  have := circleIntegral_nonneg hx hv
    (fun u hu ↦ mul_nonneg (pc.serverDensity_nonneg hu)
      (add_nonneg (mul_nonneg (pc.hpi_nonneg v hv) (hf_nn x hx u hu))
        (mul_nonneg (pc.hpi_nonneg x hx) (hf_nn v hv u hu))) :
      ∀ u ∈ I01, 0 ≤ pc.serverDensity u * (pc.pi v * f x u + pc.pi x * f v u))
  have := pc.rho_pos.le; have := pc.hα.le; have := pc.hlam.le; have := pc.meanBatch_pos.le
  have := pc.meanService_pos.le; have := pc.secondService_nonneg; have := pc.secondFactBatch_nonneg
  have := pc.hpi_nonneg x hx; have := pc.hpi_nonneg v hv
  rw [pc.fpeKernel_def, pc.fpeInhomog_def]; positivity

end PollingCircle

/-- Every `InCPi` solution of the customer-spread fixed-point equation (`IsFPESolution`)
satisfies the general Little's law identity (`SatisfiesLittleLawGeneral`) with `condWait`. -/
theorem satisfiesLittleLawGeneral_of_isFPESolution (pc : PollingCircle) {f : ℝ → ℝ → ℝ}
    (hf_cpi : InCPi pc f) (hf_sol : IsFPESolution pc f) :
    SatisfiesLittleLawGeneral pc f (pc.condWait f) := by
  intro x hx y hy
  let A : ℝ → ℝ := fun v ↦ circleIntegral x v (fun u ↦ pc.serverDensity u * f x u)
  let B : ℝ → ℝ := fun v ↦ pc.lam * pc.meanBatch * pc.pi x *
    circleIntegral x v (fun u ↦ pc.serverDensity u * pc.condWait f u v)
  let Δ : ℝ → ℝ := fun v ↦ A v - B v
  have hΔ_bm := ((pc.bm1_serverDensity.snd.mul
    (pc.bm2_of_inCPi hf_cpi)).circleIntegral_fst.slice_right hx).sub
    (((pc.bm1_serverDensity.fst.mul (pc.bm2_condWait hf_cpi)).circleIntegral_snd.slice_right
      hx).smul (pc.lam * pc.meanBatch * pc.pi x))
  obtain ⟨D, hD0, hΔ_bd⟩ := hΔ_bm.bdd
  have hΔ_i := ((pc.bm1_pi.smul pc.rho).mul hΔ_bm).intervalIntegrable
  have hA_i : IntervalIntegrable (fun w ↦ pc.rho * pc.pi w * A w + pc.rho * pc.pi x *
      circleIntegral x w (fun u ↦ pc.serverDensity u * f w u) + pc.fpeInhomog x w) volume 0 1 :=
    (pc.fpeRHS_intervalIntegrable_and_nonneg hf_cpi hx).1.congr fun w hw ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hw; rw [pc.fpeKernel_eq_split hf_cpi hx ⟨hw.1.le, hw.2⟩]
  have hΔ_vol : ∀ v ∈ I01, Δ v = circleIntegral x v (fun w ↦ pc.rho * pc.pi w * Δ w) :=
    fun v hv ↦ by
    dsimp only [Δ, A, B]
    rw [show circleIntegral x v (fun u ↦ pc.serverDensity u * f x u) = circleIntegral x v
        (fun w ↦ pc.rho * pc.pi w * A w + pc.rho * pc.pi x *
          circleIntegral x w (fun u ↦ pc.serverDensity u * f w u) + pc.fpeInhomog x w) from
        circleIntegral_congr_Icc hx hv fun w hw ↦ by
          rw [(isFPESolution_iff pc f).mp hf_sol x hx w hw, pc.fpeKernel_eq_split hf_cpi hx hw],
      pc.lam_mul_meanBatch_mul_pi_mul_circleIntegral_condWait_eq hf_cpi hx hv,
      ← circleIntegral_sub hx hv hA_i ((hA_i.sub hΔ_i).congr fun _ _ ↦ by ring)]
    exact circleIntegral_congr_Icc hx hv fun _ _ ↦ by ring
  have hpow : ∀ n : ℕ, ∀ v ∈ I01, |Δ v| ≤ pc.rho ^ n * D := Nat.rec (by simpa using hΔ_bd)
    fun n ih v hv ↦ by
      have hC : 0 ≤ pc.rho ^ (n + 1) * D := mul_nonneg (pow_nonneg pc.rho_pos.le _) hD0
      have hm (s : ℝ) (hs : ∀ w ∈ I01, s * (pc.rho * pc.pi w * Δ w) ≤
          pc.rho ^ (n + 1) * D * pc.pi w) : s * Δ v ≤ pc.rho ^ (n + 1) * D := by
        rw [hΔ_vol v hv, ← circleIntegral_smul]
        exact ((circleIntegral_mono hx hv (hΔ_i.const_mul s)
          (pc.pi_intervalIntegrable.const_mul _) hs).trans_eq
          (circleIntegral_smul _ _ _ _)).trans (mul_le_of_le_one_right hC (pc.piCirc_le_one hx hv))
      have h1 := hm 1 fun w hw ↦ by
        have := mul_nonneg pc.rho_pos.le (pc.hpi_nonneg w hw)
        rw [one_mul, pow_succ]; nlinarith [(abs_le.mp (ih w hw)).2]
      have h2 := hm (-1) fun w hw ↦ by
        have := mul_nonneg pc.rho_pos.le (pc.hpi_nonneg w hw)
        rw [pow_succ]; nlinarith [(abs_le.mp (ih w hw)).1]
      rw [Nat.succ_eq_add_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have heq0 : Δ y = 0 := abs_nonpos_iff.mp <| ge_of_tendsto (by simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one pc.rho_pos.le pc.rho_lt_one).mul_const D)
    (Eventually.of_forall fun n ↦ hpow n y hy)
  dsimp only [Δ, A, B] at heq0; linarith

/-- Any `InCPi` function satisfying the general Little's law identity (`SatisfiesLittleLawGeneral`)
with `condWait` solves the integrated fixed-point equation on every clockwise arc `[x, y*]`. -/
theorem circleIntegral_isFPESolution_of_satisfiesLittleLawGeneral (pc : PollingCircle)
    {f : ℝ → ℝ → ℝ} (hf_cpi : InCPi pc f)
    (hll : SatisfiesLittleLawGeneral pc f (pc.condWait f)) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    circleIntegral x y (fun v ↦ pc.serverDensity v * f x v) =
      circleIntegral x y (fun v ↦ pc.fpeKernel f x v + pc.fpeInhomog x v) := by
  rw [(satisfiesLittleLawGeneral_iff pc f (pc.condWait f)).mp hll x hx y hy,
    pc.lam_mul_meanBatch_mul_pi_mul_circleIntegral_condWait_eq hf_cpi hx hy]
  exact circleIntegral_congr_Icc hx hy fun v hv ↦ by
    rw [← (satisfiesLittleLawGeneral_iff pc f (pc.condWait f)).mp hll x hx v hv,
      pc.fpeKernel_eq_split hf_cpi hx hv]

/-- Any `InCPi` function satisfying the general Little's law identity (`SatisfiesLittleLawGeneral`)
with `condWait` solves the fixed-point equation `IsFPESolution` almost everywhere in `y ∈ [0, 1]`
for each `x ∈ [0, 1]`. -/
theorem ae_isFPESolution_of_satisfiesLittleLawGeneral (pc : PollingCircle) {f : ℝ → ℝ → ℝ}
    (hf_cpi : InCPi pc f) (hll : SatisfiesLittleLawGeneral pc f (pc.condWait f)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      pc.serverDensity y * f x y = pc.fpeKernel f x y + pc.fpeInhomog x y := by
  obtain ⟨_, hf_nn, _⟩ := (inCPi_iff pc f).mp hf_cpi
  have hg_i :=
    ((pc.bm1_serverDensity.snd.mul (pc.bm2_of_inCPi hf_cpi)).slice_right hx).intervalIntegrable
  obtain ⟨hh_i, hh_nn⟩ := pc.fpeRHS_intervalIntegrable_and_nonneg hf_cpi hx
  exact ae_eq_of_forall_intervalIntegral_eq_nonneg
    (fun v hv ↦ mul_nonneg (pc.serverDensity_nonneg hv) (hf_nn x hx v hv)) hh_nn
    ((ii_iff_iIcc zero_le_one).mp hg_i) ((ii_iff_iIcc zero_le_one).mp hh_i)
    (forall_intervalIntegral_eq_of_circleIntegral_eq hx hg_i hh_i fun y hy ↦
      circleIntegral_isFPESolution_of_satisfiesLittleLawGeneral pc hf_cpi hll hx hy)

end GeneralLittleLaw

end Papers.arxiv_2503_04448
