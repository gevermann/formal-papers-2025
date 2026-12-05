/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.GeomWalkDisp
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Geometric Frog Displacement Tails and Trivial Survival Regime

This module lifts the single-particle displacement tail formula (Lemma 2.4, `\label{lem:dist_d}`)
to random-parameter geometric and Beta frog processes (`IsGeomFrogProcess`, `IsBetaFrogProcess`) and
proves the trivial survival regime when `P(π_{0,0} = 1) > 0` and `P(η_0 = 0) < 1` (Section 1,
line 148 of `beta-ressubmissao_SPA-02Out.tex`).

## Main declarations

- **Lifted displacement tails (Lemma 2.4)**:
  - `geomFrog_rightDisp_tail_on`, `geomFrog_rightDisp_tail`, `betaFrog_rightDisp_tail`.
- **Trivial survival regime (Section 1)**:
  - `geomFrog_survives_of_prob_one_pos`.

## Source correspondence

- Trivial survival when `P(π = 1) > 0` (`beta-ressubmissao_SPA-02Out.tex`, line 148):
  `geomFrog_survives_of_prob_one_pos`.
- Lemma 2.4 (`\label{lem:dist_d}`, lines 370–372): `geomFrog_rightDisp_tail_on`,
  `geomFrog_rightDisp_tail`, `betaFrog_rightDisp_tail`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

/-! ### Lifting displacement tails to geometric and Beta frog processes -/

private noncomputable abbrev walkKernel : Kernel ℤ ℤ :=
  TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable abbrev walkLaw (z : ℤ) : Measure (ℕ → ℤ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac z) walkKernel

private lemma measurable_geomLifetimeMeasure_singleton (l : ℕ∞) :
    Measurable fun p : ℝ ↦ geomLifetimeMeasure p {l} := by
  have h_atom : (fun p : ℝ ↦ geomLifetimeMeasure p {l}) =
      fun p : ℝ ↦
        if p ∈ Set.Ioo (0 : ℝ) 1 then
          ENNReal.ofReal ((1 - p) * p ^ l.toNat) * (if l = ⊤ then 0 else 1)
        else if p = 1 then (if l = ⊤ then 1 else 0) else (if l = 0 then 1 else 0) := by
    ext p; by_cases h1 : p ∈ Set.Ioo (0 : ℝ) 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      cases l with
      | top => simpa using geomLifetimeMeasure_top_singleton h1.1 h1.2
      | coe k => simpa using geomLifetimeMeasure_singleton_natCast h1.1 h1.2 k
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      by_cases h2 : p = 1
      · subst h2; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), geomLifetimeMeasure_one,
          Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp [Pi.single_apply, eq_comm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), geomLifetimeMeasure_def]
        split_ifs with h0 h0' <;>
          simp_all [Measure.dirac_apply' _ MeasurableSet.of_discrete, eq_comm]
  rw [h_atom]
  refine Measurable.ite measurableSet_Ioo (by fun_prop)
    (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)

private lemma lintegral_condLaw_L_π {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    (z : ℤ) (i : ℕ) {B : Set ℝ} (hB : MeasurableSet B) (f : ℕ∞ → ℝ≥0∞) :
    (∫⁻ ω in {ω | π ω z i ∈ B}, f (L ω z i) ∂P) =
      ∫⁻ ω in {ω | π ω z i ∈ B}, (∫⁻ l, f l ∂geomLifetimeMeasure (π ω z i)) ∂P := by
  have hmeas_E : MeasurableSet {ω | π ω z i ∈ B} := (hgeom.measurable_π z i) hB
  have h_ind_meas : ∀ l : ℕ∞,
      Measurable fun ω ↦ ({l} : Set ℕ∞).indicator (fun _ ↦ (1 : ℝ≥0∞)) (L ω z i) :=
    fun l ↦ (Measurable.of_discrete.indicator (measurableSet_singleton l)).comp
      (hgeom.measurable_L z i)
  have h_atom_meas : ∀ l : ℕ∞, Measurable fun ω ↦ geomLifetimeMeasure (π ω z i) {l} :=
    fun l ↦ (measurable_geomLifetimeMeasure_singleton l).comp (hgeom.measurable_π z i)
  have hL_tsum : (∫⁻ ω in {ω | π ω z i ∈ B}, f (L ω z i) ∂P) =
      ∑' l : ℕ∞, f l * P ({ω | π ω z i ∈ B} ∩ {ω | L ω z i = l}) := by
    rw [show (fun ω ↦ f (L ω z i)) = fun ω ↦ ∑' l : ℕ∞, f l *
        ({l} : Set ℕ∞).indicator (fun _ ↦ (1 : ℝ≥0∞)) (L ω z i) by
      ext ω; rw [tsum_eq_single (L ω z i)]
      · simp
      · intro b' hb'; simp [Ne.symm hb'],
      lintegral_tsum fun l ↦ ((h_ind_meas l).const_mul _).aemeasurable]
    refine tsum_congr fun l ↦ ?_
    rw [lintegral_const_mul (f l) (h_ind_meas l),
      lintegral_indicator_const_comp (hgeom.measurable_L z i) (measurableSet_singleton l),
      one_mul, Measure.restrict_apply' hmeas_E, Set.inter_comm]; rfl
  have hR_tsum : (∫⁻ ω in {ω | π ω z i ∈ B}, (∫⁻ l, f l ∂geomLifetimeMeasure (π ω z i)) ∂P) =
      ∑' l : ℕ∞, f l * P ({ω | π ω z i ∈ B} ∩ {ω | L ω z i = l}) := by
    rw [show (fun ω ↦ ∫⁻ l, f l ∂geomLifetimeMeasure (π ω z i)) =
        fun ω ↦ ∑' l : ℕ∞, f l * geomLifetimeMeasure (π ω z i) {l} by
      ext ω; rw [lintegral_countable'],
      lintegral_tsum fun l ↦ ((h_atom_meas l).const_mul _).aemeasurable]
    refine tsum_congr fun l ↦ ?_
    rw [lintegral_const_mul (f l) (h_atom_meas l)]
    simpa using congrArg (f l * ·)
      (hgeom.condLaw_L_π z i hB (measurableSet_singleton l)).symm
  exact hL_tsum.trans hR_tsum.symm

/-- Lemma 2.4 (`\label{lem:dist_d}`, Lebensztayn–Machado–Popov 2005, Lemma 2.1) conditioned on
`π_{z,i} ∈ B` for any measurable `B : Set ℝ`. -/
theorem geomFrog_rightDisp_tail_on {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    (z : ℤ) (i n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    P ({ω | π ω z i ∈ B} ∩ {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) z i}) =
      ∫⁻ ω in {ω | π ω z i ∈ B}, ENNReal.ofReal (frogRightTailBase (π ω z i) ^ n) ∂P := by
  let _ : IsProbabilityMeasure P := hgeom.isProbabilityMeasure
  have hmeas_π : Measurable fun ω ↦ π ω z i := hgeom.measurable_π z i
  have hmeas_L : Measurable fun ω ↦ L ω z i := hgeom.measurable_L z i
  have hmeas_S : Measurable fun ω m ↦ S ω z i m :=
    measurable_pi_iff.mpr fun m ↦ hgeom.measurable_S z i m
  have hindep : IndepFun (fun ω ↦ (π ω z i, L ω z i)) (fun ω m ↦ S ω z i m) P :=
    hgeom.indep_πL_ηS.comp
      (by fun_prop : Measurable fun p : (ℤ → ℕ → ℝ) × (ℤ → ℕ → ℕ∞) ↦ (p.1 z i, p.2 z i))
      (by fun_prop : Measurable fun p : (ℤ → ℕ) × (ℤ → ℕ → ℕ → ℤ) ↦ fun m ↦ p.2 z i m)
  let E_prod : Set ((ℝ × ℕ∞) × (ℕ → ℤ)) :=
    {q | q.1.1 ∈ B ∧ (q.1.2, q.2) ∈ rightDispTailSet z n}
  have hmeas_E_prod : MeasurableSet E_prod := by
    rw [show E_prod = ((B ×ˢ (Set.univ : Set ℕ∞)) ×ˢ (Set.univ : Set (ℕ → ℤ))) ∩
        {q : (ℝ × ℕ∞) × (ℕ → ℤ) | (q.1.2, q.2) ∈ rightDispTailSet z n} by
      ext ⟨⟨p, l⟩, w⟩; simp [E_prod]]
    exact ((hB.prod MeasurableSet.univ).prod MeasurableSet.univ).inter
      ((measurableSet_rightDispTailSet z n).preimage
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hpre : (fun ω ↦ ((π ω z i, L ω z i), fun m ↦ S ω z i m)) ⁻¹' E_prod =
      {ω | π ω z i ∈ B} ∩ {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) z i} := by
    ext ω
    have hcongr := frogRightDisp_congr_of_start_at (hgeom.start_at ω z i)
      (L₁ := fun _ _ ↦ L ω z i) (L₂ := L ω) (S₁ := fun _ _ ↦ S ω z i) (S₂ := S ω) rfl rfl
    simp only [E_prod, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff,
      mem_rightDispTailSet_iff (l := L ω z i) (hgeom.start_at ω z i) i n, hcongr]
  let f : ℕ∞ → ℝ≥0∞ := fun l ↦ walkLaw z (Prod.mk l ⁻¹' rightDispTailSet z n)
  rw [← hpre, ← Measure.map_apply ((hmeas_π.prodMk hmeas_L).prodMk hmeas_S) hmeas_E_prod,
    (indepFun_iff_map_prod_eq_prod_map_map (hmeas_π.prodMk hmeas_L).aemeasurable
      hmeas_S.aemeasurable).mp hindep, (hgeom.hasLaw_S z i).map_eq,
    Measure.prod_apply hmeas_E_prod,
    lintegral_map (measurable_measure_prodMk_left hmeas_E_prod) (hmeas_π.prodMk hmeas_L)]
  have hrewrite :
      (∫⁻ ω, walkLaw z (Prod.mk (π ω z i, L ω z i) ⁻¹' E_prod) ∂P) =
      ∫⁻ ω in {ω | π ω z i ∈ B}, f (L ω z i) ∂P := by
    change _ = ∫⁻ ω in (fun ω ↦ π ω z i) ⁻¹' B, f (L ω z i) ∂P
    rw [← lintegral_indicator (hmeas_π hB)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : π ω z i ∈ B
    · simp only [E_prod, f, Set.indicator_of_mem (show ω ∈ (fun ω ↦ π ω z i) ⁻¹' B from hω)]
      congr 1; ext w; simp [hω]
    · simp [E_prod, hω]
  rw [hrewrite, lintegral_condLaw_L_π hgeom z i hB f]
  have hcongr_l : ∀ l : ℕ∞,
      walkLaw z (Prod.mk l ⁻¹' rightDispTailSet z n) =
      walkLaw z {w | (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ l) (fun _ _ ↦ w) z i} := fun l ↦
    measure_congr ((TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero walkKernel z).mono
      fun w hw0 ↦ mem_rightDispTailSet_iff (l := l) hw0 i n)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hgeom.ae_mem_Ioc_π z i)] with ω hω
  dsimp only [f]; simp_rw [hcongr_l]
  exact lintegral_geomLifetimeMeasure_rightDisp hω z i n

/-- Lemma 2.4 (unconditional rightward displacement tail for `IsGeomFrogProcess`):
`P(D_{z,i}^→ ≥ n) = E[((1 - √(1 - π_{z,i}^2)) / π_{z,i})^n]`. -/
theorem geomFrog_rightDisp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    (z : ℤ) (i n : ℕ) :
    P {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) z i} =
      ∫⁻ ω, ENNReal.ofReal (frogRightTailBase (π ω z i) ^ n) ∂P := by
  let _ : IsProbabilityMeasure P := hgeom.isProbabilityMeasure
  have hmeas_L : Measurable fun ω ↦ L ω z i := hgeom.measurable_L z i
  have hmeas_S : Measurable fun ω m ↦ S ω z i m :=
    measurable_pi_iff.mpr fun m ↦ hgeom.measurable_S z i m
  have hindep_LS : IndepFun (fun ω ↦ L ω z i) (fun ω m ↦ S ω z i m) P :=
    hgeom.indep_ηL_S.comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply z).comp measurable_snd))
      (by fun_prop : Measurable fun s : ℤ → ℕ → ℕ → ℤ ↦ fun m ↦ s z i m)
  have hpre : (fun ω ↦ (L ω z i, fun m ↦ S ω z i m)) ⁻¹' rightDispTailSet z n =
      {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) z i} := by
    ext ω
    have hcongr := frogRightDisp_congr_of_start_at (hgeom.start_at ω z i)
      (L₁ := fun _ _ ↦ L ω z i) (L₂ := L ω) (S₁ := fun _ _ ↦ S ω z i) (S₂ := S ω) rfl rfl
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      mem_rightDispTailSet_iff (l := L ω z i) (hgeom.start_at ω z i) i n, hcongr]
  let f : ℕ∞ → ℝ≥0∞ := fun l ↦ walkLaw z (Prod.mk l ⁻¹' rightDispTailSet z n)
  rw [← hpre, ← Measure.map_apply (hmeas_L.prodMk hmeas_S) (measurableSet_rightDispTailSet z n),
    (indepFun_iff_map_prod_eq_prod_map_map hmeas_L.aemeasurable hmeas_S.aemeasurable).mp hindep_LS,
    (hgeom.hasLaw_S z i).map_eq, Measure.prod_apply (measurableSet_rightDispTailSet z n),
    lintegral_map (measurable_measure_prodMk_left (measurableSet_rightDispTailSet z n)) hmeas_L]
  have huniv := lintegral_condLaw_L_π hgeom z i MeasurableSet.univ f
  simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ] at huniv
  change (∫⁻ ω, f (L ω z i) ∂P) = _; rw [huniv]
  have hcongr_l : ∀ l : ℕ∞,
      walkLaw z (Prod.mk l ⁻¹' rightDispTailSet z n) =
      walkLaw z {w | (n : ℕ∞) ≤ frogRightDisp (fun _ _ ↦ l) (fun _ _ ↦ w) z i} := fun l ↦
    measure_congr ((TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero walkKernel z).mono
      fun w hw0 ↦ mem_rightDispTailSet_iff (l := l) hw0 i n)
  refine lintegral_congr_ae ?_
  filter_upwards [hgeom.ae_mem_Ioc_π z i] with ω hω
  dsimp only [f]; simp_rw [hcongr_l]
  exact lintegral_geomLifetimeMeasure_rightDisp hω z i n

/-- Lemma 2.4 specialized to `IsBetaFrogProcess`:
`P(D_{0,0}^→ ≥ n) = ∫ p, frogRightTailBase p ^ n ∂betaMeasure α β`. -/
theorem betaFrog_rightDisp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} {α β : ℝ} (hbeta : IsBetaFrogProcess P η L S π α β)
    (n : ℕ) :
    P {ω | (n : ℕ∞) ≤ frogRightDisp (L ω) (S ω) 0 0} =
      ∫⁻ p, ENNReal.ofReal (frogRightTailBase p ^ n) ∂betaMeasure α β := by
  rw [geomFrog_rightDisp_tail hbeta.toIsGeomFrogProcess 0 0 n, ← hbeta.hasLaw_π.map_eq,
    lintegral_map (by fun_prop) (hbeta.measurable_π 0 0)]

/-! ### Trivial survival regime (`P(π = 1) > 0`, Section 1) -/

/-- Section 1 (trivial survival regime, line 148): if `P(π_{0,0} = 1) > 0` and `P(η_0 = 0) < 1`,
then the geometric frog model survives with positive probability. -/
theorem geomFrog_survives_of_prob_one_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → ℤ → ℕ} {L : Ω → ℤ → ℕ → ℕ∞} {S : Ω → ℤ → ℕ → ℕ → ℤ}
    {π : Ω → ℤ → ℕ → ℝ} (hgeom : IsGeomFrogProcess P η L S π)
    (hπ1 : 0 < P {ω | π ω 0 0 = 1}) (hη0 : P {ω | η ω 0 = 0} < 1) :
    0 < P {ω | FrogSurvives (η ω) (L ω) (S ω)} := by
  let _ : IsProbabilityMeasure P := hgeom.isProbabilityMeasure
  let E_π : Set Ω := {ω | π ω 0 0 = 1}
  let E_η : Set Ω := {ω | 1 ≤ η ω 0}
  let E_L : Set Ω := {ω | L ω 0 0 = ⊤}
  have hEL_meas : MeasurableSet E_L := (hgeom.measurable_L 0 0) (measurableSet_singleton ⊤)
  have hEη_pos : 0 < P E_η := by
    rw [show E_η = ((fun ω ↦ η ω 0) ⁻¹' {0})ᶜ by ext ω; simp [E_η]; omega,
      prob_compl_eq_one_sub ((hgeom.measurable_η 0) (measurableSet_singleton 0))]
    exact tsub_pos_iff_lt.mpr hη0
  have hindep_πη : IndepFun (fun ω ↦ π ω 0 0) (fun ω ↦ η ω 0) P :=
    hgeom.indep_π_ηS.comp ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
      ((measurable_pi_apply 0).comp measurable_fst)
  have hEπη_pos : 0 < P (E_π ∩ E_η) := by
    change 0 < P ((fun ω ↦ π ω 0 0) ⁻¹' {1} ∩ (fun ω ↦ η ω 0) ⁻¹' Set.Ici 1)
    rw [hindep_πη.measure_inter_preimage_eq_mul {1} (Set.Ici 1)
      (measurableSet_singleton 1) measurableSet_Ici]
    exact ENNReal.mul_pos hπ1.ne' hEη_pos.ne'
  have hEπL_eq : P (E_π ∩ E_L) = P E_π := by
    change P ({ω | π ω 0 0 ∈ ({1} : Set ℝ)} ∩ {ω | L ω 0 0 ∈ ({⊤} : Set ℕ∞)}) = P E_π
    rw [hgeom.condLaw_L_π 0 0 (measurableSet_singleton 1) (measurableSet_singleton ⊤)]
    change ∫⁻ ω in (fun ω ↦ π ω 0 0) ⁻¹' {1}, geomLifetimeMeasure (π ω 0 0) {⊤} ∂P = P E_π
    rw [setLIntegral_congr_fun ((hgeom.measurable_π 0 0) (measurableSet_singleton 1))
        (fun ω (hω : π ω 0 0 = 1) ↦ by
          rw [hω, geomLifetimeMeasure_one, Measure.dirac_apply' _ (measurableSet_singleton ⊤),
            Set.indicator_of_mem (Set.mem_singleton ⊤), Pi.one_apply]),
      setLIntegral_const, one_mul]
    rfl
  have hdiff0 : P (E_π \ E_L) = 0 := by
    have hsplit := measure_inter_add_sdiff (μ := P) E_π hEL_meas
    rw [hEπL_eq] at hsplit; by_contra! hne
    have hlt := ENNReal.add_lt_add_left (measure_ne_top P E_π) (pos_iff_ne_zero.mpr hne)
    rw [add_zero, hsplit] at hlt; exact lt_irrefl _ hlt
  have hgood_pos : 0 < P (E_π ∩ E_η ∩ E_L) := by
    have hsplit := measure_inter_add_sdiff (μ := P) (E_π ∩ E_η) hEL_meas
    rw [measure_mono_null (Set.sdiff_subset_sdiff_left Set.inter_subset_left) hdiff0, add_zero]
      at hsplit
    rwa [hsplit]
  refine hgood_pos.trans_le (measure_mono fun ω ⟨⟨_, hη1⟩, hLtop⟩ ↦ ?_)
  change 1 ≤ η ω 0 at hη1; change L ω 0 0 = ⊤ at hLtop
  exact frogSurvives_iff.mpr fun t ↦
    ⟨(0, 0), mem_frogActiveParticlesAt_iff.mpr ⟨hη1, by simp, by simp [hLtop]⟩⟩

end Papers.arxiv_2503_09766
