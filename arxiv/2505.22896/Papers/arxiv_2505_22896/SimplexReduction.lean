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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Convex.FullSimplex

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine

/-!
# Simplex Integral Reduction (Prudnikov Entry 3.2.2.3)

Formalizes the `n`-variable simplex reduction of Section 6.4 of R. D. George and C. Vignat,
"Exploring Integration by Differentiation" (`arXiv:2505.22896`,
`paper2.tex:765-775`):

1. **Tonelli / Lebesgue reduction (`lintegral_fullSimplex_comp_sum_mul_prod_rpow`)**:
   Reduces integrals of `f (∑ x_i) * ∏ x_i^{a_i - 1}` over `TauCeti.fullSimplex n`
   (`n ≥ 1`, `a_i > 0`) to a 1D integral over `(0, 1)` against `t^{∑ a_i - 1}`.
2. **Integrability criterion and Bochner evaluation**:
   - `integrableOn_fullSimplex_comp_sum_mul_prod_rpow_iff`: necessary-and-sufficient
     integrability equivalence between the `n`-simplex and `(0, 1)`.
   - `integral_fullSimplex_comp_sum_mul_prod_rpow` and
     `integral_fullSimplex_comp_sum_mul_prod_div_gamma`: signed Bochner and Gamma-normalized
     Prudnikov Entry (3.2.2.3) identities.

## Main declarations

* `Papers.«arxiv-2505.22896».lintegral_fullSimplex_comp_sum_mul_prod_rpow`,
  `Papers.«arxiv-2505.22896».integrableOn_fullSimplex_comp_sum_mul_prod_rpow_iff`,
  `Papers.«arxiv-2505.22896».integral_fullSimplex_comp_sum_mul_prod_rpow`,
  `Papers.«arxiv-2505.22896».integral_fullSimplex_comp_sum_mul_prod_div_gamma`

## Source correspondence

* `paper2.tex` Section 6.4 (`L765-775`).
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Interval NNReal Nat

/-! ### Simplex reduction (Prudnikov Entry 3.2.2.3) -/

section SimplexReductionPrudnikov

private def openCoordSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {y : Fin n → ℝ | (∀ i : Fin n, 0 < y i) ∧ ∑ i : Fin n, y i < 1}

private lemma openCoordSimplex_eq_interior (n : ℕ) :
    openCoordSimplex n = interior (TauCeti.coordinateSimplex (Fin n)) :=
  (TauCeti.interior_coordinateSimplex (ι := Fin n)).symm

private lemma measurableSet_openCoordSimplex (n : ℕ) :
    MeasurableSet (openCoordSimplex n) := by
  rw [openCoordSimplex_eq_interior]
  exact isOpen_interior.measurableSet

private lemma measurableSet_coordinateSimplex' (n : ℕ) :
    MeasurableSet (TauCeti.coordinateSimplex (Fin n)) :=
  (TauCeti.isCompact_coordinateSimplex (Fin n)).measurableSet

private lemma volume_coordHyperplane_eq_zero {n : ℕ} (i : Fin (n + 1)) :
    volume ({y : Fin (n + 1) → ℝ | y i = 0}) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hpre : e ⁻¹' ({(0 : ℝ)} ×ˢ Set.univ) = {y : Fin (n + 1) → ℝ | y i = 0} := by
    ext y; simp [e]
  rw [← hpre, hmp.measure_preimage
      (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_sumHyperplane_eq_zero (n : ℕ) :
    volume ({y : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), y i = 1}) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  let T : Set (ℝ × (Fin n → ℝ)) := {p | p.1 + ∑ k : Fin n, p.2 k = 1}
  have hT_meas : MeasurableSet T :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hpre : e ⁻¹' T = {y : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), y i = 1} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, T, e, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.sum_univ_succ]
    rfl
  have hmeas_T : Measurable (T.indicator (1 : ℝ × (Fin n → ℝ) → ℝ≥0∞)) :=
    measurable_const.indicator hT_meas
  rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet,
    ← MeasureTheory.lintegral_indicator_one hT_meas, Measure.volume_eq_prod,
    MeasureTheory.lintegral_prod_symm _ hmeas_T.aemeasurable]
  have hcol_zero : ∀ w : Fin n → ℝ,
      ∫⁻ t : ℝ, T.indicator (1 : ℝ × (Fin n → ℝ) → ℝ≥0∞) (t, w) = 0 := fun w ↦ by
    have hfib : (fun t : ℝ ↦ T.indicator (1 : ℝ × (Fin n → ℝ) → ℝ≥0∞) (t, w)) =
        ({1 - ∑ k : Fin n, w k} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) := by
      ext t
      simp only [T, indicator_apply, Pi.one_apply, mem_ofPred_eq, mem_singleton_iff]
      by_cases h : t + ∑ k : Fin n, w k = 1
      · have h' : t = 1 - ∑ k : Fin n, w k := by linarith
        simp [h']
      · have h' : t ≠ 1 - ∑ k : Fin n, w k := fun hc ↦ h (by linarith)
        simp [h, h']
    rw [hfib, MeasureTheory.lintegral_indicator_one (measurableSet_singleton _),
      Real.volume_singleton]
  simp_rw [hcol_zero]
  exact lintegral_zero

private lemma openCoordSimplex_ae_eq_coordinateSimplex (n : ℕ) [NeZero n] :
    openCoordSimplex n =ᵐ[volume] TauCeti.coordinateSimplex (Fin n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hsub : openCoordSimplex (m + 1) ⊆ TauCeti.coordinateSimplex (Fin (m + 1)) := fun y hy ↦
    (TauCeti.mem_coordinateSimplex (Fin (m + 1)) y).mpr ⟨fun i ↦ (hy.1 i).le, hy.2.le⟩
  have hdiff_sub : TauCeti.coordinateSimplex (Fin (m + 1)) \ openCoordSimplex (m + 1) ⊆
      (⋃ i : Fin (m + 1), {y : Fin (m + 1) → ℝ | y i = 0}) ∪
        {y : Fin (m + 1) → ℝ | ∑ i : Fin (m + 1), y i = 1} := by
    intro y ⟨hy, hno⟩
    have hy' := (TauCeti.mem_coordinateSimplex (Fin (m + 1)) y).mp hy
    by_cases hall : ∀ i : Fin (m + 1), 0 < y i
    · right
      have hnot_lt : ¬ (∑ i : Fin (m + 1), y i < 1) := fun hlt ↦ hno ⟨hall, hlt⟩
      exact le_antisymm hy'.2 (not_lt.mp hnot_lt)
    · left
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact mem_iUnion.mpr ⟨i, le_antisymm hi (hy'.1 i)⟩
  have hnull_union : volume ((⋃ i : Fin (m + 1), {y : Fin (m + 1) → ℝ | y i = 0}) ∪
      {y : Fin (m + 1) → ℝ | ∑ i : Fin (m + 1), y i = 1}) = 0 :=
    measure_union_null (measure_iUnion_null volume_coordHyperplane_eq_zero)
      (volume_sumHyperplane_eq_zero m)
  have hnull : volume (TauCeti.coordinateSimplex (Fin (m + 1)) \ openCoordSimplex (m + 1)) = 0 :=
    measure_mono_null hdiff_sub hnull_union
  rw [ae_eq_set]
  exact ⟨measure_mono_null (fun _ hy ↦ (hy.2 (hsub hy.1)).elim) measure_empty, hnull⟩

private lemma lintegral_fullSimplex_eq_openCoordSimplex (n : ℕ) [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in TauCeti.fullSimplex n, g x =
      ∫⁻ y in openCoordSimplex n, g (WithLp.toLp 2 y) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) :=
    PiLp.volume_preserving_toLp (Fin n)
  have hind_meas : Measurable ((TauCeti.fullSimplex n).indicator g) :=
    hg.indicator (TauCeti.isCompact_fullSimplex n).measurableSet
  rw [← lintegral_indicator (TauCeti.isCompact_fullSimplex n).measurableSet,
    ← hmp.lintegral_comp' hind_meas.aemeasurable]
  have hcongr : (fun y : Fin n → ℝ ↦
      (TauCeti.fullSimplex n).indicator g (MeasurableEquiv.toLp 2 (Fin n → ℝ) y)) =
      (TauCeti.coordinateSimplex (Fin n)).indicator (fun y ↦ g (WithLp.toLp 2 y)) := by
    ext y
    have hy_iff : WithLp.toLp 2 y ∈ TauCeti.fullSimplex n ↔
        y ∈ TauCeti.coordinateSimplex (Fin n) := by
      simp [TauCeti.mem_fullSimplex_iff, TauCeti.mem_coordinateSimplex]
    by_cases hy : y ∈ TauCeti.coordinateSimplex (Fin n)
    · simp [MeasurableEquiv.toLp_apply, hy, hy_iff.mpr hy]
    · simp [MeasurableEquiv.toLp_apply, hy, show WithLp.toLp 2 y ∉ TauCeti.fullSimplex n from
        fun hc ↦ hy (hy_iff.mp hc)]
  rw [hcongr, lintegral_indicator (measurableSet_coordinateSimplex' n)]
  exact setLIntegral_congr (openCoordSimplex_ae_eq_coordinateSimplex n).symm

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    (e : ι → ℝ) : (∏ i ∈ s, c ^ e i) = c ^ (∑ i ∈ s, e i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s his ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, Real.rpow_add hc]

private lemma lintegral_openCoordSimplex_comp_sum_mul_prod_rpow :
    ∀ (m : ℕ) (a : Fin (m + 1) → ℝ), (∀ i : Fin (m + 1), 0 < a i) →
      ∀ {f : ℝ → ℝ≥0∞}, Measurable f →
        ∫⁻ y in openCoordSimplex (m + 1),
            f (∑ i : Fin (m + 1), y i) *
              ∏ i : Fin (m + 1), ENNReal.ofReal (y i ^ (a i - 1)) =
          ENNReal.ofReal ((∏ i : Fin (m + 1), Real.Gamma (a i)) /
              Real.Gamma (∑ i : Fin (m + 1), a i)) *
            ∫⁻ t in Ioo (0 : ℝ) 1,
              f t * ENNReal.ofReal (t ^ ((∑ i : Fin (m + 1), a i) - 1))
  | 0, a, ha, f, hf => by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hG_meas : Measurable ((openCoordSimplex 1).indicator fun y : Fin 1 → ℝ ↦
        f (∑ i : Fin 1, y i) * ∏ i : Fin 1, ENNReal.ofReal (y i ^ (a i - 1))) :=
      Measurable.indicator (by fun_prop) (measurableSet_openCoordSimplex 1)
    rw [← lintegral_indicator (measurableSet_openCoordSimplex 1),
      ← hmp.symm.lintegral_comp' hG_meas.aemeasurable,
      ← lintegral_indicator measurableSet_Ioo]
    have hcongr : (fun t : ℝ ↦ (openCoordSimplex 1).indicator
        (fun y : Fin 1 → ℝ ↦
          f (∑ i : Fin 1, y i) * ∏ i : Fin 1, ENNReal.ofReal (y i ^ (a i - 1))) (e.symm t)) =
        (Ioo (0 : ℝ) 1).indicator (fun t : ℝ ↦ f t * ENNReal.ofReal (t ^ (a 0 - 1))) := by
      ext t
      have he_symm : ∀ i : Fin 1, e.symm t i = t := fun i ↦ by simp [e]
      have hmem : e.symm t ∈ openCoordSimplex 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
        simp only [openCoordSimplex, mem_ofPred_eq, Fin.sum_univ_one, Fin.forall_fin_one, he_symm,
          mem_Ioo]
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · simp [hmem.mpr ht, ht, he_symm]
      · simp [ht, show e.symm t ∉ openCoordSimplex 1 from fun hc ↦ ht (hmem.mp hc)]
    rw [hcongr, lintegral_indicator measurableSet_Ioo]
    have hgam : (∏ i : Fin 1, Real.Gamma (a i)) / Real.Gamma (∑ i : Fin 1, a i) = 1 := by
      simp [div_self (Real.Gamma_pos_of_pos (ha 0)).ne']
    rw [hgam, ENNReal.ofReal_one, one_mul]
    simp
  | k + 1, a, ha, f, hf => by
    let M : ℕ := k + 1
    let a' : Fin M → ℝ := a ∘ Fin.succ
    have ha' : ∀ j : Fin M, 0 < a' j := fun j ↦ ha j.succ
    let A' : ℝ := ∑ j : Fin M, a' j
    have hA'_pos : 0 < A' :=
      Finset.sum_pos (fun j _ ↦ ha' j) Finset.univ_nonempty
    let C' : ℝ := (∏ j : Fin M, Real.Gamma (a' j)) / Real.Gamma A'
    have hC'_nn : 0 ≤ C' :=
      div_nonneg (Finset.prod_nonneg fun j _ ↦ (Real.Gamma_pos_of_pos (ha' j)).le)
        (Real.Gamma_pos_of_pos hA'_pos).le
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
    have hG_meas : Measurable ((openCoordSimplex (M + 1)).indicator fun y : Fin (M + 1) → ℝ ↦
        f (∑ i : Fin (M + 1), y i) * ∏ i : Fin (M + 1), ENNReal.ofReal (y i ^ (a i - 1))) :=
      Measurable.indicator (by fun_prop) (measurableSet_openCoordSimplex (M + 1))
    rw [← lintegral_indicator (measurableSet_openCoordSimplex (M + 1)),
      ← hmp.symm.lintegral_comp' hG_meas.aemeasurable, Measure.volume_eq_prod]
    have hG_prod : Measurable fun p : ℝ × (Fin M → ℝ) ↦
        (openCoordSimplex (M + 1)).indicator (fun y : Fin (M + 1) → ℝ ↦
          f (∑ i : Fin (M + 1), y i) * ∏ i : Fin (M + 1), ENNReal.ofReal (y i ^ (a i - 1)))
          (e.symm p) :=
      hG_meas.comp e.symm.measurable
    rw [MeasureTheory.lintegral_prod _ hG_prod.aemeasurable]
    have houter : (fun t : ℝ ↦ ∫⁻ w : Fin M → ℝ, (openCoordSimplex (M + 1)).indicator
        (fun y : Fin (M + 1) → ℝ ↦
          f (∑ i : Fin (M + 1), y i) * ∏ i : Fin (M + 1), ENNReal.ofReal (y i ^ (a i - 1)))
          (e.symm (t, w))) =
        (Ioo (0 : ℝ) 1).indicator (fun t : ℝ ↦
          ENNReal.ofReal C' * ENNReal.ofReal (t ^ (a 0 - 1)) *
            ∫⁻ w in Ioo t 1, f w * ENNReal.ofReal ((w - t) ^ (A' - 1))) := by
      ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem ht]
        have hc : 0 < 1 - t := sub_pos.mpr ht.2
        let c : ℝ := 1 - t
        let S_c : Set (Fin M → ℝ) :=
          {w : Fin M → ℝ | (∀ j : Fin M, 0 < w j) ∧ ∑ j : Fin M, w j < c}
        have hSc_eq : S_c = (⋂ j : Fin M, {w : Fin M → ℝ | 0 < w j}) ∩
            {w : Fin M → ℝ | ∑ j : Fin M, w j < c} := by
          ext w; simp [S_c]
        have hSc_meas : MeasurableSet S_c := by
          rw [hSc_eq]
          exact (MeasurableSet.iInter fun j ↦
            measurableSet_lt measurable_const (continuous_apply j).measurable).inter
            (measurableSet_lt
              (Finset.measurable_sum _ fun j _ ↦ (continuous_apply j).measurable) measurable_const)
        have hmem_cons : ∀ w : Fin M → ℝ,
            Fin.cons t w ∈ openCoordSimplex (M + 1) ↔ w ∈ S_c := fun w ↦ by
          simp only [openCoordSimplex, S_c, mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero,
            Fin.cons_succ]
          constructor
          · rintro ⟨hall, hsum⟩
            exact ⟨fun j ↦ hall j.succ, by linarith⟩
          · rintro ⟨hw, hsum⟩
            refine ⟨Fin.cases ht.1 hw, by linarith⟩
        have hrew : (fun w : Fin M → ℝ ↦ (openCoordSimplex (M + 1)).indicator
            (fun y : Fin (M + 1) → ℝ ↦
              f (∑ i : Fin (M + 1), y i) * ∏ i : Fin (M + 1), ENNReal.ofReal (y i ^ (a i - 1)))
              (e.symm (t, w))) =
            fun w : Fin M → ℝ ↦ ENNReal.ofReal (t ^ (a 0 - 1)) *
              S_c.indicator (fun w ↦
                f (t + ∑ j : Fin M, w j) * ∏ j : Fin M, ENNReal.ofReal (w j ^ (a' j - 1))) w := by
          ext w
          rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
          by_cases hw : w ∈ S_c
          · rw [indicator_of_mem ((hmem_cons w).mpr hw), indicator_of_mem hw,
              Fin.sum_univ_succ, Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, a', Function.comp_apply]
            ring
          · have hnot : Fin.cons t w ∉ openCoordSimplex (M + 1) := fun h ↦
              hw ((hmem_cons w).mp h)
            simp [hw, hnot]
        rw [hrew, lintegral_const_mul _ (Measurable.indicator (by fun_prop) hSc_meas)]
        let F : (Fin M → ℝ) → ℝ≥0∞ := S_c.indicator fun w ↦
          f (t + ∑ j : Fin M, w j) * ∏ j : Fin M, ENNReal.ofReal (w j ^ (a' j - 1))
        have hF_meas : Measurable F := Measurable.indicator (by fun_prop) hSc_meas
        have hmap : Measure.map (fun z : Fin M → ℝ ↦ c • z) volume =
            ENNReal.ofReal ((c ^ M)⁻¹) • volume := by
          simpa [Module.finrank_pi, Fintype.card_fin, abs_of_pos (pow_pos hc M)] using
            MeasureTheory.Measure.map_addHaar_smul (volume : Measure (Fin M → ℝ)) hc.ne'
        have hlmap := MeasureTheory.lintegral_map (μ := volume) hF_meas
          (continuous_const_smul c).measurable
        rw [hmap, lintegral_smul_measure] at hlmap
        have hscale : ∫⁻ w : Fin M → ℝ, F w =
            ENNReal.ofReal (c ^ M) * ∫⁻ z : Fin M → ℝ, F (c • z) := by
          calc ∫⁻ w, F w
              = (ENNReal.ofReal (c ^ M) * ENNReal.ofReal ((c ^ M)⁻¹)) * ∫⁻ w, F w := by
                rw [← ENNReal.ofReal_mul (pow_nonneg hc.le M),
                  mul_inv_cancel₀ (pow_ne_zero M hc.ne'), ENNReal.ofReal_one, one_mul]
            _ = ENNReal.ofReal (c ^ M) * (ENNReal.ofReal ((c ^ M)⁻¹) • ∫⁻ w, F w) := by
                rw [mul_assoc, smul_eq_mul]
            _ = ENNReal.ofReal (c ^ M) * ∫⁻ z, F (c • z) := by rw [← hlmap]
        have hFz : (fun z : Fin M → ℝ ↦ F (c • z)) =
            (openCoordSimplex M).indicator (fun z : Fin M → ℝ ↦
              ENNReal.ofReal (c ^ (A' - (M : ℝ))) *
                (f (t + c * ∑ j : Fin M, z j) *
                  ∏ j : Fin M, ENNReal.ofReal (z j ^ (a' j - 1)))) := by
          ext z
          have hmem_smul : c • z ∈ S_c ↔ z ∈ openCoordSimplex M := by
            simp only [S_c, openCoordSimplex, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul,
              ← Finset.mul_sum]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨fun j ↦ (mul_pos_iff_of_pos_left hc).mp (h1 j),
                (mul_lt_iff_lt_one_right hc).mp h2⟩
            · rintro ⟨h1, h2⟩
              exact ⟨fun j ↦ mul_pos hc (h1 j), (mul_lt_iff_lt_one_right hc).mpr h2⟩
          by_cases hz : z ∈ openCoordSimplex M
          · rw [show F (c • z) = S_c.indicator _ (c • z) from rfl,
              indicator_of_mem (hmem_smul.mpr hz), indicator_of_mem hz]
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            have hprod : ∏ j : Fin M, ENNReal.ofReal ((c * z j) ^ (a' j - 1)) =
                ENNReal.ofReal (c ^ (A' - (M : ℝ))) *
                  ∏ j : Fin M, ENNReal.ofReal (z j ^ (a' j - 1)) := by
              have hterm : ∀ j : Fin M, ENNReal.ofReal ((c * z j) ^ (a' j - 1)) =
                  ENNReal.ofReal (c ^ (a' j - 1)) * ENNReal.ofReal (z j ^ (a' j - 1)) := fun j ↦ by
                rw [Real.mul_rpow hc.le (hz.1 j).le,
                  ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
              rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_mul_distrib]
              congr 1
              rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg hc.le _),
                prod_rpow_eq_rpow_sum Finset.univ hc]
              congr 2
              simp [A', Finset.sum_sub_distrib]
            rw [hprod]
            ring
          · have hnot : c • z ∉ S_c := fun h ↦ hz (hmem_smul.mp h)
            simp [F, hz, hnot]
        rw [hscale, hFz, lintegral_indicator (measurableSet_openCoordSimplex M),
          lintegral_const_mul _ (by fun_prop)]
        have hc_comb : ENNReal.ofReal (c ^ M) * ENNReal.ofReal (c ^ (A' - (M : ℝ))) =
            ENNReal.ofReal c * ENNReal.ofReal (c ^ (A' - 1)) := by
          rw [← Real.rpow_natCast c M, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
            ← Real.rpow_add hc, ← ENNReal.ofReal_mul hc.le, ← Real.rpow_one_add' hc.le]
          · congr 2; ring
          · linarith
        have hih := lintegral_openCoordSimplex_comp_sum_mul_prod_rpow k a' ha'
          (f := fun s : ℝ ↦ f (t + c * s)) (hf.comp (by fun_prop))
        rw [hih]
        let G_t : ℝ → ℝ≥0∞ := fun w ↦
          if t < w then f w * ENNReal.ofReal ((w - t) ^ (A' - 1)) else 0
        have hchg : ENNReal.ofReal c * ENNReal.ofReal (c ^ (A' - 1)) *
            ∫⁻ u in Ioo (0 : ℝ) 1, f (t + c * u) * ENNReal.ofReal (u ^ (A' - 1)) =
            ∫⁻ w in Ioo t 1, f w * ENNReal.ofReal ((w - t) ^ (A' - 1)) := by
          calc ENNReal.ofReal c * ENNReal.ofReal (c ^ (A' - 1)) *
                ∫⁻ u in Ioo (0 : ℝ) 1, f (t + c * u) * ENNReal.ofReal (u ^ (A' - 1))
              = ENNReal.ofReal c * (ENNReal.ofReal (c ^ (A' - 1)) *
                  ∫⁻ u in Ioo (0 : ℝ) 1, f (t + c * u) * ENNReal.ofReal (u ^ (A' - 1))) := by
                ring
            _ = ENNReal.ofReal c * ∫⁻ u in Ioo (0 : ℝ) 1, G_t (c * u + t) := by
                congr 1
                rw [← lintegral_const_mul _ (by fun_prop)]
                refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
                have htu : t < c * u + t := lt_add_of_pos_left t (mul_pos hc hu.1)
                simp only [G_t, htu, ↓reduceIte, add_sub_cancel_right]
                rw [← mul_assoc, mul_comm (ENNReal.ofReal (c ^ (A' - 1))) (f _), mul_assoc,
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
                  ← Real.mul_rpow hc.le hu.1.le, add_comm (c * u) t]
            _ = ENNReal.ofReal c * ∫⁻ u in Ι (0 : ℝ) 1, G_t (c * u + t) := by
                congr 1
                rw [uIoc_of_le zero_le_one]
                exact setLIntegral_congr Ioo_ae_eq_Ioc
            _ = ENNReal.ofReal c * (ENNReal.ofReal |c⁻¹| *
                  ∫⁻ w in Ι (c * 0 + t) (c * 1 + t), G_t w) := by
                congr 1
                exact TauCeti.setLIntegral_comp_mul_add_uIoc G_t hc.ne' t 0 1
            _ = ∫⁻ w in Ioo t 1, f w * ENNReal.ofReal ((w - t) ^ (A' - 1)) := by
                have hlim1 : c * 1 + t = 1 := by simp [c]
                rw [mul_zero, zero_add, hlim1, abs_of_pos (inv_pos.mpr hc), ← mul_assoc,
                  ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
                  one_mul, uIoc_of_le ht.2.le, ← setLIntegral_congr Ioo_ae_eq_Ioc]
                refine setLIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
                simp [G_t, hw.1]
        change ENNReal.ofReal (t ^ (a 0 - 1)) * (ENNReal.ofReal (c ^ M) *
          (ENNReal.ofReal (c ^ (A' - (M : ℝ))) * (ENNReal.ofReal C' *
            ∫⁻ u in Ioo (0 : ℝ) 1, f (t + c * u) * ENNReal.ofReal (u ^ (A' - 1))))) = _
        calc ENNReal.ofReal (t ^ (a 0 - 1)) * (ENNReal.ofReal (c ^ M) *
              (ENNReal.ofReal (c ^ (A' - (M : ℝ))) * (ENNReal.ofReal C' *
                ∫⁻ u in Ioo (0 : ℝ) 1, f (t + c * u) * ENNReal.ofReal (u ^ (A' - 1)))))
            = ENNReal.ofReal C' * ENNReal.ofReal (t ^ (a 0 - 1)) *
                ((ENNReal.ofReal (c ^ M) * ENNReal.ofReal (c ^ (A' - (M : ℝ)))) *
                  ∫⁻ u in Ioo 0 1, f (t + c * u) * ENNReal.ofReal (u ^ (A' - 1))) := by ring
          _ = ENNReal.ofReal C' * ENNReal.ofReal (t ^ (a 0 - 1)) *
                (ENNReal.ofReal c * ENNReal.ofReal (c ^ (A' - 1)) *
                  ∫⁻ u in Ioo 0 1, f (t + c * u) * ENNReal.ofReal (u ^ (A' - 1))) := by
              rw [hc_comb]
          _ = ENNReal.ofReal C' * ENNReal.ofReal (t ^ (a 0 - 1)) *
                ∫⁻ w in Ioo t 1, f w * ENNReal.ofReal ((w - t) ^ (A' - 1)) := by rw [hchg]
      · rw [indicator_of_notMem ht]
        have hzero : ∀ w : Fin M → ℝ, e.symm (t, w) ∉ openCoordSimplex (M + 1) := fun w hc ↦ by
          rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons] at hc
          have ht0 : 0 < t := by simpa using hc.1 0
          have hw0 : 0 < w 0 := by simpa using hc.1 (Fin.succ 0)
          have hsum_w : w 0 ≤ ∑ j : Fin M, w j :=
            Finset.single_le_sum (fun j _ ↦ (by simpa using hc.1 j.succ : 0 < w j).le)
              (Finset.mem_univ 0)
          have hsum_all : t + ∑ j : Fin M, w j < 1 := by simpa [Fin.sum_univ_succ] using hc.2
          exact ht ⟨ht0, by linarith⟩
        simp [hzero]
    rw [houter, lintegral_indicator measurableSet_Ioo]
    have hswap_meas : Measurable (Function.uncurry fun t w : ℝ ↦
        if t < w then f w * ENNReal.ofReal (t ^ (a 0 - 1)) *
          ENNReal.ofReal ((w - t) ^ (A' - 1)) else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
    have hmeas_inner : Measurable (fun t : ℝ ↦ ∫⁻ w in Ioo (0 : ℝ) 1,
        if t < w then f w * ENNReal.ofReal (t ^ (a 0 - 1)) *
          ENNReal.ofReal ((w - t) ^ (A' - 1)) else 0) := by
      simpa [Function.uncurry] using
        hswap_meas.lintegral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))
    have hsplit : ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal C' * ENNReal.ofReal (t ^ (a 0 - 1)) *
          ∫⁻ w in Ioo t 1, f w * ENNReal.ofReal ((w - t) ^ (A' - 1)) =
        ENNReal.ofReal C' * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ w in Ioo (0 : ℝ) 1,
          if t < w then f w * ENNReal.ofReal (t ^ (a 0 - 1)) *
            ENNReal.ofReal ((w - t) ^ (A' - 1)) else 0 := by
      rw [← lintegral_const_mul _ hmeas_inner]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [mul_assoc, ← lintegral_const_mul _ (by fun_prop)]
      congr 1
      have hsub : Ioo t 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left ht.1.le
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext w
      by_cases hw : w ∈ Ioo (0 : ℝ) 1
      · by_cases htw : t < w
        · have hmem : w ∈ Ioo t 1 := ⟨htw, hw.2⟩
          simp [hw, htw, hmem]; ring
        · have hnot : w ∉ Ioo t 1 := fun h ↦ htw h.1
          simp [hw, htw, hnot]
      · have hnot : w ∉ Ioo t 1 := fun h ↦ hw (hsub h)
        simp [hw, hnot]
    rw [hsplit, MeasureTheory.lintegral_lintegral_swap hswap_meas.aemeasurable]
    have hinner_w : (fun w : ℝ ↦ ∫⁻ t in Ioo (0 : ℝ) 1,
        if t < w then f w * ENNReal.ofReal (t ^ (a 0 - 1)) *
          ENNReal.ofReal ((w - t) ^ (A' - 1)) else 0) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun w : ℝ ↦
          ENNReal.ofReal (Real.Gamma (a 0) * Real.Gamma A' / Real.Gamma (a 0 + A')) *
            (f w * ENNReal.ofReal (w ^ (a 0 + A' - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hw0 : 0 < w := hw.1
      have hsub : Ioo (0 : ℝ) w ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hw.2.le
      have heq_t : ∫⁻ t in Ioo (0 : ℝ) 1,
          (if t < w then f w * ENNReal.ofReal (t ^ (a 0 - 1)) *
            ENNReal.ofReal ((w - t) ^ (A' - 1)) else 0) =
          f w * ∫⁻ t in Ioo (0 : ℝ) w,
            ENNReal.ofReal (t ^ (a 0 - 1) * (w - t) ^ (A' - 1)) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_const_mul _ (Measurable.indicator (by fun_prop) measurableSet_Ioo)]
        congr 1; ext t
        by_cases ht0 : t ∈ Ioo (0 : ℝ) w
        · have ht1 : t ∈ Ioo (0 : ℝ) 1 := hsub ht0
          simp [ht0, ht1, ht0.2, ENNReal.ofReal_mul (Real.rpow_nonneg ht0.1.le _), mul_assoc]
        · by_cases ht1 : t ∈ Ioo (0 : ℝ) 1
          · have hnot : ¬ (t < w) := fun h ↦ ht0 ⟨ht1.1, h⟩
            simp [ht0, ht1, hnot]
          · simp [ht0, ht1]
      have hsub_t : ∫⁻ t in Ioo (0 : ℝ) w,
          ENNReal.ofReal (t ^ (a 0 - 1) * (w - t) ^ (A' - 1)) =
          ENNReal.ofReal (w ^ (a 0 + A' - 1)) *
            ENNReal.ofReal (Real.Gamma (a 0) * Real.Gamma A' / Real.Gamma (a 0 + A')) := by
        let G_w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (a 0 - 1) * (w - r) ^ (A' - 1))
        have hchg := TauCeti.setLIntegral_comp_mul_add_uIoc G_w hw0.ne' 0 0 1
        rw [mul_zero, add_zero, mul_one, add_zero, uIoc_of_le zero_le_one,
          uIoc_of_le hw0.le, ← setLIntegral_congr Ioo_ae_eq_Ioc,
          ← setLIntegral_congr Ioo_ae_eq_Ioc, abs_of_pos (inv_pos.mpr hw0)] at hchg
        simp only [add_zero] at hchg
        have hmul_w : ENNReal.ofReal w * ∫⁻ s in Ioo (0 : ℝ) 1, G_w (w * s) =
            ∫⁻ t in Ioo (0 : ℝ) w, G_w t := by
          rw [hchg, ← mul_assoc, ← ENNReal.ofReal_mul hw0.le, mul_inv_cancel₀ hw0.ne',
            ENNReal.ofReal_one, one_mul]
        rw [← hmul_w, ← Real.lintegral_beta_eq_gamma_div (ha 0) hA'_pos]
        have hpow_fac : (fun s : ℝ ↦ G_w (w * s)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            fun s : ℝ ↦ ENNReal.ofReal (w ^ (a 0 + A' - 2)) *
              ENNReal.ofReal (s ^ (a 0 - 1) * (1 - s) ^ (A' - 1)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsub_s : w - w * s = w * (1 - s) := by ring
          have hs1 : 0 ≤ 1 - s := (sub_pos.mpr hs.2).le
          dsimp [G_w]
          rw [hsub_s, Real.mul_rpow hw0.le hs.1.le, Real.mul_rpow hw0.le hs1,
            show w ^ (a 0 - 1) * s ^ (a 0 - 1) * (w ^ (A' - 1) * (1 - s) ^ (A' - 1)) =
              (w ^ (a 0 - 1) * w ^ (A' - 1)) * (s ^ (a 0 - 1) * (1 - s) ^ (A' - 1)) by ring,
            ← Real.rpow_add hw0, show a 0 - 1 + (A' - 1) = a 0 + A' - 2 by ring,
            ENNReal.ofReal_mul (Real.rpow_nonneg hw0.le _)]
        have hw_pow : w * w ^ (a 0 + A' - 2) = w ^ (a 0 + A' - 1) := by
          calc w * w ^ (a 0 + A' - 2)
              = w ^ (1 : ℝ) * w ^ (a 0 + A' - 2) := by rw [Real.rpow_one]
            _ = w ^ (1 + (a 0 + A' - 2)) := (Real.rpow_add hw0 _ _).symm
            _ = w ^ (a 0 + A' - 1) := by congr 1; ring
        rw [lintegral_congr_ae hpow_fac,
          lintegral_const_mul _ (by fun_prop), ← mul_assoc,
          ← ENNReal.ofReal_mul hw0.le, hw_pow]
      rw [heq_t, hsub_t]
      ring
    rw [lintegral_congr_ae hinner_w,
      lintegral_const_mul _ (by fun_prop), ← mul_assoc, ← ENNReal.ofReal_mul hC'_nn]
    have hsum_a : ∑ i : Fin (M + 1), a i = a 0 + A' := Fin.sum_univ_succ a
    congr 2
    · have hprod_a : ∏ i : Fin (M + 1), Real.Gamma (a i) =
          Real.Gamma (a 0) * ∏ j : Fin M, Real.Gamma (a' j) := by
        simp [Fin.prod_univ_succ, a']
      have hgam_A' : Real.Gamma A' ≠ 0 := (Real.Gamma_pos_of_pos hA'_pos).ne'
      rw [hsum_a, hprod_a]
      dsimp [C']
      field_simp [hgam_A']
    · ext t
      rw [hsum_a]

/-- **Prudnikov Entry (3.2.2.3)** (`paper2.tex:765-775`, `ℝ≥0∞` form):
for `n ≥ 1`, positive `a : Fin n → ℝ`, and measurable `f : ℝ → ℝ≥0∞`,
`∫⁻ x in S_n, f (∑ x_i) * ∏ ENNReal.ofReal (x_i^(a_i - 1)) =
  ENNReal.ofReal (∏ Γ(a_i) / Γ(∑ a_i)) * ∫⁻ t in Ioo 0 1, f t * ENNReal.ofReal (t^(∑ a_i - 1))`.
-/
theorem lintegral_fullSimplex_comp_sum_mul_prod_rpow {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in TauCeti.fullSimplex n,
        f (∑ i : Fin n, x i) * ∏ i : Fin n, ENNReal.ofReal (x i ^ (a i - 1)) =
      ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (a i)) / Real.Gamma (∑ i : Fin n, a i)) *
        ∫⁻ t in Ioo (0 : ℝ) 1, f t * ENNReal.ofReal (t ^ ((∑ i : Fin n, a i) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [lintegral_fullSimplex_eq_openCoordSimplex (m + 1) (by fun_prop)]
  exact lintegral_openCoordSimplex_comp_sum_mul_prod_rpow m a ha hf

private lemma fullSimplex_integrand_enorm_eq {n : ℕ} {a : Fin n → ℝ} (f : ℝ → ℝ) :
    ∀ x ∈ TauCeti.fullSimplex n,
      ‖f (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1)‖ₑ =
        ENNReal.ofReal |f (∑ i : Fin n, x i)| *
          ∏ i : Fin n, ENNReal.ofReal (x i ^ (a i - 1)) := by
  intro x hx
  have hx' := TauCeti.mem_fullSimplex_iff.mp hx
  have hprod_nn : 0 ≤ ∏ i : Fin n, x i ^ (a i - 1) :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx'.1 i) _
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hprod_nn,
    ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (hx'.1 i) _]

private lemma interval_integrand_enorm_eq {A : ℝ} (f : ℝ → ℝ) :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖f t * t ^ (A - 1)‖ₑ = ENNReal.ofReal |f t| * ENNReal.ofReal (t ^ (A - 1)) := by
  intro t ht
  have ht_nn : 0 ≤ t ^ (A - 1) := Real.rpow_nonneg ht.1.le _
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg ht_nn,
    ENNReal.ofReal_mul (abs_nonneg _)]

/-- Necessary and sufficient integrability criterion for Prudnikov Entry (3.2.2.3)
(`paper2.tex:699, 767-775`). -/
theorem integrableOn_fullSimplex_comp_sum_mul_prod_rpow_iff {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) {f : ℝ → ℝ} (hf : Measurable f) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        f (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1)) (TauCeti.fullSimplex n) ↔
      IntegrableOn (fun t : ℝ ↦ f t * t ^ ((∑ i : Fin n, a i) - 1)) (Ioo (0 : ℝ) 1) := by
  have hA_pos : 0 < ∑ i : Fin n, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hC_pos : 0 < (∏ i : Fin n, Real.Gamma (a i)) / Real.Gamma (∑ i : Fin n, a i) :=
    div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha i))
      (Real.Gamma_pos_of_pos hA_pos)
  have hlint := lintegral_fullSimplex_comp_sum_mul_prod_rpow ha
    (f := fun t : ℝ ↦ ENNReal.ofReal |f t|) (by fun_prop)
  have hlhs_eq : ∫⁻ x in TauCeti.fullSimplex n,
      ‖f (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1)‖ₑ =
      ∫⁻ x in TauCeti.fullSimplex n,
        ENNReal.ofReal |f (∑ i : Fin n, x i)| *
          ∏ i : Fin n, ENNReal.ofReal (x i ^ (a i - 1)) :=
    setLIntegral_congr_fun (TauCeti.isCompact_fullSimplex n).measurableSet
      (fullSimplex_integrand_enorm_eq f)
  have hrhs_eq : ∫⁻ t in Ioo (0 : ℝ) 1, ‖f t * t ^ ((∑ i : Fin n, a i) - 1)‖ₑ =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal |f t| * ENNReal.ofReal (t ^ ((∑ i : Fin n, a i) - 1)) :=
    setLIntegral_congr_fun measurableSet_Ioo (interval_integrand_enorm_eq f)
  have hmeas_lhs : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      f (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1))
      (volume.restrict (TauCeti.fullSimplex n)) :=
    (hf.comp (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, x i)).mul
      (Finset.measurable_prod _ fun i _ ↦
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
          x i ^ (a i - 1))) |>.aestronglyMeasurable
  have hmeas_rhs : AEStronglyMeasurable
      (fun t : ℝ ↦ f t * t ^ ((∑ i : Fin n, a i) - 1)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hf.mul (by fun_prop : Measurable fun t : ℝ ↦
      t ^ ((∑ i : Fin n, a i) - 1))).aestronglyMeasurable
  have hlhs_fin : HasFiniteIntegral (fun x : EuclideanSpace ℝ (Fin n) ↦
      f (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1))
      (volume.restrict (TauCeti.fullSimplex n)) ↔
      ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (a i)) / Real.Gamma (∑ i : Fin n, a i)) *
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal |f t| * ENNReal.ofReal (t ^ ((∑ i : Fin n, a i) - 1)) < ∞ := by
    rw [hasFiniteIntegral_iff_eNorm, hlhs_eq, hlint]
  have hrhs_fin : HasFiniteIntegral (fun t : ℝ ↦ f t * t ^ ((∑ i : Fin n, a i) - 1))
      (volume.restrict (Ioo (0 : ℝ) 1)) ↔
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal |f t| * ENNReal.ofReal (t ^ ((∑ i : Fin n, a i) - 1)) < ∞ := by
    rw [hasFiniteIntegral_iff_eNorm, hrhs_eq]
  have heq_lhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      f (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1)) (TauCeti.fullSimplex n) ↔
      HasFiniteIntegral (fun x : EuclideanSpace ℝ (Fin n) ↦
        f (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1))
        (volume.restrict (TauCeti.fullSimplex n)) :=
    ⟨fun h ↦ h.hasFiniteIntegral, fun h ↦ ⟨hmeas_lhs, h⟩⟩
  have heq_rhs : IntegrableOn (fun t : ℝ ↦ f t * t ^ ((∑ i : Fin n, a i) - 1)) (Ioo (0 : ℝ) 1) ↔
      HasFiniteIntegral (fun t : ℝ ↦ f t * t ^ ((∑ i : Fin n, a i) - 1))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨fun h ↦ h.hasFiniteIntegral, fun h ↦ ⟨hmeas_rhs, h⟩⟩
  rw [heq_lhs, heq_rhs, hlhs_fin, hrhs_fin]
  have hc0 : ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (a i)) / Real.Gamma (∑ i : Fin n, a i)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hC_pos
  have hc_top :
      ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (a i)) / Real.Gamma (∑ i : Fin n, a i)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  rw [ENNReal.mul_lt_top_iff]
  constructor
  · rintro (⟨_, h⟩ | h0 | h0)
    · exact h
    · exact absurd h0 hc0
    · rw [h0]; exact ENNReal.zero_lt_top
  · intro h
    exact Or.inl ⟨lt_top_iff_ne_top.mpr hc_top, h⟩

private lemma integral_fullSimplex_comp_sum_mul_prod_rpow_nonneg {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} (ha : ∀ i : Fin n, 0 < a i) {g : ℝ → ℝ} (hg : Measurable g)
    (hg_nn : ∀ t : ℝ, 0 ≤ g t)
    (hint : IntegrableOn (fun t : ℝ ↦ g t * t ^ ((∑ i : Fin n, a i) - 1)) (Ioo (0 : ℝ) 1)) :
    ∫ x in TauCeti.fullSimplex n,
        g (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1) =
      ((∏ i : Fin n, Real.Gamma (a i)) / Real.Gamma (∑ i : Fin n, a i)) *
        ∫ t in Ioo (0 : ℝ) 1, g t * t ^ ((∑ i : Fin n, a i) - 1) := by
  have hA_pos : 0 < ∑ i : Fin n, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hC_nn : 0 ≤ (∏ i : Fin n, Real.Gamma (a i)) / Real.Gamma (∑ i : Fin n, a i) :=
    div_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).le)
      (Real.Gamma_pos_of_pos hA_pos).le
  have hint_S : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      g (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1)) (TauCeti.fullSimplex n) :=
    (integrableOn_fullSimplex_comp_sum_mul_prod_rpow_iff ha hg).mpr hint
  have hlhs_nn : 0 ≤ᵐ[volume.restrict (TauCeti.fullSimplex n)]
      fun x : EuclideanSpace ℝ (Fin n) ↦
        g (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1) := by
    filter_upwards [ae_restrict_mem (TauCeti.isCompact_fullSimplex n).measurableSet] with x hx
    have hx' := TauCeti.mem_fullSimplex_iff.mp hx
    exact mul_nonneg (hg_nn _) (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx'.1 i) _)
  have hrhs_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ g t * t ^ ((∑ i : Fin n, a i) - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (hg_nn _) (Real.rpow_nonneg ht.1.le _)
  have hlhs_int_nn : 0 ≤ ∫ x in TauCeti.fullSimplex n,
      g (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1) :=
    setIntegral_nonneg (TauCeti.isCompact_fullSimplex n).measurableSet fun x hx ↦
      mul_nonneg (hg_nn _) (Finset.prod_nonneg fun i _ ↦
        Real.rpow_nonneg ((TauCeti.mem_fullSimplex_iff.mp hx).1 i) _)
  have hrhs_int_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, g t * t ^ ((∑ i : Fin n, a i) - 1) :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (hg_nn _) (Real.rpow_nonneg ht.1.le _)
  have hlint := lintegral_fullSimplex_comp_sum_mul_prod_rpow ha
    (f := fun t : ℝ ↦ ENNReal.ofReal (g t)) (by fun_prop)
  have hlhs_ofReal : ENNReal.ofReal (∫ x in TauCeti.fullSimplex n,
      g (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1)) =
      ∫⁻ x in TauCeti.fullSimplex n,
        ENNReal.ofReal (g (∑ i : Fin n, x i)) *
          ∏ i : Fin n, ENNReal.ofReal (x i ^ (a i - 1)) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_S hlhs_nn]
    refine setLIntegral_congr_fun (TauCeti.isCompact_fullSimplex n).measurableSet fun x hx ↦ ?_
    have hx' := TauCeti.mem_fullSimplex_iff.mp hx
    rw [ENNReal.ofReal_mul (hg_nn _),
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (hx'.1 i) _]
  have hrhs_ofReal : ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1,
      g t * t ^ ((∑ i : Fin n, a i) - 1)) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (g t) * ENNReal.ofReal (t ^ ((∑ i : Fin n, a i) - 1)) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hrhs_nn]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [ENNReal.ofReal_mul (hg_nn _)]
  rw [← hlhs_ofReal, ← hrhs_ofReal, ← ENNReal.ofReal_mul hC_nn] at hlint
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_int_nn (mul_nonneg hC_nn hrhs_int_nn)).mp hlint

/-- **Prudnikov Entry (3.2.2.3)** in `n` variables (`paper2.tex:765-775`):
for `n ≥ 1`, positive `a : Fin n → ℝ`, and measurable `f : ℝ → ℝ` such that
`t ↦ f t * t ^ (∑ a_i - 1)` is integrable on `(0, 1)`,
`∫_{S_n} f (∑ x_i) ∏ x_i^{a_i - 1} dx = (∏ Γ(a_i) / Γ(∑ a_i)) * ∫_0^1 f t * t^{∑ a_i - 1} dt`.
-/
theorem integral_fullSimplex_comp_sum_mul_prod_rpow {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) {f : ℝ → ℝ} (hf : Measurable f)
    (hint : IntegrableOn (fun t : ℝ ↦ f t * t ^ ((∑ i : Fin n, a i) - 1)) (Ioo (0 : ℝ) 1)) :
    ∫ x in TauCeti.fullSimplex n,
        f (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1) =
      ((∏ i : Fin n, Real.Gamma (a i)) / Real.Gamma (∑ i : Fin n, a i)) *
        ∫ t in Ioo (0 : ℝ) 1, f t * t ^ ((∑ i : Fin n, a i) - 1) := by
  let fpos : ℝ → ℝ := fun t ↦ max (f t) 0
  let fneg : ℝ → ℝ := fun t ↦ max (-f t) 0
  have hf_eq : ∀ t : ℝ, f t = fpos t - fneg t := fun t ↦ by
    dsimp [fpos, fneg]; rcases le_total 0 (f t) with h | h <;> simp [h]
  have hpos_int : IntegrableOn
      (fun t : ℝ ↦ fpos t * t ^ ((∑ i : Fin n, a i) - 1)) (Ioo (0 : ℝ) 1) := by
    refine hint.norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_nn : 0 ≤ t ^ ((∑ i : Fin n, a i) - 1) := Real.rpow_nonneg ht.1.le _
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nn]
    dsimp [fpos]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) ht_nn
  have hneg_int : IntegrableOn
      (fun t : ℝ ↦ fneg t * t ^ ((∑ i : Fin n, a i) - 1)) (Ioo (0 : ℝ) 1) := by
    refine hint.norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_nn : 0 ≤ t ^ ((∑ i : Fin n, a i) - 1) := Real.rpow_nonneg ht.1.le _
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nn]
    dsimp [fneg]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right
      (max_le ((le_abs_self (-f t)).trans (abs_neg (f t)).le) (abs_nonneg _)) ht_nn
  have hpos_S : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      fpos (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1)) (TauCeti.fullSimplex n) :=
    (integrableOn_fullSimplex_comp_sum_mul_prod_rpow_iff ha (by fun_prop)).mpr hpos_int
  have hneg_S : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      fneg (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1)) (TauCeti.fullSimplex n) :=
    (integrableOn_fullSimplex_comp_sum_mul_prod_rpow_iff ha (by fun_prop)).mpr hneg_int
  have hlhs_sub : (fun x : EuclideanSpace ℝ (Fin n) ↦
      f (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1)) =
      fun x ↦ fpos (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1) -
        fneg (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1) := by
    ext x; rw [hf_eq]; ring
  have hrhs_sub : (fun t : ℝ ↦ f t * t ^ ((∑ i : Fin n, a i) - 1)) =
      fun t ↦ fpos t * t ^ ((∑ i : Fin n, a i) - 1) -
        fneg t * t ^ ((∑ i : Fin n, a i) - 1) := by
    ext t; rw [hf_eq]; ring
  rw [hlhs_sub, integral_sub hpos_S hneg_S, hrhs_sub, integral_sub hpos_int hneg_int,
    integral_fullSimplex_comp_sum_mul_prod_rpow_nonneg ha (by fun_prop)
      (fun _ ↦ le_max_right _ _) hpos_int,
    integral_fullSimplex_comp_sum_mul_prod_rpow_nonneg ha (by fun_prop)
      (fun _ ↦ le_max_right _ _) hneg_int]
  ring

private lemma ae_pos_on_fullSimplex (n : ℕ) [NeZero n] :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂(volume.restrict (TauCeti.fullSimplex n)),
      ∀ i : Fin n, 0 < x i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  have hnull : ∀ i : Fin (m + 1), volume ({x : EuclideanSpace ℝ (Fin (m + 1)) | x i = 0}) = 0 :=
    fun i ↦ by
      have hpre : (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm ⁻¹'
          {y : Fin (m + 1) → ℝ | y i = 0} =
          {x : EuclideanSpace ℝ (Fin (m + 1)) | x i = 0} := by
        ext x; simp [MeasurableEquiv.toLp_symm_apply]
      have hmeas : MeasurableSet ({y : Fin (m + 1) → ℝ | y i = 0}) :=
        measurableSet_eq_fun (continuous_apply i).measurable measurable_const
      rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet, volume_coordHyperplane_eq_zero]
  have hae_ne : ∀ i : Fin (m + 1), ∀ᵐ x : EuclideanSpace ℝ (Fin (m + 1)) ∂volume, x i ≠ 0 :=
    fun i ↦ by rw [ae_iff]; simpa using hnull i
  filter_upwards [ae_restrict_mem (TauCeti.isCompact_fullSimplex (m + 1)).measurableSet,
    ae_restrict_of_ae (ae_all_iff.mpr hae_ne)] with x hx hne i
  exact lt_of_le_of_ne ((TauCeti.mem_fullSimplex_iff.mp hx).1 i) (hne i).symm

/-- Gamma-normalized `n`-variate Prudnikov Entry (3.2.2.3) (`paper2.tex:767-775`):
`∫_{S_n} f (∑ x_i) ∏ ((x_i^{a_i} / x_i) / Γ(a_i)) dx =
  ∫_0^1 f t * ((t^{∑ a_i} / t) / Γ(∑ a_i)) dt`. -/
theorem integral_fullSimplex_comp_sum_mul_prod_div_gamma {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) {f : ℝ → ℝ} (hf : Measurable f)
    (hint : IntegrableOn (fun t : ℝ ↦ f t * t ^ ((∑ i : Fin n, a i) - 1)) (Ioo (0 : ℝ) 1)) :
    ∫ x in TauCeti.fullSimplex n,
        f (∑ i : Fin n, x i) * ∏ i : Fin n, ((x i ^ a i / x i) / Real.Gamma (a i)) =
      ∫ t in Ioo (0 : ℝ) 1,
        f t * ((t ^ (∑ i : Fin n, a i) / t) / Real.Gamma (∑ i : Fin n, a i)) := by
  have hA_pos : 0 < ∑ i : Fin n, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hC_pos : 0 < Real.Gamma (∑ i : Fin n, a i) := Real.Gamma_pos_of_pos hA_pos
  have hlhs_ae : (fun x : EuclideanSpace ℝ (Fin n) ↦
      f (∑ i : Fin n, x i) * ∏ i : Fin n, ((x i ^ a i / x i) / Real.Gamma (a i))) =ᵐ[
      volume.restrict (TauCeti.fullSimplex n)]
      fun x : EuclideanSpace ℝ (Fin n) ↦
        (∏ i : Fin n, Real.Gamma (a i))⁻¹ *
          (f (∑ i : Fin n, x i) * ∏ i : Fin n, x i ^ (a i - 1)) := by
    filter_upwards [ae_pos_on_fullSimplex n] with x hpos
    have hprod : ∏ i : Fin n, ((x i ^ a i / x i) / Real.Gamma (a i)) =
        (∏ i : Fin n, Real.Gamma (a i))⁻¹ * ∏ i : Fin n, x i ^ (a i - 1) := by
      have hterm : ∀ i : Fin n, (x i ^ a i / x i) / Real.Gamma (a i) =
          (Real.Gamma (a i))⁻¹ * x i ^ (a i - 1) := fun i ↦ by
        calc (x i ^ a i / x i) / Real.Gamma (a i)
            = (x i ^ a i / x i ^ (1 : ℝ)) / Real.Gamma (a i) := by rw [Real.rpow_one]
          _ = (Real.Gamma (a i))⁻¹ * x i ^ (a i - 1) := by
            rw [← Real.rpow_sub (hpos i), div_eq_mul_inv, mul_comm]
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [hprod]; ring
  have hrhs_ae :
      (fun t : ℝ ↦ f t * ((t ^ (∑ i : Fin n, a i) / t) / Real.Gamma (∑ i : Fin n, a i))) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ (Real.Gamma (∑ i : Fin n, a i))⁻¹ * (f t * t ^ ((∑ i : Fin n, a i) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    calc f t * ((t ^ (∑ i : Fin n, a i) / t) / Real.Gamma (∑ i : Fin n, a i))
        = f t * ((t ^ (∑ i : Fin n, a i) / t ^ (1 : ℝ)) / Real.Gamma (∑ i : Fin n, a i)) := by
          rw [Real.rpow_one]
      _ = (Real.Gamma (∑ i : Fin n, a i))⁻¹ * (f t * t ^ ((∑ i : Fin n, a i) - 1)) := by
          rw [← Real.rpow_sub ht.1, div_eq_mul_inv]; ring
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae, integral_const_mul,
    integral_const_mul, integral_fullSimplex_comp_sum_mul_prod_rpow ha hf hint]
  have hgam_prod : ∏ i : Fin n, Real.Gamma (a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).ne'
  field_simp [hgam_prod, hC_pos.ne']

end SimplexReductionPrudnikov

end Papers.arxiv_2505_22896
