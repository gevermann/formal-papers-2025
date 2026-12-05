/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Melbourne, Michael Roysdon, Colin
   Tang, Tomasz Tkocz, "From simplex slicing to sharp reverse Hölder inequalities",
   arXiv:2505.00944v2, https://arxiv.org/abs/2505.00944v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.TwoSidedExponential.HalfLine
public import Papers.arxiv_2505_00944.LogConcaveMoments
import PaperLib.InformationTheory.Renyi.LogConcave
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Parameter Matching and Reflection Identities (`\eqref{eq:constraints}`)

This module formalizes the unique parameter matching (`\eqref{eq:constraints}`) of centered
log-concave distributions against the two-sided exponential family `X_{a,b} = a(E - 1) - b(E' - 1)`
from Melbourne–Roysdon–Tang–Tkocz (`arXiv:2505.00944`, Section 2.3), together with reflection and
half-line moment matching identities.

## Main declarations

- **Grünbaum half-line bounds & density positivity**: `grunbaum_bounds_of_isCentered`,
  `density_firstMoment_pos`, `twoSidedExpMeasure_pos_sum`.
- **Reflection & density identities**: `isCenteredDensity_comp_neg`,
  `isLogConcaveDensity_comp_neg`, `twoSidedExpPDFReal_neg_of_pos`, `twoSidedExpPDFReal_neg_ae`.
- **Parameter matching (`\eqref{eq:constraints}`, `lm:reduction`)**:
  `existsUnique_twoSidedExp_params_density`, `existsUnique_twoSidedExp_params`,
  `twoSidedExp_halfLine_integrals_eq`.

## Source correspondence

- `simplex-slicing.tex`, Section 2.3 (`\eqref{eq:def-Xab}`,
  `\eqref{eq:gab}`, first part of Lemma `\label{lm:reduction}`, `\eqref{eq:constraints}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2505_00944

private lemma measurable_abs_real_params : Measurable (abs : ℝ → ℝ) := by fun_prop

/-! ### Section 1: Reflection, Non-Degeneracy, and Half-Line Mass Identities -/

/-- Negation preserves `IsCenteredDensity` on `ℝ`. -/
theorem isCenteredDensity_comp_neg {f : ℝ → ℝ} (hcent : IsCenteredDensity f) :
    IsCenteredDensity (fun x ↦ f (-x)) := by
  have h := hcent.comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
  simpa [Function.comp_def] using h

/-- Negation preserves `IsLogConcaveDensity` on `ℝ`. -/
theorem isLogConcaveDensity_comp_neg {f : ℝ → ℝ} (hlc : IsLogConcaveDensity f) :
    IsLogConcaveDensity (fun x ↦ f (-x)) := by
  have h := hlc.comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
  simpa [Function.comp_def] using h

/-- Pointwise reflection symmetry `twoSidedExpPDFReal a b (-x) = twoSidedExpPDFReal b a x` when
both `a > 0` and `b > 0`. -/
theorem twoSidedExpPDFReal_neg_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    twoSidedExpPDFReal a b (-x) = twoSidedExpPDFReal b a x := by
  rcases lt_trichotomy x (-(b - a)) with hlt | rfl | hgt
  · have hx1 : -(a - b) ≤ -x := by linarith
    rw [twoSidedExpPDFReal_of_le ha hb.le hx1, twoSidedExpPDFReal_of_lt hb.le ha hlt]
    congr 1
    · ring
    · congr 1
      have ha0 : a ≠ 0 := ha.ne'
      field_simp
      ring
  · have hx1 : -(a - b) ≤ -(-(b - a)) := by linarith
    have hx2 : -(b - a) ≤ -(b - a) := le_rfl
    rw [twoSidedExpPDFReal_of_le ha hb.le hx1, twoSidedExpPDFReal_of_le hb ha.le hx2]
    congr 1
    · ring
    · congr 1
      have ha0 : a ≠ 0 := ha.ne'
      have hb0 : b ≠ 0 := hb.ne'
      field_simp
      ring
  · have hx1 : -x < -(a - b) := by linarith
    have hx2 : -(b - a) ≤ x := by linarith
    rw [twoSidedExpPDFReal_of_lt ha.le hb hx1, twoSidedExpPDFReal_of_le hb ha.le hx2]
    congr 1
    · ring
    · congr 1
      have hb0 : b ≠ 0 := hb.ne'
      field_simp
      ring

/-- Almost-everywhere reflection symmetry of `twoSidedExpPDFReal a b` for all `a, b : ℝ`. -/
theorem twoSidedExpPDFReal_neg_ae (a b : ℝ) :
    (fun x : ℝ ↦ twoSidedExpPDFReal a b (-x)) =ᵐ[volume] twoSidedExpPDFReal b a := by
  rcases lt_or_ge a 0 with ha | ha
  · refine ae_of_all volume fun x ↦ ?_
    dsimp only
    rw [twoSidedExpPDFReal_of_neg_left ha, twoSidedExpPDFReal_of_neg_right ha]
  rcases lt_or_ge b 0 with hb | hb
  · refine ae_of_all volume fun x ↦ ?_
    dsimp only
    rw [twoSidedExpPDFReal_of_neg_right hb, twoSidedExpPDFReal_of_neg_left hb]
  rcases ha.eq_or_lt with rfl | ha_pos <;> rcases hb.eq_or_lt with rfl | hb_pos
  · refine ae_of_all volume fun x ↦ ?_
    simp [twoSidedExpPDFReal_zero_zero]
  · have hne : ∀ᵐ x : ℝ ∂volume, x ≠ -b := compl_mem_ae_iff.mpr (measure_singleton (-b))
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [twoSidedExpPDFReal_zero_left_of_le hb_pos (by linarith),
        twoSidedExpPDFReal_zero_right_of_lt hb_pos hlt]
    · rw [twoSidedExpPDFReal_of_lt le_rfl hb_pos (by linarith),
        twoSidedExpPDFReal_of_le hb_pos le_rfl (by linarith)]
      congr 1
      · ring
      · congr 1
        have hb0 : b ≠ 0 := hb_pos.ne'
        field_simp
        ring
  · have hne : ∀ᵐ x : ℝ ∂volume, x ≠ a := compl_mem_ae_iff.mpr (measure_singleton a)
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [twoSidedExpPDFReal_of_le ha_pos le_rfl (by linarith),
        twoSidedExpPDFReal_of_lt le_rfl ha_pos (by linarith)]
      congr 1
      · ring
      · congr 1
        have ha0 : a ≠ 0 := ha_pos.ne'
        field_simp
        ring
    · rw [twoSidedExpPDFReal_zero_right_of_lt ha_pos (by linarith),
        twoSidedExpPDFReal_zero_left_of_le ha_pos hgt.le]
  · exact ae_of_all volume (twoSidedExpPDFReal_neg_of_pos ha_pos hb_pos)

private lemma twoSidedExpMeasure_singleton_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : twoSidedExpMeasure a b {0} = 0 := by
  rw [twoSidedExpMeasure_eq_withDensity ha hb hab,
    withDensity_apply _ (measurableSet_singleton (0 : ℝ))]
  simp

/-- If `a, b ≥ 0` match a positive first absolute moment `M > 0`, then `0 < a + b`. -/
theorem twoSidedExpMeasure_pos_sum {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : 0 < M) (hint : ∫ x, |x| ∂twoSidedExpMeasure a b = M) : 0 < a + b := by
  by_contra! hle
  have ha0 : a = 0 := by linarith
  have hb0 : b = 0 := by linarith
  subst ha0 hb0
  have hzero : ∫ x, |x| ∂twoSidedExpMeasure 0 0 = 0 := by
    have _ := isProbabilityMeasure_twoSidedExpMeasure 0 0
    have hae : ∀ᵐ x ∂twoSidedExpMeasure 0 0, x = 0 := by
      have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
      let μ := (expMeasure (1 : ℝ)).prod (expMeasure (1 : ℝ))
      have _ : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
      have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (expMeasure 1) μ :=
        ⟨measurable_fst.aemeasurable, by simp [μ]⟩
      have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (expMeasure 1) μ :=
        ⟨measurable_snd.aemeasurable, by simp [μ]⟩
      have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd μ :=
        (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).2
          ⟨aemeasurable_id, by simp [μ]⟩
      have hlaw := hindep.hasLaw_twoSidedExpMeasure hfst hsnd 0 0
      rw [← hlaw.map_eq]
      have hconst : (fun ω : ℝ × ℝ ↦ (0 : ℝ) * (ω.1 - 1) - (0 : ℝ) * (ω.2 - 1)) = fun _ ↦ 0 := by
        ext ω; ring
      rw [hconst, Measure.map_const, measure_univ, one_smul]
      simp
    exact integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx])
  linarith

/-- Total mass of `twoSidedExpMeasure a b` splits between `(-∞, 0)` and `(0, ∞)`. -/
theorem twoSidedExpMeasure_real_Iio_add_Ioi (a b : ℝ) {ha : 0 ≤ a} {hb : 0 ≤ b}
    {hab : 0 < a + b} :
    (twoSidedExpMeasure a b).real (Iio 0) + (twoSidedExpMeasure a b).real (Ioi 0) = 1 := by
  have _ : IsProbabilityMeasure (twoSidedExpMeasure a b) :=
    isProbabilityMeasure_twoSidedExpMeasure a b
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) := Ioi_disjoint_Iio_same.symm
  have hunion : Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  rw [← measureReal_union hdisj measurableSet_Ioi, hunion,
    measureReal_compl (measurableSet_singleton (0 : ℝ))]
  simp [measureReal_def, twoSidedExpMeasure_singleton_zero ha hb hab]

/-- Tail probability symmetry `(twoSidedExpMeasure a b).real (Ioi 0) =
(twoSidedExpMeasure b a).real (Iio 0)`. -/
theorem twoSidedExpMeasure_real_Ioi_swap (a b : ℝ) :
    (twoSidedExpMeasure a b).real (Ioi 0) = (twoSidedExpMeasure b a).real (Iio 0) := by
  rw [← map_neg_twoSidedExpMeasure b a]
  simp only [measureReal_def]
  rw [Measure.map_apply measurable_neg measurableSet_Ioi]
  congr 2
  ext x
  simp

/-- A probability density `f` integrates to `1` over `Iio 0 ∪ Ioi 0`. -/
theorem density_Iio_add_Ioi_eq_one {f : ℝ → ℝ} (hlc : IsLogConcaveDensity f) :
    (∫ x in Iio 0, f x) + (∫ x in Ioi 0, f x) = 1 := by
  have hint := hlc.isProbabilityDensity.integrable
  have hunion : Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  rw [← setIntegral_union Ioi_disjoint_Iio_same.symm measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    hunion, setIntegral_compl (measurableSet_singleton (0 : ℝ)) hint,
    integral_singleton, measureReal_def, measure_singleton, ENNReal.toReal_zero, zero_smul,
    sub_zero, hlc.isProbabilityDensity.integral_eq_one]

/-- Every centered log-concave density has strictly positive first absolute moment
`0 < ∫ x, |x| * f x`. -/
theorem density_firstMoment_pos {f : ℝ → ℝ} (hcent : IsCenteredDensity f)
    (hlc : IsLogConcaveDensity f) :
    0 < ∫ x, |x| * f x := by
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hμ_lc : IsLogConcaveMeasure μ := hlc.isLogConcaveMeasure_withDensity
  have hf_aem : AEMeasurable f volume := hlc.isProbabilityDensity.integrable.aemeasurable
  have hf_nn : ∀ x, 0 ≤ f x := hlc.isProbabilityDensity.nonneg
  have hmean_μ : ∫ x, x ∂μ = 0 := by
    rw [integral_withDensity_ofReal hf_aem (ae_of_all volume hf_nn)]
    simpa [smul_eq_mul, mul_comm, InformationTheory.densityFirstMoment_def] using
      hcent.densityFirstMoment_eq_zero
  have hpos := integral_abs_pos_of_isLogConcave aemeasurable_id
    (by simpa [μ] using hμ_lc) (by simpa [μ] using hmean_μ)
  rw [integral_withDensity_ofReal hf_aem (ae_of_all volume hf_nn)] at hpos
  exact lt_of_lt_of_eq hpos (integral_congr_ae (ae_of_all volume fun x ↦ by
    simp [smul_eq_mul, mul_comm]))

private lemma measureReal_Ioi_twoSidedExpMeasure_le_half_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) :
    (twoSidedExpMeasure a b).real (Ioi 0) ≤ 1 / 2 ↔ b ≤ a := by
  constructor
  · intro hle
    by_contra! hab_lt
    have hb_pos : 0 < b := lt_of_le_of_lt ha hab_lt
    have hba : (twoSidedExpMeasure b a).real (Ioi 0) =
        Real.exp (-1) * (Real.exp (a / b) / (1 + a / b)) :=
      measureReal_Ioi_twoSidedExpMeasure ha hab_lt.le hb_pos
    have hlt_half : (twoSidedExpMeasure b a).real (Ioi 0) < 1 / 2 := by
      rw [hba]
      have h1 : a / b ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ha hb_pos.le, (div_le_one hb_pos).mpr hab_lt.le⟩
      have hlt1 : a / b < 1 := (div_lt_one hb_pos).mpr hab_lt
      have hsm := strictMonoOn_exp_div_one_add h1 (right_mem_Icc.mpr zero_le_one) hlt1
      have hval1 : Real.exp (-1) * (Real.exp 1 / (1 + 1)) = 1 / 2 := by
        rw [← mul_div_assoc, ← Real.exp_add]
        simp [one_div]
        norm_num
      dsimp only at hsm
      linarith
    have hswap := twoSidedExpMeasure_real_Ioi_swap a b
    have hsum := twoSidedExpMeasure_real_Iio_add_Ioi b a (ha := hb) (hb := ha) (hab := by linarith)
    linarith
  · intro hba
    have ha_pos : 0 < a := by linarith
    rw [measureReal_Ioi_twoSidedExpMeasure hb hba ha_pos]
    exact (bijOn_exp_div_one_add.mapsTo ⟨div_nonneg hb ha_pos.le, (div_le_one ha_pos).mpr hba⟩).2

/-! ### Section 2: Grünbaum Bounds and Parameter Matching (`\eqref{eq:constraints}`) -/

/-- Grünbaum's theorem on `ℝ`: every centered log-concave density `f` satisfies
`exp (-1) ≤ ∫_{Ioi 0} f ≤ 1 - exp (-1)`. -/
theorem grunbaum_bounds_of_isCentered {f : ℝ → ℝ} (hcent : IsCenteredDensity f)
    (hlc : IsLogConcaveDensity f) :
    ∫ x in Ioi 0, f x ∈ Icc (Real.exp (-1)) (1 - Real.exp (-1)) := by
  have h1 : Real.exp (-1) ≤ ∫ x in Ioi 0, f x := by
    have h := grunbaum_centered_logConcave_lt hcent hlc (v := (1 : ℝ)) one_ne_zero
    have hset : {x : ℝ | 0 < ⟪(1 : ℝ), x⟫} = Ioi (0 : ℝ) := by ext x; simp
    rwa [hset] at h
  have h2 : Real.exp (-1) ≤ ∫ x in Iio 0, f x := by
    have h := grunbaum_centered_logConcave_lt hcent hlc (v := (-1 : ℝ))
      (neg_ne_zero.mpr one_ne_zero)
    have hset : {x : ℝ | 0 < ⟪(-1 : ℝ), x⟫} = Iio (0 : ℝ) := by ext x; simp
    rwa [hset] at h
  have hsum := density_Iio_add_Ioi_eq_one hlc
  exact ⟨h1, by linarith⟩

/-- Parameter matching on densities (`\eqref{eq:constraints}`, `lm:reduction`): for every centered
log-concave density `f : ℝ → ℝ`, there is a unique pair `(a, b) ∈ [0, ∞) × [0, ∞)` such that
`P(X_{a,b} > 0) = ∫_0^∞ f` and `E|X_{a,b}| = ∫ |x| f(x) dx`. -/
theorem existsUnique_twoSidedExp_params_density {f : ℝ → ℝ} (hcent : IsCenteredDensity f)
    (hlc : IsLogConcaveDensity f) :
    ∃! p : ℝ × ℝ, p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ∧
      (twoSidedExpMeasure p.1 p.2).real (Ioi 0) = (∫ x in Ioi 0, f x) ∧
      (∫ x, |x| ∂twoSidedExpMeasure p.1 p.2) = ∫ x, |x| * f x := by
  have hM_pos : 0 < ∫ x, |x| * f x := density_firstMoment_pos hcent hlc
  set α : ℝ := ∫ x in Ioi 0, f x
  set M : ℝ := ∫ x, |x| * f x
  have hα_bounds := grunbaum_bounds_of_isCentered hcent hlc
  have hexp_pos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  have hα_pos : 0 < α := lt_of_lt_of_le hexp_pos hα_bounds.1
  have h1α_pos : 0 < 1 - α := by linarith [hα_bounds.2]
  rcases le_or_gt α (1 / 2) with hhalf | hhalf
  · have hα_mem : α ∈ Icc (Real.exp (-1)) (1 / 2) := ⟨hα_bounds.1, hhalf⟩
    obtain ⟨u, hu, hu_eq⟩ := bijOn_exp_div_one_add.surjOn hα_mem
    dsimp only at hu_eq
    let a : ℝ := M / (2 * α)
    let b : ℝ := u * a
    have ha_pos : 0 < a := div_pos hM_pos (by linarith)
    have hb_nonneg : 0 ≤ b := mul_nonneg hu.1 ha_pos.le
    have hba : b ≤ a := mul_le_of_le_one_left ha_pos.le hu.2
    have hdiv : b / a = u := mul_div_cancel_right₀ u ha_pos.ne'
    have hIoi_eq : (twoSidedExpMeasure a b).real (Ioi 0) = α := by
      rw [measureReal_Ioi_twoSidedExpMeasure hb_nonneg hba ha_pos, hdiv, hu_eq]
    have habs_eq : ∫ x, |x| ∂twoSidedExpMeasure a b = M := by
      rw [integral_abs_twoSidedExpMeasure hb_nonneg hba ha_pos, hdiv, hu_eq]
      dsimp only [a]
      field_simp [hα_pos.ne']
    refine ⟨(a, b), ⟨⟨ha_pos.le, hb_nonneg⟩, hIoi_eq, habs_eq⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨⟨ha', hb'⟩, hIoi', habs'⟩
    have hab'_pos : 0 < a' + b' := twoSidedExpMeasure_pos_sum ha' hb' hM_pos habs'
    have hb'a' : b' ≤ a' :=
      (measureReal_Ioi_twoSidedExpMeasure_le_half_iff ha' hb' hab'_pos).mp (hIoi' ▸ hhalf)
    have ha'_pos : 0 < a' := by linarith
    have hdiv'_mem : b' / a' ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hb' ha'_pos.le, (div_le_one ha'_pos).mpr hb'a'⟩
    have hdiv'_eq : Real.exp (-1) * (Real.exp (b' / a') / (1 + b' / a')) = α := by
      rw [← measureReal_Ioi_twoSidedExpMeasure hb' hb'a' ha'_pos, hIoi']
    have hu'_eq : b' / a' = u :=
      bijOn_exp_div_one_add.injOn hdiv'_mem hu (hdiv'_eq.trans hu_eq.symm)
    have ha'_eq : a' = a := by
      have hm0 := integral_abs_twoSidedExpMeasure hb' hb'a' ha'_pos
      rw [habs', hu'_eq, hu_eq] at hm0
      dsimp only [a]
      exact (eq_div_iff (by linarith)).mpr (by linarith)
    have hb'_eq : b' = b := by
      have h1 : b' = (b' / a') * a' := (div_mul_cancel₀ b' ha'_pos.ne').symm
      rw [h1, hu'_eq, ha'_eq]
    ext <;> simp [ha'_eq, hb'_eq]
  · have h1α_mem : 1 - α ∈ Icc (Real.exp (-1)) (1 / 2) :=
      ⟨by linarith [hα_bounds.2], by linarith⟩
    obtain ⟨u, hu, hu_eq⟩ := bijOn_exp_div_one_add.surjOn h1α_mem
    dsimp only at hu_eq
    let b : ℝ := M / (2 * (1 - α))
    let a : ℝ := u * b
    have hb_pos : 0 < b := div_pos hM_pos (by linarith)
    have ha_nonneg : 0 ≤ a := mul_nonneg hu.1 hb_pos.le
    have hab : a ≤ b := mul_le_of_le_one_left hb_pos.le hu.2
    have hdiv : a / b = u := mul_div_cancel_right₀ u hb_pos.ne'
    have hba_Ioi : (twoSidedExpMeasure b a).real (Ioi 0) = 1 - α := by
      rw [measureReal_Ioi_twoSidedExpMeasure ha_nonneg hab hb_pos, hdiv, hu_eq]
    have hIoi_eq : (twoSidedExpMeasure a b).real (Ioi 0) = α := by
      have hswap := twoSidedExpMeasure_real_Ioi_swap a b
      have hsum := twoSidedExpMeasure_real_Iio_add_Ioi b a
        (ha := hb_pos.le) (hb := ha_nonneg) (hab := by linarith)
      linarith
    have habs_eq : ∫ x, |x| ∂twoSidedExpMeasure a b = M := by
      rw [← map_neg_twoSidedExpMeasure b a,
        integral_map measurable_neg.aemeasurable measurable_abs_real_params.aestronglyMeasurable]
      simp_rw [abs_neg]
      rw [integral_abs_twoSidedExpMeasure ha_nonneg hab hb_pos, hdiv, hu_eq]
      dsimp only [b]
      field_simp [h1α_pos.ne']
    refine ⟨(a, b), ⟨⟨ha_nonneg, hb_pos.le⟩, hIoi_eq, habs_eq⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨⟨ha', hb'⟩, hIoi', habs'⟩
    have hab'_pos : 0 < a' + b' := twoSidedExpMeasure_pos_sum ha' hb' hM_pos habs'
    have ha'b' : a' < b' := by
      by_contra! hba'
      have hle := (measureReal_Ioi_twoSidedExpMeasure_le_half_iff ha' hb' hab'_pos).mpr hba'
      linarith
    have hb'_pos : 0 < b' := lt_of_le_of_lt ha' ha'b'
    have hdiv'_mem : a' / b' ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha' hb'_pos.le, (div_le_one hb'_pos).mpr ha'b'.le⟩
    have hba'_Ioi : (twoSidedExpMeasure b' a').real (Ioi 0) = 1 - α := by
      have hswap := twoSidedExpMeasure_real_Ioi_swap a' b'
      have hsum := twoSidedExpMeasure_real_Iio_add_Ioi b' a'
        (ha := hb') (hb := ha') (hab := by linarith)
      linarith
    have hdiv'_eq : Real.exp (-1) * (Real.exp (a' / b') / (1 + a' / b')) = 1 - α := by
      rw [← measureReal_Ioi_twoSidedExpMeasure ha' ha'b'.le hb'_pos, hba'_Ioi]
    have hu'_eq : a' / b' = u :=
      bijOn_exp_div_one_add.injOn hdiv'_mem hu (hdiv'_eq.trans hu_eq.symm)
    have hb'_eq : b' = b := by
      have hm0 : ∫ x, |x| ∂twoSidedExpMeasure b' a' = M := by
        rw [← map_neg_twoSidedExpMeasure a' b',
          integral_map measurable_neg.aemeasurable measurable_abs_real_params.aestronglyMeasurable]
        simpa [abs_neg] using habs'
      rw [integral_abs_twoSidedExpMeasure ha' ha'b'.le hb'_pos, hu'_eq, hu_eq] at hm0
      dsimp only [b]
      exact (eq_div_iff (by linarith)).mpr (by linarith)
    have ha'_eq : a' = a := by
      have h1 : a' = (a' / b') * b' := (div_mul_cancel₀ a' hb'_pos.ne').symm
      rw [h1, hu'_eq, hb'_eq]
    ext <;> simp [ha'_eq, hb'_eq]

/-- Parameter matching for centered log-concave random variables (`\eqref{eq:constraints}`,
`lm:reduction`): for any centered log-concave random variable `X`, there exist unique `a, b ≥ 0`
such that `P(X_{a,b} > 0) = P(X > 0)` and `E|X_{a,b}| = E|X|`. -/
theorem existsUnique_twoSidedExp_params {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0) :
    ∃! p : ℝ × ℝ, p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ∧
      (twoSidedExpMeasure p.1 p.2).real (Ioi 0) = (P.map X).real (Ioi 0) ∧
      (∫ x, |x| ∂twoSidedExpMeasure p.1 p.2) = ∫ ω, |X ω| ∂P := by
  obtain ⟨f, hf_cent, hf_lc, _, hmap⟩ := exists_openSupportDensity_of_isLogConcave hXm hX hmean
  have hf_aem : AEMeasurable f volume := hf_lc.isProbabilityDensity.integrable.aemeasurable
  have hf_nn : ∀ x, 0 ≤ f x := hf_lc.isProbabilityDensity.nonneg
  have hIoi : (P.map X).real (Ioi 0) = ∫ x in Ioi 0, f x := by
    rw [hmap, measureReal_def, withDensity_apply _ measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hf_lc.isProbabilityDensity.integrable.integrableOn
        (ae_of_all _ hf_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nn x)]
  have habs : ∫ ω, |X ω| ∂P = ∫ x, |x| * f x := by
    rw [← integral_map hXm measurable_abs_real_params.aestronglyMeasurable, hmap,
      integral_withDensity_ofReal hf_aem (ae_of_all volume hf_nn)]
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  simpa [hIoi, habs] using existsUnique_twoSidedExp_params_density hf_cent hf_lc

/-- Matching tail probabilities and first absolute moments forces equality of zeroth and first
moments on both half-lines `(0, ∞)` and `(-∞, 0)`. -/
theorem twoSidedExp_halfLine_integrals_eq {f : ℝ → ℝ} {a b : ℝ}
    (hcent : IsCenteredDensity f) (hlc : IsLogConcaveDensity f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hIoi : (twoSidedExpMeasure a b).real (Ioi 0) = ∫ x in Ioi 0, f x)
    (habs : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ x, |x| * f x) :
    (∫ x in Ioi 0, twoSidedExpPDFReal a b x = ∫ x in Ioi 0, f x) ∧
    (∫ x in Ioi 0, x * twoSidedExpPDFReal a b x = ∫ x in Ioi 0, x * f x) ∧
    (∫ x in Iio 0, twoSidedExpPDFReal a b x = ∫ x in Iio 0, f x) ∧
    (∫ x in Iio 0, x * twoSidedExpPDFReal a b x = ∫ x in Iio 0, x * f x) := by
  have hM_pos : 0 < ∫ x, |x| * f x := density_firstMoment_pos hcent hlc
  have hab_pos : 0 < a + b := twoSidedExpMeasure_pos_sum ha hb hM_pos habs
  let g := twoSidedExpPDFReal a b
  have hg_cent := isCenteredDensity_twoSidedExpPDFReal ha hb hab_pos
  have hg_lc := isLogConcaveDensity_twoSidedExpPDFReal ha hb hab_pos
  have hg_aem : AEMeasurable g volume := hg_lc.isProbabilityDensity.integrable.aemeasurable
  have hg_nn : ∀ x, 0 ≤ g x := hg_lc.isProbabilityDensity.nonneg
  have hg_meas : twoSidedExpMeasure a b = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    twoSidedExpMeasure_eq_withDensity ha hb hab_pos
  have h0_pos : ∫ x in Ioi 0, g x = ∫ x in Ioi 0, f x := by
    rw [← hIoi, hg_meas, measureReal_def, withDensity_apply _ measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hg_lc.isProbabilityDensity.integrable.integrableOn
        (ae_of_all _ hg_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hg_nn x)]
  have h0_neg : ∫ x in Iio 0, g x = ∫ x in Iio 0, f x := by
    have hg_sum := density_Iio_add_Ioi_eq_one hg_lc
    have hf_sum := density_Iio_add_Ioi_eq_one hlc
    linarith
  have hg_x_int : Integrable (fun x : ℝ ↦ x * g x) volume :=
    hg_cent.integrable_smul.congr (ae_of_all volume fun x ↦ by simp [g, smul_eq_mul, mul_comm])
  have hf_x_int : Integrable (fun x : ℝ ↦ x * f x) volume :=
    hcent.integrable_smul.congr (ae_of_all volume fun x ↦ by simp [smul_eq_mul, mul_comm])
  have hg_x_zero : ∫ x, x * g x = 0 := by
    simpa [g, smul_eq_mul, mul_comm, InformationTheory.densityFirstMoment_def] using
      hg_cent.densityFirstMoment_eq_zero
  have hf_x_zero : ∫ x, x * f x = 0 := by
    simpa [smul_eq_mul, mul_comm, InformationTheory.densityFirstMoment_def] using
      hcent.densityFirstMoment_eq_zero
  have hunion : Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  have hg_split : (∫ x in Iio 0, x * g x) + (∫ x in Ioi 0, x * g x) = 0 := by
    rw [← setIntegral_union Ioi_disjoint_Iio_same.symm measurableSet_Ioi
        hg_x_int.integrableOn hg_x_int.integrableOn,
      hunion, setIntegral_compl (measurableSet_singleton (0 : ℝ)) hg_x_int,
      integral_singleton, measureReal_def, measure_singleton, ENNReal.toReal_zero, zero_smul,
      sub_zero, hg_x_zero]
  have hf_split : (∫ x in Iio 0, x * f x) + (∫ x in Ioi 0, x * f x) = 0 := by
    rw [← setIntegral_union Ioi_disjoint_Iio_same.symm measurableSet_Ioi
        hf_x_int.integrableOn hf_x_int.integrableOn,
      hunion, setIntegral_compl (measurableSet_singleton (0 : ℝ)) hf_x_int,
      integral_singleton, measureReal_def, measure_singleton, ENNReal.toReal_zero, zero_smul,
      sub_zero, hf_x_zero]
  have hg_abs_eq : ∫ x, |x| ∂twoSidedExpMeasure a b = 2 * ∫ x in Ioi 0, x * g x := by
    rw [hg_meas, integral_withDensity_ofReal hg_aem (ae_of_all volume hg_nn)]
    have hrew : (fun x : ℝ ↦ g x • |x|) = fun x : ℝ ↦ |x| * g x := by
      ext x; simp [smul_eq_mul, mul_comm]
    have hrew_abs : ∀ x : ℝ, |x| * g x = |x * g x| := fun x ↦ by
      rw [abs_mul, abs_of_nonneg (hg_nn x)]
    have huniv_int : Integrable (fun x : ℝ ↦ |x| * g x) volume :=
      hg_x_int.abs.congr (ae_of_all volume fun x ↦ (hrew_abs x).symm)
    have hsum : (∫ x in Iio 0, |x| * g x) + (∫ x in Ioi 0, |x| * g x) =
        ∫ x, |x| * g x := by
      rw [← setIntegral_union Ioi_disjoint_Iio_same.symm measurableSet_Ioi
          huniv_int.integrableOn huniv_int.integrableOn,
        hunion, setIntegral_compl (measurableSet_singleton (0 : ℝ)) huniv_int,
        integral_singleton, measureReal_def, measure_singleton, ENNReal.toReal_zero, zero_smul,
        sub_zero]
    have hL : ∫ x in Iio 0, |x| * g x = - ∫ x in Iio 0, x * g x := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
        rw [abs_of_neg (mem_Iio.mp hx)]; ring
    have hR : ∫ x in Ioi 0, |x| * g x = ∫ x in Ioi 0, x * g x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [abs_of_pos (mem_Ioi.mp hx)]
    rw [hrew]
    linarith
  have hf_abs_eq : ∫ x, |x| * f x = 2 * ∫ x in Ioi 0, x * f x := by
    have hrew_abs : ∀ x : ℝ, |x| * f x = |x * f x| := fun x ↦ by
      rw [abs_mul, abs_of_nonneg (hlc.isProbabilityDensity.nonneg x)]
    have huniv_int : Integrable (fun x : ℝ ↦ |x| * f x) volume :=
      hf_x_int.abs.congr (ae_of_all volume fun x ↦ (hrew_abs x).symm)
    have hsum : (∫ x in Iio 0, |x| * f x) + (∫ x in Ioi 0, |x| * f x) =
        ∫ x, |x| * f x := by
      rw [← setIntegral_union Ioi_disjoint_Iio_same.symm measurableSet_Ioi
          huniv_int.integrableOn huniv_int.integrableOn,
        hunion, setIntegral_compl (measurableSet_singleton (0 : ℝ)) huniv_int,
        integral_singleton, measureReal_def, measure_singleton, ENNReal.toReal_zero, zero_smul,
        sub_zero]
    have hL : ∫ x in Iio 0, |x| * f x = - ∫ x in Iio 0, x * f x := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
        rw [abs_of_neg (mem_Iio.mp hx)]; ring
    have hR : ∫ x in Ioi 0, |x| * f x = ∫ x in Ioi 0, x * f x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [abs_of_pos (mem_Ioi.mp hx)]
    linarith
  have h1_pos : ∫ x in Ioi 0, x * g x = ∫ x in Ioi 0, x * f x := by linarith
  have h1_neg : ∫ x in Iio 0, x * g x = ∫ x in Iio 0, x * f x := by linarith
  exact ⟨h0_pos, h1_pos, h0_neg, h1_neg⟩

end Papers.arxiv_2505_00944
