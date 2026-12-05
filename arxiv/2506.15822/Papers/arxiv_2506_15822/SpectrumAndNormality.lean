module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Osmar R. Severiano, "Dynamics
   for affine composition operators on weighted Bergman space of a half plane",
   arXiv:2506.15822, https://arxiv.org/abs/2506.15822v1, DOI:
   https://doi.org/10.1007/s00574-025-00491-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15822.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spectral Theory and Normality of Affine Composition Operators

This module formalizes the spectral descriptions, invertibility, hyperbolicity, normality, and
unitarity of affine composition operators `C_{a w + b}` on `HalfPlaneWeightedBergmanSpace α`
(`α > -1`, `a > 0`, `b.re ≥ 0`) from Artur Blois and Osmar R. Severiano, *Dynamics for affine
composition operators on weighted Bergman space of a half plane* (`arXiv:2506.15822v1`):

* Theorem 2.1 (`\label{spectrum parabolic}`, `main.tex:186-191`): parabolic spectrum (`a = 1`) for
  `b ∈ i ℝ \ {0}` (`spectrum_parabolic_imag`), repaired spectrum for `b.re > 0`
  (`spectrum_parabolic_pos_re`), and counterexample to the literal formula in `main.tex:189`
  (`not_spectrum_parabolic_literal_ii`).
* Theorem 2.2 (`\label{spectrum hyperbolic}`, `main.tex:193-198`): hyperbolic spectrum (`a ≠ 1`)
  for `b.re = 0` (`spectrum_hyperbolic_imag`) and `b.re > 0` (`spectrum_hyperbolic_pos_re`).
* Invertibility (`isUnit_affineCompOp_iff`, `main.tex:184`) and hyperbolicity
  (`isHyperbolicOperator_affineCompOp_iff`) characterizations.
* Proposition 3.7 (`\label{normal}`, `main.tex:351-370`): normality (`isNormal_affineCompOp_iff`,
  `isStarNormal_affineCompOp_iff`) and unitarity for `a = 1, b.re = 0`
  (`isUnitary_affineCompOp_of_eq_one_re_zero`).
-/

namespace Papers.arxiv_2506_15822

open scoped ComplexConjugate InnerProductSpace ENNReal
open Complex MeasureTheory Filter Set

noncomputable section

public section

/-! ### Section 1: Spectral Invariance, Approximate Eigenvalues, and Measure Helpers -/

section SpectralHelpers

private lemma isUnit_conj_of_intertwine {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (S : Y →L[ℂ] Y)
    (h : ∀ x : X, e (T x) = S (e x)) (μ : ℂ)
    (hu : IsUnit (algebraMap ℂ (X →L[ℂ] X) μ - T)) :
    IsUnit (algebraMap ℂ (Y →L[ℂ] Y) μ - S) := by
  obtain ⟨u, hu⟩ := hu
  let v : Y →L[ℂ] Y := (e.toContinuousLinearMap.comp (u : X →L[ℂ] X)).comp
    e.symm.toContinuousLinearMap
  let w : Y →L[ℂ] Y := (e.toContinuousLinearMap.comp (↑u⁻¹ : X →L[ℂ] X)).comp
    e.symm.toContinuousLinearMap
  have hvw : v * w = 1 := by
    apply ContinuousLinearMap.ext; intro y
    change e ((u : X →L[ℂ] X) (e.symm (e ((↑u⁻¹ : X →L[ℂ] X) (e.symm y))))) = y
    rw [e.symm_apply_apply]
    have h1 : ((u : X →L[ℂ] X) * (↑u⁻¹ : X →L[ℂ] X)) (e.symm y) = e.symm y := by
      simp [Units.mul_inv]
    change e (((u : X →L[ℂ] X) * (↑u⁻¹ : X →L[ℂ] X)) (e.symm y)) = y
    rw [h1, e.apply_symm_apply]
  have hwv : w * v = 1 := by
    apply ContinuousLinearMap.ext; intro y
    change e ((↑u⁻¹ : X →L[ℂ] X) (e.symm (e ((u : X →L[ℂ] X) (e.symm y))))) = y
    rw [e.symm_apply_apply]
    have h1 : ((↑u⁻¹ : X →L[ℂ] X) * (u : X →L[ℂ] X)) (e.symm y) = e.symm y := by
      simp [Units.inv_mul]
    change e (((↑u⁻¹ : X →L[ℂ] X) * (u : X →L[ℂ] X)) (e.symm y)) = y
    rw [h1, e.apply_symm_apply]
  refine ⟨⟨v, w, hvw, hwv⟩, ?_⟩
  apply ContinuousLinearMap.ext; intro y
  change e ((u : X →L[ℂ] X) (e.symm y)) = (algebraMap ℂ (Y →L[ℂ] Y) μ - S) y
  rw [hu]
  simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, map_sub,
    map_smul, e.apply_symm_apply, h]

private lemma spectrum_eq_of_conj {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (S : Y →L[ℂ] Y)
    (h : ∀ x : X, e (T x) = S (e x)) :
    spectrum ℂ T = spectrum ℂ S := by
  have hsymm : ∀ y : Y, e.symm (S y) = T (e.symm y) := fun y ↦ by
    apply e.injective
    rw [e.apply_symm_apply, h, e.apply_symm_apply]
  ext μ
  simp only [spectrum.mem_iff, not_iff_not]
  exact ⟨isUnit_conj_of_intertwine e T S h μ, isUnit_conj_of_intertwine e.symm S T hsymm μ⟩

private lemma spectrum_affineCompOp_eq_laplace {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) :
    spectrum ℂ (affineCompOp hα ha hb) = spectrum ℂ (laplaceAffineOp hα ha hb) :=
  (spectrum_eq_of_conj
    (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).toContinuousLinearEquiv
    (laplaceAffineOp hα ha hb) (affineCompOp hα ha hb)
    (fun F ↦ (affineCompOp_laplaceEquiv hα ha hb F).symm)).symm

private lemma spectrum_affineCompOp_eq_realLine {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) :
    spectrum ℂ (affineCompOp hα ha hb) = spectrum ℂ (realLineAffineOp hα ha hb) := by
  rw [spectrum_affineCompOp_eq_laplace]
  exact (spectrum_eq_of_conj (Complex.bergmanLogEquiv hα).toContinuousLinearEquiv
    (realLineAffineOp hα ha hb) (laplaceAffineOp hα ha hb)
    (fun g ↦ realLineAffineOp_conj_bergmanLogEquiv hα ha hb g)).symm

private lemma mem_spectrum_of_approx_eigenvector {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (T : X →L[ℂ] X) (μ : ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ x : X, x ≠ 0 ∧ ‖T x - μ • x‖ ≤ ε * ‖x‖) :
    μ ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  set B : X →L[ℂ] X := (↑u⁻¹ : X →L[ℂ] X)
  obtain ⟨x, hx0, hbound⟩ := h (1 / (2 * (‖B‖ + 1))) (by positivity)
  have hleft : B ((algebraMap ℂ (X →L[ℂ] X) μ - T) x) = x := by
    rw [← hu]
    change ((↑u⁻¹ : X →L[ℂ] X) * (u : X →L[ℂ] X)) x = x
    simp [Units.inv_mul]
  have hnorm_eq : ‖(algebraMap ℂ (X →L[ℂ] X) μ - T) x‖ = ‖T x - μ • x‖ := by
    rw [← norm_neg]
    congr 1
    simp [Algebra.algebraMap_eq_smul_one]
  have hx_le : ‖x‖ ≤ ‖B‖ * ‖T x - μ • x‖ := by
    calc ‖x‖ = ‖B ((algebraMap ℂ (X →L[ℂ] X) μ - T) x)‖ := by rw [hleft]
      _ ≤ ‖B‖ * ‖(algebraMap ℂ (X →L[ℂ] X) μ - T) x‖ := B.le_opNorm _
      _ = ‖B‖ * ‖T x - μ • x‖ := by rw [hnorm_eq]
  have hstrict : ‖B‖ * (1 / (2 * (‖B‖ + 1))) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [norm_nonneg B]
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hle : ‖x‖ ≤ ‖B‖ * (1 / (2 * (‖B‖ + 1))) * ‖x‖ := by
    calc ‖x‖ ≤ ‖B‖ * ‖T x - μ • x‖ := hx_le
      _ ≤ ‖B‖ * (1 / (2 * (‖B‖ + 1)) * ‖x‖) := mul_le_mul_of_nonneg_left hbound (norm_nonneg B)
      _ = ‖B‖ * (1 / (2 * (‖B‖ + 1))) * ‖x‖ := by ring
  nlinarith

private lemma mem_spectrum_of_eigenvector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (μ : ℂ) {x : X} (hx : x ≠ 0) (hTx : T x = μ • x) :
    μ ∈ spectrum ℂ T :=
  mem_spectrum_of_approx_eigenvector T μ fun ε hε ↦
    ⟨x, hx, by rw [hTx, sub_self, norm_zero]; exact mul_nonneg hε.le (norm_nonneg x)⟩

private lemma mem_spectrum_of_adjoint_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (μ : ℂ) {y : H} (hy : y ≠ 0)
    (hTy : ContinuousLinearMap.adjoint T y = star μ • y) :
    μ ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  set B : H →L[ℂ] H := (↑u⁻¹ : H →L[ℂ] H)
  have hright : (algebraMap ℂ (H →L[ℂ] H) μ - T) (B y) = y := by
    rw [← hu]
    change ((u : H →L[ℂ] H) * (↑u⁻¹ : H →L[ℂ] H)) y = y
    simp [Units.mul_inv]
  have hinner0 : ⟪y, y⟫_ℂ = 0 := by
    calc ⟪y, y⟫_ℂ = ⟪y, (algebraMap ℂ (H →L[ℂ] H) μ - T) (B y)⟫_ℂ := by rw [hright]
      _ = ⟪y, μ • B y - T (B y)⟫_ℂ := by simp [Algebra.algebraMap_eq_smul_one]
      _ = ⟪y, μ • B y⟫_ℂ - ⟪y, T (B y)⟫_ℂ := inner_sub_right _ _ _
      _ = μ * ⟪y, B y⟫_ℂ - ⟪ContinuousLinearMap.adjoint T y, B y⟫_ℂ := by
          rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
      _ = μ * ⟪y, B y⟫_ℂ - ⟪star μ • y, B y⟫_ℂ := by rw [hTy]
      _ = μ * ⟪y, B y⟫_ℂ - μ * ⟪y, B y⟫_ℂ := by
          rw [inner_smul_left, starRingEnd_apply, star_star]
      _ = 0 := sub_self _
  exact hy (inner_self_eq_zero.mp hinner0)

private lemma norm_le_of_mem_spectrum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {T : X →L[ℂ] X} {μ : ℂ} (hμ : μ ∈ spectrum ℂ T) :
    ‖μ‖ ≤ ‖T‖ :=
  (spectrum.norm_le_norm_mul_of_mem hμ).trans
    (mul_le_of_le_one_right (norm_nonneg T) ContinuousLinearMap.norm_id_le)

private lemma spectrum_affineCompOp_subset_sphere_of_re_eq_zero {α : ℝ} (hα : -1 < α)
    {a : ℝ} {b : ℂ} (ha : 0 < a) (hb0 : b.re = 0) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (affineCompOp hα ha hb0.ge)) :
    ‖μ‖ = a ^ (-((α + 2) / 2)) := by
  set T := affineCompOp hα ha hb0.ge
  set e := affineCompEquiv hα ha hb0
  set Tinv := e.symm.toContinuousLinearMap
  have hT_eq : e.toContinuousLinearMap = T := affineCompEquiv_toContinuousLinearMap hα ha hb0
  have hTTinv : ∀ f, T (Tinv f) = f := fun f ↦ by
    rw [← hT_eq]
    exact e.apply_symm_apply f
  have hTinvT : ∀ f, Tinv (T f) = f := fun f ↦ by
    rw [← hT_eq]
    exact e.symm_apply_apply f
  have hmul1 : T * Tinv = 1 := ContinuousLinearMap.ext hTTinv
  have hmul2 : Tinv * T = 1 := ContinuousLinearMap.ext hTinvT
  have hle : ‖μ‖ ≤ a ^ (-((α + 2) / 2)) :=
    (norm_le_of_mem_spectrum hμ).trans (opNorm_affineCompOp_le hα ha hb0.ge)
  have hμne : μ ≠ 0 := by
    intro h0
    subst h0
    rw [spectrum.mem_iff] at hμ
    have hneg : algebraMap ℂ _ (0 : ℂ) - T = -T := by simp
    rw [hneg] at hμ
    exact hμ ⟨⟨-T, -Tinv, by simp [hmul1], by simp [hmul2]⟩, rfl⟩
  have hinv_mem : μ⁻¹ ∈ spectrum ℂ Tinv := by
    rw [spectrum.mem_iff] at hμ ⊢
    intro hunit
    refine hμ ?_
    have hfac : algebraMap ℂ _ μ - T = (-(μ • T)) * (algebraMap ℂ _ μ⁻¹ - Tinv) := by
      apply ContinuousLinearMap.ext; intro f
      simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
        mul_apply_eq_comp, neg_apply, map_sub, map_smul, hTTinv]
      rw [smul_neg, smul_smul, inv_mul_cancel₀ hμne, one_smul, sub_neg_eq_add, neg_add_eq_sub]
    have hleft_unit : IsUnit (-(μ • T)) := by
      refine ⟨⟨-(μ • T), -(μ⁻¹ • Tinv), ?_, ?_⟩, rfl⟩
      · apply ContinuousLinearMap.ext; intro f
        simp only [mul_apply_eq_comp, neg_apply, smul_apply, one_apply_eq_self, map_neg, map_smul,
          hTTinv, smul_neg, neg_neg]
        rw [smul_smul, inv_mul_cancel₀ hμne, one_smul]
      · apply ContinuousLinearMap.ext; intro f
        simp only [mul_apply_eq_comp, neg_apply, smul_apply, one_apply_eq_self, map_neg, map_smul,
          hTinvT, smul_neg, neg_neg]
        rw [smul_smul, mul_inv_cancel₀ hμne, one_smul]
    rw [hfac]
    exact hleft_unit.mul hunit
  have hTinv_norm : ‖Tinv‖ ≤ (a ^ (-((α + 2) / 2)))⁻¹ := by
    rw [show Tinv = affineCompOp hα (inv_pos.mpr ha)
        (by simp [hb0] : 0 ≤ (-((a⁻¹ : ℝ) : ℂ) * b).re)
      from affineCompEquiv_symm_toContinuousLinearMap hα ha hb0]
    have h1 := opNorm_affineCompOp_le hα (inv_pos.mpr ha)
      (by simp [hb0] : 0 ≤ (-((a⁻¹ : ℝ) : ℂ) * b).re)
    rwa [Real.inv_rpow ha.le] at h1
  have hge_inv : ‖μ‖⁻¹ ≤ (a ^ (-((α + 2) / 2)))⁻¹ := by
    rw [← norm_inv]
    exact (norm_le_of_mem_spectrum hinv_mem).trans hTinv_norm
  have hge : a ^ (-((α + 2) / 2)) ≤ ‖μ‖ :=
    (inv_le_inv₀ (norm_pos_iff.mpr hμne) (Real.rpow_pos_of_pos ha _)).mp hge_inv
  exact le_antisymm hle hge

private lemma norm_sq_Lp_eq_integral_local {μ : Measure ℝ} (F : Lp ℂ 2 μ) :
    ‖F‖ ^ 2 = ∫ t, ‖(F : ℝ → ℂ) t‖ ^ 2 ∂μ := by
  have hre : ‖F‖ ^ 2 = RCLike.re ⟪F, F⟫_ℂ := InnerProductSpace.norm_sq_eq_re_inner F
  rw [hre, L2.inner_def]
  have hint : Integrable (fun t : ℝ ↦ ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ) μ :=
    L2.integrable_inner F F
  rw [show RCLike.re (∫ t, ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ ∂μ) =
      Complex.reCLM (∫ t, ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ ∂μ) from rfl,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change RCLike.re ⟪(F : ℝ → ℂ) t, (F : ℝ → ℂ) t⟫_ℂ = ‖(F : ℝ → ℂ) t‖ ^ 2
  exact (InnerProductSpace.norm_sq_eq_re_inner ((F : ℝ → ℂ) t)).symm

private lemma lp_norm_le_of_ae_le {μ : Measure ℝ} {F G : Lp ℂ 2 μ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ t ∂μ, ‖(G : ℝ → ℂ) t‖ ≤ C * ‖(F : ℝ → ℂ) t‖) :
    ‖G‖ ≤ C * ‖F‖ := by
  have hsq : ‖G‖ ^ 2 ≤ (C * ‖F‖) ^ 2 := by
    rw [norm_sq_Lp_eq_integral_local, mul_pow, norm_sq_Lp_eq_integral_local, ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp G).norm.integrable_sq
      ((Lp.memLp F).norm.integrable_sq.const_mul (C ^ 2)) ?_
    filter_upwards [h] with t ht
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg F))

private lemma memLp_indicator_Ioo_bergmanLaplace {α c d : ℝ} (hα : -1 < α) (hc : 0 < c) :
    MemLp (Set.indicator (Ioo c d) (fun _ : ℝ ↦ (1 : ℂ))) 2
      (Complex.bergmanLaplaceMeasure α) := by
  have haesm : AEStronglyMeasurable (Set.indicator (Ioo c d) (fun _ : ℝ ↦ (1 : ℂ)))
      (Complex.bergmanLaplaceMeasure α) :=
    (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm, Complex.integrable_bergmanLaplaceMeasure_iff hα]
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))) (Icc c d) := by
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_)) fun t ht ↦ ?_
    · left; linarith [ht.1]
    · exact mul_ne_zero (Real.rpow_pos_of_pos two_pos α).ne'
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hc ht.1) (α + 1)).ne'
  have hint_Ioo : IntegrableOn (fun t : ℝ ↦ Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1)))
      (Ioo c d) volume :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hind : IntegrableOn
      ((Ioo c d).indicator (fun t : ℝ ↦ Real.Gamma (α + 1) / (2 ^ α * t ^ (α + 1))))
      (Ioi (0 : ℝ)) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hint_Ioo).integrableOn
  refine hind.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  by_cases ht : t ∈ Ioo c d <;> simp [ht]

private lemma toLp_indicator_Ioo_bergmanLaplace_ne_zero {α c d : ℝ} (hα : -1 < α)
    (hc : 0 < c) (hcd : c < d) :
    (memLp_indicator_Ioo_bergmanLaplace hα hc (d := d)).toLp
      (Set.indicator (Ioo c d) (fun _ : ℝ ↦ (1 : ℂ))) ≠ 0 := by
  intro h0
  have hae : Set.indicator (Ioo c d) (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[Complex.bergmanLaplaceMeasure α]
      (0 : ℝ → ℂ) := by
    filter_upwards [(memLp_indicator_Ioo_bergmanLaplace hα hc (d := d)).coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (Complex.bergmanLaplaceMeasure α)] with t ht1 ht0
    rw [← ht1, h0, ht0]
  have hae_vol := (Complex.ae_eq_bergmanLaplaceMeasure_iff hα).mp hae
  have hres_pos : (0 : ℝ≥0∞) < (volume.restrict (Ioi (0 : ℝ))) (Ioo c d) := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (fun (t : ℝ) (ht : t ∈ Ioo c d) ↦ hc.trans ht.1), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
  have hmem : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∉ Ioo c d := by
    filter_upwards [hae_vol] with t ht htin
    simp [htin] at ht
  exact hres_pos.ne' (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hmem)

private lemma quasiMeasurePreserving_mul_left_bergmanLaplace_local {α c : ℝ} (hα : -1 < α)
    (hc : 0 < c) :
    QuasiMeasurePreserving (fun t : ℝ ↦ c * t)
      (Complex.bergmanLaplaceMeasure α) (Complex.bergmanLaplaceMeasure α) := by
  have hmeas : Measurable (fun t : ℝ ↦ c * t) := measurable_const.mul measurable_id
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  have hae0 : (fun t : ℝ ↦ t ∈ s) =ᵐ[Complex.bergmanLaplaceMeasure α] (fun _ ↦ False) := by
    filter_upwards [compl_mem_ae_iff.mpr hs0] with t ht
    exact eq_false ht
  have hvol0 : volume (s ∩ Ioi (0 : ℝ)) = 0 := by
    have h1 := (Complex.ae_eq_bergmanLaplaceMeasure_iff hα).mp hae0
    have h2 : (volume.restrict (Ioi (0 : ℝ))) s = 0 := by
      rw [← compl_mem_ae_iff]
      filter_upwards [h1] with t ht
      exact of_eq_false ht
    simpa [Measure.restrict_apply hs] using h2
  have hpre : (fun t : ℝ ↦ c * t) ⁻¹' s ∩ Ioi (0 : ℝ) = (c • ·) ⁻¹' (s ∩ Ioi (0 : ℝ)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, smul_eq_mul]
    exact and_congr_right fun _ ↦ (mul_pos_iff_of_pos_left hc).symm
  have hvol_pre : volume ((fun t : ℝ ↦ c * t) ⁻¹' s ∩ Ioi (0 : ℝ)) = 0 := by
    rw [hpre, Measure.addHaar_preimage_smul volume hc.ne', hvol0, mul_zero]
  rw [Measure.map_apply hmeas hs, Complex.bergmanLaplaceMeasure_def]
  exact withDensity_absolutelyContinuous _ _ (by rwa [Measure.restrict_apply (hmeas hs)])

end SpectralHelpers

/-! ### Section 2: Theorem 2.1 — Parabolic Spectrum (`a = 1`) -/

section ParabolicSpectrum

private lemma laplaceAffineOp_one_coeFn_ae {α : ℝ} (hα : -1 < α) {b : ℂ} (hb : 0 ≤ b.re)
    (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    (laplaceAffineOp hα zero_lt_one hb F : ℝ → ℂ) =ᵐ[Complex.bergmanLaplaceMeasure α]
      fun t ↦ Complex.exp (-b * (t : ℂ)) * F t := by
  filter_upwards [laplaceAffineOp_coeFn_ae hα zero_lt_one hb F] with t ht
  simpa using ht

private lemma exp_neg_mul_mem_spectrum_parabolic {α : ℝ} (hα : -1 < α) {b : ℂ} (hb : 0 ≤ b.re)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Complex.exp (-b * (t₀ : ℂ)) ∈ spectrum ℂ (laplaceAffineOp hα zero_lt_one hb) := by
  set μ := Complex.exp (-b * (t₀ : ℂ))
  refine mem_spectrum_of_approx_eigenvector (laplaceAffineOp hα zero_lt_one hb) μ fun ε hε ↦ ?_
  have hcont : ContinuousAt (fun t : ℝ ↦ Complex.exp (-b * (t : ℂ))) t₀ := by fun_prop
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hcont ε hε
  set δ := min (δ₁ / 2) (t₀ / 2)
  have hδpos : 0 < δ := lt_min (half_pos hδ₁) (half_pos ht₀)
  have hlo : 0 < t₀ - δ := by linarith [min_le_right (δ₁ / 2) (t₀ / 2)]
  have hlohi : t₀ - δ < t₀ + δ := by linarith
  let f : ℝ → ℂ := Set.indicator (Ioo (t₀ - δ) (t₀ + δ)) (fun _ ↦ 1)
  have hmem := memLp_indicator_Ioo_bergmanLaplace hα hlo (d := t₀ + δ)
  let F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) := hmem.toLp f
  refine ⟨F, toLp_indicator_Ioo_bergmanLaplace_ne_zero hα hlo hlohi, ?_⟩
  refine lp_norm_le_of_ae_le hε.le ?_
  filter_upwards [Lp.coeFn_sub (laplaceAffineOp hα zero_lt_one hb F) (μ • F),
    laplaceAffineOp_one_coeFn_ae hα hb F, Lp.coeFn_smul μ F, hmem.coeFn_toLp] with
      t hsub hop hsmul hF
  rw [hsub, Pi.sub_apply, hop, hsmul, Pi.smul_apply, smul_eq_mul, hF, ← sub_mul, norm_mul]
  by_cases ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)
  · have hdist : dist t t₀ < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ₁ / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    have hlt := hclose hdist
    rw [dist_eq_norm] at hlt
    exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
  · simp [ht]

/-- Theorem 2.1(i) (`\label{spectrum parabolic}`, `main.tex:186-188`): for `α > -1` and purely
imaginary `b ≠ 0`, the spectrum of the parabolic affine composition operator `C_{w + b}` on
`HalfPlaneWeightedBergmanSpace α` is the unit circle `{z : ℂ | ‖z‖ = 1}`. -/
theorem spectrum_parabolic_imag {α : ℝ} (hα : -1 < α) {b : ℂ} (hb0 : b.re = 0) (hbne : b ≠ 0) :
    spectrum ℂ (affineCompOp hα zero_lt_one hb0.ge) = {z : ℂ | ‖z‖ = 1} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz
    simpa using spectrum_affineCompOp_subset_sphere_of_re_eq_zero hα zero_lt_one hb0 hz
  · intro hz
    rw [spectrum_affineCompOp_eq_laplace]
    have hbim : b.im ≠ 0 := fun him ↦ hbne (Complex.ext hb0 him)
    have hb_eq : b = (b.im : ℂ) * Complex.I := Complex.ext (by simp [hb0]) (by simp)
    have hz_eq : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul] at h
    have harg_le : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
    have harg_gt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
    have hbimC : (b.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbim
    by_cases hpos : 0 < b.im
    · set t₀ : ℝ := (2 * Real.pi - Complex.arg z) / b.im
      have ht₀ : 0 < t₀ := div_pos (by linarith [Real.pi_pos]) hpos
      have hexp : Complex.exp (-b * (t₀ : ℂ)) = z := by
        have harg : -b * (t₀ : ℂ) =
            (Complex.arg z : ℂ) * Complex.I + (-((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [hb_eq]
          simp only [t₀, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          field_simp [hbimC]; ring
        rw [harg, Complex.exp_add, hz_eq, neg_mul, Complex.exp_neg,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, inv_one, mul_one]
      rw [← hexp]
      exact exp_neg_mul_mem_spectrum_parabolic hα hb0.ge ht₀
    · have hneg : b.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hbim
      set t₀ : ℝ := -(Complex.arg z + 2 * Real.pi) / b.im
      have ht₀ : 0 < t₀ := div_pos_of_neg_of_neg (by linarith [Real.pi_pos]) hneg
      have hexp : Complex.exp (-b * (t₀ : ℂ)) = z := by
        have harg : -b * (t₀ : ℂ) =
            (Complex.arg z : ℂ) * Complex.I + ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
          rw [hb_eq]
          simp only [t₀, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add,
            Complex.ofReal_mul, Complex.ofReal_ofNat]
          field_simp [hbimC]
        rw [harg, Complex.exp_add, hz_eq,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one]
      rw [← hexp]
      exact exp_neg_mul_mem_spectrum_parabolic hα hb0.ge ht₀

/-- Repaired Theorem 2.1(ii) (`\label{spectrum parabolic}`, `main.tex:186-190`): for `α > -1` and
`b.re > 0`, the spectrum of `C_{w + b}` on `HalfPlaneWeightedBergmanSpace α` is
`{exp (-b * t) | t ≥ 0} ∪ {0}`. -/
theorem spectrum_parabolic_pos_re {α : ℝ} (hα : -1 < α) {b : ℂ} (hb : 0 < b.re) :
    spectrum ℂ (affineCompOp hα zero_lt_one hb.le) =
      {z : ℂ | ∃ t : ℝ, 0 ≤ t ∧ z = Complex.exp (-b * (t : ℂ))} ∪ {0} := by
  rw [spectrum_affineCompOp_eq_laplace]
  set T := laplaceAffineOp hα zero_lt_one hb.le
  ext μ
  constructor
  · intro hμ
    by_contra hnot
    have hμ0 : μ ≠ 0 := fun h0 ↦ hnot (Or.inr (Set.mem_singleton_iff.mpr h0))
    have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
    have htend : Tendsto (fun t : ℝ ↦ Real.exp (-b.re * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb) tendsto_id)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (half_pos hμ_pos)))
    set R : ℝ := max R₀ 0
    obtain ⟨tmin, htmin_mem, htmin_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr (le_max_right R₀ 0)⟩
        (show ContinuousOn (fun t : ℝ ↦ ‖μ - Complex.exp (-b * (t : ℂ))‖) (Icc 0 R) by fun_prop)
    set m : ℝ := ‖μ - Complex.exp (-b * (tmin : ℂ))‖
    have hm_pos : 0 < m :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hnot (Or.inl ⟨tmin, htmin_mem.1, heq⟩))
    set δ : ℝ := min (‖μ‖ / 2) m
    have hδ_pos : 0 < δ := lt_min (half_pos hμ_pos) hm_pos
    have hlower : ∀ t : ℝ, 0 ≤ t → δ ≤ ‖μ - Complex.exp (-b * (t : ℂ))‖ := by
      intro t ht
      by_cases htR : t ≤ R
      · exact (min_le_right _ _).trans (htmin_min ⟨ht, htR⟩)
      · have hlt := hR₀ t ((le_max_left R₀ 0).trans (le_of_not_ge htR))
        have hexp_norm : ‖Complex.exp (-b * (t : ℂ))‖ = Real.exp (-b.re * t) := by
          rw [Complex.norm_exp]; congr 1; simp
        have htri := norm_sub_norm_le μ (Complex.exp (-b * (t : ℂ)))
        rw [hexp_norm] at htri
        exact (min_le_left _ _).trans (by linarith)
    let mInv : ℝ → ℂ := fun t ↦ (μ - Complex.exp (-b * (t : ℂ)))⁻¹
    have hmInv_meas : Measurable mInv :=
      (measurable_const.sub (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))).inv
    have hmem_inv : ∀ F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α),
        MemLp (fun t ↦ mInv t * (F : ℝ → ℂ) t) 2 (Complex.bergmanLaplaceMeasure α) := by
      intro F
      have haesm : AEStronglyMeasurable (fun t ↦ mInv t * (F : ℝ → ℂ) t)
          (Complex.bergmanLaplaceMeasure α) :=
        hmInv_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)
      refine ((Lp.memLp F).const_mul ((δ⁻¹ : ℝ) : ℂ)).mono haesm ?_
      filter_upwards [Complex.ae_pos_bergmanLaplaceMeasure α] with t (ht : 0 < t)
      simp only [mInv, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ (lt_of_lt_of_le hδ_pos (hlower t ht.le)) hδ_pos).mpr (hlower t ht.le))
        (norm_nonneg _)
    have hnorm_inv : ∀ F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α),
        ‖(hmem_inv F).toLp (fun t ↦ mInv t * (F : ℝ → ℂ) t)‖ ≤ δ⁻¹ * ‖F‖ := by
      intro F
      refine lp_norm_le_of_ae_le (inv_nonneg.mpr hδ_pos.le) ?_
      filter_upwards [(hmem_inv F).coeFn_toLp, Complex.ae_pos_bergmanLaplaceMeasure α] with
          t ht (htpos : 0 < t)
      rw [ht, norm_mul, norm_inv]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ (lt_of_lt_of_le hδ_pos (hlower t htpos.le)) hδ_pos).mpr (hlower t htpos.le))
        (norm_nonneg _)
    let B : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) →L[ℂ]
        Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) :=
      LinearMap.mkContinuous
        { toFun := fun F ↦ (hmem_inv F).toLp (fun t ↦ mInv t * (F : ℝ → ℂ) t)
          map_add' := fun F G ↦ by
            apply Lp.ext
            filter_upwards [(hmem_inv (F + G)).coeFn_toLp,
              Lp.coeFn_add ((hmem_inv F).toLp _) ((hmem_inv G).toLp _),
              (hmem_inv F).coeFn_toLp, (hmem_inv G).coeFn_toLp, Lp.coeFn_add F G] with
                t ht0 htadd htF htG hFG
            rw [ht0, htadd, Pi.add_apply, htF, htG, hFG, Pi.add_apply, mul_add]
          map_smul' := fun c F ↦ by
            apply Lp.ext
            filter_upwards [(hmem_inv (c • F)).coeFn_toLp,
              Lp.coeFn_smul c ((hmem_inv F).toLp _), (hmem_inv F).coeFn_toLp,
              Lp.coeFn_smul c F] with t ht0 hts htF hcF
            simp only [RingHom.id_apply] at hts ⊢
            rw [ht0, hts, Pi.smul_apply, smul_eq_mul, htF, hcF, Pi.smul_apply, smul_eq_mul]; ring }
        δ⁻¹ hnorm_inv
    have hB_ae : ∀ F, (B F : ℝ → ℂ) =ᵐ[Complex.bergmanLaplaceMeasure α]
        fun t ↦ mInv t * (F : ℝ → ℂ) t := fun F ↦ (hmem_inv F).coeFn_toLp
    have hmul_left : (algebraMap ℂ _ μ - T) * B = 1 := by
      apply ContinuousLinearMap.ext; intro F; apply Lp.ext
      filter_upwards [Lp.coeFn_sub (μ • B F) (T (B F)), Lp.coeFn_smul μ (B F),
        laplaceAffineOp_one_coeFn_ae hα hb.le (B F), hB_ae F,
        Complex.ae_pos_bergmanLaplaceMeasure α] with t hsub hsmul hT hB (htpos : 0 < t)
      change (((algebraMap ℂ _ μ - T) (B F) : Lp ℂ 2 _) : ℝ → ℂ) t = (F : ℝ → ℂ) t
      simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hT, hB, ← sub_mul]
      have hne : μ - Complex.exp (-b * (t : ℂ)) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hlower t htpos.le))
      dsimp only [mInv]
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hmul_right : B * (algebraMap ℂ _ μ - T) = 1 := by
      apply ContinuousLinearMap.ext; intro F; apply Lp.ext
      filter_upwards [hB_ae ((algebraMap ℂ _ μ - T) F), Lp.coeFn_sub (μ • F) (T F),
        Lp.coeFn_smul μ F, laplaceAffineOp_one_coeFn_ae hα hb.le F,
        Complex.ae_pos_bergmanLaplaceMeasure α] with t hB hsub hsmul hT (htpos : 0 < t)
      change (B ((algebraMap ℂ _ μ - T) F) : ℝ → ℂ) t = (F : ℝ → ℂ) t
      rw [hB]
      simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hT, ← sub_mul]
      have hne : μ - Complex.exp (-b * (t : ℂ)) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hlower t htpos.le))
      dsimp only [mInv]
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [spectrum.mem_iff] at hμ
    exact hμ ⟨⟨algebraMap ℂ _ μ - T, B, hmul_left, hmul_right⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | h0)
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · have hseq : ∀ n : ℕ,
            Complex.exp (-b * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) ∈ spectrum ℂ T :=
          fun n ↦ exp_neg_mul_mem_spectrum_parabolic hα hb.le (by positivity)
        have htend : Tendsto (fun n : ℕ ↦ Complex.exp (-b * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)))
            atTop (nhds (Complex.exp (-b * ((0 : ℝ) : ℂ)))) :=
          ((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).tendsto 0).comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact (spectrum.isClosed T).mem_of_tendsto htend (Eventually.of_forall hseq)
      · exact exp_neg_mul_mem_spectrum_parabolic hα hb.le htpos
    · rw [Set.mem_singleton_iff.mp h0]
      have hseq : ∀ n : ℕ, Complex.exp (-b * (((n : ℝ) + 1 : ℝ) : ℂ)) ∈ spectrum ℂ T :=
        fun n ↦ exp_neg_mul_mem_spectrum_parabolic hα hb.le (by positivity)
      have htend : Tendsto (fun n : ℕ ↦ Complex.exp (-b * (((n : ℝ) + 1 : ℝ) : ℂ)))
          atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun n : ℕ ↦ ‖Complex.exp (-b * (((n : ℝ) + 1 : ℝ) : ℂ))‖) =
            fun n : ℕ ↦ Real.exp (-b.re * ((n : ℝ) + 1)) := by
          ext n; rw [Complex.norm_exp]; congr 1; simp
        rw [hnorm]
        exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact (spectrum.isClosed T).mem_of_tendsto htend (Eventually.of_forall hseq)

/-- Counterexample to the literal formula in Theorem 2.1(ii) (`main.tex:189`, Case 1 erratum):
at `b = 1`, `-1 = exp (I * 1 * π)` lies in `{exp (I * b * t) | t ≥ 0} ∪ {0}`, whereas every
element of `spectrum ℂ C_{w + 1} = {exp (-t) | t ≥ 0} ∪ {0}` has nonnegative real part. -/
theorem not_spectrum_parabolic_literal_ii {α : ℝ} (hα : -1 < α) :
    spectrum ℂ (affineCompOp hα zero_lt_one (by norm_num : (0 : ℝ) ≤ (1 : ℂ).re)) ≠
      {z : ℂ | ∃ t : ℝ, 0 ≤ t ∧ z = Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ))} ∪ {0} := by
  intro heq
  have hmem_rhs : (-1 : ℂ) ∈
      {z : ℂ | ∃ t : ℝ, 0 ≤ t ∧ z = Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ))} ∪ {0} :=
    Or.inl ⟨Real.pi, Real.pi_pos.le, by rw [mul_one, mul_comm, Complex.exp_pi_mul_I]⟩
  rw [← heq, spectrum_parabolic_pos_re hα (by norm_num : (0 : ℝ) < (1 : ℂ).re)] at hmem_rhs
  rcases hmem_rhs with ⟨t, _, ht⟩ | h0
  · have hre := congrArg Complex.re ht
    simp only [Complex.neg_re, Complex.one_re, neg_mul, one_mul] at hre
    have hexp_re : (Complex.exp (-(t : ℂ))).re = Real.exp (-t) := by
      rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        Complex.ofReal_re]
    rw [hexp_re] at hre
    linarith [Real.exp_pos (-t)]
  · norm_num at h0

end ParabolicSpectrum

/-! ### Section 3: Theorem 2.2 — Hyperbolic Spectrum (`a ≠ 1`) -/

section HyperbolicSpectrum

/-- Theorem 2.2(i) (`\label{spectrum hyperbolic}`, `main.tex:193-195`): for `α > -1`, `a > 0`,
`a ≠ 1`, and `b.re = 0`, the spectrum of `C_{a w + b}` on `HalfPlaneWeightedBergmanSpace α` is
the circle `{z : ℂ | ‖z‖ = a ^ (-((α + 2) / 2))}`. -/
theorem spectrum_hyperbolic_imag {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (ha1 : a ≠ 1) (hb0 : b.re = 0) :
    spectrum ℂ (affineCompOp hα ha hb0.ge) = {z : ℂ | ‖z‖ = a ^ (-((α + 2) / 2))} := by
  set c : ℝ := a ^ (-((α + 2) / 2))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ha _
  ext lam
  simp only [Set.mem_ofPred_eq]
  constructor
  · exact spectrum_affineCompOp_subset_sphere_of_re_eq_zero hα ha hb0
  · intro hlam
    have h1a : (1 : ℝ) - a ≠ 0 := sub_ne_zero.mpr ha1.symm
    set d : ℂ := b / ((1 - a : ℝ) : ℂ)
    have hd0 : d.re = 0 := by rw [Complex.div_ofReal_re, hb0, zero_div]
    let U := affineCompEquiv hα zero_lt_one hd0
    have hconj : ∀ f : Complex.HalfPlaneWeightedBergmanSpace α,
        U (affineCompOp hα ha hb0.ge f) =
          affineCompOp hα ha (by simp : (0 : ℝ) ≤ (0 : ℂ).re) (U f) := by
      intro f; ext w hw
      have hU_apply : ∀ g : Complex.HalfPlaneWeightedBergmanSpace α,
          ∀ z ∈ Complex.openRightHalfPlane, U g z = g (affineSymbol 1 d z) := fun g z hz ↦ by
        have h := congrArg (fun T : Complex.HalfPlaneWeightedBergmanSpace α →L[ℂ]
            Complex.HalfPlaneWeightedBergmanSpace α ↦ T g z)
          (affineCompEquiv_toContinuousLinearMap hα zero_lt_one hd0)
        exact h.trans (affineCompOp_apply hα zero_lt_one hd0.ge g hz)
      rw [hU_apply _ w hw,
        affineCompOp_apply hα ha hb0.ge f (mapsTo_affineSymbol zero_lt_one hd0.ge hw),
        affineCompOp_apply hα ha (by simp : (0 : ℝ) ≤ (0 : ℂ).re) (U f) hw,
        hU_apply f _ (mapsTo_affineSymbol ha (by simp : (0 : ℝ) ≤ (0 : ℂ).re) hw)]
      congr 1
      simp only [affineSymbol_apply, Complex.ofReal_one, one_mul, add_zero, d]
      have h1aC : (1 : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast h1a
      push_cast; field_simp [h1aC]; ring
    rw [spectrum_eq_of_conj U _ _ hconj, spectrum_affineCompOp_eq_realLine]
    set T := realLineAffineOp hα ha (by simp : (0 : ℝ) ≤ (0 : ℂ).re)
    set s : ℝ := Real.log a
    have hs_ne : s ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
    have hs_abs_pos : 0 < |s| := abs_pos.mpr hs_ne
    set μ : ℂ := lam / (c : ℂ)
    have hμ_norm : ‖μ‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hlam, div_self hc_pos.ne']
    have hlam_eq : lam = (c : ℂ) * μ := by
      simp [μ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
    have hμ_exp : Complex.exp ((Complex.arg μ : ℂ) * Complex.I) = μ := by
      have h := Complex.norm_mul_exp_arg_mul_I μ
      rwa [hμ_norm, Complex.ofReal_one, one_mul] at h
    set ξ : ℝ := -Complex.arg μ / s
    have hphase : Complex.exp (Complex.I * (ξ : ℂ) * ((-s : ℝ) : ℂ)) = μ := by
      rw [← hμ_exp]; congr 1
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
      simp only [ξ, Complex.ofReal_div, Complex.ofReal_neg]
      field_simp [hsC]
    refine mem_spectrum_of_approx_eigenvector T lam fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (2 * c ^ 2 / ε ^ 2))
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hN)
    have hN_bound : 2 * c ^ 2 / (N : ℝ) ≤ ε ^ 2 := by
      have h1 : 2 * c ^ 2 / ε ^ 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      rw [div_lt_iff₀ (sq_pos_of_pos hε)] at h1
      rw [div_le_iff₀ hN_pos]; linarith
    set L : ℝ := (N : ℝ) * |s|
    have hL_pos : 0 < L := mul_pos hN_pos hs_abs_pos
    let g : ℝ → ℂ := Set.indicator (Ioo 0 L)
      (fun u ↦ Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)))
    have hg_norm : ∀ u : ℝ, ‖g u‖ = Set.indicator (Ioo 0 L) (fun _ : ℝ ↦ (1 : ℝ)) u := by
      intro u
      by_cases hu : u ∈ Ioo 0 L
      · simp only [g, Set.indicator_of_mem hu, Complex.norm_exp]
        have hre : (Complex.I * (ξ : ℂ) * (u : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero]
      · simp [g, hu]
    have hg_mem : MemLp g 2 volume := by
      have haesm : AEStronglyMeasurable g volume :=
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).measurable.indicator
          measurableSet_Ioo).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm haesm]
      have hcongr : (fun u : ℝ ↦ ‖g u‖ ^ 2) = Set.indicator (Ioo 0 L) (fun _ : ℝ ↦ (1 : ℝ)) := by
        ext u; rw [hg_norm]; by_cases hu : u ∈ Ioo 0 L <;> simp [hu]
      rw [hcongr]
      exact (integrableOn_const
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Ioo
    let G : Lp ℂ 2 (volume : Measure ℝ) := hg_mem.toLp g
    have hG_norm_sq : ‖G‖ ^ 2 = L := by
      rw [norm_sq_Lp_eq_integral_local]
      have hcongr : (fun u : ℝ ↦ ‖(G : ℝ → ℂ) u‖ ^ 2) =ᵐ[volume]
          Set.indicator (Ioo 0 L) (fun _ : ℝ ↦ (1 : ℝ)) := by
        filter_upwards [hg_mem.coeFn_toLp] with u hu
        rw [hu, hg_norm]; by_cases hmem : u ∈ Ioo 0 L <;> simp [hmem]
      rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hL_pos.le]
    have hG_ne : G ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hG_norm_sq; linarith
    refine ⟨G, hG_ne, ?_⟩
    set E₁ : Set ℝ := Icc (min 0 s) (max 0 s)
    set E₂ : Set ℝ := Icc (min L (L + s)) (max L (L + s))
    set E : Set ℝ := E₁ ∪ E₂
    have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
    have hE_fin : volume E < ⊤ :=
      lt_of_le_of_lt (measure_union_le E₁ E₂)
        (ENNReal.add_lt_top.mpr ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top,
          by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩)
    have hdiff_ae : ∀ᵐ u ∂volume,
        ‖((T G - lam • G : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) u‖ ^ 2 ≤
          c ^ 2 * E.indicator (fun _ : ℝ ↦ (1 : ℝ)) u := by
      have hshift : (fun u : ℝ ↦ (G : ℝ → ℂ) (u - s)) =ᵐ[volume] fun u ↦ g (u - s) :=
        hg_mem.coeFn_toLp.comp_tendsto
          (MeasureTheory.measurePreserving_sub_right volume s).quasiMeasurePreserving.tendsto_ae
      filter_upwards [Lp.coeFn_sub (T G) (lam • G), realLineAffineOp_coeFn_ae hα ha
        (by simp : (0 : ℝ) ≤ (0 : ℂ).re) G, Lp.coeFn_smul lam G, hg_mem.coeFn_toLp, hshift] with
          u hsub hT hsmul hG hGs
      rw [hsub, Pi.sub_apply, hT, hsmul, Pi.smul_apply, smul_eq_mul, hG, hGs]
      simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one, hlam_eq]
      rw [mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
      by_cases hu : u ∈ Ioo 0 L
      · by_cases hus : u - s ∈ Ioo 0 L
        · have heq : g (u - s) - μ * g u = 0 := by
            simp only [g, Set.indicator_of_mem hu, Set.indicator_of_mem hus, ← hphase,
              ← Complex.exp_add]
            rw [show Complex.I * (ξ : ℂ) * ((u - s : ℝ) : ℂ) =
              Complex.I * (ξ : ℂ) * ((-s : ℝ) : ℂ) + Complex.I * (ξ : ℂ) * (u : ℂ) by
              push_cast; ring, sub_self]
          rw [heq, norm_zero, zero_pow two_ne_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
        · have huE : u ∈ E := by
            simp only [Set.mem_Ioo, not_and_or, not_lt] at hus
            rcases hus with hle | hge
            · left; exact ⟨le_trans (min_le_left 0 s) hu.1.le,
                le_trans (by linarith) (le_max_right 0 s)⟩
            · right; exact ⟨le_trans (min_le_right L (L + s)) (by linarith),
                le_trans hu.2.le (le_max_left L (L + s))⟩
          have hg0 : g (u - s) = 0 := Set.indicator_of_notMem hus _
          rw [Set.indicator_of_mem huE, hg0, zero_sub, norm_neg, norm_mul,
            hμ_norm, one_mul, hg_norm, Set.indicator_of_mem hu, one_pow]
      · by_cases hus : u - s ∈ Ioo 0 L
        · have huE : u ∈ E := by
            simp only [Set.mem_Ioo, not_and_or, not_lt] at hu
            rcases hu with hle | hge
            · left; exact ⟨le_trans (min_le_right 0 s) (by linarith [hus.1]),
                le_trans hle (le_max_left 0 s)⟩
            · right; exact ⟨le_trans (min_le_left L (L + s)) hge,
                le_trans (by linarith [hus.2]) (le_max_right L (L + s))⟩
          have hg0 : g u = 0 := Set.indicator_of_notMem hu _
          rw [Set.indicator_of_mem huE, hg0, mul_zero, sub_zero, hg_norm,
            Set.indicator_of_mem hus, one_pow]
        · have hg1 : g (u - s) = 0 := Set.indicator_of_notMem hus _
          have hg2 : g u = 0 := Set.indicator_of_notMem hu _
          rw [hg1, hg2, mul_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
    have hE_int : Integrable (fun u : ℝ ↦ c ^ 2 * E.indicator (fun _ : ℝ ↦ (1 : ℝ)) u) volume :=
      ((integrableOn_const hE_fin.ne).integrable_indicator hE_meas).const_mul (c ^ 2)
    have hvolE : (volume E).toReal ≤ 2 * |s| := by
      have hv1 : volume E₁ = ENNReal.ofReal |s| := by
        rw [Real.volume_Icc]; congr 1
        rcases le_total 0 s with h0s | hs0
        · rw [max_eq_right h0s, min_eq_left h0s, sub_zero, abs_of_nonneg h0s]
        · rw [max_eq_left hs0, min_eq_right hs0, zero_sub, abs_of_nonpos hs0]
      have hv2 : volume E₂ = ENNReal.ofReal |s| := by
        rw [Real.volume_Icc]; congr 1
        rcases le_total 0 s with h0s | hs0
        · rw [max_eq_right (by linarith), min_eq_left (by linarith), add_sub_cancel_left,
            abs_of_nonneg h0s]
        · rw [max_eq_left (by linarith), min_eq_right (by linarith), sub_add_cancel_left,
            abs_of_nonpos hs0]
      have h2 : volume E ≤ ENNReal.ofReal (2 * |s|) := by
        calc volume E ≤ volume E₁ + volume E₂ := measure_union_le E₁ E₂
          _ = ENNReal.ofReal |s| + ENNReal.ofReal |s| := by rw [hv1, hv2]
          _ = ENNReal.ofReal (2 * |s|) := by
              rw [← ENNReal.ofReal_add (abs_nonneg s) (abs_nonneg s)]; congr 1; ring
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hdiff_sq : ‖T G - lam • G‖ ^ 2 ≤ (ε * ‖G‖) ^ 2 := by
      rw [norm_sq_Lp_eq_integral_local]
      have hmono := integral_mono_ae (Lp.memLp (T G - lam • G)).norm.integrable_sq hE_int hdiff_ae
      rw [integral_const_mul, integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real] at hmono
      calc ∫ u, ‖((T G - lam • G : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) u‖ ^ 2 ∂volume
          ≤ c ^ 2 * (volume E).toReal := hmono
        _ ≤ c ^ 2 * (2 * |s|) := mul_le_mul_of_nonneg_left hvolE (sq_nonneg c)
        _ = (2 * c ^ 2 / (N : ℝ)) * L := by dsimp only [L]; field_simp [hN_pos.ne']
        _ ≤ ε ^ 2 * L := mul_le_mul_of_nonneg_right hN_bound hL_pos.le
        _ = (ε * ‖G‖) ^ 2 := by rw [mul_pow, hG_norm_sq]
    exact le_of_sq_le_sq hdiff_sq (mul_nonneg hε.le (norm_nonneg G))

private lemma memLp_exp_sub_exp {η κ : ℂ} (hη : 0 < η.re) (hκ : 0 < κ.re) :
    MemLp (fun u : ℝ ↦ Complex.exp (η * (u : ℂ) - κ * (Real.exp u : ℂ))) 2 volume := by
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (η * (u : ℂ) - κ * (Real.exp u : ℂ))) := by
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  set p : ℝ := 2 * η.re
  set q : ℝ := 2 * κ.re
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  have hnorm_sq : (fun u : ℝ ↦ ‖Complex.exp (η * (u : ℂ) - κ * (Real.exp u : ℂ))‖ ^ 2) =
      fun u : ℝ ↦ Real.exp (p * u - q * Real.exp u) := by
    ext u
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, p, q]
    push_cast; ring
  rw [hnorm_sq]
  have hcont_re : Continuous (fun u : ℝ ↦ Real.exp (p * u - q * Real.exp u)) := by fun_prop
  have hIic : IntegrableOn (fun u : ℝ ↦ Real.exp (p * u - q * Real.exp u)) (Iic 0) volume := by
    refine (integrableOn_exp_mul_Iic hp 0).mono' hcont_re.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.exp_pos u])
  have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (p * u - q * Real.exp u)) (Ioi 0) volume := by
    set C : ℝ := Real.log ((p + 1) / q)
    have hCexp : Real.exp C = (p + 1) / q := Real.exp_log (div_pos (by linarith) hq)
    have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp ((p + 1) * (C - 1)) * Real.exp ((-1 : ℝ) * u))
        (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
    refine hdom.mono' hcont_re.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := Real.add_one_le_exp (u - C)
    rw [Real.exp_sub, hCexp] at h1
    have hdiv : Real.exp u / ((p + 1) / q) = q * Real.exp u / (p + 1) := by
      field_simp [hq.ne', (show p + 1 ≠ 0 by linarith)]
    rw [hdiv, le_div_iff₀ (by linarith : 0 < p + 1)] at h1
    linarith
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma toLp_exp_sub_exp_ne_zero {η κ : ℂ} (hη : 0 < η.re) (hκ : 0 < κ.re) :
    (memLp_exp_sub_exp hη hκ).toLp
      (fun u : ℝ ↦ Complex.exp (η * (u : ℂ) - κ * (Real.exp u : ℂ))) ≠ 0 := by
  intro h0
  have hae : (fun u : ℝ ↦ Complex.exp (η * (u : ℂ) - κ * (Real.exp u : ℂ))) =ᵐ[volume]
      (0 : ℝ → ℂ) := by
    filter_upwards [(memLp_exp_sub_exp hη hκ).coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u hu1 hu0
    rw [← hu1, h0, hu0]
  have hfalse : ∀ᵐ _ : ℝ ∂volume, False := by
    filter_upwards [hae] with u hu
    exact Complex.exp_ne_zero _ hu
  rw [ae_iff] at hfalse
  simp at hfalse

/-- Theorem 2.2(ii) (`\label{spectrum hyperbolic}`, `main.tex:193-197`): for `α > -1`, `a > 0`,
`a ≠ 1`, and `b.re > 0`, the spectrum of `C_{a w + b}` on `HalfPlaneWeightedBergmanSpace α` is
the closed disk `{z : ℂ | ‖z‖ ≤ a ^ (-((α + 2) / 2))}`. -/
theorem spectrum_hyperbolic_pos_re {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (ha1 : a ≠ 1) (hb : 0 < b.re) :
    spectrum ℂ (affineCompOp hα ha hb.le) = {z : ℂ | ‖z‖ ≤ a ^ (-((α + 2) / 2))} := by
  set c : ℝ := a ^ (-((α + 2) / 2))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ha _
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz
    exact (norm_le_of_mem_spectrum hz).trans (opNorm_affineCompOp_le hα ha hb.le)
  · intro hz
    rw [spectrum_affineCompOp_eq_realLine]
    set T := realLineAffineOp hα ha hb.le
    set s : ℝ := Real.log a
    have hopen : ∀ lam : ℂ, 0 < ‖lam‖ → ‖lam‖ < c → lam ∈ spectrum ℂ T := by
      intro lam hlam0 hlamc
      have hrat_pos : 0 < ‖lam‖ / c := div_pos hlam0 hc_pos
      have hlog_neg : Real.log (‖lam‖ / c) < 0 :=
        Real.log_neg hrat_pos ((div_lt_one hc_pos).mpr hlamc)
      rcases lt_or_gt_of_ne ha1 with ha_lt | ha_gt
      · -- Case `0 < a < 1` (`s < 0`): show `star lam` is an eigenvalue of `T^*`.
        have hs_neg : s < 0 := Real.log_neg ha ha_lt
        have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
        set κ : ℂ := star b / ((1 - a : ℝ) : ℂ)
        have hκ_re : 0 < κ.re := by
          simp only [κ, Complex.div_ofReal_re, Complex.star_def, Complex.conj_re]
          exact div_pos hb h1a_pos
        set μ : ℂ := star lam
        have hμ_norm : ‖μ‖ = ‖lam‖ := by simp [μ]
        set η : ℂ := (((Real.log (‖μ‖ / c) : ℝ) : ℂ) +
          (Complex.arg μ : ℂ) * Complex.I) / (s : ℂ)
        have hη_re : 0 < η.re := by
          simp only [η, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, hμ_norm]
          exact div_pos_of_neg_of_neg hlog_neg hs_neg
        have hcexp : (c : ℂ) * Complex.exp (η * (s : ℂ)) = μ := by
          have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_neg.ne
          have harg : η * (s : ℂ) =
              ((Real.log (‖μ‖ / c) : ℝ) : ℂ) + (Complex.arg μ : ℂ) * Complex.I := by
            simp only [η, div_mul_cancel₀ _ hsC]
          rw [harg, Complex.exp_add, ← Complex.ofReal_exp,
            Real.exp_log (by rwa [hμ_norm]), ← mul_assoc, ← Complex.ofReal_mul,
            mul_div_cancel₀ _ hc_pos.ne']
          exact Complex.norm_mul_exp_arg_mul_I μ
        let hfun : ℝ → ℂ := fun u ↦ Complex.exp (η * (u : ℂ) - κ * (Real.exp u : ℂ))
        have hmem := memLp_exp_sub_exp hη_re hκ_re
        let H : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp hfun
        refine mem_spectrum_of_adjoint_eigenvector T lam (toLp_exp_sub_exp_ne_zero hη_re hκ_re) ?_
        apply Lp.ext
        have hshift : (fun u : ℝ ↦ (H : ℝ → ℂ) (u + s)) =ᵐ[volume] fun u ↦ hfun (u + s) :=
          hmem.coeFn_toLp.comp_tendsto
            (MeasureTheory.measurePreserving_add_right volume s).quasiMeasurePreserving.tendsto_ae
        filter_upwards [realLineAffineOp_adjoint_coeFn_ae hα ha hb.le H,
          Lp.coeFn_smul μ H, hmem.coeFn_toLp, hshift] with u hadj hsmul hH hHs
        rw [hadj, hsmul, Pi.smul_apply, smul_eq_mul, hH, hHs]
        dsimp only [hfun]
        rw [← hcexp, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        congr 2
        have hexp_s : (Real.exp (u + s) : ℂ) = (a : ℂ) * (Real.exp u : ℂ) := by
          rw [Real.exp_add, Real.exp_log ha, mul_comm]; push_cast; rfl
        have hκ_id : star b + κ * (a : ℂ) = κ := by
          dsimp only [κ]
          have h1aC : (1 : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast h1a_pos.ne'
          push_cast; field_simp [h1aC]; ring
        rw [hexp_s, Complex.ofReal_add]
        calc -star b * (Real.exp u : ℂ) +
              (η * ((u : ℂ) + (s : ℂ)) - κ * ((a : ℂ) * (Real.exp u : ℂ)))
            = η * (s : ℂ) + (η * (u : ℂ) - (star b + κ * (a : ℂ)) * (Real.exp u : ℂ)) := by ring
          _ = η * (s : ℂ) + (η * (u : ℂ) - κ * (Real.exp u : ℂ)) := by rw [hκ_id]
      · -- Case `1 < a` (`s > 0`): show `lam` is an eigenvalue of `T`.
        have hs_pos : 0 < s := Real.log_pos ha_gt
        have ha1_pos : 0 < a - 1 := sub_pos.mpr ha_gt
        set κ : ℂ := b / ((a - 1 : ℝ) : ℂ)
        have hκ_re : 0 < κ.re := by
          simp only [κ, Complex.div_ofReal_re]
          exact div_pos hb ha1_pos
        set η : ℂ := (-((Real.log (‖lam‖ / c) : ℝ) : ℂ) -
          (Complex.arg lam : ℂ) * Complex.I) / (s : ℂ)
        have hη_re : 0 < η.re := by
          simp only [η, Complex.div_ofReal_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
            Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero]
          exact div_pos (neg_pos.mpr hlog_neg) hs_pos
        have hcexp : (c : ℂ) * Complex.exp (-η * (s : ℂ)) = lam := by
          have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
          have harg : -η * (s : ℂ) =
              ((Real.log (‖lam‖ / c) : ℝ) : ℂ) + (Complex.arg lam : ℂ) * Complex.I := by
            dsimp only [η]; field_simp [hsC]; ring
          rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hrat_pos, ← mul_assoc,
            ← Complex.ofReal_mul, mul_div_cancel₀ _ hc_pos.ne']
          exact Complex.norm_mul_exp_arg_mul_I lam
        let gfun : ℝ → ℂ := fun u ↦ Complex.exp (η * (u : ℂ) - κ * (Real.exp u : ℂ))
        have hmem := memLp_exp_sub_exp hη_re hκ_re
        let G : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp gfun
        refine mem_spectrum_of_eigenvector T lam (toLp_exp_sub_exp_ne_zero hη_re hκ_re) ?_
        apply Lp.ext
        have hshift : (fun u : ℝ ↦ (G : ℝ → ℂ) (u - s)) =ᵐ[volume] fun u ↦ gfun (u - s) :=
          hmem.coeFn_toLp.comp_tendsto
            (MeasureTheory.measurePreserving_sub_right volume s).quasiMeasurePreserving.tendsto_ae
        filter_upwards [realLineAffineOp_coeFn_ae hα ha hb.le G,
          Lp.coeFn_smul lam G, hmem.coeFn_toLp, hshift] with u hT hsmul hG hGs
        rw [hT, hsmul, Pi.smul_apply, smul_eq_mul, hG, hGs]
        dsimp only [gfun]
        rw [← hcexp, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        congr 2
        have hexp_s : (Real.exp (u - s) : ℂ) = (Real.exp u : ℂ) / (a : ℂ) := by
          rw [Real.exp_sub, Real.exp_log ha]; push_cast; rfl
        have hκ_id : (b + κ) / (a : ℂ) = κ := by
          dsimp only [κ]
          have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
          have ha1C : (a : ℂ) - 1 ≠ 0 := by exact_mod_cast ha1_pos.ne'
          push_cast; field_simp [haC, ha1C]; ring
        rw [hexp_s, Complex.ofReal_sub]
        calc -b * ((Real.exp u : ℂ) / (a : ℂ)) +
              (η * ((u : ℂ) - (s : ℂ)) - κ * ((Real.exp u : ℂ) / (a : ℂ)))
            = -η * (s : ℂ) + (η * (u : ℂ) - ((b + κ) / (a : ℂ)) * (Real.exp u : ℂ)) := by ring
          _ = -η * (s : ℂ) + (η * (u : ℂ) - κ * (Real.exp u : ℂ)) := by rw [hκ_id]
    by_cases hz0 : z = 0
    · subst hz0
      have hseq : ∀ n : ℕ, ((c / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ spectrum ℂ T := by
        intro n
        refine hopen _ ?_ ?_
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact div_lt_self hc_pos (by linarith)
      have htend_r : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have h2 : Tendsto (fun n : ℕ ↦ c * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))) atTop
            (nhds (c * 0)) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul c
        rw [mul_zero] at h2
        refine h2.congr fun n ↦ ?_
        push_cast; ring
      have htend : Tendsto (fun n : ℕ ↦ ((c / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (nhds 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp htend_r
      exact (spectrum.isClosed T).mem_of_tendsto htend (Eventually.of_forall hseq)
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hseq : ∀ n : ℕ, ((((n : ℝ) + 1) / ((n : ℝ) + 2) : ℝ) : ℂ) * z ∈ spectrum ℂ T := by
        intro n
        have hfac_pos : 0 < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
        have hfac_lt : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        refine hopen _ ?_ ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_pos.le]
          exact mul_pos hfac_pos hz_pos
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_pos.le]
          exact (mul_lt_of_lt_one_left hz_pos hfac_lt).trans_le hz
      have htend_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (nhds 1) := by
        have hsub : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop
            (nhds (1 - 0)) :=
          tendsto_const_nhds.sub
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
        rw [sub_zero] at hsub
        refine hsub.congr fun n ↦ ?_
        have hd : ((n : ℝ) + 2) ≠ 0 := by positivity
        push_cast
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
        field_simp [hd]; ring
      have htend : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1) / ((n : ℝ) + 2) : ℝ) : ℂ) * z)
          atTop (nhds z) := by
        simpa [Function.comp_def] using
          ((Complex.continuous_ofReal.tendsto 1).comp htend_r).mul_const z
      exact (spectrum.isClosed T).mem_of_tendsto htend (Eventually.of_forall hseq)

end HyperbolicSpectrum

/-! ### Section 4: Invertibility and Hyperbolicity Corollaries -/

section InvertibilityAndHyperbolicity

/-- Invertibility characterization (`main.tex:184`): an affine composition operator `C_{a w + b}`
(`a > 0`, `b.re ≥ 0`) on `HalfPlaneWeightedBergmanSpace α` is invertible if and only if
`b.re = 0`. -/
theorem isUnit_affineCompOp_iff {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) :
    IsUnit (affineCompOp hα ha hb) ↔ b.re = 0 := by
  constructor
  · intro hunit
    by_contra hbne
    have hbpos : 0 < b.re := lt_of_le_of_ne hb (Ne.symm hbne)
    have h0mem : (0 : ℂ) ∈ spectrum ℂ (affineCompOp hα ha hb) := by
      by_cases ha1 : a = 1
      · subst ha1
        rw [spectrum_parabolic_pos_re hα hbpos]
        exact Or.inr (Set.mem_singleton 0)
      · rw [spectrum_hyperbolic_pos_re hα ha ha1 hbpos]
        simp only [Set.mem_ofPred_eq, norm_zero]
        exact Real.rpow_nonneg ha.le _
    rw [spectrum.mem_iff] at h0mem
    have hneg : algebraMap ℂ _ (0 : ℂ) - affineCompOp hα ha hb = -affineCompOp hα ha hb := by simp
    rw [hneg] at h0mem
    exact h0mem hunit.neg
  · intro hb0
    let e := affineCompEquiv hα ha hb0
    refine ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap,
        ContinuousLinearMap.ext e.apply_symm_apply,
        ContinuousLinearMap.ext e.symm_apply_apply⟩,
      affineCompEquiv_toContinuousLinearMap hα ha hb0⟩

/-- Hyperbolicity characterization of affine composition operators on
`HalfPlaneWeightedBergmanSpace α`: `C_{a w + b}` is hyperbolic (its spectrum is disjoint from the
unit circle) if and only if either `a ∈ (0, 1)` and `b.re = 0`, or `1 < a`. -/
theorem isHyperbolicOperator_affineCompOp_iff {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) :
    IsHyperbolicOperator (affineCompOp hα ha hb) ↔
      (a ∈ Set.Ioo (0 : ℝ) 1 ∧ b.re = 0) ∨ 1 < a := by
  rw [isHyperbolicOperator_iff, Set.disjoint_left]
  have hexp_neg : -((α + 2) / 2) < 0 := by linarith
  rcases lt_trichotomy a 1 with ha_lt | rfl | ha_gt
  · have hc_gt : 1 < a ^ (-((α + 2) / 2)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg ha ha_lt hexp_neg
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · have hb0' : b.re = 0 := hb0.symm
      rw [spectrum_hyperbolic_imag hα ha ha_lt.ne hb0']
      exact ⟨fun _ ↦ Or.inl ⟨⟨ha, ha_lt⟩, hb0'⟩,
        fun _ z hz h1 ↦ by simp only [Set.mem_ofPred_eq] at hz h1; linarith⟩
    · rw [spectrum_hyperbolic_pos_re hα ha ha_lt.ne hbpos]
      constructor
      · intro hdisj; exfalso
        exact hdisj (by simp [hc_gt.le] : (1 : ℂ) ∈ {z : ℂ | ‖z‖ ≤ a ^ (-((α + 2) / 2))})
          (by simp : (1 : ℂ) ∈ {z : ℂ | ‖z‖ = 1})
      · rintro (⟨_, hb0⟩ | hgt) <;> linarith
  · constructor
    · intro hdisj; exfalso
      rcases eq_or_lt_of_le hb with hb0 | hbpos
      · have hb0' : b.re = 0 := hb0.symm
        by_cases hbzero : b = 0
        · subst hbzero
          have hid : affineCompOp hα zero_lt_one hb = 1 := by
            ext f w hw
            rw [affineCompOp_apply hα zero_lt_one hb f hw]; simp
          have h1mem : (1 : ℂ) ∈ spectrum ℂ (affineCompOp hα zero_lt_one hb) := by
            rw [hid, spectrum.mem_iff]
            have hzero : algebraMap ℂ _ (1 : ℂ) -
                (1 : Complex.HalfPlaneWeightedBergmanSpace α →L[ℂ]
                  Complex.HalfPlaneWeightedBergmanSpace α) = 0 := by
              simp [Algebra.algebraMap_eq_smul_one]
            rw [hzero]
            have : Nontrivial (Complex.HalfPlaneWeightedBergmanSpace α) :=
              Complex.HalfPlaneWeightedBergmanSpace.nontrivial_of_neg_one_lt hα
            rintro ⟨u, hu⟩
            have h01 : (0 : Complex.HalfPlaneWeightedBergmanSpace α →L[ℂ]
                Complex.HalfPlaneWeightedBergmanSpace α) = 1 := by
              have h := congrArg (fun x : Complex.HalfPlaneWeightedBergmanSpace α →L[ℂ]
                Complex.HalfPlaneWeightedBergmanSpace α ↦ x * (↑u⁻¹ : _)) hu
              simpa [Units.mul_inv] using h.symm
            obtain ⟨f, hf⟩ := exists_ne (0 : Complex.HalfPlaneWeightedBergmanSpace α)
            exact hf (congrArg (fun T : Complex.HalfPlaneWeightedBergmanSpace α →L[ℂ]
                Complex.HalfPlaneWeightedBergmanSpace α ↦ T f) h01).symm
          exact hdisj h1mem (by simp : (1 : ℂ) ∈ {z : ℂ | ‖z‖ = 1})
        · rw [spectrum_parabolic_imag hα hb0' hbzero] at hdisj
          exact hdisj (by simp : (1 : ℂ) ∈ {z : ℂ | ‖z‖ = 1})
            (by simp : (1 : ℂ) ∈ {z : ℂ | ‖z‖ = 1})
      · rw [spectrum_parabolic_pos_re hα hbpos] at hdisj
        exact hdisj (Or.inl ⟨0, le_rfl, by simp⟩) (by simp : (1 : ℂ) ∈ {z : ℂ | ‖z‖ = 1})
    · rintro (⟨hIoo, _⟩ | hgt)
      · exact (lt_irrefl 1 hIoo.2).elim
      · exact (lt_irrefl 1 hgt).elim
  · have hc_lt : a ^ (-((α + 2) / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha_gt hexp_neg
    refine ⟨fun _ ↦ Or.inr ha_gt, fun _ z hz h1 ↦ ?_⟩
    simp only [Set.mem_ofPred_eq] at h1
    have hle := (norm_le_of_mem_spectrum hz).trans (opNorm_affineCompOp_le hα ha hb)
    linarith

end InvertibilityAndHyperbolicity

/-! ### Section 5: Proposition 3.7 — Normality and Unitarity -/

section NormalityAndUnitarity

private lemma adjoint_affineCompOp_laplaceEquiv {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    ContinuousLinearMap.adjoint (affineCompOp hα ha hb)
        (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F) =
      Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα
        (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb) F) := by
  refine ext_inner_right ℂ fun g ↦ ?_
  set G : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) :=
    (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).symm g
  have hg : g = Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα G := by simp [G]
  rw [hg, ContinuousLinearMap.adjoint_inner_left, affineCompOp_laplaceEquiv,
    Complex.HalfPlaneWeightedBergmanSpace.inner_laplaceEquiv,
    Complex.HalfPlaneWeightedBergmanSpace.inner_laplaceEquiv,
    ContinuousLinearMap.adjoint_inner_left]

private lemma laplaceAffineOp_comp_adjoint_coeFn_ae {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    (((laplaceAffineOp hα ha hb).comp
        (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb)) F :
        Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) : ℝ → ℂ) =ᵐ[Complex.bergmanLaplaceMeasure α]
      fun t ↦ ((a ^ (-(α + 2)) : ℝ) : ℂ) *
        Complex.exp ((-2 * b.re * t / a : ℝ) : ℂ) * (F : ℝ → ℂ) t := by
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ t / a)
      (Complex.bergmanLaplaceMeasure α) (Complex.bergmanLaplaceMeasure α) := by
    rw [show (fun t : ℝ ↦ t / a) = fun t : ℝ ↦ a⁻¹ * t by ext t; ring]
    exact quasiMeasurePreserving_mul_left_bergmanLaplace_local hα (inv_pos.mpr ha)
  have hadj_comp : ∀ᵐ t ∂Complex.bergmanLaplaceMeasure α,
      (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb) F : ℝ → ℂ) (t / a) =
        ((a ^ (-(α + 1)) : ℝ) : ℂ) * Complex.exp (-star b * ((t / a : ℝ) : ℂ)) *
          (F : ℝ → ℂ) (a * (t / a)) :=
    (laplaceAffineOp_adjoint_coeFn_ae hα ha hb F).comp_tendsto hqmp.tendsto_ae
  filter_upwards [laplaceAffineOp_coeFn_ae hα ha hb
    (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb) F), hadj_comp] with t ht1 ht2
  change (laplaceAffineOp hα ha hb
    (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb) F) : ℝ → ℂ) t = _
  rw [ht1, ht2, mul_div_cancel₀ _ ha.ne']
  have hpow : a⁻¹ * a ^ (-(α + 1)) = a ^ (-(α + 2)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 1; ring
  have hpowC : ((a⁻¹ : ℝ) : ℂ) * ((a ^ (-(α + 1)) : ℝ) : ℂ) = ((a ^ (-(α + 2)) : ℝ) : ℂ) := by
    exact_mod_cast hpow
  have hexp : Complex.exp (-b * (t : ℂ) / (a : ℂ)) * Complex.exp (-star b * ((t / a : ℝ) : ℂ)) =
      Complex.exp ((-2 * b.re * t / a : ℝ) : ℂ) := by
    rw [← Complex.exp_add]; congr 1
    have hsum : b + star b = (2 * b.re : ℝ) := by apply Complex.ext <;> simp; ring
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    calc -b * (t : ℂ) / (a : ℂ) + -star b * ((t / a : ℝ) : ℂ)
        = -(b + star b) * (t : ℂ) / (a : ℂ) := by push_cast; field_simp [haC]; ring
      _ = -((2 * b.re : ℝ) : ℂ) * (t : ℂ) / (a : ℂ) := by rw [hsum]
      _ = ((-2 * b.re * t / a : ℝ) : ℂ) := by push_cast; ring
  calc ((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * (t : ℂ) / (a : ℂ)) *
        (((a ^ (-(α + 1)) : ℝ) : ℂ) * Complex.exp (-star b * ((t / a : ℝ) : ℂ)) * (F : ℝ → ℂ) t)
      = (((a⁻¹ : ℝ) : ℂ) * ((a ^ (-(α + 1)) : ℝ) : ℂ)) *
          (Complex.exp (-b * (t : ℂ) / (a : ℂ)) * Complex.exp (-star b * ((t / a : ℝ) : ℂ))) *
          (F : ℝ → ℂ) t := by ring
    _ = ((a ^ (-(α + 2)) : ℝ) : ℂ) * Complex.exp ((-2 * b.re * t / a : ℝ) : ℂ) *
          (F : ℝ → ℂ) t := by rw [hpowC, hexp]

private lemma adjoint_comp_laplaceAffineOp_coeFn_ae {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) (F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) :
    (((ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb)).comp
        (laplaceAffineOp hα ha hb) F :
        Lp ℂ 2 (Complex.bergmanLaplaceMeasure α)) : ℝ → ℂ) =ᵐ[Complex.bergmanLaplaceMeasure α]
      fun t ↦ ((a ^ (-(α + 2)) : ℝ) : ℂ) *
        Complex.exp ((-2 * b.re * t : ℝ) : ℂ) * (F : ℝ → ℂ) t := by
  have hop_comp : ∀ᵐ t ∂Complex.bergmanLaplaceMeasure α,
      (laplaceAffineOp hα ha hb F : ℝ → ℂ) (a * t) =
        ((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * ((a * t : ℝ) : ℂ) / (a : ℂ)) *
          (F : ℝ → ℂ) ((a * t) / a) :=
    (laplaceAffineOp_coeFn_ae hα ha hb F).comp_tendsto
      (quasiMeasurePreserving_mul_left_bergmanLaplace_local hα ha).tendsto_ae
  filter_upwards [laplaceAffineOp_adjoint_coeFn_ae hα ha hb (laplaceAffineOp hα ha hb F),
    hop_comp] with t ht1 ht2
  change (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb)
    (laplaceAffineOp hα ha hb F) : ℝ → ℂ) t = _
  rw [ht1, ht2, mul_div_cancel_left₀ t ha.ne']
  have hpow : a ^ (-(α + 1)) * a⁻¹ = a ^ (-(α + 2)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 1; ring
  have hpowC : ((a ^ (-(α + 1)) : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) = ((a ^ (-(α + 2)) : ℝ) : ℂ) := by
    exact_mod_cast hpow
  have hexp : Complex.exp (-star b * (t : ℂ)) * Complex.exp (-b * ((a * t : ℝ) : ℂ) / (a : ℂ)) =
      Complex.exp ((-2 * b.re * t : ℝ) : ℂ) := by
    rw [← Complex.exp_add]; congr 1
    have hsum : star b + b = (2 * b.re : ℝ) := by apply Complex.ext <;> simp; ring
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    calc -star b * (t : ℂ) + -b * ((a * t : ℝ) : ℂ) / (a : ℂ)
        = -(star b + b) * (t : ℂ) := by push_cast; field_simp [haC]; ring
      _ = -((2 * b.re : ℝ) : ℂ) * (t : ℂ) := by rw [hsum]
      _ = ((-2 * b.re * t : ℝ) : ℂ) := by push_cast; ring
  calc ((a ^ (-(α + 1)) : ℝ) : ℂ) * Complex.exp (-star b * (t : ℂ)) *
        (((a⁻¹ : ℝ) : ℂ) * Complex.exp (-b * ((a * t : ℝ) : ℂ) / (a : ℂ)) * (F : ℝ → ℂ) t)
      = (((a ^ (-(α + 1)) : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (-star b * (t : ℂ)) * Complex.exp (-b * ((a * t : ℝ) : ℂ) / (a : ℂ))) *
          (F : ℝ → ℂ) t := by ring
    _ = ((a ^ (-(α + 2)) : ℝ) : ℂ) * Complex.exp ((-2 * b.re * t : ℝ) : ℂ) *
          (F : ℝ → ℂ) t := by rw [hpowC, hexp]

/-- Proposition 3.7 (`\label{normal}`, `main.tex:351-370`): an affine composition operator
`C_{a w + b}` (`a > 0`, `b.re ≥ 0`) on `HalfPlaneWeightedBergmanSpace α` is normal
(`C_φ^* ∘ C_φ = C_φ ∘ C_φ^*`) if and only if `a = 1` or `b.re = 0`. -/
theorem isNormal_affineCompOp_iff {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) :
    (ContinuousLinearMap.adjoint (affineCompOp hα ha hb)).comp (affineCompOp hα ha hb) =
      (affineCompOp hα ha hb).comp (ContinuousLinearMap.adjoint (affineCompOp hα ha hb)) ↔
      a = 1 ∨ b.re = 0 := by
  have hconj_iff :
      (ContinuousLinearMap.adjoint (affineCompOp hα ha hb)).comp (affineCompOp hα ha hb) =
        (affineCompOp hα ha hb).comp (ContinuousLinearMap.adjoint (affineCompOp hα ha hb)) ↔
      (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb)).comp (laplaceAffineOp hα ha hb) =
        (laplaceAffineOp hα ha hb).comp
          (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb)) := by
    constructor
    · intro h
      apply ContinuousLinearMap.ext; intro F
      apply (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).injective
      have hF := congrArg (fun T : Complex.HalfPlaneWeightedBergmanSpace α →L[ℂ]
          Complex.HalfPlaneWeightedBergmanSpace α ↦
          T (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F)) h
      simp only [ContinuousLinearMap.comp_apply, affineCompOp_laplaceEquiv,
        adjoint_affineCompOp_laplaceEquiv] at hF ⊢
      exact hF
    · intro h
      apply ContinuousLinearMap.ext; intro f
      set F := (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).symm f
      have hf : f = Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F := by simp [F]
      rw [hf]
      simp only [ContinuousLinearMap.comp_apply, affineCompOp_laplaceEquiv,
        adjoint_affineCompOp_laplaceEquiv]
      have hF := congrArg (fun T : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) →L[ℂ]
          Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) ↦ T F) h
      simp only [ContinuousLinearMap.comp_apply] at hF
      exact congrArg (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα) hF
  rw [hconj_iff]
  constructor
  · intro hnorm
    let f : ℝ → ℂ := Set.indicator (Ioo 1 2) (fun _ ↦ 1)
    have hmem := memLp_indicator_Ioo_bergmanLaplace hα zero_lt_one (d := 2)
    let F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α) := hmem.toLp f
    have hF_eq :
        ((ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb)).comp
          (laplaceAffineOp hα ha hb)) F =
        ((laplaceAffineOp hα ha hb).comp
          (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb))) F := by rw [hnorm]
    have hae : ∀ᵐ t ∂Complex.bergmanLaplaceMeasure α,
        ((a ^ (-(α + 2)) : ℝ) : ℂ) * Complex.exp ((-2 * b.re * t : ℝ) : ℂ) * f t =
          ((a ^ (-(α + 2)) : ℝ) : ℂ) * Complex.exp ((-2 * b.re * t / a : ℝ) : ℂ) * f t := by
      filter_upwards [adjoint_comp_laplaceAffineOp_coeFn_ae hα ha hb F,
        laplaceAffineOp_comp_adjoint_coeFn_ae hα ha hb F, hmem.coeFn_toLp] with t ht1 ht2 hFt
      change (F : ℝ → ℂ) t = f t at hFt
      rw [← hFt, ← ht1, ← ht2, hF_eq]
    have hae_vol := (Complex.ae_eq_bergmanLaplaceMeasure_iff hα).mp hae
    have hpos : (0 : ℝ≥0∞) < (volume.restrict (Ioi (0 : ℝ))) (Ioo 1 2) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (fun (t : ℝ) (ht : t ∈ Ioo (1 : ℝ) 2) ↦ zero_lt_one.trans ht.1),
        Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    have hexists : ∃ t ∈ Ioo (1 : ℝ) 2,
        ((a ^ (-(α + 2)) : ℝ) : ℂ) * Complex.exp ((-2 * b.re * t : ℝ) : ℂ) * f t =
          ((a ^ (-(α + 2)) : ℝ) : ℂ) * Complex.exp ((-2 * b.re * t / a : ℝ) : ℂ) * f t := by
      by_contra hnone
      push Not at hnone
      have hnotmem : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∉ Ioo (1 : ℝ) 2 := by
        filter_upwards [hae_vol] with t ht htin
        exact hnone t htin ht
      exact hpos.ne' (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnotmem)
    obtain ⟨t, ht_mem, ht_eq⟩ := hexists
    have hft : f t = 1 := Set.indicator_of_mem ht_mem _
    rw [hft, mul_one, mul_one] at ht_eq
    have hexp_eq := mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha _).ne') ht_eq
    have hre_eq : Real.exp (-2 * b.re * t) = Real.exp (-2 * b.re * t / a) := by
      have h := congrArg Complex.re hexp_eq
      rwa [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_re] at h
    have hlin : -2 * b.re * t = -2 * b.re * t / a := Real.exp_injective hre_eq
    have ht_pos : 0 < t := zero_lt_one.trans ht_mem.1
    have hmul : b.re * (a - 1) = 0 := by
      have h1 : -2 * b.re * t * a = -2 * b.re * t := by
        have := congrArg (· * a) hlin
        rwa [div_mul_cancel₀ _ ha.ne'] at this
      exact (mul_eq_zero.mp (show (-2 * t) * (b.re * (a - 1)) = 0 by linarith)).resolve_left
        (by linarith)
    rcases mul_eq_zero.mp hmul with hb0 | ha1
    · exact Or.inr hb0
    · exact Or.inl (sub_eq_zero.mp ha1)
  · intro h
    apply ContinuousLinearMap.ext; intro F; apply Lp.ext
    filter_upwards [adjoint_comp_laplaceAffineOp_coeFn_ae hα ha hb F,
      laplaceAffineOp_comp_adjoint_coeFn_ae hα ha hb F] with t ht1 ht2
    rw [ht1, ht2]
    rcases h with rfl | hb0
    · simp
    · simp [hb0]

/-- Proposition 3.7 (`\label{normal}`, `main.tex:351-370`) stated via Mathlib's `IsStarNormal`:
`IsStarNormal (affineCompOp hα ha hb) ↔ a = 1 ∨ b.re = 0`. -/
theorem isStarNormal_affineCompOp_iff {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 ≤ b.re) :
    IsStarNormal (affineCompOp hα ha hb) ↔ a = 1 ∨ b.re = 0 := by
  rw [← isNormal_affineCompOp_iff hα ha hb]
  exact ⟨fun h ↦ h.star_comm_self, fun h ↦ ⟨h⟩⟩

/-- Unitarity of parabolic vertical-translation composition operators (`a = 1`, `b.re = 0`, used in
Proposition 3.5, `main.tex:321`): both `C_φ^* ∘ C_φ = 1` and `C_φ ∘ C_φ^* = 1`. -/
theorem isUnitary_affineCompOp_of_eq_one_re_zero {α : ℝ} (hα : -1 < α) {a : ℝ} {b : ℂ}
    (ha : 0 < a) (hb : 0 ≤ b.re) (ha1 : a = 1) (hb0 : b.re = 0) :
    (ContinuousLinearMap.adjoint (affineCompOp hα ha hb)).comp (affineCompOp hα ha hb) = 1 ∧
      (affineCompOp hα ha hb).comp (ContinuousLinearMap.adjoint (affineCompOp hα ha hb)) = 1 := by
  subst ha1
  have h1 : ∀ F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α),
      (ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb))
        ((laplaceAffineOp hα ha hb) F) = F := by
    intro F
    apply Lp.ext
    filter_upwards [adjoint_comp_laplaceAffineOp_coeFn_ae hα ha hb F] with t ht
    simpa [hb0] using ht
  have h2 : ∀ F : Lp ℂ 2 (Complex.bergmanLaplaceMeasure α),
      (laplaceAffineOp hα ha hb)
        ((ContinuousLinearMap.adjoint (laplaceAffineOp hα ha hb)) F) = F := by
    intro F
    apply Lp.ext
    filter_upwards [laplaceAffineOp_comp_adjoint_coeFn_ae hα ha hb F] with t ht
    simpa [hb0] using ht
  constructor
  · apply ContinuousLinearMap.ext; intro f
    set F := (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).symm f
    have hf : f = Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F := by simp [F]
    rw [hf]
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self,
      affineCompOp_laplaceEquiv, adjoint_affineCompOp_laplaceEquiv]
    exact congrArg (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα) (h1 F)
  · apply ContinuousLinearMap.ext; intro f
    set F := (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα).symm f
    have hf : f = Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα F := by simp [F]
    rw [hf]
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self,
      affineCompOp_laplaceEquiv, adjoint_affineCompOp_laplaceEquiv]
    exact congrArg (Complex.HalfPlaneWeightedBergmanSpace.laplaceEquiv hα) (h2 F)

end NormalityAndUnitarity

end

end

end Papers.arxiv_2506_15822
