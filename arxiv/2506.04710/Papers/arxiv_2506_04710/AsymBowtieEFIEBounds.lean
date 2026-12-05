module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Åkerstedt, Harald Hultin, B. L. G.
   Jonsson, "An Array Decomposition Method for Finite Arrays with Electrically Connected
   Elements for fast Toeplitz Solvers", arXiv:2506.04710 (v1), https://arxiv.org/abs/2506.04710,
   DOI: https://doi.org/10.1109/TAP.2025.3634975. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04710.EFIE
public import Papers.arxiv_2506_04710.AsymBowtieGeometry

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EFIE Surface Integral Bounds on Asymmetric Bowtie Array Elements

This module proves quantitative norm and imaginary-part estimates for Electric Field Integral
Equation (EFIE) Method of Moments impedance integrals between translated copies of `asymBowtieRWG`
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.04710».asymBowtie_z10_1_norm_lt`: upper bound `‖Z_{10, 1}‖ < 1 / 100000`
  for the displaced top-margin to interior element pair `(top 1, elem 0 0)` at `k = 1 / 10000`,
  `η = 1`.
* `Papers.«arxiv-2506.04710».asymBowtie_z9_1_im_lt`: strict imaginary-part separation
  `Im(Z_{9, 1}) < -1 / 10000` for the vertically adjacent pair `(top 0, elem 0 0)` at
  `k = 1 / 10000`, `η = 1`.

## Source correspondence

* Analytical EFIE surface integral estimates supporting the counterexample to `eq:submatrixB34`
  (Eq. (15), Section II.C) of Åkerstedt, Hultin, and Jonsson (`arXiv:2506.04710v1`).
-/

open MeasureTheory
open scoped Matrix RealInnerProductSpace

public section

namespace Papers.arxiv_2506_04710

private abbrev ltTop := euclideanHausdorffMeasure_closedInterior_lt_top

private lemma affineIndependent_three_of_coords'' {p0 p1 p2 : Point3}
    (h01_0 : (p1 -ᵥ p0) 0 ≠ 0) (h01_1 : (p1 -ᵥ p0) 1 = 0) (h02_1 : (p2 -ᵥ p0) 1 ≠ 0) :
    AffineIndependent ℝ ![p0, p1, p2] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have h0 := congrArg (· (0 : Fin 3)) hg
  have h1 := congrArg (· (1 : Fin 3)) hg
  simp only [PiLp.zero_apply, huniv,
    Finset.sum_pair (by decide : (⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }) ≠ ⟨2, by decide⟩),
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at h0 h1
  rw [h01_1, mul_zero, zero_add] at h1
  have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right h02_1
  rw [hg2, zero_mul, add_zero] at h0
  have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp h0).resolve_right h01_0
  fin_cases i <;> assumption

private lemma affineIndependent_three_of_coords_y' {p0 p1 p2 : Point3}
    (h01_0 : (p1 -ᵥ p0) 0 = 0) (h01_1 : (p1 -ᵥ p0) 1 ≠ 0) (h02_0 : (p2 -ᵥ p0) 0 ≠ 0) :
    AffineIndependent ℝ ![p0, p1, p2] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have h0 := congrArg (· (0 : Fin 3)) hg
  have h1 := congrArg (· (1 : Fin 3)) hg
  simp only [PiLp.zero_apply, huniv,
    Finset.sum_pair (by decide : (⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }) ≠ ⟨2, by decide⟩),
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at h0 h1
  rw [h01_0, mul_zero, zero_add] at h0
  have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h0).resolve_right h02_0
  rw [hg2, zero_mul, add_zero] at h1
  have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right h01_1
  fin_cases i <;> assumption

private lemma translateRWG_add' (d₁ d₂ : Point3) (e : RWGElement) :
    translateRWG d₁ (translateRWG d₂ e) = translateRWG (d₁ + d₂) e := by
  ext i <;> simp [add_assoc]

private lemma norm_helmholtzGreen (k : ℝ) (r r' : Point3) :
    ‖helmholtzGreen k r r'‖ = 1 / (4 * Real.pi * ‖r - r'‖) := by
  have hnn : 0 ≤ 4 * Real.pi * ‖r - r'‖ := by positivity
  rw [helmholtzGreen_def, norm_div,
    show -Complex.I * (k : ℂ) * (‖r - r'‖ : ℂ) = (((-(k * ‖r - r'‖) : ℝ) : ℂ)) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I,
    show (4 * (Real.pi : ℂ) * (‖r - r'‖ : ℂ)) = ((4 * Real.pi * ‖r - r'‖ : ℝ) : ℂ) by
      push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg hnn]

/-- Strict norm upper bound `‖Z_{10, 1}‖ < 1 / 100000` for the separated pair
`(translateRWG !₂[10000, 1, 0] asymBowtieRWG, asymBowtieRWG)` at `k = 1 / 10000`, `η = 1`. -/
theorem asymBowtie_z10_1_norm_lt :
    ‖efieImpedance (1 / 10000) 1 (translateRWG !₂[10000, 1, 0] asymBowtieRWG) asymBowtieRWG‖ <
      1 / 100000 := by
  set d : Point3 := !₂[10000, 1, 0]
  set em : RWGElement := translateRWG d asymBowtieRWG
  set en : RWGElement := asymBowtieRWG
  have hdist : ∀ r ∈ em.support, ∀ r' ∈ en.support, 8999 ≤ ‖r - r'‖ := by
    intro r hr r' hr'
    rw [translateRWG_support] at hr
    rcases hr with ⟨x, hx, rfl⟩
    obtain ⟨hx0, _, _⟩ := asymBowtie_mem_support hx
    obtain ⟨hr'0, _, _⟩ := asymBowtie_mem_support hr'
    have h0 : 8999 ≤ (d + x - r') 0 := by
      have hd0 : d 0 = 10000 := rfl
      simp only [PiLp.sub_apply, PiLp.add_apply, hd0]
      linarith [hx0.1, hr'0.2]
    exact le_trans h0 (le_trans (le_abs_self _) (PiLp.norm_apply_le (d + x - r') 0))
  have hdisj : Disjoint em.support en.support := by
    rw [Set.disjoint_left]
    intro r hr1 hr2
    have h8999 := hdist r hr1 r hr2
    rw [sub_self, norm_zero] at h8999
    linarith
  have hker_le : ∀ r ∈ em.support, ∀ r' ∈ en.support,
      ‖efieKernel (1 / 10000) 1 em en r r'‖ ≤
        (10000 * |en.div r'| * |em.div r| + 4 / 10000) / 107988 := by
    intro r hr r' hr'
    have h8999 := hdist r hr r' hr'
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hgreen : ‖helmholtzGreen (1 / 10000) r r'‖ ≤ 1 / 107988 := by
      rw [norm_helmholtzGreen]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    rw [efieKernel_def]
    have hc1 : ‖-(Complex.I * ((1 : ℝ) : ℂ) / ((1 / 10000 : ℝ) : ℂ))‖ = 10000 := by
      simp [Complex.norm_I]
    have hc2 : ‖Complex.I * ((1 / 10000 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)‖ = 1 / 10000 := by
      simp [Complex.norm_I]
    have hinner : |⟪en.eval r', em.eval r⟫| ≤ 2 * 2 := le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul (asymBowtie_norm_eval_le r') (translate_asymBowtie_eval_le d r)
        (norm_nonneg _) (by norm_num))
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hc1, hc2]
    have h1 : 10000 * |en.div r'| * ‖helmholtzGreen (1 / 10000) r r'‖ * |em.div r| ≤
        10000 * |en.div r'| * (1 / 107988) * |em.div r| := by gcongr
    have h2 : (1 / 10000 : ℝ) * ‖helmholtzGreen (1 / 10000) r r'‖ * |⟪en.eval r', em.eval r⟫| ≤
        (1 / 10000 : ℝ) * (1 / 107988) * (2 * 2) := by gcongr
    have hsum : 10000 * |en.div r'| * (1 / 107988) * |em.div r| +
        (1 / 10000 : ℝ) * (1 / 107988) * (2 * 2) =
        (10000 * |en.div r'| * |em.div r| + 4 / 10000) / 107988 := by ring
    linarith [add_le_add h1 h2, hsum]
  have hdiv_m_le : ∀ r, |em.div r| ≤ 2000 := fun r ↦ by
    rw [show r = d + (r - d) from (add_sub_cancel d r).symm, translateRWG_div]
    exact asymBowtie_abs_div_le (r - d)
  have hdiv_m_plus : ∀ r ∈ em.triPlus.closedInterior, |em.div r| = 1 / 500 := fun r hr ↦ by
    rw [translate_asymBowtie_div_plus hr]
    norm_num
  have hdiv_n_plus : ∀ r' ∈ en.triPlus.closedInterior, |en.div r'| = 1 / 500 := fun r' hr' ↦ by
    rw [asymBowtieRWG.div_of_mem_triPlus hr', asymBowtieRWG_edgeLength, asymBowtieRWG_areaPlus]
    norm_num
  have hvol_mp : μHE[2].real em.triPlus.closedInterior = 1 / 2 := by
    rw [← Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      translateRWG_triPlus, translateTri_volume, asymBowtieRWG_areaPlus]
  have hvol_mm : μHE[2].real em.triMinus.closedInterior = 1 / 2000000 := by
    rw [← Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      translateRWG_triMinus, translateTri_volume, asymBowtieRWG_areaMinus]
  have hvol_np : μHE[2].real en.triPlus.closedInterior = 1 / 2 := by
    rw [← Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      asymBowtieRWG_areaPlus]
  have hvol_nm : μHE[2].real en.triMinus.closedInterior = 1 / 2000000 := by
    rw [← Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      asymBowtieRWG_areaMinus]
  have hbound : ∀ {Tm Tn : Set Point3} (hTm : μHE[2] Tm < ⊤) (hTn : μHE[2] Tn < ⊤)
      {Dm Dn : ℝ}, (∀ r ∈ Tm, |em.div r| ≤ Dm) → (∀ r' ∈ Tn, |en.div r'| ≤ Dn) →
      Tm ⊆ em.support → Tn ⊆ en.support →
      (10000 * Dn * Dm + 4 / 10000) / 107988 * μHE[2].real Tm * μHE[2].real Tn ≤ 1 / 1000000 →
      ‖triPairImpedance (1 / 10000) 1 em en Tm Tn‖ ≤ 1 / 1000000 := by
    intro Tm Tn hTm hTn Dm Dn hDm hDn hTmS hTnS hnum
    refine (norm_setIntegral_le_of_norm_le_const hTn fun r' hr' ↦
      norm_setIntegral_le_of_norm_le_const hTm fun r hr ↦
        (hker_le r (hTmS hr) r' (hTnS hr')).trans ?_).trans hnum
    have h1 := hDm r hr
    have h2 := hDn r' hr'
    have hDn_nn : 0 ≤ Dn := (abs_nonneg _).trans h2
    gcongr
  have hpp := hbound (ltTop _) (ltTop _) (fun r hr ↦ (hdiv_m_plus r hr).le)
    (fun r' hr' ↦ (hdiv_n_plus r' hr').le) Set.subset_union_left Set.subset_union_left
    (by rw [hvol_mp, hvol_np]; norm_num)
  have hpm := hbound (ltTop _) (ltTop _) (fun r hr ↦ (hdiv_m_plus r hr).le)
    (fun r' _ ↦ asymBowtie_abs_div_le r') Set.subset_union_left Set.subset_union_right
    (by rw [hvol_mp, hvol_nm]; norm_num)
  have hmp := hbound (ltTop _) (ltTop _) (fun r _ ↦ hdiv_m_le r)
    (fun r' hr' ↦ (hdiv_n_plus r' hr').le) Set.subset_union_right Set.subset_union_left
    (by rw [hvol_mm, hvol_np]; norm_num)
  have hmm := hbound (ltTop _) (ltTop _) (fun r _ ↦ hdiv_m_le r)
    (fun r' _ ↦ asymBowtie_abs_div_le r') Set.subset_union_right Set.subset_union_right
    (by rw [hvol_mm, hvol_nm]; norm_num)
  rw [efieImpedance_eq_sum_triPairs_of_disjoint (1 / 10000) 1 em en hdisj]
  set Zp := triPairImpedance (1 / 10000) 1 em en
  have h123 : ‖Zp em.triPlus.closedInterior en.triPlus.closedInterior +
      Zp em.triPlus.closedInterior en.triMinus.closedInterior +
      Zp em.triMinus.closedInterior en.triPlus.closedInterior‖ ≤
      ‖Zp em.triPlus.closedInterior en.triPlus.closedInterior‖ +
      ‖Zp em.triPlus.closedInterior en.triMinus.closedInterior‖ +
      ‖Zp em.triMinus.closedInterior en.triPlus.closedInterior‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have h1234 : ‖Zp em.triPlus.closedInterior en.triPlus.closedInterior +
      Zp em.triPlus.closedInterior en.triMinus.closedInterior +
      Zp em.triMinus.closedInterior en.triPlus.closedInterior +
      Zp em.triMinus.closedInterior en.triMinus.closedInterior‖ ≤
      ‖Zp em.triPlus.closedInterior en.triPlus.closedInterior‖ +
      ‖Zp em.triPlus.closedInterior en.triMinus.closedInterior‖ +
      ‖Zp em.triMinus.closedInterior en.triPlus.closedInterior‖ +
      ‖Zp em.triMinus.closedInterior en.triMinus.closedInterior‖ :=
    (norm_add_le _ _).trans (by gcongr)
  linarith

private lemma efieKernel_im_eq (k η : ℝ) (em en : RWGElement) (r r' : Point3) :
    (efieKernel k η em en r r').im =
      (-(η / k) * en.div r' * em.div r + (k * η) * ⟪en.eval r', em.eval r⟫) *
        (Real.cos (k * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖)) := by
  rw [efieKernel_def, helmholtzGreen_def]
  set R : ℝ := ‖r - r'‖
  have hexp : Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) =
      (Real.cos (k * R) : ℂ) - (Real.sin (k * R) : ℂ) * Complex.I := by
    rw [show -Complex.I * (k : ℂ) * (R : ℂ) = (((-(k * R) : ℝ) : ℂ)) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
    simp [sub_eq_add_neg]
  rw [hexp]
  set d : ℝ := 4 * Real.pi * R
  have hden : (4 * (Real.pi : ℂ) * (R : ℂ)) = (d : ℂ) := by
    dsimp [d]; push_cast; ring
  rw [hden]
  have h1 : (-(Complex.I * (η : ℂ) / (k : ℂ)) * (en.div r' : ℂ) *
      (((Real.cos (k * R) : ℂ) - (Real.sin (k * R) : ℂ) * Complex.I) / (d : ℂ)) *
      (em.div r : ℂ)) =
      (((-(η / k) * en.div r' * em.div r * (Real.sin (k * R) / d) : ℝ) : ℂ) +
       (((-(η / k) * en.div r' * em.div r * (Real.cos (k * R) / d) : ℝ) : ℂ)) * Complex.I) := by
    push_cast; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring_nf; rw [Complex.I_sq]; ring
  have h2 : ((Complex.I * (k : ℂ) * (η : ℂ)) *
      (((Real.cos (k * R) : ℂ) - (Real.sin (k * R) : ℂ) * Complex.I) / (d : ℂ)) *
      (⟪en.eval r', em.eval r⟫ : ℂ)) =
      ((((k * η * ⟪en.eval r', em.eval r⟫ * (Real.sin (k * R) / d) : ℝ) : ℂ) +
       (((k * η * ⟪en.eval r', em.eval r⟫ * (Real.cos (k * R) / d) : ℝ) : ℂ)) * Complex.I)) := by
    push_cast; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring_nf; rw [Complex.I_sq]; ring
  rw [h1, h2, Complex.add_im, Complex.add_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re]
  ring

private lemma integrable_prod_of_integrableOn {k η : ℝ} {em en : RWGElement}
    (hIntAll : IntegrableOn (Function.uncurry (efieKernel k η em en))
      (em.support ×ˢ en.support) ((μHE[2].restrict em.support).prod (μHE[2].restrict en.support)))
    {Tm Tn : Set Point3} (hTm : MeasurableSet Tm) (hTn : MeasurableSet Tn)
    (hTm_lt : μHE[2] Tm < ⊤) (hTn_lt : μHE[2] Tn < ⊤)
    (hTmSub : Tm ⊆ em.support) (hTnSub : Tn ⊆ en.support) :
    Integrable (Function.uncurry (efieKernel k η em en))
      ((μHE[2].restrict Tm).prod (μHE[2].restrict Tn)) := by
  have : IsFiniteMeasure (μHE[2].restrict Tm) := ⟨by rw [Measure.restrict_apply_univ]; exact hTm_lt⟩
  have : IsFiniteMeasure (μHE[2].restrict Tn) := ⟨by rw [Measure.restrict_apply_univ]; exact hTn_lt⟩
  have h1 := (hIntAll.mono_set (Set.prod_mono hTmSub hTnSub)).mono_measure
    (Measure.prod_mono (Measure.restrict_mono hTmSub le_rfl) (Measure.restrict_mono hTnSub le_rfl))
  have hprod_eq : ((μHE[2].restrict Tm).prod (μHE[2].restrict Tn)).restrict (Tm ×ˢ Tn) =
      (μHE[2].restrict Tm).prod (μHE[2].restrict Tn) := by
    rw [← Measure.prod_restrict, Measure.restrict_restrict hTm, Measure.restrict_restrict hTn,
      Set.inter_self, Set.inter_self]
  rwa [IntegrableOn, hprod_eq] at h1

private lemma triPairImpedance_symm {k η : ℝ} {em en : RWGElement} {Tm Tn : Set Point3}
    (hTm : MeasurableSet Tm) (hTn : MeasurableSet Tn)
    (hTm_lt : μHE[2] Tm < ⊤) (hTn_lt : μHE[2] Tn < ⊤)
    (hInt : Integrable (Function.uncurry (efieKernel k η em en))
      ((μHE[2].restrict Tm).prod (μHE[2].restrict Tn))) :
    triPairImpedance k η em en Tm Tn = triPairImpedance k η en em Tn Tm := by
  have : IsFiniteMeasure (μHE[2].restrict Tm) := ⟨by rw [Measure.restrict_apply_univ]; exact hTm_lt⟩
  have : IsFiniteMeasure (μHE[2].restrict Tn) := ⟨by rw [Measure.restrict_apply_univ]; exact hTn_lt⟩
  have hswap : Integrable (Function.uncurry fun r' r ↦ efieKernel k η em en r r')
      ((μHE[2].restrict Tn).prod (μHE[2].restrict Tm)) := hInt.swap
  rw [triPairImpedance_def, integral_integral_swap hswap, triPairImpedance_def]
  refine setIntegral_congr_fun hTm fun r _ ↦ setIntegral_congr_fun hTn fun r' _ ↦
    (efieKernel_symm k η em en r r').symm

private lemma triPairImpedance_im_le_on {k η : ℝ} {em en : RWGElement} {Tm Tn : Set Point3}
    (hTm : MeasurableSet Tm) (hTn : MeasurableSet Tn)
    (hTm_lt : μHE[2] Tm < ⊤) (hTn_lt : μHE[2] Tn < ⊤)
    (hInt : Integrable (Function.uncurry (efieKernel k η em en))
      ((μHE[2].restrict Tm).prod (μHE[2].restrict Tn)))
    (C : ℝ) (hC : ∀ r ∈ Tm, ∀ r' ∈ Tn, (efieKernel k η em en r r').im ≤ C) :
    (triPairImpedance k η em en Tm Tn).im ≤ C * μHE[2].real Tm * μHE[2].real Tn := by
  have : IsFiniteMeasure (μHE[2].restrict Tm) := ⟨by rw [Measure.restrict_apply_univ]; exact hTm_lt⟩
  have : IsFiniteMeasure (μHE[2].restrict Tn) := ⟨by rw [Measure.restrict_apply_univ]; exact hTn_lt⟩
  have hIntIm : Integrable (Function.uncurry fun r r' ↦ (efieKernel k η em en r r').im)
      ((μHE[2].restrict Tm).prod (μHE[2].restrict Tn)) := Complex.imCLM.integrable_comp hInt
  have houter : IntegrableOn (fun r' ↦ ∫ r in Tm, efieKernel k η em en r r' ∂μHE[2]) Tn μHE[2] :=
    hInt.integral_prod_right
  have hae : ∀ᵐ r' ∂(μHE[2].restrict Tn),
      (∫ r in Tm, efieKernel k η em en r r' ∂μHE[2]).im ≤ C * μHE[2].real Tm := by
    filter_upwards [hInt.prod_left_ae, hIntIm.prod_left_ae, ae_restrict_mem hTn]
      with r' hr'C hr'Im hr'
    have hr'C' : IntegrableOn (fun r ↦ efieKernel k η em en r r') Tm μHE[2] := hr'C
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hr'C']
    calc ∫ r in Tm, (efieKernel k η em en r r').im ∂μHE[2]
        ≤ ∫ _ in Tm, C ∂μHE[2] :=
          setIntegral_mono_on hr'Im (integrableOn_const hTm_lt.ne) hTm fun r hr ↦ hC r hr r' hr'
      _ = C * μHE[2].real Tm := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [triPairImpedance_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm houter]
  calc ∫ r' in Tn, (∫ r in Tm, efieKernel k η em en r r' ∂μHE[2]).im ∂μHE[2]
      ≤ ∫ _ in Tn, (C * μHE[2].real Tm) ∂μHE[2] :=
        integral_mono_ae (Complex.imCLM.integrable_comp houter) (integrableOn_const hTn_lt.ne) hae
    _ = C * μHE[2].real Tm * μHE[2].real Tn := by rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma rect_strip_measure_le (y0 : ℝ) :
    μHE[2] { r : Point3 | r 0 ∈ Set.Icc (9985 : ℝ) 10000 ∧
        r 1 ∈ Set.Icc y0 (y0 + 1 / 1000) ∧ r 2 = 0 } ≤ ENNReal.ofReal (3 / 200) := by
  let p0 : Point3 := !₂[9985, y0, 0]
  let p1 : Point3 := !₂[10000, y0, 0]
  let p2 : Point3 := !₂[10000, y0 + 1 / 1000, 0]
  let q1 : Point3 := !₂[9985, y0 + 1 / 1000, 0]
  let hInd1 : AffineIndependent ℝ ![p0, p1, p2] :=
    affineIndependent_three_of_coords'' (by simp [p0, p1]; norm_num) (by simp [p0, p1])
      (by simp [p0, p2])
  let hInd2 : AffineIndependent ℝ ![p0, q1, p2] :=
    affineIndependent_three_of_coords_y' (by simp [p0, q1]) (by simp [p0, q1])
      (by simp [p0, p2]; norm_num)
  let T1 : Tri3 := ⟨![p0, p1, p2], hInd1⟩
  let T2 : Tri3 := ⟨![p0, q1, p2], hInd2⟩
  have hsub : { r : Point3 | r 0 ∈ Set.Icc (9985 : ℝ) 10000 ∧
      r 1 ∈ Set.Icc y0 (y0 + 1 / 1000) ∧ r 2 = 0 } ⊆ T1.closedInterior ∪ T2.closedInterior := by
    rintro r ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz⟩
    set s : ℝ := (r 0 - 9985) / 15
    set t : ℝ := 1000 * (r 1 - y0)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    rcases le_total t s with hts | hst
    · left
      let w : Fin 3 → ℝ := ![1 - s, s - t, t]
      have hw1 : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]
      have hr_eq : Finset.univ.affineCombination ℝ T1.points w = r := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
        ext i
        change (∑ j : Fin 3, (w j • T1.points j) i) = r i
        fin_cases i <;> simp [w, T1, p0, p1, p2, Fin.sum_univ_three, hz, s, t] <;> ring
      rw [← hr_eq]
      exact (T1.affineCombination_mem_closedInterior_iff hw1).mpr
        (fun i ↦ by fin_cases i <;> simp [w] <;> constructor <;> linarith)
    · right
      let w : Fin 3 → ℝ := ![1 - t, t - s, s]
      have hw1 : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]
      have hr_eq : Finset.univ.affineCombination ℝ T2.points w = r := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
        ext i
        change (∑ j : Fin 3, (w j • T2.points j) i) = r i
        fin_cases i <;> simp [w, T2, p0, q1, p2, Fin.sum_univ_three, hz, s, t] <;> ring
      rw [← hr_eq]
      exact (T2.affineCombination_mem_closedInterior_iff hw1).mpr
        (fun i ↦ by fin_cases i <;> simp [w] <;> constructor <;> linarith)
  have hvol1 : T1.volume = 3 / 400 := by
    have h := rightTri3_volume hInd1 (by simp [p0, p1, p2, EuclideanSpace.inner_eq_star_dotProduct])
      (by norm_num : (0 : ℝ) ≤ 15) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [p0, p1]; norm_num)
      (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [p1, p2])
    change T1.volume = (2 : ℝ)⁻¹ * 15 * (1 / 1000) at h
    linarith
  have hvol2 : T2.volume = 3 / 400 := by
    have h := rightTri3_volume hInd2 (by simp [p0, q1, p2, EuclideanSpace.inner_eq_star_dotProduct])
      (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (0 : ℝ) ≤ 15)
      (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [p0, q1])
      (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [q1, p2]; norm_num)
    change T2.volume = (2 : ℝ)⁻¹ * (1 / 1000) * 15 at h
    linarith
  have hm1 : μHE[2] T1.closedInterior = ENNReal.ofReal (3 / 400) := by
    rw [← hvol1, Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      Measure.real, ENNReal.ofReal_toReal (ltTop T1).ne]
  have hm2 : μHE[2] T2.closedInterior = ENNReal.ofReal (3 / 400) := by
    rw [← hvol2, Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      Measure.real, ENNReal.ofReal_toReal (ltTop T2).ne]
  calc μHE[2] { r : Point3 | r 0 ∈ Set.Icc (9985 : ℝ) 10000 ∧
        r 1 ∈ Set.Icc y0 (y0 + 1 / 1000) ∧ r 2 = 0 }
      ≤ μHE[2] (T1.closedInterior ∪ T2.closedInterior) := measure_mono hsub
    _ ≤ μHE[2] T1.closedInterior + μHE[2] T2.closedInterior := measure_union_le _ _
    _ = ENNReal.ofReal (3 / 200) := by
        rw [hm1, hm2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma measureReal_le_of_le_ofReal {s : Set Point3} {c : ℝ} (hc : 0 ≤ c)
    (h : μHE[2] s ≤ ENNReal.ofReal c) : μHE[2].real s ≤ c := by
  have hne : μHE[2] s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rwa [Measure.real, ← ENNReal.ofReal_le_ofReal_iff hc, ENNReal.ofReal_toReal hne]

private lemma asymTrans_tri_bounds (y : ℝ) :
    let e := translateRWG !₂[10000, y, 0] asymBowtieRWG
    (∀ r ∈ e.triPlus.closedInterior,
      r 0 ∈ Set.Icc (9000 : ℝ) 10000 ∧ r 1 ∈ Set.Icc y (y + 1 / 1000) ∧ r 2 = 0) ∧
    (∀ r ∈ e.triMinus.closedInterior,
      r 0 ∈ Set.Icc (10000 : ℝ) (10000 + 1 / 1000) ∧
        r 1 ∈ Set.Icc y (y + 1 / 1000) ∧ r 2 = 0) :=
  ⟨tri3_planar_box _ (fun i ↦ by
      rw [translateRWG_triPlus, translateTri_points, asymBowtieRWG_triPlus_points]
      fin_cases i <;> simp [Set.mem_Icc] <;> norm_num),
   tri3_planar_box _ (fun i ↦ by
      rw [translateRWG_triMinus, translateTri_points, asymBowtieRWG_triMinus_points]
      fin_cases i <;> simp [Set.mem_Icc])⟩

private lemma asymTrans_minus_sdiff_vol (y : ℝ) :
    let e := translateRWG !₂[10000, y, 0] asymBowtieRWG
    (e.triMinus.closedInterior \ e.triPlus.closedInterior : Set Point3) =ᵐ[μHE[2]]
      e.triMinus.closedInterior ∧
    μHE[2].real (e.triMinus.closedInterior \ e.triPlus.closedInterior) = 1 / 2000000 := by
  intro e
  have hae : (e.triMinus.closedInterior \ e.triPlus.closedInterior : Set Point3) =ᵐ[μHE[2]]
      e.triMinus.closedInterior :=
    sdiff_ae_eq_self.mpr (by rw [Set.inter_comm]; exact e.inter_measure_zero)
  refine ⟨hae, ?_⟩
  rw [measureReal_congr hae,
    ← Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
    translateRWG_triMinus, translateTri_volume, asymBowtieRWG_areaMinus]

private lemma asymPair_dist_and_cos {y1 y2 : ℝ} (hy : |y1 - y2| = 1) :
    let em := translateRWG !₂[10000, y1, 0] asymBowtieRWG
    let en := translateRWG !₂[10000, y2, 0] asymBowtieRWG
    (∀ r ∈ em.support, ∀ r' ∈ en.support, 999 / 1000 ≤ ‖r - r'‖ ∧ ‖r - r'‖ ≤ 1002) ∧
    (∀ r ∈ em.support, ∀ r' ∈ en.support, 0 ≤ Real.cos ((1 / 10000 : ℝ) * ‖r - r'‖)) ∧
    Disjoint em.support en.support ∧
    (∀ r r', |⟪en.eval r', em.eval r⟫| ≤ 4) := by
  intro em en
  obtain ⟨hm_plus, hm_minus⟩ := asymTrans_tri_bounds y1
  obtain ⟨hn_plus, hn_minus⟩ := asymTrans_tri_bounds y2
  have hm_supp : ∀ r ∈ em.support,
      r 0 ∈ Set.Icc (9000 : ℝ) (10000 + 1 / 1000) ∧
        r 1 ∈ Set.Icc y1 (y1 + 1 / 1000) ∧ r 2 = 0 := by
    rintro r (hr | hr)
    · obtain ⟨h0, h1, h2⟩ := hm_plus r hr; exact ⟨⟨h0.1, by linarith [h0.2]⟩, h1, h2⟩
    · obtain ⟨h0, h1, h2⟩ := hm_minus r hr; exact ⟨⟨by linarith [h0.1], h0.2⟩, h1, h2⟩
  have hn_supp : ∀ r' ∈ en.support,
      r' 0 ∈ Set.Icc (9000 : ℝ) (10000 + 1 / 1000) ∧
        r' 1 ∈ Set.Icc y2 (y2 + 1 / 1000) ∧ r' 2 = 0 := by
    rintro r' (hr' | hr')
    · obtain ⟨h0, h1, h2⟩ := hn_plus r' hr'; exact ⟨⟨h0.1, by linarith [h0.2]⟩, h1, h2⟩
    · obtain ⟨h0, h1, h2⟩ := hn_minus r' hr'; exact ⟨⟨by linarith [h0.1], h0.2⟩, h1, h2⟩
  have hdist : ∀ r ∈ em.support, ∀ r' ∈ en.support,
      999 / 1000 ≤ ‖r - r'‖ ∧ ‖r - r'‖ ≤ 1002 := by
    intro r hr r' hr'
    obtain ⟨hm0, hm1, hm2⟩ := hm_supp r hr
    obtain ⟨hn0, hn1, hn2⟩ := hn_supp r' hr'
    have hlow : 999 / 1000 ≤ ‖r - r'‖ := by
      have h1 : 999 / 1000 ≤ |(r - r') 1| := by
        simp only [PiLp.sub_apply]
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hy with hy' | hy'
        · exact le_trans (by linarith [hm1.1, hn1.2]) (le_abs_self _)
        · exact le_trans (by linarith [hm1.2, hn1.1]) (neg_le_abs _)
      exact le_trans h1 (PiLp.norm_apply_le (r - r') 1)
    have hsq : ‖r - r'‖ ^ 2 ≤ 1002 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hm2, hn2, sub_zero]
      have hy_sq : (r 1 - r' 1) ^ 2 ≤ 2 ^ 2 := by
        have habs : |r 1 - r' 1| ≤ 2 := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hy with hy' | hy' <;>
            exact abs_le.mpr ⟨by linarith [hm1.1, hm1.2, hn1.1, hn1.2],
              by linarith [hm1.1, hm1.2, hn1.1, hn1.2]⟩
        have hsq' : |r 1 - r' 1| ^ 2 ≤ 2 ^ 2 := by gcongr
        rwa [sq_abs] at hsq'
      nlinarith [hm0.1, hm0.2, hn0.1, hn0.2]
    exact ⟨hlow, le_of_sq_le_sq hsq (by norm_num)⟩
  have hcos : ∀ r ∈ em.support, ∀ r' ∈ en.support,
      0 ≤ Real.cos ((1 / 10000 : ℝ) * ‖r - r'‖) := by
    intro r hr r' hr'
    obtain ⟨hlow, hhigh⟩ := hdist r hr r' hr'
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hdisj : Disjoint em.support en.support := by
    rw [Set.disjoint_left]
    intro r hr1 hr2
    have hlow := (hdist r hr1 r hr2).1
    rw [sub_self, norm_zero] at hlow
    linarith
  have hinner : ∀ r r', |⟪en.eval r', em.eval r⟫| ≤ 4 := fun r r' ↦
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul (translate_asymBowtie_eval_le _ r')
      (translate_asymBowtie_eval_le _ r) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  exact ⟨hdist, hcos, hdisj, hinner⟩

private lemma im_plus_minus_le {y1 y2 : ℝ} (hy : |y1 - y2| = 1) :
    let em := translateRWG !₂[10000, y1, 0] asymBowtieRWG
    let en := translateRWG !₂[10000, y2, 0] asymBowtieRWG
    (triPairImpedance (1 / 10000) 1 em en
      em.triPlus.closedInterior en.triMinus.closedInterior).im ≤ 1 / 12000 := by
  intro em en
  obtain ⟨hdist, hcos, hdisj, hinner_le⟩ := asymPair_dist_and_cos hy
  have hIntAll := integrableOn_efieKernel_of_disjoint (1 / 10000) 1 em en hdisj
  obtain ⟨hnm_ae, hvol_n'⟩ := asymTrans_minus_sdiff_vol y2
  let Tn' := en.triMinus.closedInterior \ en.triPlus.closedInterior
  have hTn'_meas : MeasurableSet Tn' :=
    en.triMinus.measurableSet_closedInterior.diff en.triPlus.measurableSet_closedInterior
  have hTn'_lt : μHE[2] Tn' < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) (ltTop _)
  have : IsFiniteMeasure (μHE[2].restrict Tn') :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hTn'_lt⟩
  rw [show triPairImpedance (1 / 10000) 1 em en
      em.triPlus.closedInterior en.triMinus.closedInterior =
      triPairImpedance (1 / 10000) 1 em en em.triPlus.closedInterior Tn' from by
    rw [triPairImpedance_def, triPairImpedance_def, ← setIntegral_congr_set hnm_ae]]
  let S_near : Set Point3 := { r : Point3 | 9985 ≤ r 0 }
  have hS_near : MeasurableSet S_near := measurableSet_le measurable_const
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable
  let A1 : Set Point3 := em.triPlus.closedInterior ∩ S_near
  let A2 : Set Point3 := em.triPlus.closedInterior \ S_near
  have hA1 : MeasurableSet A1 := em.triPlus.measurableSet_closedInterior.inter hS_near
  have hA2 : MeasurableSet A2 := em.triPlus.measurableSet_closedInterior.diff hS_near
  have hA1_lt : μHE[2] A1 < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) (ltTop _)
  have hA2_lt : μHE[2] A2 < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) (ltTop _)
  have : IsFiniteMeasure (μHE[2].restrict A1) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hA1_lt⟩
  have : IsFiniteMeasure (μHE[2].restrict A2) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hA2_lt⟩
  have hInt1 := integrable_prod_of_integrableOn hIntAll hA1 hTn'_meas hA1_lt hTn'_lt
    (Set.inter_subset_left.trans Set.subset_union_left)
    (Set.sdiff_subset.trans Set.subset_union_right)
  have hInt2 := integrable_prod_of_integrableOn hIntAll hA2 hTn'_meas hA2_lt hTn'_lt
    (Set.sdiff_subset.trans Set.subset_union_left)
    (Set.sdiff_subset.trans Set.subset_union_right)
  have hInt12 := integrable_prod_of_integrableOn hIntAll (hA1.union hA2) hTn'_meas
    (measure_union_lt_top hA1_lt hA2_lt) hTn'_lt
    (Set.union_subset (Set.inter_subset_left.trans Set.subset_union_left)
      (Set.sdiff_subset.trans Set.subset_union_left))
    (Set.sdiff_subset.trans Set.subset_union_right)
  have hsplit : triPairImpedance (1 / 10000) 1 em en em.triPlus.closedInterior Tn' =
      triPairImpedance (1 / 10000) 1 em en A1 Tn' +
        triPairImpedance (1 / 10000) 1 em en A2 Tn' := by
    have hae : ∀ᵐ r' ∂(μHE[2].restrict Tn'),
        (∫ r in A1 ∪ A2, efieKernel (1 / 10000) 1 em en r r' ∂μHE[2]) =
          (∫ r in A1, efieKernel (1 / 10000) 1 em en r r' ∂μHE[2]) +
            (∫ r in A2, efieKernel (1 / 10000) 1 em en r r' ∂μHE[2]) := by
      filter_upwards [hInt12.prod_left_ae] with r' hr'
      rw [Measure.restrict_union disjoint_inf_sdiff hA2] at hr'
      exact setIntegral_union disjoint_inf_sdiff hA2
        hr'.left_of_add_measure hr'.right_of_add_measure
    rw [← Set.inter_union_sdiff em.triPlus.closedInterior S_near,
      triPairImpedance_def, triPairImpedance_def, triPairImpedance_def, integral_congr_ae hae]
    exact integral_add hInt1.integral_prod_right hInt2.integral_prod_right
  have hm_plus := (asymTrans_tri_bounds y1).1
  have hn_minus := (asymTrans_tri_bounds y2).2
  have hker_cross : ∀ r ∈ A1 ∪ A2, ∀ r' ∈ Tn',
      (efieKernel (1 / 10000) 1 em en r r').im ≤ 40001 / (4 * Real.pi * ‖r - r'‖) := by
    intro r hr r' hr'
    have hrp : r ∈ em.triPlus.closedInterior := by rcases hr with h | h <;> exact h.1
    rw [efieKernel_im_eq (1 / 10000) 1, translate_asymBowtie_div_plus hrp,
      translate_asymBowtie_div_minus hr']
    have hf1 : -(1 / (1 / 10000 : ℝ)) * (-2000) * (1 / 500) +
        (1 / 10000 * 1) * ⟪en.eval r', em.eval r⟫ ≤ 40001 := by
      linarith [(abs_le.mp (hinner_le r r')).2]
    have hden_pos : 0 < 4 * Real.pi * ‖r - r'‖ := by
      have hlow := (hdist r (Set.mem_union_left _ hrp) r' (Set.mem_union_right _ hr'.1)).1
      positivity
    have hfac2_le : Real.cos ((1 / 10000 : ℝ) * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖) ≤
        1 / (4 * Real.pi * ‖r - r'‖) := div_le_div_of_nonneg_right (Real.cos_le_one _) hden_pos.le
    have hfac2_nn : 0 ≤ Real.cos ((1 / 10000 : ℝ) * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖) :=
      div_nonneg (hcos r (Set.mem_union_left _ hrp) r' (Set.mem_union_right _ hr'.1)) hden_pos.le
    calc (-(1 / (1 / 10000 : ℝ)) * (-2000) * (1 / 500) +
            (1 / 10000 * 1) * ⟪en.eval r', em.eval r⟫) *
            (Real.cos ((1 / 10000 : ℝ) * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖))
        ≤ 40001 * (Real.cos ((1 / 10000 : ℝ) * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖)) :=
          mul_le_mul_of_nonneg_right hf1 hfac2_nn
      _ ≤ 40001 * (1 / (4 * Real.pi * ‖r - r'‖)) :=
          mul_le_mul_of_nonneg_left hfac2_le (by norm_num)
      _ = 40001 / (4 * Real.pi * ‖r - r'‖) := by ring
  have hA1_vol : μHE[2].real A1 ≤ 3 / 200 := by
    refine measureReal_le_of_le_ofReal (by norm_num) ((measure_mono ?_).trans
      (rect_strip_measure_le y1))
    rintro r ⟨hr, hr_near⟩
    obtain ⟨hm0, hm1, hm2⟩ := hm_plus r hr
    exact ⟨⟨hr_near, hm0.2⟩, hm1, hm2⟩
  have hA2_vol : μHE[2].real A2 ≤ 1 / 2 := by
    rw [← asymBowtieRWG_areaPlus, ← translateTri_volume !₂[10000, y1, 0] asymBowtieRWG.triPlus,
      ← translateRWG_triPlus,
      Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior]
    exact measureReal_mono Set.sdiff_subset (ltTop _).ne
  have hI1 : (triPairImpedance (1 / 10000) 1 em en A1 Tn').im ≤
      (40001 / 11) * (3 / 200) * (1 / 2000000) := by
    refine (triPairImpedance_im_le_on hA1 hTn'_meas hA1_lt hTn'_lt hInt1
      (40001 / 11) fun r hr r' hr' ↦ ?_).trans (by
        rw [hvol_n']; have : 0 ≤ μHE[2].real A1 := measureReal_nonneg; gcongr)
    have hlow := (hdist r (Set.mem_union_left _ hr.1) r' (Set.mem_union_right _ hr'.1)).1
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact (hker_cross r (Or.inl hr) r' hr').trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith))
  have hI2 : (triPairImpedance (1 / 10000) 1 em en A2 Tn').im ≤
      (40001 / 180) * (1 / 2) * (1 / 2000000) := by
    refine (triPairImpedance_im_le_on hA2 hTn'_meas hA2_lt hTn'_lt hInt2
      (40001 / 180) fun r hr r' hr' ↦ ?_).trans (by
        rw [hvol_n']; have : 0 ≤ μHE[2].real A2 := measureReal_nonneg; gcongr)
    have hr_not : r 0 < 9985 := lt_of_not_ge hr.2
    obtain ⟨hn0, _, _⟩ := hn_minus r' hr'.1
    have hR15 : 15 ≤ ‖r - r'‖ := by
      have h0 : 15 ≤ (r' - r) 0 := by simp only [PiLp.sub_apply]; linarith [hn0.1]
      have hle := le_trans h0 (le_trans (le_abs_self _) (PiLp.norm_apply_le (r' - r) 0))
      rwa [norm_sub_rev] at hle
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact (hker_cross r (Or.inr hr) r' hr').trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith))
  rw [hsplit, Complex.add_im]
  linarith

/-- Strict imaginary-part bound `Im(Z_{9, 1}) < -1 / 10000` for the vertically adjacent pair
`(translateRWG !₂[10000, 3 / 2, 0] asymBowtieRWG, translateRWG !₂[10000, 1 / 2, 0] asymBowtieRWG)`
at `k = 1 / 10000`, `η = 1`. -/
theorem asymBowtie_z9_1_im_lt :
    (efieImpedance (1 / 10000) 1
      (translateRWG !₂[10000, 3 / 2, 0] asymBowtieRWG)
      (translateRWG !₂[10000, 1 / 2, 0] asymBowtieRWG)).im < -1 / 10000 := by
  set dm : Point3 := !₂[10000, 3 / 2, 0]
  set dn : Point3 := !₂[10000, 1 / 2, 0]
  set em : RWGElement := translateRWG dm asymBowtieRWG
  set en : RWGElement := translateRWG dn asymBowtieRWG
  obtain ⟨hdist_bounds, hcos_pos, hdisj, hinner_le⟩ :=
    asymPair_dist_and_cos (y1 := 3 / 2) (y2 := 1 / 2) (by norm_num)
  have hIntAll := integrableOn_efieKernel_of_disjoint (1 / 10000) 1 em en hdisj
  have hIpp : (triPairImpedance (1 / 10000) 1 em en
      em.triPlus.closedInterior en.triPlus.closedInterior).im ≤ 0 := by
    refine (triPairImpedance_im_le_on em.triPlus.measurableSet_closedInterior
      en.triPlus.measurableSet_closedInterior (ltTop _) (ltTop _)
      (integrable_prod_of_integrableOn hIntAll em.triPlus.measurableSet_closedInterior
        en.triPlus.measurableSet_closedInterior (ltTop _) (ltTop _)
        Set.subset_union_left Set.subset_union_left)
      0 fun r hr r' hr' ↦ ?_).trans (by norm_num)
    rw [efieKernel_im_eq (1 / 10000) 1,
      translate_asymBowtie_div_plus hr, translate_asymBowtie_div_plus hr']
    have hf1 : -(1 / (1 / 10000 : ℝ)) * (1 / 500) * (1 / 500) +
        (1 / 10000 * 1) * ⟪en.eval r', em.eval r⟫ ≤ 0 := by
      linarith [(abs_le.mp (hinner_le r r')).2]
    exact mul_nonpos_of_nonpos_of_nonneg hf1
      (div_nonneg (hcos_pos r (Set.mem_union_left _ hr) r' (Set.mem_union_left _ hr'))
        (by positivity))
  obtain ⟨hmm_ae, hvol_m'⟩ := asymTrans_minus_sdiff_vol (3 / 2)
  obtain ⟨hnm_ae, hvol_n'⟩ := asymTrans_minus_sdiff_vol (1 / 2)
  let Tm' := em.triMinus.closedInterior \ em.triPlus.closedInterior
  let Tn' := en.triMinus.closedInterior \ en.triPlus.closedInterior
  have hTm'_meas : MeasurableSet Tm' :=
    em.triMinus.measurableSet_closedInterior.diff em.triPlus.measurableSet_closedInterior
  have hTn'_meas : MeasurableSet Tn' :=
    en.triMinus.measurableSet_closedInterior.diff en.triPlus.measurableSet_closedInterior
  have hTm'_lt : μHE[2] Tm' < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) (ltTop _)
  have hTn'_lt : μHE[2] Tn' < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) (ltTop _)
  have hm_minus := (asymTrans_tri_bounds (3 / 2)).2
  have hn_minus := (asymTrans_tri_bounds (1 / 2)).2
  have hImm : (triPairImpedance (1 / 10000) 1 em en
      em.triMinus.closedInterior en.triMinus.closedInterior).im ≤ -23 / 80000 := by
    have htri_eq : triPairImpedance (1 / 10000) 1 em en
        em.triMinus.closedInterior en.triMinus.closedInterior =
        triPairImpedance (1 / 10000) 1 em en Tm' Tn' := by
      rw [triPairImpedance_def, triPairImpedance_def, ← setIntegral_congr_set hnm_ae]
      refine setIntegral_congr_fun hTn'_meas fun r' _ ↦ (setIntegral_congr_set hmm_ae).symm
    rw [htri_eq]
    refine (triPairImpedance_im_le_on hTm'_meas hTn'_meas hTm'_lt hTn'_lt
      (integrable_prod_of_integrableOn hIntAll hTm'_meas hTn'_meas hTm'_lt hTn'_lt
        (Set.sdiff_subset.trans Set.subset_union_right)
        (Set.sdiff_subset.trans Set.subset_union_right))
      (-1150000000) fun r hr r' hr' ↦ ?_).trans (by rw [hvol_m', hvol_n']; norm_num)
    rw [efieKernel_im_eq (1 / 10000) 1,
      translate_asymBowtie_div_minus hr, translate_asymBowtie_div_minus hr']
    have hf1 : -(1 / (1 / 10000 : ℝ)) * (-2000) * (-2000) +
        (1 / 10000 * 1) * ⟪en.eval r', em.eval r⟫ ≤ -39999999999 := by
      linarith [(abs_le.mp (hinner_le r r')).2]
    obtain ⟨hm0, hm1, hm2⟩ := hm_minus r hr.1
    obtain ⟨hn0, hn1, hn2⟩ := hn_minus r' hr'.1
    have hRlow := (hdist_bounds r (Set.mem_union_right _ hr.1) r' (Set.mem_union_right _ hr'.1)).1
    have hRsq : ‖r - r'‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hm2, hn2, sub_zero]
      nlinarith [hm0.1, hm0.2, hn0.1, hn0.2, hm1.1, hm1.2, hn1.1, hn1.2]
    have hRhigh : ‖r - r'‖ ≤ 2 := le_of_sq_le_sq hRsq (by norm_num)
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have harg_le : (1 / 10000 : ℝ) * ‖r - r'‖ ≤ Real.pi / 6 := by linarith
    have hcos_ge : 3 / 4 ≤ Real.cos ((1 / 10000 : ℝ) * ‖r - r'‖) := by
      have hcos_pi6 := Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ harg_le
      rw [Real.cos_pi_div_six] at hcos_pi6
      have hsqrt3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hden_le : 4 * Real.pi * ‖r - r'‖ ≤ 26 := by nlinarith
    have hfac2 : 3 / 104 ≤ Real.cos ((1 / 10000 : ℝ) * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hIpm : (triPairImpedance (1 / 10000) 1 em en
      em.triPlus.closedInterior en.triMinus.closedInterior).im ≤ 1 / 12000 :=
    im_plus_minus_le (y1 := 3 / 2) (y2 := 1 / 2) (by norm_num)
  have hImp : (triPairImpedance (1 / 10000) 1 em en
      em.triMinus.closedInterior en.triPlus.closedInterior).im ≤ 1 / 12000 := by
    rw [triPairImpedance_symm em.triMinus.measurableSet_closedInterior
      en.triPlus.measurableSet_closedInterior (ltTop _) (ltTop _)
      (integrable_prod_of_integrableOn hIntAll em.triMinus.measurableSet_closedInterior
        en.triPlus.measurableSet_closedInterior (ltTop _) (ltTop _)
        Set.subset_union_right Set.subset_union_left)]
    exact im_plus_minus_le (y1 := 1 / 2) (y2 := 3 / 2) (by norm_num)
  rw [efieImpedance_eq_sum_triPairs_of_disjoint (1 / 10000) 1 em en hdisj,
    Complex.add_im, Complex.add_im, Complex.add_im]
  linarith

end Papers.arxiv_2506_04710

end
