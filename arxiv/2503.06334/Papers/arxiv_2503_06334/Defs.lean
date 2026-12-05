module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Stephenson, "A discrete Schwarzian
   derivative via circle packing", arXiv:2503.06334, https://arxiv.org/abs/2503.06334. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.CirclePacking.TangentTriple
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Discrete and Intrinsic Schwarzians, Patches, and Packing Layouts

Formalization of Sections 2.1, 2.2, and 3 of Kenneth Stephenson's "A discrete Schwarzian
derivative via circle packing" (`arXiv:2503.06334`): `parabolicAt`, `CombPatch`, `GeometricPatch`,
`edgeMobius`, `discreteSchwarzian`, `basePatch`, `intrinsicPSL`,
`GeometricPatch.intrinsicSchwarzian`, `patchOfFaceAndSchwarzian`, `patchSample`,
`SimplicialTriangulation`, `CirclePacking`, face-to-face
continuation, `IsPackingEdgeLabel`, and `treeLayout`. Standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2503_06334

open Complex Matrix OnePoint Set SphericalPacking
open scoped MatrixGroups Pointwise

/-! ### Part 1: Parabolic Möbius Matrices and Tangent-Pair Stabilizers -/

/-- Special linear matrix `I + σ [[t, -t^2], [1, -t]]` fixing `t` parabolically. -/
def parabolicMat (t σ : ℂ) : SL(2, ℂ) :=
  ⟨Matrix.of ![![1 + σ * t, -(σ * t ^ 2)], ![σ, 1 - σ * t]],
    by rw [Matrix.det_fin_two]; simp; ring⟩
theorem parabolicMat_def (t σ : ℂ) : parabolicMat t σ =
    ⟨Matrix.of ![![1 + σ * t, -(σ * t ^ 2)], ![σ, 1 - σ * t]],
      by rw [Matrix.det_fin_two]; simp; ring⟩ := by rfl
@[simp, grind =] theorem parabolicMat_zero_zero (t σ : ℂ) :
    (parabolicMat t σ : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 + σ * t := by rfl
@[simp, grind =] theorem parabolicMat_zero_one (t σ : ℂ) :
    (parabolicMat t σ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -(σ * t ^ 2) := by rfl
@[simp, grind =] theorem parabolicMat_one_zero (t σ : ℂ) :
    (parabolicMat t σ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = σ := by rfl
@[simp, grind =] theorem parabolicMat_one_one (t σ : ℂ) :
    (parabolicMat t σ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 - σ * t := by rfl
@[simp] theorem parabolicMat_trace (t σ : ℂ) :
    (parabolicMat t σ : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
  rw [Matrix.trace_fin_two, parabolicMat_zero_zero, parabolicMat_one_one]; ring

/-- Parabolic Möbius transformation in `PSL(2, ℂ)` with fixed point `t` and parameter `σ`. -/
def parabolicAt (t σ : ℂ) : PSL(2, ℂ) := (parabolicMat t σ : PSL(2, ℂ))
theorem parabolicAt_def (t σ : ℂ) : parabolicAt t σ = (parabolicMat t σ : PSL(2, ℂ)) := by rfl
@[simp, grind =] theorem parabolicAt_zero (t : ℂ) : parabolicAt t 0 = 1 := by
  rw [parabolicAt_def, show parabolicMat t 0 = 1 by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp]; rfl
theorem parabolicAt_add (t σ₁ σ₂ : ℂ) :
    parabolicAt t (σ₁ + σ₂) = parabolicAt t σ₁ * parabolicAt t σ₂ := by
  rw [parabolicAt_def, parabolicAt_def, parabolicAt_def, ← QuotientGroup.mk_mul]; congr 1
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
@[simp] theorem parabolicAt_neg (t σ : ℂ) : parabolicAt t (-σ) = (parabolicAt t σ)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by rw [← parabolicAt_add, neg_add_cancel, parabolicAt_zero])).symm
theorem parabolicAt_injective (t : ℂ) : Function.Injective (parabolicAt t) := fun σ₁ σ₂ h ↦ by
  rw [parabolicAt_def, parabolicAt_def, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
  rcases h with h | h
  · simpa [eq_comm] using congr_fun (congr_fun (congr_arg Subtype.val h) 1) 0
  · have htr := congr_arg (fun g : SL(2, ℂ) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ).trace) h
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, parabolicMat_trace] at htr
    norm_num at htr
@[simp] theorem parabolicAt_smul_self (t σ : ℂ) : parabolicAt t σ • (t : OnePoint ℂ) = t := by
  rw [parabolicAt_def, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, show σ * t + (1 - σ * t) = 1 by ring]; ring

theorem sl_inv_mul_parabolicAt_mul_sl (m : SL(2, ℂ)) {τ σ : ℂ} (hdenom : m 1 0 * τ + m 1 1 ≠ 0) :
    (m : PSL(2, ℂ))⁻¹ * parabolicAt ((m 0 0 * τ + m 0 1) / (m 1 0 * τ + m 1 1)) σ *
      (m : PSL(2, ℂ)) = parabolicAt τ (σ / (m 1 0 * τ + m 1 1) ^ 2) := by
  rw [parabolicAt_def, parabolicAt_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul]; congr 1; rw [mul_assoc, inv_mul_eq_iff_eq_mul]; apply Subtype.ext
  have hdet := m.fin_two_mul_sub_mul_eq_one; generalize hd : m 1 0 * τ + m 1 1 = d at hdenom ⊢
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hdenom] <;> subst d
  · linear_combination (σ * (m 0 0 * τ + m 0 1)) * hdet
  · linear_combination -(σ * τ * (m 0 0 * τ + m 0 1)) * hdet
  · linear_combination (σ * (m 1 0 * τ + m 1 1)) * hdet
  · linear_combination -(σ * τ * (m 1 0 * τ + m 1 1)) * hdet

theorem sl_inv_mul_upperRightHom_mul_sl (m : SL(2, ℂ)) {τ x : ℂ}
    (hdenom : m 1 0 * τ + m 1 1 = 0) :
    (m : PSL(2, ℂ))⁻¹ * Matrix.ProjectiveSpecialLinearGroup.upperRightHom x *
      (m : PSL(2, ℂ)) = parabolicAt τ (-x * m 1 0 ^ 2) := by
  rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply, parabolicAt_def,
    ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1; rw [mul_assoc, inv_mul_eq_iff_eq_mul]; apply Subtype.ext; ext i j
  have hdet := m.fin_two_mul_sub_mul_eq_one; fin_cases i <;> fin_cases j <;> simp
    [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.transvection_coe]
  · linear_combination -(x * m 1 0) * hdet + (x * m 0 0 * m 1 0) * hdenom
  · linear_combination (x * m 1 0 * τ) * hdet + (x * (1 - m 0 0 * m 1 0 * τ)) * hdenom
  · linear_combination (x * m 1 0 ^ 2) * hdenom
  · linear_combination -(x * m 1 0 ^ 2 * τ) * hdenom

/-- Outward unit tangent `-i (α t + β)` to `D.boundaryCircle` at a finite boundary point `t`. -/
def outwardTangent (D : GeneralizedDisc) (t : ℂ) : ℂ := -Complex.I * (D.alpha * t + D.beta)
theorem outwardTangent_def (D : GeneralizedDisc) (t : ℂ) :
    outwardTangent D t = -Complex.I * (D.alpha * t + D.beta) := by rfl
theorem norm_outwardTangent_eq_one {D : GeneralizedDisc} {t : ℂ}
    (ht : (t : OnePoint ℂ) ∈ D.boundaryCircle) : ‖outwardTangent D t‖ = 1 := by
  rw [GeneralizedDisc.coe_mem_boundaryCircle, GeneralizedDisc.affineForm_def] at ht
  have hns1 : Complex.normSq (D.alpha * t + D.beta) = 1 := by
    rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal, show
      ((D.alpha : ℂ) * t * (starRingEnd ℂ) D.beta).re = D.alpha * (star D.beta * t).re by
        simp [RCLike.star_def, Complex.mul_re]; ring]
    linear_combination D.alpha * ht - D.det_eq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [← Complex.normSq_eq_norm_sq, outwardTangent_def, Complex.normSq_mul, Complex.normSq_neg,
      Complex.normSq_I, one_mul, hns1, one_pow])

private lemma hermMatrix_psl_sl (m : SL(2, ℂ)) (D : GeneralizedDisc) :
    ((m : PSL(2, ℂ)) • D).hermMatrix =
      (m : Matrix (Fin 2) (Fin 2) ℂ).adjugate.conjTranspose * D.hermMatrix *
        (m : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
  rw [GeneralizedDisc.pslMk_smul, GeneralizedDisc.hermMatrix_smul,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, m.det_coe, norm_one, inv_one, one_smul]

theorem exists_real_smul_upperHalfPlane_lowerHalfPlaneAt (g : PSL(2, ℂ)) :
    (g • GeneralizedDisc.upperHalfPlane = GeneralizedDisc.upperHalfPlane ∧
      g • GeneralizedDisc.lowerHalfPlaneAt (-2) = GeneralizedDisc.lowerHalfPlaneAt (-2)) ↔
      ∃ r : ℝ, g = Matrix.ProjectiveSpecialLinearGroup.upperRightHom (r : ℂ) := by
  constructor
  · rintro ⟨hgU, hgL⟩
    have hinf : g • (∞ : OnePoint ℂ) = ∞ := by
      have hu : g • (∞ : OnePoint ℂ) ∈ GeneralizedDisc.upperHalfPlane.boundaryCircle := by
        rw [← hgU, GeneralizedDisc.boundaryCircle_psl_smul]; exact Set.smul_mem_smul_set (by simp)
      have hl : g • (∞ : OnePoint ℂ) ∈ (GeneralizedDisc.lowerHalfPlaneAt (-2)).boundaryCircle := by
        rw [← hgL, GeneralizedDisc.boundaryCircle_psl_smul]
        exact Set.smul_mem_smul_set (by simp)
      cases h : g • (∞ : OnePoint ℂ) with | infty => rfl | coe z =>
        rw [h, GeneralizedDisc.coe_mem_boundaryCircle_upperHalfPlane] at hu
        rw [h, GeneralizedDisc.coe_mem_boundaryCircle_lowerHalfPlaneAt] at hl; linarith
    induction g using QuotientGroup.induction_on with | H m => ?_
    rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff] at hinf
    have hdet : m 0 0 * m 1 1 = 1 := by simpa [hinf] using m.fin_two_mul_sub_mul_eq_one
    have hm11 : m 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
    have hact (z : ℂ) : (m : PSL(2, ℂ)) • (z : OnePoint ℂ) =
        (((m 0 0 * z + m 0 1) / m 1 1 : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]; simp [hinf, hm11]
    have hU (z : ℂ) (hz : z.im = 0) : ((m 0 0 * z + m 0 1) / m 1 1).im = 0 := by
      rw [← GeneralizedDisc.coe_mem_boundaryCircle_upperHalfPlane, ← hact z, ← hgU,
        GeneralizedDisc.boundaryCircle_psl_smul]
      exact Set.smul_mem_smul_set
        ((GeneralizedDisc.coe_mem_boundaryCircle_upperHalfPlane z).mpr hz)
    have h0 : (m 0 1 / m 1 1).im = 0 := by simpa using hU 0 rfl
    have h1 : (m 0 0 / m 1 1).im = 0 := by
      simpa [mul_one, add_div, Complex.add_im, h0] using hU 1 rfl
    have hL : ((m 0 0 * (-2 * Complex.I) + m 0 1) / m 1 1).im = -2 := by
      rw [← GeneralizedDisc.coe_mem_boundaryCircle_lowerHalfPlaneAt, ← hact (-2 * Complex.I),
        ← hgL, GeneralizedDisc.boundaryCircle_psl_smul]
      exact Set.smul_mem_smul_set
        ((GeneralizedDisc.coe_mem_boundaryCircle_lowerHalfPlaneAt _ _).mpr (by simp))
    have ha_re : (m 0 0 / m 1 1).re = 1 := by
      rw [add_div, mul_div_right_comm, Complex.add_im, h0, add_zero] at hL
      have hre : ((m 0 0 / m 1 1) * (-2 * Complex.I)).im = -2 * (m 0 0 / m 1 1).re := by
        simp [Complex.mul_im]; ring
      linarith
    have hm_eq : m 0 0 = m 1 1 := (div_eq_one_iff_eq hm11).mp (Complex.ext ha_re h1)
    have h00_sq : m 0 0 * m 0 0 = 1 := by simpa [← hm_eq] using hdet
    have hb_eq : m 0 0 * m 0 1 = m 0 1 / m 1 1 := by
      rw [← hm_eq, eq_div_iff (left_ne_zero_of_mul_eq_one h00_sq), mul_right_comm, h00_sq,
        one_mul]
    refine ⟨(m 0 0 * m 0 1).re, ?_⟩
    rw [Matrix.ProjectiveSpecialLinearGroup.mk_eq_upperRightHom m hinf hm_eq]
    exact congr_arg _ (Complex.ext rfl (by simpa [hb_eq] using h0))
  · rintro ⟨r, rfl⟩; rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply]
    refine ⟨GeneralizedDisc.hermMatrix_injective ?_, GeneralizedDisc.hermMatrix_injective ?_⟩ <;>
      rw [hermMatrix_psl_sl] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        GeneralizedDisc.hermMatrix_def, Matrix.SpecialLinearGroup.transvection_coe] <;> ring

private lemma exists_sl_smul_pair_eq_halfPlanes {D₁ D₂ : GeneralizedDisc}
    (h : D₁.AreTangent D₂) {t : ℂ} (ht : GeneralizedDisc.tangencyPoint h = (t : OnePoint ℂ)) :
    ∃ m : SL(2, ℂ), (m : PSL(2, ℂ)) • D₁ = GeneralizedDisc.upperHalfPlane ∧
      (m : PSL(2, ℂ)) • D₂ = GeneralizedDisc.lowerHalfPlaneAt (-2) ∧ m 1 0 * t + m 1 1 = 0 := by
  obtain ⟨m₁, hm₁⟩ := GeneralizedDisc.exists_sl_smul_eq_upperHalfPlane D₁
  obtain ⟨m₂, hm₂D, hm₂t⟩ : ∃ m₂ : SL(2, ℂ), (m₂ : PSL(2, ℂ)) • D₁ =
      GeneralizedDisc.upperHalfPlane ∧ (m₂ : PSL(2, ℂ)) • (t : OnePoint ℂ) = ∞ := by
    cases hp : (m₁ : PSL(2, ℂ)) • (t : OnePoint ℂ) with
    | infty => exact ⟨m₁, hm₁, hp⟩
    | coe x =>
      have hxim : x.im = 0 := (GeneralizedDisc.coe_mem_boundaryCircle_upperHalfPlane x).mp <| by
        rw [← hp, ← hm₁, GeneralizedDisc.boundaryCircle_psl_smul, ← ht]
        exact Set.smul_mem_smul_set (GeneralizedDisc.tangencyPoint_mem_left h)
      let A : SL(2, ℂ) := ⟨Matrix.of ![![0, -1], ![1, -x]], by rw [Matrix.det_fin_two]; simp⟩
      refine ⟨A * m₁, ?_, by rw [QuotientGroup.mk_mul, mul_smul, hp, OnePoint.pslMk_smul,
          OnePoint.smul_some_eq_infty_iff]; change (1 : ℂ) * x + -x = 0; ring⟩
      rw [QuotientGroup.mk_mul, mul_smul, hm₁]; apply GeneralizedDisc.hermMatrix_injective
      rw [hermMatrix_psl_sl]; ext i j; fin_cases i <;> fin_cases j <;> simp [A,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        GeneralizedDisc.hermMatrix_def, RCLike.star_def, Complex.conj_eq_iff_im.mpr hxim]; ring
  set D₂' := (m₂ : PSL(2, ℂ)) • D₂
  have htang' : GeneralizedDisc.upperHalfPlane.AreTangent D₂' :=
    hm₂D ▸ (GeneralizedDisc.areTangent_psl_smul _ _ _).mpr h
  have hα : D₂'.alpha = 0 := (GeneralizedDisc.infty_mem_boundaryCircle D₂').mp <| by
    rw [← hm₂t, ← ht, ← GeneralizedDisc.tangencyPoint_psl_smul (m₂ : PSL(2, ℂ))
      ((GeneralizedDisc.areTangent_psl_smul _ _ _).mpr h)]
    exact GeneralizedDisc.tangencyPoint_mem_right _
  have hb_im : D₂'.beta.im = 1 := by
    simpa [GeneralizedDisc.inversiveProd_upperHalfPlane_left] using htang'.inversiveProd_eq_one
  have hb : D₂'.beta = Complex.I := Complex.ext (by
    have hns := GeneralizedDisc.normSq_beta_eq_one_of_alpha_eq_zero hα
    rw [Complex.normSq_apply, hb_im] at hns; simp; nlinarith) (by simp [hb_im])
  have hg_pos : 0 < D₂'.gamma := by_contra fun hle ↦ by
    push Not at hle; rcases lt_or_eq_of_le hle with hlt | heq
    · refine Set.disjoint_left.mp htang'.disjoint
        ((GeneralizedDisc.coe_mem_openDisc_upperHalfPlane
          (((-D₂'.gamma / 4 : ℝ) : ℂ) * Complex.I)).mpr (by simp; linarith)) ?_
      rw [GeneralizedDisc.coe_mem_openDisc_of_alpha_eq_zero hα, hb]
      simp [RCLike.star_def, Complex.mul_re]; linarith
    · exact htang'.ne_compl (by ext <;> simp [hα, hb, heq])
  set lam := Real.sqrt (4 / D₂'.gamma)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by norm_num) hg_pos)
  have hlam_sq : lam ^ 2 * D₂'.gamma = 4 := by
    rw [Real.sq_sqrt (div_nonneg (by norm_num) hg_pos.le)]; field_simp [hg_pos.ne']
  let S : SL(2, ℂ) := ⟨Matrix.of ![![(lam : ℂ), 0], ![0, (lam : ℂ)⁻¹]], by
    rw [Matrix.det_fin_two]; simp [hlam_pos.ne']⟩
  have hS_smul (D : GeneralizedDisc) (hDα : D.alpha = 0) :
      ((S : PSL(2, ℂ)) • D).hermMatrix = Matrix.of
        ![![0, D.beta], ![star D.beta, ((lam ^ 2 * D.gamma : ℝ) : ℂ)]] := by
    rw [hermMatrix_psl_sl]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        GeneralizedDisc.hermMatrix_def, hDα] <;> field_simp [hlam_pos.ne']
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_infty_iff] at hm₂t
  refine ⟨S * m₂, by rw [QuotientGroup.mk_mul, mul_smul, hm₂D]; exact
      GeneralizedDisc.hermMatrix_injective (by
        rw [hS_smul _ (by simp)]; ext i j; fin_cases i <;> fin_cases j <;> simp),
    by rw [QuotientGroup.mk_mul, mul_smul]; exact GeneralizedDisc.hermMatrix_injective (by
      rw [hS_smul _ hα, hb, hlam_sq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp; norm_num), ?_⟩
  have hmul (i : Fin 2) : (S * m₂) 1 i = (lam : ℂ)⁻¹ * m₂ 1 i := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [S]
  rw [hmul 0, hmul 1]; simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at hm₂t
  linear_combination (lam : ℂ)⁻¹ * hm₂t

private lemma outwardTangent_of_sl_smul_upperHalfPlane {D₁ : GeneralizedDisc} {m : SL(2, ℂ)}
    {t : ℂ} (hD₁ : (m : PSL(2, ℂ)) • D₁ = GeneralizedDisc.upperHalfPlane)
    (hdenom : m 1 0 * t + m 1 1 = 0) :
    outwardTangent D₁ t = -(star (m 1 0) / m 1 0) := by
  have hm10 : m 1 0 ≠ 0 := fun h0 ↦ by
    have hdet := m.fin_two_mul_sub_mul_eq_one
    simp [h0, show m 1 1 = 0 by simpa [h0] using hdenom] at hdet
  have hH : D₁.hermMatrix = (m : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      GeneralizedDisc.upperHalfPlane.hermMatrix * (m : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show D₁ = ((m⁻¹ : SL(2, ℂ)) : PSL(2, ℂ)) • GeneralizedDisc.upperHalfPlane by
        rw [QuotientGroup.mk_inv, ← hD₁, inv_smul_smul], hermMatrix_psl_sl,
      show ((m⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).adjugate =
        (m : Matrix (Fin 2) (Fin 2) ℂ) by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]]
  have hα : (D₁.alpha : ℂ) = Complex.I * (m 0 0 * star (m 1 0) - m 1 0 * star (m 0 0)) := by
    have h := congr_fun (congr_fun hH 0) 0
    have h' : (D₁.alpha : ℂ) = star (m 1 0) * Complex.I * m 0 0 +
        -(star (m 0 0) * Complex.I * m 1 0) := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, GeneralizedDisc.hermMatrix_def,
        RCLike.star_def] using h
    rw [h']; ring
  have hβ : D₁.beta = Complex.I * (m 0 1 * star (m 1 0) - m 1 1 * star (m 0 0)) := by
    have h := congr_fun (congr_fun hH 0) 1
    have h' : D₁.beta = star (m 1 0) * Complex.I * m 0 1 +
        -(star (m 0 0) * Complex.I * m 1 1) := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, GeneralizedDisc.hermMatrix_def,
        RCLike.star_def] using h
    rw [h']; ring
  have hnum : (m 0 0 * t + m 0 1) * m 1 0 = -1 := by
    linear_combination -m.fin_two_mul_sub_mul_eq_one + m 0 0 * hdenom
  rw [outwardTangent_def, hα, hβ]; field_simp [hm10]; ring_nf; rw [Complex.I_sq]
  linear_combination star (m 1 0) * hnum - m 1 0 * star (m 0 0) * hdenom

theorem existsUnique_parabolicAt_of_smul_tangentPair {D₁ D₂ : GeneralizedDisc}
    (h : D₁.AreTangent D₂) {t : ℂ} (ht : GeneralizedDisc.tangencyPoint h = (t : OnePoint ℂ))
    {g : PSL(2, ℂ)} (hg₁ : g • D₁ = D₁) (hg₂ : g • D₂ = D₂) :
    (∃! σ : ℂ, g = parabolicAt t σ) ∧
      ∃ (σ : ℂ) (r : ℝ), g = parabolicAt t σ ∧ σ = (r : ℂ) * star (outwardTangent D₁ t) := by
  obtain ⟨m, hm₁, hm₂, hdenom⟩ := exists_sl_smul_pair_eq_halfPlanes h ht
  have hm10 : m 1 0 ≠ 0 := fun h0 ↦ by
    have hdet := m.fin_two_mul_sub_mul_eq_one
    simp [h0, show m 1 1 = 0 by simpa [h0] using hdenom] at hdet
  obtain ⟨x, hx⟩ := (exists_real_smul_upperHalfPlane_lowerHalfPlaneAt
    ((m : PSL(2, ℂ)) * g * (m : PSL(2, ℂ))⁻¹)).mp
    ⟨by rw [mul_smul, mul_smul, ← hm₁, inv_smul_smul, hg₁],
     by rw [mul_smul, mul_smul, ← hm₂, inv_smul_smul, hg₂]⟩
  have hg_eq : g = parabolicAt t (-(x : ℂ) * m 1 0 ^ 2) := by
    rw [show g = (m : PSL(2, ℂ))⁻¹ * Matrix.ProjectiveSpecialLinearGroup.upperRightHom (x : ℂ) *
      (m : PSL(2, ℂ)) by rw [← hx]; group, sl_inv_mul_upperRightHom_mul_sl m hdenom]
  have hstar_out : star (outwardTangent D₁ t) = -(m 1 0 ^ 2) / (Complex.normSq (m 1 0) : ℂ) := by
    rw [outwardTangent_of_sl_smul_upperHalfPlane hm₁ hdenom, star_neg, star_div₀, star_star,
      show (Complex.normSq (m 1 0) : ℂ) = m 1 0 * star (m 1 0) by
        rw [RCLike.star_def, Complex.mul_conj]]
    field_simp [hm10, star_ne_zero.mpr hm10]
  have hns0 : (Complex.normSq (m 1 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hm10).ne'
  refine ⟨⟨-(x : ℂ) * m 1 0 ^ 2, hg_eq,
      fun σ' hσ' ↦ parabolicAt_injective t (hσ'.symm.trans hg_eq)⟩,
    -(x : ℂ) * m 1 0 ^ 2, x * Complex.normSq (m 1 0), hg_eq,
    by rw [hstar_out]; push_cast; field_simp [hns0]⟩

/-! ### Part 2: Base Patch, Patches, and Discrete Schwarzian -/

/-- First circle of the base patch: Euclidean disc centered at `1 - √3 i` of radius `√3`. -/
def baseCv : GeneralizedDisc :=
  GeneralizedDisc.ofBall (1 - (Real.sqrt 3 : ℂ) * Complex.I) (Real.sqrt 3) (by positivity)
/-- Second circle of the base patch: Euclidean disc centered at `1 + √3 i` of radius `√3`. -/
def baseCw : GeneralizedDisc :=
  GeneralizedDisc.ofBall (1 + (Real.sqrt 3 : ℂ) * Complex.I) (Real.sqrt 3) (by positivity)
/-- Third circle of the base patch (`faceF`): Euclidean disc centered at `-2` of radius `√3`. -/
def baseCa : GeneralizedDisc := GeneralizedDisc.ofBall (-2) (Real.sqrt 3) (by positivity)
/-- Fourth circle of the base patch (`faceG`): Euclidean disc centered at `4` of radius `√3`. -/
def baseCb : GeneralizedDisc := GeneralizedDisc.ofBall 4 (Real.sqrt 3) (by positivity)
theorem baseCv_def : baseCv = GeneralizedDisc.ofBall (1 - (Real.sqrt 3 : ℂ) * Complex.I)
    (Real.sqrt 3) (by positivity) := by rfl
theorem baseCw_def : baseCw = GeneralizedDisc.ofBall (1 + (Real.sqrt 3 : ℂ) * Complex.I)
    (Real.sqrt 3) (by positivity) := by rfl
theorem baseCa_def : baseCa = GeneralizedDisc.ofBall (-2) (Real.sqrt 3) (by positivity) := by rfl
theorem baseCb_def : baseCb = GeneralizedDisc.ofBall 4 (Real.sqrt 3) (by positivity) := by rfl

/-- Intrinsic stabilizer generator `M_s ∈ PSL(2, ℂ)` fixing `baseCv` and `baseCw`. -/
def intrinsicPSL (s : ℝ) : PSL(2, ℂ) := parabolicAt 1 (s : ℂ)
theorem intrinsicPSL_def (s : ℝ) : intrinsicPSL s = parabolicAt 1 (s : ℂ) := by rfl
@[simp, grind =] theorem intrinsicPSL_zero : intrinsicPSL 0 = 1 := by simp [intrinsicPSL_def]
theorem intrinsicPSL_add (s₁ s₂ : ℝ) :
    intrinsicPSL (s₁ + s₂) = intrinsicPSL s₁ * intrinsicPSL s₂ := by
  simp [intrinsicPSL_def, parabolicAt_add]
@[simp] theorem intrinsicPSL_neg (s : ℝ) : intrinsicPSL (-s) = (intrinsicPSL s)⁻¹ := by
  simp [intrinsicPSL_def]
theorem intrinsicPSL_injective : Function.Injective intrinsicPSL := fun _ _ h ↦
  Complex.ofReal_injective (parabolicAt_injective 1 h)

private lemma intrinsicPSL_smul_ofBall_one_pm_sqrt3 (s σ : ℝ) (hσ : σ ^ 2 = 1) :
    intrinsicPSL s • GeneralizedDisc.ofBall (1 + (σ * Real.sqrt 3 : ℂ) * Complex.I)
        (Real.sqrt 3) (by positivity) =
      GeneralizedDisc.ofBall (1 + (σ * Real.sqrt 3 : ℂ) * Complex.I)
        (Real.sqrt 3) (by positivity) := by
  rw [intrinsicPSL_def, parabolicAt_def]; apply GeneralizedDisc.hermMatrix_injective
  rw [hermMatrix_psl_sl]
  have hns : Complex.normSq (1 + (σ * Real.sqrt 3 : ℂ) * Complex.I) = 4 := by
    simp [Complex.normSq_apply]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hσ]
  have hrne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      GeneralizedDisc.hermMatrix_def, hns] <;> field_simp [hrne] <;> ring

@[simp] theorem intrinsicPSL_smul_baseCv (s : ℝ) : intrinsicPSL s • baseCv = baseCv := by
  simpa [baseCv_def, sub_eq_add_neg] using
    intrinsicPSL_smul_ofBall_one_pm_sqrt3 s (-1) (by norm_num)
@[simp] theorem intrinsicPSL_smul_baseCw (s : ℝ) : intrinsicPSL s • baseCw = baseCw := by
  simpa [baseCw_def] using intrinsicPSL_smul_ofBall_one_pm_sqrt3 s 1 (by norm_num)

private lemma areTangent_baseBall {c₁ c₂ : ℂ} (h : Complex.normSq (c₁ - c₂) = 12) :
    (GeneralizedDisc.ofBall c₁ (Real.sqrt 3) (by positivity)).AreTangent
      (GeneralizedDisc.ofBall c₂ (Real.sqrt 3) (by positivity)) := by
  rw [GeneralizedDisc.areTangent_ofBall_iff, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
    rw [← Complex.normSq_eq_norm_sq, h]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
private lemma tangencyPoint_baseBall {c₁ c₂ : ℂ}
    (h : (GeneralizedDisc.ofBall c₁ (Real.sqrt 3) (by positivity)).AreTangent
      (GeneralizedDisc.ofBall c₂ (Real.sqrt 3) (by positivity))) :
    GeneralizedDisc.tangencyPoint h = (((c₁ + c₂) / 2 : ℂ) : OnePoint ℂ) := by
  have hr : Real.sqrt 3 ≠ 0 := by positivity
  rw [GeneralizedDisc.tangencyPoint_ofBall_ofBall]; congr 2; push_cast; field_simp [hr]; ring
theorem baseCv_areTangent_baseCw : baseCv.AreTangent baseCw := by
  rw [baseCv_def, baseCw_def]; exact areTangent_baseBall (by
    simp [Complex.normSq_apply]; ring_nf; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
theorem baseCw_areTangent_baseCa : baseCw.AreTangent baseCa :=
  areTangent_baseBall (by simp [Complex.normSq_apply]; ring_nf)
theorem baseCa_areTangent_baseCv : baseCa.AreTangent baseCv :=
  areTangent_baseBall (by simp [Complex.normSq_apply]; ring_nf)
theorem baseCv_areTangent_baseCb : baseCv.AreTangent baseCb :=
  areTangent_baseBall (by simp [Complex.normSq_apply]; ring_nf)
theorem baseCb_areTangent_baseCw : baseCb.AreTangent baseCw :=
  areTangent_baseBall (by simp [Complex.normSq_apply]; ring_nf)
@[simp] theorem tangencyPoint_baseCv_baseCw :
    GeneralizedDisc.tangencyPoint baseCv_areTangent_baseCw = ((1 : ℂ) : OnePoint ℂ) := by
  simpa [baseCv_def, baseCw_def] using tangencyPoint_baseBall baseCv_areTangent_baseCw
theorem outwardTangent_baseCv_one : outwardTangent baseCv 1 = 1 := by
  rw [outwardTangent_def, baseCv_def, GeneralizedDisc.alpha_ofBall, GeneralizedDisc.beta_ofBall]
  have hr : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast; field_simp [hr]; ring_nf; rw [Complex.I_sq]; ring
theorem existsUnique_intrinsicPSL_of_smul_baseCv_baseCw {g : PSL(2, ℂ)}
    (hv : g • baseCv = baseCv) (hw : g • baseCw = baseCw) : ∃! s : ℝ, g = intrinsicPSL s := by
  obtain ⟨⟨σ, hσ, huniq⟩, σ', r, hσ', hre⟩ :=
    existsUnique_parabolicAt_of_smul_tangentPair baseCv_areTangent_baseCw
      tangencyPoint_baseCv_baseCw hv hw
  rw [huniq σ' hσ', outwardTangent_baseCv_one, star_one, mul_one] at hre
  exact ⟨r, hσ.trans (by rw [hre, intrinsicPSL_def]), fun s' hs' ↦
    intrinsicPSL_injective (hs'.symm.trans (hσ.trans (by rw [hre, intrinsicPSL_def])))⟩

/-- A combinatorial patch `{v, w | a, b}` formed by faces `{v, w, a}` and `{w, v, b}`. -/
@[ext] structure CombPatch (V : Type*) where
  /-- Initial vertex of the shared edge. -/ v : V
  /-- Terminal vertex of the shared edge. -/ w : V
  /-- Opposite vertex in face `f`. -/ a : V
  /-- Opposite vertex in face `g`. -/ b : V
namespace CombPatch
variable {V : Type*} (p : CombPatch V)
/-- The three vertices `(v, w, a)` of face `f`. -/ def faceF : Fin 3 → V := ![p.v, p.w, p.a]
/-- The three vertices `(w, v, b)` of face `g`. -/ def faceG : Fin 3 → V := ![p.w, p.v, p.b]
/-- Flipping the patch reverses the shared edge and swaps `f` and `g`. -/
def flip : CombPatch V := ⟨p.w, p.v, p.b, p.a⟩
@[simp, grind =] theorem flip_flip : p.flip.flip = p := by ext <;> rfl
end CombPatch

/-- A geometric patch `{C_v, C_w | C_a, C_b}` of four generalized discs forming two contiguous
tangent triples sharing edge `{C_v, C_w}`. -/
@[ext] structure GeometricPatch where
  /-- Circle at vertex `v`. -/ cv : GeneralizedDisc
  /-- Circle at vertex `w`. -/ cw : GeneralizedDisc
  /-- Opposite circle `C_a` in face `f`. -/ ca : GeneralizedDisc
  /-- Opposite circle `C_b` in face `g`. -/ cb : GeneralizedDisc
  /-- External tangency between `C_v` and `C_w`. -/ tangVW : cv.AreTangent cw
  /-- External tangency between `C_w` and `C_a`. -/ tangWA : cw.AreTangent ca
  /-- External tangency between `C_a` and `C_v`. -/ tangAV : ca.AreTangent cv
  /-- External tangency between `C_v` and `C_b`. -/ tangVB : cv.AreTangent cb
  /-- External tangency between `C_b` and `C_w`. -/ tangBC : cb.AreTangent cw

namespace GeometricPatch
section BasicAPI
variable (P : GeometricPatch)
/-- The first tangent triple `(C_v, C_w, C_a)`. -/
def faceF : TangentTriple := ⟨P.cv, P.cw, P.ca, P.tangVW, P.tangWA, P.tangAV⟩
/-- The second tangent triple `(C_w, C_v, C_b)`. -/
def faceG : TangentTriple := ⟨P.cw, P.cv, P.cb, P.tangVW.symm, P.tangVB, P.tangBC⟩
/-- The tangency point `t_e` of the shared edge `{C_v, C_w}`. -/
def tangPt : OnePoint ℂ := GeneralizedDisc.tangencyPoint P.tangVW
/-- Reversing the shared edge swaps faces `f` and `g`. -/
def flip : GeometricPatch :=
  ⟨P.cw, P.cv, P.cb, P.ca, P.tangVW.symm, P.tangVB, P.tangBC, P.tangWA, P.tangAV⟩
theorem faceF_def : P.faceF = ⟨P.cv, P.cw, P.ca, P.tangVW, P.tangWA, P.tangAV⟩ := by rfl
theorem faceG_def : P.faceG = ⟨P.cw, P.cv, P.cb, P.tangVW.symm, P.tangVB, P.tangBC⟩ := by rfl
theorem tangPt_def : P.tangPt = GeneralizedDisc.tangencyPoint P.tangVW := by rfl
theorem flip_def : P.flip =
    ⟨P.cw, P.cv, P.cb, P.ca, P.tangVW.symm, P.tangVB, P.tangBC, P.tangWA, P.tangAV⟩ := by rfl
@[simp, grind =] theorem faceF_d0 : P.faceF.d0 = P.cv := by rfl
@[simp, grind =] theorem faceF_d1 : P.faceF.d1 = P.cw := by rfl
@[simp, grind =] theorem faceF_d2 : P.faceF.d2 = P.ca := by rfl
@[simp, grind =] theorem faceG_d0 : P.faceG.d0 = P.cw := by rfl
@[simp, grind =] theorem faceG_d1 : P.faceG.d1 = P.cv := by rfl
@[simp, grind =] theorem faceG_d2 : P.faceG.d2 = P.cb := by rfl
@[simp] theorem faceF_t01 : P.faceF.t01 = P.tangPt := by
  rw [TangentTriple.t01_def, faceF_def, tangPt_def]
@[simp] theorem faceG_t01 : P.faceG.t01 = P.tangPt := by
  rw [TangentTriple.t01_def, faceG_def, tangPt_def]; exact GeneralizedDisc.tangencyPoint_comm _
@[simp, grind =] theorem flip_flip : P.flip.flip = P := by ext <;> rfl
@[simp] theorem faceF_flip : P.flip.faceF = P.faceG := by ext <;> rfl
@[simp] theorem faceG_flip : P.flip.faceG = P.faceF := by ext <;> rfl
@[simp] theorem tangPt_flip : P.flip.tangPt = P.tangPt := by
  rw [tangPt_def, flip_def, tangPt_def]; exact GeneralizedDisc.tangencyPoint_comm _
end BasicAPI

/-- Left action of `PSL(2, ℂ)` on `GeometricPatch`. -/
instance instMulActionPSL : MulAction PSL(2, ℂ) GeometricPatch where
  smul m P :=
    { cv := m • P.cv, cw := m • P.cw, ca := m • P.ca, cb := m • P.cb
      tangVW := (GeneralizedDisc.areTangent_psl_smul m P.cv P.cw).mpr P.tangVW
      tangWA := (GeneralizedDisc.areTangent_psl_smul m P.cw P.ca).mpr P.tangWA
      tangAV := (GeneralizedDisc.areTangent_psl_smul m P.ca P.cv).mpr P.tangAV
      tangVB := (GeneralizedDisc.areTangent_psl_smul m P.cv P.cb).mpr P.tangVB
      tangBC := (GeneralizedDisc.areTangent_psl_smul m P.cb P.cw).mpr P.tangBC }
  one_smul _ := GeometricPatch.ext (one_smul _ _) (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ :=
    GeometricPatch.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
variable (m : PSL(2, ℂ)) (P : GeometricPatch)
@[simp, grind =] theorem cv_smul : (m • P).cv = m • P.cv := by rfl
@[simp, grind =] theorem cw_smul : (m • P).cw = m • P.cw := by rfl
@[simp, grind =] theorem ca_smul : (m • P).ca = m • P.ca := by rfl
@[simp, grind =] theorem cb_smul : (m • P).cb = m • P.cb := by rfl
@[simp] theorem faceF_smul : (m • P).faceF = m • P.faceF := by ext <;> simp [faceF_def]
@[simp] theorem faceG_smul : (m • P).faceG = m • P.faceG := by ext <;> simp [faceG_def]
@[simp] theorem flip_smul : (m • P).flip = m • P.flip := by ext <;> rfl
@[simp] theorem tangPt_smul : (m • P).tangPt = m • P.tangPt := by
  rw [← faceF_t01, faceF_smul, TangentTriple.t01_psl_smul, faceF_t01]
end GeometricPatch

/-- Standard base patch `p_Δ` with circles of radius `√3` around `1 ∓ √3 i`, `-2`, and `4`. -/
def basePatch : GeometricPatch :=
  ⟨baseCv, baseCw, baseCa, baseCb, baseCv_areTangent_baseCw, baseCw_areTangent_baseCa,
    baseCa_areTangent_baseCv, baseCv_areTangent_baseCb, baseCb_areTangent_baseCw⟩
theorem basePatch_def : basePatch =
    ⟨baseCv, baseCw, baseCa, baseCb, baseCv_areTangent_baseCw, baseCw_areTangent_baseCa,
      baseCa_areTangent_baseCv, baseCv_areTangent_baseCb, baseCb_areTangent_baseCw⟩ := by rfl
@[simp, grind =] theorem basePatch_cv : basePatch.cv = baseCv := by rfl
@[simp, grind =] theorem basePatch_cw : basePatch.cw = baseCw := by rfl
@[simp, grind =] theorem basePatch_ca : basePatch.ca = baseCa := by rfl
@[simp, grind =] theorem basePatch_cb : basePatch.cb = baseCb := by rfl
@[simp] theorem basePatch_tangPt : basePatch.tangPt = ((1 : ℂ) : OnePoint ℂ) :=
  tangencyPoint_baseCv_baseCw
theorem basePatch_tangPt_ne_infty : basePatch.tangPt ≠ ∞ := by
  rw [basePatch_tangPt]; exact OnePoint.coe_ne_infty 1
theorem basePatch_faceF_t12 :
    basePatch.faceF.t12 = ((-1 / 2 + Real.sqrt 3 / 2 * Complex.I : ℂ) : OnePoint ℂ) := by
  simpa [TangentTriple.t12_def, baseCw_def, baseCa_def] using
    (tangencyPoint_baseBall basePatch.faceF.tang12).trans (by congr 2; ring)
theorem basePatch_faceF_t20 :
    basePatch.faceF.t20 = ((-1 / 2 - Real.sqrt 3 / 2 * Complex.I : ℂ) : OnePoint ℂ) := by
  simpa [TangentTriple.t20_def, baseCa_def, baseCv_def] using
    (tangencyPoint_baseBall basePatch.faceF.tang20).trans (by congr 2; ring)
theorem basePatch_faceG_t12 :
    basePatch.faceG.t12 = ((5 / 2 - Real.sqrt 3 / 2 * Complex.I : ℂ) : OnePoint ℂ) := by
  simpa [TangentTriple.t12_def, baseCv_def, baseCb_def] using
    (tangencyPoint_baseBall basePatch.faceG.tang12).trans (by congr 2; ring)
theorem basePatch_faceG_t20 :
    basePatch.faceG.t20 = ((5 / 2 + Real.sqrt 3 / 2 * Complex.I : ℂ) : OnePoint ℂ) := by
  simpa [TangentTriple.t20_def, baseCb_def, baseCw_def] using
    (tangencyPoint_baseBall basePatch.faceG.tang20).trans (by congr 2; ring)

/-- Directed Möbius edge derivative `M_F(e) = m_g⁻¹ ∘ m_f` of a map of patches `P ↦ P'`. -/
def edgeMobius (P P' : GeometricPatch) : PSL(2, ℂ) :=
  (TangentTriple.faceMap P.faceG P'.faceG)⁻¹ * TangentTriple.faceMap P.faceF P'.faceF
theorem edgeMobius_def (P P' : GeometricPatch) : edgeMobius P P' =
    (TangentTriple.faceMap P.faceG P'.faceG)⁻¹ * TangentTriple.faceMap P.faceF P'.faceF := by rfl
theorem edgeMobius_smul_cv (P P' : GeometricPatch) : edgeMobius P P' • P.cv = P.cv := by
  rw [edgeMobius_def, mul_smul, inv_smul_eq_iff]
  simpa [TangentTriple.d0_psl_smul, TangentTriple.d1_psl_smul] using
    (congr_arg TangentTriple.d0 (TangentTriple.faceMap_smul P.faceF P'.faceF)).trans
      (congr_arg TangentTriple.d1 (TangentTriple.faceMap_smul P.faceG P'.faceG)).symm
theorem edgeMobius_smul_cw (P P' : GeometricPatch) : edgeMobius P P' • P.cw = P.cw := by
  rw [edgeMobius_def, mul_smul, inv_smul_eq_iff]
  simpa [TangentTriple.d1_psl_smul, TangentTriple.d0_psl_smul] using
    (congr_arg TangentTriple.d1 (TangentTriple.faceMap_smul P.faceF P'.faceF)).trans
      (congr_arg TangentTriple.d0 (TangentTriple.faceMap_smul P.faceG P'.faceG)).symm
theorem edgeMobius_smul_tangPt (P P' : GeometricPatch) :
    edgeMobius P P' • P.tangPt = P.tangPt := by
  rw [edgeMobius_def, mul_smul, inv_smul_eq_iff]
  conv_lhs => rw [← P.faceF_t01, ← TangentTriple.t01_psl_smul, TangentTriple.faceMap_smul,
    P'.faceF_t01, ← P'.faceG_t01, ← TangentTriple.faceMap_smul P.faceG P'.faceG,
    TangentTriple.t01_psl_smul, P.faceG_t01]
@[simp] theorem edgeMobius_flip (P P' : GeometricPatch) :
    edgeMobius P.flip P'.flip = (edgeMobius P P')⁻¹ := by simp [edgeMobius_def]
@[simp] theorem edgeMobius_postcomp (m : PSL(2, ℂ)) (P P' : GeometricPatch) :
    edgeMobius P (m • P') = edgeMobius P P' := by
  simp only [edgeMobius_def, GeometricPatch.faceF_smul, GeometricPatch.faceG_smul,
    TangentTriple.faceMap_smul_right, _root_.mul_inv_rev]; group
@[simp] theorem edgeMobius_precomp (m : PSL(2, ℂ)) (P P' : GeometricPatch) :
    edgeMobius (m • P) P' = m * edgeMobius P P' * m⁻¹ := by
  simp only [edgeMobius_def, GeometricPatch.faceF_smul, GeometricPatch.faceG_smul,
    TangentTriple.faceMap_smul_left, _root_.mul_inv_rev, inv_inv, mul_assoc]
@[simp] theorem edgeMobius_self (P : GeometricPatch) : edgeMobius P P = 1 := by
  rw [edgeMobius_def, TangentTriple.faceMap_self, TangentTriple.faceMap_self, inv_one, one_mul]
theorem edgeMobius_smul_self (m : PSL(2, ℂ)) (P : GeometricPatch) :
    edgeMobius P (m • P) = 1 := by simp

/-- Finite complex coordinate of `P.tangPt` when `P.tangPt ≠ ∞`. -/
def tangCoord (P : GeometricPatch) (_ht : P.tangPt ≠ ∞) : ℂ := P.tangPt.elim 0 id
@[simp] theorem coe_tangCoord (P : GeometricPatch) (ht : P.tangPt ≠ ∞) :
    (tangCoord P ht : OnePoint ℂ) = P.tangPt := by
  cases h : P.tangPt with | infty => exact absurd h ht | coe z => simp [tangCoord, h]
theorem tangCoord_eq_iff (P : GeometricPatch) (ht : P.tangPt ≠ ∞) (t : ℂ) :
    tangCoord P ht = t ↔ P.tangPt = (t : OnePoint ℂ) := by
  rw [← coe_tangCoord P ht, OnePoint.coe_eq_coe]
@[simp] theorem tangCoord_flip (P : GeometricPatch) (ht : P.tangPt ≠ ∞) :
    tangCoord P.flip (by simpa using ht) = tangCoord P ht := by
  rw [tangCoord_eq_iff, GeometricPatch.tangPt_flip, coe_tangCoord]
@[simp] theorem tangCoord_basePatch : tangCoord basePatch basePatch_tangPt_ne_infty = 1 := by
  rw [tangCoord_eq_iff, basePatch_tangPt]

theorem edgeMobius_eq_one_or_isParabolic (P P' : GeometricPatch) :
    edgeMobius P P' = 1 ∨ Matrix.ProjectiveSpecialLinearGroup.IsParabolic (edgeMobius P P') := by
  have hpar {t σ : ℂ} {g : PSL(2, ℂ)} (hg : g = parabolicAt t σ) :
      g = 1 ∨ Matrix.ProjectiveSpecialLinearGroup.IsParabolic g :=
    hg ▸ parabolicAt_def t σ ▸
      Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four
        (by rw [parabolicMat_trace]; norm_num)
  by_cases ht : P.tangPt = ∞
  · obtain ⟨m, hm⟩ := MulAction.exists_smul_eq PSL(2, ℂ) P.tangPt ((0 : ℂ) : OnePoint ℂ)
    have ht' : (m • P).tangPt ≠ ∞ := by rw [GeometricPatch.tangPt_smul, hm]; simp
    obtain ⟨σ, hσ, -⟩ := (existsUnique_parabolicAt_of_smul_tangentPair (m • P).tangVW
      (coe_tangCoord (m • P) ht').symm (edgeMobius_smul_cv (m • P) P')
      (edgeMobius_smul_cw (m • P) P')).1
    rw [edgeMobius_precomp] at hσ; rcases hpar hσ with h1 | hp
    · left; exact conj_eq_one_iff.mp (by simpa [mul_assoc] using h1)
    · right; rwa [Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff] at hp
  · exact hpar (existsUnique_parabolicAt_of_smul_tangentPair P.tangVW
      (coe_tangCoord P ht).symm (edgeMobius_smul_cv P P')
      (edgeMobius_smul_cw P P')).1.choose_spec.1

private lemma existsUnique_discreteSchwarzian (P P' : GeometricPatch) (ht : P.tangPt ≠ ∞) :
    ∃! σ : ℂ, edgeMobius P P' = parabolicAt (tangCoord P ht) σ :=
  (existsUnique_parabolicAt_of_smul_tangentPair P.tangVW (coe_tangCoord P ht).symm
    (edgeMobius_smul_cv P P') (edgeMobius_smul_cw P P')).1

/-- **Discrete Schwarzian derivative** `\Sigma_F(e)` for a patch map `P ↦ P'`
at a finite tangency point `P.tangPt ≠ ∞`. -/
def discreteSchwarzian (P P' : GeometricPatch) (ht : P.tangPt ≠ ∞) : ℂ :=
  Classical.choose (existsUnique_discreteSchwarzian P P' ht).exists
theorem edgeMobius_eq_parabolicAt (P P' : GeometricPatch) (ht : P.tangPt ≠ ∞) :
    edgeMobius P P' = parabolicAt (tangCoord P ht) (discreteSchwarzian P P' ht) :=
  Classical.choose_spec (existsUnique_discreteSchwarzian P P' ht).exists
theorem discreteSchwarzian_eq_iff (P P' : GeometricPatch) (ht : P.tangPt ≠ ∞) (σ : ℂ) :
    discreteSchwarzian P P' ht = σ ↔ edgeMobius P P' = parabolicAt (tangCoord P ht) σ :=
  ⟨fun h ↦ h ▸ edgeMobius_eq_parabolicAt P P' ht, fun h ↦
    (existsUnique_discreteSchwarzian P P' ht).unique (edgeMobius_eq_parabolicAt P P' ht) h⟩
@[simp] theorem discreteSchwarzian_flip (P P' : GeometricPatch) (ht : P.tangPt ≠ ∞) :
    discreteSchwarzian P.flip P'.flip (by simpa using ht) = -discreteSchwarzian P P' ht := by
  rw [discreteSchwarzian_eq_iff, edgeMobius_flip, edgeMobius_eq_parabolicAt P P' ht,
    tangCoord_flip, parabolicAt_neg]
@[simp] theorem discreteSchwarzian_eq_zero_iff (P P' : GeometricPatch) (ht : P.tangPt ≠ ∞) :
    discreteSchwarzian P P' ht = 0 ↔ edgeMobius P P' = 1 := by
  rw [discreteSchwarzian_eq_iff, parabolicAt_zero]
@[simp] theorem discreteSchwarzian_postcomp (m : PSL(2, ℂ)) (P P' : GeometricPatch)
    (ht : P.tangPt ≠ ∞) : discreteSchwarzian P (m • P') ht = discreteSchwarzian P P' ht := by
  rw [discreteSchwarzian_eq_iff, edgeMobius_postcomp, edgeMobius_eq_parabolicAt]
theorem discreteSchwarzian_smul_self (m : PSL(2, ℂ)) (P : GeometricPatch)
    (ht : P.tangPt ≠ ∞) : discreteSchwarzian P (m • P) ht = 0 := by simp

theorem discreteSchwarzian_precomp (m : SL(2, ℂ)) (P P' : GeometricPatch) (ht : P.tangPt ≠ ∞)
    (hdenom : m 1 0 * tangCoord P ht + m 1 1 ≠ 0) :
    let ht' : ((m : PSL(2, ℂ)) • P).tangPt ≠ ∞ := by
      rw [GeometricPatch.tangPt_smul, ← coe_tangCoord P ht, OnePoint.pslMk_smul]
      exact mt OnePoint.smul_some_eq_infty_iff.mp hdenom
    discreteSchwarzian ((m : PSL(2, ℂ)) • P) P' ht' =
      discreteSchwarzian P P' ht * (m 1 0 * tangCoord P ht + m 1 1) ^ 2 := by
  intro ht'; set τ := tangCoord P ht
  have ht'_val : tangCoord ((m : PSL(2, ℂ)) • P) ht' =
      (m 0 0 * τ + m 0 1) / (m 1 0 * τ + m 1 1) := by
    rw [tangCoord_eq_iff, GeometricPatch.tangPt_smul, ← coe_tangCoord P ht, OnePoint.pslMk_smul,
      OnePoint.smul_some_eq_ite]; simp [τ, hdenom]
  rw [discreteSchwarzian_eq_iff, ht'_val, edgeMobius_precomp, edgeMobius_eq_parabolicAt P P' ht]
  have hconj := sl_inv_mul_parabolicAt_mul_sl m
    (σ := discreteSchwarzian P P' ht * (m 1 0 * τ + m 1 1) ^ 2) hdenom
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hdenom)] at hconj
  rw [← hconj]; simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

theorem discreteSchwarzian_real_mul_conj_outwardTangent (P P' : GeometricPatch)
    (ht : P.tangPt ≠ ∞) :
    ∃ r : ℝ, discreteSchwarzian P P' ht =
      (r : ℂ) * star (outwardTangent P.cv (tangCoord P ht)) := by
  obtain ⟨⟨σ, _, huniq⟩, σ', r, hσ', hre⟩ :=
    existsUnique_parabolicAt_of_smul_tangentPair P.tangVW (coe_tangCoord P ht).symm
      (edgeMobius_smul_cv P P') (edgeMobius_smul_cw P P')
  rw [huniq (discreteSchwarzian P P' ht) (edgeMobius_eq_parabolicAt P P' ht), ← huniq σ' hσ']
  exact ⟨r, hre⟩

/-! ### Part 3: Intrinsic Schwarzian, Recovery, Samples -/

private lemma existsUnique_intrinsicSchwarzian (P : GeometricPatch) :
    ∃! s : ℝ, edgeMobius basePatch P = intrinsicPSL s :=
  existsUnique_intrinsicPSL_of_smul_baseCv_baseCw
    (edgeMobius_smul_cv basePatch P) (edgeMobius_smul_cw basePatch P)

namespace GeometricPatch
/-- **Intrinsic schwarzian** of a geometric patch `P`. -/
def intrinsicSchwarzian (P : GeometricPatch) : ℝ :=
  Classical.choose (existsUnique_intrinsicSchwarzian P).exists
theorem edgeMobius_basePatch (P : GeometricPatch) :
    edgeMobius basePatch P = intrinsicPSL P.intrinsicSchwarzian :=
  Classical.choose_spec (existsUnique_intrinsicSchwarzian P).exists
theorem intrinsicSchwarzian_eq_iff (P : GeometricPatch) (s : ℝ) :
    P.intrinsicSchwarzian = s ↔ edgeMobius basePatch P = intrinsicPSL s :=
  ⟨fun h ↦ h ▸ edgeMobius_basePatch P, fun h ↦
    (existsUnique_intrinsicSchwarzian P).unique (edgeMobius_basePatch P) h⟩
theorem coe_intrinsicSchwarzian_eq_discreteSchwarzian (P : GeometricPatch) :
    (P.intrinsicSchwarzian : ℂ) = discreteSchwarzian basePatch P basePatch_tangPt_ne_infty := by
  symm; rw [discreteSchwarzian_eq_iff, tangCoord_basePatch, ← intrinsicPSL_def,
    ← edgeMobius_basePatch]
@[simp] theorem intrinsicSchwarzian_smul (m : PSL(2, ℂ)) (P : GeometricPatch) :
    (m • P).intrinsicSchwarzian = P.intrinsicSchwarzian := by
  rw [intrinsicSchwarzian_eq_iff, edgeMobius_postcomp, edgeMobius_basePatch]
end GeometricPatch

/-- Symmetry `z ↦ 2 - z` of `basePatch` in `SL(2, ℂ)`, mapping `basePatch ↦ basePatch.flip`. -/
def baseFlipMat : SL(2, ℂ) :=
  ⟨Matrix.of ![![Complex.I, -2 * Complex.I], ![0, -Complex.I]], by rw [Matrix.det_fin_two]; simp⟩

private lemma baseFlipMat_smul_ofBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (baseFlipMat : PSL(2, ℂ)) • GeneralizedDisc.ofBall c r hr =
      GeneralizedDisc.ofBall (2 - c) r hr := by
  apply GeneralizedDisc.hermMatrix_injective; rw [hermMatrix_psl_sl]
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsub : (Complex.normSq (2 - c) : ℂ) = Complex.normSq c - 2 * (c + star c) + 4 := by
    apply Complex.ext <;> simp [Complex.normSq_apply, RCLike.star_def]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [baseFlipMat, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      GeneralizedDisc.hermMatrix_def, hsub, RCLike.star_def, map_ofNat] <;>
    field_simp [hrne] <;> ring_nf <;> simp [Complex.I_sq]; ring

@[simp] theorem baseFlipMat_smul_basePatch :
    (baseFlipMat : PSL(2, ℂ)) • basePatch = basePatch.flip := by
  have h {c₁ c₂ : ℂ} (hc : 2 - c₁ = c₂) : (baseFlipMat : PSL(2, ℂ)) •
      GeneralizedDisc.ofBall c₁ (Real.sqrt 3) (by positivity) =
      GeneralizedDisc.ofBall c₂ (Real.sqrt 3) (by positivity) :=
    hc ▸ baseFlipMat_smul_ofBall c₁ (by positivity)
  exact GeometricPatch.ext
    (by change _ • baseCv = baseCw; rw [baseCv_def, baseCw_def]; exact h (by ring))
    (by change _ • baseCw = baseCv; rw [baseCv_def, baseCw_def]; exact h (by ring))
    (by change _ • baseCa = baseCb; rw [baseCa_def, baseCb_def]; exact h (by norm_num))
    (by change _ • baseCb = baseCa; rw [baseCa_def, baseCb_def]; exact h (by norm_num))

@[simp] theorem GeometricPatch.intrinsicSchwarzian_flip (P : GeometricPatch) :
    P.flip.intrinsicSchwarzian = P.intrinsicSchwarzian := by
  rw [GeometricPatch.intrinsicSchwarzian_eq_iff]
  have hflip : edgeMobius basePatch P.flip =
      (baseFlipMat : PSL(2, ℂ))⁻¹ * (edgeMobius basePatch P)⁻¹ * (baseFlipMat : PSL(2, ℂ)) := by
    rw [← edgeMobius_flip basePatch P, ← baseFlipMat_smul_basePatch, edgeMobius_precomp]; group
  rw [hflip, edgeMobius_basePatch, ← intrinsicPSL_neg, intrinsicPSL_def, intrinsicPSL_def]
  have hconj := sl_inv_mul_parabolicAt_mul_sl baseFlipMat (τ := 1)
    (σ := (-P.intrinsicSchwarzian : ℝ)) (by simp [baseFlipMat])
  have hval : (baseFlipMat 0 0 * (1 : ℂ) + baseFlipMat 0 1) /
      (baseFlipMat 1 0 * 1 + baseFlipMat 1 1) = 1 := by
    simp only [baseFlipMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [Complex.I_ne_zero]; ring
  rw [hval, show (baseFlipMat 1 0 * (1 : ℂ) + baseFlipMat 1 1) ^ 2 = -1 by simp [baseFlipMat],
    div_neg, div_one] at hconj
  simpa using hconj

theorem existsUnique_psl_smul_of_intrinsicSchwarzian_eq {P₁ P₂ : GeometricPatch}
    (hs : P₁.intrinsicSchwarzian = P₂.intrinsicSchwarzian) :
    ∃! m : PSL(2, ℂ), m • P₂ = P₁ := by
  set m := TangentTriple.faceMap P₂.faceF P₁.faceF
  have hF : m • P₂.faceF = P₁.faceF := TangentTriple.faceMap_smul _ _
  have hmG : m • P₂.faceG = P₁.faceG := by
    have heq : edgeMobius basePatch P₁ = edgeMobius basePatch P₂ := by
      rw [P₁.edgeMobius_basePatch, P₂.edgeMobius_basePatch, hs]
    simp only [edgeMobius_def] at heq
    rw [(TangentTriple.faceMap_trans basePatch.faceF P₂.faceF P₁.faceF).symm] at heq
    have h1 := congr_arg Inv.inv
      (congr_arg (· * (TangentTriple.faceMap basePatch.faceF P₂.faceF)⁻¹) heq)
    simp only [mul_assoc, mul_inv_cancel, mul_one, _root_.mul_inv_rev, inv_inv] at h1
    rw [← TangentTriple.faceMap_smul basePatch.faceG P₂.faceG, ← mul_smul,
      ← eq_mul_of_inv_mul_eq h1, TangentTriple.faceMap_smul]
  refine ⟨m, GeometricPatch.ext (by simpa using congr_arg TangentTriple.d0 hF)
    (by simpa using congr_arg TangentTriple.d1 hF) (by simpa using congr_arg TangentTriple.d2 hF)
    (by simpa using congr_arg TangentTriple.d2 hmG), fun m' hm' ↦ ?_⟩
  dsimp only at hm'; symm; rw [TangentTriple.faceMap_eq_iff, ← GeometricPatch.faceF_smul, hm']

@[simp] theorem intrinsicSchwarzian_basePatch : basePatch.intrinsicSchwarzian = 0 := by
  rw [GeometricPatch.intrinsicSchwarzian_eq_iff, intrinsicPSL_zero, edgeMobius_self]

private lemma faceMap_intrinsicPSL_inv_smul (T : TangentTriple) (s : ℝ) :
    let m := TangentTriple.faceMap basePatch.faceF T * (intrinsicPSL s)⁻¹
    m • baseCv = T.d0 ∧ m • baseCw = T.d1 :=
  ⟨by rw [mul_smul, ← intrinsicPSL_neg, intrinsicPSL_smul_baseCv, ← basePatch_cv,
      ← basePatch.faceF_d0, ← TangentTriple.d0_psl_smul, TangentTriple.faceMap_smul],
   by rw [mul_smul, ← intrinsicPSL_neg, intrinsicPSL_smul_baseCw, ← basePatch_cw,
      ← basePatch.faceF_d1, ← TangentTriple.d1_psl_smul, TangentTriple.faceMap_smul]⟩

/-- Recovery of a geometric patch from its first face `T` and intrinsic
schwarzian `s`: `cb = (m_f ∘ M_s⁻¹)(baseCb)`. -/
def patchOfFaceAndSchwarzian (T : TangentTriple) (s : ℝ) : GeometricPatch :=
  let m := TangentTriple.faceMap basePatch.faceF T * (intrinsicPSL s)⁻¹
  let hm := faceMap_intrinsicPSL_inv_smul T s
  { cv := T.d0, cw := T.d1, ca := T.d2, cb := m • baseCb
    tangVW := T.tang01, tangWA := T.tang12, tangAV := T.tang20
    tangVB := hm.1 ▸ (GeneralizedDisc.areTangent_psl_smul m _ _).mpr baseCv_areTangent_baseCb
    tangBC := hm.2 ▸ (GeneralizedDisc.areTangent_psl_smul m _ _).mpr baseCb_areTangent_baseCw }

@[simp] theorem patchOfFaceAndSchwarzian_faceF (T : TangentTriple) (s : ℝ) :
    (patchOfFaceAndSchwarzian T s).faceF = T := by ext <;> rfl
@[simp] theorem patchOfFaceAndSchwarzian_cb (T : TangentTriple) (s : ℝ) :
    (patchOfFaceAndSchwarzian T s).cb =
      (TangentTriple.faceMap basePatch.faceF T * (intrinsicPSL s)⁻¹) • baseCb := by rfl

@[simp] theorem patchOfFaceAndSchwarzian_intrinsicSchwarzian (T : TangentTriple) (s : ℝ) :
    (patchOfFaceAndSchwarzian T s).intrinsicSchwarzian = s := by
  rw [GeometricPatch.intrinsicSchwarzian_eq_iff, edgeMobius_def, patchOfFaceAndSchwarzian_faceF]
  set m := TangentTriple.faceMap basePatch.faceF T * (intrinsicPSL s)⁻¹
  have hm := faceMap_intrinsicPSL_inv_smul T s
  have hG : m • basePatch.faceG = (patchOfFaceAndSchwarzian T s).faceG := by
    apply TangentTriple.ext <;>
      simp [GeometricPatch.faceG_def, hm.1, hm.2, patchOfFaceAndSchwarzian, m]
  rw [TangentTriple.faceMap_eq_iff.mpr hG, _root_.mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel, mul_one]

theorem eq_patchOfFaceAndSchwarzian (P : GeometricPatch) :
    P = patchOfFaceAndSchwarzian P.faceF P.intrinsicSchwarzian := by
  have hcb : P.cb = (TangentTriple.faceMap basePatch.faceF P.faceF *
      (intrinsicPSL P.intrinsicSchwarzian)⁻¹) • baseCb := by
    have he := P.edgeMobius_basePatch; rw [edgeMobius_def] at he
    have h1 := congr_arg (TangentTriple.faceMap basePatch.faceG P.faceG * ·) he
    simp only [← mul_assoc, mul_inv_cancel, one_mul] at h1
    have hg : TangentTriple.faceMap basePatch.faceG P.faceG =
        TangentTriple.faceMap basePatch.faceF P.faceF *
          (intrinsicPSL P.intrinsicSchwarzian)⁻¹ := by
      simpa [mul_assoc] using (congr_arg (· * (intrinsicPSL P.intrinsicSchwarzian)⁻¹) h1).symm
    calc P.cb = P.faceG.d2 := rfl
      _ = (TangentTriple.faceMap basePatch.faceG P.faceG • basePatch.faceG).d2 := by
          rw [TangentTriple.faceMap_smul]
      _ = TangentTriple.faceMap basePatch.faceG P.faceG • baseCb := by simp
      _ = _ := by rw [hg]
  exact GeometricPatch.ext rfl rfl rfl (by simpa [patchOfFaceAndSchwarzian] using hcb)

@[simp] theorem patchOfFaceAndSchwarzian_smul (m : PSL(2, ℂ)) (T : TangentTriple) (s : ℝ) :
    patchOfFaceAndSchwarzian (m • T) s = m • patchOfFaceAndSchwarzian T s := by
  simpa using (eq_patchOfFaceAndSchwarzian (m • patchOfFaceAndSchwarzian T s)).symm

/-- Sample patches obtained by varying the intrinsic schwarzian `s` on `basePatch.faceF`. -/
def patchSample (s : ℝ) : GeometricPatch := patchOfFaceAndSchwarzian basePatch.faceF s
theorem patchSample_def (s : ℝ) :
    patchSample s = patchOfFaceAndSchwarzian basePatch.faceF s := by rfl
theorem patchSample_cb_eq (s : ℝ) : (patchSample s).cb = intrinsicPSL (-s) • baseCb := by
  simp [patchSample_def, patchOfFaceAndSchwarzian, TangentTriple.faceMap_self]

private lemma patchSample_cb_params (s : ℝ) :
    (patchSample s).cb.alpha = (1 - 6 * s + 6 * s ^ 2) / Real.sqrt 3 ∧
      (patchSample s).cb.beta = (((-4 + 12 * s - 6 * s ^ 2) / Real.sqrt 3 : ℝ) : ℂ) ∧
      (patchSample s).cb.gamma = (13 - 18 * s + 6 * s ^ 2) / Real.sqrt 3 := by
  have hrne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hM : (intrinsicPSL (-s) • baseCb).hermMatrix =
      Matrix.of ![![((1 - 6 * s + 6 * s ^ 2) / Real.sqrt 3 : ℂ),
          (((-4 + 12 * s - 6 * s ^ 2) / Real.sqrt 3 : ℝ) : ℂ)],
        ![(((-4 + 12 * s - 6 * s ^ 2) / Real.sqrt 3 : ℝ) : ℂ),
          ((13 - 18 * s + 6 * s ^ 2) / Real.sqrt 3 : ℂ)]] := by
    rw [intrinsicPSL_def, parabolicAt_def, hermMatrix_psl_sl]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, baseCb_def,
        GeneralizedDisc.hermMatrix_def, RCLike.star_def] <;> field_simp [hrne] <;> ring
  rw [patchSample_cb_eq]
  refine ⟨Complex.ofReal_injective ?_, ?_, Complex.ofReal_injective ?_⟩
  · simpa [GeneralizedDisc.hermMatrix_zero_zero] using congr_fun (congr_fun hM 0) 0
  · simpa [GeneralizedDisc.hermMatrix_zero_one] using congr_fun (congr_fun hM 0) 1
  · simpa [GeneralizedDisc.hermMatrix_one_one] using congr_fun (congr_fun hM 1) 1

@[simp] theorem patchSample_zero : (patchSample 0).cb = baseCb := by
  rw [patchSample_cb_eq, neg_zero, intrinsicPSL_zero, one_smul]

private lemma patchSample_halfPlane (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (patchSample ((1 - σ / Real.sqrt 3) / 2)).cb.alpha = 0 ∧
      (patchSample ((1 - σ / Real.sqrt 3) / 2)).cb =
        ⟨0, (-σ : ℂ), 2 * (Real.sqrt 3 + σ), by simp [Complex.normSq_ofReal]; nlinarith [hσ]⟩ := by
  obtain ⟨hα, hβ, hγ⟩ := patchSample_cb_params ((1 - σ / Real.sqrt 3) / 2)
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); have hr : Real.sqrt 3 ≠ 0 := by positivity
  have ha : (patchSample ((1 - σ / Real.sqrt 3) / 2)).cb.alpha = 0 := by
    rw [hα]; field_simp [hr]; nlinarith [h3, hσ]
  refine ⟨ha, GeneralizedDisc.ext ha ?_ ?_⟩
  · dsimp only; rw [hβ, ← Complex.ofReal_neg]; congr 1; field_simp [hr]; nlinarith [h3, hσ]
  · dsimp only; rw [hγ]; field_simp [hr]; nlinarith [h3, hσ]

theorem patchSample_right_halfPlane :
    (patchSample ((1 - 1 / Real.sqrt 3) / 2)).cb.alpha = 0 ∧
      (patchSample ((1 - 1 / Real.sqrt 3) / 2)).cb =
        ⟨0, -1, 2 * (1 + Real.sqrt 3), by norm_num⟩ := by
  have h := patchSample_halfPlane 1 (by norm_num)
  exact ⟨h.1, h.2.trans (by ext <;> simp; ring)⟩

theorem patchSample_three_flower :
    (patchSample (1 - 1 / Real.sqrt 3)).cb =
      (GeneralizedDisc.ofBall 0 (2 + Real.sqrt 3) (by positivity)).compl := by
  obtain ⟨hα, hβ, hγ⟩ := patchSample_cb_params (1 - 1 / Real.sqrt 3)
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); have hr : Real.sqrt 3 ≠ 0 := by positivity
  have hpos : (2 + Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have hb0 : (-4 + 12 * (1 - 1 / Real.sqrt 3) - 6 * (1 - 1 / Real.sqrt 3) ^ 2) / Real.sqrt 3 =
      0 := by field_simp [hr]; nlinarith [h3]
  ext
  · rw [hα]; simp; field_simp [hr, hpos]; nlinarith [h3]
  · rw [hβ, hb0]; simp
  · rw [hγ]; simp; field_simp [hr]; nlinarith [h3]

theorem patchSample_left_halfPlane :
    (patchSample ((1 + 1 / Real.sqrt 3) / 2)).cb.alpha = 0 ∧
      (patchSample ((1 + 1 / Real.sqrt 3) / 2)).cb =
        ⟨0, 1, 2 * (Real.sqrt 3 - 1), by norm_num⟩ := by
  rw [show (1 + 1 / Real.sqrt 3) / 2 = (1 - (-1) / Real.sqrt 3) / 2 by ring]
  have h := patchSample_halfPlane (-1) (by norm_num)
  exact ⟨h.1, h.2.trans (by ext <;> simp; ring)⟩

@[simp] theorem patchSample_one : (patchSample 1).cb = baseCa := by
  obtain ⟨hα, hβ, hγ⟩ := patchSample_cb_params 1
  ext
  · rw [hα, baseCa_def]; simp
  · rw [hβ, baseCa_def]; simp; ring
  · rw [hγ, baseCa_def]; simp [Complex.normSq_apply]; norm_num

private lemma not_disjoint_patchSample_of_side {s σ : ℝ} (hσ : σ ^ 2 = 1)
    (hneg : (s - 1) * (s - (1 + σ / Real.sqrt 3)) < 0) :
    ¬Disjoint (patchSample s).cb.openDisc baseCa.openDisc := by
  obtain ⟨hα, hβ, hγ⟩ := patchSample_cb_params s
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
  have hr : 0 < Real.sqrt 3 := by positivity
  let f : ℝ → ℝ := fun ε ↦ (patchSample s).cb.alpha * (-2 + σ * Real.sqrt 3 - σ * ε) ^ 2 +
    2 * ((-4 + 12 * s - 6 * s ^ 2) / Real.sqrt 3) * (-2 + σ * Real.sqrt 3 - σ * ε) +
    (patchSample s).cb.gamma
  have haff (ε : ℝ) :
      (patchSample s).cb.affineForm ((-2 + σ * Real.sqrt 3 - σ * ε : ℝ) : ℂ) = f ε := by
    dsimp [f]; rw [GeneralizedDisc.affineForm_def, hβ, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_ofReal]; ring
  have hf0 : Real.sqrt 3 * f 0 = (72 - 36 * σ * Real.sqrt 3) *
      (s - 1) * (s - (1 + σ / Real.sqrt 3)) := by
    dsimp [f]; rw [hα, hγ]; field_simp [hr.ne']; ring_nf; simp only [h3, h3_3, hσ]; ring
  have hcoeff : 0 < 72 - 36 * σ * Real.sqrt 3 := by
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> nlinarith [h3, Real.sqrt_nonneg 3]
  have hf0_neg : f 0 < 0 := by nlinarith [hr, hf0, mul_neg_of_pos_of_neg hcoeff hneg]
  obtain ⟨δ, hδ, hlt⟩ := Metric.eventually_nhds_iff.mp
    ((by fun_prop : Continuous f).continuousAt.eventually_lt continuousAt_const hf0_neg)
  set ε := min (δ / 2) (Real.sqrt 3)
  have hε0 : 0 < ε := lt_min (half_pos hδ) hr
  refine Set.not_disjoint_iff.mpr ⟨((-2 + σ * Real.sqrt 3 - σ * ε : ℝ) : ℂ),
    by rw [GeneralizedDisc.coe_mem_openDisc, haff]; exact hlt (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; linarith [min_le_left (δ / 2) (Real.sqrt 3)]),
    ?_⟩
  rw [baseCa_def, GeneralizedDisc.coe_mem_openDisc_ofBall, Metric.mem_ball, dist_eq_norm,
    show ((-2 + σ * Real.sqrt 3 - σ * ε : ℝ) : ℂ) - (-2) = ((σ * (Real.sqrt 3 - ε) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    show |σ| = 1 by rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> norm_num, one_mul, abs_lt]
  exact ⟨by linarith [min_le_right (δ / 2) (Real.sqrt 3)], by linarith⟩

theorem not_disjoint_patchSample_of_between {s : ℝ}
    (hlo : 1 - 1 / Real.sqrt 3 < s) (hhi : s < 1 + 1 / Real.sqrt 3) :
    ¬Disjoint (patchSample s).cb.openDisc baseCa.openDisc := by
  rcases lt_trichotomy s 1 with hlt | rfl | hgt
  · refine not_disjoint_patchSample_of_side (σ := -1) (by norm_num) ?_
    rw [show (1 + (-1 : ℝ) / Real.sqrt 3) = 1 - 1 / Real.sqrt 3 by ring]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · obtain ⟨p, hp⟩ := GeneralizedDisc.openDisc_nonempty baseCa
    exact Set.not_disjoint_iff.mpr ⟨p, by simpa using hp, hp⟩
  · exact not_disjoint_patchSample_of_side (σ := 1) (by norm_num)
      (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- Positively oriented open interstice of a tangent triple `T`. -/
def tripleInterstice (T : TangentTriple) : Set (OnePoint ℂ) :=
  {p | p ∉ T.d0.closedDisc ∧ p ∉ T.d1.closedDisc ∧ p ∉ T.d2.closedDisc ∧
    p ∈ (TangentTriple.faceMap basePatch.faceF T •
      GeneralizedDisc.ofBall 0 1 zero_lt_one).openDisc}

theorem tripleInterstice_smul (m : PSL(2, ℂ)) (T : TangentTriple) :
    tripleInterstice (m • T) = m • tripleInterstice T := by
  ext p; rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [tripleInterstice, Set.mem_ofPred_eq, TangentTriple.d0_psl_smul,
    TangentTriple.d1_psl_smul, TangentTriple.d2_psl_smul, TangentTriple.faceMap_smul_right,
    mul_smul, GeneralizedDisc.closedDisc_psl_smul, GeneralizedDisc.openDisc_psl_smul,
    Set.mem_smul_set_iff_inv_smul_mem]

private lemma notMem_closedDisc_ofBall_sqrt3 {c z : ℂ} (hz : 3 < Complex.normSq (z - c)) :
    (z : OnePoint ℂ) ∉ (GeneralizedDisc.ofBall c (Real.sqrt 3) (by positivity)).closedDisc := by
  rw [GeneralizedDisc.coe_mem_closedDisc_ofBall, Metric.mem_closedBall, not_le, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
    rw [← Complex.normSq_eq_norm_sq, Real.sq_sqrt (by norm_num)]; exact hz)

theorem not_disjoint_tripleInterstice_patchSample_of_one_lt {s : ℝ} (hs : 1 < s) :
    ¬Disjoint (tripleInterstice basePatch.faceF) (tripleInterstice (patchSample s).faceG) := by
  set m := intrinsicPSL (-s)
  have hG : (patchSample s).faceG = m • basePatch.faceG := by
    apply TangentTriple.ext
    · simp [-intrinsicPSL_neg, m, patchSample_def, patchOfFaceAndSchwarzian,
        TangentTriple.d0_psl_smul]
    · simp [-intrinsicPSL_neg, m, patchSample_def, patchOfFaceAndSchwarzian,
        TangentTriple.d1_psl_smul]
    · simp [m, patchSample_def, patchOfFaceAndSchwarzian, TangentTriple.d2_psl_smul,
        TangentTriple.faceMap_self]
  set r : ℝ := (s + 1) / (2 * s)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; linarith
  set ω : ℂ := 1 / 2 + Real.sqrt 3 / 2 * Complex.I
  set z : ℂ := 2 + (r : ℂ) * ω
  set num : ℂ := (1 - s : ℂ) * z + (s : ℂ)
  set den : ℂ := (-s : ℂ) * z + ((1 + s : ℝ) : ℂ)
  set w : ℂ := num / den
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hω_ns : Complex.normSq ω = 1 := by simp [ω, Complex.normSq_apply]; nlinarith [h3]
  have hden_ns : Complex.normSq den = (s - 1) ^ 2 + (s - 1) * s * r + s ^ 2 * r ^ 2 := by
    simp [den, z, ω, Complex.normSq_apply]; ring_nf; rw [h3]; ring
  have hden_pos : 0 < Complex.normSq den := by rw [hden_ns]; nlinarith [sq_pos_of_pos hr0]
  have hden_ne : den ≠ 0 := Complex.normSq_pos.mp hden_pos
  have hs0 : s ≠ 0 := by linarith
  have hlt1_poly : (2 * s) ^ 2 * (Complex.normSq den - Complex.normSq num) =
      14 * (s - 1) ^ 3 + 33 * (s - 1) ^ 2 + 20 * (s - 1) := by
    simp [den, num, z, ω, r, Complex.normSq_apply]; ring_nf; simp [h3]; field_simp [hs0]; ring
  have hwr_lt : ‖w‖ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one <| by
    rw [← Complex.normSq_eq_norm_sq, one_pow, Complex.normSq_div, div_lt_one hden_pos]
    nlinarith [hlt1_poly, sq_pos_of_pos (by linarith : 0 < 2 * s),
      pow_pos (sub_pos.mpr hs) 3, sq_pos_of_pos (sub_pos.mpr hs)]
  have hca_poly : (2 * s) ^ 2 * (Complex.normSq (num + 2 * den) - 3 * Complex.normSq den) =
      (s - 1) ^ 2 * (42 * s ^ 2 + 6 * s + 1) := by
    simp [den, num, z, ω, r, Complex.normSq_apply]; ring_nf; simp [h3]; field_simp [hs0]; ring
  have hwr_ca : Real.sqrt 3 < dist w (-2) := by
    have hgt3 : 3 < Complex.normSq (w - (-2)) := by
      rw [show w - (-2) = (num + 2 * den) / den by dsimp [w]; field_simp [hden_ne]; ring,
        Complex.normSq_div, lt_div_iff₀ hden_pos]
      nlinarith [hca_poly, sq_pos_of_pos (by linarith : 0 < 2 * s),
        sq_pos_of_pos (sub_pos.mpr hs)]
    rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
      rw [← Complex.normSq_eq_norm_sq, h3]; exact hgt3)
  have hm_z : m • (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
    rw [show m = intrinsicPSL (-s) from rfl, intrinsicPSL_def, parabolicAt_def,
      OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, parabolicMat_zero_zero,
      parabolicMat_zero_one, parabolicMat_one_zero, parabolicMat_one_one]
    rw [show ((-s : ℝ) : ℂ) * z + (1 - ((-s : ℝ) : ℂ) * 1) = den by dsimp [den]; push_cast; ring,
      show (1 + ((-s : ℝ) : ℂ) * 1) * z + -(((-s : ℝ) : ℂ) * 1 ^ 2) = num by
        dsimp [num]; push_cast; ring, ite_eq_right_iff.mpr fun h ↦ absurd h hden_ne]
  have hz_not_cv : (z : OnePoint ℂ) ∉ baseCv.closedDisc := baseCv_def ▸
    notMem_closedDisc_ofBall_sqrt3 (by
      simp [z, ω, Complex.normSq_apply]; ring_nf; nlinarith [h3, hr0, sq_pos_of_pos hr0])
  have hz_not_cw : (z : OnePoint ℂ) ∉ baseCw.closedDisc := baseCw_def ▸
    notMem_closedDisc_ofBall_sqrt3 (by
      simp [z, ω, Complex.normSq_apply]; ring_nf; nlinarith [h3, sq_pos_of_pos (sub_pos.mpr hr1)])
  have hz_not_cb : (z : OnePoint ℂ) ∉ baseCb.closedDisc := baseCb_def ▸
    notMem_closedDisc_ofBall_sqrt3 (by
      simp [z, ω, Complex.normSq_apply]; ring_nf; nlinarith [h3, sq_pos_of_pos (sub_pos.mpr hr1)])
  refine Set.not_disjoint_iff.mpr ⟨(w : OnePoint ℂ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [GeometricPatch.faceF_d0, basePatch_cv, ← hm_z, ← intrinsicPSL_smul_baseCv (-s),
      GeneralizedDisc.closedDisc_psl_smul, Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul]
    exact hz_not_cv
  · rw [GeometricPatch.faceF_d1, basePatch_cw, ← hm_z, ← intrinsicPSL_smul_baseCw (-s),
      GeneralizedDisc.closedDisc_psl_smul, Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul]
    exact hz_not_cw
  · rw [GeometricPatch.faceF_d2, basePatch_ca, baseCa_def,
      GeneralizedDisc.coe_mem_closedDisc_ofBall, Metric.mem_closedBall, not_le]; exact hwr_ca
  · rw [TangentTriple.faceMap_self, one_smul, GeneralizedDisc.coe_mem_openDisc_ofBall,
      Metric.mem_ball, dist_zero_right]; exact hwr_lt
  · rw [hG, tripleInterstice_smul, ← hm_z]
    refine Set.smul_mem_smul_set ⟨hz_not_cw, hz_not_cv, hz_not_cb, ?_⟩
    have hflip : TangentTriple.faceMap basePatch.faceF basePatch.faceG =
        (baseFlipMat : PSL(2, ℂ)) := by
      rw [TangentTriple.faceMap_eq_iff, ← basePatch.faceF_flip, ← baseFlipMat_smul_basePatch,
        GeometricPatch.faceF_smul]
    have hball : (baseFlipMat : PSL(2, ℂ)) • GeneralizedDisc.ofBall 0 1 zero_lt_one =
        GeneralizedDisc.ofBall 2 1 zero_lt_one := by
      simpa using baseFlipMat_smul_ofBall 0 zero_lt_one
    rw [hflip, hball, GeneralizedDisc.coe_mem_openDisc_ofBall, Metric.mem_ball, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by
      rw [← Complex.normSq_eq_norm_sq, one_pow]; simp only [z, add_sub_cancel_left,
        Complex.normSq_mul, Complex.normSq_ofReal, hω_ns, mul_one]; nlinarith [hr0, hr1])

/-! ### Part 4: Triangulations, Circle Packings, Continuation, and Tree Layouts (`§3`) -/

/-- Cyclic rotation of a `TangentTriple` by `i : Fin 3`, moving entry `i` to `d0`. -/
def rotateTriple (i : Fin 3) (T : TangentTriple) : TangentTriple :=
  match i.val with
  | 0 => T
  | 1 => ⟨T.d1, T.d2, T.d0, T.tang12, T.tang20, T.tang01⟩
  | _ => ⟨T.d2, T.d0, T.d1, T.tang20, T.tang01, T.tang12⟩
@[simp] theorem rotateTriple_zero (T : TangentTriple) : rotateTriple 0 T = T := by rfl
@[simp] theorem rotateTriple_rotateTriple (i j : Fin 3) (T : TangentTriple) :
    rotateTriple j (rotateTriple i T) = rotateTriple (i + j) T := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem rotateTriple_smul (i : Fin 3) (m : PSL(2, ℂ)) (T : TangentTriple) :
    rotateTriple i (m • T) = m • rotateTriple i T := by
  fin_cases i <;> apply TangentTriple.ext <;>
    simp [rotateTriple, TangentTriple.d0_psl_smul, TangentTriple.d1_psl_smul,
      TangentTriple.d2_psl_smul]
@[simp] theorem faceMap_rotateTriple (i : Fin 3) (T₁ T₂ : TangentTriple) :
    TangentTriple.faceMap (rotateTriple i T₁) (rotateTriple i T₂) =
      TangentTriple.faceMap T₁ T₂ := by
  rw [TangentTriple.faceMap_eq_iff, ← rotateTriple_smul, TangentTriple.faceMap_smul]
theorem rotateTriple_d0 (i : Fin 3) (T : TangentTriple) :
    (rotateTriple i T).d0 = ![T.d0, T.d1, T.d2] i := by fin_cases i <;> rfl
theorem rotateTriple_d1 (i : Fin 3) (T : TangentTriple) :
    (rotateTriple i T).d1 = ![T.d0, T.d1, T.d2] (i + 1) := by fin_cases i <;> rfl
theorem rotateTriple_d2 (i : Fin 3) (T : TangentTriple) :
    (rotateTriple i T).d2 = ![T.d0, T.d1, T.d2] (i + 2) := by fin_cases i <;> rfl

/-- An abstract simplicial triangulation `K` with vertex type `V` and oriented face type `F`. -/
@[ext] structure SimplicialTriangulation (V F : Type*) where
  /-- Oriented vertex triple `(v₀, v₁, v₂)` of each face `f`. -/ verts : F → Fin 3 → V
  /-- Each face has three distinct vertices. -/ verts_inj : ∀ f : F, Function.Injective (verts f)
  /-- Every vertex belongs to at least one face. -/ verts_cover : ∀ v : V, ∃ f i, verts f i = v
  /-- Distinct faces have distinct vertex sets. -/
  faceSet_inj : Function.Injective (fun f ↦ ({verts f 0, verts f 1, verts f 2} : Set V))

namespace SimplicialTriangulation
variable {V F : Type*} (K : SimplicialTriangulation V F)

/-- Dual adjacency graph on faces `F`: two distinct faces are adjacent when they share an edge
with opposite induced orientations. -/
def dualGraph : SimpleGraph F where
  Adj f g := f ≠ g ∧ ∃ i j : Fin 3, K.verts f i = K.verts g (j + 1) ∧
    K.verts f (i + 1) = K.verts g j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨i, j, h1, h2⟩ := h.2; ⟨j, i, h2.symm, h1.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem dualGraph_adj_iff (f g : F) :
    K.dualGraph.Adj f g ↔ f ≠ g ∧ ∃ i j : Fin 3,
      K.verts f i = K.verts g (j + 1) ∧ K.verts f (i + 1) = K.verts g j := Iff.rfl

private lemma fin3_cover_of_ne {i i' : Fin 3} (hne : i ≠ i') (k : Fin 3) :
    k = i ∨ k = i + 1 ∨ k = i' ∨ k = i' + 1 := by
  fin_cases i <;> fin_cases i' <;> fin_cases k <;> simp_all

theorem existsUnique_edgeIndices {f g : F} (h : K.dualGraph.Adj f g) :
    ∃! p : Fin 3 × Fin 3, K.verts f p.1 = K.verts g (p.2 + 1) ∧
      K.verts f (p.1 + 1) = K.verts g p.2 := by
  obtain ⟨hne, i, j, h1, h2⟩ := h
  refine ⟨(i, j), ⟨h1, h2⟩, fun ⟨i', j'⟩ ⟨h1', h2'⟩ ↦ ?_⟩; by_contra hpne
  have hi_ne : i' ≠ i := by
    rintro rfl; exact hpne (Prod.ext rfl (by simpa using K.verts_inj g (h1'.symm.trans h1)))
  have hj_ne : j' ≠ j := fun hjj ↦ hi_ne (K.verts_inj f (h1'.trans (hjj ▸ h1.symm)))
  have hmem (a : F) {v : V} (hv : v ∈ ({K.verts a 0, K.verts a 1, K.verts a 2} : Set V)) :
      ∃ k : Fin 3, K.verts a k = v := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  refine hne (K.faceSet_inj ?_); ext v; constructor <;> intro hv
  · obtain ⟨k, rfl⟩ := hmem f hv
    rcases fin3_cover_of_ne hi_ne.symm k with rfl | rfl | rfl | rfl <;>
      [rw [h1]; rw [h2]; rw [h1']; rw [h2']] <;>
      (solve | fin_cases j <;> simp | fin_cases j' <;> simp)
  · obtain ⟨k, rfl⟩ := hmem g hv
    rcases fin3_cover_of_ne hj_ne.symm k with rfl | rfl | rfl | rfl <;>
      [rw [← h2]; rw [← h1]; rw [← h2']; rw [← h1']] <;>
      (solve | fin_cases i <;> simp | fin_cases i' <;> simp)

/-- Unique index pair `(i, j)` aligning dual-adjacent faces `f, g` along their shared edge. -/
def edgeIndices {f g : F} (h : K.dualGraph.Adj f g) : Fin 3 × Fin 3 :=
  Classical.choose (K.existsUnique_edgeIndices h).exists
theorem edgeIndices_fst_eq {f g : F} (h : K.dualGraph.Adj f g) :
    K.verts f (K.edgeIndices h).1 = K.verts g ((K.edgeIndices h).2 + 1) :=
  (Classical.choose_spec (K.existsUnique_edgeIndices h).exists).1
theorem edgeIndices_snd_eq {f g : F} (h : K.dualGraph.Adj f g) :
    K.verts f ((K.edgeIndices h).1 + 1) = K.verts g (K.edgeIndices h).2 :=
  (Classical.choose_spec (K.existsUnique_edgeIndices h).exists).2
theorem edgeIndices_symm {f g : F} (h : K.dualGraph.Adj f g) :
    K.edgeIndices h.symm = (K.edgeIndices h).swap :=
  (K.existsUnique_edgeIndices h.symm).unique
    (Classical.choose_spec (K.existsUnique_edgeIndices h.symm).exists)
    ⟨(K.edgeIndices_snd_eq h).symm, (K.edgeIndices_fst_eq h).symm⟩
end SimplicialTriangulation

/-- A circle packing on `OnePoint ℂ` realizing the combinatorics of `K`. -/
@[ext] structure CirclePacking {V F : Type*} (K : SimplicialTriangulation V F) where
  /-- Generalized disc assigned to each vertex `v : V`. -/ disc : V → GeneralizedDisc
  /-- External tangency along edge `(0, 1)` of each face `f`. -/
  face_tang01 : ∀ f : F, (disc (K.verts f 0)).AreTangent (disc (K.verts f 1))
  /-- External tangency along edge `(1, 2)` of each face `f`. -/
  face_tang12 : ∀ f : F, (disc (K.verts f 1)).AreTangent (disc (K.verts f 2))
  /-- External tangency along edge `(2, 0)` of each face `f`. -/
  face_tang20 : ∀ f : F, (disc (K.verts f 2)).AreTangent (disc (K.verts f 0))

namespace CirclePacking
variable {V F : Type*} {K : SimplicialTriangulation V F} (P : CirclePacking K)

/-- The `TangentTriple` associated with face `f` of `K` in `P`. -/
def faceTriple (f : F) : TangentTriple :=
  ⟨P.disc (K.verts f 0), P.disc (K.verts f 1), P.disc (K.verts f 2),
    P.face_tang01 f, P.face_tang12 f, P.face_tang20 f⟩
@[simp] theorem rotateTriple_faceTriple_d0 (f : F) (i : Fin 3) :
    (rotateTriple i (P.faceTriple f)).d0 = P.disc (K.verts f i) := by
  rw [rotateTriple_d0]; fin_cases i <;> rfl
@[simp] theorem rotateTriple_faceTriple_d1 (f : F) (i : Fin 3) :
    (rotateTriple i (P.faceTriple f)).d1 = P.disc (K.verts f (i + 1)) := by
  rw [rotateTriple_d1]; fin_cases i <;> rfl
@[simp] theorem rotateTriple_faceTriple_d2 (f : F) (i : Fin 3) :
    (rotateTriple i (P.faceTriple f)).d2 = P.disc (K.verts f (i + 2)) := by
  rw [rotateTriple_d2]; fin_cases i <;> rfl

/-- The geometric patch in `P` corresponding to the dual edge `h : K.dualGraph.Adj f g`. -/
def patchAt {f g : F} (h : K.dualGraph.Adj f g) : GeometricPatch :=
  let ij := K.edgeIndices h
  let Ftr := rotateTriple ij.1 (P.faceTriple f); let Gtr := rotateTriple ij.2 (P.faceTriple g)
  have h1 : Ftr.d0 = Gtr.d1 := by
    dsimp [Ftr, Gtr, ij]; rw [rotateTriple_faceTriple_d0, rotateTriple_faceTriple_d1,
      K.edgeIndices_fst_eq h]
  have h2 : Ftr.d1 = Gtr.d0 := by
    dsimp [Ftr, Gtr, ij]; rw [rotateTriple_faceTriple_d1, rotateTriple_faceTriple_d0,
      K.edgeIndices_snd_eq h]
  { cv := Ftr.d0, cw := Ftr.d1, ca := Ftr.d2, cb := Gtr.d2
    tangVW := Ftr.tang01, tangWA := Ftr.tang12, tangAV := Ftr.tang20
    tangVB := h1 ▸ Gtr.tang12, tangBC := h2 ▸ Gtr.tang20 }
@[simp] theorem patchAt_faceF {f g : F} (h : K.dualGraph.Adj f g) :
    (P.patchAt h).faceF = rotateTriple (K.edgeIndices h).1 (P.faceTriple f) := by
  apply TangentTriple.ext <;> rfl
@[simp] theorem patchAt_faceG {f g : F} (h : K.dualGraph.Adj f g) :
    (P.patchAt h).faceG = rotateTriple (K.edgeIndices h).2 (P.faceTriple g) := by
  apply TangentTriple.ext <;>
    simp [GeometricPatch.faceG_def, patchAt, K.edgeIndices_snd_eq h, K.edgeIndices_fst_eq h]
@[simp] theorem patchAt_symm {f g : F} (h : K.dualGraph.Adj f g) :
    P.patchAt h.symm = (P.patchAt h).flip := by
  apply GeometricPatch.ext <;>
    simp [GeometricPatch.flip_def, patchAt, K.edgeIndices_symm h, K.edgeIndices_snd_eq h,
      K.edgeIndices_fst_eq h]

/-- Left action of `PSL(2, ℂ)` on `CirclePacking K`. -/
instance instMulActionPSL : MulAction PSL(2, ℂ) (CirclePacking K) where
  smul m P :=
    { disc := fun v ↦ m • P.disc v
      face_tang01 := fun f ↦ (GeneralizedDisc.areTangent_psl_smul m _ _).mpr (P.face_tang01 f)
      face_tang12 := fun f ↦ (GeneralizedDisc.areTangent_psl_smul m _ _).mpr (P.face_tang12 f)
      face_tang20 := fun f ↦ (GeneralizedDisc.areTangent_psl_smul m _ _).mpr (P.face_tang20 f) }
  one_smul _ := CirclePacking.ext (funext fun _ ↦ one_smul _ _)
  mul_smul _ _ _ := CirclePacking.ext (funext fun _ ↦ mul_smul _ _ _)
@[simp, grind =] theorem disc_smul (m : PSL(2, ℂ)) (v : V) :
    (m • P).disc v = m • P.disc v := by rfl
@[simp] theorem faceTriple_smul (m : PSL(2, ℂ)) (f : F) :
    (m • P).faceTriple f = m • P.faceTriple f := by
  apply TangentTriple.ext <;> simp [faceTriple, TangentTriple.d0_psl_smul,
    TangentTriple.d1_psl_smul, TangentTriple.d2_psl_smul]
@[simp] theorem patchAt_smul (m : PSL(2, ℂ)) {f g : F} (h : K.dualGraph.Adj f g) :
    (m • P).patchAt h = m • P.patchAt h := by apply GeometricPatch.ext <;> simp [patchAt]
end CirclePacking

private lemma circlePacking_existsUnique_of_face {V F : Type*} {K : SimplicialTriangulation V F}
    {P₁ P₂ : CirclePacking K} (f₀ : F)
    (hface : ∀ f : F, TangentTriple.faceMap (P₁.faceTriple f₀) (P₂.faceTriple f₀) •
      P₁.faceTriple f = P₂.faceTriple f) :
    ∃! m : PSL(2, ℂ), m • P₁ = P₂ := by
  set m := TangentTriple.faceMap (P₁.faceTriple f₀) (P₂.faceTriple f₀)
  refine ⟨m, ?_, fun m' hm' ↦ ?_⟩
  · ext1; funext v; obtain ⟨f, i, rfl⟩ := K.verts_cover v
    have hrot : m • rotateTriple i (P₁.faceTriple f) = rotateTriple i (P₂.faceTriple f) := by
      rw [← rotateTriple_smul, hface f]
    simpa [TangentTriple.d0_psl_smul, CirclePacking.disc_smul] using
      congr_arg TangentTriple.d0 hrot
  · dsimp only at hm'; symm; dsimp only [m]
    rw [TangentTriple.faceMap_eq_iff, ← CirclePacking.faceTriple_smul, hm']

/-- Face-to-face continuation (`§2.1` bullet 3): if `K.dualGraph` is connected and
`edgeMobius (P.patchAt h) (P'.patchAt h) = 1` on every dual edge `h`, then `P'` is a unique
Möbius image of `P`. -/
theorem existsUnique_psl_smul_of_edgeMobius_eq_one {V F : Type*} {K : SimplicialTriangulation V F}
    (hconn : K.dualGraph.Connected) {P P' : CirclePacking K}
    (hM : ∀ {f g : F} (h : K.dualGraph.Adj f g), edgeMobius (P.patchAt h) (P'.patchAt h) = 1) :
    ∃! m : PSL(2, ℂ), m • P = P' := by
  have hstep : ∀ {f g : F}, K.dualGraph.Adj f g →
      TangentTriple.faceMap (P.faceTriple f) (P'.faceTriple f) =
        TangentTriple.faceMap (P.faceTriple g) (P'.faceTriple g) := fun h ↦ by
    have he := hM h
    rw [edgeMobius_def, P.patchAt_faceF, P'.patchAt_faceF, P.patchAt_faceG, P'.patchAt_faceG,
      faceMap_rotateTriple, faceMap_rotateTriple, inv_mul_eq_one] at he
    exact he.symm
  have hwalk : ∀ {u v : F}, K.dualGraph.Walk u v →
      TangentTriple.faceMap (P.faceTriple u) (P'.faceTriple u) =
        TangentTriple.faceMap (P.faceTriple v) (P'.faceTriple v) := fun w ↦ by
    induction w with | nil => rfl | cons h _ ih => exact (hstep h).trans ih
  obtain ⟨f₀⟩ := hconn.nonempty
  exact circlePacking_existsUnique_of_face f₀ fun f ↦ by
    obtain ⟨w⟩ := hconn.preconnected f₀ f; rw [hwalk w, TangentTriple.faceMap_smul]

/-- Packing edge label: an edge assignment `S` realized by the intrinsic
schwarzians of a circle packing `P` for `K`. -/
def IsPackingEdgeLabel {V F : Type*} (K : SimplicialTriangulation V F)
    (S : ∀ {f g : F}, K.dualGraph.Adj f g → ℝ) : Prop :=
  ∃ P : CirclePacking K, ∀ {f g : F} (h : K.dualGraph.Adj f g),
    (P.patchAt h).intrinsicSchwarzian = S h

section Layouts
variable {V F : Type*} (K : SimplicialTriangulation V F)

/-- Single layout transition across a dual edge `h : K.dualGraph.Adj f g` via `(E:cb)`. -/
def stepTriple (S : ∀ {f g : F}, K.dualGraph.Adj f g → ℝ) {f g : F} (h : K.dualGraph.Adj f g)
    (τ : TangentTriple) : TangentTriple :=
  let ij := K.edgeIndices h
  rotateTriple (-ij.2) (patchOfFaceAndSchwarzian (rotateTriple ij.1 τ) (S h)).faceG
@[simp] theorem stepTriple_smul (S : ∀ {f g : F}, K.dualGraph.Adj f g → ℝ) {f g : F}
    (h : K.dualGraph.Adj f g) (m : PSL(2, ℂ)) (τ : TangentTriple) :
    stepTriple K S h (m • τ) = m • stepTriple K S h τ := by simp [stepTriple]
theorem stepTriple_symm_cancel (S : ∀ {f g : F}, K.dualGraph.Adj f g → ℝ) {f g : F}
    (h : K.dualGraph.Adj f g) (hS : S h.symm = S h) (τ : TangentTriple) :
    stepTriple K S h.symm (stepTriple K S h τ) = τ := by
  set P := patchOfFaceAndSchwarzian (rotateTriple (K.edgeIndices h).1 τ) (S h)
  have hPflip : patchOfFaceAndSchwarzian P.faceG (S h.symm) = P.flip := by
    rw [hS]; simpa [P] using (eq_patchOfFaceAndSchwarzian P.flip).symm
  simp only [stepTriple, K.edgeIndices_symm h, Prod.fst_swap, Prod.snd_swap,
    rotateTriple_rotateTriple, neg_add_cancel, rotateTriple_zero]
  rw [hPflip, GeometricPatch.faceG_flip, show P.faceF = rotateTriple (K.edgeIndices h).1 τ by
      simp [P], rotateTriple_rotateTriple, add_neg_cancel, rotateTriple_zero]

section WalkAndTree
variable {T : SimpleGraph F} (hT_le : T ≤ K.dualGraph)
  (S : ∀ {f g : F}, K.dualGraph.Adj f g → ℝ)

/-- Fold `stepTriple` along a walk `w` in a subgraph `T ≤ K.dualGraph`. -/
def walkLayout : ∀ {u v : F}, T.Walk u v → TangentTriple → TangentTriple
  | _, _, .nil, τ => τ
  | _, _, .cons h p, τ => walkLayout p (stepTriple K S (hT_le h) τ)
@[simp] theorem walkLayout_nil {u : F} (τ : TangentTriple) :
    walkLayout K hT_le S (.nil : T.Walk u u) τ = τ := by rfl
@[simp] theorem walkLayout_cons {u v w : F} (h : T.Adj u v) (p : T.Walk v w)
    (τ : TangentTriple) : walkLayout K hT_le S (.cons h p) τ =
      walkLayout K hT_le S p (stepTriple K S (hT_le h) τ) := by rfl
theorem walkLayout_append : ∀ {u v w : F} (p : T.Walk u v) (q : T.Walk v w) (τ : TangentTriple),
    walkLayout K hT_le S (p.append q) τ = walkLayout K hT_le S q (walkLayout K hT_le S p τ)
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons _ p, q, _ => walkLayout_append p q _
theorem walkLayout_concat {u v w : F} (p : T.Walk u v) (h : T.Adj v w) (τ : TangentTriple) :
    walkLayout K hT_le S (p.concat h) τ =
      stepTriple K S (hT_le h) (walkLayout K hT_le S p τ) := by
  rw [SimpleGraph.Walk.concat_eq_append, walkLayout_append]; rfl
theorem walkLayout_smul (m : PSL(2, ℂ)) : ∀ {u v : F} (w : T.Walk u v) (τ : TangentTriple),
    walkLayout K hT_le S w (m • τ) = m • walkLayout K hT_le S w τ
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p, _ => by rw [walkLayout_cons, stepTriple_smul, walkLayout_smul m p]; rfl
end WalkAndTree

section Tree
variable (T : SimpleGraph F) (hT_le : T ≤ K.dualGraph) (hT_tree : T.IsTree)
  (S : ∀ {f g : F}, K.dualGraph.Adj f g → ℝ)

/-- Spanning-tree layout of `K` along a dual spanning tree `T ≤ K.dualGraph` starting from root
face `f₀` with initial triple `τ₀`. -/
def treeLayout (f₀ : F) (τ₀ : TangentTriple) (f : F) : TangentTriple :=
  walkLayout K hT_le S (Classical.choose (hT_tree.existsUnique_path f₀ f).exists) τ₀
@[simp] theorem treeLayout_root (f₀ : F) (τ₀ : TangentTriple) :
    treeLayout K T hT_le hT_tree S f₀ τ₀ f₀ = τ₀ := by
  have hnil : Classical.choose (hT_tree.existsUnique_path f₀ f₀).exists = .nil :=
    (hT_tree.existsUnique_path f₀ f₀).unique
      (Classical.choose_spec (hT_tree.existsUnique_path f₀ f₀).exists) SimpleGraph.Walk.IsPath.nil
  rw [treeLayout, hnil, walkLayout_nil]
theorem treeLayout_step (hS : ∀ {a b : F} (h : K.dualGraph.Adj a b), S h.symm = S h)
    (f₀ : F) (τ₀ : TangentTriple) {f g : F} (hadj : T.Adj f g) :
    treeLayout K T hT_le hT_tree S f₀ τ₀ g =
      stepTriple K S (hT_le hadj) (treeLayout K T hT_le hT_tree S f₀ τ₀ f) := by
  let pf := Classical.choose (hT_tree.existsUnique_path f₀ f).exists
  let pg := Classical.choose (hT_tree.existsUnique_path f₀ g).exists
  have hpf : pf.IsPath := Classical.choose_spec (hT_tree.existsUnique_path f₀ f).exists
  have hpg : pg.IsPath := Classical.choose_spec (hT_tree.existsUnique_path f₀ g).exists
  change walkLayout K hT_le S pg τ₀ = stepTriple K S (hT_le hadj) (walkLayout K hT_le S pf τ₀)
  by_cases hg_supp : g ∈ pf.support
  · rw [hT_tree.isAcyclic.path_concat hpg hpf hadj.symm hg_supp, walkLayout_concat,
      stepTriple_symm_cancel K S (hT_le hadj.symm) (hS _)]
  · rw [(hT_tree.existsUnique_path f₀ g).unique hpg (hpf.concat hg_supp hadj), walkLayout_concat]
@[simp] theorem treeLayout_smul (f₀ : F) (m : PSL(2, ℂ)) (τ₀ : TangentTriple) (f : F) :
    treeLayout K T hT_le hT_tree S f₀ (m • τ₀) f =
      m • treeLayout K T hT_le hT_tree S f₀ τ₀ f := by simp [treeLayout, walkLayout_smul]
theorem treeLayout_eq_faceTriple (P : CirclePacking K)
    (hP : ∀ {f g : F} (h : T.Adj f g), (P.patchAt (hT_le h)).intrinsicSchwarzian = S (hT_le h))
    (f₀ f : F) : treeLayout K T hT_le hT_tree S f₀ (P.faceTriple f₀) f = P.faceTriple f := by
  have hwalk : ∀ {u v : F} (w : T.Walk u v),
      walkLayout K hT_le S w (P.faceTriple u) = P.faceTriple v := by
    intro u v w; induction w with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      rw [walkLayout_cons, show stepTriple K S (hT_le hadj) (P.faceTriple a) = P.faceTriple b by
        simp only [stepTriple, ← hP hadj, ← P.patchAt_faceF (hT_le hadj),
          ← eq_patchOfFaceAndSchwarzian (P.patchAt (hT_le hadj)), P.patchAt_faceG,
          rotateTriple_rotateTriple, add_neg_cancel, rotateTriple_zero], ih]
  exact hwalk _
end Tree
end Layouts

namespace CirclePacking
theorem existsUnique_psl_smul_of_intrinsicSchwarzian_eq_on_tree {V F : Type*}
    {K : SimplicialTriangulation V F} (T : SimpleGraph F) (hT_le : T ≤ K.dualGraph)
    (hT_tree : T.IsTree) {P₁ P₂ : CirclePacking K}
    (hS : ∀ {f g : F} (h : T.Adj f g),
      (P₁.patchAt (hT_le h)).intrinsicSchwarzian = (P₂.patchAt (hT_le h)).intrinsicSchwarzian) :
    ∃! m : PSL(2, ℂ), m • P₁ = P₂ := by
  obtain ⟨f₀⟩ := hT_tree.nonempty
  set S : ∀ {f g : F}, K.dualGraph.Adj f g → ℝ := fun h ↦ (P₁.patchAt h).intrinsicSchwarzian
  exact circlePacking_existsUnique_of_face f₀ fun f ↦ by
    rw [← treeLayout_eq_faceTriple K T hT_le hT_tree S P₁ (fun _ ↦ rfl) f₀ f,
      ← treeLayout_smul, TangentTriple.faceMap_smul,
      treeLayout_eq_faceTriple K T hT_le hT_tree S P₂ (fun h ↦ (hS h).symm) f₀ f]

theorem existsUnique_psl_smul_of_intrinsicSchwarzian_eq {V F : Type*}
    {K : SimplicialTriangulation V F} (hconn : K.dualGraph.Connected) {P₁ P₂ : CirclePacking K}
    (hS : ∀ {f g : F} (h : K.dualGraph.Adj f g),
      (P₁.patchAt h).intrinsicSchwarzian = (P₂.patchAt h).intrinsicSchwarzian) :
    ∃! m : PSL(2, ℂ), m • P₁ = P₂ := by
  obtain ⟨T, hT_le, hT_tree⟩ := hconn.exists_isTree_le
  exact existsUnique_psl_smul_of_intrinsicSchwarzian_eq_on_tree T hT_le hT_tree
    (fun h ↦ hS (hT_le h))
end CirclePacking

/-! ### Non-degenerate witnesses for §2.1 and §3 carriers -/

/-- Canonical two-triangle combinatorial patch `{0, 1 | 2, 3}` on `Fin 4`. -/
def patchCombPatch : CombPatch (Fin 4) := ⟨0, 1, 2, 3⟩

/-- Canonical two-face simplicial triangulation realizing the patch `{0, 1 | 2, 3}` on `Fin 4`. -/
def patchTriangulation : SimplicialTriangulation (Fin 4) (Fin 2) where
  verts := ![![0, 1, 2], ![1, 0, 3]]
  verts_inj f i j h := by fin_cases f <;> fin_cases i <;> fin_cases j <;> simp_all
  verts_cover v := by
    fin_cases v
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩
    · exact ⟨1, 2, rfl⟩
  faceSet_inj f g h := by
    fin_cases f <;> fin_cases g
    · rfl
    · exfalso; have h2 := (Set.ext_iff.mp h 2).mp (by simp); simp at h2
    · exfalso; have h2 := (Set.ext_iff.mp h 2).mpr (by simp); simp at h2
    · rfl

theorem patchTriangulation_dualGraph_adj_iff (f g : Fin 2) :
    patchTriangulation.dualGraph.Adj f g ↔ f ≠ g := by
  constructor
  · exact fun h ↦ h.1
  · intro hne
    refine ⟨hne, 0, 0, ?_, ?_⟩ <;> fin_cases f <;> fin_cases g <;> simp_all [patchTriangulation]

theorem patchTriangulation_dualGraph_connected : patchTriangulation.dualGraph.Connected where
  nonempty := ⟨0⟩
  preconnected f g := by
    fin_cases f <;> fin_cases g
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ((patchTriangulation_dualGraph_adj_iff 0 1).mpr (by decide))
    · exact SimpleGraph.Adj.reachable ((patchTriangulation_dualGraph_adj_iff 1 0).mpr (by decide))
    · exact SimpleGraph.Reachable.refl 1

theorem patchTriangulation_dualGraph_isTree : patchTriangulation.dualGraph.IsTree where
  nonempty := ⟨0⟩
  preconnected := patchTriangulation_dualGraph_connected.preconnected
  isAcyclic := fun _ c hc ↦ by
    have hcard : c.support.tail.length ≤ Fintype.card (Fin 2) := hc.support_nodup.length_le_card
    have hlen : c.support.tail.length = c.length := by
      simp [SimpleGraph.Walk.length_support]
    have h3 : 3 ≤ c.length := hc.three_le_length
    simp only [Fintype.card_fin] at hcard
    omega

/-- Circle packing on `patchTriangulation` induced by any geometric patch `P`. -/
def patchCirclePacking (P : GeometricPatch) : CirclePacking patchTriangulation where
  disc := ![P.cv, P.cw, P.ca, P.cb]
  face_tang01 | ⟨0, _⟩ => P.tangVW | ⟨1, _⟩ => P.tangVW.symm
  face_tang12 | ⟨0, _⟩ => P.tangWA | ⟨1, _⟩ => P.tangVB
  face_tang20 | ⟨0, _⟩ => P.tangAV | ⟨1, _⟩ => P.tangBC

theorem patchCirclePacking_patchAt_zero_one (P : GeometricPatch)
    (h : patchTriangulation.dualGraph.Adj 0 1) :
    (patchCirclePacking P).patchAt h = P := by
  have hij : patchTriangulation.edgeIndices h = (0, 0) :=
    (patchTriangulation.existsUnique_edgeIndices h).unique
      (Classical.choose_spec (patchTriangulation.existsUnique_edgeIndices h).exists)
      ⟨rfl, rfl⟩
  apply GeometricPatch.ext <;> simp only [CirclePacking.patchAt, hij, rotateTriple_zero] <;> rfl

theorem patchCirclePacking_intrinsicSchwarzian (P : GeometricPatch)
    {f g : Fin 2} (h : patchTriangulation.dualGraph.Adj f g) :
    ((patchCirclePacking P).patchAt h).intrinsicSchwarzian = P.intrinsicSchwarzian := by
  fin_cases f <;> fin_cases g
  · exact absurd h.1 (by decide)
  · exact congr_arg GeometricPatch.intrinsicSchwarzian (patchCirclePacking_patchAt_zero_one P h)
  · have h01 : patchTriangulation.dualGraph.Adj 0 1 := h.symm
    have hsymm : (patchCirclePacking P).patchAt h = ((patchCirclePacking P).patchAt h01).flip :=
      CirclePacking.patchAt_symm (patchCirclePacking P) h01
    rw [hsymm, patchCirclePacking_patchAt_zero_one, GeometricPatch.intrinsicSchwarzian_flip]
  · exact absurd h.1 (by decide)

/-- Every constant assignment `s : ℝ` on the dual edge of `patchTriangulation` is realized as a
packing edge label, witnessed by `patchOfFaceAndSchwarzian basePatch.faceF s`.
-/
theorem isPackingEdgeLabel_patchTriangulation (s : ℝ) :
    IsPackingEdgeLabel patchTriangulation (fun _ ↦ s) := by
  refine ⟨patchCirclePacking (patchOfFaceAndSchwarzian basePatch.faceF s), fun h ↦ ?_⟩
  rw [patchCirclePacking_intrinsicSchwarzian, patchOfFaceAndSchwarzian_intrinsicSchwarzian]

end Papers.arxiv_2503_06334
