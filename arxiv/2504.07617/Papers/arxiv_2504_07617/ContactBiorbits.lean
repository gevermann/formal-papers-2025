module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Hayashi, Shigeru Yamagami,
   "Möbius transformation and the integral representation of endofunctions", arXiv:2504.07617v2,
   https://arxiv.org/abs/2504.07617v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07617.ContactDegree

/-!
# Contact Degree Biorbit Completeness and Semigroup Generators

This module formalizes under standard Lean axioms the biorbit completeness theorems for the
contact degree $\kappa(M)$, the counterexample showing that $\mathbb{C}^\times$ scalars are
required for bare $\mathrm{GL}_+(2, \mathbb{R})$-biaction, and the explicit monoid generation of
$\mathrm{SL}(2, \mathbb{R})$ and $\mathrm{SL}_+(2, \mathbb{C})$.

## Main declarations

* `Papers.«arxiv-2504.07617».contactDegree_eq_iff_exists_scalar_glPlusReal_biorbit`,
  `Papers.«arxiv-2504.07617».contactDegree_eq_iff_exists_sl2Real_biorbit`,
  `Papers.«arxiv-2504.07617».contactDegree_eq_not_glPlusReal_biorbit_counterexample`: completeness
  of $\kappa$ up to complex scalars and $\mathrm{GL}_+(2, \mathbb{R})$-biaction on
  $\mathrm{GL}_+(2, \mathbb{C})$ away from automatrices, exact $\mathrm{SL}(2, \mathbb{R})$-biorbit
  completeness on $\mathrm{SL}_+(2, \mathbb{C}) \setminus \mathrm{SL}(2, \mathbb{R})$, and scalar
  determinant counterexample without $\mathbb{C}^\times$.
* `Papers.«arxiv-2504.07617».imaginaryShiftSL`, `Papers.«arxiv-2504.07617».dilationSL`,
  `Papers.«arxiv-2504.07617».realShiftSL`, `Papers.«arxiv-2504.07617».inversionSL`,
  `Papers.«arxiv-2504.07617».sl2Real_closure_generators`,
  `Papers.«arxiv-2504.07617».slPlusSubmonoid_eq_closure`: monoid generation of
  $\mathrm{SL}(2, \mathbb{R})$ and $\mathrm{SL}_+(2, \mathbb{C})$.

## Source correspondence

* Section 2 (lines 593–620): biorbit completeness of $\kappa(M)$ and Remark 2 on generators of
  $\mathrm{SL}(2, \mathbb{R})$ and $\mathrm{SL}_+(2, \mathbb{C})$.
-/

public section

noncomputable section

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

private def mkGL2 {R : Type*} [Field R] (a b c d : R) (h : a * d - b * c ≠ 0) : GL (Fin 2) R :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![a, b], ![c, d]])
    (by rwa [Matrix.det_fin_two_of])

@[simp] private lemma mkGL2_val {R : Type*} [Field R] (a b c d : R) (h : a * d - b * c ≠ 0) :
    (mkGL2 a b c d h : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![a, b], ![c, d]] := rfl

/-! ### Completeness of $\kappa(M)$ for biorbits -/

private lemma exists_upperTriangular_smul_pureImaginary_center {c : ℂ} {r : ℝ}
    (hc : c ∈ upperHalfPlaneSet) (hr : 0 < r) :
    ∃ A : GL (Fin 2) ℝ, A ∈ GLPlusReal ∧
      (glRealToComplex A • ·) '' (((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r) =
        ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere ((c.im / r : ℝ) * I) 1 := by
  have hc_im : 0 < c.im := hc
  let A : GL (Fin 2) ℝ := mkGL2 (r⁻¹ : ℝ) (-c.re / r) 0 1 (by simp [hr.ne'])
  have hA : A ∈ GLPlusReal := by
    rw [mem_glPlusReal_iff, mkGL2_val, Matrix.det_fin_two_of]
    simpa using inv_pos.mpr hr
  refine ⟨A, hA, ?_⟩
  ext x; simp only [mem_image, mem_sphere_iff_norm]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hsmul : glRealToComplex A • (w : OnePoint ℂ) =
        (((w - (c.re : ℂ)) / (r : ℂ) : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.smul_some_eq_ite, ite_eq_right (by simp [A]), OnePoint.coe_eq_coe]
      have h00 : (glRealToComplex A) 0 0 = ((r⁻¹ : ℝ) : ℂ) := by simp [A]
      have h01 : (glRealToComplex A) 0 1 = ((-c.re / r : ℝ) : ℂ) := by simp [A]
      have h10 : (glRealToComplex A) 1 0 = 0 := by simp [A]
      have h11 : (glRealToComplex A) 1 1 = 1 := by simp [A]
      rw [h00, h01, h10, h11]
      simp only [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_neg, zero_mul, zero_add,
        div_one]
      ring
    refine ⟨(w - (c.re : ℂ)) / (r : ℂ), ?_, hsmul.symm⟩
    rw [show (w - (c.re : ℂ)) / (r : ℂ) - ((c.im / r : ℝ) : ℂ) * I = (w - c) / (r : ℂ) by
        apply Complex.ext
        · simp [div_re, ofReal_re, ofReal_im]
        · simp [div_im, ofReal_re, ofReal_im]; field_simp [hr.ne'],
      norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hw, div_self hr.ne']
  · rintro ⟨u, hu, rfl⟩
    let w : ℂ := (r : ℂ) * u + (c.re : ℂ)
    have hw : ‖w - c‖ = r := by
      rw [show w - c = (r : ℂ) * (u - ((c.im / r : ℝ) : ℂ) * I) by
          apply Complex.ext
          · simp [w]
          · simp only [w, sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one,
              mul_zero, zero_mul, add_zero]; field_simp [hr.ne'],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hu, mul_one]
    have hsmul : glRealToComplex A • (w : OnePoint ℂ) = (u : OnePoint ℂ) := by
      rw [OnePoint.smul_some_eq_ite, ite_eq_right (by simp [A]), OnePoint.coe_eq_coe]
      have h00 : (glRealToComplex A) 0 0 = ((r⁻¹ : ℝ) : ℂ) := by simp [A]
      have h01 : (glRealToComplex A) 0 1 = ((-c.re / r : ℝ) : ℂ) := by simp [A]
      have h10 : (glRealToComplex A) 1 0 = 0 := by simp [A]
      have h11 : (glRealToComplex A) 1 1 = 1 := by simp [A]
      rw [h00, h01, h10, h11]
      simp only [w, zero_mul, zero_add, div_one, Complex.ofReal_inv, Complex.ofReal_div,
        Complex.ofReal_neg]
      field_simp [ofReal_ne_zero.mpr hr.ne']
      ring
    exact ⟨(w : OnePoint ℂ), ⟨w, hw, rfl⟩, hsmul⟩

private lemma exists_glPlusReal_smul_line_to_sphere (γ : ℝ) (hγ : 0 < γ) :
    ∃ A : GL (Fin 2) ℝ, A ∈ GLPlusReal ∧
      (glRealToComplex A • ·) ''
          (insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = γ})) =
        ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere I 1 := by
  let A : GL (Fin 2) ℝ := mkGL2 0 (2 * γ) (-1) 0 (by nlinarith)
  have hA : A ∈ GLPlusReal := by
    rw [mem_glPlusReal_iff, mkGL2_val, Matrix.det_fin_two_of]; nlinarith
  refine ⟨A, hA, ?_⟩
  ext y; simp only [mem_image, mem_insert_iff, mem_sphere_iff_norm]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl | ⟨w, hw, rfl⟩, rfl⟩
    · refine ⟨0, by simp, ?_⟩
      rw [OnePoint.smul_infty_eq_ite, ite_eq_right (by simp [A]),
        show (glRealToComplex A) 0 0 = 0 by simp [A], zero_div]
    · have hw_ne : w ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp only [zero_im] at this
        have : w.im = γ := hw; linarith
      have hsmul : glRealToComplex A • (w : OnePoint ℂ) =
          ((-(2 * γ : ℂ) / w : ℂ) : OnePoint ℂ) := by
        rw [OnePoint.smul_some_eq_ite, ite_eq_right (by simp [A, hw_ne]), OnePoint.coe_eq_coe]
        have h00 : (glRealToComplex A) 0 0 = 0 := by simp [A]
        have h01 : (glRealToComplex A) 0 1 = ((2 * γ : ℝ) : ℂ) := by simp [A]
        have h10 : (glRealToComplex A) 1 0 = -1 := by simp [A]
        have h11 : (glRealToComplex A) 1 1 = 0 := by simp [A]
        rw [h00, h01, h10, h11]; push_cast; ring
      refine ⟨-(2 * γ : ℂ) / w, ?_, hsmul.symm⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, sub_im, sub_re, I_re, I_im, sub_zero, div_re, div_im]
      have hw_im : w.im = γ := hw
      have hnorm : Complex.normSq w = w.re ^ 2 + γ ^ 2 := by
        rw [Complex.normSq_apply, hw_im]; ring
      have hre : (-(2 * γ : ℂ)).re = -(2 * γ) := by simp
      have him : (-(2 * γ : ℂ)).im = 0 := by simp
      rw [hre, him, hnorm, hw_im]
      field_simp [(by positivity : w.re ^ 2 + γ ^ 2 ≠ 0)]; ring
  · rintro ⟨u, hu, rfl⟩
    by_cases hu0 : u = 0
    · refine ⟨∞, Or.inl rfl, ?_⟩
      rw [OnePoint.smul_infty_eq_ite, ite_eq_right (by simp [A]),
        show (glRealToComplex A) 0 0 = 0 by simp [A], zero_div, hu0]
    · have hu_nsq_sub : u.re * u.re + (u.im - 1) * (u.im - 1) = 1 := by
        have := congrArg (· ^ 2) hu
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        simpa [sub_re, sub_im] using this
      have hnsq_eq : Complex.normSq u = 2 * u.im := by
        rw [Complex.normSq_apply]; linarith
      have huim_pos : 0 < u.im := by
        have := Complex.normSq_pos.mpr hu0; linarith
      have him_eq : (-(2 * γ : ℂ) / u).im = γ := by
        rw [div_im]
        have hre : (-(2 * γ : ℂ)).re = -(2 * γ) := by simp
        have him : (-(2 * γ : ℂ)).im = 0 := by simp
        rw [hre, him, hnsq_eq]
        field_simp [huim_pos.ne']; ring
      have hw_ne : -(2 * γ : ℂ) / u ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp only [zero_im] at this; linarith
      refine ⟨(-(2 * γ : ℂ) / u : OnePoint ℂ), Or.inr ⟨-(2 * γ : ℂ) / u, him_eq, rfl⟩, ?_⟩
      rw [OnePoint.smul_some_eq_ite, ite_eq_right (by simp [A, hw_ne]), OnePoint.coe_eq_coe]
      have h00 : (glRealToComplex A) 0 0 = 0 := by simp [A]
      have h01 : (glRealToComplex A) 0 1 = ((2 * γ : ℝ) : ℂ) := by simp [A]
      have h10 : (glRealToComplex A) 1 0 = -1 := by simp [A]
      have h11 : (glRealToComplex A) 1 1 = 0 := by simp [A]
      rw [h00, h01, h10, h11]; push_cast
      field_simp [hu0, ofReal_ne_zero.mpr hγ.ne']; ring

private lemma exists_glPlusReal_normalize_boundaryCircline {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M)
    (hnotAuto : ¬ IsAutomatrix M) :
    ∃ A : GL (Fin 2) ℝ, A ∈ GLPlusReal ∧
      boundaryCircline (glRealToComplex A * M) =
        ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (((contactDegree M)⁻¹ : ℝ) * I) 1 := by
  rcases boundaryCircline_dichotomy hM hnotAuto with
    ⟨_, ⟨c, r⟩, ⟨hc_mem, hr_pos, _, hcir, _⟩, _⟩ |
    ⟨_, γ, ⟨hγ_pos, hline, _⟩, _⟩
  · obtain ⟨A, hA, hA_eq⟩ := exists_upperTriangular_smul_pureImaginary_center hc_mem hr_pos
    refine ⟨A, hA, ?_⟩
    rw [boundaryCircline_mul, hcir, hA_eq, contactDegree_eq_of_sphere hc_mem hr_pos hcir, inv_div]
  · obtain ⟨A, hA, hA_eq⟩ := exists_glPlusReal_smul_line_to_sphere γ hγ_pos
    refine ⟨A, hA, ?_⟩
    rw [boundaryCircline_mul, hline, hA_eq, contactDegree_eq_one_of_line hγ_pos hline, inv_one,
      ofReal_one, one_mul]

private lemma isAutomatrix_inv_mul_of_same_ball {M M' : GL (Fin 2) ℂ}
    (hM : IsEndomatrix M) (hM' : IsEndomatrix M')
    (hc : ∃ c r, c ∈ upperHalfPlaneSet ∧ 0 < r ∧
      moebiusMap M '' upperHalfPlaneSet = Metric.ball c r ∧
      moebiusMap M' '' upperHalfPlaneSet = Metric.ball c r) :
    IsAutomatrix (M⁻¹ * M') := by
  obtain ⟨c, r, _, _, himg, himg'⟩ := hc
  have himg_eq : moebiusMap M '' upperHalfPlaneSet = moebiusMap M' '' upperHalfPlaneSet :=
    himg.trans himg'.symm
  have hsmul_img : ∀ N : GL (Fin 2) ℂ, IsEndomatrix N →
      (N • ·) '' (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet) =
        ((↑) : ℂ → OnePoint ℂ) '' (moebiusMap N '' upperHalfPlaneSet) := fun N hN ↦ by
    ext y; simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨moebiusMap N z, ⟨z, hz, rfl⟩,
        (smul_coe_eq_moebiusMap (isEndomatrix_iff.mp hN z hz).1).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩,
        smul_coe_eq_moebiusMap (isEndomatrix_iff.mp hN z hz).1⟩
  rw [isAutomatrix_iff_image_upperHalfPlaneSet_eq]
  have heq_onePoint : (M • ·) '' (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet) =
      (M' • ·) '' (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet) := by
    rw [hsmul_img M hM, hsmul_img M' hM', himg_eq]
  rw [show (fun x : OnePoint ℂ ↦ (M⁻¹ * M') • x) = (M⁻¹ • ·) ∘ (M' • ·) by
      ext x; exact mul_smul M⁻¹ M' x,
    image_comp, ← heq_onePoint, ← image_comp]
  simp

/-- Completeness of `contactDegree` on $\mathrm{GL}_+(2, \mathbb{C}) \setminus \mathrm{Aut}$
for biorbits under $\mathbb{C}^\times \times \mathrm{GL}_+(2, \mathbb{R}) \times
\mathrm{GL}_+(2, \mathbb{R})$. -/
theorem contactDegree_eq_iff_exists_scalar_glPlusReal_biorbit {M M' : GL (Fin 2) ℂ}
    (hM : IsEndomatrix M) (hnotAuto : ¬ IsAutomatrix M)
    (hM' : IsEndomatrix M') (hnotAuto' : ¬ IsAutomatrix M') :
    contactDegree M = contactDegree M' ↔
      ∃ (u : ℂˣ) (A B : GL (Fin 2) ℝ), A ∈ GLPlusReal ∧ B ∈ GLPlusReal ∧
        M' = Matrix.GeneralLinearGroup.scalar (Fin 2) u * glRealToComplex A * M *
          glRealToComplex B := by
  refine ⟨fun hκ ↦ ?_, ?_⟩
  · obtain ⟨A₁, hA₁, hcir₁⟩ := exists_glPlusReal_normalize_boundaryCircline hM hnotAuto
    obtain ⟨A₂, hA₂, hcir₂⟩ := exists_glPlusReal_normalize_boundaryCircline hM' hnotAuto'
    let M₁ := glRealToComplex A₁ * M
    let M₂ := glRealToComplex A₂ * M'
    have hM₁ : IsEndomatrix M₁ := mem_endomatrixSubmonoid_iff.mp (EndomatrixSubmonoid.mul_mem
      (mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr hA₁))
      (mem_endomatrixSubmonoid_iff.mpr hM))
    have hM₂ : IsEndomatrix M₂ := mem_endomatrixSubmonoid_iff.mp (EndomatrixSubmonoid.mul_mem
      (mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr hA₂))
      (mem_endomatrixSubmonoid_iff.mpr hM'))
    rw [hκ] at hcir₁
    have hκ'_pos : 0 < contactDegree M' := (contactDegree_pos_and_le_one hM' hnotAuto').1
    have hc_mem : (((contactDegree M')⁻¹ : ℝ) : ℂ) * I ∈ upperHalfPlaneSet := by
      change 0 < ((((contactDegree M')⁻¹ : ℝ) : ℂ) * I).im
      simpa using inv_pos.mpr hκ'_pos
    have him_ball : ∀ N : GL (Fin 2) ℂ, IsEndomatrix N →
        boundaryCircline N =
          ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (((contactDegree M')⁻¹ : ℝ) * I) 1 →
        moebiusMap N '' upperHalfPlaneSet =
          Metric.ball (((contactDegree M')⁻¹ : ℝ) * I) 1 := fun N hN hNcir ↦ by
      have him_N : 0 < (N 1 1 * conj (N 1 0)).im := by
        by_contra hle; push Not at hle
        have him0 : (N 1 1 * conj (N 1 0)).im = 0 :=
          le_antisymm hle (im_mul_conj_nonneg_of_isEndomatrix hN)
        obtain ⟨_, a, b, s, _, _, hs, _⟩ :=
          exists_atomic_decomp_and_re_eq_norm_det_of_im_eq_zero hN him0
        have hinf : (∞ : OnePoint ℂ) ∈ boundaryCircline N := by
          rw [boundaryCircline_def]; exact ⟨coeOnePointReal s, ⟨s, rfl⟩, hs⟩
        rw [hNcir] at hinf; rcases hinf with ⟨w, _, hw⟩
        exact OnePoint.coe_ne_infty w hw
      let denN : ℝ := 2 * (N 1 1 * conj (N 1 0)).im
      let cN : ℂ := I * (N 0 0 * conj (N 1 1) - N 0 1 * conj (N 1 0)) / (denN : ℂ)
      let rN : ℝ := ‖(N : Matrix (Fin 2) (Fin 2) ℂ).det‖ / denN
      obtain ⟨_, hrN, _, _, himgN⟩ := image_moebiusMap_eq_ball_of_im_pos hN him_N
      have hsp : Metric.sphere cN rN = Metric.sphere (((contactDegree M')⁻¹ : ℝ) * I) 1 := by
        have heq := (boundaryCircline_eq_sphere_of_im_pos him_N).symm.trans hNcir
        ext z; have hz := congrArg (fun S : Set (OnePoint ℂ) ↦ (z : OnePoint ℂ) ∈ S) heq
        have hz' := eq_iff_iff.mp hz
        simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right] at hz'
        exact hz'
      obtain ⟨hc_eq, hr_eq⟩ := (sphere_eq_sphere_iff hrN one_pos).mp hsp
      change moebiusMap N '' upperHalfPlaneSet = Metric.ball cN rN at himgN
      change rN = 1 at hr_eq
      rw [himgN, hc_eq, hr_eq]
    have hauto : IsAutomatrix (M₁⁻¹ * M₂) := isAutomatrix_inv_mul_of_same_ball hM₁ hM₂
      ⟨_, 1, hc_mem, one_pos, him_ball M₁ hM₁ hcir₁, him_ball M₂ hM₂ hcir₂⟩
    obtain ⟨u, B, hB, huB⟩ := isAutomatrix_iff_exists_scalar_glPlusReal.mp hauto
    have hM'eq : M' = Matrix.GeneralLinearGroup.scalar (Fin 2) u *
        glRealToComplex (A₂⁻¹ * A₁) * M * glRealToComplex B := by
      have hcomm : ∀ (w : ℂˣ) (g : GL (Fin 2) ℂ),
          g * Matrix.GeneralLinearGroup.scalar (Fin 2) w =
            Matrix.GeneralLinearGroup.scalar (Fin 2) w * g := fun w g ↦ by
        apply Units.ext; ext i j
        simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      have h1 : M₂ = M₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) u * glRealToComplex B) := by
        rw [← huB]; simp
      calc M' = (glRealToComplex A₂)⁻¹ * M₂ := by simp [M₂]
        _ = (glRealToComplex A₂)⁻¹ * (M₁ *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) u * glRealToComplex B)) := by rw [h1]
        _ = ((glRealToComplex A₂)⁻¹ * M₁ * Matrix.GeneralLinearGroup.scalar (Fin 2) u) *
            glRealToComplex B := by simp only [mul_assoc]
        _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) u *
            ((glRealToComplex A₂)⁻¹ * M₁)) * glRealToComplex B := by rw [hcomm]
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) u * glRealToComplex (A₂⁻¹ * A₁) * M *
            glRealToComplex B := by
          simp only [M₁, map_mul, map_inv, mul_assoc]
    exact ⟨u, A₂⁻¹ * A₁, B, GLPlusReal.mul_mem (GLPlusReal.inv_mem hA₂) hA₁, hB, hM'eq⟩
  · rintro ⟨u, A, B, hA, hB, rfl⟩
    exact (contactDegree_scalar_glPlusReal_biorbit hM hnotAuto u hA hB).symm

/-- Exact $\mathrm{SL}(2, \mathbb{R})$-biorbit completeness of `contactDegree` on
$\mathrm{SL}_+(2, \mathbb{C}) \setminus \mathrm{SL}(2, \mathbb{R})$ without extra complex scalars.
-/
theorem contactDegree_eq_iff_exists_sl2Real_biorbit {S S' : SL(2, ℂ)}
    (hS : S ∈ SLPlusSubmonoid)
    (hnotReal : S ∉ (Matrix.SpecialLinearGroup.map Complex.ofRealHom).range)
    (hS' : S' ∈ SLPlusSubmonoid)
    (hnotReal' : S' ∉ (Matrix.SpecialLinearGroup.map Complex.ofRealHom).range) :
    contactDegree (Matrix.SpecialLinearGroup.mapGL ℂ S) =
        contactDegree (Matrix.SpecialLinearGroup.mapGL ℂ S') ↔
      ∃ A B : SL(2, ℝ),
        S' = Matrix.SpecialLinearGroup.map Complex.ofRealHom A * S *
          Matrix.SpecialLinearGroup.map Complex.ofRealHom B := by
  have hS_endo : IsEndomatrix (Matrix.SpecialLinearGroup.mapGL ℂ S) :=
    mem_slPlusSubmonoid_iff.mp hS
  have hS'_endo : IsEndomatrix (Matrix.SpecialLinearGroup.mapGL ℂ S') :=
    mem_slPlusSubmonoid_iff.mp hS'
  have hS_notAuto : ¬ IsAutomatrix (Matrix.SpecialLinearGroup.mapGL ℂ S) := by
    rwa [isAutomatrix_mapGL_iff]
  have hS'_notAuto : ¬ IsAutomatrix (Matrix.SpecialLinearGroup.mapGL ℂ S') := by
    rwa [isAutomatrix_mapGL_iff]
  rw [contactDegree_eq_iff_exists_scalar_glPlusReal_biorbit
    hS_endo hS_notAuto hS'_endo hS'_notAuto]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, A, B, hA, hB, hM'⟩
    have hdA : 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det := mem_glPlusReal_iff.mp hA
    have hdB : 0 < (B : Matrix (Fin 2) (Fin 2) ℝ).det := mem_glPlusReal_iff.mp hB
    let a : ℝ := √(A : Matrix (Fin 2) (Fin 2) ℝ).det
    let b : ℝ := √(B : Matrix (Fin 2) (Fin 2) ℝ).det
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hdA
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hdB
    let A₀ : SL(2, ℝ) := ⟨a⁻¹ • (A : Matrix (Fin 2) (Fin 2) ℝ), by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hdA.le,
        inv_mul_cancel₀ hdA.ne']⟩
    let B₀ : SL(2, ℝ) := ⟨b⁻¹ • (B : Matrix (Fin 2) (Fin 2) ℝ), by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hdB.le,
        inv_mul_cancel₀ hdB.ne']⟩
    have hA_eq : glRealToComplex A =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.mk0 (a : ℂ) (ofReal_ne_zero.mpr ha_pos.ne')) *
          Matrix.SpecialLinearGroup.mapGL ℂ
            (Matrix.SpecialLinearGroup.map Complex.ofRealHom A₀) := by
      apply Units.ext; ext i j
      simp only [Units.val_mul, glRealToComplex_apply, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.diagonal_mul, Units.val_mk0,
        Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      change ((A i j : ℝ) : ℂ) = (a : ℂ) * (((a⁻¹ * A i j : ℝ) : ℂ))
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr ha_pos.ne'), one_mul]
    have hB_eq : glRealToComplex B =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.mk0 (b : ℂ) (ofReal_ne_zero.mpr hb_pos.ne')) *
          Matrix.SpecialLinearGroup.mapGL ℂ
            (Matrix.SpecialLinearGroup.map Complex.ofRealHom B₀) := by
      apply Units.ext; ext i j
      simp only [Units.val_mul, glRealToComplex_apply, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.diagonal_mul, Units.val_mk0,
        Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      change ((B i j : ℝ) : ℂ) = (b : ℂ) * (((b⁻¹ * B i j : ℝ) : ℂ))
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hb_pos.ne'), one_mul]
    let v : ℂ := (u : ℂ) * (a : ℂ) * (b : ℂ)
    have hv_ne : v ≠ 0 :=
      mul_ne_zero (mul_ne_zero u.ne_zero (ofReal_ne_zero.mpr ha_pos.ne'))
        (ofReal_ne_zero.mpr hb_pos.ne')
    have hprod : Matrix.SpecialLinearGroup.mapGL ℂ S' =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 v hv_ne) *
          Matrix.SpecialLinearGroup.mapGL ℂ
            (Matrix.SpecialLinearGroup.map Complex.ofRealHom A₀ * S *
              Matrix.SpecialLinearGroup.map Complex.ofRealHom B₀) := by
      let su := Matrix.GeneralLinearGroup.scalar (Fin 2) u
      let sa := Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (a : ℂ) (ofReal_ne_zero.mpr ha_pos.ne'))
      let sb := Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (b : ℂ) (ofReal_ne_zero.mpr hb_pos.ne'))
      let gA :=
        Matrix.SpecialLinearGroup.mapGL ℂ (Matrix.SpecialLinearGroup.map Complex.ofRealHom A₀)
      let gS := Matrix.SpecialLinearGroup.mapGL ℂ S
      let gB :=
        Matrix.SpecialLinearGroup.mapGL ℂ (Matrix.SpecialLinearGroup.map Complex.ofRealHom B₀)
      have hcomm' : ∀ (w : ℂˣ) (g : GL (Fin 2) ℂ),
          g * Matrix.GeneralLinearGroup.scalar (Fin 2) w =
            Matrix.GeneralLinearGroup.scalar (Fin 2) w * g := fun w g ↦ by
        apply Units.ext; ext i j
        simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      have hscalar_v :
          su * sa * sb = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 v hv_ne) := by
        apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [su, sa, sb, v]
      have hprod_mul : su * (sa * gA) * gS * (sb * gB) =
          (su * sa * sb) * (gA * gS * gB) := by
        calc su * (sa * gA) * gS * (sb * gB)
            = ((su * sa) * ((gA * gS) * sb)) * gB := by simp only [mul_assoc]
          _ = ((su * sa) * (sb * (gA * gS))) * gB := by rw [hcomm' _ (gA * gS)]
          _ = (su * sa * sb) * (gA * gS * gB) := by simp only [mul_assoc]
      calc Matrix.SpecialLinearGroup.mapGL ℂ S'
          = su * (sa * gA) * gS * (sb * gB) := by
            rw [hM', hA_eq, hB_eq]
        _ = (su * sa * sb) * (gA * gS * gB) := hprod_mul
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 v hv_ne) *
            Matrix.SpecialLinearGroup.mapGL ℂ
              (Matrix.SpecialLinearGroup.map Complex.ofRealHom A₀ * S *
                Matrix.SpecialLinearGroup.map Complex.ofRealHom B₀) := by
          rw [hscalar_v, map_mul, map_mul]
    have hv_sq : v ^ 2 = 1 := by
      have hdet := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ).det) hprod
      have hLHS : ((Matrix.SpecialLinearGroup.mapGL ℂ S' : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
        rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.det_coe]
      have hRHS : ((Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 v hv_ne) *
          Matrix.SpecialLinearGroup.mapGL ℂ
            (Matrix.SpecialLinearGroup.map Complex.ofRealHom A₀ * S *
              Matrix.SpecialLinearGroup.map Complex.ofRealHom B₀) : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ).det = v ^ 2 := by
        rw [Units.val_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
          Matrix.SpecialLinearGroup.det_coe, mul_one, Matrix.GeneralLinearGroup.coe_scalar,
          Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, Units.val_mk0, ← sq]
      rw [hLHS, hRHS] at hdet
      exact hdet.symm
    rcases sq_eq_one_iff.mp hv_sq with hv1 | hv1
    · refine ⟨A₀, B₀, ?_⟩
      ext i j
      have hij := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) i j) hprod
      simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hv1] using hij
    · refine ⟨-A₀, B₀, ?_⟩
      have hneg : Matrix.SpecialLinearGroup.map Complex.ofRealHom (-A₀) =
          -Matrix.SpecialLinearGroup.map Complex.ofRealHom A₀ := by
        ext i j; simp
      rw [hneg, neg_mul, neg_mul]
      ext i j
      have hij := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) i j) hprod
      simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hv1] using hij
  · rintro ⟨A, B, hS'⟩
    refine ⟨1, Matrix.SpecialLinearGroup.toGL A, Matrix.SpecialLinearGroup.toGL B,
      by simp [mem_glPlusReal_iff], by simp [mem_glPlusReal_iff], ?_⟩
    rw [hS', glRealToComplex_toGL, glRealToComplex_toGL]
    simp

/-- Erratum counterexample for the bare $\mathrm{GL}_+(2, \mathbb{R})$-biaction without complex
scalars: $M = \begin{pmatrix} 1 & i \\ 0 & 1 \end{pmatrix}$ and $M' = (1 + i) M$ are both
non-automatrix endomatrices with $\kappa(M) = \kappa(M') = 1$, yet $M'$ cannot lie in the
$\mathrm{GL}_+(2, \mathbb{R})$-biorbit of $M$ because $(\det M') / (\det M) = (1 + i)^2 = 2i \notin
\mathbb{R}$. -/
theorem contactDegree_eq_not_glPlusReal_biorbit_counterexample :
    let M : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of ![![(1 : ℂ), I], ![0, 1]]) (by rw [Matrix.det_fin_two_of]; norm_num)
    let u : ℂˣ := Units.mk0 (1 + I) (fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this)
    let M' : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.scalar (Fin 2) u * M
    IsEndomatrix M ∧ ¬ IsAutomatrix M ∧ IsEndomatrix M' ∧ ¬ IsAutomatrix M' ∧
      contactDegree M = 1 ∧ contactDegree M' = 1 ∧
      ¬ ∃ A B : GL (Fin 2) ℝ, A ∈ GLPlusReal ∧ B ∈ GLPlusReal ∧
        M' = glRealToComplex A * M * glRealToComplex B := by
  intro M u M'
  have hM_endo : IsEndomatrix M := by
    rw [isEndomatrix_iff]
    refine fun z hz ↦ ⟨by simp [M], ?_⟩
    change 0 < (moebiusMap M z).im
    have hzim : 0 < z.im := hz
    simp [M, moebiusMap_def]; linarith
  have hM_notAuto : ¬ IsAutomatrix M := by
    intro hauto
    have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
    obtain ⟨z, hz, hz_eq⟩ :=
      (isAutomatrix_iff_isEndomatrix_and_bijOn.mp hauto).2.surjOn hI
    have hzim : 0 < z.im := hz
    have heq := congrArg Complex.im hz_eq
    simp only [M, moebiusMap_def] at heq
    have heq' : z.im + 1 = I.im := by
      have hMval : (M : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![(1 : ℂ), I], ![0, 1]] := rfl
      simpa [hMval] using heq
    simp only [I_im] at heq'
    linarith
  have hM'_endo : IsEndomatrix M' := (isEndomatrix_scalar_mul_iff u M).mpr hM_endo
  have hM'_notAuto : ¬ IsAutomatrix M' := by
    rwa [show M' = Matrix.GeneralLinearGroup.scalar (Fin 2) u * M from rfl,
      isAutomatrix_scalar_mul_iff]
  have hcir_M : boundaryCircline M =
      insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = 1}) := by
    rw [boundaryCircline_def]
    ext y; simp only [mem_image, mem_range, exists_exists_eq_and, mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, rfl⟩
      induction s using OnePoint.rec with
      | infty =>
        left; rw [coeOnePointReal_infty, OnePoint.smul_infty_eq_ite]
        simp [M]
      | coe x =>
        right
        refine ⟨(x : ℂ) + I, by simp, ?_⟩
        rw [coeOnePointReal_coe, OnePoint.smul_some_eq_ite, ite_eq_right (by simp [M]),
          OnePoint.coe_eq_coe]
        simp [M]
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨∞, by rw [coeOnePointReal_infty, OnePoint.smul_infty_eq_ite]; simp [M]⟩
      · refine ⟨(w.re : OnePoint ℝ), ?_⟩
        rw [coeOnePointReal_coe, OnePoint.smul_some_eq_ite, ite_eq_right (by simp [M]),
          OnePoint.coe_eq_coe]
        have hw_im : w.im = 1 := mem_ofPred.mp hw
        have hw_eq : (w.re : ℂ) + I = w := Complex.ext (by simp) (by simp [hw_im])
        simpa [M] using hw_eq
  have hκM : contactDegree M = 1 := contactDegree_eq_one_of_line one_pos hcir_M
  have hκM' : contactDegree M' = 1 := by
    rw [show M' = Matrix.GeneralLinearGroup.scalar (Fin 2) u * M from rfl,
      contactDegree_scalar_mul, hκM]
  refine ⟨hM_endo, hM_notAuto, hM'_endo, hM'_notAuto, hκM, hκM', ?_⟩
  rintro ⟨A, B, _, _, hAB⟩
  have hdet := congrArg (fun g : GL (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ).det) hAB
  simp only [M', Units.val_mul, Matrix.det_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, det_glRealToComplex, u,
    Units.val_mk0] at hdet
  have hMdet : (M : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    simp [M, Matrix.det_fin_two]
  rw [hMdet, mul_one] at hdet
  have him := congrArg Complex.im hdet
  have himL : ((1 + I) * (1 + I)).im = 2 := by
    simp only [mul_im, add_re, add_im, one_re, one_im, I_re, I_im]; norm_num
  have himR : ((((A : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) * 1 *
      (((B : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ)).im = 0 := by
    rw [mul_one, ← Complex.ofReal_mul, Complex.ofReal_im]
  linarith

/-! ### Semigroup generators of $\mathrm{SL}(2, \mathbb{R})$ and $\mathrm{SL}_+(2, \mathbb{C})$ -/

/-- Purely imaginary shift $T_i = \begin{pmatrix} 1 & i \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{C})$. -/
def imaginaryShiftSL : SL(2, ℂ) :=
  ⟨Matrix.of ![![1, I], ![0, 1]], by rw [Matrix.det_fin_two_of]; ring⟩

/-- Entry formulas for `imaginaryShiftSL`. -/
@[simp] theorem imaginaryShiftSL_apply (i j : Fin 2) :
    imaginaryShiftSL i j = Matrix.of ![![1, I], ![0, 1]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Real dilation generator $\begin{pmatrix} a & 0 \\ 0 & a^{-1} \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{R})$ for $a \in \mathbb{R}^\times$. -/
def dilationSL (a : ℝˣ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![(a : ℝ), 0], ![0, (a : ℝ)⁻¹]], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, mul_inv_cancel₀ a.ne_zero]⟩

/-- Entry formulas for `dilationSL`. -/
@[simp] theorem dilationSL_apply (a : ℝˣ) (i j : Fin 2) :
    dilationSL a i j = Matrix.of ![![(a : ℝ), 0], ![0, (a : ℝ)⁻¹]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Real upper-triangular shift $\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{R})$ for $b \in \mathbb{R}$. -/
def realShiftSL (b : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, b], ![0, 1]], by rw [Matrix.det_fin_two_of]; ring⟩

/-- Entry formulas for `realShiftSL`. -/
@[simp] theorem realShiftSL_apply (b : ℝ) (i j : Fin 2) :
    realShiftSL b i j = Matrix.of ![![1, b], ![0, 1]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Standard inversion matrix $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{R})$. -/
def inversionSL : SL(2, ℝ) :=
  ⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- Entry formulas for `inversionSL`. -/
@[simp] theorem inversionSL_apply (i j : Fin 2) :
    inversionSL i j = Matrix.of ![![0, 1], ![-1, 0]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma lowerShift_mem_closure (t : ℝ) :
    (⟨Matrix.of ![![1, 0], ![t, 1]], by rw [Matrix.det_fin_two_of]; ring⟩ : SL(2, ℝ)) ∈
      Submonoid.closure (Set.range dilationSL ∪ Set.range realShiftSL ∪ {inversionSL}) := by
  let S := Submonoid.closure (Set.range dilationSL ∪ Set.range realShiftSL ∪ {inversionSL})
  have hJ : inversionSL ∈ S := Submonoid.subset_closure (Or.inr rfl)
  have hsh : realShiftSL (-t) ∈ S := Submonoid.subset_closure (Or.inl (Or.inr ⟨-t, rfl⟩))
  have heq : (⟨Matrix.of ![![1, 0], ![t, 1]], by rw [Matrix.det_fin_two_of]; ring⟩ : SL(2, ℝ)) =
      inversionSL * realShiftSL (-t) * inversionSL ^ 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  exact S.mul_mem (S.mul_mem hJ hsh) (S.pow_mem hJ 3)

/-- Monoid generation of $\mathrm{SL}(2, \mathbb{R})$ by dilations, real shifts, and the
inversion matrix $J$. -/
theorem sl2Real_closure_generators :
    Submonoid.closure (Set.range dilationSL ∪ Set.range realShiftSL ∪ {inversionSL}) = ⊤ := by
  let S := Submonoid.closure (Set.range dilationSL ∪ Set.range realShiftSL ∪ {inversionSL})
  rw [eq_top_iff]; intro A _
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.det_coe; rwa [Matrix.det_fin_two] at this
  have hupper : ∀ B : SL(2, ℝ), B 1 0 = 0 → B ∈ S := fun B hB10 ↦ by
    have hBd : B 0 0 * B 1 1 = 1 := by
      have := B.det_coe; rwa [Matrix.det_fin_two, hB10, mul_zero, sub_zero] at this
    have ha0 : B 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hBd
    have hd_eq : B 1 1 = (B 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hBd
    have hBeq : B = realShiftSL (B 0 1 * B 0 0) * dilationSL (Units.mk0 (B 0 0) ha0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.zero_eta, Fin.mk_one, realShiftSL_apply, dilationSL_apply, Units.val_mk0,
          hB10, hd_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_zero, zero_mul,
          add_zero, zero_add, one_mul]
      exact (mul_inv_cancel_right₀ ha0 _).symm
    rw [hBeq]
    exact S.mul_mem (Submonoid.subset_closure (Or.inl (Or.inr ⟨_, rfl⟩)))
      (Submonoid.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩)))
  by_cases hc : A 1 0 = 0
  · exact hupper A hc
  · let L : SL(2, ℝ) := ⟨Matrix.of ![![1, 0], ![A 1 0, 1]], by rw [Matrix.det_fin_two_of]; ring⟩
    let U₁ := realShiftSL ((A 0 0 - 1) / A 1 0)
    let U₂ := realShiftSL ((A 1 1 - 1) / A 1 0)
    have hA_eq : A = U₁ * L * U₂ := by
      have hU₁_mat : (U₁ : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of ![![1, (A 0 0 - 1) / A 1 0], ![0, 1]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [U₁]
      have hL_mat : (L : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of ![![1, 0], ![A 1 0, 1]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [L]
      have hU₂_mat : (U₂ : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of ![![1, (A 1 1 - 1) / A 1 0], ![0, 1]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [U₂]
      have hU₁L_mat : (U₁ : Matrix (Fin 2) (Fin 2) ℝ) * (L : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of ![![A 0 0, (A 0 0 - 1) / A 1 0], ![A 1 0, 1]] := by
        rw [hU₁_mat, hL_mat]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
            Matrix.cons_val_one, one_mul, mul_one, mul_zero, zero_add]
        rw [div_mul_cancel₀ _ hc]; ring
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        hU₁L_mat, hU₂_mat]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
          Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      · field_simp [hc]; linear_combination -hdet
      · rw [mul_div_cancel₀ _ hc]; ring
    rw [hA_eq]
    exact S.mul_mem (S.mul_mem (Submonoid.subset_closure (Or.inl (Or.inr ⟨_, rfl⟩)))
      (lowerShift_mem_closure (A 1 0)))
      (Submonoid.subset_closure (Or.inl (Or.inr ⟨_, rfl⟩)))

/-- `imaginaryShiftSL` belongs to $\mathrm{SL}_+(2, \mathbb{C})$. -/
theorem imaginaryShiftSL_mem_slPlusSubmonoid : imaginaryShiftSL ∈ SLPlusSubmonoid := by
  rw [mem_slPlusSubmonoid_iff, isEndomatrix_iff]
  refine fun z hz ↦ ⟨by simp, ?_⟩
  change 0 < (moebiusMap (Matrix.SpecialLinearGroup.mapGL ℂ imaginaryShiftSL) z).im
  have hzim : 0 < z.im := hz
  simp [moebiusMap_def]; linarith

private lemma contactDegree_imaginaryShiftSL :
    contactDegree (Matrix.SpecialLinearGroup.mapGL ℂ imaginaryShiftSL) = 1 := by
  have hendo := mem_slPlusSubmonoid_iff.mp imaginaryShiftSL_mem_slPlusSubmonoid
  have hnotAuto : ¬ IsAutomatrix (Matrix.SpecialLinearGroup.mapGL ℂ imaginaryShiftSL) := by
    rw [isAutomatrix_mapGL_iff]; rintro ⟨A, hA⟩
    have := congrArg (fun S : SL(2, ℂ) ↦ (S 0 1).im) hA
    simp at this
  have hform := (contactDegree_eq_norm_det_div hendo hnotAuto).2
  have hdet : ((Matrix.SpecialLinearGroup.mapGL ℂ imaginaryShiftSL : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp
  rw [hdet, norm_one] at hform
  simpa using hform

/-- Semigroup generation of $\mathrm{SL}_+(2, \mathbb{C})$: $\mathrm{SL}_+(2, \mathbb{C})$ is
the submonoid of $\mathrm{SL}(2, \mathbb{C})$ generated by $\mathrm{SL}(2, \mathbb{R})$ and the
purely imaginary shift $\begin{pmatrix} 1 & i \\ 0 & 1 \end{pmatrix}$. -/
theorem slPlusSubmonoid_eq_closure :
    Submonoid.closure
        ((Matrix.SpecialLinearGroup.map Complex.ofRealHom) '' Set.univ ∪ {imaginaryShiftSL}) =
      SLPlusSubmonoid := by
  let S := Submonoid.closure
    ((Matrix.SpecialLinearGroup.map Complex.ofRealHom) '' Set.univ ∪ {imaginaryShiftSL})
  refine le_antisymm ?_ ?_
  · rw [Submonoid.closure_le]
    rintro x (⟨A, -, rfl⟩ | rfl)
    · change Matrix.SpecialLinearGroup.map Complex.ofRealHom A ∈ SLPlusSubmonoid
      rw [mem_slPlusSubmonoid_iff, ← glRealToComplex_toGL]
      exact isEndomatrix_glRealToComplex_iff.mpr (by simp [mem_glPlusReal_iff])
    · exact imaginaryShiftSL_mem_slPlusSubmonoid
  · intro x hx
    by_cases hreal : x ∈ (Matrix.SpecialLinearGroup.map Complex.ofRealHom).range
    · obtain ⟨A, rfl⟩ := hreal
      exact Submonoid.subset_closure (Or.inl ⟨A, mem_univ _, rfl⟩)
    · have hnotAuto : ¬ IsAutomatrix (Matrix.SpecialLinearGroup.mapGL ℂ x) := by
        rwa [isAutomatrix_mapGL_iff]
      have hendo : IsEndomatrix (Matrix.SpecialLinearGroup.mapGL ℂ x) :=
        mem_slPlusSubmonoid_iff.mp hx
      obtain ⟨hκ_pos, hκ_le⟩ := contactDegree_pos_and_le_one hendo hnotAuto
      rcases hκ_le.eq_or_lt with hκ1 | hκ_lt
      · have hnot_imag : imaginaryShiftSL ∉
            (Matrix.SpecialLinearGroup.map Complex.ofRealHom).range := by
          rintro ⟨A, hA⟩
          have := congrArg (fun g : SL(2, ℂ) ↦ (g 0 1).im) hA
          simp at this
        have hκeq : contactDegree (Matrix.SpecialLinearGroup.mapGL ℂ x) =
            contactDegree (Matrix.SpecialLinearGroup.mapGL ℂ imaginaryShiftSL) :=
          hκ1.trans contactDegree_imaginaryShiftSL.symm
        obtain ⟨A, B, hx_eq⟩ := (contactDegree_eq_iff_exists_sl2Real_biorbit
          imaginaryShiftSL_mem_slPlusSubmonoid hnot_imag hx hreal).mp hκeq.symm
        rw [hx_eq]
        exact S.mul_mem (S.mul_mem (Submonoid.subset_closure (Or.inl ⟨A, mem_univ _, rfl⟩))
          (Submonoid.subset_closure (Or.inr rfl)))
          (Submonoid.subset_closure (Or.inl ⟨B, mem_univ _, rfl⟩))
      · set κ : ℝ := contactDegree (Matrix.SpecialLinearGroup.mapGL ℂ x)
        let r : ℝ := (1 - κ) / (2 * κ)
        have hr_pos : 0 < r := div_pos (sub_pos.mpr hκ_lt) (by positivity)
        let u : ℝˣ := Units.mk0 √r (Real.sqrt_pos.mpr hr_pos).ne'
        let D : SL(2, ℂ) := Matrix.SpecialLinearGroup.map Complex.ofRealHom (dilationSL u)
        let Jc : SL(2, ℂ) := Matrix.SpecialLinearGroup.map Complex.ofRealHom inversionSL
        let N : SL(2, ℂ) := D * imaginaryShiftSL * D⁻¹ * Jc * imaginaryShiftSL
        have hD_mem : D ∈ S := Submonoid.subset_closure (Or.inl ⟨_, mem_univ _, rfl⟩)
        have hDinv_eq : D⁻¹ = Matrix.SpecialLinearGroup.map Complex.ofRealHom (dilationSL u⁻¹) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [D, u]
        have hDinv_mem : D⁻¹ ∈ S := by
          rw [hDinv_eq]; exact Submonoid.subset_closure (Or.inl ⟨_, mem_univ _, rfl⟩)
        have hJc_mem : Jc ∈ S := Submonoid.subset_closure (Or.inl ⟨_, mem_univ _, rfl⟩)
        have him_mem : imaginaryShiftSL ∈ S := Submonoid.subset_closure (Or.inr rfl)
        have hN_mem : N ∈ S := S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem hD_mem him_mem) hDinv_mem)
          hJc_mem) him_mem
        have hN_plus : N ∈ SLPlusSubmonoid :=
          (Submonoid.closure_le.mpr (by
            rintro y (⟨A, -, rfl⟩ | rfl)
            · change Matrix.SpecialLinearGroup.map Complex.ofRealHom A ∈ SLPlusSubmonoid
              rw [mem_slPlusSubmonoid_iff, ← glRealToComplex_toGL]
              exact isEndomatrix_glRealToComplex_iff.mpr (by simp [mem_glPlusReal_iff])
            · exact imaginaryShiftSL_mem_slPlusSubmonoid)) hN_mem
        have hN_mat : (N : Matrix (Fin 2) (Fin 2) ℂ) =
            Matrix.of ![![-(r : ℂ) * I, 1 + (r : ℂ)], ![-1, -I]] := by
          have hr_sq : ((√r : ℂ) * (√r : ℂ)) = (r : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr_pos.le]
          have hsqrt_ne : (√r : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr_pos).ne'
          have hD_mat : (D : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.of ![![(√r : ℂ), 0], ![0, (√r : ℂ)⁻¹]] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [D, u]
          have hDinv_mat : ((D⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.of ![![(√r : ℂ)⁻¹, 0], ![0, (√r : ℂ)]] := by
            rw [hDinv_eq]
            ext i j; fin_cases i <;> fin_cases j <;> simp [u]
          have hJc_mat : (Jc : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.of ![![0, 1], ![-1, 0]] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Jc]
          have him_mat : (imaginaryShiftSL : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.of ![![1, I], ![0, 1]] := by
            ext i j; fin_cases i <;> fin_cases j <;> rfl
          have hN_coe : (N : Matrix (Fin 2) (Fin 2) ℂ) =
              (D : Matrix (Fin 2) (Fin 2) ℂ) *
                (imaginaryShiftSL : Matrix (Fin 2) (Fin 2) ℂ) *
                ((D⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
                (Jc : Matrix (Fin 2) (Fin 2) ℂ) *
                (imaginaryShiftSL : Matrix (Fin 2) (Fin 2) ℂ) := by
            simp only [N, Matrix.SpecialLinearGroup.coe_mul]
          have h1 : (D : Matrix (Fin 2) (Fin 2) ℂ) *
              (imaginaryShiftSL : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.of ![![(√r : ℂ), (√r : ℂ) * I], ![0, (√r : ℂ)⁻¹]] := by
            rw [hD_mat, him_mat]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two]
          have h2 : (D : Matrix (Fin 2) (Fin 2) ℂ) *
              (imaginaryShiftSL : Matrix (Fin 2) (Fin 2) ℂ) *
              ((D⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.of ![![1, (r : ℂ) * I], ![0, 1]] := by
            rw [h1, hDinv_mat]
            have h00 : (Matrix.of ![![(√r : ℂ), (√r : ℂ) * I], ![0, (√r : ℂ)⁻¹]] *
                Matrix.of ![![(√r : ℂ)⁻¹, 0], ![0, (√r : ℂ)]]) 0 0 = 1 := by
              rw [Matrix.mul_apply, Fin.sum_univ_two]
              simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                mul_zero, add_zero]
              exact mul_inv_cancel₀ hsqrt_ne
            have h01 : (Matrix.of ![![(√r : ℂ), (√r : ℂ) * I], ![0, (√r : ℂ)⁻¹]] *
                Matrix.of ![![(√r : ℂ)⁻¹, 0], ![0, (√r : ℂ)]]) 0 1 = (r : ℂ) * I := by
              rw [Matrix.mul_apply, Fin.sum_univ_two]
              simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                mul_zero, zero_add]
              calc (√r : ℂ) * I * (√r : ℂ)
                  = ((√r : ℂ) * (√r : ℂ)) * I := by ring
                _ = (r : ℂ) * I := by rw [hr_sq]
            have h10 : (Matrix.of ![![(√r : ℂ), (√r : ℂ) * I], ![0, (√r : ℂ)⁻¹]] *
                Matrix.of ![![(√r : ℂ)⁻¹, 0], ![0, (√r : ℂ)]]) 1 0 = 0 := by
              simp [Matrix.mul_apply, Fin.sum_univ_two]
            have h11 : (Matrix.of ![![(√r : ℂ), (√r : ℂ) * I], ![0, (√r : ℂ)⁻¹]] *
                Matrix.of ![![(√r : ℂ)⁻¹, 0], ![0, (√r : ℂ)]]) 1 1 = 1 := by
              rw [Matrix.mul_apply, Fin.sum_univ_two]
              simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                zero_mul, zero_add]
              exact inv_mul_cancel₀ hsqrt_ne
            ext i j; fin_cases i <;> fin_cases j
            · exact h00
            · exact h01
            · exact h10
            · exact h11
          have h3 : (D : Matrix (Fin 2) (Fin 2) ℂ) *
              (imaginaryShiftSL : Matrix (Fin 2) (Fin 2) ℂ) *
              ((D⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
              (Jc : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.of ![![-(r : ℂ) * I, 1], ![-1, 0]] := by
            rw [h2, hJc_mat]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two]
          rw [hN_coe, h3, him_mat]
          ext i j; fin_cases i <;> fin_cases j <;>
            rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
            simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -(r : ℂ) * I_sq
        have hN_notReal : N ∉ (Matrix.SpecialLinearGroup.map Complex.ofRealHom).range := by
          rintro ⟨A, hA⟩
          have := congrArg (fun g : SL(2, ℂ) ↦ (g 1 1).im) hA
          have hN11 : (N 1 1).im = -1 := by rw [hN_mat]; simp
          simp [hN11] at this
        have hN_notAuto : ¬ IsAutomatrix (Matrix.SpecialLinearGroup.mapGL ℂ N) := by
          rwa [isAutomatrix_mapGL_iff]
        have hN_endo : IsEndomatrix (Matrix.SpecialLinearGroup.mapGL ℂ N) :=
          mem_slPlusSubmonoid_iff.mp hN_plus
        have hN_form := (contactDegree_eq_norm_det_div hN_endo hN_notAuto).2
        have hN_det : ((Matrix.SpecialLinearGroup.mapGL ℂ N : GL (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp
        have hN_re : ((Matrix.SpecialLinearGroup.mapGL ℂ N) 0 0 *
            conj ((Matrix.SpecialLinearGroup.mapGL ℂ N) 1 1) -
            (Matrix.SpecialLinearGroup.mapGL ℂ N) 0 1 *
              conj ((Matrix.SpecialLinearGroup.mapGL ℂ N) 1 0)).re = 2 * r + 1 := by
          have h00 : (Matrix.SpecialLinearGroup.mapGL ℂ N) 0 0 = -(r : ℂ) * I := by
            change (N : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = _; rw [hN_mat]; rfl
          have h01 : (Matrix.SpecialLinearGroup.mapGL ℂ N) 0 1 = 1 + (r : ℂ) := by
            change (N : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = _; rw [hN_mat]; rfl
          have h10 : (Matrix.SpecialLinearGroup.mapGL ℂ N) 1 0 = -1 := by
            change (N : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = _; rw [hN_mat]; rfl
          have h11 : (Matrix.SpecialLinearGroup.mapGL ℂ N) 1 1 = -I := by
            change (N : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = _; rw [hN_mat]; rfl
          rw [h00, h01, h10, h11]
          simp only [map_neg, map_one, conj_I, neg_neg, mul_neg, mul_one, sub_neg_eq_add,
            neg_mul]
          rw [show -((r : ℂ) * I * I) = (r : ℂ) by linear_combination -(r : ℂ) * I_sq]
          simp; ring
        have hκ_eq : contactDegree (Matrix.SpecialLinearGroup.mapGL ℂ x) =
            contactDegree (Matrix.SpecialLinearGroup.mapGL ℂ N) := by
          rw [hN_form, hN_det, norm_one, hN_re]
          have h2r : 2 * r + 1 = κ⁻¹ := by
            dsimp only [r]; field_simp [hκ_pos.ne']; ring
          rw [h2r, one_div, inv_inv]
        obtain ⟨A, B, hx_eq⟩ := (contactDegree_eq_iff_exists_sl2Real_biorbit hN_plus hN_notReal hx
          hreal).mp hκ_eq.symm
        rw [hx_eq]
        exact S.mul_mem (S.mul_mem (Submonoid.subset_closure (Or.inl ⟨A, mem_univ _, rfl⟩)) hN_mem)
          (Submonoid.subset_closure (Or.inl ⟨B, mem_univ _, rfl⟩))

end Papers.arxiv_2504_07617

end

end
