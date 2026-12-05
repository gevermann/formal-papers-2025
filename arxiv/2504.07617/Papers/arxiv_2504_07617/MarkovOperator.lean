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

public import Papers.arxiv_2504_07617.MeasureContinuity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Left-Translated Endomatrices, Markov Operators, and Transformed Measures

This module formalizes under standard Lean axioms the parametric family of left-translated
endomatrices ${}_s M$ ($s \in \overline{\mathbb{R}}$), the induced positive operator $\Lambda_M$
on $C(\overline{\mathbb{R}})$, the transformed representing measure $\lambda^M$, and the main
transformation laws from Section 2 of the paper.

## Main declarations

* `Papers.«arxiv-2504.07617».leftTranslateEndomatrix`: left translate ${}_s M \in
  \mathrm{GL}_+(2, \mathbb{C})$ of an endomatrix $M$ indexed by $s \in \overline{\mathbb{R}}$.
* `Papers.«arxiv-2504.07617».continuous_moebiusMeasureWeakDual_leftTranslate`: weak\*-continuity
  of $s \mapsto \mu_{{}_s M}$ on $\overline{\mathbb{R}} = \mathbb{R} \sqcup \{\infty\}$.
* `Papers.«arxiv-2504.07617».markovOperator`, `Papers.«arxiv-2504.07617».markovOperatorReal`:
  bounded positive linear operators $(\Lambda_M f)(s) = \mu_{{}_s M}(f)$ on
  $C(\overline{\mathbb{R}}, \mathbb{C})$ and $C(\overline{\mathbb{R}}, \mathbb{R})$, together
  with the Markov unit-preservation criterion $\Lambda_M(1) = 1 \iff M.i = i$.
* `Papers.«arxiv-2504.07617».transformedMeasure`,
  `Papers.«arxiv-2504.07617».integral_transformedMeasure`: transformed Borel measure $\lambda^M$
  on $\overline{\mathbb{R}}$ satisfying
  $\int_{\overline{\mathbb{R}}} f(t)\,\lambda^M(dt) =
  \int_{\overline{\mathbb{R}}} \int_{\overline{\mathbb{R}}} f(t)\,\mu_{{}_s M}(dt)\,\lambda(ds)$.
* `Papers.«arxiv-2504.07617».isEndofunction_comp_moebius_eq_nevanlinnaIntegral`,
  `Papers.«arxiv-2504.07617».representingMeasure_comp_moebius`: Theorem 2.4 identifying the
  Herglotz–Nevanlinna integral representation of $\varphi(M.z)$ with real constant
  $\mathrm{Re}\,\varphi(M.i) = \mathrm{Re}\,\varphi(i) +
  \int_{\overline{\mathbb{R}}} \mathrm{Re}\,\phi_s(M.i)\,\lambda(ds)$ and representing measure
  $\lambda^M$.
* `Papers.«arxiv-2504.07617».representingMeasure_leftTranslate_mul`,
  `Papers.«arxiv-2504.07617».markovOperator_mul`: Corollary 2.5 establishing
  $\mu_{{}_s(MN)} = (\mu_{{}_s M})^N$ and $\Lambda_{MN} = \Lambda_M \Lambda_N$.
* `Papers.«arxiv-2504.07617».support_transformedMeasure_of_isAutomatrix`,
  `Papers.«arxiv-2504.07617».support_transformedMeasure_of_not_isAutomatrix`: Remark 4 describing
  the support of $\lambda^M$ as $M^{-1}.[\lambda]$ for automatrices and $\overline{\mathbb{R}}$
  otherwise (for $\lambda \neq 0$).

## Source correspondence

* Section 2 (lines 838–914): left translates ${}_s M$, operator $\Lambda_M$, measure $\lambda^M$,
  Theorem 2.4, Corollary 2.5, and Remark 4.
-/

public section

noncomputable section

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

/-! ### Left-translated endomatrices ${}_s M$ and parametric continuity -/

private lemma isAutomatrix_atomicSLMatrix (x : ℝ) :
    IsAutomatrix (glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x))) :=
  isAutomatrix_glRealToComplex_of_mem_glPlusReal
    (mem_glPlusReal_iff.mpr (by simp [Matrix.SpecialLinearGroup.det_coe]))

/-- Left-translated endomatrix ${}_s M \in \mathrm{GL}_+(2, \mathbb{C})$ indexed by
$s \in \overline{\mathbb{R}}$, defined by
${}_x M = (1 + x^2)^{-1/2} \begin{pmatrix} x & 1 \\ -1 & x \end{pmatrix} M$ for $x \in \mathbb{R}$
and ${}_\infty M = M$. -/
def leftTranslateEndomatrix (M : EndomatrixSubmonoid) (s : OnePoint ℝ) : EndomatrixSubmonoid :=
  OnePoint.rec M
    (fun x : ℝ ↦
      ⟨glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)),
        mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr
          (mem_glPlusReal_iff.mpr (by simp [Matrix.SpecialLinearGroup.det_coe])))⟩ * M) s

/-- Unfolding lemma for `leftTranslateEndomatrix`. -/
theorem leftTranslateEndomatrix_def (M : EndomatrixSubmonoid) (s : OnePoint ℝ) :
    leftTranslateEndomatrix M s =
      OnePoint.rec M
        (fun x : ℝ ↦
          ⟨glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)),
            mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr
              (mem_glPlusReal_iff.mpr (by simp [Matrix.SpecialLinearGroup.det_coe])))⟩ * M) s := by
  rw [leftTranslateEndomatrix]

@[simp] theorem leftTranslateEndomatrix_infty (M : EndomatrixSubmonoid) :
    leftTranslateEndomatrix M ∞ = M := by
  rw [leftTranslateEndomatrix_def]; rfl

@[simp] theorem leftTranslateEndomatrix_coe (M : EndomatrixSubmonoid) (x : ℝ) :
    leftTranslateEndomatrix M (x : OnePoint ℝ) =
      ⟨glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)),
        mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr
          (mem_glPlusReal_iff.mpr (by simp [Matrix.SpecialLinearGroup.det_coe])))⟩ * M := by
  rw [leftTranslateEndomatrix_def]; rfl

/-- Left translation commutes with right multiplication in $\mathrm{GL}_+(2, \mathbb{C})$:
${}_s(MN) = ({}_s M) N$. -/
theorem leftTranslateEndomatrix_mul (M N : EndomatrixSubmonoid) (s : OnePoint ℝ) :
    leftTranslateEndomatrix (M * N) s = leftTranslateEndomatrix M s * N := by
  induction s using OnePoint.rec with
  | infty => simp
  | coe x => simp [mul_assoc]

/-- Negating an endomatrix preserves its associated Möbius endofunction on $\mathbb{C}_+$. -/
theorem moebiusEndofunction_neg (M : EndomatrixSubmonoid) :
    moebiusEndofunction
      ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℂˣ) * M.1,
        mem_endomatrixSubmonoid_iff.mpr
          ((isEndomatrix_scalar_mul_iff (-1 : ℂˣ) M.1).mpr
            (mem_endomatrixSubmonoid_iff.mp M.2))⟩ =
      moebiusEndofunction M :=
  moebiusEndofunction_scalar_mul (-1 : ℂˣ) M

/-- Negating an endomatrix preserves its representing measure $\mu_M$. -/
theorem moebiusMeasure_neg (M : EndomatrixSubmonoid) :
    moebiusMeasure
      ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℂˣ) * M.1,
        mem_endomatrixSubmonoid_iff.mpr
          ((isEndomatrix_scalar_mul_iff (-1 : ℂˣ) M.1).mpr
            (mem_endomatrixSubmonoid_iff.mp M.2))⟩ =
      moebiusMeasure M :=
  moebiusMeasure_scalar_mul (-1 : ℂˣ) M

/-- For every $s \in \overline{\mathbb{R}}$ and $z \in \mathbb{C}_+$, the left-translated Möbius
transform satisfies $\phi_{{}_s M}(z) = \phi_s(M.z)$. -/
@[simp] theorem moebiusMap_leftTranslateEndomatrix (M : EndomatrixSubmonoid) (s : OnePoint ℝ)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    moebiusMap (leftTranslateEndomatrix M s).1 z = atomicKernel s (moebiusMap M.1 z) := by
  induction s using OnePoint.rec with
  | infty => simp
  | coe x =>
    have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
    have hA : IsEndomatrix (glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x))) :=
      isEndomatrix_glRealToComplex_iff.mpr
        (mem_glPlusReal_iff.mpr (by simp [Matrix.SpecialLinearGroup.det_coe]))
    have hMz : moebiusMap M.1 z ∈ upperHalfPlaneSet := (isEndomatrix_iff.mp hM z hz).2
    rw [leftTranslateEndomatrix_coe, Submonoid.coe_mul,
      moebiusMap_mul (isEndomatrix_iff.mp hM z hz).1 (isEndomatrix_iff.mp hA _ hMz).1,
      moebiusMap_atomicSLMatrix]

private lemma inv_atomicGL_matrix (x : ℝ) :
    (((glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)))⁻¹ :
      GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
    Matrix.of ![![((x / √(1 + x ^ 2) : ℝ) : ℂ), ((-1 / √(1 + x ^ 2) : ℝ) : ℂ)],
      ![((1 / √(1 + x ^ 2) : ℝ) : ℂ), ((x / √(1 + x ^ 2) : ℝ) : ℂ)]] := by
  set B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((x / √(1 + x ^ 2) : ℝ) : ℂ), ((-1 / √(1 + x ^ 2) : ℝ) : ℂ)],
      ![((1 / √(1 + x ^ 2) : ℝ) : ℂ), ((x / √(1 + x ^ 2) : ℝ) : ℂ)]]
  have hmul : (((glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)) :
      GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * B) = 1 := by
    ext a b
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hsq : (√(1 + x ^ 2) : ℂ) ^ 2 = (1 : ℂ) + (x : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt hpos.le
    have hne : (√(1 + x ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr hpos
    fin_cases a <;> fin_cases b <;>
      simp only [B, glRealToComplex_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        coe_atomicSLMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      (push_cast; field_simp [hne]; norm_cast
       simp [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + 1), add_comm])
  calc
    (((glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)))⁻¹ :
        GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      = (((glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)))⁻¹ :
          GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((((glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)) :
            GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) * B) := by rw [hmul, mul_one]
    _ = ((((glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)))⁻¹ *
            glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)) :
            GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) * B := by
          rw [← mul_assoc, Units.val_mul]
    _ = B := by rw [inv_mul_cancel, Units.val_one, one_mul]
private lemma continuous_atomicGL :
    Continuous fun x : ℝ ↦
      glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)) := by
  have hsqrt_pos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun _ ↦ by positivity
  have h1 : Continuous fun x : ℝ ↦ ((x / √(1 + x ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun x : ℝ ↦ x).div
      (Real.continuous_sqrt.comp (by fun_prop)) fun x ↦ Real.sqrt_ne_zero'.mpr (hsqrt_pos x))
  have h2 : Continuous fun x : ℝ ↦ ((1 / √(1 + x ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.div
      (Real.continuous_sqrt.comp (by fun_prop)) fun x ↦ Real.sqrt_ne_zero'.mpr (hsqrt_pos x))
  have h3 : Continuous fun x : ℝ ↦ ((-1 / √(1 + x ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.div
      (Real.continuous_sqrt.comp (by fun_prop)) fun x ↦ Real.sqrt_ne_zero'.mpr (hsqrt_pos x))
  rw [Units.continuous_iff]
  refine ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ ?_,
    continuous_pi fun i ↦ continuous_pi fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [Function.comp_apply, glRealToComplex_apply,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_atomicSLMatrix, Matrix.of_apply]
    · exact h1
    · exact h2
    · exact h3
    · exact h1
  · simp_rw [inv_atomicGL_matrix]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
    · exact h1
    · exact h3
    · exact h2
    · exact h1
/-- On $\mathbb{R}$, $x \mapsto {}_x M$ is continuous into `EndomatrixSubmonoid`. -/
theorem continuous_leftTranslateEndomatrix_coe (M : EndomatrixSubmonoid) :
    Continuous fun x : ℝ ↦ leftTranslateEndomatrix M (x : OnePoint ℝ) := by
  simp_rw [leftTranslateEndomatrix_coe]
  refine Continuous.mul ?_ continuous_const
  exact continuous_atomicGL.subtype_mk _
private lemma tendsto_div_sqrt_one_add_sq_atTop :
    Tendsto (fun x : ℝ ↦ x / √(1 + x ^ 2)) atTop (𝓝 1) := by
  have hev : (fun x : ℝ ↦ x / √(1 + x ^ 2)) =ᶠ[atTop]
      fun x : ℝ ↦ 1 / √(x⁻¹ ^ 2 + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h1 : 1 + x ^ 2 = x ^ 2 * (x⁻¹ ^ 2 + 1) := by field_simp [hx.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    field_simp [hx.ne']
  rw [tendsto_congr' hev]
  have h0 : Tendsto (fun x : ℝ ↦ x⁻¹ ^ 2 + 1) atTop (𝓝 (0 ^ 2 + 1)) :=
    ((tendsto_inv_atTop_zero).pow 2).add_const 1
  rw [zero_pow two_ne_zero, zero_add] at h0
  convert tendsto_const_nhds.div h0.sqrt (by simp : √1 ≠ 0) using 1
  simp
private lemma tendsto_div_sqrt_one_add_sq_atBot :
    Tendsto (fun x : ℝ ↦ x / √(1 + x ^ 2)) atBot (𝓝 (-1)) := by
  have hcomp : Tendsto (fun x : ℝ ↦ (-x) / √(1 + (-x) ^ 2)) atBot (𝓝 1) :=
    tendsto_div_sqrt_one_add_sq_atTop.comp tendsto_neg_atBot_atTop
  have heq : (fun x : ℝ ↦ x / √(1 + x ^ 2)) = fun x : ℝ ↦ -((-x) / √(1 + (-x) ^ 2)) := by
    ext x; ring_nf
  rw [heq]; simpa using hcomp.neg
private lemma tendsto_one_div_sqrt_one_add_sq_cocompact :
    Tendsto (fun x : ℝ ↦ 1 / √(1 + x ^ 2)) (cocompact ℝ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  have hnorm : Tendsto (fun x : ℝ ↦ ‖x‖) (cobounded ℝ) atTop :=
    tendsto_norm_cobounded_atTop (E := ℝ)
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) (cobounded ℝ) atTop := by
    have hpow := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp hnorm
    refine hpow.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  have h1 : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) (cobounded ℝ) atTop :=
    tendsto_atTop_add_const_left (cobounded ℝ) (1 : ℝ) hsq
  have h2 : Tendsto (fun x : ℝ ↦ √(1 + x ^ 2)) (cobounded ℝ) atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  have h3 : Tendsto (fun x : ℝ ↦ (√(1 + x ^ 2))⁻¹) (cobounded ℝ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h2
  simpa [one_div] using h3

private lemma tendsto_atomicGL_of_tendsto {l : Filter ℝ} {u : ℂˣ} (hu : u⁻¹ = u)
    (hdiag : Tendsto (fun x : ℝ ↦ ((x / √(1 + x ^ 2) : ℝ) : ℂ)) l (𝓝 (u : ℂ)))
    (hl : l ≤ cocompact ℝ) :
    Tendsto (fun x : ℝ ↦ glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x))) l
      (𝓝 (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) := by
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff, Prod.tendsto_iff]
  simp only [Function.comp_apply, Units.embedProduct_apply]
  have hoff : Tendsto (fun x : ℝ ↦ ((1 / √(1 + x ^ 2) : ℝ) : ℂ)) l (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_sqrt_one_add_sq_cocompact.mono_left hl)
    simpa [Function.comp_def] using h
  refine ⟨?_, ?_⟩
  · change Tendsto (fun n : ℝ ↦ fun i j : Fin 2 ↦
        (glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix n))) i j) l
      (𝓝 (fun i j : Fin 2 ↦ (Matrix.GeneralLinearGroup.scalar (Fin 2) u) i j))
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    fin_cases i <;> fin_cases j <;>
      simp only [glRealToComplex_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        coe_atomicSLMatrix, Matrix.of_apply, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte]
    · exact hdiag
    · exact hoff
    · simpa [neg_div] using hoff.neg
    · exact hdiag
  · refine MulOpposite.continuous_op.continuousAt.tendsto.comp ?_
    simp_rw [inv_atomicGL_matrix]
    rw [← map_inv, hu]
    change Tendsto (fun n : ℝ ↦ fun i j : Fin 2 ↦
        (Matrix.of ![![((n / √(1 + n ^ 2) : ℝ) : ℂ), ((-1 / √(1 + n ^ 2) : ℝ) : ℂ)],
          ![((1 / √(1 + n ^ 2) : ℝ) : ℂ), ((n / √(1 + n ^ 2) : ℝ) : ℂ)]]) i j) l
      (𝓝 (fun i j : Fin 2 ↦ (Matrix.GeneralLinearGroup.scalar (Fin 2) u) i j))
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte]
    · exact hdiag
    · simpa [neg_div] using hoff.neg
    · exact hoff
    · exact hdiag

/-- As $x \to +\infty$, ${}_x M$ converges to $M$ in `EndomatrixSubmonoid`. -/
theorem tendsto_leftTranslateEndomatrix_atTop (M : EndomatrixSubmonoid) :
    Tendsto (fun x : ℝ ↦ leftTranslateEndomatrix M (x : OnePoint ℝ)) atTop (𝓝 M) := by
  simp_rw [leftTranslateEndomatrix_coe]
  have hdiag : Tendsto (fun x : ℝ ↦ ((x / √(1 + x ^ 2) : ℝ) : ℂ)) atTop (𝓝 ((1 : ℂˣ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_div_sqrt_one_add_sq_atTop
  have h1 : Tendsto (fun x : ℝ ↦
      (⟨glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)),
        mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr
          (mem_glPlusReal_iff.mpr (by simp [Matrix.SpecialLinearGroup.det_coe])))⟩ :
        EndomatrixSubmonoid)) atTop (𝓝 1) :=
    tendsto_subtype_rng.mpr (tendsto_atomicGL_of_tendsto inv_one hdiag atTop_le_cocompact)
  simpa using h1.mul tendsto_const_nhds

/-- As $x \to -\infty$, ${}_x M$ converges to $-M$ in `EndomatrixSubmonoid`. -/
theorem tendsto_leftTranslateEndomatrix_atBot (M : EndomatrixSubmonoid) :
    Tendsto (fun x : ℝ ↦ leftTranslateEndomatrix M (x : OnePoint ℝ)) atBot
      (𝓝 ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℂˣ) * M.1,
        mem_endomatrixSubmonoid_iff.mpr
          ((isEndomatrix_scalar_mul_iff (-1 : ℂˣ) M.1).mpr
            (mem_endomatrixSubmonoid_iff.mp M.2))⟩) := by
  simp_rw [leftTranslateEndomatrix_coe]
  have hdiag : Tendsto (fun x : ℝ ↦ ((x / √(1 + x ^ 2) : ℝ) : ℂ)) atBot
      (𝓝 (((-1 : ℂˣ) : ℂ))) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_div_sqrt_one_add_sq_atBot
    simpa [Function.comp_def, Units.val_neg, Units.val_one] using h
  have h1 : Tendsto (fun x : ℝ ↦
      (⟨glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x)),
        mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr
          (mem_glPlusReal_iff.mpr (by simp [Matrix.SpecialLinearGroup.det_coe])))⟩ :
        EndomatrixSubmonoid)) atBot
      (𝓝 ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℂˣ),
        mem_endomatrixSubmonoid_iff.mpr (by
          simpa using (isEndomatrix_scalar_mul_iff (-1 : ℂˣ) 1).mpr
            (by simpa using (mem_endomatrixSubmonoid_iff.mp (1 : EndomatrixSubmonoid).2)))⟩) :=
    tendsto_subtype_rng.mpr (tendsto_atomicGL_of_tendsto inv_neg_one hdiag atBot_le_cocompact)
  convert h1.mul tendsto_const_nhds using 1

/-- The family $s \mapsto \mu_{{}_s M}$ is weak\*-continuous on $\overline{\mathbb{R}}$ in
`WeakDual ℂ C(OnePoint ℝ, ℂ)`. -/
theorem continuous_moebiusMeasureWeakDual_leftTranslate (M : EndomatrixSubmonoid) :
    Continuous fun s : OnePoint ℝ ↦ moebiusMeasureWeakDual (leftTranslateEndomatrix M s) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, continuous_moebiusMeasureWeakDual.comp
    (continuous_leftTranslateEndomatrix_coe M)⟩
  rw [coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have hbot : Tendsto
        (fun x : ℝ ↦ moebiusMeasureWeakDual (leftTranslateEndomatrix M (x : OnePoint ℝ)))
        atBot (𝓝 (moebiusMeasureWeakDual
          ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℂˣ) * M.1,
            mem_endomatrixSubmonoid_iff.mpr
              ((isEndomatrix_scalar_mul_iff (-1 : ℂˣ) M.1).mpr
                (mem_endomatrixSubmonoid_iff.mp M.2))⟩)) :=
      continuous_moebiusMeasureWeakDual.continuousAt.tendsto.comp
        (tendsto_leftTranslateEndomatrix_atBot M)
    have heq : moebiusMeasureWeakDual
        ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℂˣ) * M.1,
          mem_endomatrixSubmonoid_iff.mpr
            ((isEndomatrix_scalar_mul_iff (-1 : ℂˣ) M.1).mpr
              (mem_endomatrixSubmonoid_iff.mp M.2))⟩ =
        moebiusMeasureWeakDual (leftTranslateEndomatrix M ∞) := by
      apply ContinuousLinearMap.ext; intro f
      change (moebiusMeasureWeakDual
          ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℂˣ) * M.1,
            mem_endomatrixSubmonoid_iff.mpr
              ((isEndomatrix_scalar_mul_iff (-1 : ℂˣ) M.1).mpr
                (mem_endomatrixSubmonoid_iff.mp M.2))⟩ :
          C(OnePoint ℝ, ℂ) →L[ℂ] ℂ) f =
        (moebiusMeasureWeakDual (leftTranslateEndomatrix M ∞) :
          C(OnePoint ℝ, ℂ) →L[ℂ] ℂ) f
      rw [leftTranslateEndomatrix_infty, moebiusMeasureWeakDual_apply,
        moebiusMeasureWeakDual_apply, moebiusMeasure_scalar_mul]
    rwa [heq] at hbot
  · have htop : Tendsto
        (fun x : ℝ ↦ moebiusMeasureWeakDual (leftTranslateEndomatrix M (x : OnePoint ℝ)))
        atTop (𝓝 (moebiusMeasureWeakDual M)) :=
      continuous_moebiusMeasureWeakDual.continuousAt.tendsto.comp
        (tendsto_leftTranslateEndomatrix_atTop M)
    simpa [leftTranslateEndomatrix_infty] using htop

/-! ### Positive operator $\Lambda_M$ on $C(\overline{\mathbb{R}})$ and Markov criterion -/

private lemma continuous_integral_leftTranslate (M : EndomatrixSubmonoid)
    (f : C(OnePoint ℝ, ℂ)) :
    Continuous fun s : OnePoint ℝ ↦
      ∫ t : OnePoint ℝ, f t ∂(moebiusMeasure (leftTranslateEndomatrix M s)) := by
  have heq : (fun s : OnePoint ℝ ↦
        ∫ t : OnePoint ℝ, f t ∂(moebiusMeasure (leftTranslateEndomatrix M s))) =
      fun s ↦ moebiusMeasureWeakDual (leftTranslateEndomatrix M s) f := by
    ext s; simp [moebiusMeasureWeakDual_apply]
  rw [heq]
  exact (WeakDual.eval_continuous f).comp (continuous_moebiusMeasureWeakDual_leftTranslate M)

private lemma continuous_integral_leftTranslate_real (M : EndomatrixSubmonoid)
    (f : C(OnePoint ℝ, ℝ)) :
    Continuous fun s : OnePoint ℝ ↦
      ∫ t : OnePoint ℝ, f t ∂(moebiusMeasure (leftTranslateEndomatrix M s)) := by
  let fc : C(OnePoint ℝ, ℂ) := ⟨fun t ↦ (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have heq : (fun s : OnePoint ℝ ↦
        ∫ t : OnePoint ℝ, f t ∂(moebiusMeasure (leftTranslateEndomatrix M s))) =
      fun s ↦ (∫ t : OnePoint ℝ, fc t ∂(moebiusMeasure (leftTranslateEndomatrix M s))).re := by
    ext s
    have hint : Integrable (fun t : OnePoint ℝ ↦ f t)
        (moebiusMeasure (leftTranslateEndomatrix M s)) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (Complex.ofRealCLM.integral_comp_comm hint).symm ▸ (Complex.ofReal_re _).symm
  rw [heq]
  exact Complex.continuous_re.comp (continuous_integral_leftTranslate M fc)

private def leftTranslateMassBound (M : EndomatrixSubmonoid) : ℝ :=
  SupSet.sSup (Set.range fun s : OnePoint ℝ ↦
    (moebiusMeasure (leftTranslateEndomatrix M s)).real univ)

private lemma le_leftTranslateMassBound (M : EndomatrixSubmonoid) (s : OnePoint ℝ) :
    (moebiusMeasure (leftTranslateEndomatrix M s)).real univ ≤ leftTranslateMassBound M := by
  have hcont : Continuous fun u : OnePoint ℝ ↦
      (moebiusMeasure (leftTranslateEndomatrix M u)).real univ := by
    have heq : (fun u : OnePoint ℝ ↦
          (moebiusMeasure (leftTranslateEndomatrix M u)).real univ) =
        fun u ↦ ∫ _ : OnePoint ℝ, (1 : ℝ) ∂(moebiusMeasure (leftTranslateEndomatrix M u)) := by
      ext u; simp [Measure.real]
    rw [heq]; exact continuous_integral_leftTranslate_real M 1
  exact le_csSup (isCompact_range hcont).bddAbove ⟨s, rfl⟩

private lemma leftTranslateMassBound_nonneg (M : EndomatrixSubmonoid) :
    0 ≤ leftTranslateMassBound M :=
  le_trans measureReal_nonneg (le_leftTranslateMassBound M ∞)

/-- Bounded positive linear operator $\Lambda_M : C(\overline{\mathbb{R}}, \mathbb{C}) \to
C(\overline{\mathbb{R}}, \mathbb{C})$ defined by
$(\Lambda_M f)(s) = \int_{\overline{\mathbb{R}}} f(t)\,\mu_{{}_s M}(dt)$. -/
def markovOperator (M : EndomatrixSubmonoid) : C(OnePoint ℝ, ℂ) →L[ℂ] C(OnePoint ℝ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun s ↦ ∫ t : OnePoint ℝ, f t ∂(moebiusMeasure (leftTranslateEndomatrix M s)),
          continuous_integral_leftTranslate M f⟩
      map_add' := fun f g ↦ by
        ext s
        exact integral_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f ↦ by
        ext s
        simpa [smul_eq_mul] using
          integral_const_mul c (fun t : OnePoint ℝ ↦ f t)
            (μ := moebiusMeasure (leftTranslateEndomatrix M s)) }
    (leftTranslateMassBound M)
    fun f ↦ by
      rw [ContinuousMap.norm_le _
        (mul_nonneg (leftTranslateMassBound_nonneg M) (norm_nonneg f))]
      intro s
      calc
        ‖∫ t : OnePoint ℝ, f t ∂(moebiusMeasure (leftTranslateEndomatrix M s))‖
          ≤ ∫ t : OnePoint ℝ, ‖f t‖ ∂(moebiusMeasure (leftTranslateEndomatrix M s)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : OnePoint ℝ, ‖f‖ ∂(moebiusMeasure (leftTranslateEndomatrix M s)) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun t ↦ ContinuousMap.norm_coe_le_norm f t)
        _ = (moebiusMeasure (leftTranslateEndomatrix M s)).real univ * ‖f‖ := by
            simp [Measure.real, mul_comm]
        _ ≤ leftTranslateMassBound M * ‖f‖ :=
            mul_le_mul_of_nonneg_right (le_leftTranslateMassBound M s) (norm_nonneg f)

@[simp] theorem markovOperator_apply (M : EndomatrixSubmonoid) (f : C(OnePoint ℝ, ℂ))
    (s : OnePoint ℝ) :
    markovOperator M f s =
      ∫ t : OnePoint ℝ, f t ∂(moebiusMeasure (leftTranslateEndomatrix M s)) := by
  rw [markovOperator, LinearMap.mkContinuous_apply]; rfl

/-- Real-valued counterpart $\Lambda_M : C(\overline{\mathbb{R}}, \mathbb{R}) \to
C(\overline{\mathbb{R}}, \mathbb{R})$ of `markovOperator`. -/
def markovOperatorReal (M : EndomatrixSubmonoid) : C(OnePoint ℝ, ℝ) →L[ℝ] C(OnePoint ℝ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun s ↦ ∫ t : OnePoint ℝ, f t ∂(moebiusMeasure (leftTranslateEndomatrix M s)),
          continuous_integral_leftTranslate_real M f⟩
      map_add' := fun f g ↦ by
        ext s
        exact integral_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f ↦ by
        ext s
        simpa [smul_eq_mul] using
          integral_const_mul c (fun t : OnePoint ℝ ↦ f t)
            (μ := moebiusMeasure (leftTranslateEndomatrix M s)) }
    (leftTranslateMassBound M)
    fun f ↦ by
      rw [ContinuousMap.norm_le _
        (mul_nonneg (leftTranslateMassBound_nonneg M) (norm_nonneg f))]
      intro s
      calc
        ‖∫ t : OnePoint ℝ, f t ∂(moebiusMeasure (leftTranslateEndomatrix M s))‖
          ≤ ∫ t : OnePoint ℝ, ‖f t‖ ∂(moebiusMeasure (leftTranslateEndomatrix M s)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : OnePoint ℝ, ‖f‖ ∂(moebiusMeasure (leftTranslateEndomatrix M s)) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun t ↦ ContinuousMap.norm_coe_le_norm f t)
        _ = (moebiusMeasure (leftTranslateEndomatrix M s)).real univ * ‖f‖ := by
            simp [Measure.real, mul_comm]
        _ ≤ leftTranslateMassBound M * ‖f‖ :=
            mul_le_mul_of_nonneg_right (le_leftTranslateMassBound M s) (norm_nonneg f)

@[simp] theorem markovOperatorReal_apply (M : EndomatrixSubmonoid) (f : C(OnePoint ℝ, ℝ))
    (s : OnePoint ℝ) :
    markovOperatorReal M f s =
      ∫ t : OnePoint ℝ, f t ∂(moebiusMeasure (leftTranslateEndomatrix M s)) := by
  rw [markovOperatorReal, LinearMap.mkContinuous_apply]; rfl

/-- Positivity of $\Lambda_M$: if $f \ge 0$ on $\overline{\mathbb{R}}$, then
$\Lambda_M(f) \ge 0$. -/
theorem markovOperatorReal_nonneg (M : EndomatrixSubmonoid) {f : C(OnePoint ℝ, ℝ)} (hf : 0 ≤ f) :
    0 ≤ markovOperatorReal M f := fun _ ↦ integral_nonneg fun t ↦ hf t

/-- Evaluating $\Lambda_M(1)$ at $s \in \overline{\mathbb{R}}$ yields
$\mu_{{}_s M}(\overline{\mathbb{R}}) = \mathrm{Im}\,\phi_s(M.i)$. -/
theorem markovOperator_one_apply (M : EndomatrixSubmonoid) (s : OnePoint ℝ) :
    markovOperator M 1 s = ((atomicKernel s (moebiusMap M.1 I)).im : ℂ) := by
  have hint1 : (∫ t : OnePoint ℝ, (1 : C(OnePoint ℝ, ℂ)) t
      ∂(moebiusMeasure (leftTranslateEndomatrix M s))) =
      ((moebiusMeasure (leftTranslateEndomatrix M s)).real univ : ℂ) := by
    simp [Measure.real]
  rw [markovOperator_apply, hint1, moebiusMeasure_real_univ,
    moebiusMap_leftTranslateEndomatrix M s (by simp [upperHalfPlaneSet])]

/-- Markov criterion: $\Lambda_M(1) = 1$ in $C(\overline{\mathbb{R}}, \mathbb{C})$ if and only if
$M.i = i$. -/
theorem markovOperator_one_eq_one_iff (M : EndomatrixSubmonoid) :
    markovOperator M 1 = 1 ↔ moebiusMap M.1 I = I := by
  refine ⟨fun h ↦ ?_, fun hMi ↦ ?_⟩
  · have hinfty : (atomicKernel ∞ (moebiusMap M.1 I)).im = 1 := by
      have h0 := congrArg (fun g : C(OnePoint ℝ, ℂ) ↦ (g ∞).re) h
      rw [markovOperator_one_apply, ContinuousMap.one_apply, Complex.one_re,
        Complex.ofReal_re] at h0
      exact h0
    have hzero : (atomicKernel ((0 : ℝ) : OnePoint ℝ) (moebiusMap M.1 I)).im = 1 := by
      have h0 := congrArg (fun g : C(OnePoint ℝ, ℂ) ↦ (g ((0 : ℝ) : OnePoint ℝ)).re) h
      rw [markovOperator_one_apply, ContinuousMap.one_apply, Complex.one_re,
        Complex.ofReal_re] at h0
      exact h0
    rw [atomicKernel_infty] at hinfty
    rw [atomicKernel_coe_im] at hzero
    simp only [ofReal_zero, zero_pow two_ne_zero, add_zero, mul_one, zero_sub,
      normSq_neg] at hzero
    have hnsq : normSq (moebiusMap M.1 I) = 1 := by
      have hne : normSq (moebiusMap M.1 I) ≠ 0 := by
        intro h0; rw [h0, div_zero] at hzero; norm_num at hzero
      field_simp [hne] at hzero; linarith
    rw [Complex.normSq_apply, hinfty, mul_one] at hnsq
    have hre : (moebiusMap M.1 I).re = 0 := by nlinarith
    exact Complex.ext (by simp [hre]) (by simp [hinfty])
  · ext s
    rw [markovOperator_one_apply, hMi, atomicKernel_I]
    simp

/-! ### Transformed measure $\lambda^M$, Theorem 2.4, Corollary 2.5, and Remark 4 -/

private lemma one_add_sq_div_normSq_sub_le (w : ℂ) (hw : 0 < w.im) (x : ℝ) :
    (1 + x ^ 2) / ‖(x : ℂ) - w‖ ^ 2 ≤ max 5 ((1 + (2 * |w.re| + 1) ^ 2) / w.im ^ 2) := by
  have hnorm_pos : 0 < ‖(x : ℂ) - w‖ := norm_pos_iff.mpr fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  by_cases hx : |x - w.re| ≤ |w.re| + 1
  · refine le_trans ?_ (le_max_right _ _)
    have hx_abs : |x| ≤ 2 * |w.re| + 1 := by
      have := abs_add_le (x - w.re) w.re; simp only [sub_add_cancel] at this; linarith
    have hx_sq : x ^ 2 ≤ (2 * |w.re| + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have him_le : w.im ≤ ‖(x : ℂ) - w‖ := by
      simpa [abs_of_pos hw] using abs_im_le_norm ((x : ℂ) - w)
    exact div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hw)
      (pow_le_pow_left₀ hw.le him_le 2)
  · refine le_trans ?_ (le_max_left _ _)
    push Not at hx
    have hx_abs : |x| ≤ 2 * |x - w.re| := by
      have := abs_add_le (x - w.re) w.re; simp only [sub_add_cancel] at this; linarith
    have hre_le : |x - w.re| ≤ ‖(x : ℂ) - w‖ := by simpa using abs_re_le_norm ((x : ℂ) - w)
    have h1 : 1 ≤ ‖(x : ℂ) - w‖ ^ 2 := by
      have : 1 ≤ ‖(x : ℂ) - w‖ := by linarith [abs_nonneg w.re]
      nlinarith
    have h2 : x ^ 2 ≤ 4 * ‖(x : ℂ) - w‖ ^ 2 := by
      have : x ^ 2 ≤ (2 * |x - w.re|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
      have : |x - w.re| ^ 2 ≤ ‖(x : ℂ) - w‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      nlinarith
    rw [div_le_iff₀ (sq_pos_of_pos hnorm_pos)]; linarith

private lemma tendsto_one_add_sq_div_sub_sq_cocompact (w : ℂ) (hw : 0 < w.im) :
    Tendsto (fun x : ℝ ↦ ((1 + (x : ℂ) ^ 2) / ((x : ℂ) - w) ^ 2)) (cocompact ℝ) (𝓝 1) := by
  rw [← Metric.cobounded_eq_cocompact, tendsto_iff_norm_sub_tendsto_zero]
  have hcob : Tendsto (fun x : ℝ ↦ |x|) (cobounded ℝ) atTop :=
    tendsto_norm_cobounded_atTop
  have hsub_atTop : Tendsto (fun x : ℝ ↦ |x| - ‖w‖) (cobounded ℝ) atTop :=
    tendsto_atTop_add_const_right (l := cobounded ℝ) (-‖w‖) hcob
  have hratio1 : Tendsto (fun x : ℝ ↦ (1 + ‖w‖ ^ 2) / (|x| - ‖w‖) ^ 2) (cobounded ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hsub_atTop)
  have hratio2 : Tendsto (fun x : ℝ ↦ (2 * ‖w‖) * (|x| / (|x| - ‖w‖) ^ 2)) (cobounded ℝ) (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ |x| / (|x| - ‖w‖) ^ 2) (cobounded ℝ) (𝓝 0) := by
      have hev : (fun x : ℝ ↦ |x| / (|x| - ‖w‖) ^ 2) =ᶠ[cobounded ℝ]
          fun x : ℝ ↦ (|x| - ‖w‖)⁻¹ + ‖w‖ * ((|x| - ‖w‖) ^ 2)⁻¹ := by
        filter_upwards [hsub_atTop.eventually_gt_atTop 0] with x hx
        have hx0 : |x| - ‖w‖ ≠ 0 := hx.ne'
        have hnum : |x| / (|x| - ‖w‖) ^ 2 = ((|x| - ‖w‖) + ‖w‖) / (|x| - ‖w‖) ^ 2 := by
          congr 1; ring
        rw [hnum, add_div, sq, div_mul_cancel_left₀ hx0, div_eq_mul_inv]
      rw [tendsto_congr' hev]
      simpa using (tendsto_inv_atTop_zero.comp hsub_atTop).add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop two_ne_zero).comp hsub_atTop)))
    simpa using (tendsto_const_nhds (x := 2 * ‖w‖)).mul hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hratio1.add hratio2)
  filter_upwards [hsub_atTop.eventually_gt_atTop 0] with x hx
  have hne : (x : ℂ) - w ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hdiff : ((1 + (x : ℂ) ^ 2) / ((x : ℂ) - w) ^ 2) - 1 =
      (1 - w ^ 2 + 2 * (x : ℂ) * w) / ((x : ℂ) - w) ^ 2 := by
    field_simp [hne]; ring
  have hden : |x| - ‖w‖ ≤ ‖(x : ℂ) - w‖ := by
    simpa [Complex.norm_real] using norm_sub_norm_le (x : ℂ) w
  rw [hdiff, norm_div, norm_pow]
  calc
    ‖1 - w ^ 2 + 2 * (x : ℂ) * w‖ / ‖(x : ℂ) - w‖ ^ 2
      ≤ (1 + ‖w‖ ^ 2 + 2 * ‖w‖ * |x|) / (|x| - ‖w‖) ^ 2 := by
          refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos hx)
            (pow_le_pow_left₀ hx.le hden 2)
          have h1 : ‖1 - w ^ 2‖ ≤ 1 + ‖w‖ ^ 2 :=
            (norm_sub_le 1 (w ^ 2)).trans (by simp [norm_pow])
          have h2 : ‖2 * (x : ℂ) * w‖ = 2 * ‖w‖ * |x| := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; ring
          exact (norm_add_le _ _).trans (by linarith)
    _ = (1 + ‖w‖ ^ 2) / (|x| - ‖w‖) ^ 2 + (2 * ‖w‖) * (|x| / (|x| - ‖w‖) ^ 2) := by ring

private def kernelDeriv (s : OnePoint ℝ) (z w : ℂ) : ℂ :=
  OnePoint.rec w (fun x : ℝ ↦ ((1 + (x : ℂ) ^ 2) / ((x : ℂ) - z) ^ 2) * w) s

@[simp] private lemma kernelDeriv_infty (z w : ℂ) : kernelDeriv ∞ z w = w := rfl

@[simp] private lemma kernelDeriv_coe (x : ℝ) (z w : ℂ) :
    kernelDeriv (x : OnePoint ℝ) z w = ((1 + (x : ℂ) ^ 2) / ((x : ℂ) - z) ^ 2) * w := rfl

private lemma differentiableOn_integratedKernel (M : EndomatrixSubmonoid)
    (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν] :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 z) ∂ν)
      upperHalfPlaneSet := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  have hM_diff : DifferentiableOn ℂ (moebiusMap M.1) upperHalfPlaneSet :=
    (isEndofunction_def _ |>.mp hM.isEndofunction_moebiusMap).1
  have hM_im : ∀ z ∈ upperHalfPlaneSet, 0 < (moebiusMap M.1 z).im := fun z hz ↦
    (isEndofunction_iff.mp hM.isEndofunction_moebiusMap).2 z hz
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_upperHalfPlaneSet z₀ hz₀
  let ε : ℝ := r / 2
  have hε0 : 0 < ε := half_pos hr0
  have hball_sub : Metric.closedBall z₀ ε ⊆ upperHalfPlaneSet := fun z hz ↦
    hr_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr0)))
  have hcont_im : ContinuousOn (fun z : ℂ ↦ (moebiusMap M.1 z).im) (Metric.closedBall z₀ ε) :=
    Complex.continuous_im.comp_continuousOn (hM_diff.continuousOn.mono hball_sub)
  obtain ⟨w_min, hw_min, hw_le⟩ :=
    (isCompact_closedBall z₀ ε).exists_isMinOn ⟨z₀, Metric.mem_closedBall_self hε0.le⟩ hcont_im
  set δ : ℝ := (moebiusMap M.1 w_min).im
  have hδ0 : 0 < δ := hM_im w_min (hball_sub hw_min)
  have hcont_re : ContinuousOn (fun z : ℂ ↦ |(moebiusMap M.1 z).re|) (Metric.closedBall z₀ ε) :=
    continuous_abs.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn (hM_diff.continuousOn.mono hball_sub))
  obtain ⟨w_re, _, hw_re_ge⟩ :=
    (isCompact_closedBall z₀ ε).exists_isMaxOn ⟨z₀, Metric.mem_closedBall_self hε0.le⟩ hcont_re
  set R_re : ℝ := |(moebiusMap M.1 w_re).re|
  have hcont_deriv : ContinuousOn (fun z : ℂ ↦ ‖deriv (moebiusMap M.1) z‖)
      (Metric.closedBall z₀ ε) :=
    continuous_norm.comp_continuousOn
      ((hM_diff.deriv isOpen_upperHalfPlaneSet).continuousOn.mono hball_sub)
  obtain ⟨w_max, _, hw_ge⟩ :=
    (isCompact_closedBall z₀ ε).exists_isMaxOn ⟨z₀, Metric.mem_closedBall_self hε0.le⟩ hcont_deriv
  set D : ℝ := ‖deriv (moebiusMap M.1) w_max‖
  let K : ℝ := max 5 ((1 + (2 * R_re + 1) ^ 2) / δ ^ 2) * D
  let F : OnePoint ℝ → ℂ → ℂ := fun s z ↦ atomicKernel s (moebiusMap M.1 z)
  let F' : OnePoint ℝ → ℂ → ℂ := fun s z ↦
    kernelDeriv s (moebiusMap M.1 z) (deriv (moebiusMap M.1) z)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F · z) ν := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz₀] with z hz
    exact (continuous_atomicKernel_left (ne_of_gt (hM_im z hz))).aestronglyMeasurable
  have hF_int : Integrable (F · z₀) ν :=
    (continuous_atomicKernel_left (ne_of_gt (hM_im z₀ hz₀))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' · z₀) ν := by
    have hcont : Continuous (F' · z₀) := by
      rw [OnePoint.continuous_iff]
      refine ⟨?_, ?_⟩
      · simp only [F', kernelDeriv_infty, kernelDeriv_coe]
        simpa using (tendsto_one_add_sq_div_sub_sq_cocompact (moebiusMap M.1 z₀)
          (hM_im z₀ hz₀)).mul (tendsto_const_nhds (x := deriv (moebiusMap M.1) z₀))
      · simp only [F', kernelDeriv_coe]
        refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun x h0 ↦ ?_)
          continuous_const
        have hsq := sq_eq_zero_iff.mp h0
        have := congrArg Complex.im hsq; simp at this; linarith [hM_im z₀ hz₀]
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂ν, ∀ z ∈ Metric.ball z₀ ε, ‖F' s z‖ ≤ K := by
    refine ae_of_all _ fun s z hz ↦ ?_
    have hz_cl : z ∈ Metric.closedBall z₀ ε := Metric.ball_subset_closedBall hz
    have hD_le : ‖deriv (moebiusMap M.1) z‖ ≤ D := hw_ge hz_cl
    induction s using OnePoint.rec with
    | infty =>
      simp only [F', K, kernelDeriv_infty]
      have h1 : (1 : ℝ) ≤ max 5 ((1 + (2 * R_re + 1) ^ 2) / δ ^ 2) :=
        le_trans (by norm_num) (le_max_left _ _)
      have hD0 : 0 ≤ D := le_trans (norm_nonneg _) hD_le
      calc
        ‖deriv (moebiusMap M.1) z‖ ≤ 1 * D := by linarith
        _ ≤ max 5 ((1 + (2 * R_re + 1) ^ 2) / δ ^ 2) * D :=
            mul_le_mul_of_nonneg_right h1 hD0
    | coe x =>
      simp only [F', K, kernelDeriv_coe]
      rw [norm_mul, norm_div, norm_pow]
      have him_z : δ ≤ (moebiusMap M.1 z).im := hw_le hz_cl
      have hre_z : |(moebiusMap M.1 z).re| ≤ R_re := hw_re_ge hz_cl
      have hnum_eq : ‖(1 : ℂ) + (x : ℂ) ^ 2‖ = 1 + x ^ 2 := by
        have hpos : 0 ≤ 1 + x ^ 2 := by positivity
        exact_mod_cast Complex.norm_of_nonneg hpos
      rw [hnum_eq]
      have hfac1 : (1 + x ^ 2) / ‖(x : ℂ) - moebiusMap M.1 z‖ ^ 2 ≤
          max 5 ((1 + (2 * R_re + 1) ^ 2) / δ ^ 2) := by
        refine (one_add_sq_div_normSq_sub_le (moebiusMap M.1 z) (hδ0.trans_le him_z) x).trans ?_
        refine max_le_max le_rfl ?_
        exact div_le_div₀ (by positivity) (by gcongr) (sq_pos_of_pos hδ0)
          (pow_le_pow_left₀ hδ0.le him_z 2)
      exact mul_le_mul hfac1 hD_le (norm_nonneg _) (by positivity)
  have h_diff : ∀ᵐ s ∂ν, ∀ z ∈ Metric.ball z₀ ε, HasDerivAt (F s) (F' s z) z := by
    refine ae_of_all _ fun s z hz ↦ ?_
    have hz_uhp : z ∈ upperHalfPlaneSet := hball_sub (Metric.ball_subset_closedBall hz)
    have hMd : HasDerivAt (moebiusMap M.1) (deriv (moebiusMap M.1) z) z :=
      (hM_diff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz_uhp)).hasDerivAt
    induction s using OnePoint.rec with
    | infty => simpa [F, F'] using hMd
    | coe x =>
      simp only [F, F', kernelDeriv_coe]
      simp_rw [atomicKernel_coe]
      have hne : (x : ℂ) - moebiusMap M.1 z ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith [hM_im z hz_uhp]
      have hnum : HasDerivAt (fun u : ℂ ↦ 1 + (x : ℂ) * moebiusMap M.1 u)
          ((x : ℂ) * deriv (moebiusMap M.1) z) z := by
        simpa using (hMd.const_mul (x : ℂ)).const_add (1 : ℂ)
      have hden : HasDerivAt (fun u : ℂ ↦ (x : ℂ) - moebiusMap M.1 u)
          (-deriv (moebiusMap M.1) z) z := by
        simpa using hMd.const_sub (x : ℂ)
      have hdiv := hnum.div hden hne
      convert hdiv using 1
      rw [div_mul_eq_mul_div]; congr 1; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε0)
    hF_meas hF_int hF'_meas h_bound (integrable_const K) h_diff).2.differentiableAt

private lemma im_integratedKernel_nonneg (M : EndomatrixSubmonoid)
    (ν : Measure (OnePoint ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    0 ≤ (∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 z) ∂ν).im := by
  by_cases hfin : IsFiniteMeasure ν
  · have hint : Integrable (fun s : OnePoint ℝ ↦ atomicKernel s (moebiusMap M.1 z)) ν := by
      have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
      have hMz : moebiusMap M.1 z ∈ upperHalfPlaneSet := (isEndofunction_iff.mp
        hM.isEndofunction_moebiusMap).2 z hz
      exact (continuous_atomicKernel_left (ne_of_gt hMz)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have him_int : (∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 z) ∂ν).im =
        ∫ s : OnePoint ℝ, (atomicKernel s (moebiusMap M.1 z)).im ∂ν :=
      (Complex.imCLM.integral_comp_comm hint).symm
    rw [him_int]
    refine integral_nonneg fun s ↦ ?_
    have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
    exact (atomicKernel_im_pos s ((isEndofunction_iff.mp
      hM.isEndofunction_moebiusMap).2 z hz)).le
  · rw [integral_undef]
    · simp
    · intro hint
      have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
      have hMz : moebiusMap M.1 z ∈ upperHalfPlaneSet := (isEndofunction_iff.mp
        hM.isEndofunction_moebiusMap).2 z hz
      have hcont : Continuous fun s : OnePoint ℝ ↦ ‖atomicKernel s (moebiusMap M.1 z)‖ :=
        continuous_norm.comp (continuous_atomicKernel_left (ne_of_gt hMz))
      obtain ⟨s₀, _, hs₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
      have hpos : 0 < ‖atomicKernel s₀ (moebiusMap M.1 z)‖ :=
        norm_pos_iff.mpr fun h ↦ by
          have := atomicKernel_im_pos s₀ hMz; simp [h] at this
      have hc_le : ∀ s : OnePoint ℝ, ENNReal.ofReal ‖atomicKernel s₀ (moebiusMap M.1 z)‖ ≤
          ‖atomicKernel s (moebiusMap M.1 z)‖ₑ := fun s ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hs₀ (mem_univ s))
      have hlin : ENNReal.ofReal ‖atomicKernel s₀ (moebiusMap M.1 z)‖ * ν univ ≤
          ∫⁻ s : OnePoint ℝ, ‖atomicKernel s (moebiusMap M.1 z)‖ₑ ∂ν := by
        calc
          ENNReal.ofReal ‖atomicKernel s₀ (moebiusMap M.1 z)‖ * ν univ
            = ∫⁻ _ : OnePoint ℝ, ENNReal.ofReal ‖atomicKernel s₀ (moebiusMap M.1 z)‖ ∂ν := by
                simp
          _ ≤ ∫⁻ s : OnePoint ℝ, ‖atomicKernel s (moebiusMap M.1 z)‖ₑ ∂ν := lintegral_mono hc_le
      have hne_top : ENNReal.ofReal ‖atomicKernel s₀ (moebiusMap M.1 z)‖ * ν univ ≠ ⊤ :=
        ne_top_of_le_ne_top hint.2.ne hlin
      have hc_ne0 : ENNReal.ofReal ‖atomicKernel s₀ (moebiusMap M.1 z)‖ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hpos).ne'
      have hmeas : ν univ < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top hc_ne0] at hne_top
        exact hne_top rfl
      exact hfin ⟨hmeas⟩

/-- Transformed Borel measure $\lambda^M$ on $\overline{\mathbb{R}}$ associated with an
endomatrix $M \in \mathrm{GL}_+(2, \mathbb{C})$ and a Borel measure $\lambda$ on
$\overline{\mathbb{R}}$, characterized by
$\int_{\overline{\mathbb{R}}} f(t)\,\lambda^M(dt) =
\int_{\overline{\mathbb{R}}} \int_{\overline{\mathbb{R}}} f(t)\,\mu_{{}_s M}(dt)\,\lambda(ds)$. -/
def transformedMeasure (M : EndomatrixSubmonoid) (ν : Measure (OnePoint ℝ)) :
    Measure (OnePoint ℝ) :=
  representingMeasure (fun z : ℂ ↦ ∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 z) ∂ν)

/-- Unfolding lemma for `transformedMeasure`. -/
theorem transformedMeasure_def (M : EndomatrixSubmonoid) (ν : Measure (OnePoint ℝ)) :
    transformedMeasure M ν =
      representingMeasure (fun z : ℂ ↦ ∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 z) ∂ν) := by
  rw [transformedMeasure]

/-- `transformedMeasure M ν` is always a finite Borel measure on $\overline{\mathbb{R}}$. -/
instance instIsFiniteMeasureTransformedMeasure (M : EndomatrixSubmonoid)
    (ν : Measure (OnePoint ℝ)) : IsFiniteMeasure (transformedMeasure M ν) := by
  rw [transformedMeasure_def]; infer_instance

/-- On the atomic kernels $\phi_t(z)$ ($z \in \mathbb{C} \setminus \mathbb{R}$), integration
against $\lambda^M$ equals the iterated integral against $\mu_{{}_s M}$ and $\lambda$. -/
theorem integral_atomicKernel_transformedMeasure (M : EndomatrixSubmonoid)
    (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν] {z : ℂ} (hz : z.im ≠ 0) :
    ∫ t : OnePoint ℝ, atomicKernel t z ∂(transformedMeasure M ν) =
      ∫ s : OnePoint ℝ, (∫ t : OnePoint ℝ, atomicKernel t z ∂(moebiusMeasure
        (leftTranslateEndomatrix M s))) ∂ν := by
  have hpos : ∀ {w : ℂ}, w ∈ upperHalfPlaneSet →
      ∫ t : OnePoint ℝ, atomicKernel t w ∂(transformedMeasure M ν) =
        ∫ s : OnePoint ℝ, (∫ t : OnePoint ℝ, atomicKernel t w ∂(moebiusMeasure
          (leftTranslateEndomatrix M s))) ∂ν := by
    intro w hw
    have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
    have hMz : moebiusMap M.1 w ∈ upperHalfPlaneSet :=
      (isEndofunction_iff.mp hM.isEndofunction_moebiusMap).2 w hw
    have hspec := representingMeasure_spec (differentiableOn_integratedKernel M ν)
      (fun u hu ↦ im_integratedKernel_nonneg M ν hu) hw
    rw [← transformedMeasure_def, nevanlinnaIntegral_def] at hspec
    have hint_s : Integrable (fun s : OnePoint ℝ ↦ atomicKernel s (moebiusMap M.1 w)) ν :=
      (continuous_atomicKernel_left (ne_of_gt hMz)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hMi : moebiusMap M.1 I ∈ upperHalfPlaneSet :=
      (isEndofunction_iff.mp hM.isEndofunction_moebiusMap).2 I (by simp [upperHalfPlaneSet])
    have hint_I : Integrable (fun s : OnePoint ℝ ↦ atomicKernel s (moebiusMap M.1 I)) ν :=
      (continuous_atomicKernel_left (ne_of_gt hMi)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre_I : (((∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 I) ∂ν).re : ℝ) : ℂ) =
        ∫ s : OnePoint ℝ, ((atomicKernel s (moebiusMap M.1 I)).re : ℂ) ∂ν := by
      have h1 : (∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 I) ∂ν).re =
          ∫ s : OnePoint ℝ, (atomicKernel s (moebiusMap M.1 I)).re ∂ν :=
        (Complex.reCLM.integral_comp_comm hint_I).symm
      rw [h1]
      exact (Complex.ofRealCLM.integral_comp_comm (Complex.reCLM.integrable_comp hint_I)).symm
    have hpt : ∀ s : OnePoint ℝ,
        ∫ t : OnePoint ℝ, atomicKernel t w ∂(moebiusMeasure (leftTranslateEndomatrix M s)) =
          atomicKernel s (moebiusMap M.1 w) - ((atomicKernel s (moebiusMap M.1 I)).re : ℂ) := by
      intro s
      have hsM : IsEndomatrix (leftTranslateEndomatrix M s).1 :=
        mem_endomatrixSubmonoid_iff.mp (leftTranslateEndomatrix M s).2
      have hspec_s := representingMeasure_spec
        (isEndofunction_def _ |>.mp hsM.isEndofunction_moebiusMap).1
        (fun u hu ↦ (isEndofunction_iff.mp hsM.isEndofunction_moebiusMap).2 u hu |>.le) hw
      rw [← moebiusMeasure_def, nevanlinnaIntegral_def,
        moebiusMap_leftTranslateEndomatrix M s hw,
        moebiusMap_leftTranslateEndomatrix M s (by simp [upperHalfPlaneSet])] at hspec_s
      rw [hspec_s]; ring
    have hint_re :
        Integrable (fun s : OnePoint ℝ ↦ ((atomicKernel s (moebiusMap M.1 I)).re : ℂ)) ν :=
      (Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp (continuous_atomicKernel_left
          (ne_of_gt hMi)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [hpt]
    rw [integral_sub hint_s hint_re, ← hre_I, hspec]
    ring
  rcases hz.lt_or_gt with hz_neg | hz_pos
  · have hzc : conj z ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet, hz_neg]
    have hcon_lhs : ∀ t : OnePoint ℝ, atomicKernel t z = conj (atomicKernel t (conj z)) :=
      fun t ↦ by rw [atomicKernel_conj, Complex.conj_conj]
    have hcon_rhs : ∀ s : OnePoint ℝ,
        (∫ t : OnePoint ℝ, atomicKernel t z ∂(moebiusMeasure (leftTranslateEndomatrix M s))) =
          conj (∫ t : OnePoint ℝ, atomicKernel t (conj z)
            ∂(moebiusMeasure (leftTranslateEndomatrix M s))) :=
      fun s ↦ by rw [integral_congr_ae (ae_of_all _ hcon_lhs), integral_conj]
    rw [integral_congr_ae (ae_of_all _ hcon_lhs), integral_congr_ae (ae_of_all _ hcon_rhs),
      integral_conj, integral_conj, hpos hzc]
  · exact hpos hz_pos

/-- Fubini-type integration identity for $\lambda^M$: for every $f \in C(\overline{\mathbb{R}},
\mathbb{C})$,
$\int_{\overline{\mathbb{R}}} f(t)\,\lambda^M(dt) =
\int_{\overline{\mathbb{R}}} \int_{\overline{\mathbb{R}}} f(t)\,\mu_{{}_s M}(dt)\,\lambda(ds)$. -/
theorem integral_transformedMeasure (M : EndomatrixSubmonoid) (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] (f : C(OnePoint ℝ, ℂ)) :
    ∫ t : OnePoint ℝ, f t ∂(transformedMeasure M ν) =
      ∫ s : OnePoint ℝ, markovOperator M f s ∂ν := by
  let L₁ : C(OnePoint ℝ, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ t : OnePoint ℝ, g t ∂(transformedMeasure M ν)
        map_add' := fun g₁ g₂ ↦ integral_add
          (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        map_smul' := fun c g ↦ by
          simp only [ContinuousMap.smul_apply, smul_eq_mul]
          exact integral_const_mul c (fun t : OnePoint ℝ ↦ g t) (μ := transformedMeasure M ν) }
      ((transformedMeasure M ν).real univ)
      fun g ↦ by
        calc
          ‖∫ t : OnePoint ℝ, g t ∂(transformedMeasure M ν)‖
            ≤ ∫ t : OnePoint ℝ, ‖g t‖ ∂(transformedMeasure M ν) := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : OnePoint ℝ, ‖g‖ ∂(transformedMeasure M ν) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
                (ae_of_all _ fun t ↦ ContinuousMap.norm_coe_le_norm g t)
          _ = (transformedMeasure M ν).real univ * ‖g‖ := by simp [Measure.real, mul_comm]
  let L₂ : C(OnePoint ℝ, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ s : OnePoint ℝ, markovOperator M g s ∂ν
        map_add' := fun g₁ g₂ ↦ by
          simp_rw [map_add, ContinuousMap.add_apply]
          exact integral_add
            ((markovOperator M g₁).continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((markovOperator M g₂).continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
        map_smul' := fun c g ↦ by
          simp_rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
          exact integral_const_mul c (fun s : OnePoint ℝ ↦ markovOperator M g s) (μ := ν) }
      (‖markovOperator M‖ * ν.real univ)
      fun g ↦ by
        calc
          ‖∫ s : OnePoint ℝ, markovOperator M g s ∂ν‖
            ≤ ∫ s : OnePoint ℝ, ‖markovOperator M g s‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : OnePoint ℝ, ‖markovOperator M‖ * ‖g‖ ∂ν :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
                (ae_of_all _ fun s ↦ (ContinuousMap.norm_coe_le_norm _ s).trans
                  (ContinuousLinearMap.le_opNorm _ _))
          _ = (‖markovOperator M‖ * ν.real univ) * ‖g‖ := by
              simp [Measure.real]; ring
  let S : Submodule ℂ C(OnePoint ℝ, ℂ) :=
    Submodule.span ℂ (Set.range fun z : {z : ℂ // z.im ≠ 0} ↦
      atomicKernelContinuousMap z.1 z.2)
  have heq_on : ∀ g ∈ S, L₁ g = L₂ g := by
    intro g hg
    refine Submodule.span_induction (p := fun g _ ↦ L₁ g = L₂ g)
      (fun g hg0 ↦ ?_) (by simp)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
      (fun c g₁ _ h₁ ↦ by rw [map_smul, map_smul, h₁]) hg
    rcases hg0 with ⟨⟨z, hz⟩, rfl⟩
    change ∫ t : OnePoint ℝ, atomicKernelContinuousMap z hz t ∂(transformedMeasure M ν) =
      ∫ s : OnePoint ℝ, markovOperator M (atomicKernelContinuousMap z hz) s ∂ν
    simp only [atomicKernelContinuousMap_apply, markovOperator_apply]
    exact integral_atomicKernel_transformedMeasure M ν hz
  have hcl : f ∈ (S.topologicalClosure : Set C(OnePoint ℝ, ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [dense_span_atomicKernelContinuousMap]; exact Submodule.mem_top
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hcl
  apply eq_of_forall_dist_le
  intro ε hε
  let C : ℝ := ‖L₁‖ + ‖L₂‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨g, hgS, hdist⟩ := hcl (ε / C) (div_pos hε hC)
  have h1 : dist (L₁ f) (L₁ g) ≤ ‖L₁‖ * dist f g := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact L₁.le_opNorm (f - g)
  have h2 : dist (L₂ g) (L₂ f) ≤ ‖L₂‖ * dist f g := by
    rw [dist_comm (x := f) (y := g), dist_eq_norm, dist_eq_norm, ← map_sub]
    exact L₂.le_opNorm (g - f)
  calc
    dist (L₁ f) (L₂ f) ≤ dist (L₁ f) (L₁ g) + dist (L₁ g) (L₂ f) := dist_triangle _ _ _
    _ = dist (L₁ f) (L₁ g) + dist (L₂ g) (L₂ f) := by rw [heq_on g hgS]
    _ ≤ (‖L₁‖ + ‖L₂‖) * dist f g := by linarith
    _ ≤ C * (ε / C) :=
        mul_le_mul (by linarith) hdist.le dist_nonneg hC.le
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Real-valued version of `integral_transformedMeasure` for $f \in C(\overline{\mathbb{R}},
\mathbb{R})$. -/
theorem integral_transformedMeasure_real (M : EndomatrixSubmonoid) (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] (f : C(OnePoint ℝ, ℝ)) :
    ∫ t : OnePoint ℝ, f t ∂(transformedMeasure M ν) =
      ∫ s : OnePoint ℝ, markovOperatorReal M f s ∂ν := by
  let fc : C(OnePoint ℝ, ℂ) := ⟨fun t ↦ (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h1 := congrArg Complex.re (integral_transformedMeasure M ν fc)
  have hlhs : (∫ t : OnePoint ℝ, fc t ∂(transformedMeasure M ν)).re =
      ∫ t : OnePoint ℝ, f t ∂(transformedMeasure M ν) := by
    have hint : Integrable (fun t : OnePoint ℝ ↦ f t) (transformedMeasure M ν) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (Complex.ofRealCLM.integral_comp_comm hint).symm ▸ (Complex.ofReal_re _).symm
  have hrhs : (∫ s : OnePoint ℝ, markovOperator M fc s ∂ν).re =
      ∫ s : OnePoint ℝ, markovOperatorReal M f s ∂ν := by
    have hpt : (fun s : OnePoint ℝ ↦ (markovOperator M fc s).re) =
        fun s : OnePoint ℝ ↦ markovOperatorReal M f s := by
      ext s
      rw [markovOperator_apply, markovOperatorReal_apply]
      have hint : Integrable (fun t : OnePoint ℝ ↦ f t)
          (moebiusMeasure (leftTranslateEndomatrix M s)) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact (Complex.ofRealCLM.integral_comp_comm hint).symm ▸ (Complex.ofReal_re _).symm
    have hint2 : Integrable (fun s : OnePoint ℝ ↦ markovOperator M fc s) ν :=
      (markovOperator M fc).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre_int : (∫ s : OnePoint ℝ, markovOperator M fc s ∂ν).re =
        ∫ s : OnePoint ℝ, (markovOperator M fc s).re ∂ν :=
      (Complex.reCLM.integral_comp_comm hint2).symm
    rw [hre_int]
    exact congrArg (∫ s : OnePoint ℝ, · s ∂ν) hpt
  linarith

/-- Theorem 2.4 (representation formula): for any endofunction $\varphi$ on $\mathbb{C}_+$ with
representing measure $\lambda$ and any endomatrix $M \in \mathrm{GL}_+(2, \mathbb{C})$,
$$\varphi(M.z) = \mathrm{Re}\,\varphi(i) + \int_{\overline{\mathbb{R}}} \mathrm{Re}\,\phi_s(M.i)\,
\lambda(ds) + \int_{\overline{\mathbb{R}}} \phi_t(z)\,\lambda^M(dt)$$
and $\mathrm{Re}\,\varphi(M.i) = \mathrm{Re}\,\varphi(i) +
\int_{\overline{\mathbb{R}}} \mathrm{Re}\,\phi_s(M.i)\,\lambda(ds)$. -/
theorem isEndofunction_comp_moebius_eq_nevanlinnaIntegral {φ : ℂ → ℂ} (hφ : IsEndofunction φ)
    (M : EndomatrixSubmonoid) :
    (φ (moebiusMap M.1 I)).re =
        (φ I).re + ∫ s : OnePoint ℝ, (atomicKernel s (moebiusMap M.1 I)).re
          ∂(representingMeasure φ) ∧
      ∀ z ∈ upperHalfPlaneSet,
        φ (moebiusMap M.1 z) =
          nevanlinnaIntegral ((φ (moebiusMap M.1 I)).re)
            (transformedMeasure M (representingMeasure φ)) z := by
  have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  have hφ_diff : DifferentiableOn ℂ φ upperHalfPlaneSet := (isEndofunction_def _ |>.mp hφ).1
  have hφ_im : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im := fun z hz ↦
    (isEndofunction_iff.mp hφ).2 z hz |>.le
  have hM_im : ∀ z ∈ upperHalfPlaneSet, moebiusMap M.1 z ∈ upperHalfPlaneSet := fun z hz ↦
    (isEndofunction_iff.mp hM.isEndofunction_moebiusMap).2 z hz
  have h_eq : ∀ z ∈ upperHalfPlaneSet,
      φ (moebiusMap M.1 z) = ((φ I).re : ℂ) +
        ∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 z) ∂(representingMeasure φ) := by
    intro z hz
    rw [representingMeasure_spec hφ_diff hφ_im (hM_im z hz), nevanlinnaIntegral_def]
  have hMi := hM_im I (by simp [upperHalfPlaneSet])
  have hint_I : Integrable (fun s : OnePoint ℝ ↦ atomicKernel s (moebiusMap M.1 I))
      (representingMeasure φ) :=
    (continuous_atomicKernel_left (ne_of_gt hMi)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : (φ (moebiusMap M.1 I)).re =
      (φ I).re + ∫ s : OnePoint ℝ, (atomicKernel s (moebiusMap M.1 I)).re
        ∂(representingMeasure φ) := by
    have h1 := congrArg Complex.re (h_eq I (by simp [upperHalfPlaneSet]))
    have hre_int : (∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 I)
          ∂(representingMeasure φ)).re =
        ∫ s : OnePoint ℝ, (atomicKernel s (moebiusMap M.1 I)).re
          ∂(representingMeasure φ) :=
      (Complex.reCLM.integral_comp_comm hint_I).symm
    rw [Complex.add_re, Complex.ofReal_re, hre_int] at h1
    exact h1
  refine ⟨hre, fun z hz ↦ ?_⟩
  have hspec := representingMeasure_spec
    (differentiableOn_integratedKernel M (representingMeasure φ))
    (fun u hu ↦ im_integratedKernel_nonneg M (representingMeasure φ) hu) hz
  rw [← transformedMeasure_def, nevanlinnaIntegral_def] at hspec
  rw [h_eq z hz, hspec, nevanlinnaIntegral_def, hre]
  have hre_I : (((∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 I)
        ∂(representingMeasure φ)).re : ℝ) : ℂ) =
      ∫ s : OnePoint ℝ, ((atomicKernel s (moebiusMap M.1 I)).re : ℂ)
        ∂(representingMeasure φ) := by
    have h1 : (∫ s : OnePoint ℝ, atomicKernel s (moebiusMap M.1 I)
          ∂(representingMeasure φ)).re =
        ∫ s : OnePoint ℝ, (atomicKernel s (moebiusMap M.1 I)).re
          ∂(representingMeasure φ) :=
      (Complex.reCLM.integral_comp_comm hint_I).symm
    rw [h1]
    exact (Complex.ofRealCLM.integral_comp_comm (Complex.reCLM.integrable_comp hint_I)).symm
  have hre_I2 : ((∫ s : OnePoint ℝ, (atomicKernel s (moebiusMap M.1 I)).re
        ∂(representingMeasure φ) : ℝ) : ℂ) =
      ∫ s : OnePoint ℝ, ((atomicKernel s (moebiusMap M.1 I)).re : ℂ)
        ∂(representingMeasure φ) :=
    (Complex.ofRealCLM.integral_comp_comm (Complex.reCLM.integrable_comp hint_I)).symm
  rw [hre_I, Complex.ofReal_add, hre_I2]
  ring

/-- Theorem 2.4 (representing measure): for any endofunction $\varphi$ on $\mathbb{C}_+$ and
endomatrix $M \in \mathrm{GL}_+(2, \mathbb{C})$, the representing measure of $\varphi \circ \phi_M$
is $\lambda^M = \mathrm{transformedMeasure}\,M\,(\mathrm{representingMeasure}\,\varphi)$. -/
theorem representingMeasure_comp_moebius {φ : ℂ → ℂ} (hφ : IsEndofunction φ)
    (M : EndomatrixSubmonoid) :
    representingMeasure (φ ∘ moebiusMap M.1) = transformedMeasure M (representingMeasure φ) :=
  eq_representingMeasure_of_eq fun z hz ↦
    (isEndofunction_comp_moebius_eq_nevanlinnaIntegral hφ M).2 z hz

/-- Corollary 2.5 (measure composition): for endomatrices $M, N \in \mathrm{GL}_+(2, \mathbb{C})$
and $s \in \overline{\mathbb{R}}$, $\mu_{{}_s(MN)} = (\mu_{{}_s M})^N$. -/
theorem representingMeasure_leftTranslate_mul (M N : EndomatrixSubmonoid) (s : OnePoint ℝ) :
    moebiusMeasure (leftTranslateEndomatrix (M * N) s) =
      transformedMeasure N (moebiusMeasure (leftTranslateEndomatrix M s)) := by
  have hM : IsEndomatrix (leftTranslateEndomatrix M s).1 :=
    mem_endomatrixSubmonoid_iff.mp (leftTranslateEndomatrix M s).2
  have hN : IsEndomatrix N.1 := mem_endomatrixSubmonoid_iff.mp N.2
  let f₂ := moebiusMap (leftTranslateEndomatrix M s).1 ∘ moebiusMap N.1
  have hf₂ : IsEndofunction f₂ := (isEndofunction_def _).mpr
    ⟨((isEndofunction_def _).mp hM.isEndofunction_moebiusMap).1.comp
      ((isEndofunction_def _).mp hN.isEndofunction_moebiusMap).1
      ((isEndofunction_def _).mp hN.isEndofunction_moebiusMap).2,
    ((isEndofunction_def _).mp hM.isEndofunction_moebiusMap).2.comp
      ((isEndofunction_def _).mp hN.isEndofunction_moebiusMap).2⟩
  rw [moebiusMeasure_def, moebiusMeasure_def (M := leftTranslateEndomatrix M s),
    ← representingMeasure_comp_moebius hM.isEndofunction_moebiusMap N]
  refine eq_representingMeasure_of_eq (α := (f₂ I).re) fun z hz ↦ ?_
  have hpt : moebiusMap (leftTranslateEndomatrix (M * N) s).1 z = f₂ z := by
    rw [leftTranslateEndomatrix_mul, Submonoid.coe_mul]
    exact moebiusMap_mul (isEndomatrix_iff.mp hN z hz).1
      (isEndomatrix_iff.mp hM _ (isEndomatrix_iff.mp hN z hz).2).1
  rw [hpt]
  exact representingMeasure_spec (isEndofunction_def _ |>.mp hf₂).1
    (fun u hu ↦ (isEndofunction_iff.mp hf₂).2 u hu |>.le) hz

/-- Corollary 2.5 (semigroup homomorphism): for endomatrices
$M, N \in \mathrm{GL}_+(2, \mathbb{C})$, $\Lambda_{MN} = \Lambda_M \Lambda_N$. -/
theorem markovOperator_mul (M N : EndomatrixSubmonoid) :
    markovOperator (M * N) = (markovOperator M).comp (markovOperator N) := by
  ext f s
  simp only [ContinuousLinearMap.comp_apply, markovOperator_apply,
    representingMeasure_leftTranslate_mul]
  exact integral_transformedMeasure N (moebiusMeasure (leftTranslateEndomatrix M s)) f

/-- Real-valued version of Corollary 2.5: $\Lambda_{MN} = \Lambda_M \Lambda_N$ on
$C(\overline{\mathbb{R}}, \mathbb{R})$. -/
theorem markovOperatorReal_mul (M N : EndomatrixSubmonoid) :
    markovOperatorReal (M * N) = (markovOperatorReal M).comp (markovOperatorReal N) := by
  ext f s
  simp only [ContinuousLinearMap.comp_apply, markovOperatorReal_apply,
    representingMeasure_leftTranslate_mul]
  exact integral_transformedMeasure_real N (moebiusMeasure (leftTranslateEndomatrix M s)) f

/-! ### Support of $\lambda^M$ (Remark 4) -/

/-- When $M = c A$ is an automatrix ($c \in \mathbb{C}^\times$,
$A \in \mathrm{GL}_+(2, \mathbb{R})$), `transformedMeasure M ν` coincides with
`realMoebiusTransformedMeasure A ν`. -/
theorem transformedMeasure_eq_realMoebiusTransformedMeasure {M : EndomatrixSubmonoid}
    {c : ℂˣ} {A : GL (Fin 2) ℝ} (hA : A ∈ GLPlusReal)
    (hM : M.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) c * glRealToComplex A)
    (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν] :
    transformedMeasure M ν = realMoebiusTransformedMeasure A ν := by
  by_cases hν : ν = 0
  · subst hν
    refine eq_representingMeasure_of_eq (α := 0) fun z _ ↦ ?_
    simp [realMoebiusTransformedMeasure_def, nevanlinnaIntegral_def]
  · let f := nevanlinnaIntegral 0 ν
    have hf : IsEndofunction f := isEndofunction_nevanlinnaIntegral_iff.mpr hν
    have hrep : representingMeasure f = ν := representingMeasure_nevanlinnaIntegral 0 ν
    have hcomp : f ∘ moebiusMap M.1 = f ∘ moebiusMap (glRealToComplex A) := by
      ext z; simp [Function.comp_apply, hM]
    calc
      transformedMeasure M ν = transformedMeasure M (representingMeasure f) := by rw [hrep]
      _ = representingMeasure (f ∘ moebiusMap M.1) := (representingMeasure_comp_moebius hf M).symm
      _ = representingMeasure (f ∘ moebiusMap (glRealToComplex A)) := by rw [hcomp]
      _ = realMoebiusTransformedMeasure A (representingMeasure f) :=
            representingMeasure_comp_glPlusReal hf hA
      _ = realMoebiusTransformedMeasure A ν := by rw [hrep]

/-- Remark 4 (automatrix case): if $M \in \mathrm{GL}_+(2, \mathbb{C})$ is an automatrix, then
$\mathrm{supp}(\lambda^M) = M^{-1}.[\lambda]$. -/
theorem support_transformedMeasure_of_isAutomatrix {M : EndomatrixSubmonoid}
    (hauto : IsAutomatrix M.1) (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν] :
    (transformedMeasure M ν).support =
      (fun s : OnePoint ℝ ↦ (realMoebiusHomeomorph
        (isAutomatrix_iff_exists_scalar_glPlusReal.mp hauto).choose_spec.choose⁻¹) s) ''
        ν.support := by
  let hspec := isAutomatrix_iff_exists_scalar_glPlusReal.mp hauto
  let c := hspec.choose
  let A := hspec.choose_spec.choose
  have hA : A ∈ GLPlusReal := hspec.choose_spec.choose_spec.1
  have hM : M.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) c * glRealToComplex A :=
    hspec.choose_spec.choose_spec.2
  rw [transformedMeasure_eq_realMoebiusTransformedMeasure hA hM ν,
    realMoebiusTransformedMeasure_def]
  let e : OnePoint ℝ ≃ₜ OnePoint ℝ := realMoebiusHomeomorph A⁻¹
  set μ₀ := ν.map e
  have hsupp_wd : (μ₀.withDensity (fun t ↦ ENNReal.ofReal (realMoebiusWeight A t))).support =
      μ₀.support := by
    ext t
    rw [← not_iff_not, Measure.notMem_support_iff_exists, Measure.notMem_support_iff_exists]
    refine ⟨fun ⟨U, hU_nhds, hwd0⟩ ↦ ?_, fun ⟨U, hU_nhds, hμU⟩ ↦ ⟨U, hU_nhds, ?_⟩⟩
    · have hae := (withDensity_apply_eq_zero'
        ((continuous_realMoebiusWeight A).measurable.ennreal_ofReal).aemeasurable).mp hwd0
      obtain ⟨V, hVU, hV, htV⟩ := mem_nhds_iff.mp hU_nhds
      refine ⟨V, hV.mem_nhds htV, ?_⟩
      refine measure_mono_null ?_ hae
      intro x hxV
      exact ⟨(ENNReal.ofReal_pos.mpr (realMoebiusWeight_pos hA x)).ne', hVU hxV⟩
    · rw [withDensity_apply_eq_zero'
        ((continuous_realMoebiusWeight A).measurable.ennreal_ofReal).aemeasurable]
      exact measure_mono_null inter_subset_right hμU
  rw [hsupp_wd]
  ext t
  rw [← not_iff_not, Measure.notMem_support_iff_exists]
  refine ⟨fun ⟨U, hU_nhds, hmap0⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨V, hVU, hV, htV⟩ := mem_nhds_iff.mp hU_nhds
    have hV_map0 : μ₀ V = 0 := measure_mono_null hVU hmap0
    rw [Measure.map_apply e.continuous.measurable hV.measurableSet] at hV_map0
    rintro ⟨s, hs, rfl⟩
    exact (Measure.notMem_support_iff_exists.mpr
      ⟨e ⁻¹' V, (hV.preimage e.continuous).mem_nhds htV, hV_map0⟩) hs
  · have hsymm_not : e.symm t ∉ ν.support := fun hs ↦ hnot ⟨e.symm t, hs, e.apply_symm_apply t⟩
    obtain ⟨V, hV_nhds, hV0⟩ := Measure.notMem_support_iff_exists.mp hsymm_not
    obtain ⟨W, hWV, hW, htW⟩ := mem_nhds_iff.mp hV_nhds
    have hW0 : ν W = 0 := measure_mono_null hWV hV0
    refine ⟨e.symm ⁻¹' W, (hW.preimage e.symm.continuous).mem_nhds htW, ?_⟩
    rw [Measure.map_apply e.continuous.measurable (hW.preimage e.symm.continuous).measurableSet]
    have hpre : e ⁻¹' (e.symm ⁻¹' W) = W := by ext x; simp
    rwa [hpre]

private lemma support_moebiusMeasure_eq_univ_of_not_isAutomatrix (N : EndomatrixSubmonoid)
    (hnotAuto : ¬ IsAutomatrix N.1) :
    (moebiusMeasure N).support = Set.univ := by
  ext t
  simp only [mem_univ, iff_true]
  by_contra hnot
  obtain ⟨U_nhds, hU_nhds, h0_nhds⟩ := Measure.notMem_support_iff_exists.mp hnot
  obtain ⟨U, hUU, hU, htU⟩ := mem_nhds_iff.mp hU_nhds
  have h0 : moebiusMeasure N U = 0 := measure_mono_null hUU h0_nhds
  have hneU : U.Nonempty := ⟨t, htU⟩
  have hdense : DenseRange ((↑) : ℝ → OnePoint ℝ) := OnePoint.denseRange_coe
  have hU_real : ((((↑) : ℝ → OnePoint ℝ) ⁻¹' U)).Nonempty := by
    rcases hdense.inter_open_nonempty U hU hneU with ⟨_, hyU, x, rfl⟩
    exact ⟨x, hyU⟩
  have hU_real_open : IsOpen (((↑) : ℝ → OnePoint ℝ) ⁻¹' U) :=
    OnePoint.continuous_coe.isOpen_preimage U hU
  have hvol_pos : 0 < volume (((↑) : ℝ → OnePoint ℝ) ⁻¹' U) :=
    hU_real_open.measure_pos volume hU_real
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hbdd : Bornology.IsBounded (moebiusMap N.1 '' upperHalfPlaneSet)
  · rw [moebiusMeasure_eq_withDensity_of_isBounded hbdd,
      Measure.map_apply OnePoint.continuous_coe.measurable hU.measurableSet,
      withDensity_apply _ hU_real_open.measurableSet] at h0
    have hN : IsEndomatrix N.1 := mem_endomatrixSubmonoid_iff.mp N.2
    have hex_bad : ∃ x₀ : ℝ, ∀ x : ℝ, x ≠ x₀ → 0 < (moebiusMap N.1 (x : ℂ)).im := by
      have him_nonneg : ∀ x : ℝ, 0 ≤ (moebiusMap N.1 (x : ℂ)).im := by
        intro x
        have hden : N.1 1 0 * (x : ℂ) + N.1 1 1 ≠ 0 := by
          intro hden0
          exact (isBounded_image_moebiusMap_iff_forall_ne_infty N).mp hbdd (x : OnePoint ℝ) (by
            rw [coeOnePointReal_coe]; exact OnePoint.smul_some_eq_infty_iff.mpr hden0)
        have hcont : ContinuousAt (fun z : ℂ ↦ (moebiusMap N.1 z).im) (x : ℂ) := by
          rw [funext (moebiusMap_def N.1)]
          exact Complex.continuous_im.continuousAt.comp
            (((continuous_const.mul continuous_id').add continuous_const).continuousAt.div
              ((continuous_const.mul continuous_id').add continuous_const).continuousAt hden)
        have hseq : Tendsto (fun n : ℕ ↦ (x : ℂ) + (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * I)
            atTop (𝓝 (x : ℂ)) := by
          have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).mul tendsto_const_nhds)
        exact ge_of_tendsto' (hcont.tendsto.comp hseq) fun n ↦ by
          have hn_uhp : (x : ℂ) + (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * I ∈ upperHalfPlaneSet := by
            change 0 < (x : ℂ).im + ((((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) * I).im
            simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
              mul_one, mul_zero, add_zero, zero_add]
            exact inv_pos.mpr (by positivity)
          exact (isEndofunction_iff.mp hN.isEndofunction_moebiusMap).2 _ hn_uhp |>.le
      have hmem_bc : ∀ x : ℝ, (moebiusMap N.1 (x : ℂ) : OnePoint ℂ) ∈
          boundaryCircline N.1 := by
        intro x
        have hden : N.1 1 0 * (x : ℂ) + N.1 1 1 ≠ 0 := by
          intro hden0
          exact (isBounded_image_moebiusMap_iff_forall_ne_infty N).mp hbdd (x : OnePoint ℝ) (by
            rw [coeOnePointReal_coe]; exact OnePoint.smul_some_eq_infty_iff.mpr hden0)
        rw [boundaryCircline_def]
        exact ⟨coeOnePointReal (x : OnePoint ℝ), ⟨(x : OnePoint ℝ), rfl⟩, by
          rw [coeOnePointReal_coe]; exact smul_coe_eq_moebiusMap hden⟩
      have hmem_real : ∀ x : ℝ, (moebiusMap N.1 (x : ℂ)).im = 0 →
          (moebiusMap N.1 (x : ℂ) : OnePoint ℂ) ∈ Set.range coeOnePointReal := by
        intro x him0
        have hre : ((moebiusMap N.1 (x : ℂ)).re : ℂ) = moebiusMap N.1 (x : ℂ) :=
          Complex.ext rfl (by simp [him0])
        exact ⟨((moebiusMap N.1 (x : ℂ)).re : OnePoint ℝ), by rw [coeOnePointReal_coe, hre]⟩
      by_cases h1 : contactDegree N.1 = 1
      · obtain ⟨p, _, hp_uniq⟩ := (contactDegree_eq_one_iff hN hnotAuto).mp h1
        by_cases hex : ∃ x₀ : ℝ, (moebiusMap N.1 (x₀ : ℂ)).im = 0
        · rcases hex with ⟨x₀, hx₀_im⟩
          refine ⟨x₀, fun x hx0 ↦ lt_of_le_of_ne (him_nonneg x) fun him0 ↦ ?_⟩
          have hden_x : N.1 1 0 * (x : ℂ) + N.1 1 1 ≠ 0 := fun hden0 ↦
            (isBounded_image_moebiusMap_iff_forall_ne_infty N).mp hbdd (x : OnePoint ℝ) (by
              rw [coeOnePointReal_coe]; exact OnePoint.smul_some_eq_infty_iff.mpr hden0)
          have hden_x₀ : N.1 1 0 * (x₀ : ℂ) + N.1 1 1 ≠ 0 := fun hden0 ↦
            (isBounded_image_moebiusMap_iff_forall_ne_infty N).mp hbdd (x₀ : OnePoint ℝ) (by
              rw [coeOnePointReal_coe]; exact OnePoint.smul_some_eq_infty_iff.mpr hden0)
          have hp_eq : N.1 • ((x : ℂ) : OnePoint ℂ) = N.1 • ((x₀ : ℂ) : OnePoint ℂ) := by
            rw [smul_coe_eq_moebiusMap hden_x, smul_coe_eq_moebiusMap hden_x₀,
              hp_uniq _ ⟨hmem_bc x, hmem_real x him0.symm⟩,
              hp_uniq _ ⟨hmem_bc x₀, hmem_real x₀ hx₀_im⟩]
          have hcoe_eq : ((x : ℂ) : OnePoint ℂ) = ((x₀ : ℂ) : OnePoint ℂ) := by
            simpa [inv_smul_smul] using congrArg (N.1⁻¹ • ·) hp_eq
          exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective hcoe_eq))
        · push Not at hex
          exact ⟨0, fun x _ ↦ lt_of_le_of_ne (him_nonneg x) (Ne.symm (hex x))⟩
      · have hdisj : Disjoint (boundaryCircline N.1) (Set.range coeOnePointReal) := by
          rw [← contactDegree_lt_one_iff_disjoint hN hnotAuto]
          exact ⟨(contactDegree_pos_and_le_one hN hnotAuto).1,
            lt_of_le_of_ne (contactDegree_pos_and_le_one hN hnotAuto).2 h1⟩
        exact ⟨0, fun x _ ↦ lt_of_le_of_ne (him_nonneg x) fun him0 ↦
          Set.disjoint_left.mp hdisj (hmem_bc x) (hmem_real x him0.symm)⟩
    obtain ⟨x₀, him_pos⟩ := hex_bad
    let V_open : Set ℝ := (((↑) : ℝ → OnePoint ℝ) ⁻¹' U) \ {x₀}
    have hV_open : IsOpen V_open := hU_real_open.sdiff isClosed_singleton
    have hV_ne : V_open.Nonempty := by
      rcases hU_real with ⟨y, hyU⟩
      by_cases hyx : y = x₀
      · obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hU_real_open y hyU
        refine ⟨y + r / 2, hr_sub ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr0)]
          exact half_lt_self hr0
        · simp only [mem_singleton_iff]; linarith
      · exact ⟨y, hyU, hyx⟩
    have hV_vol : 0 < volume V_open := hV_open.measure_pos volume hV_ne
    have hV_zero : ∫⁻ x in V_open,
        ENNReal.ofReal ((moebiusMap N.1 (x : ℂ)).im / (Real.pi * (1 + x ^ 2))) = 0 :=
      le_antisymm (h0 ▸ lintegral_mono_set sdiff_subset) bot_le
    have hcont_den : Continuous fun x : ℝ ↦
        (moebiusMap N.1 (x : ℂ)).im / (Real.pi * (1 + x ^ 2)) := by
      have hmoeb : Continuous fun x : ℝ ↦ moebiusMap N.1 (x : ℂ) := by
        rw [funext (moebiusMap_def N.1)]
        refine Continuous.div
          ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)
          ((continuous_const.mul Complex.continuous_ofReal).add continuous_const) fun x hden0 ↦ ?_
        exact (isBounded_image_moebiusMap_iff_forall_ne_infty N).mp hbdd (x : OnePoint ℝ) (by
          rw [coeOnePointReal_coe]; exact OnePoint.smul_some_eq_infty_iff.mpr hden0)
      exact (Complex.continuous_im.comp hmoeb).div
        (continuous_const.mul (continuous_const.add (continuous_id'.pow 2))) fun x ↦
          mul_ne_zero Real.pi_ne_zero (by positivity)
    have hae := (setLIntegral_eq_zero_iff' hV_open.measurableSet
      (ENNReal.continuous_ofReal.measurable.comp hcont_den.measurable).aemeasurable).mp hV_zero
    have hnull : volume V_open = 0 := by
      refine measure_mono_null ?_ hae
      intro x hxV h_imp
      exact absurd (h_imp hxV)
        (ENNReal.ofReal_pos.mpr
          (div_pos (him_pos x hxV.2) (mul_pos hpi (by positivity)))).ne'
    exact hV_vol.ne' hnull
  · obtain ⟨a, b, u, ha, hb, _, _, hdecomp⟩ :=
      (unbounded_moebiusEndofunction_iff N).2.2.mp
        ((unbounded_moebiusEndofunction_iff N).2.1.mp hbdd)
    have hb_pos : 0 < b.im := by
      refine lt_of_le_of_ne hb fun hb0 ↦ hnotAuto ?_
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have haff : IsAutofunction (fun w : ℂ ↦ (a : ℂ) * w + b) := by
        refine (isAutofunction_def _).mpr ⟨?_, ?_⟩
        · refine (isEndofunction_def _).mpr
            ⟨(differentiableOn_id.const_mul (a : ℂ)).add_const b, fun w hw ↦ ?_⟩
          have hwim : 0 < w.im := hw
          change 0 < ((a : ℂ) * w + b).im
          simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, ← hb0]
          exact mul_pos ha hwim
        · refine Set.InvOn.bijOn (f' := fun w : ℂ ↦ (w - b) / (a : ℂ))
            ⟨fun w _ ↦ by field_simp [ha_ne]; ring,
              fun w _ ↦ by field_simp [ha_ne]; ring⟩
            (fun w hw ↦ by
              have hwim : 0 < w.im := hw
              change 0 < ((a : ℂ) * w + b).im
              simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, ← hb0]
              exact mul_pos ha hwim)
            (fun w hw ↦ by
              have hwim : 0 < w.im := hw
              change 0 < ((w - b) / (a : ℂ)).im
              rw [Complex.div_ofReal_im, sub_im, ← hb0, sub_zero]
              exact div_pos hwim ha)
      have hatom := isAutofunction_atomicKernel u
      have hcomp_auto : IsAutofunction (fun z : ℂ ↦ (a : ℂ) * atomicKernel u z + b) := by
        refine (isAutofunction_def _).mpr ⟨?_, ?_⟩
        · refine (isEndofunction_def _).mpr
            ⟨((isEndofunction_def _).mp (isEndofunction_atomicKernel u)).1.const_mul (a : ℂ)
              |>.add_const b,
            fun z hz ↦ ?_⟩
          change 0 < ((a : ℂ) * atomicKernel u z + b).im
          simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, ← hb0]
          exact mul_pos ha (atomicKernel_im_pos u hz)
        · exact ((isAutofunction_def _).mp haff).2.comp ((isAutofunction_def _).mp hatom).2
      have hN : IsEndomatrix N.1 := mem_endomatrixSubmonoid_iff.mp N.2
      rw [isAutomatrix_iff_isEndomatrix_and_bijOn]
      exact ⟨hN, ((isAutofunction_def _).mp hcomp_auto).2.congr fun z hz ↦ (hdecomp z hz).symm⟩
    have hmeas_eq : moebiusMeasure N =
        ENNReal.ofReal a • Measure.dirac u + representingMeasure (fun _ : ℂ ↦ b) := by
      have : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac u) := ⟨by simp⟩
      have : IsFiniteMeasure
          (ENNReal.ofReal a • Measure.dirac u + representingMeasure (fun _ : ℂ ↦ b)) :=
        ⟨by simp [ENNReal.add_lt_top, measure_lt_top]⟩
      rw [moebiusMeasure_def]
      refine eq_representingMeasure_of_eq (φ := moebiusMap N.1)
        (α := (moebiusMap N.1 I).re)
        (ν := ENNReal.ofReal a • Measure.dirac u + representingMeasure (fun _ : ℂ ↦ b))
        fun z hz ↦ ?_
      rw [hdecomp z hz, nevanlinnaIntegral_def, integral_add_measure, integral_smul_measure,
        integral_dirac]
      · have hconst := representingMeasure_spec (differentiableOn_const b)
          (fun _ _ ↦ hb) hz
        rw [nevanlinnaIntegral_def] at hconst
        have hker : ∫ s : OnePoint ℝ, atomicKernel s z ∂(representingMeasure (fun _ : ℂ ↦ b)) =
            b - (b.re : ℂ) := by linear_combination -hconst
        have hreI : ((moebiusMap N.1 I).re : ℂ) = (b.re : ℂ) := by
          have hI_uhp : I ∈ upperHalfPlaneSet := by change 0 < I.im; simp
          rw [hdecomp I hI_uhp, atomicKernel_I]
          simp [add_re, mul_re, ofReal_re, ofReal_im]
        rw [hker, hreI]; simp only [ENNReal.toReal_ofReal ha.le, Complex.real_smul]; ring
      · exact (continuous_atomicKernel_left (ne_of_gt hz)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (continuous_atomicKernel_left (ne_of_gt hz)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp only [hmeas_eq, add_apply, representingMeasure_const hb,
      Measure.map_apply OnePoint.continuous_coe.measurable hU.measurableSet,
      smul_apply, smul_eq_mul] at h0
    rw [withDensity_apply _ hU_real_open.measurableSet] at h0
    have hright : ∫⁻ x in ((↑) : ℝ → OnePoint ℝ) ⁻¹' U, ENNReal.ofReal (1 + x ^ 2)⁻¹ = 0 :=
      (mul_eq_zero.mp (le_antisymm (le_add_self.trans h0.le) bot_le)).resolve_left
        (ENNReal.ofReal_pos.mpr (div_pos hb_pos hpi)).ne'
    have hcont_b : Continuous fun x : ℝ ↦ (1 + x ^ 2)⁻¹ :=
      (continuous_const.add (continuous_id'.pow 2)).inv₀ fun x ↦ by
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x; dsimp only [Pi.add_apply, Pi.pow_apply]; linarith
    have hae := (setLIntegral_eq_zero_iff' hU_real_open.measurableSet
      (ENNReal.continuous_ofReal.measurable.comp hcont_b.measurable).aemeasurable).mp hright
    have hnull : volume (((↑) : ℝ → OnePoint ℝ) ⁻¹' U) = 0 := by
      refine measure_mono_null (fun x hxU ↦ ?_) hae
      intro h_imp
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      exact absurd (h_imp hxU) (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by linarith))).ne'
    exact hvol_pos.ne' hnull

/-- Remark 4 (non-automatrix case): if $M \in \mathrm{GL}_+(2, \mathbb{C})$ is not an automatrix
and $\lambda \neq 0$, then $\mathrm{supp}(\lambda^M) = \overline{\mathbb{R}}$. -/
theorem support_transformedMeasure_of_not_isAutomatrix {M : EndomatrixSubmonoid}
    (hnotAuto : ¬ IsAutomatrix M.1) {ν : Measure (OnePoint ℝ)} [IsFiniteMeasure ν]
    (hν : ν ≠ 0) :
    (transformedMeasure M ν).support = Set.univ := by
  ext t
  simp only [mem_univ, iff_true]
  by_contra hnot
  obtain ⟨U_nhds, hU_nhds, hU0_nhds⟩ := Measure.notMem_support_iff_exists.mp hnot
  obtain ⟨U, hUU, hU, htU⟩ := mem_nhds_iff.mp hU_nhds
  have hU0_eq : transformedMeasure M ν U = 0 := measure_mono_null hUU hU0_nhds
  obtain ⟨g, hg0, hg1, hg_range⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    isClosed_singleton (Set.disjoint_singleton_right.mpr (by simpa using htU))
  have hnotAuto_s : ∀ s : OnePoint ℝ, ¬ IsAutomatrix (leftTranslateEndomatrix M s).1 := by
    intro s hsAuto
    induction s using OnePoint.rec with
    | infty => exact hnotAuto (by simpa using hsAuto)
    | coe x =>
      rw [leftTranslateEndomatrix_coe, Submonoid.coe_mul] at hsAuto
      exact hnotAuto (by simpa [mul_assoc] using (isAutomatrix_atomicSLMatrix x).inv.mul hsAuto)
  have hpos_s : ∀ s : OnePoint ℝ, 0 < markovOperatorReal M g s := by
    intro s
    rw [markovOperatorReal_apply]
    have ht_supp : t ∈ (moebiusMeasure (leftTranslateEndomatrix M s)).support := by
      rw [support_moebiusMeasure_eq_univ_of_not_isAutomatrix
        (leftTranslateEndomatrix M s) (hnotAuto_s s)]; exact mem_univ t
    have hsupp_nhds : Function.support g ∈ 𝓝 t :=
      (isOpen_ne_fun g.continuous continuous_const).mem_nhds
        (Function.mem_support.mpr (by rw [hg1 (mem_singleton t)]; norm_num))
    refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ (hg_range x).1)
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
    by_contra hnot_pos
    rw [not_lt, nonpos_iff_eq_zero] at hnot_pos
    exact absurd (Measure.notMem_support_iff_exists.mpr ⟨Function.support g, hsupp_nhds, hnot_pos⟩)
      (not_not.mpr ht_supp)
  obtain ⟨s₀, _, hs₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (markovOperatorReal M g).continuous.continuousOn
  have hν_pos : 0 < ν.real univ := lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hν
    (Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top ν univ)).mp h0.symm))
  have hint_pos : 0 < ∫ x : OnePoint ℝ, g x ∂(transformedMeasure M ν) := by
    rw [integral_transformedMeasure_real M ν g]
    have hle : markovOperatorReal M g s₀ * ν.real univ ≤
        ∫ s : OnePoint ℝ, markovOperatorReal M g s ∂ν := by
      calc markovOperatorReal M g s₀ * ν.real univ =
            ∫ _ : OnePoint ℝ, markovOperatorReal M g s₀ ∂ν := by simp [Measure.real, mul_comm]
        _ ≤ ∫ s : OnePoint ℝ, markovOperatorReal M g s ∂ν :=
            integral_mono (integrable_const _)
              ((markovOperatorReal M g).continuous.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) fun s ↦ hs₀ (mem_univ s)
    exact lt_of_lt_of_le (mul_pos (hpos_s s₀) hν_pos) hle
  have hle_U : ∫ x : OnePoint ℝ, g x ∂(transformedMeasure M ν) ≤
      (transformedMeasure M ν).real U := by
    calc ∫ x : OnePoint ℝ, g x ∂(transformedMeasure M ν)
        ≤ ∫ x : OnePoint ℝ, U.indicator (fun _ ↦ (1 : ℝ)) x ∂(transformedMeasure M ν) :=
          integral_mono (g.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
            ((integrable_const (1 : ℝ)).indicator hU.measurableSet)
            fun x ↦ by
              by_cases hxU : x ∈ U
              · simp [hxU, (hg_range x).2]
              · simp [hxU, hg0 hxU]
      _ = (transformedMeasure M ν).real U := by simp [integral_indicator hU.measurableSet]
  have hU_real0 : (transformedMeasure M ν).real U = 0 := by simp [Measure.real, hU0_eq]
  linarith

end Papers.arxiv_2504_07617
end
end
