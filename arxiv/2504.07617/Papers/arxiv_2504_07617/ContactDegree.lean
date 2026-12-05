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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2504_07617.MoebiusGeometry
public import Papers.arxiv_2504_07617.Stoltz

/-!
# Boundary Circlines, Contact Degree, and Unbounded Möbius Endofunctions

This module formalizes under standard Lean axioms the unbounded-versus-bounded dichotomy for
Möbius endofunctions of $\mathbb{C}_+$, the circline geometry of the transformed boundary
$M.\overline{\mathbb{R}} \subset \overline{\mathbb{C}}$, the contact degree invariant
$\kappa(M) \in (0, 1]$ on non-automatrix endomatrices, and its closed determinant-Hermitian
formula and bi-invariance.

## Main declarations

* `Papers.«arxiv-2504.07617».isBounded_image_moebiusMap_iff`,
  `Papers.«arxiv-2504.07617».moebiusMeasure_hasAtom_tfae`,
  `Papers.«arxiv-2504.07617».unbounded_moebiusEndofunction_iff`: characterization of boundedness of
  $\phi_M(\mathbb{C}_+)$ and four-way equivalence between atomic point masses of $\mu_M$,
  unboundedness of $\phi_M(\mathbb{C}_+)$, half-plane images $\mathbb{C}_+ + i r$ ($r \ge 0$), and
  atomic decompositions $a \phi_s + b$ with unique pole $s \in \overline{\mathbb{R}}$.
* `Papers.«arxiv-2504.07617».boundaryCircline`,
  `Papers.«arxiv-2504.07617».boundaryCircline_dichotomy`,
  `Papers.«arxiv-2504.07617».contactDegree`,
  `Papers.«arxiv-2504.07617».contactDegree_eq_norm_det_div`: geometric boundary circline
  $M.\overline{\mathbb{R}}$, circle-versus-parallel-line dichotomy for non-automatrix endomatrices,
  geometric definition of $\kappa(M)$, closed formula
  $\kappa(M) = |\det M| / \mathrm{Re}(a \overline{d} - b \overline{c})$, range $(0, 1]$, and
  boundary tangency characterizations.

## Source correspondence

* Section 2 (lines 565–592): boundary circline $M.\overline{\mathbb{R}}$, contact degree
  $\kappa(M)$, and bi-invariance under $\mathrm{GL}_+(2, \mathbb{R})$.
* Section 2 (lines 646–697, 711): Lemma 2.3 characterizing unbounded Möbius endofunctions and
  atomic representing measures.
-/

public section

noncomputable section

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

/-! ### Unbounded Möbius endofunctions and atomic point masses -/

private def mkGL2 {R : Type*} [Field R] (a b c d : R) (h : a * d - b * c ≠ 0) : GL (Fin 2) R :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![a, b], ![c, d]])
    (by rwa [Matrix.det_fin_two_of])

@[simp] private lemma mkGL2_val {R : Type*} [Field R] (a b c d : R) (h : a * d - b * c ≠ 0) :
    (mkGL2 a b c d h : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![a, b], ![c, d]] := rfl

/-- Injectivity of `coeOnePointReal` on $\overline{\mathbb{R}} \hookrightarrow
\overline{\mathbb{C}}$. -/
theorem coeOnePointReal_injective : Function.Injective coeOnePointReal :=
  isClosedEmbedding_coeOnePointReal.injective

/-- If $M \in \mathrm{GL}(2, \mathbb{C})$ maps $s \in \overline{\mathbb{R}}$ to $\infty$, then $s$
is the unique point of $\overline{\mathbb{R}}$ mapped to $\infty$ by $M$. -/
theorem smul_coeOnePointReal_eq_infty_iff_eq {M : GL (Fin 2) ℂ} {s : OnePoint ℝ}
    (hs : M • coeOnePointReal s = ∞) (t : OnePoint ℝ) :
    M • coeOnePointReal t = ∞ ↔ t = s := by
  rw [← hs, MulAction.injective M |>.eq_iff, coeOnePointReal_injective.eq_iff]

private lemma moebiusMap_eq_affine_of_apply_one_zero_eq_zero {M : GL (Fin 2) ℂ}
    (hc : M 1 0 = 0) (z : ℂ) :
    moebiusMap M z = (M 0 0 / M 1 1) * z + M 0 1 / M 1 1 := by
  rw [moebiusMap_def, hc, zero_mul, zero_add, add_div, div_mul_eq_mul_div]

private lemma moebiusMap_eq_add_div_of_ne_zero {M : GL (Fin 2) ℂ} (hc : M 1 0 ≠ 0) {z : ℂ}
    (hden : M 1 0 * z + M 1 1 ≠ 0) :
    moebiusMap M z =
      -(M : Matrix (Fin 2) (Fin 2) ℂ).det / M 1 0 ^ 2 / (z + M 1 1 / M 1 0) +
        M 0 0 / M 1 0 := by
  have hzq : z + M 1 1 / M 1 0 ≠ 0 := fun h0 ↦ hden <| by
    have := congrArg (M 1 0 * ·) h0
    rw [mul_add, mul_div_cancel₀ _ hc, mul_zero] at this; exact this
  have hden' : z * M 1 0 + M 1 1 ≠ 0 := by rwa [mul_comm]
  rw [moebiusMap_def, Matrix.det_fin_two]
  field_simp [hc, hden', hzq]; ring

private lemma div_im_eq_mul_conj_im_div_normSq (d c : ℂ) :
    (d / c).im = (d * conj c).im / Complex.normSq c := by
  by_cases hc : c = 0
  · simp [hc]
  · have h : d / c = ((Complex.normSq c)⁻¹ : ℝ) • (d * conj c) := by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.real_smul]
      push_cast; ring
    rw [h, Complex.smul_im, smul_eq_mul, div_eq_inv_mul]

private lemma im_div_pos_iff_im_mul_conj_pos {c d : ℂ} :
    (c ≠ 0 ∧ 0 < (d / c).im) ↔ 0 < (d * conj c).im := by
  by_cases hc : c = 0
  · simp [hc]
  · have hnsq : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
    simp [hc, div_im_eq_mul_conj_im_div_normSq, div_pos_iff_of_pos_right hnsq]

private lemma isEndofunction_shift_of_isEndomatrix {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M)
    (hc : M 1 0 ≠ 0) :
    IsEndofunction (fun z : ℂ ↦
      -(M : Matrix (Fin 2) (Fin 2) ℂ).det / M 1 0 ^ 2 / (z + M 1 1 / M 1 0) +
        M 0 0 / M 1 0) := by
  obtain ⟨hdiff, hmaps⟩ := isEndofunction_def _ |>.mp hM.isEndofunction_moebiusMap
  have hcongr : ∀ z ∈ upperHalfPlaneSet,
      -(M : Matrix (Fin 2) (Fin 2) ℂ).det / M 1 0 ^ 2 / (z + M 1 1 / M 1 0) + M 0 0 / M 1 0 =
        moebiusMap M z := fun z hz ↦
    (moebiusMap_eq_add_div_of_ne_zero hc (isEndomatrix_iff.mp hM z hz).1).symm
  exact isEndofunction_def _ |>.mpr
    ⟨hdiff.congr hcongr, fun z hz ↦ by dsimp only; rw [hcongr z hz]; exact hmaps hz⟩

/-- Nonnegativity of $\\mathrm{Im}(M_{11}\\overline{M_{10}})$ for any endomatrix $M$. -/
theorem im_mul_conj_nonneg_of_isEndomatrix {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M) :
    0 ≤ (M 1 1 * conj (M 1 0)).im := by
  by_cases hc : M 1 0 = 0
  · simp [hc]
  · have hk : -(M : Matrix (Fin 2) (Fin 2) ℂ).det / M 1 0 ^ 2 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr M.det_ne_zero) (pow_ne_zero 2 hc)
    obtain ⟨_, hq, _⟩ := (isEndofunction_div_add_const_iff hk).mp
      (isEndofunction_shift_of_isEndomatrix hM hc)
    have hnsq : 0 < Complex.normSq (M 1 0) := Complex.normSq_pos.mpr hc
    have heq : (M 1 1 * conj (M 1 0)).im = Complex.normSq (M 1 0) * (M 1 1 / M 1 0).im := by
      rw [div_im_eq_mul_conj_im_div_normSq, mul_div_cancel₀ _ hnsq.ne']
    rw [heq]; exact mul_nonneg hnsq.le hq

private lemma image_affine_upperHalfPlaneSet {a : ℝ} (ha : 0 < a) (b : ℂ) :
    (fun z : ℂ ↦ (a : ℂ) * z + b) '' upperHalfPlaneSet = {w : ℂ | b.im < w.im} := by
  ext w; simp only [mem_image, upperHalfPlaneSet, mem_ofPred_eq]
  refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun hw ↦ ?_⟩
  · subst hzw
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    linarith [mul_pos ha hz]
  · refine ⟨(w - b) / (a : ℂ), ?_, by field_simp [ofReal_ne_zero.mpr ha.ne']; ring⟩
    rw [div_eq_mul_inv, ← ofReal_inv, mul_comm, ← Complex.real_smul, Complex.smul_im,
      smul_eq_mul, sub_im]
    exact mul_pos (inv_pos.mpr ha) (sub_pos.mpr hw)

private lemma not_isBounded_halfPlane (r : ℝ) :
    ¬ Bornology.IsBounded {w : ℂ | r < w.im} := by
  intro hbd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbd
  let y : ℝ := max C 0 + |r| + 1
  have hy_pos : 0 < y := by positivity
  have hy_mem : I * (y : ℂ) ∈ {w : ℂ | r < w.im} := by
    simp only [mem_ofPred_eq, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
    linarith [le_abs_self r, le_max_right C 0]
  have hle := hC (I * (y : ℂ)) hy_mem
  rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hy_pos.le] at hle
  linarith [le_max_left C 0, abs_nonneg r]

/-- Image disk formula for an endomatrix $M$ with $\\mathrm{Im}(M_{11}\\overline{M_{10}}) > 0$.
-/
theorem image_moebiusMap_eq_ball_of_im_pos {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M)
    (him : 0 < (M 1 1 * conj (M 1 0)).im) :
    let den : ℝ := 2 * (M 1 1 * conj (M 1 0)).im
    let c : ℂ := I * (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)) / (den : ℂ)
    let r : ℝ := ‖(M : Matrix (Fin 2) (Fin 2) ℂ).det‖ / den
    c ∈ upperHalfPlaneSet ∧ 0 < r ∧ r ≤ c.im ∧
      c.im = (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)).re / den ∧
      moebiusMap M '' upperHalfPlaneSet = Metric.ball c r := by
  intro den c r
  obtain ⟨hc0, hq_pos⟩ := im_div_pos_iff_im_mul_conj_pos.mpr him
  set k : ℂ := -(M : Matrix (Fin 2) (Fin 2) ℂ).det / M 1 0 ^ 2
  set p : ℂ := M 0 0 / M 1 0
  set q : ℂ := M 1 1 / M 1 0
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr M.det_ne_zero) (pow_ne_zero 2 hc0)
  have hnsq_pos : 0 < Complex.normSq (M 1 0) := Complex.normSq_pos.mpr hc0
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hdenC_ne : (den : ℂ) ≠ 0 := ofReal_ne_zero.mpr hden_pos.ne'
  have hq_im_eq : q.im = (M 1 1 * conj (M 1 0)).im / Complex.normSq (M 1 0) :=
    div_im_eq_mul_conj_im_div_normSq (M 1 1) (M 1 0)
  have hr_eq : ‖k‖ / (2 * q.im) = r := by
    dsimp only [k, r, den]
    rw [norm_div, norm_neg, norm_pow, ← Complex.normSq_eq_norm_sq, hq_im_eq]
    field_simp [hnsq_pos.ne', him.ne']
  have h2im_sub : (den : ℂ) = -I * (M 1 1 * conj (M 1 0) - M 1 0 * conj (M 1 1)) := by
    have hsub : M 1 1 * conj (M 1 0) - M 1 0 * conj (M 1 1) =
        2 * I * ((M 1 1 * conj (M 1 0)).im : ℂ) := by
      have := Complex.sub_conj (M 1 1 * conj (M 1 0))
      rw [map_mul, conj_conj, mul_comm (conj (M 1 1)) (M 1 0)] at this
      rw [this]; push_cast; ring
    dsimp only [den]; rw [hsub]; push_cast
    ring_nf; simp only [I_sq]; ring
  have hc_eq : -I * k / (2 * (q.im : ℂ)) + p = c := by
    have h2q : (2 : ℂ) * (q.im : ℂ) = (den : ℂ) / (Complex.normSq (M 1 0) : ℂ) := by
      rw [hq_im_eq]; dsimp only [den]; push_cast; ring
    have hnsq_mul : (Complex.normSq (M 1 0) : ℂ) = M 1 0 * conj (M 1 0) :=
      (Complex.mul_conj (M 1 0)).symm
    dsimp only [c, k, p]
    rw [h2q, Matrix.det_fin_two, div_div_eq_mul_div, hnsq_mul]
    have hLHS : -I * (-(M 0 0 * M 1 1 - M 0 1 * M 1 0) / M 1 0 ^ 2) *
          (M 1 0 * conj (M 1 0)) / (den : ℂ) + M 0 0 / M 1 0 =
        (I * (M 0 0 * M 1 1 - M 0 1 * M 1 0) * conj (M 1 0) +
          M 0 0 * (den : ℂ)) / (M 1 0 * (den : ℂ)) := by
      field_simp [hc0, hdenC_ne]
    rw [hLHS, div_eq_div_iff (mul_ne_zero hc0 hdenC_ne) hdenC_ne, h2im_sub]
    ring
  have himg : moebiusMap M '' upperHalfPlaneSet = Metric.ball c r := by
    have hcongr : moebiusMap M '' upperHalfPlaneSet =
        ((fun w : ℂ ↦ w + p) ∘ fun z : ℂ ↦ k / (z + q)) '' upperHalfPlaneSet :=
      image_congr fun z hz ↦ by
        simp only [Function.comp_apply]
        exact moebiusMap_eq_add_div_of_ne_zero hc0 (isEndomatrix_iff.mp hM z hz).1
    rw [hcongr, image_comp, image_div_add_upperHalfPlaneSet hk hq_pos, ← hr_eq, ← hc_eq]
    ext w; simp [mem_ball, dist_eq_norm, sub_add_eq_sub_sub]
  have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr M.det_ne_zero) hden_pos
  have hc_mem : c ∈ upperHalfPlaneSet := by
    have hself : c ∈ Metric.ball c r := Metric.mem_ball_self hr_pos
    rw [← himg] at hself; obtain ⟨z, hz, hzc⟩ := hself
    exact hzc ▸ (isEndomatrix_iff.mp hM z hz).2
  have hc_im : c.im = (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)).re / den := by
    dsimp only [c]
    rw [div_eq_mul_inv, ← ofReal_inv, mul_comm, ← Complex.real_smul, Complex.smul_im,
      smul_eq_mul, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_eq_inv_mul]
  have hr_le : r ≤ c.im := by
    by_contra hlt; push Not at hlt
    let ε : ℝ := (r - c.im) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hε_lt : r - ε < r := by linarith
    let w : ℂ := c - ((r - ε : ℝ) : ℂ) * I
    have hw_pos : 0 ≤ r - ε := by
      change 0 < c.im at hc_mem; dsimp only [ε]; linarith
    have hw_ball : w ∈ Metric.ball c r := by
      rw [mem_ball, dist_eq_norm, show w - c = -(((r - ε : ℝ) : ℂ) * I) by simp [w],
        norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hw_pos]
      exact hε_lt
    rw [← himg] at hw_ball; obtain ⟨z, hz, hzw⟩ := hw_ball
    have hw_im : 0 < w.im := hzw ▸ (isEndomatrix_iff.mp hM z hz).2
    have : w.im = c.im - (r - ε) := by simp [w]
    dsimp only [ε] at this; linarith
  exact ⟨hc_mem, hr_pos, hr_le, hc_im, himg⟩

/-- Atomic decomposition and Hermitian determinant identity for an endomatrix $M$ with
$\\mathrm{Im}(M_{11}\\overline{M_{10}}) = 0$. -/
theorem exists_atomic_decomp_and_re_eq_norm_det_of_im_eq_zero {M : GL (Fin 2) ℂ}
    (hM : IsEndomatrix M) (him0 : (M 1 1 * conj (M 1 0)).im = 0) :
    (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)).re =
        ‖(M : Matrix (Fin 2) (Fin 2) ℂ).det‖ ∧
      ∃ (a : ℝ) (b : ℂ) (s : OnePoint ℝ), 0 < a ∧ 0 ≤ b.im ∧
        M • coeOnePointReal s = ∞ ∧
        ∀ z ∈ upperHalfPlaneSet, moebiusMap M z = (a : ℂ) * atomicKernel s z + b := by
  by_cases hc : M 1 0 = 0
  · have hdet_eq : (M : Matrix (Fin 2) (Fin 2) ℂ).det = M 0 0 * M 1 1 := by
      simp [Matrix.det_fin_two, hc]
    have h00_ne : M 0 0 ≠ 0 := left_ne_zero_of_mul (hdet_eq ▸ M.det_ne_zero)
    have h11_ne : M 1 1 ≠ 0 := right_ne_zero_of_mul (hdet_eq ▸ M.det_ne_zero)
    have hendo : IsEndofunction (fun z ↦ (M 0 0 / M 1 1) * z + M 0 1 / M 1 1) := by
      obtain ⟨hd, hm⟩ := isEndofunction_def _ |>.mp hM.isEndofunction_moebiusMap
      exact isEndofunction_def _ |>.mpr
        ⟨hd.congr fun z _ ↦ (moebiusMap_eq_affine_of_apply_one_zero_eq_zero hc z).symm,
          fun z hz ↦ by
            dsimp only
            rw [← moebiusMap_eq_affine_of_apply_one_zero_eq_zero hc z]
            exact hm hz⟩
    obtain ⟨haim, hare, hbim⟩ :=
      (isEndofunction_mul_add_const_iff (div_ne_zero h00_ne h11_ne)).mp hendo
    let α : ℝ := (M 0 0 / M 1 1).re
    have hα_eq : M 0 0 / M 1 1 = (α : ℂ) := Complex.ext rfl (by simpa using haim)
    have h00_mul : M 0 0 = (α : ℂ) * M 1 1 := by
      rw [← hα_eq, div_mul_cancel₀ _ h11_ne]
    refine ⟨?_, α, M 0 1 / M 1 1, ∞, hare, hbim, ?_, fun z _ ↦ ?_⟩
    · rw [hc, map_zero, mul_zero, sub_zero, hdet_eq, h00_mul, mul_assoc, Complex.mul_conj,
        ← Complex.ofReal_mul, ofReal_re, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hare.le, Complex.normSq_eq_norm_sq, sq]
      ring
    · rw [coeOnePointReal_infty, OnePoint.smul_infty_eq_self_iff]; exact hc
    · rw [atomicKernel_infty, ← hα_eq, moebiusMap_eq_affine_of_apply_one_zero_eq_zero hc]
  · have hq_im : (M 1 1 / M 1 0).im = 0 := by
      by_contra hne
      have hpos : 0 < (M 1 1 / M 1 0).im := by
        have hk : -(M : Matrix (Fin 2) (Fin 2) ℂ).det / M 1 0 ^ 2 ≠ 0 :=
          div_ne_zero (neg_ne_zero.mpr M.det_ne_zero) (pow_ne_zero 2 hc)
        exact lt_of_le_of_ne
          ((isEndofunction_div_add_const_iff hk).mp
            (isEndofunction_shift_of_isEndomatrix hM hc)).2.1
          (Ne.symm hne)
      exact (im_div_pos_iff_im_mul_conj_pos.mp ⟨hc, hpos⟩).ne' him0
    set k : ℂ := -(M : Matrix (Fin 2) (Fin 2) ℂ).det / M 1 0 ^ 2
    set p : ℂ := M 0 0 / M 1 0
    set q : ℂ := M 1 1 / M 1 0
    have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr M.det_ne_zero) (pow_ne_zero 2 hc)
    obtain ⟨hp_im, -, hk_le⟩ :=
      (isEndofunction_div_add_const_iff hk).mp (isEndofunction_shift_of_isEndomatrix hM hc)
    rw [hq_im, mul_zero] at hk_le
    have hk_norm_eq : ‖k‖ = -k.re := by linarith [neg_abs_le k.re, abs_re_le_norm k]
    have hk_im : k.im = 0 := by
      have hsq : ‖k‖ ^ 2 = k.re ^ 2 + k.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [sq_nonneg k.im, show ‖k‖ ^ 2 = k.re ^ 2 by rw [hk_norm_eq]; ring]
    let α₀ : ℝ := -k.re
    have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; linarith [norm_pos_iff.mpr hk]
    have hk_eq : k = -(α₀ : ℂ) := by
      apply Complex.ext <;> simp [α₀, hk_im]
    let x₀ : ℝ := -q.re
    have hq_eq : q = -(x₀ : ℂ) := by
      apply Complex.ext <;> simp [x₀, hq_im]
    have hd_eq : M 1 1 = -(x₀ : ℂ) * M 1 0 := by
      have : M 1 1 / M 1 0 = -(x₀ : ℂ) := hq_eq
      rw [← this, div_mul_cancel₀ _ hc]
    have hdet_eq : (M : Matrix (Fin 2) (Fin 2) ℂ).det = (α₀ : ℂ) * M 1 0 ^ 2 := by
      have : -(M : Matrix (Fin 2) (Fin 2) ℂ).det / M 1 0 ^ 2 = -(α₀ : ℂ) := hk_eq
      have hmul := congrArg (· * M 1 0 ^ 2) this
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc)] at hmul
      linear_combination -hmul
    have hre_det : (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)).re =
        ‖(M : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
      have hprod : M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0) =
          (α₀ : ℂ) * Complex.normSq (M 1 0) := by
        have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (α₀ : ℂ) * M 1 0 ^ 2 := by
          rwa [← Matrix.det_fin_two]
        have hnsq_mul : (Complex.normSq (M 1 0) : ℂ) = M 1 0 * conj (M 1 0) :=
          (Complex.mul_conj (M 1 0)).symm
        rw [hd_eq] at hdet2 ⊢
        rw [map_mul, map_neg, conj_ofReal, hnsq_mul]
        apply mul_left_cancel₀ hc
        linear_combination conj (M 1 0) * hdet2
      rw [hprod, ← Complex.ofReal_mul, ofReal_re, hdet_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hα₀_pos.le, norm_pow, Complex.normSq_eq_norm_sq]
    let a : ℝ := α₀ / (1 + x₀ ^ 2)
    let b : ℂ := p + ((α₀ * x₀ / (1 + x₀ ^ 2) : ℝ) : ℂ)
    have hx₀2 : 0 < 1 + x₀ ^ 2 := by positivity
    refine ⟨hre_det, a, b, (x₀ : OnePoint ℝ), div_pos hα₀_pos hx₀2, ?_, ?_, fun z hz ↦ ?_⟩
    · simp only [b, add_im, ofReal_im, add_zero]; exact hp_im
    · rw [coeOnePointReal_coe, OnePoint.smul_some_eq_infty_iff, hd_eq]; ring
    · rw [moebiusMap_eq_add_div_of_ne_zero hc (isEndomatrix_iff.mp hM z hz).1]
      change k / (z + q) + p = (a : ℂ) * atomicKernel (x₀ : OnePoint ℝ) z + b
      have hxz : (x₀ : ℂ) - z ≠ 0 := fun h0 ↦ by
        have hzim : 0 < z.im := hz
        have := congrArg Complex.im h0
        simp only [sub_im, ofReal_im, zero_sub, zero_im] at this; linarith
      have hx₀C : (1 : ℂ) + (x₀ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hx₀2.ne'
      rw [hk_eq, hq_eq, atomicKernel_coe]; dsimp only [a, b]; push_cast
      rw [show z + -(x₀ : ℂ) = -((x₀ : ℂ) - z) by ring]
      field_simp [hxz, hx₀C]; ring

/-- For $M \in \mathrm{GL}_+(2, \mathbb{C})$, the image $\phi_M(\mathbb{C}_+)$ is bounded if and
only if $M_{10} \neq 0$ and $\mathrm{Im}(M_{11} / M_{10}) > 0$. -/
theorem isBounded_image_moebiusMap_iff (M : EndomatrixSubmonoid) :
    Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet) ↔
      M.1 1 0 ≠ 0 ∧ 0 < (M.1 1 1 / M.1 1 0).im := by
  have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  rw [im_div_pos_iff_im_mul_conj_pos]
  rcases (im_mul_conj_nonneg_of_isEndomatrix hM).eq_or_lt with him0 | him_pos
  · have him0' : (M.1 1 1 * conj (M.1 1 0)).im = 0 := him0.symm
    obtain ⟨_, a, b, s, ha, hb, hs, hrep⟩ :=
      exists_atomic_decomp_and_re_eq_norm_det_of_im_eq_zero hM him0'
    have himg_half : moebiusMap M.1 '' upperHalfPlaneSet = {w : ℂ | b.im < w.im} := by
      have hcongr : moebiusMap M.1 '' upperHalfPlaneSet =
          ((fun w : ℂ ↦ (a : ℂ) * w + b) ∘ atomicKernel s) '' upperHalfPlaneSet :=
        image_congr fun z hz ↦ hrep z hz
      have hbij := (isAutofunction_def _ |>.mp (isAutofunction_atomicKernel s)).2.image_eq
      rw [hcongr, image_comp, hbij, image_affine_upperHalfPlaneSet ha b]
    refine ⟨fun hbd ↦ False.elim (not_isBounded_halfPlane b.im (himg_half ▸ hbd)),
      fun hlt ↦ by linarith⟩
  · obtain ⟨_, _, _, _, himg⟩ := image_moebiusMap_eq_ball_of_im_pos hM him_pos
    exact ⟨fun _ ↦ him_pos, fun _ ↦ himg ▸ Metric.isBounded_ball⟩

/-- Equivalence of boundedness of $\phi_M(\mathbb{C}_+)$ with positivity of
$\mathrm{Im}(M_{11}\overline{M_{10}})$ and with $M(\overline{\mathbb{R}}) \subset \mathbb{C}$.
-/
theorem isBounded_image_moebiusMap_iff_forall_ne_infty (M : EndomatrixSubmonoid) :
    Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet) ↔
      ∀ s : OnePoint ℝ, M.1 • coeOnePointReal s ≠ ∞ := by
  have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  rw [isBounded_image_moebiusMap_iff, im_div_pos_iff_im_mul_conj_pos]
  refine ⟨fun him s hs ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨hc0, hq_pos⟩ := im_div_pos_iff_im_mul_conj_pos.mpr him
    induction s using OnePoint.rec with
    | infty =>
      rw [coeOnePointReal_infty, OnePoint.smul_infty_eq_self_iff] at hs
      exact hc0 hs
    | coe x =>
      rw [coeOnePointReal_coe, OnePoint.smul_some_eq_infty_iff] at hs
      have hx : M.1 1 1 / M.1 1 0 = -(x : ℂ) := by
        rw [div_eq_iff hc0]; linear_combination hs
      have hxim : (M.1 1 1 / M.1 1 0).im = 0 := by rw [hx]; simp
      linarith
  · refine lt_of_le_of_ne (im_mul_conj_nonneg_of_isEndomatrix hM) fun h0 ↦ ?_
    obtain ⟨_, _, _, s, _, _, hs, _⟩ :=
      exists_atomic_decomp_and_re_eq_norm_det_of_im_eq_zero hM h0.symm
    exact hne s hs

/-- TFAE characterization of unbounded Möbius endofunctions and atomic representing measures. -/
theorem moebiusMeasure_hasAtom_tfae (M : EndomatrixSubmonoid) :
    List.TFAE [
      ∃ s : OnePoint ℝ, moebiusMeasure M {s} ≠ 0,
      ¬ Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet),
      ∃ r : ℝ, 0 ≤ r ∧ moebiusMap M.1 '' upperHalfPlaneSet = {w : ℂ | r < w.im},
      ∃ (a : ℝ) (b : ℂ) (s : OnePoint ℝ),
        0 < a ∧ 0 ≤ b.im ∧ M.1 • coeOnePointReal s = ∞ ∧
        ∀ z ∈ upperHalfPlaneSet, moebiusMap M.1 z = (a : ℂ) * atomicKernel s z + b
    ] := by
  have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  tfae_have 1 → 2 := fun ⟨s, hs⟩ hbd ↦
    hs (by
      rw [moebiusMeasure_def]
      exact representingMeasure_singleton_eq_zero_of_isBounded
        hM.isEndofunction_moebiusMap hbd s)
  tfae_have 2 → 4 := fun hnbd ↦ by
    have hnot : ¬ 0 < (M.1 1 1 * conj (M.1 1 0)).im := fun him ↦ hnbd <| by
      rw [isBounded_image_moebiusMap_iff]
      exact im_div_pos_iff_im_mul_conj_pos.mpr him
    have him0 : (M.1 1 1 * conj (M.1 1 0)).im = 0 :=
      le_antisymm (le_of_not_gt hnot) (im_mul_conj_nonneg_of_isEndomatrix hM)
    exact (exists_atomic_decomp_and_re_eq_norm_det_of_im_eq_zero hM him0).2
  tfae_have 4 → 3 := fun ⟨a, b, s, ha, hb, _, hrep⟩ ↦ by
    refine ⟨b.im, hb, ?_⟩
    have hcongr : moebiusMap M.1 '' upperHalfPlaneSet =
        ((fun w : ℂ ↦ (a : ℂ) * w + b) ∘ atomicKernel s) '' upperHalfPlaneSet :=
      image_congr fun z hz ↦ hrep z hz
    have hbij := (isAutofunction_def _ |>.mp (isAutofunction_atomicKernel s)).2.image_eq
    rw [hcongr, image_comp, hbij, image_affine_upperHalfPlaneSet ha b]
  tfae_have 3 → 2 := fun ⟨r, _, hr⟩ ↦ hr ▸ not_isBounded_halfPlane r
  tfae_have 4 → 1 := fun ⟨a, b, s, ha, hb, _, hrep⟩ ↦ by
    refine ⟨s, ?_⟩
    let μb := representingMeasure (fun _ : ℂ ↦ b)
    let ν : Measure (OnePoint ℝ) := ENNReal.ofReal a • Measure.dirac s + μb
    have hfin_b : IsFiniteMeasure μb := inferInstance
    have hfin_dir : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac s) :=
      ⟨by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hfin : IsFiniteMeasure ν := inferInstance
    have hconst_rep : ∀ z ∈ upperHalfPlaneSet,
        b = nevanlinnaIntegral b.re μb z := fun z hz ↦ by
      simpa using representingMeasure_spec (differentiableOn_const b) (fun _ _ ↦ hb) hz
    have hnu_rep : ∀ z ∈ upperHalfPlaneSet,
        moebiusMap M.1 z = nevanlinnaIntegral b.re ν z := fun z hz ↦ by
      rw [hrep z hz, nevanlinnaIntegral_def]
      have hcont := continuous_atomicKernel_left (ne_of_gt hz)
      have hint₁ : Integrable (fun t ↦ atomicKernel t z) (ENNReal.ofReal a • Measure.dirac s) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint₂ : Integrable (fun t ↦ atomicKernel t z) μb :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      dsimp only [ν]
      rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal ha.le, Complex.real_smul]
      have hc := hconst_rep z hz
      rw [nevanlinnaIntegral_def] at hc
      calc (a : ℂ) * atomicKernel s z + b
          = (a : ℂ) * atomicKernel s z +
              ((b.re : ℂ) + ∫ t : OnePoint ℝ, atomicKernel t z ∂μb) := by
            conv_lhs => rhs; rw [hc]
        _ = (b.re : ℂ) + ((a : ℂ) * atomicKernel s z +
              ∫ t : OnePoint ℝ, atomicKernel t z ∂μb) := by ring
    have hmeas_eq : moebiusMeasure M = ν := by
      rw [moebiusMeasure_def]; exact eq_representingMeasure_of_eq hnu_rep
    rw [hmeas_eq]
    intro h0
    have hle : (ENNReal.ofReal a • Measure.dirac s) {s} ≤ ν {s} := by simp [ν]
    rw [h0, nonpos_iff_eq_zero, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton s), Set.indicator_of_mem (mem_singleton s),
      Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at hle
    linarith
  tfae_finish

/-- Four-way equivalence for unbounded Möbius endofunctions on $\mathbb{C}_+$, including
uniqueness of the pole $s \in \overline{\mathbb{R}}$. -/
theorem unbounded_moebiusEndofunction_iff (M : EndomatrixSubmonoid) :
    ((∃ s : OnePoint ℝ, moebiusMeasure M {s} ≠ 0) ↔
      ¬ Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet)) ∧
    ((¬ Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet)) ↔
      ∃ r : ℝ, 0 ≤ r ∧ moebiusMap M.1 '' upperHalfPlaneSet = {w : ℂ | r < w.im}) ∧
    ((∃ r : ℝ, 0 ≤ r ∧ moebiusMap M.1 '' upperHalfPlaneSet = {w : ℂ | r < w.im}) ↔
      ∃ (a : ℝ) (b : ℂ) (s : OnePoint ℝ),
        0 < a ∧ 0 ≤ b.im ∧ M.1 • coeOnePointReal s = ∞ ∧
        (∀ t : OnePoint ℝ, M.1 • coeOnePointReal t = ∞ ↔ t = s) ∧
        ∀ z ∈ upperHalfPlaneSet, moebiusMap M.1 z = (a : ℂ) * atomicKernel s z + b) := by
  have htfae := moebiusMeasure_hasAtom_tfae M
  have h12 := htfae.out 1 2
  have h23 := htfae.out 2 3
  have h34 := htfae.out 3 4
  refine ⟨h12, h23, h34.trans ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, s, ha, hb, hs, hrep⟩
    exact ⟨a, b, s, ha, hb, hs, smul_coeOnePointReal_eq_infty_iff_eq hs, hrep⟩
  · rintro ⟨a, b, s, ha, hb, hs, _, hrep⟩
    exact ⟨a, b, s, ha, hb, hs, hrep⟩

/-! ### Boundary circline $M.\overline{\mathbb{R}}$ and contact degree $\kappa(M)$ -/

/-- Boundary circline $M.\overline{\mathbb{R}} \subset \overline{\mathbb{C}}$ of
$M \in \mathrm{GL}(2, \mathbb{C})$. -/
def boundaryCircline (M : GL (Fin 2) ℂ) : Set (OnePoint ℂ) :=
  (M • ·) '' Set.range coeOnePointReal

/-- Unfolding lemma for `boundaryCircline`. -/
theorem boundaryCircline_def (M : GL (Fin 2) ℂ) :
    boundaryCircline M = (M • ·) '' Set.range coeOnePointReal := by rw [boundaryCircline]

/-- Left multiplication formula for `boundaryCircline`:
$(N M).\overline{\mathbb{R}} = N.(M.\overline{\mathbb{R}})$. -/
theorem boundaryCircline_mul (N M : GL (Fin 2) ℂ) :
    boundaryCircline (N * M) = (N • ·) '' boundaryCircline M := by
  rw [boundaryCircline_def, boundaryCircline_def, ← image_comp]
  congr 1; ext x; exact mul_smul N M x

/-- Complex scalar matrices preserve `boundaryCircline`. -/
@[simp] theorem boundaryCircline_scalar_mul (u : ℂˣ) (M : GL (Fin 2) ℂ) :
    boundaryCircline (Matrix.GeneralLinearGroup.scalar (Fin 2) u * M) = boundaryCircline M := by
  rw [boundaryCircline_mul, boundaryCircline_def]
  ext x; simp [TauCeti.scalar_smul_onePoint_eq_self]

private lemma glRealToComplex_smul_coeOnePointReal (A : GL (Fin 2) ℝ) (s : OnePoint ℝ) :
    glRealToComplex A • coeOnePointReal s = coeOnePointReal (A • s) := by
  rw [glRealToComplex_def, coeOnePointReal_def]
  exact (OnePoint.map_smul Complex.ofRealHom A s).symm

/-- Right $\mathrm{GL}(2, \mathbb{R})$-invariance of the boundary circline:
$(M A).\overline{\mathbb{R}} = M.\overline{\mathbb{R}}$ for every
$A \in \mathrm{GL}(2, \mathbb{R})$. -/
@[simp] theorem boundaryCircline_mul_glRealToComplex (M : GL (Fin 2) ℂ)
    (A : GL (Fin 2) ℝ) :
    boundaryCircline (M * glRealToComplex A) = boundaryCircline M := by
  rw [boundaryCircline_def, boundaryCircline_def]
  ext x; simp only [mem_image, mem_range, exists_exists_eq_and]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨A • s, by rw [← glRealToComplex_smul_coeOnePointReal, ← mul_smul, hs]⟩,
    fun ⟨s, hs⟩ ↦ ⟨A⁻¹ • s, by
      rw [← glRealToComplex_smul_coeOnePointReal, ← mul_smul, map_inv, mul_assoc, mul_inv_cancel,
        mul_one, hs]⟩⟩

private lemma smul_coeOnePointReal_eq_coe_of_im_pos {M : GL (Fin 2) ℂ}
    (him : 0 < (M 1 1 * conj (M 1 0)).im) (s : OnePoint ℝ) :
    M • coeOnePointReal s =
      (OnePoint.rec (M 0 0 / M 1 0)
        (fun x : ℝ ↦ (M 0 0 * (x : ℂ) + M 0 1) / (M 1 0 * (x : ℂ) + M 1 1)) s : OnePoint ℂ) := by
  obtain ⟨hc0, hq_pos⟩ := im_div_pos_iff_im_mul_conj_pos.mpr him
  induction s using OnePoint.rec with
  | infty =>
    rw [coeOnePointReal_infty, OnePoint.smul_infty_eq_ite, ite_eq_right hc0]; rfl
  | coe x =>
    have hx_ne : M 1 0 * (x : ℂ) + M 1 1 ≠ 0 := fun h0 ↦ by
      have hdiv : M 1 1 / M 1 0 = -(x : ℂ) := by
        rw [div_eq_iff hc0]; linear_combination h0
      have him0 : (M 1 1 / M 1 0).im = 0 := by rw [hdiv]; simp
      linarith
    rw [coeOnePointReal_coe, OnePoint.smul_some_eq_ite, ite_eq_right hx_ne]; rfl

/-- Uniqueness of center and positive radius for complex circles `Metric.sphere`. -/
theorem sphere_eq_sphere_iff {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Metric.sphere c₁ r₁ = Metric.sphere c₂ r₂ ↔ c₁ = c₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hr⟩ ↦ by rw [hc, hr]⟩
  have hmem₁ : ∀ u : ℂ, ‖u‖ = 1 → ‖c₁ + (r₁ : ℂ) * u - c₂‖ = r₂ := fun u hu ↦ by
    have hm : c₁ + (r₁ : ℂ) * u ∈ Metric.sphere c₁ r₁ := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr₁.le, hu, mul_one]
    rwa [h, mem_sphere_iff_norm] at hm
  have h1 := hmem₁ 1 norm_one
  have hneg1 := hmem₁ (-1) (by simp)
  have hi := hmem₁ I norm_I
  have hnegi := hmem₁ (-I) (by simp)
  have hnsq1 : Complex.normSq (c₁ - c₂ + (r₁ : ℂ)) = r₂ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, show c₁ - c₂ + (r₁ : ℂ) = c₁ + (r₁ : ℂ) * 1 - c₂ by ring, h1]
  have hnsq2 : Complex.normSq (c₁ - c₂ - (r₁ : ℂ)) = r₂ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, show c₁ - c₂ - (r₁ : ℂ) = c₁ + (r₁ : ℂ) * (-1) - c₂ by ring,
      hneg1]
  have hnsq3 : Complex.normSq (c₁ - c₂ + (r₁ : ℂ) * I) = r₂ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, show c₁ - c₂ + (r₁ : ℂ) * I = c₁ + (r₁ : ℂ) * I - c₂ by ring, hi]
  have hnsq4 : Complex.normSq (c₁ - c₂ - (r₁ : ℂ) * I) = r₂ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, show c₁ - c₂ - (r₁ : ℂ) * I = c₁ + (r₁ : ℂ) * (-I) - c₂ by ring,
      hnegi]
  simp only [Complex.normSq_apply, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re,
    mul_im, I_re, I_im, add_zero, sub_zero, mul_one, mul_zero] at hnsq1 hnsq2 hnsq3 hnsq4
  have hre : (c₁ - c₂).re = 0 := by
    have hdiff : (c₁ - c₂).re * r₁ = 0 := by
      have : (c₁.re - c₂.re) * r₁ = 0 := by linarith
      simpa [sub_re] using this
    exact (mul_eq_zero.mp hdiff).resolve_right hr₁.ne'
  have him : (c₁ - c₂).im = 0 := by
    have hdiff : (c₁ - c₂).im * r₁ = 0 := by
      have : (c₁.im - c₂.im) * r₁ = 0 := by linarith
      simpa [sub_im] using this
    exact (mul_eq_zero.mp hdiff).resolve_right hr₁.ne'
  have hc : c₁ = c₂ := sub_eq_zero.mp (Complex.ext hre him)
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by
    have h1' : (0 + r₁) * (0 + r₁) + 0 * 0 = r₂ ^ 2 := by
      simpa [hc] using hnsq1
    nlinarith
  have hr : r₁ = r₂ := by nlinarith
  exact ⟨hc, hr⟩

/-- Boundary circle characterization when $\\mathrm{Im}(M_{11}\\overline{M_{10}}) > 0$. -/
theorem boundaryCircline_eq_sphere_of_im_pos {M : GL (Fin 2) ℂ}
    (him : 0 < (M 1 1 * conj (M 1 0)).im) :
    let den : ℝ := 2 * (M 1 1 * conj (M 1 0)).im
    let c : ℂ := I * (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)) / (den : ℂ)
    let r : ℝ := ‖(M : Matrix (Fin 2) (Fin 2) ℂ).det‖ / den
    boundaryCircline M = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r := by
  intro den c r
  obtain ⟨hc0, hq_pos⟩ := im_div_pos_iff_im_mul_conj_pos.mpr him
  set k : ℂ := -(M : Matrix (Fin 2) (Fin 2) ℂ).det / M 1 0 ^ 2
  set p : ℂ := M 0 0 / M 1 0
  set q : ℂ := M 1 1 / M 1 0
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr M.det_ne_zero) (pow_ne_zero 2 hc0)
  have hnsq_pos : 0 < Complex.normSq (M 1 0) := Complex.normSq_pos.mpr hc0
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hdenC_ne : (den : ℂ) ≠ 0 := ofReal_ne_zero.mpr hden_pos.ne'
  have hq_im_eq : q.im = (M 1 1 * conj (M 1 0)).im / Complex.normSq (M 1 0) :=
    div_im_eq_mul_conj_im_div_normSq (M 1 1) (M 1 0)
  have hr_eq : ‖k‖ / (2 * q.im) = r := by
    dsimp only [k, r, den]
    rw [norm_div, norm_neg, norm_pow, ← Complex.normSq_eq_norm_sq, hq_im_eq]
    field_simp [hnsq_pos.ne', him.ne']
  have h2im_sub : (den : ℂ) = -I * (M 1 1 * conj (M 1 0) - M 1 0 * conj (M 1 1)) := by
    have hsub : M 1 1 * conj (M 1 0) - M 1 0 * conj (M 1 1) =
        2 * I * ((M 1 1 * conj (M 1 0)).im : ℂ) := by
      have := Complex.sub_conj (M 1 1 * conj (M 1 0))
      rw [map_mul, conj_conj, mul_comm (conj (M 1 1)) (M 1 0)] at this
      rw [this]; push_cast; ring
    dsimp only [den]; rw [hsub]; push_cast
    ring_nf; simp only [I_sq]; ring
  have hc_eq : -I * k / (2 * (q.im : ℂ)) + p = c := by
    have h2q : (2 : ℂ) * (q.im : ℂ) = (den : ℂ) / (Complex.normSq (M 1 0) : ℂ) := by
      rw [hq_im_eq]; dsimp only [den]; push_cast; ring
    have hnsq_mul : (Complex.normSq (M 1 0) : ℂ) = M 1 0 * conj (M 1 0) :=
      (Complex.mul_conj (M 1 0)).symm
    dsimp only [c, k, p]
    rw [h2q, Matrix.det_fin_two, div_div_eq_mul_div, hnsq_mul]
    have hLHS : -I * (-(M 0 0 * M 1 1 - M 0 1 * M 1 0) / M 1 0 ^ 2) *
          (M 1 0 * conj (M 1 0)) / (den : ℂ) + M 0 0 / M 1 0 =
        (I * (M 0 0 * M 1 1 - M 0 1 * M 1 0) * conj (M 1 0) +
          M 0 0 * (den : ℂ)) / (M 1 0 * (den : ℂ)) := by
      field_simp [hc0, hdenC_ne]
    rw [hLHS, div_eq_div_iff (mul_ne_zero hc0 hdenC_ne) hdenC_ne, h2im_sub]
    ring
  have h2q_pos : 0 < 2 * q.im := by positivity
  have hqcC : (q.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq_pos.ne'
  have hsphere_iff : ∀ {u : ℂ}, u ≠ 0 →
      (‖u - -I * k / (2 * (q.im : ℂ))‖ = ‖k‖ / (2 * q.im) ↔ (k / u).im = q.im) := fun {u} hu ↦ by
    have hnorm : ‖u - -I * k / (2 * (q.im : ℂ))‖ = ‖(2 * q.im : ℝ) • u + I * k‖ / (2 * q.im) := by
      rw [show u - -I * k / (2 * (q.im : ℂ)) = ((2 * q.im : ℝ) • u + I * k) / (2 * (q.im : ℂ)) by
        rw [Complex.real_smul]; push_cast; field_simp [hqcC]; ring,
        norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hq_pos.le]
    rw [hnorm, div_eq_div_iff h2q_pos.ne' h2q_pos.ne',
      mul_right_cancel_iff_of_pos h2q_pos,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    have hnsq : normSq ((2 * q.im : ℝ) • u + I * k) = normSq k ↔
        q.im * normSq u = k.im * u.re - k.re * u.im := by
      simp only [normSq_apply, add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        mul_re, mul_im, I_re, I_im]
      constructor <;> intro h
      · nlinarith [hq_pos]
      · nlinarith
    have him_eq : (k / u).im = (k.im * u.re - k.re * u.im) / normSq u := by
      rw [div_im]; ring
    rw [hnsq, him_eq, eq_comm (b := q.im), eq_div_iff (normSq_pos.mpr hu).ne', mul_comm]
  rw [boundaryCircline_def]
  ext y; simp only [mem_image, mem_range, exists_exists_eq_and, mem_sphere_iff_norm]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    rw [smul_coeOnePointReal_eq_coe_of_im_pos him s]
    induction s using OnePoint.rec with
    | infty =>
      refine ⟨p, ?_, rfl⟩
      rw [← hc_eq, add_comm (-I * k / (2 * (q.im : ℂ))) p, sub_add_cancel_left, norm_neg,
        norm_div, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg hq_pos.le, hr_eq]
    | coe x =>
      have hx_ne : M 1 0 * (x : ℂ) + M 1 1 ≠ 0 := fun h0 ↦ by
        have hdiv : M 1 1 / M 1 0 = -(x : ℂ) := by
          rw [div_eq_iff hc0]; linear_combination h0
        have him0 : q.im = 0 := by change (M 1 1 / M 1 0).im = 0; rw [hdiv]; simp
        linarith
      have hmoeb : (M 0 0 * (x : ℂ) + M 0 1) / (M 1 0 * (x : ℂ) + M 1 1) =
          k / ((x : ℂ) + q) + p := by
        simpa [moebiusMap_def] using moebiusMap_eq_add_div_of_ne_zero hc0 hx_ne
      refine ⟨k / ((x : ℂ) + q) + p, ?_, ?_⟩
      · have hxq_ne : (x : ℂ) + q ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.im h0; simp only [add_im, ofReal_im, zero_add, zero_im] at this
          linarith
        rw [← hr_eq, ← hc_eq, show k / ((x : ℂ) + q) + p - (-I * k / (2 * (q.im : ℂ)) + p) =
            k / ((x : ℂ) + q) - -I * k / (2 * (q.im : ℂ)) by ring,
          hsphere_iff (div_ne_zero hk hxq_ne), div_div_cancel₀ hk, add_im, ofReal_im, zero_add]
      · exact congrArg OnePoint.some hmoeb.symm
  · rintro ⟨w, hw, rfl⟩
    by_cases hwp : w = p
    · refine ⟨∞, ?_⟩
      rw [smul_coeOnePointReal_eq_coe_of_im_pos him ∞]; exact congrArg OnePoint.some hwp.symm
    · have hu_ne : w - p ≠ 0 := sub_ne_zero.mpr hwp
      have him_eq : (k / (w - p)).im = q.im := by
        rw [← hsphere_iff hu_ne, ← hr_eq, ← hc_eq] at *
        rwa [show w - p - -I * k / (2 * (q.im : ℂ)) =
          w - (-I * k / (2 * (q.im : ℂ)) + p) by ring]
      let x : ℝ := (k / (w - p) - q).re
      have hx_eq : k / (w - p) - q = (x : ℂ) := Complex.ext rfl (by simp [him_eq])
      have hxq_ne : (x : ℂ) + q ≠ 0 := by rw [← hx_eq, sub_add_cancel]; exact div_ne_zero hk hu_ne
      have hx_den : M 1 0 * (x : ℂ) + M 1 1 ≠ 0 := fun h0 ↦ hxq_ne <| by
        dsimp only [q]
        rw [add_div' _ _ _ hc0, div_eq_zero_iff]; exact Or.inl (by linear_combination h0)
      refine ⟨(x : OnePoint ℝ), ?_⟩
      rw [smul_coeOnePointReal_eq_coe_of_im_pos him (x : OnePoint ℝ)]
      have hmoeb : (M 0 0 * (x : ℂ) + M 0 1) / (M 1 0 * (x : ℂ) + M 1 1) =
          k / ((x : ℂ) + q) + p := by
        simpa [moebiusMap_def] using moebiusMap_eq_add_div_of_ne_zero hc0 hx_den
      have hkp : k / ((x : ℂ) + q) + p = w := by
        rw [← hx_eq, sub_add_cancel, div_div_cancel₀ hk, sub_add_cancel]
      exact congrArg OnePoint.some (hmoeb.trans hkp)

private lemma line_eq_line_iff {γ₁ γ₂ : ℝ} :
    insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = γ₁}) =
      insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = γ₂}) ↔ γ₁ = γ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmem : ((I * (γ₁ : ℂ) : ℂ) : OnePoint ℂ) ∈
      insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = γ₂}) := by
    rw [← h]; right; exact ⟨I * (γ₁ : ℂ), by simp, rfl⟩
  rcases hmem with hinf | ⟨w, hw, hw_eq⟩
  · exact absurd hinf (OnePoint.coe_ne_infty _)
  · rw [OnePoint.coe_eq_coe] at hw_eq
    have hw_im : w.im = γ₂ := hw
    have him_eq := congrArg Complex.im hw_eq
    simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add] at him_eq
    exact him_eq.symm.trans hw_im

private lemma boundaryCircline_eq_line_of_im_eq_zero {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M)
    (hnotAuto : ¬ IsAutomatrix M) (him0 : (M 1 1 * conj (M 1 0)).im = 0) :
    ∃! γ : ℝ, 0 < γ ∧
      boundaryCircline M = insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = γ}) ∧
      moebiusMap M '' upperHalfPlaneSet = {w : ℂ | γ < w.im} := by
  obtain ⟨_, a, b, s, ha, hb, hs, hrep⟩ :=
    exists_atomic_decomp_and_re_eq_norm_det_of_im_eq_zero hM him0
  have hb_pos : 0 < b.im := by
    refine lt_of_le_of_ne hb fun hb0 ↦ hnotAuto ?_
    have himg : moebiusMap M '' upperHalfPlaneSet = upperHalfPlaneSet := by
      have hcongr : moebiusMap M '' upperHalfPlaneSet =
          ((fun w : ℂ ↦ (a : ℂ) * w + b) ∘ atomicKernel s) '' upperHalfPlaneSet :=
        image_congr fun z hz ↦ hrep z hz
      have hbij := (isAutofunction_def _ |>.mp (isAutofunction_atomicKernel s)).2.image_eq
      rw [hcongr, image_comp, hbij, image_affine_upperHalfPlaneSet ha b, ← hb0]
    refine isAutomatrix_iff_isEndomatrix_and_bijOn.mpr ⟨hM, ?_⟩
    refine ⟨(isEndofunction_def _ |>.mp hM.isEndofunction_moebiusMap).2, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ h12
      rw [hrep z₁ hz₁, hrep z₂ hz₂] at h12
      have hker : atomicKernel s z₁ = atomicKernel s z₂ :=
        mul_left_cancel₀ (ofReal_ne_zero.mpr ha.ne') (add_right_cancel h12)
      exact (isAutofunction_def _ |>.mp (isAutofunction_atomicKernel s)).2.injOn hz₁ hz₂ hker
    · intro w hw; rw [← himg] at hw; exact hw
  have himg_half : moebiusMap M '' upperHalfPlaneSet = {w : ℂ | b.im < w.im} := by
    have hcongr : moebiusMap M '' upperHalfPlaneSet =
        ((fun w : ℂ ↦ (a : ℂ) * w + b) ∘ atomicKernel s) '' upperHalfPlaneSet :=
      image_congr fun z hz ↦ hrep z hz
    have hbij := (isAutofunction_def _ |>.mp (isAutofunction_atomicKernel s)).2.image_eq
    rw [hcongr, image_comp, hbij, image_affine_upperHalfPlaneSet ha b]
  let A : GL (Fin 2) ℝ :=
    OnePoint.rec 1 (fun x : ℝ ↦ mkGL2 0 (-1) 1 (-x) (by norm_num)) s
  have hA_mem : A ∈ GLPlusReal := by
    induction s using OnePoint.rec with
    | infty => exact GLPlusReal.one_mem
    | coe x =>
      rw [mem_glPlusReal_iff]
      change 0 < (mkGL2 0 (-1) 1 (-x) (by norm_num) : Matrix (Fin 2) (Fin 2) ℝ).det
      rw [mkGL2_val, Matrix.det_fin_two_of]; norm_num
  have hA_inf : A⁻¹ • (∞ : OnePoint ℝ) = s := by
    rw [inv_smul_eq_iff, eq_comm]
    induction s using OnePoint.rec with
    | infty =>
      change (1 : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ) = ∞
      rw [one_smul]
    | coe x =>
      change mkGL2 0 (-1) 1 (-x) (by norm_num) • (x : OnePoint ℝ) = ∞
      rw [OnePoint.smul_some_eq_infty_iff]
      change (1 : ℝ) * x + (-x) = 0
      ring
  let N : GL (Fin 2) ℂ := M * glRealToComplex A⁻¹
  have hN_inf : N • (∞ : OnePoint ℂ) = ∞ := by
    calc N • (∞ : OnePoint ℂ)
        = (M * glRealToComplex A⁻¹) • coeOnePointReal (∞ : OnePoint ℝ) := by
          rw [coeOnePointReal_infty]
      _ = M • (glRealToComplex A⁻¹ • coeOnePointReal (∞ : OnePoint ℝ)) := mul_smul _ _ _
      _ = M • coeOnePointReal (A⁻¹ • (∞ : OnePoint ℝ)) := by
          rw [glRealToComplex_smul_coeOnePointReal]
      _ = M • coeOnePointReal s := by rw [hA_inf]
      _ = ∞ := hs
  have hN10 : N 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp hN_inf
  have hN_endo : IsEndomatrix N :=
    mem_endomatrixSubmonoid_iff.mp (EndomatrixSubmonoid.mul_mem (mem_endomatrixSubmonoid_iff.mpr hM)
      (mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr
        (GLPlusReal.inv_mem hA_mem))))
  have hN_det : (N : Matrix (Fin 2) (Fin 2) ℂ).det = N 0 0 * N 1 1 := by
    simp [Matrix.det_fin_two, hN10]
  have hN00_ne : N 0 0 ≠ 0 := left_ne_zero_of_mul (hN_det ▸ N.det_ne_zero)
  have hN11_ne : N 1 1 ≠ 0 := right_ne_zero_of_mul (hN_det ▸ N.det_ne_zero)
  have hN_aff : IsEndofunction (fun z ↦ (N 0 0 / N 1 1) * z + N 0 1 / N 1 1) := by
    obtain ⟨hd, hm⟩ := isEndofunction_def _ |>.mp hN_endo.isEndofunction_moebiusMap
    exact isEndofunction_def _ |>.mpr
      ⟨hd.congr fun z _ ↦ (moebiusMap_eq_affine_of_apply_one_zero_eq_zero hN10 z).symm,
        fun z hz ↦ by
          change (N 0 0 / N 1 1) * z + N 0 1 / N 1 1 ∈ upperHalfPlaneSet
          rw [← moebiusMap_eq_affine_of_apply_one_zero_eq_zero hN10 z]
          exact hm hz⟩
  obtain ⟨haim, hare, hbim⟩ :=
    (isEndofunction_mul_add_const_iff (div_ne_zero hN00_ne hN11_ne)).mp hN_aff
  let αN : ℝ := (N 0 0 / N 1 1).re
  have hαN_eq : N 0 0 / N 1 1 = (αN : ℂ) := Complex.ext rfl (by simpa using haim)
  let βN : ℂ := N 0 1 / N 1 1
  have hN_img_eq : moebiusMap N '' upperHalfPlaneSet = {w : ℂ | βN.im < w.im} := by
    have hcongr : moebiusMap N '' upperHalfPlaneSet =
        (fun z : ℂ ↦ (αN : ℂ) * z + βN) '' upperHalfPlaneSet :=
      image_congr fun z _ ↦ by
        rw [moebiusMap_eq_affine_of_apply_one_zero_eq_zero hN10, hαN_eq]
    rw [hcongr, image_affine_upperHalfPlaneSet hare βN]
  have hN_same_img : moebiusMap N '' upperHalfPlaneSet = moebiusMap M '' upperHalfPlaneSet := by
    have hA_inv_bij :
        BijOn (moebiusMap (glRealToComplex A⁻¹)) upperHalfPlaneSet upperHalfPlaneSet :=
      (isAutomatrix_iff_isEndomatrix_and_bijOn.mp
        (isAutomatrix_glRealToComplex_of_mem_glPlusReal (GLPlusReal.inv_mem hA_mem))).2
    have hcomp : moebiusMap N '' upperHalfPlaneSet =
        (moebiusMap M ∘ moebiusMap (glRealToComplex A⁻¹)) '' upperHalfPlaneSet :=
      image_congr fun z hz ↦ by
        have hAz := isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr
          (GLPlusReal.inv_mem hA_mem)) z hz
        have hMAz := isEndomatrix_iff.mp hM _ hAz.2
        dsimp only [N]; rw [moebiusMap_mul hAz.1 hMAz.1]; rfl
    rw [hcomp, image_comp, hA_inv_bij.image_eq]
  have hβN_im : βN.im = b.im := by
    have heq : {w : ℂ | βN.im < w.im} = {w : ℂ | b.im < w.im} := by
      rw [← hN_img_eq, hN_same_img, himg_half]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (I * (((βN.im + b.im) / 2 : ℝ) : ℂ)) ∈ {w : ℂ | βN.im < w.im} := by
        simp only [mem_ofPred_eq, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
          zero_add]
        linarith
      rw [heq] at this
      simp only [mem_ofPred_eq, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
        zero_add] at this
      linarith
    · have : (I * (((βN.im + b.im) / 2 : ℝ) : ℂ)) ∈ {w : ℂ | b.im < w.im} := by
        simp only [mem_ofPred_eq, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
          zero_add]
        linarith
      rw [← heq] at this
      simp only [mem_ofPred_eq, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
        zero_add] at this
      linarith
  have hcir_N : boundaryCircline N = boundaryCircline M := by
    dsimp only [N]; rw [boundaryCircline_mul_glRealToComplex]
  have hcir_line : boundaryCircline N =
      insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = b.im}) := by
    rw [boundaryCircline_def]
    ext y; simp only [mem_image, mem_range, exists_exists_eq_and, mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      induction t using OnePoint.rec with
      | infty => left; rw [coeOnePointReal_infty]; exact hN_inf
      | coe x =>
        right
        refine ⟨(αN : ℂ) * (x : ℂ) + βN, ?_, ?_⟩
        · simp [hβN_im]
        · have hmoeb_x : (N 0 0 * (x : ℂ) + N 0 1) / (N 1 0 * (x : ℂ) + N 1 1) =
              (αN : ℂ) * (x : ℂ) + βN := by
            rw [← moebiusMap_def, moebiusMap_eq_affine_of_apply_one_zero_eq_zero hN10, hαN_eq]
          rw [coeOnePointReal_coe, OnePoint.smul_some_eq_ite,
            ite_eq_right (by simp [hN10, hN11_ne]), OnePoint.coe_eq_coe, hmoeb_x]
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨∞, by rw [coeOnePointReal_infty]; exact hN_inf⟩
      · let x : ℝ := (w.re - βN.re) / αN
        have hw_eq : (αN : ℂ) * (x : ℂ) + βN = w := by
          have hw_im : w.im = b.im := mem_ofPred.mp hw
          apply Complex.ext
          · simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, x]
            rw [mul_div_cancel₀ _ hare.ne']; ring
          · simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hβN_im, hw_im]
            ring
        refine ⟨(x : OnePoint ℝ), ?_⟩
        have hmoeb_x : (N 0 0 * (x : ℂ) + N 0 1) / (N 1 0 * (x : ℂ) + N 1 1) =
            (αN : ℂ) * (x : ℂ) + βN := by
          rw [← moebiusMap_def, moebiusMap_eq_affine_of_apply_one_zero_eq_zero hN10, hαN_eq]
        rw [coeOnePointReal_coe, OnePoint.smul_some_eq_ite,
          ite_eq_right (by simp [hN10, hN11_ne]), OnePoint.coe_eq_coe, hmoeb_x, hw_eq]
  refine ⟨b.im, ⟨hb_pos, hcir_N ▸ hcir_line, himg_half⟩, fun γ ⟨_, hcir_γ, _⟩ ↦ ?_⟩
  exact line_eq_line_iff.mp (hcir_γ.symm.trans (hcir_N ▸ hcir_line))

/-- Geometric circline dichotomy for non-automatrix endomatrices: either $M.\overline{\mathbb{R}}$
is a circle in $\mathbb{C}_+$ (bounded image) or a horizontal line at height $\gamma > 0$ plus
$\infty$ (unbounded image). -/
theorem boundaryCircline_dichotomy {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M)
    (hnotAuto : ¬ IsAutomatrix M) :
    (0 < (M 1 1 * conj (M 1 0)).im ∧
      ∃! p : ℂ × ℝ, p.1 ∈ upperHalfPlaneSet ∧ 0 < p.2 ∧ p.2 ≤ p.1.im ∧
        boundaryCircline M = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere p.1 p.2 ∧
        moebiusMap M '' upperHalfPlaneSet = Metric.ball p.1 p.2) ∨
    ((M 1 1 * conj (M 1 0)).im = 0 ∧
      ∃! γ : ℝ, 0 < γ ∧
        boundaryCircline M = insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = γ}) ∧
        moebiusMap M '' upperHalfPlaneSet = {w : ℂ | γ < w.im}) := by
  rcases (im_mul_conj_nonneg_of_isEndomatrix hM).eq_or_lt with him0 | him_pos
  · exact Or.inr ⟨him0.symm, boundaryCircline_eq_line_of_im_eq_zero hM hnotAuto him0.symm⟩
  · left
    refine ⟨him_pos, ?_⟩
    let den : ℝ := 2 * (M 1 1 * conj (M 1 0)).im
    let c₀ : ℂ := I * (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)) / (den : ℂ)
    let r₀ : ℝ := ‖(M : Matrix (Fin 2) (Fin 2) ℂ).det‖ / den
    obtain ⟨hc_mem, hr_pos, hr_le, _, himg_ball⟩ := image_moebiusMap_eq_ball_of_im_pos hM him_pos
    have hcir := boundaryCircline_eq_sphere_of_im_pos him_pos
    refine ⟨(c₀, r₀), ⟨hc_mem, hr_pos, hr_le, hcir, himg_ball⟩,
      fun ⟨c', r'⟩ ⟨_, hr', _, hcir', _⟩ ↦ ?_⟩
    have hsp : Metric.sphere c' r' = Metric.sphere c₀ r₀ := by
      have himg_eq := hcir'.symm.trans hcir
      ext z
      have hz := eq_iff_iff.mp (congrArg (fun S : Set (OnePoint ℂ) ↦ (z : OnePoint ℂ) ∈ S) himg_eq)
      simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right] at hz
      exact hz
    obtain ⟨hc_eq, hr_eq⟩ := (sphere_eq_sphere_iff hr' hr_pos).mp hsp
    exact Prod.ext hc_eq hr_eq

/-- Geometric contact degree $\kappa(M)$ defined from the boundary circline
$M.\overline{\mathbb{R}}$ as $r / \mathrm{Im}\, c$ when $M.\overline{\mathbb{R}} = S(c, r)$
($c \in \mathbb{C}_+$, $r > 0$), $1$ when $M.\overline{\mathbb{R}} = \{\mathrm{Im}\, w = \gamma\}
\cup \{\infty\}$ ($\gamma > 0$), and $0$ otherwise. -/
def contactDegree (M : GL (Fin 2) ℂ) : ℝ := by
  classical
  exact if h : ∃ (c : ℂ) (r : ℝ), c ∈ upperHalfPlaneSet ∧ 0 < r ∧
      boundaryCircline M = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r
    then h.choose_spec.choose / h.choose.im
    else if ∃ γ : ℝ, 0 < γ ∧
        boundaryCircline M = insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = γ})
    then 1 else 0

/-- Evaluation of `contactDegree` in the bounded circle case:
if $M.\overline{\mathbb{R}} = S(c, r)$ with $c \in \mathbb{C}_+$ and $r > 0$, then
$\kappa(M) = r / \mathrm{Im}\, c$. -/
theorem contactDegree_eq_of_sphere {M : GL (Fin 2) ℂ} {c : ℂ} {r : ℝ}
    (hc : c ∈ upperHalfPlaneSet) (hr : 0 < r)
    (hsph : boundaryCircline M = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r) :
    contactDegree M = r / c.im := by
  classical
  have h : ∃ (c₀ : ℂ) (r₀ : ℝ), c₀ ∈ upperHalfPlaneSet ∧ 0 < r₀ ∧
      boundaryCircline M = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c₀ r₀ :=
    ⟨c, r, hc, hr, hsph⟩
  rw [contactDegree, dite_eq_left h]
  obtain ⟨_, hr₀, hsph₀⟩ := h.choose_spec.choose_spec
  have hsp : Metric.sphere h.choose h.choose_spec.choose = Metric.sphere c r := by
    have heq := hsph₀.symm.trans hsph
    ext z
    have hz := congrArg (fun S : Set (OnePoint ℂ) ↦ (z : OnePoint ℂ) ∈ S) heq
    simpa [OnePoint.coe_eq_coe] using hz
  obtain ⟨hc_eq, hr_eq⟩ := (sphere_eq_sphere_iff hr₀ hr).mp hsp
  exact congrArg₂ (· / Complex.im ·) hr_eq hc_eq

private lemma not_exists_sphere_of_line {M : GL (Fin 2) ℂ} {γ : ℝ}
    (hline : boundaryCircline M = insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = γ})) :
    ¬ ∃ (c : ℂ) (r : ℝ), c ∈ upperHalfPlaneSet ∧ 0 < r ∧
      boundaryCircline M = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r := by
  rintro ⟨c, r, _, _, hsph⟩
  have hinf : (∞ : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r := by
    rw [← hsph, hline]; exact mem_insert ∞ _
  rcases hinf with ⟨z, _, hz⟩
  exact OnePoint.coe_ne_infty z hz

/-- Evaluation of `contactDegree` in the unbounded parallel-line case:
if $M.\overline{\mathbb{R}} = \{w \mid \mathrm{Im}\, w = \gamma\} \cup \{\infty\}$ with
$\gamma > 0$, then $\kappa(M) = 1$. -/
theorem contactDegree_eq_one_of_line {M : GL (Fin 2) ℂ} {γ : ℝ} (hγ : 0 < γ)
    (hline : boundaryCircline M = insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = γ})) :
    contactDegree M = 1 := by
  classical
  have hno : ¬ ∃ (c : ℂ) (r : ℝ), c ∈ upperHalfPlaneSet ∧ 0 < r ∧
      boundaryCircline M = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r :=
    not_exists_sphere_of_line hline
  have hyes : ∃ γ₀ : ℝ, 0 < γ₀ ∧
      boundaryCircline M = insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = γ₀}) :=
    ⟨γ, hγ, hline⟩
  rw [contactDegree, dite_eq_right hno, ite_eq_left hyes]

/-- Closed algebraic formula for `contactDegree`: for every non-automatrix endomatrix $M$,
$\mathrm{Re}(M_{00}\overline{M_{11}} - M_{01}\overline{M_{10}}) > 0$ and
$\kappa(M) = |\det M| / \mathrm{Re}(M_{00}\overline{M_{11}} - M_{01}\overline{M_{10}})$. -/
theorem contactDegree_eq_norm_det_div {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M)
    (hnotAuto : ¬ IsAutomatrix M) :
    0 < (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)).re ∧
      contactDegree M =
        ‖(M : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
          (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)).re := by
  rcases (im_mul_conj_nonneg_of_isEndomatrix hM).eq_or_lt with him0 | him_pos
  · obtain ⟨hre, _⟩ := exists_atomic_decomp_and_re_eq_norm_det_of_im_eq_zero hM him0.symm
    obtain ⟨γ, ⟨hγ_pos, hline, _⟩, _⟩ :=
      boundaryCircline_eq_line_of_im_eq_zero hM hnotAuto him0.symm
    have hdet_pos : 0 < ‖(M : Matrix (Fin 2) (Fin 2) ℂ).det‖ := norm_pos_iff.mpr M.det_ne_zero
    refine ⟨hre ▸ hdet_pos, ?_⟩
    rw [contactDegree_eq_one_of_line hγ_pos hline, hre, div_self hdet_pos.ne']
  · obtain ⟨hc_mem, hr_pos, _, hc_im, _⟩ := image_moebiusMap_eq_ball_of_im_pos hM him_pos
    have hcir := boundaryCircline_eq_sphere_of_im_pos him_pos
    have hden_pos : 0 < 2 * (M 1 1 * conj (M 1 0)).im := by positivity
    have hc_im_pos : 0 < ((I * (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)) /
        ((2 * (M 1 1 * conj (M 1 0)).im : ℝ) : ℂ))).im := hc_mem
    rw [hc_im] at hc_im_pos
    have hre_pos : 0 < (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)).re :=
      (div_pos_iff_of_pos_right hden_pos).mp hc_im_pos
    refine ⟨hre_pos, ?_⟩
    rw [contactDegree_eq_of_sphere hc_mem hr_pos hcir, hc_im]
    field_simp [hden_pos.ne', hre_pos.ne']

/-- Range of the contact degree on non-automatrix endomatrices: $0 < \kappa(M) \le 1$. -/
theorem contactDegree_pos_and_le_one {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M)
    (hnotAuto : ¬ IsAutomatrix M) :
    0 < contactDegree M ∧ contactDegree M ≤ 1 := by
  rcases boundaryCircline_dichotomy hM hnotAuto with
    ⟨_, ⟨c, r⟩, ⟨hc_mem, hr_pos, hr_le, hcir, _⟩, _⟩ |
    ⟨_, γ, ⟨hγ_pos, hline, _⟩, _⟩
  · have hc_im : 0 < c.im := hc_mem
    rw [contactDegree_eq_of_sphere hc_mem hr_pos hcir]
    exact ⟨div_pos hr_pos hc_im, (div_le_one hc_im).mpr hr_le⟩
  · rw [contactDegree_eq_one_of_line hγ_pos hline]
    exact ⟨one_pos, le_rfl⟩

/-- Tangency characterization: for $M \in \mathrm{GL}_+(2, \mathbb{C}) \setminus \mathrm{Aut}$,
$\kappa(M) = 1$ if and only if $M.\overline{\mathbb{R}}$ intersects $\overline{\mathbb{R}}$ at a
unique point. -/
theorem contactDegree_eq_one_iff {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M)
    (hnotAuto : ¬ IsAutomatrix M) :
    contactDegree M = 1 ↔
      ∃! p : OnePoint ℂ, p ∈ boundaryCircline M ∧ p ∈ Set.range coeOnePointReal := by
  rcases boundaryCircline_dichotomy hM hnotAuto with
    ⟨_, ⟨c, r⟩, ⟨hc_mem, hr_pos, hr_le, hcir, _⟩, _⟩ |
    ⟨_, γ, ⟨hγ_pos, hline, _⟩, _⟩
  · have hc_im : 0 < c.im := hc_mem
    rw [contactDegree_eq_of_sphere hc_mem hr_pos hcir, div_eq_one_iff_eq hc_im.ne']
    refine ⟨fun hrc ↦ ?_, fun ⟨p, ⟨hp_cir, hp_real⟩, huniq⟩ ↦ ?_⟩
    · refine ⟨((c.re : ℂ) : OnePoint ℂ), ⟨?_, ⟨c.re, coeOnePointReal_coe c.re⟩⟩, ?_⟩
      · rw [hcir]
        refine ⟨(c.re : ℂ), ?_, rfl⟩
        rw [mem_sphere_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
        simp [sub_re, sub_im, ← hrc, Real.sqrt_sq hr_pos.le]
      · rintro q ⟨hq_cir, s, rfl⟩
        rw [hcir] at hq_cir
        rcases hq_cir with ⟨w, hw, hws⟩
        induction s using OnePoint.rec with
        | infty => exact absurd hws (by rw [coeOnePointReal_infty]; exact OnePoint.coe_ne_infty w)
        | coe x =>
          rw [coeOnePointReal_coe, OnePoint.coe_eq_coe] at hws
          rw [hws, mem_sphere_iff_norm] at hw
          have hnorm_sq : (x - c.re) ^ 2 + c.im ^ 2 = r ^ 2 := by
            have := congrArg (· ^ 2) hw
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
            simp only [sub_re, sub_im, ofReal_re, ofReal_im, zero_sub] at this
            nlinarith
          have hnorm_sq' : (x - c.re) ^ 2 + c.im ^ 2 = c.im ^ 2 := by
            rw [hnorm_sq]; exact congrArg (· ^ 2) hrc
          have hx : x = c.re := by nlinarith
          rw [coeOnePointReal_coe, hx]
    · by_contra hne
      have hlt : r < c.im := lt_of_le_of_ne hr_le hne
      rcases hp_real with ⟨s, hs⟩
      rw [← hs] at hp_cir
      rw [hcir] at hp_cir
      rcases hp_cir with ⟨w, hw, hws⟩
      induction s using OnePoint.rec with
      | infty => exact absurd hws (by rw [coeOnePointReal_infty]; exact OnePoint.coe_ne_infty w)
      | coe x =>
        rw [coeOnePointReal_coe, OnePoint.coe_eq_coe] at hws
        rw [hws, mem_sphere_iff_norm] at hw
        have hle : c.im ≤ r := by
          calc c.im = |(x : ℂ).im - c.im| := by simp [abs_of_pos hc_im]
            _ = |((x : ℂ) - c).im| := by simp
            _ ≤ ‖(x : ℂ) - c‖ := abs_im_le_norm _
            _ = r := hw
        linarith
  · rw [contactDegree_eq_one_of_line hγ_pos hline]
    refine iff_of_true rfl ?_
    refine ⟨∞, ⟨by rw [hline]; exact mem_insert ∞ _, ⟨∞, coeOnePointReal_infty⟩⟩, ?_⟩
    rintro p ⟨hp_cir, s, rfl⟩
    rw [hline, mem_insert_iff] at hp_cir
    rcases hp_cir with hinf | ⟨w, hw, hws⟩
    · exact hinf
    · induction s using OnePoint.rec with
      | infty => exact absurd hws (by rw [coeOnePointReal_infty]; exact OnePoint.coe_ne_infty w)
      | coe x =>
        rw [coeOnePointReal_coe, OnePoint.coe_eq_coe] at hws
        have him : w.im = 0 := by rw [hws]; simp
        have hγ : w.im = γ := hw
        linarith

/-- Strict interior characterization: for $M \in \mathrm{GL}_+(2, \mathbb{C}) \setminus
\mathrm{Aut}$, $0 < \kappa(M) < 1$ if and only if $M.\overline{\mathbb{R}}$ is disjoint from
$\overline{\mathbb{R}}$. -/
theorem contactDegree_lt_one_iff_disjoint {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M)
    (hnotAuto : ¬ IsAutomatrix M) :
    (0 < contactDegree M ∧ contactDegree M < 1) ↔
      Disjoint (boundaryCircline M) (Set.range coeOnePointReal) := by
  have hrng := contactDegree_pos_and_le_one hM hnotAuto
  have h1 := contactDegree_eq_one_iff hM hnotAuto
  rcases boundaryCircline_dichotomy hM hnotAuto with
    ⟨_, ⟨c, r⟩, ⟨hc_mem, hr_pos, hr_le, hcir, _⟩, _⟩ |
    ⟨_, γ, ⟨hγ_pos, hline, _⟩, _⟩
  · refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hdisj ↦ ⟨hrng.1, lt_of_le_of_ne hrng.2 fun heq ↦ ?_⟩⟩
    · rw [Set.disjoint_iff_forall_ne]
      rintro p hp_cir _ ⟨s, rfl⟩ hp_eq
      rw [hp_eq] at hp_cir
      rw [hcir] at hp_cir
      rcases hp_cir with ⟨w, hw, hws⟩
      induction s using OnePoint.rec with
      | infty => exact absurd hws (by rw [coeOnePointReal_infty]; exact OnePoint.coe_ne_infty w)
      | coe x =>
        rw [coeOnePointReal_coe, OnePoint.coe_eq_coe] at hws
        rw [hws, mem_sphere_iff_norm] at hw
        have hle : c.im ≤ r := by
          have hc_im : 0 < c.im := hc_mem
          calc c.im = |((x : ℂ) - c).im| := by simp [abs_of_pos hc_im]
            _ ≤ ‖(x : ℂ) - c‖ := abs_im_le_norm _
            _ = r := hw
        rw [contactDegree_eq_of_sphere hc_mem hr_pos hcir] at hlt
        exact absurd ((div_lt_one hc_mem).mp hlt) (not_lt.mpr hle)
    · obtain ⟨p, ⟨hp_cir, hp_real⟩, _⟩ := h1.mp heq
      exact Set.disjoint_left.mp hdisj hp_cir hp_real
  · have heq : contactDegree M = 1 := contactDegree_eq_one_of_line hγ_pos hline
    refine ⟨fun ⟨_, hlt⟩ ↦ absurd heq hlt.ne, fun hdisj ↦ ?_⟩
    exfalso
    exact Set.disjoint_left.mp hdisj (by rw [hline]; exact mem_insert ∞ _)
      ⟨∞, coeOnePointReal_infty⟩

private lemma hermitianForm_glRealToComplex_mul_left (A : GL (Fin 2) ℝ) (M : GL (Fin 2) ℂ) :
    let N := glRealToComplex A * M
    (N 0 0 * conj (N 1 1) - N 0 1 * conj (N 1 0)).re =
      (A : Matrix (Fin 2) (Fin 2) ℝ).det *
        (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)).re := by
  intro N
  have hN00 : N 0 0 = (A 0 0 : ℂ) * M 0 0 + (A 0 1 : ℂ) * M 1 0 := by
    simp [N, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, glRealToComplex_apply]
  have hN01 : N 0 1 = (A 0 0 : ℂ) * M 0 1 + (A 0 1 : ℂ) * M 1 1 := by
    simp [N, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, glRealToComplex_apply]
  have hN10 : N 1 0 = (A 1 0 : ℂ) * M 0 0 + (A 1 1 : ℂ) * M 1 0 := by
    simp [N, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, glRealToComplex_apply]
  have hN11 : N 1 1 = (A 1 0 : ℂ) * M 0 1 + (A 1 1 : ℂ) * M 1 1 := by
    simp [N, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, glRealToComplex_apply]
  rw [hN00, hN01, hN10, hN11, Matrix.det_fin_two]
  have h10 : (M 1 0 * conj (M 0 1)).re = (M 0 1 * conj (M 1 0)).re := by
    have := (Complex.conj_re (M 1 0 * conj (M 0 1))).symm
    simp only [map_mul, conj_conj, mul_comm] at this
    exact this
  have h11 : (M 1 1 * conj (M 0 0)).re = (M 0 0 * conj (M 1 1)).re := by
    have := (Complex.conj_re (M 1 1 * conj (M 0 0))).symm
    simp only [map_mul, conj_conj, mul_comm] at this
    exact this
  have hsplit :
      ((A 0 0 : ℂ) * M 0 0 + (A 0 1 : ℂ) * M 1 0) *
          conj ((A 1 0 : ℂ) * M 0 1 + (A 1 1 : ℂ) * M 1 1) -
        ((A 0 0 : ℂ) * M 0 1 + (A 0 1 : ℂ) * M 1 1) *
          conj ((A 1 0 : ℂ) * M 0 0 + (A 1 1 : ℂ) * M 1 0) =
      (A 0 0 * A 1 0 : ℝ) • (M 0 0 * conj (M 0 1) - M 0 1 * conj (M 0 0)) +
      (A 0 1 * A 1 1 : ℝ) • (M 1 0 * conj (M 1 1) - M 1 1 * conj (M 1 0)) +
      ((A 0 0 * A 1 1 : ℝ) • (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)) -
        (A 0 1 * A 1 0 : ℝ) • (M 1 1 * conj (M 0 0) - M 1 0 * conj (M 0 1))) := by
    simp only [map_add, map_mul, conj_ofReal, Complex.real_smul]
    push_cast; ring
  have hz1 : (M 0 0 * conj (M 0 1) - M 0 1 * conj (M 0 0)).re = 0 := by
    have := (Complex.conj_re (M 0 0 * conj (M 0 1))).symm
    simp only [map_mul, conj_conj, mul_comm] at this
    rw [sub_re, ← this, sub_self]
  have hz2 : (M 1 0 * conj (M 1 1) - M 1 1 * conj (M 1 0)).re = 0 := by
    have := (Complex.conj_re (M 1 0 * conj (M 1 1))).symm
    simp only [map_mul, conj_conj, mul_comm] at this
    rw [sub_re, ← this, sub_self]
  rw [hsplit]
  simp only [add_re, sub_re, Complex.smul_re, smul_eq_mul, hz1, hz2, mul_zero, zero_add]
  rw [h10, h11]; ring

/-- Right $\mathrm{GL}(2, \mathbb{R})$-invariance of `contactDegree` directly from the definition.
-/
@[simp] theorem contactDegree_mul_glRealToComplex (M : GL (Fin 2) ℂ) (A : GL (Fin 2) ℝ) :
    contactDegree (M * glRealToComplex A) = contactDegree M := by
  classical
  simp only [contactDegree, boundaryCircline_mul_glRealToComplex]

/-- Complex scalar invariance of `contactDegree` directly from the definition. -/
@[simp] theorem contactDegree_scalar_mul (u : ℂˣ) (M : GL (Fin 2) ℂ) :
    contactDegree (Matrix.GeneralLinearGroup.scalar (Fin 2) u * M) = contactDegree M := by
  classical
  simp only [contactDegree, boundaryCircline_scalar_mul]

/-- Full bi-invariance of `contactDegree` under complex scalars and the biaction of
$\mathrm{GL}_+(2, \mathbb{R})$ on non-automatrix endomatrices. -/
theorem contactDegree_scalar_glPlusReal_biorbit {M : GL (Fin 2) ℂ} (hM : IsEndomatrix M)
    (hnotAuto : ¬ IsAutomatrix M) (u : ℂˣ) {A B : GL (Fin 2) ℝ}
    (hA : A ∈ GLPlusReal) (hB : B ∈ GLPlusReal) :
    contactDegree
        (Matrix.GeneralLinearGroup.scalar (Fin 2) u * glRealToComplex A * M *
          glRealToComplex B) =
      contactDegree M := by
  have _ := hB
  rw [contactDegree_mul_glRealToComplex, mul_assoc, contactDegree_scalar_mul]
  have hA_endo := isEndomatrix_glRealToComplex_iff.mpr hA
  have hA_auto := isAutomatrix_glRealToComplex_of_mem_glPlusReal hA
  have hAM_endo : IsEndomatrix (glRealToComplex A * M) :=
    mem_endomatrixSubmonoid_iff.mp (EndomatrixSubmonoid.mul_mem
      (mem_endomatrixSubmonoid_iff.mpr hA_endo) (mem_endomatrixSubmonoid_iff.mpr hM))
  have hAM_notAuto : ¬ IsAutomatrix (glRealToComplex A * M) := fun hAM ↦ hnotAuto <| by
    have heq : M = (glRealToComplex A)⁻¹ * (glRealToComplex A * M) := by simp
    rw [heq]; exact hA_auto.inv.mul hAM
  have hdetA : 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det := mem_glPlusReal_iff.mp hA
  have hre : ((glRealToComplex A * M) 0 0 * conj ((glRealToComplex A * M) 1 1) -
      (glRealToComplex A * M) 0 1 * conj ((glRealToComplex A * M) 1 0)).re =
      (A : Matrix (Fin 2) (Fin 2) ℝ).det *
        (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)).re :=
    hermitianForm_glRealToComplex_mul_left A M
  rw [(contactDegree_eq_norm_det_div hAM_endo hAM_notAuto).2,
    (contactDegree_eq_norm_det_div hM hnotAuto).2,
    hre, Units.val_mul, Matrix.det_mul, det_glRealToComplex, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hdetA.le, mul_div_mul_left _ _ hdetA.ne']

end Papers.arxiv_2504_07617

end

end
