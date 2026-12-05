module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Matias Villagra,
   "Advanced Cutting-Plane Algorithms for ACOPF", arXiv:2510.21698 (v1),
   https://arxiv.org/abs/2510.21698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21698.SdpCuts

/-!
# Low-Dimensional Hermitian SDP Cuts: $2 \times 2$ Jabr Equivalence and $3 \times 3$ Robustness

Specialized $2 \times 2$ and $3 \times 3$ Hermitian SDP cut results building on
`Papers.arxiv_2510_21698.SdpCuts`, proved under standard Lean axioms:

1. **Equivalence of $2 \times 2$ eigen-cuts and Jabr outer-approximation cuts**: closed-form
   orthogonal projector characterization of `eigenCutMatrix (minEigenvector X₀)` on indefinite
   $2 \times 2$ Hermitian matrices `hermTwoByTwo vk0 vm0 c0 s0` and exact scaling equivalence with
   `jabrCutEval`.
2. **$3 \times 3$ Frobenius robustness bound, quantitative phasor approximation bound, sharpness,
   and counterexamples**:
   - Any `X₀ : Matrix.HermFrobenius (Fin 3)` with nonnegative trace has at most two negative
     eigenvalues (`card_neg_sortedEigenvalue_fin3_le_two`), and if `minEigenvalue X₀ > -ε`
     (`ε > 0`), its Frobenius distance to `ProperCone.hermPsdCone (Fin 3)` is at most `√2 * ε`
     (`infDist_hermPsdCone_fin3_le_sqrt_two_mul`).
   - Quantitative outer-product approximation criterion: if
     `‖X₀ - Matrix.HermFrobenius.outerSelf V‖ ≤ ‖V‖ ^ 2 / √3`, then `0 ≤ (X₀.toMatrix.trace).re`
     (`re_trace_nonneg_of_norm_sub_outerSelf_le`), yielding the `√2 * ε` bound
     (`infDist_hermPsdCone_fin3_le_sqrt_two_mul_of_norm_sub_outerSelf_le`).
   - Tightness of the constant `√2` (`exists_hermFrobenius_fin3_pos_trace_infDist_gt`) and
     negative-trace counterexamples exceeding `√2 * ε`
     (`exists_hermFrobenius_fin3_near_zero_gt_sqrt_two_mul`,
     `exists_unitPhasor_hermFrobenius_fin3_gt_sqrt_two_mul`).

## Source correspondence

Formalizes Remark IV.1 and Proposition IV.2 of `arXiv:2510.21698v1`:
- Remark IV.1 (`pscc2026.tex:807-809`): `hermTwoByTwo`, `jabrAlpha`, `jabrCutEval`,
  `not_posSemidef_hermTwoByTwo_iff`, `two_mul_jabrAlpha_mul_eigenCut_eq_jabrCutEval`,
  `eigenCut_hermTwoByTwo_nonneg_iff_jabrCutEval_nonneg`,
  `eigenCut_hermTwoByTwo_nonneg_iff_of_not_posSemidef`.
- Proposition IV.2 (`pscc2026.tex:841-847, 924`): `card_neg_sortedEigenvalue_fin3_le_two`,
  `infDist_hermPsdCone_fin3_le_sqrt_two_mul`, `re_trace_nonneg_of_norm_sub_outerSelf_le`,
  `infDist_hermPsdCone_fin3_le_sqrt_two_mul_of_norm_sub_outerSelf_le`,
  `exists_hermFrobenius_fin3_pos_trace_infDist_gt`,
  `exists_hermFrobenius_fin3_near_zero_gt_sqrt_two_mul`,
  `exists_unitPhasor_hermFrobenius_fin3_gt_sqrt_two_mul`.

## Formalization notes

In `arXiv:2510.21698v1`, Proposition IV.2 (`pscc2026.tex:841-847`) describes $X_0 \in \mathbb{H}^3$
informally as approximating an outer product $V V^*$ ($V \in \mathbb{C}^3$) and relies in its proof
(`pscc2026.tex:845`) on positivity of the trace of $X_0$ to conclude that $X_0$ has at most two
negative eigenvalues. Without an explicit trace condition such as $\mathrm{Re}\,\mathrm{tr}(X_0) \ge
0$ (which holds automatically in ACOPF principal submatrices with nonnegative squared voltage
magnitudes $v_k^{(2)} = X_{0,kk} \ge 0$, or under the quantitative Frobenius proximity bound
$\|X_0 - V V^*\|_F \le \|V\|_2^2 / \sqrt{3}$), a matrix $X_0 \in \mathbb{H}^3$ satisfying
$\lambda_3(X_0) > -\epsilon$ can have three negative eigenvalues and Frobenius distance up to
$\sqrt{3}\epsilon > \sqrt{2}\epsilon$ from $\mathbb{H}_+^3$, both arbitrarily close to $V V^*$ when
$V = 0$ (`exists_hermFrobenius_fin3_near_zero_gt_sqrt_two_mul`) and for unit-modulus phasors
$|V_k| = 1$ without a quantitative approximation bound
(`exists_unitPhasor_hermFrobenius_fin3_gt_sqrt_two_mul`). Making `0 ≤ (X₀.toMatrix.trace).re` (or
`‖X₀ - outerSelf V‖ ≤ ‖V‖ ^ 2 / √3`) explicit yields the sharp $\sqrt{2}\epsilon$ bound.
-/

@[expose] public section

namespace Papers.arxiv_2510_21698

open scoped ComplexConjugate ComplexOrder Matrix

private lemma star_dotProduct_eq_inner' {B : Type*} [Fintype B] (u v : EuclideanSpace ℂ B) :
    star u.ofLp ⬝ᵥ v.ofLp = inner ℂ u v := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]

private lemma star_dotProduct_self' {B : Type*} [Fintype B] (q : EuclideanSpace ℂ B) :
    star q.ofLp ⬝ᵥ q.ofLp = (‖q‖ : ℂ) ^ 2 := by
  rw [star_dotProduct_eq_inner', inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]

private lemma mulVec_eigenCutMatrix' {B : Type*} [Fintype B] (q v : EuclideanSpace ℂ B) :
    (eigenCutMatrix q).toMatrix *ᵥ v.ofLp = (inner ℂ q v) • q.ofLp := by
  ext k
  simp only [toMatrix_eigenCutMatrix, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma inner_eigenCutMatrix_eigenCutMatrix' {B : Type*} [Fintype B]
    (u v : EuclideanSpace ℂ B) :
    inner ℝ (eigenCutMatrix u) (eigenCutMatrix v) = ‖inner ℂ u v‖ ^ 2 := by
  rw [eigenCut_eq_re_quadForm, mulVec_eigenCutMatrix', dotProduct_smul,
    star_dotProduct_eq_inner', smul_eq_mul, ← inner_conj_symm v u, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-! ### Equivalence of $2 \times 2$ eigen-cuts and Jabr outer-approximation cuts -/

/-- Canonical $2 \times 2$ Hermitian matrix with real diagonal `(vk, vm)` and complex off-diagonal
`(c + i s, c - i s)` in `Matrix.HermFrobenius (Fin 2)`. -/
def hermTwoByTwo (vk vm c s : ℝ) : Matrix.HermFrobenius (Fin 2) :=
  Matrix.HermFrobenius.ofIsHermitian
    !![(vk : ℂ), (⟨c, s⟩ : ℂ); (⟨c, -s⟩ : ℂ), (vm : ℂ)] <| by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

@[simp, grind =] lemma toMatrix_hermTwoByTwo_zero_zero (vk vm c s : ℝ) :
    (hermTwoByTwo vk vm c s).toMatrix 0 0 = vk := rfl
@[simp, grind =] lemma toMatrix_hermTwoByTwo_zero_one (vk vm c s : ℝ) :
    (hermTwoByTwo vk vm c s).toMatrix 0 1 = ⟨c, s⟩ := rfl
@[simp, grind =] lemma toMatrix_hermTwoByTwo_one_zero (vk vm c s : ℝ) :
    (hermTwoByTwo vk vm c s).toMatrix 1 0 = ⟨c, -s⟩ := rfl
@[simp, grind =] lemma toMatrix_hermTwoByTwo_one_one (vk vm c s : ℝ) :
    (hermTwoByTwo vk vm c s).toMatrix 1 1 = vm := rfl

/-- Real Frobenius inner product of two `hermTwoByTwo` matrices. -/
theorem inner_hermTwoByTwo (vk1 vm1 c1 s1 vk2 vm2 c2 s2 : ℝ) :
    inner ℝ (hermTwoByTwo vk1 vm1 c1 s1) (hermTwoByTwo vk2 vm2 c2 s2) =
      vk1 * vk2 + vm1 * vm2 + 2 * c1 * c2 + 2 * s1 * s2 := by
  rw [Matrix.HermFrobenius.inner_eq_re_sum, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, toMatrix_hermTwoByTwo_zero_zero, toMatrix_hermTwoByTwo_zero_one,
    toMatrix_hermTwoByTwo_one_zero, toMatrix_hermTwoByTwo_one_one,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Sylvester–Jabr characterization of positive semidefiniteness for `hermTwoByTwo vk vm c s`. -/
theorem posSemidef_hermTwoByTwo_iff (vk vm c s : ℝ) :
    (hermTwoByTwo vk vm c s).toMatrix.PosSemidef ↔
      0 ≤ vk ∧ 0 ≤ vm ∧ c ^ 2 + s ^ 2 ≤ vk * vm := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hvk, hvm, hdet⟩ ↦ ?_⟩
  · have h0 := h.re_dotProduct_nonneg ![1, 0]
    simpa [Fin.sum_univ_two, Matrix.mulVec, dotProduct] using h0
  · have h1 := h.re_dotProduct_nonneg ![0, 1]
    simpa [Fin.sum_univ_two, Matrix.mulVec, dotProduct] using h1
  · have hdet := (RCLike.nonneg_iff.mp h.det_nonneg).1
    rw [Matrix.det_fin_two] at hdet
    simp only [toMatrix_hermTwoByTwo_zero_zero, toMatrix_hermTwoByTwo_zero_one,
      toMatrix_hermTwoByTwo_one_zero, toMatrix_hermTwoByTwo_one_one, RCLike.re_eq_complex_re,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hdet
    linarith
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hermTwoByTwo vk vm c s).isHermitian_toMatrix fun x ↦ ?_
    rw [RCLike.nonneg_iff, RCLike.re_eq_complex_re]
    refine ⟨?_, (hermTwoByTwo vk vm c s).isHermitian_toMatrix.im_star_dotProduct_mulVec_self x⟩
    have hexp : (star x ⬝ᵥ ((hermTwoByTwo vk vm c s).toMatrix *ᵥ x)).re =
        vk * ((x 0).re ^ 2 + (x 0).im ^ 2) + vm * ((x 1).re ^ 2 + (x 1).im ^ 2) +
          2 * c * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
          2 * s * ((x 0).im * (x 1).re - (x 0).re * (x 1).im) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
        toMatrix_hermTwoByTwo_zero_zero, toMatrix_hermTwoByTwo_zero_one,
        toMatrix_hermTwoByTwo_one_zero, toMatrix_hermTwoByTwo_one_one, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hexp]
    rcases eq_or_lt_of_le hvk with rfl | hvk_pos
    · have hc0 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg s]
      have hs0 : s = 0 := by nlinarith [sq_nonneg c, sq_nonneg s]
      subst hc0; subst hs0
      nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
    · have hsos : 0 ≤ vk * (vk * ((x 0).re ^ 2 + (x 0).im ^ 2) +
          vm * ((x 1).re ^ 2 + (x 1).im ^ 2) +
          2 * c * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
          2 * s * ((x 0).im * (x 1).re - (x 0).re * (x 1).im)) := by
        have hid : vk * (vk * ((x 0).re ^ 2 + (x 0).im ^ 2) +
            vm * ((x 1).re ^ 2 + (x 1).im ^ 2) +
            2 * c * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
            2 * s * ((x 0).im * (x 1).re - (x 0).re * (x 1).im)) =
            (vk * (x 0).re + c * (x 1).re - s * (x 1).im) ^ 2 +
              (vk * (x 0).im + c * (x 1).im + s * (x 1).re) ^ 2 +
              (vk * vm - c ^ 2 - s ^ 2) * ((x 1).re ^ 2 + (x 1).im ^ 2) := by ring
        rw [hid]
        nlinarith [sq_nonneg (vk * (x 0).re + c * (x 1).re - s * (x 1).im),
          sq_nonneg (vk * (x 0).im + c * (x 1).im + s * (x 1).re),
          mul_nonneg (show 0 ≤ vk * vm - c ^ 2 - s ^ 2 by linarith)
            (add_nonneg (sq_nonneg (x 1).re) (sq_nonneg (x 1).im))]
      exact nonneg_of_mul_nonneg_right hsos hvk_pos

/-- Under nonnegative diagonal entries `0 ≤ vk0` and `0 ≤ vm0`, `hermTwoByTwo vk0 vm0 c0 s0` fails
to be positive semidefinite if and only if the Jabr SOC inequality `c0^2 + s0^2 ≤ vk0 * vm0` is
violated. -/
theorem not_posSemidef_hermTwoByTwo_iff {vk0 vm0 c0 s0 : ℝ} (hvk0 : 0 ≤ vk0) (hvm0 : 0 ≤ vm0) :
    ¬ (hermTwoByTwo vk0 vm0 c0 s0).toMatrix.PosSemidef ↔ vk0 * vm0 < c0 ^ 2 + s0 ^ 2 := by
  rw [posSemidef_hermTwoByTwo_iff]
  constructor
  · intro h; push Not at h; exact h hvk0 hvm0
  · intro hlt ⟨_, _, hle⟩; linarith

/-- Whenever `vk0 * vm0 < c0 ^ 2 + s0 ^ 2`, `hermTwoByTwo vk0 vm0 c0 s0` is not positive
semidefinite. -/
theorem not_posSemidef_hermTwoByTwo {vk0 vm0 c0 s0 : ℝ} (hviol : vk0 * vm0 < c0 ^ 2 + s0 ^ 2) :
    ¬ (hermTwoByTwo vk0 vm0 c0 s0).toMatrix.PosSemidef := by
  rw [posSemidef_hermTwoByTwo_iff]
  rintro ⟨_, _, hle⟩; linarith

/-- Spectral discriminant $\alpha = \sqrt{(v_k^0 - v_m^0)^2 + 4((c_{km}^0)^2 + (s_{km}^0)^2)}$
of a $2 \times 2$ branch Hermitian submatrix. -/
noncomputable def jabrAlpha (vk0 vm0 c0 s0 : ℝ) : ℝ :=
  Real.sqrt ((vk0 - vm0) ^ 2 + 4 * (c0 ^ 2 + s0 ^ 2))

/-- Definitional formula for `jabrAlpha`. -/
lemma jabrAlpha_def (vk0 vm0 c0 s0 : ℝ) :
    jabrAlpha vk0 vm0 c0 s0 = Real.sqrt ((vk0 - vm0) ^ 2 + 4 * (c0 ^ 2 + s0 ^ 2)) := rfl

/-- Standard Jabr linear outer-approximation cut functional evaluated at `(vk, vm, c, s)` around a
violated point `(vk0, vm0, c0, s0)`. -/
noncomputable def jabrCutEval (vk0 vm0 c0 s0 vk vm c s : ℝ) : ℝ :=
  (jabrAlpha vk0 vm0 c0 s0 - (vk0 - vm0)) * vk +
    (jabrAlpha vk0 vm0 c0 s0 + (vk0 - vm0)) * vm - 4 * c0 * c - 4 * s0 * s

/-- Definitional formula for `jabrCutEval`. -/
lemma jabrCutEval_def (vk0 vm0 c0 s0 vk vm c s : ℝ) :
    jabrCutEval vk0 vm0 c0 s0 vk vm c s =
      (jabrAlpha vk0 vm0 c0 s0 - (vk0 - vm0)) * vk +
        (jabrAlpha vk0 vm0 c0 s0 + (vk0 - vm0)) * vm - 4 * c0 * c - 4 * s0 * s := rfl

/-- Strict positivity of `jabrAlpha vk0 vm0 c0 s0` whenever `vk0 * vm0 < c0 ^ 2 + s0 ^ 2`. -/
theorem jabrAlpha_pos {vk0 vm0 c0 s0 : ℝ} (hviol : vk0 * vm0 < c0 ^ 2 + s0 ^ 2) :
    0 < jabrAlpha vk0 vm0 c0 s0 := by
  rw [jabrAlpha_def, Real.sqrt_pos]
  have hid : (vk0 - vm0) ^ 2 + 4 * (c0 ^ 2 + s0 ^ 2) =
      (vk0 + vm0) ^ 2 + 4 * (c0 ^ 2 + s0 ^ 2 - vk0 * vm0) := by ring
  rw [hid]
  nlinarith [sq_nonneg (vk0 + vm0)]

private lemma eigenCutMatrix_minEigenvector_hermTwoByTwo_eq {vk0 vm0 c0 s0 : ℝ}
    (hviol : vk0 * vm0 < c0 ^ 2 + s0 ^ 2) :
    let α := jabrAlpha vk0 vm0 c0 s0
    let δ := vk0 - vm0
    eigenCutMatrix (minEigenvector (hermTwoByTwo vk0 vm0 c0 s0)) =
      (1 / (2 * α)) • hermTwoByTwo (α - δ) (α + δ) (-2 * c0) (-2 * s0) := by
  intro α δ
  let X₀ := hermTwoByTwo vk0 vm0 c0 s0
  have hα : 0 < α := jabrAlpha_pos hviol
  have hα_ne : α ≠ 0 := hα.ne'
  have hα_sq : α ^ 2 = δ ^ 2 + 4 * (c0 ^ 2 + s0 ^ 2) := by
    have hpos : 0 ≤ δ ^ 2 + 4 * (c0 ^ 2 + s0 ^ 2) := by positivity
    exact Real.sq_sqrt hpos
  let M : Matrix.HermFrobenius (Fin 2) := hermTwoByTwo (α - δ) (α + δ) (-2 * c0) (-2 * s0)
  let P : Matrix.HermFrobenius (Fin 2) := (1 / (2 * α)) • M
  have hPP : P.toMatrix * P.toMatrix = P.toMatrix := by
    have hMM : M.toMatrix * M.toMatrix = (2 * α) • M.toMatrix := by
      rw [← Matrix.ext_iff, Fin.forall_fin_two]
      simp only [Fin.forall_fin_two, Fin.isValue, M, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, toMatrix_hermTwoByTwo_zero_zero, toMatrix_hermTwoByTwo_zero_one,
        toMatrix_hermTwoByTwo_one_zero, toMatrix_hermTwoByTwo_one_one, Complex.real_smul]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        (apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im] <;>
          nlinarith [hα_sq])
    simp only [P, map_smul, Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul]
    have hmul : 1 / (2 * α) * (1 / (2 * α) * (2 * α)) = 1 / (2 * α) := by
      field_simp [hα_ne]
    rw [hmul]
  have hP_norm_sq : ‖P‖ ^ 2 = 1 := by
    rw [Matrix.HermFrobenius.norm_sq_eq_re_trace_sq, hPP]
    have htrM : (M.toMatrix.trace).re = 2 * α := by
      simp only [M, Matrix.trace, Fin.sum_univ_two, Fin.isValue, Matrix.diag_apply,
        toMatrix_hermTwoByTwo_zero_zero, toMatrix_hermTwoByTwo_one_one, Complex.add_re,
        Complex.ofReal_re]
      ring
    simp only [P, map_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, htrM]
    field_simp [hα_ne]
  let lmin : ℝ := (vk0 + vm0 - α) / 2
  have hshift : X₀.toMatrix - (lmin : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (α : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.toMatrix) := by
    have h1 : (α : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.toMatrix) =
        (1 / 2 : ℝ) • ((2 * α) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M.toMatrix) := by
      ext i j
      apply Complex.ext <;>
        simp only [P, map_smul, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
          smul_eq_mul, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero] <;>
        field_simp [hα_ne]
    rw [h1, ← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Fin.isValue, X₀, M, δ, lmin, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne, toMatrix_hermTwoByTwo_zero_zero, toMatrix_hermTwoByTwo_zero_one,
      toMatrix_hermTwoByTwo_one_zero, toMatrix_hermTwoByTwo_one_one, Complex.real_smul,
      smul_eq_mul]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      (apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
          Complex.ofReal_re, Complex.ofReal_im] <;>
        ring)
  have hIdSubP_psd : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.toMatrix).PosSemidef := by
    have hsq : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.toMatrix)ᴴ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.toMatrix) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) - P.toMatrix := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, P.conjTranspose_toMatrix,
        mul_sub, sub_mul, mul_one, one_mul, hPP]
      abel
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hle_min : lmin ≤ minEigenvalue X₀ := by
    let q := minEigenvector X₀
    have hnn := (hIdSubP_psd.smul hα.le).re_dotProduct_nonneg q.ofLp
    have hsmul : α • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.toMatrix) =
        (α : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.toMatrix) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul, ← hshift, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      mulVec_minEigenvector, ← sub_smul, dotProduct_smul, star_dotProduct_self',
      norm_minEigenvector] at hnn
    have hsub : 0 ≤ minEigenvalue X₀ - lmin := by simpa using hnn
    linarith
  have hmin_le : minEigenvalue X₀ ≤ lmin := by
    have hPne : P.toMatrix ≠ 0 := by
      intro h0
      have hp0 : P = 0 := Matrix.HermFrobenius.toMatrix_eq_zero_iff.mp h0
      rw [hp0, norm_zero] at hP_norm_sq; norm_num at hP_norm_sq
    obtain ⟨i₀, j₀, hij⟩ : ∃ i j : Fin 2, P.toMatrix i j ≠ 0 := by
      by_contra! hall; exact hPne (Matrix.ext hall)
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun i ↦ P.toMatrix i j₀)
    have hv_ne : v ≠ 0 := by
      intro hv0
      exact hij (congrFun (congrArg WithLp.ofLp hv0) i₀)
    have hPv : P.toMatrix *ᵥ v.ofLp = v.ofLp := by
      ext i
      have hmul := congrFun (congrFun hPP i) j₀
      simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmul
    have hXv : X₀.toMatrix *ᵥ v.ofLp = (lmin : ℂ) • v.ofLp := by
      have hsub0 : (X₀.toMatrix - (lmin : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v.ofLp = 0 := by
        rw [hshift, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hPv, sub_self,
          smul_zero]
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub0
    have hnorm_v : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : EuclideanSpace ℂ (Fin 2) := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_v.le), inv_mul_cancel₀ hnorm_v.ne']
    have hray := minEigenvalue_le_eigenCut X₀ hu_norm
    rw [eigenCut_eq_re_quadForm] at hray
    have hu_quad : (star u.ofLp ⬝ᵥ (X₀.toMatrix *ᵥ u.ofLp)).re = lmin := by
      have huv : u.ofLp = ((‖v‖⁻¹ : ℝ) : ℂ) • v.ofLp := by
        ext i; simp [u, Complex.real_smul]
      rw [huv, Matrix.mulVec_smul, hXv, star_smul, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, star_dotProduct_self']
      have hcalc : (star ((‖v‖⁻¹ : ℝ) : ℂ) * (((‖v‖⁻¹ : ℝ) : ℂ) *
          ((lmin : ℂ) * ((‖v‖ : ℂ) ^ 2)))).re = lmin := by
        simp only [RCLike.star_def, Complex.conj_ofReal]
        norm_cast
        field_simp [hnorm_v.ne']
      simpa [smul_eq_mul, mul_assoc] using hcalc
    rwa [hu_quad] at hray
  have hlmin_eq : minEigenvalue X₀ = lmin := le_antisymm hmin_le hle_min
  let q := minEigenvector X₀
  have hPq : P.toMatrix *ᵥ q.ofLp = q.ofLp := by
    have h0 : (X₀.toMatrix - (lmin : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ q.ofLp = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, mulVec_minEigenvector,
        hlmin_eq, sub_self]
    rw [hshift, Matrix.smul_mulVec] at h0
    have h1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P.toMatrix) *ᵥ q.ofLp = 0 :=
      (smul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hα_ne)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
    exact h1.symm
  have hinner_Pq : inner ℝ (eigenCutMatrix q) P = 1 := by
    rw [eigenCut_eq_re_quadForm, hPq, star_dotProduct_self', norm_minEigenvector]
    simp
  have hq_norm_sq : ‖eigenCutMatrix q‖ ^ 2 = 1 := by
    rw [norm_eigenCutMatrix_of_norm_eq_one (norm_minEigenvector X₀), one_pow]
  have hdiff_zero : ‖eigenCutMatrix q - P‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hq_norm_sq, hinner_Pq, hP_norm_sq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))

/-- Scaling identity identifying the $2 \times 2$ minimum-eigenvector cut on `hermTwoByTwo` with
`jabrCutEval`: multiplying the eigen-cut inner product by `2 * jabrAlpha vk0 vm0 c0 s0` recovers
`jabrCutEval` identically. -/
theorem two_mul_jabrAlpha_mul_eigenCut_eq_jabrCutEval {vk0 vm0 c0 s0 : ℝ}
    (hviol : vk0 * vm0 < c0 ^ 2 + s0 ^ 2) (vk vm c s : ℝ) :
    2 * jabrAlpha vk0 vm0 c0 s0 *
      inner ℝ (eigenCutMatrix (minEigenvector (hermTwoByTwo vk0 vm0 c0 s0)))
        (hermTwoByTwo vk vm c s) =
      jabrCutEval vk0 vm0 c0 s0 vk vm c s := by
  have hα_ne : jabrAlpha vk0 vm0 c0 s0 ≠ 0 := (jabrAlpha_pos hviol).ne'
  rw [eigenCutMatrix_minEigenvector_hermTwoByTwo_eq hviol, inner_smul_left, RCLike.conj_to_real,
    inner_hermTwoByTwo, jabrCutEval_def]
  field_simp [hα_ne]
  ring

/-- Equivalence between the $2 \times 2$ minimum-eigenvector SDP cut and the standard Jabr linear
outer-approximation cut whenever `vk0 * vm0 < c0 ^ 2 + s0 ^ 2`. -/
theorem eigenCut_hermTwoByTwo_nonneg_iff_jabrCutEval_nonneg {vk0 vm0 c0 s0 : ℝ}
    (hviol : vk0 * vm0 < c0 ^ 2 + s0 ^ 2) (vk vm c s : ℝ) :
    0 ≤ inner ℝ (eigenCutMatrix (minEigenvector (hermTwoByTwo vk0 vm0 c0 s0)))
        (hermTwoByTwo vk vm c s) ↔
      0 ≤ jabrCutEval vk0 vm0 c0 s0 vk vm c s := by
  have h2α : 0 < 2 * jabrAlpha vk0 vm0 c0 s0 := mul_pos two_pos (jabrAlpha_pos hviol)
  rw [← two_mul_jabrAlpha_mul_eigenCut_eq_jabrCutEval hviol, mul_nonneg_iff_of_pos_left h2α]

/-- Equivalence between the $2 \times 2$ minimum-eigenvector SDP cut and the standard Jabr linear
outer-approximation cut for any non-PSD `hermTwoByTwo vk0 vm0 c0 s0` with nonnegative diagonal. -/
theorem eigenCut_hermTwoByTwo_nonneg_iff_of_not_posSemidef {vk0 vm0 c0 s0 : ℝ}
    (hvk0 : 0 ≤ vk0) (hvm0 : 0 ≤ vm0)
    (hnot : ¬ (hermTwoByTwo vk0 vm0 c0 s0).toMatrix.PosSemidef) (vk vm c s : ℝ) :
    0 ≤ inner ℝ (eigenCutMatrix (minEigenvector (hermTwoByTwo vk0 vm0 c0 s0)))
        (hermTwoByTwo vk vm c s) ↔
      0 ≤ jabrCutEval vk0 vm0 c0 s0 vk vm c s :=
  eigenCut_hermTwoByTwo_nonneg_iff_jabrCutEval_nonneg
    ((not_posSemidef_hermTwoByTwo_iff hvk0 hvm0).mp hnot) vk vm c s

/-! ### $3 \times 3$ Frobenius robustness bound, phasor proximity criterion, and sharpness -/

/-- A `3 × 3` Hermitian matrix with nonnegative trace has at most two strictly negative
eigenvalues. -/
theorem card_neg_sortedEigenvalue_fin3_le_two {X₀ : Matrix.HermFrobenius (Fin 3)}
    (htr : 0 ≤ (X₀.toMatrix.trace).re) :
    (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin 3)) ↦ sortedEigenvalue X₀ i < 0)).card ≤ 2 := by
  classical
  let i0 : Fin (Fintype.card (Fin 3)) := ⟨0, by decide⟩
  let i1 : Fin (Fintype.card (Fin 3)) := ⟨1, by decide⟩
  let i2 : Fin (Fintype.card (Fin 3)) := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))) = {i0, i1, i2} := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by simpa using hk
    interval_cases k <;> simp [i0, i1, i2, Fin.ext_iff]
  have htr_sum : (X₀.toMatrix.trace).re =
      sortedEigenvalue X₀ i0 + sortedEigenvalue X₀ i1 + sortedEigenvalue X₀ i2 := by
    rw [re_trace_eq_sum_sortedEigenvalue, huniv]
    have h01_ne : i0 ≠ i1 := by decide
    have h02_ne : i0 ≠ i2 := by decide
    have h12_ne : i1 ≠ i2 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton, h01_ne, h02_ne, h12_ne, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    ring
  have h01 : sortedEigenvalue X₀ i1 ≤ sortedEigenvalue X₀ i0 :=
    sortedEigenvalue_antitone X₀ (by decide)
  have h02 : sortedEigenvalue X₀ i2 ≤ sortedEigenvalue X₀ i0 :=
    sortedEigenvalue_antitone X₀ (by decide)
  have h0_nonneg : 0 ≤ sortedEigenvalue X₀ i0 := by linarith
  have hsub : Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin 3)) ↦ sortedEigenvalue X₀ i < 0) ⊆
      ({i1, i2} : Finset (Fin (Fintype.card (Fin 3)))) := by
    intro i hi
    have hlt : sortedEigenvalue X₀ i < 0 := (Finset.mem_filter.mp hi).2
    have hmem : i ∈ ({i0, i1, i2} : Finset (Fin (Fintype.card (Fin 3)))) := by
      rw [← huniv]; exact Finset.mem_univ i
    rcases Finset.mem_insert.mp hmem with rfl | hmem1
    · exfalso; linarith
    · exact hmem1
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- For any `3 × 3` Hermitian matrix `X₀` with nonnegative trace and smallest eigenvalue strictly
above `-ε` (`ε > 0`), the Frobenius distance from `X₀` to `ProperCone.hermPsdCone (Fin 3)` is at
most `Real.sqrt 2 * ε`. -/
theorem infDist_hermPsdCone_fin3_le_sqrt_two_mul {X₀ : Matrix.HermFrobenius (Fin 3)} {ε : ℝ}
    (hε : 0 < ε) (htr : 0 ≤ (X₀.toMatrix.trace).re) (hmin : -ε < minEigenvalue X₀) :
    Metric.infDist X₀ (ProperCone.hermPsdCone (Fin 3) : Set (Matrix.HermFrobenius (Fin 3))) ≤
      Real.sqrt 2 * ε := by
  classical
  set S := Finset.univ.filter
    (fun i : Fin (Fintype.card (Fin 3)) ↦ sortedEigenvalue X₀ i < 0)
  have hcard : S.card ≤ 2 := card_neg_sortedEigenvalue_fin3_le_two htr
  have hterm : ∀ i ∈ S, (sortedEigenvalue X₀ i) ^ 2 ≤ ε ^ 2 := by
    intro i hi
    have hlt : sortedEigenvalue X₀ i < 0 := (Finset.mem_filter.mp hi).2
    have hge : -ε < sortedEigenvalue X₀ i := hmin.trans_le (minEigenvalue_le_sortedEigenvalue X₀ i)
    nlinarith
  have hsum_le : ∑ i ∈ S, (sortedEigenvalue X₀ i) ^ 2 ≤ 2 * ε ^ 2 := by
    calc ∑ i ∈ S, (sortedEigenvalue X₀ i) ^ 2
        ≤ ∑ _i ∈ S, ε ^ 2 := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * ε ^ 2 := by simp
      _ ≤ 2 * ε ^ 2 := by
          have hcardR : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcardR (sq_nonneg ε)
  rw [infDist_hermPsdCone_eq_sqrt_sum_neg_sq]
  calc Real.sqrt (∑ i ∈ S, (sortedEigenvalue X₀ i) ^ 2)
      ≤ Real.sqrt (2 * ε ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt 2 * Real.sqrt (ε ^ 2) := Real.sqrt_mul zero_le_two (ε ^ 2)
    _ = Real.sqrt 2 * ε := by rw [Real.sqrt_sq hε.le]

/-- Quantitative outer-product approximation criterion for nonnegative trace in dimension `3`:
if `X₀` lies within Frobenius distance `‖V‖ ^ 2 / Real.sqrt 3` of
`Matrix.HermFrobenius.outerSelf V`, then `0 ≤ (X₀.toMatrix.trace).re`. -/
theorem re_trace_nonneg_of_norm_sub_outerSelf_le {V : EuclideanSpace ℂ (Fin 3)}
    {X₀ : Matrix.HermFrobenius (Fin 3)}
    (happrox : ‖X₀ - Matrix.HermFrobenius.outerSelf V‖ ≤ ‖V‖ ^ 2 / Real.sqrt 3) :
    0 ≤ (X₀.toMatrix.trace).re := by
  let I3 : Matrix.HermFrobenius (Fin 3) :=
    Matrix.HermFrobenius.ofIsHermitian (1 : Matrix (Fin 3) (Fin 3) ℂ) Matrix.isHermitian_one
  have hinner_trace : ∀ Y : Matrix.HermFrobenius (Fin 3), inner ℝ I3 Y = (Y.toMatrix.trace).re := by
    intro Y
    rw [Matrix.HermFrobenius.inner_eq_re_sum]
    simp only [I3, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.one_apply, Matrix.trace,
      Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hI3_norm : ‖I3‖ = Real.sqrt 3 := by
    have hsq : ‖I3‖ ^ 2 = 3 := by
      rw [← real_inner_self_eq_norm_sq, hinner_trace]
      simp [I3, Matrix.trace]
    rw [← Real.sqrt_sq (norm_nonneg I3), hsq]
  have houter_trace : ((Matrix.HermFrobenius.outerSelf V).toMatrix.trace).re = ‖V‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.trace, Matrix.diag_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.re_sum,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcs : ‖V‖ ^ 2 - (X₀.toMatrix.trace).re ≤ ‖V‖ ^ 2 := by
    calc ‖V‖ ^ 2 - (X₀.toMatrix.trace).re
        = inner ℝ I3 (Matrix.HermFrobenius.outerSelf V) - inner ℝ I3 X₀ := by
          rw [hinner_trace, hinner_trace, houter_trace]
      _ = inner ℝ I3 (Matrix.HermFrobenius.outerSelf V - X₀) := (inner_sub_right _ _ _).symm
      _ ≤ ‖I3‖ * ‖Matrix.HermFrobenius.outerSelf V - X₀‖ := real_inner_le_norm _ _
      _ = Real.sqrt 3 * ‖X₀ - Matrix.HermFrobenius.outerSelf V‖ := by
          rw [hI3_norm, norm_sub_rev]
      _ ≤ Real.sqrt 3 * (‖V‖ ^ 2 / Real.sqrt 3) :=
          mul_le_mul_of_nonneg_left happrox hsqrt3_pos.le
      _ = ‖V‖ ^ 2 := mul_div_cancel₀ _ hsqrt3_pos.ne'
  linarith

/-- Quantitative $3 \times 3$ Frobenius robustness bound under outer-product proximity: if `X₀`
approximates `Matrix.HermFrobenius.outerSelf V` within `‖V‖ ^ 2 / Real.sqrt 3` in Frobenius norm
and satisfies `-ε < minEigenvalue X₀` (`ε > 0`), then its Frobenius distance to
`ProperCone.hermPsdCone (Fin 3)` is at most `Real.sqrt 2 * ε`. -/
theorem infDist_hermPsdCone_fin3_le_sqrt_two_mul_of_norm_sub_outerSelf_le
    {V : EuclideanSpace ℂ (Fin 3)} {X₀ : Matrix.HermFrobenius (Fin 3)} {ε : ℝ} (hε : 0 < ε)
    (happrox : ‖X₀ - Matrix.HermFrobenius.outerSelf V‖ ≤ ‖V‖ ^ 2 / Real.sqrt 3)
    (hmin : -ε < minEigenvalue X₀) :
    Metric.infDist X₀ (ProperCone.hermPsdCone (Fin 3) : Set (Matrix.HermFrobenius (Fin 3))) ≤
      Real.sqrt 2 * ε :=
  infDist_hermPsdCone_fin3_le_sqrt_two_mul hε
    (re_trace_nonneg_of_norm_sub_outerSelf_le happrox) hmin

private lemma sortedEigenvalue_smul_one {B : Type*} [Fintype B] [DecidableEq B] (c : ℝ)
    (i : Fin (Fintype.card B)) :
    sortedEigenvalue (c • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one) i = c := by
  let X₀ : Matrix.HermFrobenius B :=
    c • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
  let q := sortedEigenvector X₀ i
  have h1 : inner ℝ (eigenCutMatrix q) X₀ = sortedEigenvalue X₀ i := by
    rw [eigenCut_eq_re_quadForm, mulVec_sortedEigenvector, dotProduct_smul]
    change (↑(sortedEigenvalue X₀ i) • (star q.ofLp ⬝ᵥ q.ofLp)).re = sortedEigenvalue X₀ i
    rw [star_dotProduct_self']
    simp [q]
  have h2 : inner ℝ (eigenCutMatrix q) X₀ = c := by
    rw [eigenCut_eq_re_quadForm]
    simp only [X₀, map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.smul_mulVec,
      Matrix.one_mulVec, Complex.real_smul, dotProduct_smul, star_dotProduct_self']
    simp [q]
  exact h1.symm.trans h2

/-- Without a nonnegative-trace hypothesis, for every `ε > 0` there exists a `3 × 3` Hermitian
matrix `X₀` within entrywise distance `(9 / 10) * ε` of `0 = V V^*` (`V = 0`) satisfying
`-ε < minEigenvalue X₀` whose Frobenius distance to `ProperCone.hermPsdCone (Fin 3)` strictly
exceeds `Real.sqrt 2 * ε`. -/
theorem exists_hermFrobenius_fin3_near_zero_gt_sqrt_two_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : Matrix.HermFrobenius (Fin 3),
      -ε < minEigenvalue X₀ ∧
      (∀ i j, ‖X₀.toMatrix i j -
        Matrix.vecMulVec (0 : Fin 3 → ℂ) (star (0 : Fin 3 → ℂ)) i j‖ ≤ (9 / 10) * ε) ∧
      Real.sqrt 2 * ε <
        Metric.infDist X₀
          (ProperCone.hermPsdCone (Fin 3) : Set (Matrix.HermFrobenius (Fin 3))) := by
  let c : ℝ := -((9 / 10) * ε)
  let X₀ : Matrix.HermFrobenius (Fin 3) :=
    c • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
  refine ⟨X₀, ?_, ?_, ?_⟩
  · rw [minEigenvalue_def, sortedEigenvalue_smul_one]
    dsimp [c]; linarith
  · intro i j
    simp only [X₀, c, map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.smul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul, sub_zero]
    split_ifs
    · rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    · rw [smul_zero, norm_zero]; positivity
  · have hc_neg : c < 0 := by dsimp [c]; linarith
    have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card (Fin 3)) ↦
        sortedEigenvalue X₀ i < 0) = Finset.univ := by
      ext i
      simp [X₀, sortedEigenvalue_smul_one, hc_neg]
    rw [infDist_hermPsdCone_eq_sqrt_sum_neg_sq, hfilt]
    have hsum : (∑ i : Fin (Fintype.card (Fin 3)), (sortedEigenvalue X₀ i) ^ 2) =
        (243 / 100) * ε ^ 2 := by
      simp only [X₀, sortedEigenvalue_smul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp [c]; ring
    rw [hsum]
    have hlhs : Real.sqrt 2 * ε = Real.sqrt (2 * ε ^ 2) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hε.le]
    rw [hlhs]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hε])

/-- Even with unit-modulus complex voltage phasors `‖V k‖ = 1`, without an explicit trace condition
or quantitative approximation bound on `X₀`, there exist `V : Fin 3 → ℂ`,
`X₀ : Matrix.HermFrobenius (Fin 3)`, and `ε > 0` satisfying `-ε < minEigenvalue X₀` while
`Metric.infDist X₀ (ProperCone.hermPsdCone (Fin 3)) > Real.sqrt 2 * ε`. -/
theorem exists_unitPhasor_hermFrobenius_fin3_gt_sqrt_two_mul :
    ∃ (V : Fin 3 → ℂ) (X₀ : Matrix.HermFrobenius (Fin 3)) (ε : ℝ),
      (∀ k, ‖V k‖ = 1) ∧ 0 < ε ∧ -ε < minEigenvalue X₀ ∧
      Real.sqrt 2 * ε <
        Metric.infDist X₀
          (ProperCone.hermPsdCone (Fin 3) : Set (Matrix.HermFrobenius (Fin 3))) := by
  obtain ⟨X₀, hmin, _, hdist⟩ := exists_hermFrobenius_fin3_near_zero_gt_sqrt_two_mul zero_lt_one
  exact ⟨fun _ ↦ 1, X₀, 1, fun _ ↦ norm_one, zero_lt_one, hmin, hdist⟩

/-- Tightness of the constant `Real.sqrt 2` in `infDist_hermPsdCone_fin3_le_sqrt_two_mul`: for
every `r < Real.sqrt 2` and `ε > 0`, there exists a genuinely indefinite `3 × 3` Hermitian matrix
`X₀` with strictly positive trace and `-ε < minEigenvalue X₀` whose Frobenius distance to
`ProperCone.hermPsdCone (Fin 3)` strictly exceeds `r * ε`. -/
theorem exists_hermFrobenius_fin3_pos_trace_infDist_gt {r ε : ℝ}
    (hr : r < Real.sqrt 2) (hε : 0 < ε) :
    ∃ X₀ : Matrix.HermFrobenius (Fin 3),
      0 < (X₀.toMatrix.trace).re ∧ ¬ X₀.toMatrix.PosSemidef ∧ -ε < minEigenvalue X₀ ∧
      r * ε <
        Metric.infDist X₀
          (ProperCone.hermPsdCone (Fin 3) : Set (Matrix.HermFrobenius (Fin 3))) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let t : ℝ := max (1 / 2) ((r / Real.sqrt 2 + 1) / 2)
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_lt_one : t < 1 := by
    have hdiv_lt : r / Real.sqrt 2 < 1 := (div_lt_one hsqrt2_pos).mpr hr
    exact max_lt (by norm_num) (by linarith)
  have hr_lt_t : r < Real.sqrt 2 * t := by
    have hle : (r / Real.sqrt 2 + 1) / 2 ≤ t := le_max_right _ _
    have hmul : Real.sqrt 2 * ((r / Real.sqrt 2 + 1) / 2) = (r + Real.sqrt 2) / 2 := by
      field_simp [hsqrt2_pos.ne']
    have h1 := mul_le_mul_of_nonneg_left hle hsqrt2_pos.le
    linarith
  let δ : ℝ := t * ε
  have hδ_pos : 0 < δ := mul_pos ht_pos hε
  have hδ_lt_ε : δ < ε := by nlinarith
  let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  let X₀ : Matrix.HermFrobenius (Fin 3) :=
    (4 * δ) • eigenCutMatrix e0 -
      δ • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
  refine ⟨X₀, ?_, ?_, ?_, ?_⟩
  · have htr : (X₀.toMatrix.trace).re = δ := by
      simp [X₀, e0, Matrix.trace, Matrix.vecMulVec_apply, Pi.single_apply, Complex.real_smul]
      ring
    rw [htr]; exact hδ_pos
  · intro hpsd
    have h1 := hpsd.re_dotProduct_nonneg ![0, 1, 0]
    have hcalc : (star (![0, 1, 0] : Fin 3 → ℂ) ⬝ᵥ (X₀.toMatrix *ᵥ ![0, 1, 0])).re = -δ := by
      simp [X₀, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecMulVec_apply,
        Pi.single_apply, Complex.real_smul]
    rw [RCLike.re_eq_complex_re, hcalc] at h1
    linarith
  · have hge : ∀ q : EuclideanSpace ℂ (Fin 3), ‖q‖ = 1 →
        -δ ≤ inner ℝ (eigenCutMatrix q) X₀ := by
      intro q hq
      have hpsd_term : 0 ≤ inner ℝ (eigenCutMatrix q) ((4 * δ) • eigenCutMatrix e0) :=
        eigenCut_valid q ((ProperCone.hermPsdCone (Fin 3)).smul_mem
          (eigenCutMatrix_mem_hermPsdCone e0) (by positivity))
      have hid_term : inner ℝ (eigenCutMatrix q)
          (δ • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one) = δ := by
        rw [eigenCut_eq_re_quadForm]
        simp only [map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.smul_mulVec,
          Matrix.one_mulVec, Complex.real_smul, dotProduct_smul, star_dotProduct_self']
        simp [hq]
      rw [show X₀ = (4 * δ) • eigenCutMatrix e0 -
          δ • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one from rfl,
        inner_sub_right, hid_term]
      linarith
    have hmin_ge : -δ ≤ minEigenvalue X₀ := by
      have h := hge (minEigenvector X₀) (norm_minEigenvector X₀)
      rwa [eigenCut_eval_minEigenvector] at h
    linarith
  · have hproj_le : ∀ Y ∈ ProperCone.hermPsdCone (Fin 3),
        Real.sqrt 2 * δ ≤ dist X₀ Y := by
      intro Y hY
      rw [dist_eq_norm]
      let u1 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
      let u2 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 (1 : ℂ)
      let W : Matrix.HermFrobenius (Fin 3) := eigenCutMatrix u1 + eigenCutMatrix u2
      have hW_psd : W ∈ ProperCone.hermPsdCone (Fin 3) :=
        (ProperCone.hermPsdCone (Fin 3)).add_mem
          (eigenCutMatrix_mem_hermPsdCone u1) (eigenCutMatrix_mem_hermPsdCone u2)
      have hWY : 0 ≤ inner ℝ W Y := ProperCone.inner_nonneg_of_mem_hermPsdCone hW_psd hY
      have hWX₀ : inner ℝ W X₀ = -(2 * δ) := by
        simp [W, X₀, u1, u2, e0, inner_add_left, Matrix.mulVec, dotProduct,
          Matrix.vecMulVec_apply, Pi.single_apply, Complex.real_smul]
        ring
      have hW_norm : ‖W‖ = Real.sqrt 2 := by
        have horth : inner ℝ (eigenCutMatrix u1) (eigenCutMatrix u2) = 0 := by
          rw [inner_eigenCutMatrix_eigenCutMatrix']
          have h0 : inner ℂ u1 u2 = 0 := by simp [u1, u2, PiLp.inner_apply]
          rw [h0, norm_zero, sq, zero_mul]
        have hsq : ‖W‖ ^ 2 = 2 := by
          rw [norm_add_sq_real, norm_eigenCutMatrix, norm_eigenCutMatrix, horth]
          have hn1 : ‖u1‖ = 1 := by simp [u1]
          have hn2 : ‖u2‖ = 1 := by simp [u2]
          rw [hn1, hn2]; ring
        rw [← Real.sqrt_sq (norm_nonneg W), hsq]
      have hcs : 2 * δ ≤ ‖W‖ * ‖Y - X₀‖ := by
        calc 2 * δ
            ≤ inner ℝ W Y - inner ℝ W X₀ := by linarith
          _ = inner ℝ W (Y - X₀) := (inner_sub_right W Y X₀).symm
          _ ≤ ‖W‖ * ‖Y - X₀‖ := real_inner_le_norm W (Y - X₀)
      rw [hW_norm] at hcs
      rw [norm_sub_rev X₀ Y]
      have hmul : (Real.sqrt 2 * δ) * Real.sqrt 2 ≤ ‖Y - X₀‖ * Real.sqrt 2 := by
        calc (Real.sqrt 2 * δ) * Real.sqrt 2
            = (Real.sqrt 2 ^ 2) * δ := by ring
          _ = 2 * δ := by rw [Real.sq_sqrt zero_le_two]
          _ ≤ Real.sqrt 2 * ‖Y - X₀‖ := hcs
          _ = ‖Y - X₀‖ * Real.sqrt 2 := mul_comm _ _
      exact le_of_mul_le_mul_right hmul hsqrt2_pos
    have hinf_ge : Real.sqrt 2 * δ ≤
        Metric.infDist X₀ (ProperCone.hermPsdCone (Fin 3) : Set (Matrix.HermFrobenius (Fin 3))) :=
      (Metric.le_infDist (ProperCone.hermPsdCone (Fin 3)).nonempty).mpr fun Y hY ↦ hproj_le Y hY
    have hlt : r * ε < Real.sqrt 2 * δ := by
      dsimp [δ]
      calc r * ε
          < (Real.sqrt 2 * t) * ε := mul_lt_mul_of_pos_right hr_lt_t hε
        _ = Real.sqrt 2 * (t * ε) := by ring
    exact hlt.trans_le hinf_ge

end Papers.arxiv_2510_21698
