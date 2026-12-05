module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.SingularDirections

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two-Matrix Avalanche Estimates for $\mathrm{M}(2, \mathbb{C})$

This module formalizes the two-matrix singular-value and singular-direction estimates of Section 5
of `main.tex` (`arXiv:2501.15940`, L1008–1135):

1. **SVD overlap identity (`norm_svd_overlap_entry`)**: for non-degenerate $E_1, E_2$ with SVDs
   $E_i = U_i \mathrm{diag}(\sigma_1(E_i), \sigma_2(E_i)) V_i^*$, the $(0, 0)$ entry of
   $V_2^* U_1 \in \mathrm{U}(2)$ satisfies $\lvert (V_2^* U_1)_{0 0}\rvert = d(s(E_2), u(E_1)) / 2$
   (repaired `\eqref{eq:dist_su}`).
2. **Product-norm approximation and Lemma `\label{l:NormToAngle}`
   (`abs_sigma1_mul_sub_half_cp1Dist_le`, `norm_to_angle`)**: quantifies
   $\lvert \sigma_1(E_2 E_1) - \frac{1}{2} d(s(E_2), u(E_1)) \sigma_1(E_2) \sigma_1(E_1)\rvert$
   and derives the two-sided ratio comparison `\eqref{eq:anglenorm}` (with explicit constants
   $c = 1/3$, $C = 1$) and repaired approximation `\eqref{eq:anglenorm2}` (with factor $1/2$,
   constant $2$, and non-strict inequality), accompanied by counterexamples to the unrepaired form.
3. **Corollary `\label{c:NormToAngle}` (`cor_norm_to_angle`, `cor_norm_to_angle_exists`)**:
   deduces projective separation $d(s(E_2), u(E_1)) > \mu^{-1/4}$ from a singular-value gap
   $\mu^{-1}$ and bounded norm loss $\mu^{1/4}$ for $\mu \ge 16$.
4. **Two-matrix norm and direction control (`sigma1_mul_ge_quarter_cp1Dist`,
   `norm_direction_control_one`)**: establishes `\eqref{eq:NormControl1}`, `\eqref{eq:SControl1}`,
   and `\eqref{eq:UControl1}` of Lemma `\label{l:NormDirectionControl1}` with explicit constants
   $16$ and $10$ and non-degeneracy of $E_2 E_1$, together with a rank-1 counterexample to strict
   first inequalities.

## Main declarations

* `Papers.«arxiv-2501.15940».norm_svd_overlap_entry` (repaired `\eqref{eq:dist_su}`).
* `Papers.«arxiv-2501.15940».abs_sigma1_mul_sub_half_cp1Dist_le`.
* `Papers.«arxiv-2501.15940».norm_to_angle` (`\label{l:NormToAngle}`).
* `Papers.«arxiv-2501.15940».erratum2_anglenorm2_counterexample_gl`,
  `Papers.«arxiv-2501.15940».erratum2_anglenorm2_rank1_strict_counterexample`.
* `Papers.«arxiv-2501.15940».cor_norm_to_angle`,
  `Papers.«arxiv-2501.15940».cor_norm_to_angle_exists` (`\label{c:NormToAngle}`).
* `Papers.«arxiv-2501.15940».sigma1_mul_ge_quarter_cp1Dist`.
* `Papers.«arxiv-2501.15940».norm_direction_control_one` (`\label{l:NormDirectionControl1}`).
* `Papers.«arxiv-2501.15940».erratum3_rank1_strict_counterexample`.

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`, Section 5):
* `\eqref{eq:dist_su}` (L1014–1021): `norm_svd_overlap_entry`.
* `\label{l:NormToAngle}` (`\eqref{eq:ProdNormLarge}`, `\eqref{eq:anglenorm}`,
  `\eqref{eq:anglenorm2}`, L1024–1058): `abs_sigma1_mul_sub_half_cp1Dist_le`, `norm_to_angle`.
* `\label{c:NormToAngle}` (`\eqref{eq:ap_us_1st_sep}`, L1061–1078): `cor_norm_to_angle`,
  `cor_norm_to_angle_exists`.
* `\label{l:NormDirectionControl1}` (`\eqref{eq:NormControl1}`–`\eqref{eq:UControl1}`,
  L1080–1135): `sigma1_mul_ge_quarter_cp1Dist`, `norm_direction_control_one`.

-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-! ### 1. SVD overlap identity (`\eqref{eq:dist_su}`) -/

section OverlapIdentity

private theorem single_zero_mem_cp1Zero :
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ lineSubmodule cp1Zero := by
  rw [cp1Zero_eq_cp1Affine, cp1Affine_eq_ofNeZero, lineSubmodule_ofNeZero]
  have heq : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) =
      WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ (0 : ℂ))) := by
    ext i; fin_cases i <;> simp
  rw [heq]
  exact Submodule.mem_span_singleton_self _

private theorem norm_unitary_single_zero (G : unitaryGroup (Fin 2) ℂ) :
    ‖(G : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 0 1)‖ = 1 := by
  have hlin : (G : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 0 1) =
      UnitaryGroup.toLinearIsometryEquiv G (EuclideanSpace.single 0 1) := by
    ext i; simp [toEuclideanLin, UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [hlin, LinearIsometryEquiv.norm_map]; simp

private theorem cp1Dist_cp1Infty_unitary_matAct_cp1Zero (G : unitaryGroup (Fin 2) ℂ) :
    cp1Dist cp1Infty (matAct (G : Mat2ℂ) cp1Zero) = 2 * ‖(G : Mat2ℂ) 0 0‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hnorm : ‖(G : Mat2ℂ).toEuclideanLin e₀‖ = 1 := norm_unitary_single_zero G
  have hne : (G : Mat2ℂ).toEuclideanLin e₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hact : matAct (G : Mat2ℂ) cp1Zero = ofNeZero ((G : Mat2ℂ).toEuclideanLin e₀) hne :=
    matAct_eq_ofNeZero (by simp) single_zero_mem_cp1Zero hne
  have hdet : (colMat e₁ ((G : Mat2ℂ).toEuclideanLin e₀)).det = -(G : Mat2ℂ) 0 0 := by
    rw [det_colMat]
    have hG0 : (G : Mat2ℂ).toEuclideanLin e₀ 0 = (G : Mat2ℂ) 0 0 := by
      simp [e₀, toEuclideanLin, Matrix.mulVec_single]
    simp [e₁, hG0]
  rw [cp1Infty_eq_ofNeZero, hact, cp1Dist_ofNeZero (by simp) hne, hdet, norm_neg, hnorm]
  simp

private theorem norm_unitary_entry_le_one (G : unitaryGroup (Fin 2) ℂ) (i j : Fin 2) :
    ‖(G : Mat2ℂ) i j‖ ≤ 1 := by
  have hmax : maxNorm (G : Mat2ℂ) ≤ 1 := by
    calc maxNorm (G : Mat2ℂ) ≤ sigma1 (G : Mat2ℂ) := maxNorm_le_sigma1 (G : Mat2ℂ)
      _ = sigma1 ((G : Mat2ℂ) * (1 : Mat2ℂ)) := by rw [Matrix.mul_one]
      _ = 1 := by rw [sigma1_unitary_mul, sigma1_one]
  rw [maxNorm_def] at hmax
  fin_cases i <;> fin_cases j
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hmax)
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hmax)
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hmax)
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hmax)

private theorem sigma1_diagonal_zero (z : ℂ) :
    sigma1 (Matrix.diagonal ![z, (0 : ℂ)]) = ‖z‖ := by
  rw [sigma1_def, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : (Finset.univ : Finset (Fin 2)).sup
      (fun i : Fin 2 ↦ ‖(![z, (0 : ℂ)] : Fin 2 → ℂ) i‖₊) =
      max ‖z‖₊ ‖(0 : ℂ)‖₊ := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp
  rw [hsup, NNReal.coe_max, coe_nnNorm, coe_nnNorm, norm_zero, max_eq_left (norm_nonneg z)]

/-- SVD overlap identity (repaired `\eqref{eq:dist_su}`, L1014–1021): for non-degenerate
$E_1, E_2 \in \mathrm{M}(2, \mathbb{C})$ with singular value decompositions
$E_i = U_i \mathrm{diag}(\sigma_1(E_i), \sigma_2(E_i)) V_i^*$, the $(0, 0)$ entry of
$V_2^* U_1 \in \mathrm{U}(2)$ satisfies
$\lvert (V_2^* U_1)_{0 0}\rvert = \frac{1}{2} d(s(E_2), u(E_1))$. -/
theorem norm_svd_overlap_entry {E₁ E₂ : Mat2ℂ} (hE₁ : ¬ IsDegenerate E₁)
    (hE₂ : ¬ IsDegenerate E₂) {U₁ V₁ U₂ V₂ : unitaryGroup (Fin 2) ℂ}
    (hsvd₁ : E₁ = (U₁ : Mat2ℂ) *
      Matrix.diagonal ![(sigma1 E₁ : ℂ), (sigma2 E₁ : ℂ)] * (V₁ : Mat2ℂ)ᴴ)
    (hsvd₂ : E₂ = (U₂ : Mat2ℂ) *
      Matrix.diagonal ![(sigma1 E₂ : ℂ), (sigma2 E₂ : ℂ)] * (V₂ : Mat2ℂ)ᴴ) :
    ‖((V₂ : Mat2ℂ)ᴴ * (U₁ : Mat2ℂ)) 0 0‖ = cp1Dist (sDir E₂) (uDir E₁) / 2 := by
  let G : unitaryGroup (Fin 2) ℂ := star V₂ * U₁
  have hGcoe : (G : Mat2ℂ) = (V₂ : Mat2ℂ)ᴴ * (U₁ : Mat2ℂ) := by
    change star (V₂ : Mat2ℂ) * (U₁ : Mat2ℂ) = (V₂ : Mat2ℂ)ᴴ * (U₁ : Mat2ℂ)
    rw [Matrix.star_eq_conjTranspose]
  have hstarV₂ : star V₂ * V₂ = 1 := by
    apply Subtype.ext
    change star (V₂ : Mat2ℂ) * (V₂ : Mat2ℂ) = 1
    rw [Matrix.star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 V₂.property
  have hdist : cp1Dist (sDir E₂) (uDir E₁) = 2 * ‖((V₂ : Mat2ℂ)ᴴ * (U₁ : Mat2ℂ)) 0 0‖ := by
    rw [sDir_eq_of_svd hE₂ hsvd₂, uDir_eq_of_svd hE₁ hsvd₁, matAct_unitary, matAct_unitary,
      ← cp1Dist_smul (star V₂), ← mul_smul, ← mul_smul, hstarV₂, one_smul,
      ← matAct_unitary G cp1Zero, cp1Dist_cp1Infty_unitary_matAct_cp1Zero G, hGcoe]
  linarith

end OverlapIdentity

/-! ### 2. Product-norm approximation and Lemma `\label{l:NormToAngle}` -/

section NormToAngle

/-- Core SVD product-norm approximation: for any non-degenerate
$E_1, E_2 \in \mathrm{M}(2, \mathbb{C})$,
$$\left\lvert \sigma_1(E_2 E_1) - \frac{1}{2} d(s(E_2), u(E_1)) \sigma_1(E_2) \sigma_1(E_1)
\right\rvert \le 2 \max\{\sigma_1(E_2)\sigma_2(E_1),\, \sigma_2(E_2)\sigma_1(E_1)\}.$$ -/
theorem abs_sigma1_mul_sub_half_cp1Dist_le {E₁ E₂ : Mat2ℂ}
    (hE₁ : ¬ IsDegenerate E₁) (hE₂ : ¬ IsDegenerate E₂) :
    |sigma1 (E₂ * E₁) - (cp1Dist (sDir E₂) (uDir E₁) / 2) * sigma1 E₂ * sigma1 E₁| ≤
      2 * max (sigma1 E₂ * sigma2 E₁) (sigma2 E₂ * sigma1 E₁) := by
  obtain ⟨U₁, V₁, hsvd₁⟩ := exists_svd E₁
  obtain ⟨U₂, V₂, hsvd₂⟩ := exists_svd E₂
  let G : unitaryGroup (Fin 2) ℂ := star V₂ * U₁
  have hGcoe : (G : Mat2ℂ) = (V₂ : Mat2ℂ)ᴴ * (U₁ : Mat2ℂ) := by
    change star (V₂ : Mat2ℂ) * (U₁ : Mat2ℂ) = (V₂ : Mat2ℂ)ᴴ * (U₁ : Mat2ℂ)
    rw [Matrix.star_eq_conjTranspose]
  have hG00 : ‖(G : Mat2ℂ) 0 0‖ = cp1Dist (sDir E₂) (uDir E₁) / 2 := by
    rw [hGcoe]
    exact norm_svd_overlap_entry hE₁ hE₂ hsvd₁ hsvd₂
  let D₁ : Mat2ℂ := Matrix.diagonal ![(sigma1 E₁ : ℂ), (sigma2 E₁ : ℂ)]
  let D₂ : Mat2ℂ := Matrix.diagonal ![(sigma1 E₂ : ℂ), (sigma2 E₂ : ℂ)]
  let D : Mat2ℂ := D₂ * (G : Mat2ℂ) * D₁
  have hprod : E₂ * E₁ = (U₂ : Mat2ℂ) * D * ((star V₁ : unitaryGroup (Fin 2) ℂ) : Mat2ℂ) := by
    have hV₁star : ((star V₁ : unitaryGroup (Fin 2) ℂ) : Mat2ℂ) = (V₁ : Mat2ℂ)ᴴ :=
      Matrix.star_eq_conjTranspose (V₁ : Mat2ℂ)
    rw [hV₁star]
    calc E₂ * E₁
        = ((U₂ : Mat2ℂ) * D₂ * (V₂ : Mat2ℂ)ᴴ) * ((U₁ : Mat2ℂ) * D₁ * (V₁ : Mat2ℂ)ᴴ) := by
          rw [hsvd₁, hsvd₂]
      _ = (U₂ : Mat2ℂ) * (D₂ * ((V₂ : Mat2ℂ)ᴴ * (U₁ : Mat2ℂ)) * D₁) * (V₁ : Mat2ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U₂ : Mat2ℂ) * D * (V₁ : Mat2ℂ)ᴴ := by rw [← hGcoe]
  have hsigD : sigma1 (E₂ * E₁) = sigma1 D := by
    rw [hprod, sigma1_mul_unitary, sigma1_unitary_mul]
  let M₀ : Mat2ℂ := Matrix.diagonal ![(G : Mat2ℂ) 0 0 * (sigma1 E₂ : ℂ) * (sigma1 E₁ : ℂ), (0 : ℂ)]
  have hsigM₀ : sigma1 M₀ = (cp1Dist (sDir E₂) (uDir E₁) / 2) * sigma1 E₂ * sigma1 E₁ := by
    rw [sigma1_diagonal_zero, norm_mul, norm_mul, hG00, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sigma1_nonneg E₂), Real.norm_of_nonneg (sigma1_nonneg E₁)]
  have htri : |sigma1 D - sigma1 M₀| ≤ sigma1 (D - M₀) := by
    simpa only [sigma1_def] using abs_norm_sub_norm_le D M₀
  have hmax : maxNorm (D - M₀) ≤ max (sigma1 E₂ * sigma2 E₁) (sigma2 E₂ * sigma1 E₁) := by
    have hentry (i j : Fin 2) :
        D i j = (if i = 0 then (sigma1 E₂ : ℂ) else (sigma2 E₂ : ℂ)) *
          (G : Mat2ℂ) i j * (if j = 0 then (sigma1 E₁ : ℂ) else (sigma2 E₁ : ℂ)) := by
      fin_cases i <;> fin_cases j <;>
        simp [D, D₁, D₂, Matrix.mul_apply, Fin.sum_univ_two]
    have h00 : ‖(D - M₀) 0 0‖ ≤ max (sigma1 E₂ * sigma2 E₁) (sigma2 E₂ * sigma1 E₁) := by
      have hzero : (D - M₀) 0 0 = 0 := by
        simp only [Matrix.sub_apply, hentry 0 0, M₀, Matrix.diagonal_apply_eq,
          Matrix.cons_val_zero, ↓reduceIte]
        ring
      rw [hzero, norm_zero]
      exact le_trans (mul_nonneg (sigma1_nonneg E₂) (sigma2_nonneg E₁)) (le_max_left _ _)
    have h01 : ‖(D - M₀) 0 1‖ ≤ max (sigma1 E₂ * sigma2 E₁) (sigma2 E₂ * sigma1 E₁) := by
      have heq : (D - M₀) 0 1 = (sigma1 E₂ : ℂ) * (G : Mat2ℂ) 0 1 * (sigma2 E₁ : ℂ) := by
        simp [Matrix.sub_apply, hentry 0 1, M₀]
      rw [heq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sigma1_nonneg E₂), Real.norm_of_nonneg (sigma2_nonneg E₁)]
      have hle : sigma1 E₂ * ‖(G : Mat2ℂ) 0 1‖ * sigma2 E₁ ≤ sigma1 E₂ * sigma2 E₁ := by
        calc sigma1 E₂ * ‖(G : Mat2ℂ) 0 1‖ * sigma2 E₁
            ≤ sigma1 E₂ * 1 * sigma2 E₁ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_unitary_entry_le_one G 0 1) (sigma1_nonneg E₂))
                (sigma2_nonneg E₁)
          _ = sigma1 E₂ * sigma2 E₁ := by ring
      exact hle.trans (le_max_left _ _)
    have h10 : ‖(D - M₀) 1 0‖ ≤ max (sigma1 E₂ * sigma2 E₁) (sigma2 E₂ * sigma1 E₁) := by
      have heq : (D - M₀) 1 0 = (sigma2 E₂ : ℂ) * (G : Mat2ℂ) 1 0 * (sigma1 E₁ : ℂ) := by
        simp [Matrix.sub_apply, hentry 1 0, M₀]
      rw [heq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sigma2_nonneg E₂), Real.norm_of_nonneg (sigma1_nonneg E₁)]
      have hle : sigma2 E₂ * ‖(G : Mat2ℂ) 1 0‖ * sigma1 E₁ ≤ sigma2 E₂ * sigma1 E₁ := by
        calc sigma2 E₂ * ‖(G : Mat2ℂ) 1 0‖ * sigma1 E₁
            ≤ sigma2 E₂ * 1 * sigma1 E₁ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_unitary_entry_le_one G 1 0) (sigma2_nonneg E₂))
                (sigma1_nonneg E₁)
          _ = sigma2 E₂ * sigma1 E₁ := by ring
      exact hle.trans (le_max_right _ _)
    have h11 : ‖(D - M₀) 1 1‖ ≤ max (sigma1 E₂ * sigma2 E₁) (sigma2 E₂ * sigma1 E₁) := by
      have heq : (D - M₀) 1 1 = (sigma2 E₂ : ℂ) * (G : Mat2ℂ) 1 1 * (sigma2 E₁ : ℂ) := by
        simp [Matrix.sub_apply, hentry 1 1, M₀]
      rw [heq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sigma2_nonneg E₂), Real.norm_of_nonneg (sigma2_nonneg E₁)]
      have hle1 : sigma2 E₂ * ‖(G : Mat2ℂ) 1 1‖ * sigma2 E₁ ≤ sigma2 E₂ * sigma2 E₁ := by
        calc sigma2 E₂ * ‖(G : Mat2ℂ) 1 1‖ * sigma2 E₁
            ≤ sigma2 E₂ * 1 * sigma2 E₁ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_unitary_entry_le_one G 1 1) (sigma2_nonneg E₂))
                (sigma2_nonneg E₁)
          _ = sigma2 E₂ * sigma2 E₁ := by ring
      have hle2 : sigma2 E₂ * sigma2 E₁ ≤ sigma1 E₂ * sigma2 E₁ :=
        mul_le_mul_of_nonneg_right (sigma2_le_sigma1 E₂) (sigma2_nonneg E₁)
      exact (hle1.trans hle2).trans (le_max_left _ _)
    rw [maxNorm_def]
    exact max_le (max_le h00 h01) (max_le h10 h11)
  calc |sigma1 (E₂ * E₁) - (cp1Dist (sDir E₂) (uDir E₁) / 2) * sigma1 E₂ * sigma1 E₁|
      = |sigma1 D - sigma1 M₀| := by rw [hsigD, hsigM₀]
    _ ≤ sigma1 (D - M₀) := htri
    _ ≤ 2 * maxNorm (D - M₀) := sigma1_le_two_mul_maxNorm (D - M₀)
    _ ≤ 2 * max (sigma1 E₂ * sigma2 E₁) (sigma2 E₂ * sigma1 E₁) := by linarith

/-- Lemma `\label{l:NormToAngle}` (L1024–1058, with repaired `\eqref{eq:anglenorm2}`): if
$\sigma_1(E_2 E_1) > 4 \max\{\sigma_1(E_1)\sigma_2(E_2),\, \sigma_1(E_2)\sigma_2(E_1)\}$, then
$E_1, E_2$ are nonzero and non-degenerate,
$$\frac{1}{3} d(s(E_2), u(E_1)) < \frac{\sigma_1(E_2 E_1)}{\sigma_1(E_2)\sigma_1(E_1)}
< d(s(E_2), u(E_1)),$$
and
$$\left\lvert \frac{\sigma_1(E_2 E_1)}{\sigma_1(E_2)\sigma_1(E_1)} -
\frac{1}{2} d(s(E_2), u(E_1)) \right\rvert \le
2 \max\left\{\frac{\sigma_2(E_2)}{\sigma_1(E_2)},\, \frac{\sigma_2(E_1)}{\sigma_1(E_1)}\right\}.
$$ -/
theorem norm_to_angle {E₁ E₂ : Mat2ℂ}
    (h : 4 * max (sigma1 E₁ * sigma2 E₂) (sigma1 E₂ * sigma2 E₁) < sigma1 (E₂ * E₁)) :
    E₁ ≠ 0 ∧ E₂ ≠ 0 ∧ ¬ IsDegenerate E₁ ∧ ¬ IsDegenerate E₂ ∧
      ((1 / 3 : ℝ) * cp1Dist (sDir E₂) (uDir E₁) <
          sigma1 (E₂ * E₁) / (sigma1 E₂ * sigma1 E₁) ∧
        sigma1 (E₂ * E₁) / (sigma1 E₂ * sigma1 E₁) < cp1Dist (sDir E₂) (uDir E₁)) ∧
      |sigma1 (E₂ * E₁) / (sigma1 E₂ * sigma1 E₁) - cp1Dist (sDir E₂) (uDir E₁) / 2| ≤
        2 * max (sigma2 E₂ / sigma1 E₂) (sigma2 E₁ / sigma1 E₁) := by
  let M : ℝ := max (sigma1 E₁ * sigma2 E₂) (sigma1 E₂ * sigma2 E₁)
  have hM_nn : 0 ≤ M :=
    le_trans (mul_nonneg (sigma1_nonneg E₁) (sigma2_nonneg E₂)) (le_max_left _ _)
  have hprod_pos : 0 < sigma1 (E₂ * E₁) := lt_of_le_of_lt (by linarith) h
  have hE₁ : E₁ ≠ 0 := by
    intro h0; subst h0; simp at hprod_pos
  have hE₂ : E₂ ≠ 0 := by
    intro h0; subst h0; simp at hprod_pos
  have hs1₁ : 0 < sigma1 E₁ := sigma1_pos_iff.2 hE₁
  have hs1₂ : 0 < sigma1 E₂ := sigma1_pos_iff.2 hE₂
  have hnd₁ : ¬ IsDegenerate E₁ := by
    intro hd
    have hle : sigma1 (E₂ * E₁) ≤ M :=
      calc sigma1 (E₂ * E₁) ≤ sigma1 E₂ * sigma1 E₁ := sigma1_mul_le E₂ E₁
        _ = sigma1 E₂ * sigma2 E₁ := by rw [(isDegenerate_def E₁).1 hd]
        _ ≤ M := le_max_right _ _
    linarith
  have hnd₂ : ¬ IsDegenerate E₂ := by
    intro hd
    have hle : sigma1 (E₂ * E₁) ≤ M :=
      calc sigma1 (E₂ * E₁) ≤ sigma1 E₂ * sigma1 E₁ := sigma1_mul_le E₂ E₁
        _ = sigma1 E₁ * sigma2 E₂ := by rw [(isDegenerate_def E₂).1 hd, mul_comm]
        _ ≤ M := le_max_left _ _
    linarith
  have habs := abs_sigma1_mul_sub_half_cp1Dist_le hnd₁ hnd₂
  have hM_eq : max (sigma1 E₂ * sigma2 E₁) (sigma2 E₂ * sigma1 E₁) = M := by
    rw [max_comm, mul_comm (sigma2 E₂) (sigma1 E₁)]
  rw [hM_eq] at habs
  have hden : 0 < sigma1 E₂ * sigma1 E₁ := mul_pos hs1₂ hs1₁
  have hlow_mul :
      (1 / 3 : ℝ) * cp1Dist (sDir E₂) (uDir E₁) * (sigma1 E₂ * sigma1 E₁) <
        sigma1 (E₂ * E₁) := by
    have hle := (abs_le.1 habs).1
    linarith
  have hhigh_mul :
      sigma1 (E₂ * E₁) < cp1Dist (sDir E₂) (uDir E₁) * (sigma1 E₂ * sigma1 E₁) := by
    have hle := (abs_le.1 habs).2
    linarith
  have hlow :
      (1 / 3 : ℝ) * cp1Dist (sDir E₂) (uDir E₁) <
        sigma1 (E₂ * E₁) / (sigma1 E₂ * sigma1 E₁) :=
    (lt_div_iff₀ hden).2 hlow_mul
  have hhigh :
      sigma1 (E₂ * E₁) / (sigma1 E₂ * sigma1 E₁) < cp1Dist (sDir E₂) (uDir E₁) :=
    (div_lt_iff₀ hden).2 hhigh_mul
  have hdiv :
      |sigma1 (E₂ * E₁) / (sigma1 E₂ * sigma1 E₁) - cp1Dist (sDir E₂) (uDir E₁) / 2| ≤
        2 * max (sigma2 E₂ / sigma1 E₂) (sigma2 E₁ / sigma1 E₁) := by
    let R : ℝ := max (sigma2 E₂ / sigma1 E₂) (sigma2 E₁ / sigma1 E₁)
    have hM_le : M ≤ R * (sigma1 E₂ * sigma1 E₁) := by
      refine max_le ?_ ?_
      · have hle : sigma2 E₂ / sigma1 E₂ ≤ R := le_max_left _ _
        calc sigma1 E₁ * sigma2 E₂
            = (sigma2 E₂ / sigma1 E₂) * (sigma1 E₂ * sigma1 E₁) := by
              field_simp [hs1₂.ne']
          _ ≤ R * (sigma1 E₂ * sigma1 E₁) := mul_le_mul_of_nonneg_right hle hden.le
      · have hle : sigma2 E₁ / sigma1 E₁ ≤ R := le_max_right _ _
        calc sigma1 E₂ * sigma2 E₁
            = (sigma2 E₁ / sigma1 E₁) * (sigma1 E₂ * sigma1 E₁) := by
              field_simp [hs1₁.ne']
          _ ≤ R * (sigma1 E₂ * sigma1 E₁) := mul_le_mul_of_nonneg_right hle hden.le
    have habs' : |sigma1 (E₂ * E₁) - (cp1Dist (sDir E₂) (uDir E₁) / 2) * sigma1 E₂ * sigma1 E₁| ≤
        2 * R * (sigma1 E₂ * sigma1 E₁) := by linarith
    have hlhs :
        sigma1 (E₂ * E₁) / (sigma1 E₂ * sigma1 E₁) - cp1Dist (sDir E₂) (uDir E₁) / 2 =
          (sigma1 (E₂ * E₁) - (cp1Dist (sDir E₂) (uDir E₁) / 2) * sigma1 E₂ * sigma1 E₁) /
            (sigma1 E₂ * sigma1 E₁) := by
      field_simp [hs1₁.ne', hs1₂.ne']
    rw [hlhs, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    exact habs'
  exact ⟨hE₁, hE₂, hnd₁, hnd₂, ⟨hlow, hhigh⟩, hdiv⟩

private theorem diagonal_one_props {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    let E : Mat2ℂ := Matrix.diagonal ![(1 : ℂ), (δ : ℂ)]
    E ≠ 0 ∧ ¬ IsDegenerate E ∧ sigma1 E = 1 ∧ sigma2 E = δ ∧
      sDir E = cp1Infty ∧ uDir E = cp1Zero ∧ cp1Dist (sDir E) (uDir E) = 2 := by
  intro E
  have hs1 : sigma1 E = 1 := by
    simpa [E] using sigma1_diagonal_of_ge hδ0 hδ1.le
  have hs2 : sigma2 E = δ := by
    simpa [E] using sigma2_diagonal_of_ge hδ0 hδ1.le
  have hEne : E ≠ 0 := by
    intro h0; rw [h0, sigma1_zero] at hs1; norm_num at hs1
  have hnd : ¬ IsDegenerate E := by
    rw [not_isDegenerate_iff, hs1, hs2]; exact hδ1
  have hsvd : E = ((1 : unitaryGroup (Fin 2) ℂ) : Mat2ℂ) *
      Matrix.diagonal ![(sigma1 E : ℂ), (sigma2 E : ℂ)] *
      ((1 : unitaryGroup (Fin 2) ℂ) : Mat2ℂ)ᴴ := by
    rw [hs1, hs2]
    simp [E]
  have hsDir : sDir E = cp1Infty := by
    rw [sDir_eq_of_svd hnd hsvd, matAct_unitary, one_smul]
  have huDir : uDir E = cp1Zero := by
    rw [uDir_eq_of_svd hnd hsvd, matAct_unitary, one_smul]
  have hdist : cp1Dist (sDir E) (uDir E) = 2 := by
    rw [hsDir, huDir, ← cp1Perp_cp1Infty, cp1Dist_cp1Perp_self]
  exact ⟨hEne, hnd, hs1, hs2, hsDir, huDir, hdist⟩

/-- Erratum 2 counterexample on $\mathrm{GL}(2, \mathbb{C})$: for every $C > 0$ and $C_0 > 0$,
there exist invertible non-degenerate matrices $E_1, E_2 \in \mathrm{GL}(2, \mathbb{C})$ satisfying
`\eqref{eq:ProdNormLarge}` with constant $C_0$ for which the unscaled approximation
`\eqref{eq:anglenorm2}` (missing the factor $\frac{1}{2}$ on $d(s(E_2), u(E_1))$) fails for $C$. -/
theorem erratum2_anglenorm2_counterexample_gl {C C₀ : ℝ} (hC : 0 < C) (hC₀ : 0 < C₀) :
    ∃ E₁ E₂ : Mat2ℂ, E₁.det ≠ 0 ∧ E₂.det ≠ 0 ∧ ¬ IsDegenerate E₁ ∧ ¬ IsDegenerate E₂ ∧
      C₀ ^ 2 * max (sigma1 E₁ * sigma2 E₂) (sigma1 E₂ * sigma2 E₁) < sigma1 (E₂ * E₁) ∧
      C * max (sigma2 E₂ / sigma1 E₂) (sigma2 E₁ / sigma1 E₁) ≤
        |sigma1 (E₂ * E₁) / (sigma1 E₂ * sigma1 E₁) - cp1Dist (sDir E₂) (uDir E₁)| := by
  let S : ℝ := 2 * (1 + C₀ ^ 2 + C)
  have hS_pos : 0 < S := by positivity
  let δ : ℝ := S⁻¹
  have hδ_pos : 0 < δ := inv_pos.2 hS_pos
  have hδ_lt_one : δ < 1 := by
    have h1 : 1 < S := by nlinarith [sq_nonneg C₀]
    exact inv_lt_one_of_one_lt₀ h1
  let E : Mat2ℂ := Matrix.diagonal ![(1 : ℂ), (δ : ℂ)]
  obtain ⟨_, hnd, hs1, hs2, _, _, hdist⟩ := diagonal_one_props hδ_pos.le hδ_lt_one
  have hdet : E.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp [Complex.ofReal_ne_zero.2 hδ_pos.ne']
  have hEE : E * E = Matrix.diagonal ![(1 : ℂ), ((δ ^ 2 : ℝ) : ℂ)] := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp [sq]
  have hs1EE : sigma1 (E * E) = 1 := by
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith
    rw [hEE]
    simpa using sigma1_diagonal_of_ge (sq_nonneg δ) hδsq
  have hC₀_lt : C₀ ^ 2 * δ < 1 := by
    rw [show C₀ ^ 2 * δ = C₀ ^ 2 / S by rw [div_eq_mul_inv]]
    rw [div_lt_one hS_pos]
    nlinarith [sq_nonneg C₀]
  have hC_le : C * δ ≤ 1 := by
    rw [show C * δ = C / S by rw [div_eq_mul_inv]]
    rw [div_le_one hS_pos]
    nlinarith [sq_nonneg C₀]
  refine ⟨E, E, hdet, hdet, hnd, hnd, ?_, ?_⟩
  · rw [hs1, hs2, hs1EE, one_mul, max_self]
    exact hC₀_lt
  · rw [hs1, hs2, hs1EE, hdist, mul_one, div_one, div_one, max_self]
    norm_num
    exact hC_le

/-- Erratum 2 rank-1 strictness counterexample: for $E_1 = E_2 = \mathrm{diag}(1, 0)$, the
hypothesis `\eqref{eq:ProdNormLarge}` holds for every $C_0 \in \mathbb{R}$, yet even after
restoring the factor $\frac{1}{2}$, strict `$<$' in `\eqref{eq:anglenorm2}` fails for every
$C \in \mathbb{R}$ because both sides equal $0$. -/
theorem erratum2_anglenorm2_rank1_strict_counterexample :
    ∃ E₁ E₂ : Mat2ℂ, E₁ ≠ 0 ∧ E₂ ≠ 0 ∧ ¬ IsDegenerate E₁ ∧ ¬ IsDegenerate E₂ ∧
      (∀ C₀ : ℝ,
        C₀ ^ 2 * max (sigma1 E₁ * sigma2 E₂) (sigma1 E₂ * sigma2 E₁) < sigma1 (E₂ * E₁)) ∧
      ∀ C : ℝ, ¬ (|sigma1 (E₂ * E₁) / (sigma1 E₂ * sigma1 E₁) -
        cp1Dist (sDir E₂) (uDir E₁) / 2| <
          C * max (sigma2 E₂ / sigma1 E₂) (sigma2 E₁ / sigma1 E₁)) := by
  let E : Mat2ℂ := Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]
  have hprops := diagonal_one_props (δ := (0 : ℝ)) le_rfl zero_lt_one
  simp only [Complex.ofReal_zero] at hprops
  obtain ⟨hEne, hnd, hs1, hs2, _, _, hdist⟩ := hprops
  have hEE : E * E = E := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp
  refine ⟨E, E, hEne, hEne, hnd, hnd, fun C₀ ↦ ?_, fun C ↦ ?_⟩
  · rw [hEE, hs1, hs2]
    norm_num
  · rw [hEE, hs1, hs2, hdist]
    norm_num

end NormToAngle

/-! ### 3. Corollary `\label{c:NormToAngle}` -/

section CorNormToAngle

/-- Corollary `\label{c:NormToAngle}` (L1061–1078, explicit threshold $\mu \ge 16$ and universal
constant $c = 1$): if $\mu \ge 16$, $E_1, E_2, E_2 E_1 \neq 0$,
$\frac{\sigma_1(E_1)\sigma_1(E_2)}{\sigma_1(E_2 E_1)} \le \mu^{1/4}$, and
$\frac{\sigma_2(E_i)}{\sigma_1(E_i)} \le \mu^{-1}$ for $i = 1, 2$, then $E_1, E_2$ are
non-degenerate and $d(s(E_2), u(E_1)) > \mu^{-1/4}$. -/
theorem cor_norm_to_angle {μ : ℝ} (hμ : 16 ≤ μ) {E₁ E₂ : Mat2ℂ}
    (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0) (hE₂E₁ : E₂ * E₁ ≠ 0)
    (hprod : sigma1 E₁ * sigma1 E₂ / sigma1 (E₂ * E₁) ≤ μ ^ ((1 : ℝ) / 4))
    (h₁ : sigma2 E₁ / sigma1 E₁ ≤ μ⁻¹) (h₂ : sigma2 E₂ / sigma1 E₂ ≤ μ⁻¹) :
    ¬ IsDegenerate E₁ ∧ ¬ IsDegenerate E₂ ∧
      μ ^ (-(1 : ℝ) / 4) < cp1Dist (sDir E₂) (uDir E₁) := by
  have hμ_pos : 0 < μ := by linarith
  have hs1₁ : 0 < sigma1 E₁ := sigma1_pos_iff.2 hE₁
  have hs1₂ : 0 < sigma1 E₂ := sigma1_pos_iff.2 hE₂
  have hs1₁₂ : 0 < sigma1 (E₂ * E₁) := sigma1_pos_iff.2 hE₂E₁
  have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
    have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [hpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hμ34 : (4 : ℝ) < μ ^ ((3 : ℝ) / 4) := by
    have hle : (16 : ℝ) ^ ((3 : ℝ) / 4) ≤ μ ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by norm_num) hμ (by norm_num)
    linarith
  have h4inv : 4 * μ⁻¹ < μ ^ (-(1 : ℝ) / 4) := by
    have hexp : μ ^ ((3 : ℝ) / 4) * μ⁻¹ = μ ^ (-(1 : ℝ) / 4) := by
      rw [← Real.rpow_neg_one μ, ← Real.rpow_add hμ_pos]; norm_num
    rw [← hexp]
    exact mul_lt_mul_of_pos_right hμ34 (inv_pos.2 hμ_pos)
  have hlow_ratio : μ ^ (-(1 : ℝ) / 4) ≤ sigma1 (E₂ * E₁) / (sigma1 E₂ * sigma1 E₁) := by
    have hmul : sigma1 E₁ * sigma1 E₂ ≤ μ ^ ((1 : ℝ) / 4) * sigma1 (E₂ * E₁) :=
      (div_le_iff₀ hs1₁₂).1 hprod
    have hmul' :
        μ ^ (-(1 : ℝ) / 4) * (sigma1 E₂ * sigma1 E₁) ≤ sigma1 (E₂ * E₁) := by
      have hprod_rpow : μ ^ (-(1 : ℝ) / 4) * μ ^ ((1 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hμ_pos]; norm_num
      calc μ ^ (-(1 : ℝ) / 4) * (sigma1 E₂ * sigma1 E₁)
          = μ ^ (-(1 : ℝ) / 4) * (sigma1 E₁ * sigma1 E₂) := by ring
        _ ≤ μ ^ (-(1 : ℝ) / 4) * (μ ^ ((1 : ℝ) / 4) * sigma1 (E₂ * E₁)) :=
            mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hμ_pos.le _)
        _ = (μ ^ (-(1 : ℝ) / 4) * μ ^ ((1 : ℝ) / 4)) * sigma1 (E₂ * E₁) := by ring
        _ = sigma1 (E₂ * E₁) := by rw [hprod_rpow, one_mul]
    exact (le_div_iff₀ (mul_pos hs1₂ hs1₁)).2 hmul'
  have hmax_le :
      max (sigma1 E₁ * sigma2 E₂) (sigma1 E₂ * sigma2 E₁) ≤ μ⁻¹ * (sigma1 E₂ * sigma1 E₁) := by
    have h1' : sigma1 E₂ * sigma2 E₁ ≤ μ⁻¹ * (sigma1 E₂ * sigma1 E₁) := by
      have hs2₁ : sigma2 E₁ ≤ μ⁻¹ * sigma1 E₁ := (div_le_iff₀ hs1₁).1 h₁
      calc sigma1 E₂ * sigma2 E₁ ≤ sigma1 E₂ * (μ⁻¹ * sigma1 E₁) :=
            mul_le_mul_of_nonneg_left hs2₁ hs1₂.le
        _ = μ⁻¹ * (sigma1 E₂ * sigma1 E₁) := by ring
    have h2' : sigma1 E₁ * sigma2 E₂ ≤ μ⁻¹ * (sigma1 E₂ * sigma1 E₁) := by
      have hs2₂ : sigma2 E₂ ≤ μ⁻¹ * sigma1 E₂ := (div_le_iff₀ hs1₂).1 h₂
      calc sigma1 E₁ * sigma2 E₂ ≤ sigma1 E₁ * (μ⁻¹ * sigma1 E₂) :=
            mul_le_mul_of_nonneg_left hs2₂ hs1₁.le
        _ = μ⁻¹ * (sigma1 E₂ * sigma1 E₁) := by ring
    exact max_le h2' h1'
  have hcond :
      4 * max (sigma1 E₁ * sigma2 E₂) (sigma1 E₂ * sigma2 E₁) < sigma1 (E₂ * E₁) := by
    have hden : 0 < sigma1 E₂ * sigma1 E₁ := mul_pos hs1₂ hs1₁
    calc 4 * max (sigma1 E₁ * sigma2 E₂) (sigma1 E₂ * sigma2 E₁)
        ≤ 4 * (μ⁻¹ * (sigma1 E₂ * sigma1 E₁)) := mul_le_mul_of_nonneg_left hmax_le (by norm_num)
      _ = (4 * μ⁻¹) * (sigma1 E₂ * sigma1 E₁) := by ring
      _ < μ ^ (-(1 : ℝ) / 4) * (sigma1 E₂ * sigma1 E₁) := mul_lt_mul_of_pos_right h4inv hden
      _ ≤ sigma1 (E₂ * E₁) := (le_div_iff₀ hden).1 hlow_ratio
  obtain ⟨_, _, hnd₁, hnd₂, ⟨_, hhigh⟩, _⟩ := norm_to_angle hcond
  exact ⟨hnd₁, hnd₂, lt_of_le_of_lt hlow_ratio hhigh⟩

/-- Existential-universal form of Corollary `\label{c:NormToAngle}` (L1061–1078) matching the
paper's universal constant convention $d(s(E_2), u(E_1)) > c \mu^{-1/4}$. -/
theorem cor_norm_to_angle_exists :
    ∃ c μ₀ : ℝ, 0 < c ∧ 1 < μ₀ ∧
      ∀ {μ : ℝ}, μ₀ ≤ μ → ∀ {E₁ E₂ : Mat2ℂ},
        E₁ ≠ 0 → E₂ ≠ 0 → E₂ * E₁ ≠ 0 →
        sigma1 E₁ * sigma1 E₂ / sigma1 (E₂ * E₁) ≤ μ ^ ((1 : ℝ) / 4) →
        sigma2 E₁ / sigma1 E₁ ≤ μ⁻¹ → sigma2 E₂ / sigma1 E₂ ≤ μ⁻¹ →
        ¬ IsDegenerate E₁ ∧ ¬ IsDegenerate E₂ ∧
          c * μ ^ (-(1 : ℝ) / 4) < cp1Dist (sDir E₂) (uDir E₁) :=
  ⟨1, 16, one_pos, by norm_num, fun {_} hμ {_ _} hE₁ hE₂ hE₂E₁ hprod h₁ h₂ ↦ by
    simpa [one_mul] using cor_norm_to_angle hμ hE₁ hE₂ hE₂E₁ hprod h₁ h₂⟩

end CorNormToAngle

/-! ### 4. Lemma `\label{l:NormDirectionControl1}` and Erratum 3 -/

section NormDirectionControl

private theorem not_isDegenerate_of_gap {μ : ℝ} (hμ : 1 < μ) {E : Mat2ℂ} (hE : E ≠ 0)
    (hgap : sigma2 E / sigma1 E ≤ μ⁻¹) : ¬ IsDegenerate E := by
  have hs1 : 0 < sigma1 E := sigma1_pos_iff.2 hE
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  rw [not_isDegenerate_iff]
  have hle : sigma2 E ≤ μ⁻¹ * sigma1 E := (div_le_iff₀ hs1).1 hgap
  nlinarith

private theorem sixteen_inv_lt_cp1Dist {c μ : ℝ} (hc : 0 < c) (hμ : 1 < μ) {E₁ E₂ : Mat2ℂ}
    (hdist : c * μ ^ (-(1 : ℝ) / 4) < cp1Dist (sDir E₂) (uDir E₁))
    (hμc : 16 / c ≤ μ ^ ((3 : ℝ) / 4)) :
    16 * μ⁻¹ < cp1Dist (sDir E₂) (uDir E₁) := by
  have hμ_pos : 0 < μ := by linarith
  have h16_le : 16 ≤ c * μ ^ ((3 : ℝ) / 4) := by
    have h := mul_le_mul_of_nonneg_left hμc hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at h
  have hexp : μ ^ ((3 : ℝ) / 4) * μ⁻¹ = μ ^ (-(1 : ℝ) / 4) := by
    rw [← Real.rpow_neg_one μ, ← Real.rpow_add hμ_pos]; norm_num
  have hle : 16 * μ⁻¹ ≤ c * μ ^ (-(1 : ℝ) / 4) := by
    calc 16 * μ⁻¹ ≤ (c * μ ^ ((3 : ℝ) / 4)) * μ⁻¹ :=
          mul_le_mul_of_nonneg_right h16_le (inv_pos.2 hμ_pos).le
      _ = c * (μ ^ ((3 : ℝ) / 4) * μ⁻¹) := by ring
      _ = c * μ ^ (-(1 : ℝ) / 4) := by rw [hexp]
  exact lt_of_le_of_lt hle hdist

/-- Lower bound on the product operator norm $\sigma_1(E_2 E_1)$ in terms of the singular-direction
separation $d(s(E_2), u(E_1))$:
$$\frac{d(s(E_2), u(E_1))}{4} \sigma_1(E_1) \sigma_1(E_2) \le \sigma_1(E_2 E_1).$$ -/
theorem sigma1_mul_ge_quarter_cp1Dist {c μ : ℝ} (hc : 0 < c) (hμ : 1 < μ)
    {E₁ E₂ : Mat2ℂ} (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0)
    (h₁ : sigma2 E₁ / sigma1 E₁ ≤ μ⁻¹) (h₂ : sigma2 E₂ / sigma1 E₂ ≤ μ⁻¹)
    (hdist : c * μ ^ (-(1 : ℝ) / 4) < cp1Dist (sDir E₂) (uDir E₁))
    (hμc : 16 / c ≤ μ ^ ((3 : ℝ) / 4)) :
    (cp1Dist (sDir E₂) (uDir E₁) / 4) * sigma1 E₁ * sigma1 E₂ ≤ sigma1 (E₂ * E₁) := by
  have hs1₁ : 0 < sigma1 E₁ := sigma1_pos_iff.2 hE₁
  have hs1₂ : 0 < sigma1 E₂ := sigma1_pos_iff.2 hE₂
  have hnd₁ : ¬ IsDegenerate E₁ := not_isDegenerate_of_gap hμ hE₁ h₁
  have hnd₂ : ¬ IsDegenerate E₂ := not_isDegenerate_of_gap hμ hE₂ h₂
  have h16 := sixteen_inv_lt_cp1Dist hc hμ hdist hμc
  have habs := abs_sigma1_mul_sub_half_cp1Dist_le hnd₁ hnd₂
  have hlow := (abs_le.1 habs).1
  have hmax_le :
      max (sigma1 E₂ * sigma2 E₁) (sigma2 E₂ * sigma1 E₁) ≤ μ⁻¹ * (sigma1 E₂ * sigma1 E₁) := by
    have h1' : sigma1 E₂ * sigma2 E₁ ≤ μ⁻¹ * (sigma1 E₂ * sigma1 E₁) := by
      have hs2₁ : sigma2 E₁ ≤ μ⁻¹ * sigma1 E₁ := (div_le_iff₀ hs1₁).1 h₁
      calc sigma1 E₂ * sigma2 E₁ ≤ sigma1 E₂ * (μ⁻¹ * sigma1 E₁) :=
            mul_le_mul_of_nonneg_left hs2₁ hs1₂.le
        _ = μ⁻¹ * (sigma1 E₂ * sigma1 E₁) := by ring
    have h2' : sigma2 E₂ * sigma1 E₁ ≤ μ⁻¹ * (sigma1 E₂ * sigma1 E₁) := by
      have hs2₂ : sigma2 E₂ ≤ μ⁻¹ * sigma1 E₂ := (div_le_iff₀ hs1₂).1 h₂
      calc sigma2 E₂ * sigma1 E₁ ≤ (μ⁻¹ * sigma1 E₂) * sigma1 E₁ :=
            mul_le_mul_of_nonneg_right hs2₂ hs1₁.le
        _ = μ⁻¹ * (sigma1 E₂ * sigma1 E₁) := by ring
    exact max_le h1' h2'
  have hprod_pos : 0 < sigma1 E₂ * sigma1 E₁ := mul_pos hs1₂ hs1₁
  have hμinv : 0 < μ⁻¹ := inv_pos.2 (by linarith)
  have hdiff : (cp1Dist (sDir E₂) (uDir E₁) / 4) * (sigma1 E₂ * sigma1 E₁) ≤
      (cp1Dist (sDir E₂) (uDir E₁) / 2 - 2 * μ⁻¹) * (sigma1 E₂ * sigma1 E₁) := by
    apply mul_le_mul_of_nonneg_right _ hprod_pos.le
    linarith
  calc (cp1Dist (sDir E₂) (uDir E₁) / 4) * sigma1 E₁ * sigma1 E₂
      = (cp1Dist (sDir E₂) (uDir E₁) / 4) * (sigma1 E₂ * sigma1 E₁) := by ring
    _ ≤ (cp1Dist (sDir E₂) (uDir E₁) / 2 - 2 * μ⁻¹) * (sigma1 E₂ * sigma1 E₁) := hdiff
    _ = (cp1Dist (sDir E₂) (uDir E₁) / 2) * sigma1 E₂ * sigma1 E₁ -
          2 * (μ⁻¹ * (sigma1 E₂ * sigma1 E₁)) := by ring
    _ ≤ sigma1 (E₂ * E₁) := by linarith

private theorem sDir_control_one {c μ : ℝ} (hc : 0 < c) (hμ : 1 < μ)
    {E₁ E₂ : Mat2ℂ} (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0)
    (h₁ : sigma2 E₁ / sigma1 E₁ ≤ μ⁻¹) (h₂ : sigma2 E₂ / sigma1 E₂ ≤ μ⁻¹)
    (hdist : c * μ ^ (-(1 : ℝ) / 4) < cp1Dist (sDir E₂) (uDir E₁))
    (hμc : 16 / c ≤ μ ^ ((3 : ℝ) / 4)) :
    E₂ * E₁ ≠ 0 ∧
      (sigma2 (E₂ * E₁) / sigma1 (E₂ * E₁) ≤
        16 * (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) *
          (cp1Dist (sDir E₂) (uDir E₁)) ^ (-2 : ℤ) ∧
        16 * (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) *
          (cp1Dist (sDir E₂) (uDir E₁)) ^ (-2 : ℤ) < (16 / c ^ 2) * μ ^ (-(3 : ℝ) / 2)) ∧
      (cp1Dist (sDir E₁) (sDir (E₂ * E₁)) ≤
        10 * (sigma2 E₁ / sigma1 E₁) * (cp1Dist (sDir E₂) (uDir E₁))⁻¹ ∧
        10 * (sigma2 E₁ / sigma1 E₁) * (cp1Dist (sDir E₂) (uDir E₁))⁻¹ <
          (10 / c) * μ ^ (-(3 : ℝ) / 4)) := by
  have hμ_pos : 0 < μ := by linarith
  have hs1₁ : 0 < sigma1 E₁ := sigma1_pos_iff.2 hE₁
  have hs1₂ : 0 < sigma1 E₂ := sigma1_pos_iff.2 hE₂
  let d : ℝ := cp1Dist (sDir E₂) (uDir E₁)
  have hcμ_pos : 0 < c * μ ^ (-(1 : ℝ) / 4) := mul_pos hc (Real.rpow_pos_of_pos hμ_pos _)
  have hd_pos : 0 < d := lt_trans hcμ_pos hdist
  have h16 : 16 * μ⁻¹ < d := sixteen_inv_lt_cp1Dist hc hμ hdist hμc
  have hsig_ge : (d / 4) * sigma1 E₁ * sigma1 E₂ ≤ sigma1 (E₂ * E₁) :=
    sigma1_mul_ge_quarter_cp1Dist hc hμ hE₁ hE₂ h₁ h₂ hdist hμc
  have hsig_pos : 0 < sigma1 (E₂ * E₁) :=
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith) hs1₁) hs1₂) hsig_ge
  have hE₂E₁ : E₂ * E₁ ≠ 0 := sigma1_pos_iff.1 hsig_pos
  have hnorm1 :
      sigma2 (E₂ * E₁) / sigma1 (E₂ * E₁) ≤
        16 * (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) * d ^ (-2 : ℤ) := by
    have hdet : sigma1 (E₂ * E₁) * sigma2 (E₂ * E₁) =
        sigma1 E₁ * sigma2 E₁ * (sigma1 E₂ * sigma2 E₂) := by
      rw [sigma1_mul_sigma2, Matrix.det_mul, norm_mul, ← sigma1_mul_sigma2 E₂,
        ← sigma1_mul_sigma2 E₁]
      ring
    have hratio : sigma2 (E₂ * E₁) / sigma1 (E₂ * E₁) =
        (sigma1 E₁ * sigma2 E₁ * (sigma1 E₂ * sigma2 E₂)) / sigma1 (E₂ * E₁) ^ 2 := by
      rw [← hdet, sq]
      field_simp [hsig_pos.ne']
    have hsq_pos : 0 < ((d / 4) * sigma1 E₁ * sigma1 E₂) ^ 2 := by positivity
    have hsq_le : ((d / 4) * sigma1 E₁ * sigma1 E₂) ^ 2 ≤ sigma1 (E₂ * E₁) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsig_ge 2
    have hnum_nn : 0 ≤ sigma1 E₁ * sigma2 E₁ * (sigma1 E₂ * sigma2 E₂) :=
      mul_nonneg (mul_nonneg hs1₁.le (sigma2_nonneg E₁)) (mul_nonneg hs1₂.le (sigma2_nonneg E₂))
    have hdiv_le :
        (sigma1 E₁ * sigma2 E₁ * (sigma1 E₂ * sigma2 E₂)) / sigma1 (E₂ * E₁) ^ 2 ≤
          (sigma1 E₁ * sigma2 E₁ * (sigma1 E₂ * sigma2 E₂)) /
            ((d / 4) * sigma1 E₁ * sigma1 E₂) ^ 2 :=
      div_le_div_of_nonneg_left hnum_nn hsq_pos hsq_le
    have heq :
        (sigma1 E₁ * sigma2 E₁ * (sigma1 E₂ * sigma2 E₂)) /
            ((d / 4) * sigma1 E₁ * sigma1 E₂) ^ 2 =
          16 * (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) * d ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast]
      field_simp [hs1₁.ne', hs1₂.ne', hd_pos.ne']
      ring
    rw [hratio, ← heq]
    exact hdiv_le
  have hnorm2 :
      16 * (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) * d ^ (-2 : ℤ) <
        (16 / c ^ 2) * μ ^ (-(3 : ℝ) / 2) := by
    have hrat_le : sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂) ≤ μ⁻¹ * μ⁻¹ := by
      rw [mul_div_mul_comm]
      exact mul_le_mul h₁ h₂ (div_nonneg (sigma2_nonneg E₂) hs1₂.le) (inv_pos.2 hμ_pos).le
    have hzpow_lt : d ^ (-2 : ℤ) < (c * μ ^ (-(1 : ℝ) / 4)) ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, _root_.zpow_neg, _root_.zpow_neg,
        zpow_natCast, zpow_natCast]
      exact inv_lt_inv₀ (sq_pos_of_pos hd_pos) (sq_pos_of_pos hcμ_pos) |>.2
        (pow_lt_pow_left₀ hdist hcμ_pos.le (by norm_num))
    have hdz_pos : 0 < d ^ (-2 : ℤ) := zpow_pos hd_pos _
    have hprod_lt :
        (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) * d ^ (-2 : ℤ) <
          (μ⁻¹ * μ⁻¹) * (c * μ ^ (-(1 : ℝ) / 4)) ^ (-2 : ℤ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrat_le hdz_pos.le)
        (mul_lt_mul_of_pos_left hzpow_lt (mul_pos (inv_pos.2 hμ_pos) (inv_pos.2 hμ_pos)))
    have hrhs_eq :
        16 * ((μ⁻¹ * μ⁻¹) * (c * μ ^ (-(1 : ℝ) / 4)) ^ (-2 : ℤ)) =
          (16 / c ^ 2) * μ ^ (-(3 : ℝ) / 2) := by
      have hrpow_z : (μ ^ (-(1 : ℝ) / 4)) ^ (-2 : ℤ) = μ ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hμ_pos.le]; norm_num
      have hrpow_tot : μ⁻¹ * μ⁻¹ * μ ^ ((1 : ℝ) / 2) = μ ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_neg_one μ, ← Real.rpow_add hμ_pos, ← Real.rpow_add hμ_pos]; norm_num
      rw [mul_zpow, hrpow_z, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, _root_.zpow_neg,
        zpow_natCast, ← hrpow_tot]
      ring
    rw [mul_assoc, ← hrhs_eq]
    exact mul_lt_mul_of_pos_left hprod_lt (by norm_num)
  have hsDir1 :
      cp1Dist (sDir E₁) (sDir (E₂ * E₁)) ≤ 10 * (sigma2 E₁ / sigma1 E₁) * d⁻¹ := by
    obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule (sDir E₁)
    have hAv : ‖(E₂ * E₁).toEuclideanLin v‖ ≤ sigma1 E₂ * sigma2 E₁ := by
      have hcomp : (E₂ * E₁).toEuclideanLin v = E₂.toEuclideanLin (E₁.toEuclideanLin v) := by
        ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hcomp]
      calc ‖E₂.toEuclideanLin (E₁.toEuclideanLin v)‖
          ≤ sigma1 E₂ * ‖E₁.toEuclideanLin v‖ := norm_toEuclideanLin_le_sigma1 E₂ _
        _ = sigma1 E₂ * sigma2 E₁ := by rw [norm_apply_sDir E₁ hv_norm hv_mem]
    have hloc := cp1Dist_sDir_le_of_norm_apply_le hE₂E₁ hv_norm hv_mem hAv
    have hterm1 :
        sigma1 E₂ * sigma2 E₁ / sigma1 (E₂ * E₁) ≤ 4 * (sigma2 E₁ / sigma1 E₁) * d⁻¹ := by
      have hden_pos : 0 < (d / 4) * sigma1 E₁ * sigma1 E₂ := by positivity
      have hle := div_le_div_of_nonneg_left
        (mul_nonneg hs1₂.le (sigma2_nonneg E₁)) hden_pos hsig_ge
      have heq :
          sigma1 E₂ * sigma2 E₁ / ((d / 4) * sigma1 E₁ * sigma1 E₂) =
            4 * (sigma2 E₁ / sigma1 E₁) * d⁻¹ := by
        field_simp [hs1₁.ne', hs1₂.ne', hd_pos.ne']
      exact hle.trans_eq heq
    have hterm2 :
        sigma2 (E₂ * E₁) / sigma1 (E₂ * E₁) ≤ (sigma2 E₁ / sigma1 E₁) * d⁻¹ := by
      have hfactor : 16 * (sigma2 E₂ / sigma1 E₂) * d⁻¹ ≤ 1 := by
        have hle1 : 16 * (sigma2 E₂ / sigma1 E₂) ≤ 16 * μ⁻¹ :=
          mul_le_mul_of_nonneg_left h₂ (by norm_num)
        have hle2 : 16 * (sigma2 E₂ / sigma1 E₂) ≤ d := hle1.trans h16.le
        rw [← div_eq_mul_inv]
        exact (div_le_one hd_pos).2 hle2
      have hrew :
          16 * (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) * d ^ (-2 : ℤ) =
            (16 * (sigma2 E₂ / sigma1 E₂) * d⁻¹) * ((sigma2 E₁ / sigma1 E₁) * d⁻¹) := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast]
        field_simp [hs1₁.ne', hs1₂.ne', hd_pos.ne']
      have hnn : 0 ≤ (sigma2 E₁ / sigma1 E₁) * d⁻¹ :=
        mul_nonneg (div_nonneg (sigma2_nonneg E₁) hs1₁.le) (inv_pos.2 hd_pos).le
      calc sigma2 (E₂ * E₁) / sigma1 (E₂ * E₁)
          ≤ 16 * (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) * d ^ (-2 : ℤ) := hnorm1
        _ = (16 * (sigma2 E₂ / sigma1 E₂) * d⁻¹) * ((sigma2 E₁ / sigma1 E₁) * d⁻¹) := hrew
        _ ≤ 1 * ((sigma2 E₁ / sigma1 E₁) * d⁻¹) := mul_le_mul_of_nonneg_right hfactor hnn
        _ = (sigma2 E₁ / sigma1 E₁) * d⁻¹ := one_mul _
    calc cp1Dist (sDir E₁) (sDir (E₂ * E₁))
        ≤ 2 * (sigma1 E₂ * sigma2 E₁ + sigma2 (E₂ * E₁)) / sigma1 (E₂ * E₁) := hloc
      _ = 2 * (sigma1 E₂ * sigma2 E₁ / sigma1 (E₂ * E₁) +
            sigma2 (E₂ * E₁) / sigma1 (E₂ * E₁)) := by ring
      _ ≤ 2 * (4 * (sigma2 E₁ / sigma1 E₁) * d⁻¹ + (sigma2 E₁ / sigma1 E₁) * d⁻¹) := by linarith
      _ = 10 * (sigma2 E₁ / sigma1 E₁) * d⁻¹ := by ring
  have hsDir2 : 10 * (sigma2 E₁ / sigma1 E₁) * d⁻¹ < (10 / c) * μ ^ (-(3 : ℝ) / 4) := by
    have hinv_lt : d⁻¹ < (c * μ ^ (-(1 : ℝ) / 4))⁻¹ := inv_lt_inv₀ hd_pos hcμ_pos |>.2 hdist
    have hprod_lt : (sigma2 E₁ / sigma1 E₁) * d⁻¹ < μ⁻¹ * (c * μ ^ (-(1 : ℝ) / 4))⁻¹ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (inv_pos.2 hd_pos).le)
        (mul_lt_mul_of_pos_left hinv_lt (inv_pos.2 hμ_pos))
    have hrhs_eq : 10 * (μ⁻¹ * (c * μ ^ (-(1 : ℝ) / 4))⁻¹) = (10 / c) * μ ^ (-(3 : ℝ) / 4) := by
      have hexp : μ⁻¹ * (μ ^ (-(1 : ℝ) / 4))⁻¹ = μ ^ (-(3 : ℝ) / 4) := by
        rw [← Real.rpow_neg_one μ, ← Real.rpow_neg hμ_pos.le, ← Real.rpow_add hμ_pos]; norm_num
      rw [mul_inv, show 10 * (μ⁻¹ * (c⁻¹ * (μ ^ (-(1 : ℝ) / 4))⁻¹)) =
        (10 / c) * (μ⁻¹ * (μ ^ (-(1 : ℝ) / 4))⁻¹) by ring, hexp]
    rw [mul_assoc, ← hrhs_eq]
    exact mul_lt_mul_of_pos_left hprod_lt (by norm_num)
  exact ⟨hE₂E₁, ⟨hnorm1, hnorm2⟩, ⟨hsDir1, hsDir2⟩⟩

/-- Lemma `\label{l:NormDirectionControl1}` (L1080–1135, explicit constants $16$ and $10$,
repaired with `$\le$' on the first inequalities): if $c > 0$, $\mu > 1$, $16 / c \le \mu^{3/4}$,
$E_1, E_2 \neq 0$, $\sigma_2(E_i) / \sigma_1(E_i) \le \mu^{-1}$, and
$d(s(E_2), u(E_1)) > c \mu^{-1/4}$, then $E_2 E_1$ is nonzero and non-degenerate and satisfies
`\eqref{eq:NormControl1}`, `\eqref{eq:SControl1}`, and `\eqref{eq:UControl1}`. -/
theorem norm_direction_control_one {c μ : ℝ} (hc : 0 < c) (hμ : 1 < μ)
    {E₁ E₂ : Mat2ℂ} (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0)
    (h₁ : sigma2 E₁ / sigma1 E₁ ≤ μ⁻¹) (h₂ : sigma2 E₂ / sigma1 E₂ ≤ μ⁻¹)
    (hdist : c * μ ^ (-(1 : ℝ) / 4) < cp1Dist (sDir E₂) (uDir E₁))
    (hμc : 16 / c ≤ μ ^ ((3 : ℝ) / 4)) :
    E₂ * E₁ ≠ 0 ∧ ¬ IsDegenerate (E₂ * E₁) ∧
      (sigma2 (E₂ * E₁) / sigma1 (E₂ * E₁) ≤
        16 * (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) *
          (cp1Dist (sDir E₂) (uDir E₁)) ^ (-2 : ℤ) ∧
        16 * (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) *
          (cp1Dist (sDir E₂) (uDir E₁)) ^ (-2 : ℤ) < (16 / c ^ 2) * μ ^ (-(3 : ℝ) / 2)) ∧
      (cp1Dist (sDir E₁) (sDir (E₂ * E₁)) ≤
        10 * (sigma2 E₁ / sigma1 E₁) * (cp1Dist (sDir E₂) (uDir E₁))⁻¹ ∧
        10 * (sigma2 E₁ / sigma1 E₁) * (cp1Dist (sDir E₂) (uDir E₁))⁻¹ <
          (10 / c) * μ ^ (-(3 : ℝ) / 4)) ∧
      (cp1Dist (uDir E₂) (uDir (E₂ * E₁)) ≤
        10 * (sigma2 E₂ / sigma1 E₂) * (cp1Dist (sDir E₂) (uDir E₁))⁻¹ ∧
        10 * (sigma2 E₂ / sigma1 E₂) * (cp1Dist (sDir E₂) (uDir E₁))⁻¹ <
          (10 / c) * μ ^ (-(3 : ℝ) / 4)) := by
  have hμ_pos : 0 < μ := by linarith
  obtain ⟨hE₂E₁, ⟨hnorm1, hnorm2⟩, ⟨hs1, hs2⟩⟩ :=
    sDir_control_one hc hμ hE₁ hE₂ h₁ h₂ hdist hμc
  have hnd : ¬ IsDegenerate (E₂ * E₁) := by
    have hsq : (16 / c) ^ 2 ≤ μ ^ ((3 : ℝ) / 2) := by
      have h1 := pow_le_pow_left₀ (by positivity) hμc 2
      have h2 : (μ ^ ((3 : ℝ) / 4)) ^ 2 = μ ^ ((3 : ℝ) / 2) := by
        rw [sq, ← Real.rpow_add hμ_pos]; norm_num
      rwa [h2] at h1
    have hbound : (16 / c ^ 2) * μ ^ (-(3 : ℝ) / 2) ≤ 1 / 16 := by
      have hinv : μ ^ (-(3 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hμ_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hμ_pos.le (-(3 : ℝ) / 2))
      rw [hinv] at hmul
      have hrew : μ ^ (-(3 : ℝ) / 2) * (16 / c) ^ 2 =
          16 * ((16 / c ^ 2) * μ ^ (-(3 : ℝ) / 2)) := by ring
      linarith
    have hlt1 : sigma2 (E₂ * E₁) / sigma1 (E₂ * E₁) < 1 :=
      lt_of_lt_of_le (lt_of_le_of_lt hnorm1 hnorm2) (by linarith)
    rw [not_isDegenerate_iff]
    exact (div_lt_one (sigma1_pos_iff.2 hE₂E₁)).1 hlt1
  have hE₂H : E₂ᴴ ≠ 0 := fun h ↦ hE₂ (by simpa using congrArg Matrix.conjTranspose h)
  have hE₁H : E₁ᴴ ≠ 0 := fun h ↦ hE₁ (by simpa using congrArg Matrix.conjTranspose h)
  have hdistH : cp1Dist (sDir E₁ᴴ) (uDir E₂ᴴ) = cp1Dist (sDir E₂) (uDir E₁) := by
    rw [← cp1Perp_uDir E₁, uDir_def E₂ᴴ, Matrix.conjTranspose_conjTranspose, cp1Dist_cp1Perp,
      cp1Dist_comm]
  have hu_ctrl := sDir_control_one hc hμ hE₂H hE₁H
    (by simpa [sigma1_conjTranspose, sigma2_conjTranspose] using h₂)
    (by simpa [sigma1_conjTranspose, sigma2_conjTranspose] using h₁)
    (by rwa [hdistH]) hμc
  have hu_dist : cp1Dist (sDir E₂ᴴ) (sDir (E₁ᴴ * E₂ᴴ)) = cp1Dist (uDir E₂) (uDir (E₂ * E₁)) := by
    rw [← Matrix.conjTranspose_mul, ← cp1Perp_uDir E₂, ← cp1Perp_uDir (E₂ * E₁), cp1Dist_cp1Perp]
  obtain ⟨_, _, hu1, hu2⟩ := hu_ctrl
  rw [hu_dist, hdistH, sigma1_conjTranspose, sigma2_conjTranspose] at hu1
  rw [hdistH, sigma1_conjTranspose, sigma2_conjTranspose] at hu2
  exact ⟨hE₂E₁, hnd, ⟨hnorm1, hnorm2⟩, ⟨hs1, hs2⟩, ⟨hu1, hu2⟩⟩

/-- Erratum 3 rank-1 strictness counterexample: for $E_1 = E_2 = \mathrm{diag}(1, 0)$, all
hypotheses of Lemma `\label{l:NormDirectionControl1}` hold for every $c \in (0, 2]$ and $\mu > 1$,
yet for every $C \in \mathbb{R}$, the first strict `$<$' inequality in each of
`\eqref{eq:NormControl1}`, `\eqref{eq:SControl1}`, and `\eqref{eq:UControl1}` fails because both
sides vanish. -/
theorem erratum3_rank1_strict_counterexample :
    ∃ E₁ E₂ : Mat2ℂ, E₁ ≠ 0 ∧ E₂ ≠ 0 ∧ ¬ IsDegenerate E₁ ∧ ¬ IsDegenerate E₂ ∧
      (∀ {c μ : ℝ}, 0 < c → c ≤ 2 → 1 < μ →
        sigma2 E₁ / sigma1 E₁ ≤ μ⁻¹ ∧ sigma2 E₂ / sigma1 E₂ ≤ μ⁻¹ ∧
        c * μ ^ (-(1 : ℝ) / 4) < cp1Dist (sDir E₂) (uDir E₁)) ∧
      ∀ C : ℝ,
        ¬ (sigma2 (E₂ * E₁) / sigma1 (E₂ * E₁) <
            C * (sigma2 E₁ * sigma2 E₂ / (sigma1 E₁ * sigma1 E₂)) *
              (cp1Dist (sDir E₂) (uDir E₁)) ^ (-2 : ℤ)) ∧
        ¬ (cp1Dist (sDir E₁) (sDir (E₂ * E₁)) <
            C * (sigma2 E₁ / sigma1 E₁) * (cp1Dist (sDir E₂) (uDir E₁))⁻¹) ∧
        ¬ (cp1Dist (uDir E₂) (uDir (E₂ * E₁)) <
            C * (sigma2 E₂ / sigma1 E₂) * (cp1Dist (sDir E₂) (uDir E₁))⁻¹) := by
  let E : Mat2ℂ := Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]
  have hprops := diagonal_one_props (δ := (0 : ℝ)) le_rfl zero_lt_one
  simp only [Complex.ofReal_zero] at hprops
  obtain ⟨hEne, hnd, hs1, hs2, _, _, hdist⟩ := hprops
  have hEE : E * E = E := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp
  refine ⟨E, E, hEne, hEne, hnd, hnd, fun {c μ} hc hc2 hμ ↦ ?_, fun C ↦ ?_⟩
  · have hμ_pos : 0 < μ := by linarith
    have hrpow_lt : μ ^ (-(1 : ℝ) / 4) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hμ (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [hs1, hs2, zero_div]; exact (inv_pos.2 hμ_pos).le
    · rw [hs1, hs2, zero_div]; exact (inv_pos.2 hμ_pos).le
    · rw [hdist]; nlinarith
  · rw [hEE, hs1, hs2, cp1Dist_self, cp1Dist_self]
    norm_num

end NormDirectionControl

end Papers.arxiv_2501_15940
