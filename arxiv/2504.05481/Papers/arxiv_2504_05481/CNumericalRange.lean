module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan O'Loughlin, "Describing the Numerical
   Range and $C$-Numerical Range of Matrices via Their Unitary Orbits and the Joukowsky
   Transform", arXiv:2504.05481, https://arxiv.org/abs/2504.05481. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05481.Defs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Explicit $2 \times 2$ and Rank-One $C$-Numerical Range Descriptions

For square complex matrices $A, C \in M_n(\mathbb{C})$, this module establishes explicit geometric
descriptions of the Goldberg--Straus $C$-numerical range
$W_C(A) = \{\mathrm{tr}(C X) : X \in \mathcal{U}(A)\}$ in two regimes:

1. **$2 \times 2$ $C$-numerical ranges via Joukowsky transforms and phase normalization**:
   For real anti-diagonal matrices $\mathrm{offDiagTwo}(b_i, c_i)$ with $0 \le c_i \le b_i$,
   $W_{C_0}(A_0)$ equals the convex hull of the unit-circle image of
   $J_{c_1 c_2, b_1 b_2}$ and therefore the axis-aligned solid ellipse with semi-axes
   $b_1 b_2 + c_1 c_2$ and $b_1 b_2 - c_1 c_2$. Combining unitary reduction with traceless phase
   normalization identifies $W_C(A)$ and $\partial W_C(A)$ in closed form for arbitrary
   $A, C \in M_2(\mathbb{C})$, yielding convexity of $W_C(A)$ on $\mathrm{Fin}\,2$.
2. **Rank-one / single-row $C$-numerical ranges as unions of closed disks ($n \ge 3$)**:
   Whenever $C$ vanishes outside a single row $i_0$, $W_C(A)$ admits an exact Euclidean sphere
   parametrization on $\{j \ne i_0\}$, which for $\mathrm{card}\,\iota \ge 3$ collapses fiberwise to
   the union of closed disks centered at $C_{i_0,i_0} \langle h, A h \rangle$ of radius
   $\sqrt{\|A h\|^2 - |\langle h, A h \rangle|^2} \cdot (\sum_{j \ne i_0} |C_{i_0,j}|^2)^{1/2}$.
   Consequently $W_C(A)$ depends on the off-diagonal entries of row $i_0$ only through their
   Euclidean norm.

## Main declarations

- `Matrix.cNumericalRange_offDiagTwo_ofReal`,
  `Matrix.cNumericalRange_offDiagTwo_ofReal_eq_ellipseSet`: Joukowsky convex-hull and solid-ellipse
  formulas for $W_{\mathrm{offDiagTwo}(b_2, c_2)}(\mathrm{offDiagTwo}(b_1, c_1))$ with
  $0 \le c_i \le b_i$.
- `Matrix.cNumericalAxisSqPlus`, `Matrix.cNumericalAxisSqMinus`,
  `Matrix.cNumericalAxisSqPlus_comm`, `Matrix.cNumericalAxisSqMinus_comm`,
  `Matrix.sub_four_mul_det_re_sq_phaseNormalizedTwo_nonneg`,
  `Matrix.cNumericalAxisSqMinus_nonneg`,
  `Matrix.cNumericalAxisSqMinus_le_cNumericalAxisSqPlus`,
  `Matrix.cNumericalAxisSqPlus_nonneg`: squared semi-axis invariants $K_1^2, K_2^2$ on
  $M_2(\mathbb{C})$, symmetry, and unconditional nonnegativity / ordering bounds guarding
  `Real.sqrt`.
- `Matrix.exists_counterexample_unhalved_cNumericalRange_fin_two`: compiling disproof of the
  unhalved semi-axis formulas on $E_{0,1}$ and $E_{1,0}$.
- `Matrix.cNumericalRange_fin_two_eq_ellipseSet`,
  `Matrix.frontier_cNumericalRange_fin_two_eq_ellipseBoundary`,
  `Matrix.convex_cNumericalRange_fin_two`: closed-form solid ellipse, ellipse boundary, and
  convexity of $W_C(A)$ for arbitrary $A, C \in M_2(\mathbb{C})$.
- `Matrix.cNumericalRange_eq_sphere_of_eq_zero_of_ne`: intermediate Euclidean sphere formula for
  $W_C(A)$ when $C$ is supported in row $i_0$.
- `Matrix.cNumericalRange_eq_union_disks_of_eq_zero_of_ne`,
  `Matrix.cNumericalRange_fin_add_three_eq_union_disks`: union-of-disks characterization of
  $W_C(A)$ for single-row $C$ in dimension at least $3$.
- `Matrix.cNumericalRange_eq_of_row_norm_sq_eq`,
  `Matrix.cNumericalRange_fin_add_three_eq_of_row_norm_sq_eq`,
  `Matrix.exists_distinct_row_matrices_cNumericalRange_eq_fin_three`: invariance of $W_C(A)$ under
  preserving $C_{i_0,i_0}$ and $\sum_{j \ne i_0} |C_{i_0,j}|^2$, together with a non-normal
  `Fin 3` witness with strictly positive disk radius.

## Source correspondence

- `main.tex`:
  - Section 4 (`\label{3n}`, lines 982--990) and Section 4.1 (`\label{3.1}`, lines 994--1085):
    - `\label{Cmain}` (lines 1023--1055): `Matrix.cNumericalRange_offDiagTwo_ofReal`,
      `Matrix.cNumericalRange_offDiagTwo_ofReal_eq_ellipseSet`.
    - `\label{st}`, `\label{Kadd1}`, `\label{Kadd2}` (lines 1002--1014, 1057--1076):
      `Matrix.cNumericalAxisSqPlus`, `Matrix.cNumericalAxisSqMinus`,
      `Matrix.sub_four_mul_det_re_sq_phaseNormalizedTwo_nonneg`,
      `Matrix.cNumericalAxisSqMinus_nonneg`,
      `Matrix.cNumericalAxisSqMinus_le_cNumericalAxisSqPlus`.
    - `\label{1stC}` (lines 997--1015, 1083--1084):
      `Matrix.exists_counterexample_unhalved_cNumericalRange_fin_two`,
      `Matrix.cNumericalRange_fin_two_eq_ellipseSet`,
      `Matrix.frontier_cNumericalRange_fin_two_eq_ellipseBoundary`,
      `Matrix.convex_cNumericalRange_fin_two`.
  - Section 4.2 (`\label{3.2}`, lines 1093--1217):
    - `\label{rank1C}` (lines 1117--1165): `Matrix.cNumericalRange_eq_sphere_of_eq_zero_of_ne`.
    - `\label{uniondisk}`, `\label{rank1Cfinal}` (lines 1109--1114, 1167--1209):
      `Matrix.cNumericalRange_eq_union_disks_of_eq_zero_of_ne`,
      `Matrix.cNumericalRange_fin_add_three_eq_union_disks`.
    - Corollary 4.3 (lines 1211--1213): `Matrix.cNumericalRange_eq_of_row_norm_sq_eq`,
      `Matrix.cNumericalRange_fin_add_three_eq_of_row_norm_sq_eq`,
      `Matrix.exists_distinct_row_matrices_cNumericalRange_eq_fin_three`.
-/

public section

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate

section ComplexDecls
open Complex

namespace Papers.arxiv_2504_05481

namespace Complex

private lemma image_weightedJoukowsky_ofReal_sphere_eq_ellipseBoundary (p q : ℝ) :
    weightedJoukowsky (p : ℂ) (q : ℂ) '' Metric.sphere (0 : ℂ) 1 =
      ellipseBoundary 0 1 (p + q) |p - q| := by
  rw [image_weightedJoukowsky_sphere_one_eq_image_Icc, image_weightedJoukowsky_ofReal_exp_Icc,
    ellipseBoundary_def]
  refine image_congr fun t _ ↦ ?_
  rw [ellipseCurve_def, zero_add, one_mul]

private lemma ellipseBoundary_zero_one_subset_ellipseSet_of_le {a' b' a b : ℝ}
    (ha' : 0 ≤ a') (haa : a' ≤ a) (hb' : 0 ≤ b') (hbb : b' ≤ b) :
    ellipseBoundary 0 1 a' b' ⊆ ellipseSet 0 1 a b := by
  refine subset_of_planarSupportFun_le (isCompact_ellipseBoundary 0 1 a' b')
    (isCompact_ellipseSet 0 1 a b) (convex_ellipseSet 0 1 a b) (ellipseSet_nonempty 0 1 a b)
    fun φ _ ↦ ?_
  rw [planarSupportFun_ellipseBoundary, planarSupportFun_ellipseSet]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha' haa 2) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb' hbb 2) (sq_nonneg _)

end Complex

end Papers.arxiv_2504_05481

end ComplexDecls

section MatrixDecls
open Matrix

namespace Papers.arxiv_2504_05481

namespace Matrix

/-! ### $2 \times 2$ $C$-Numerical Range Description -/

section FinTwo

private def unitPhaseDir (w : ℂ) : ℂ :=
  if w = 0 then 1 else w / (‖w‖ : ℂ)

private lemma norm_unitPhaseDir (w : ℂ) : ‖unitPhaseDir w‖ = 1 := by
  by_cases hw : w = 0
  · simp [unitPhaseDir, hw]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    simp only [unitPhaseDir, hw, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos, div_self hpos.ne']

private lemma norm_mul_unitPhaseDir (w : ℂ) : (‖w‖ : ℂ) * unitPhaseDir w = w := by
  by_cases hw : w = 0
  · simp [unitPhaseDir, hw]
  · have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    simp only [unitPhaseDir, hw, ↓reduceIte]
    exact mul_div_cancel₀ w hne

private lemma mul_conj_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma inv_eq_conj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z⁻¹ = conj z := by
  have hmul := mul_conj_eq_one_of_norm_eq_one hz
  have hne : z ≠ 0 := fun h ↦ by simp [h] at hz
  exact inv_eq_of_mul_eq_one_right hmul

private lemma trace_offDiagTwo_conjTranspose_mul_mul (b₁ c₁ b₂ c₂ : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (offDiagTwo b₂ c₂ * (Uᴴ * offDiagTwo b₁ c₁ * U)).trace =
      (c₂ * b₁ * (conj (U 0 0) * U 1 1) + b₂ * c₁ * (U 0 0 * conj (U 1 1))) +
        (c₁ * c₂ * (U 0 1 * conj (U 1 0)) + b₁ * b₂ * (conj (U 0 1) * U 1 0)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    conjTranspose_apply, RCLike.star_def, Fin.isValue, offDiagTwo_zero_zero, offDiagTwo_zero_one,
    offDiagTwo_one_zero, offDiagTwo_one_one]
  ring

private lemma unitary_fin_two_cramer {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 ∧
      ‖U.det‖ = 1 ∧
      U 1 1 = U.det * conj (U 0 0) ∧
      U 0 1 = -U.det * conj (U 1 0) := by
  have hUUh : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hUhU : Uᴴ * U = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hr00 : U 0 0 * conj (U 0 0) + U 0 1 * conj (U 0 1) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hUUh 0) 0
  have hr01 : U 0 0 * conj (U 1 0) + U 0 1 * conj (U 1 1) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hUUh 0) 1
  have hr10 : U 1 0 * conj (U 0 0) + U 1 1 * conj (U 0 1) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hUUh 1) 0
  have hr11 : U 1 0 * conj (U 1 0) + U 1 1 * conj (U 1 1) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hUUh 1) 1
  have hc00 : conj (U 0 0) * U 0 0 + conj (U 1 0) * U 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hUhU 0) 0
  have hcol_sq : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
    rw [Complex.conj_mul', Complex.conj_mul'] at hc00
    exact Complex.ofReal_injective (by push_cast; exact hc00)
  have hdet_mul : U.det * conj U.det = 1 := by
    simpa [det_mul, det_conjTranspose] using congrArg Matrix.det hUUh
  have hdet_sq : ‖U.det‖ ^ 2 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hdet_mul
    exact Complex.ofReal_injective (by simpa using hdet_mul)
  have hdet_norm : ‖U.det‖ = 1 := by nlinarith [norm_nonneg U.det]
  refine ⟨hcol_sq, hdet_norm, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    linear_combination -U 1 1 * hr00 + U 0 1 * hr10
  · rw [Matrix.det_fin_two]
    linear_combination -U 0 1 * hr11 + U 1 1 * hr01

private lemma exists_joukowsky_comb_of_unitary_fin_two (b₁ c₁ b₂ c₂ : ℝ)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ (r s : ℝ) (ξ₀ ξ₁ : ℂ),
      0 ≤ r ∧ 0 ≤ s ∧ r ^ 2 + s ^ 2 = 1 ∧
      ξ₀ ∈ Metric.sphere (0 : ℂ) 1 ∧ ξ₁ ∈ Metric.sphere (0 : ℂ) 1 ∧
      (offDiagTwo (b₂ : ℂ) (c₂ : ℂ) * (Uᴴ * offDiagTwo (b₁ : ℂ) (c₁ : ℂ) * U)).trace =
        (r ^ 2) • Complex.weightedJoukowsky ((c₂ * b₁ : ℝ) : ℂ) ((b₂ * c₁ : ℝ) : ℂ) ξ₀ +
          (s ^ 2) • Complex.weightedJoukowsky ((c₁ * c₂ : ℝ) : ℂ) ((b₁ * b₂ : ℝ) : ℂ) ξ₁ := by
  obtain ⟨hcol_sq, hdet_norm, h11, h01⟩ := unitary_fin_two_cramer hU
  let r : ℝ := ‖U 0 0‖
  let s : ℝ := ‖U 1 0‖
  let z₀ : ℂ := unitPhaseDir (U 0 0)
  let z₁ : ℂ := unitPhaseDir (U 1 0)
  have hz₀ : ‖z₀‖ = 1 := norm_unitPhaseDir (U 0 0)
  have hz₁ : ‖z₁‖ = 1 := norm_unitPhaseDir (U 1 0)
  have hu00 : U 0 0 = (r : ℂ) * z₀ := (norm_mul_unitPhaseDir (U 0 0)).symm
  have hu10 : U 1 0 = (s : ℂ) * z₁ := (norm_mul_unitPhaseDir (U 1 0)).symm
  let ξ₀ : ℂ := U.det * conj z₀ ^ 2
  let ξ₁ : ℂ := -U.det * conj z₁ ^ 2
  have hξ₀_norm : ‖ξ₀‖ = 1 := by simp [ξ₀, hdet_norm, hz₀]
  have hξ₁_norm : ‖ξ₁‖ = 1 := by simp [ξ₁, hdet_norm, hz₁]
  have hξ₀_inv : ξ₀⁻¹ = conj U.det * z₀ ^ 2 := by
    rw [inv_eq_conj_of_norm_eq_one hξ₀_norm]
    simp [ξ₀]
  have hξ₁_inv : ξ₁⁻¹ = -conj U.det * z₁ ^ 2 := by
    rw [inv_eq_conj_of_norm_eq_one hξ₁_norm]
    simp [ξ₁]
  refine ⟨r, s, ξ₀, ξ₁, norm_nonneg _, norm_nonneg _, hcol_sq,
    by simp [hξ₀_norm], by simp [hξ₁_norm], ?_⟩
  rw [trace_offDiagTwo_conjTranspose_mul_mul, Complex.weightedJoukowsky_def,
    Complex.weightedJoukowsky_def, div_eq_mul_inv, div_eq_mul_inv, hξ₀_inv, hξ₁_inv,
    h11, h01, hu00, hu10]
  dsimp only [ξ₀, ξ₁]
  simp only [map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_mul]
  ring

private def offDiagWitnessUnitary (r s ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (r : ℂ) * Complex.exp (Complex.I * (ζ / 2 : ℝ))
      else (s : ℂ) * Complex.exp (Complex.I * (ζ : ℝ))
    else
      if j = 0 then (s : ℂ)
      else -(r : ℂ) * Complex.exp (Complex.I * (ζ / 2 : ℝ))

private lemma offDiagWitnessUnitary_zero_zero (r s ζ : ℝ) :
    offDiagWitnessUnitary r s ζ 0 0 = (r : ℂ) * Complex.exp (Complex.I * (ζ / 2 : ℝ)) := rfl

private lemma offDiagWitnessUnitary_zero_one (r s ζ : ℝ) :
    offDiagWitnessUnitary r s ζ 0 1 = (s : ℂ) * Complex.exp (Complex.I * (ζ : ℝ)) := rfl

private lemma offDiagWitnessUnitary_one_zero (r s ζ : ℝ) :
    offDiagWitnessUnitary r s ζ 1 0 = (s : ℂ) := rfl

private lemma offDiagWitnessUnitary_one_one (r s ζ : ℝ) :
    offDiagWitnessUnitary r s ζ 1 1 = -(r : ℂ) * Complex.exp (Complex.I * (ζ / 2 : ℝ)) := rfl

private lemma offDiagWitnessUnitary_mem_unitaryGroup {r s : ℝ} (hrs : r ^ 2 + s ^ 2 = 1)
    (ζ : ℝ) : offDiagWitnessUnitary r s ζ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hrsC : (r : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
    exact_mod_cast hrs
  have hexp_half : Complex.exp (Complex.I * (ζ / 2 : ℝ)) *
      conj (Complex.exp (Complex.I * (ζ / 2 : ℝ))) = 1 :=
    mul_conj_eq_one_of_norm_eq_one (Complex.norm_exp_I_mul_ofReal _)
  have hexp_full : Complex.exp (Complex.I * (ζ : ℝ)) *
      conj (Complex.exp (Complex.I * (ζ : ℝ))) = 1 :=
    mul_conj_eq_one_of_norm_eq_one (Complex.norm_exp_I_mul_ofReal _)
  have hexp_sq : Complex.exp (Complex.I * (ζ : ℝ)) =
      Complex.exp (Complex.I * (ζ / 2 : ℝ)) * Complex.exp (Complex.I * (ζ / 2 : ℝ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · change (offDiagWitnessUnitary r s ζ * (offDiagWitnessUnitary r s ζ)ᴴ) 0 0 = 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply,
      RCLike.star_def, offDiagWitnessUnitary_zero_zero, offDiagWitnessUnitary_zero_one]
    simp only [map_mul, Complex.conj_ofReal]
    linear_combination (r : ℂ) ^ 2 * hexp_half + (s : ℂ) ^ 2 * hexp_full + hrsC
  · change (offDiagWitnessUnitary r s ζ * (offDiagWitnessUnitary r s ζ)ᴴ) 0 1 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply,
      RCLike.star_def, offDiagWitnessUnitary_zero_zero, offDiagWitnessUnitary_zero_one,
      offDiagWitnessUnitary_one_zero, offDiagWitnessUnitary_one_one]
    simp only [map_mul, map_neg, Complex.conj_ofReal]
    rw [hexp_sq]
    linear_combination -(r : ℂ) * (s : ℂ) * Complex.exp (Complex.I * (ζ / 2 : ℝ)) * hexp_half
  · change (offDiagWitnessUnitary r s ζ * (offDiagWitnessUnitary r s ζ)ᴴ) 1 0 = 0
    have hexp_conj : conj (Complex.exp (Complex.I * (ζ : ℝ))) =
        conj (Complex.exp (Complex.I * (ζ / 2 : ℝ))) *
          conj (Complex.exp (Complex.I * (ζ / 2 : ℝ))) := by
      rw [hexp_sq, map_mul]
    rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply,
      RCLike.star_def, offDiagWitnessUnitary_zero_zero, offDiagWitnessUnitary_zero_one,
      offDiagWitnessUnitary_one_zero, offDiagWitnessUnitary_one_one]
    simp only [map_mul, Complex.conj_ofReal]
    rw [hexp_conj]
    linear_combination -(r : ℂ) * (s : ℂ) *
      conj (Complex.exp (Complex.I * (ζ / 2 : ℝ))) * hexp_half
  · change (offDiagWitnessUnitary r s ζ * (offDiagWitnessUnitary r s ζ)ᴴ) 1 1 = 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply,
      RCLike.star_def, offDiagWitnessUnitary_one_zero, offDiagWitnessUnitary_one_one]
    simp only [map_mul, map_neg, Complex.conj_ofReal]
    linear_combination (r : ℂ) ^ 2 * hexp_half + hrsC

private lemma trace_offDiagWitnessUnitary (b₁ c₁ b₂ c₂ r s ζ : ℝ) :
    (offDiagTwo (b₂ : ℂ) (c₂ : ℂ) *
        ((offDiagWitnessUnitary r s ζ)ᴴ * offDiagTwo (b₁ : ℂ) (c₁ : ℂ) *
          offDiagWitnessUnitary r s ζ)).trace =
      (r ^ 2) • (-((c₂ * b₁ + b₂ * c₁ : ℝ) : ℂ)) +
        (s ^ 2) • Complex.weightedJoukowsky ((c₁ * c₂ : ℝ) : ℂ) ((b₁ * b₂ : ℝ) : ℂ)
          (Complex.exp (Complex.I * (ζ : ℝ))) := by
  have hexp_half : Complex.exp (Complex.I * (ζ / 2 : ℝ)) *
      conj (Complex.exp (Complex.I * (ζ / 2 : ℝ))) = 1 :=
    mul_conj_eq_one_of_norm_eq_one (Complex.norm_exp_I_mul_ofReal _)
  have hexp_inv : (Complex.exp (Complex.I * (ζ : ℝ)))⁻¹ =
      conj (Complex.exp (Complex.I * (ζ : ℝ))) :=
    inv_eq_conj_of_norm_eq_one (Complex.norm_exp_I_mul_ofReal _)
  rw [trace_offDiagTwo_conjTranspose_mul_mul, Complex.weightedJoukowsky_def, div_eq_mul_inv,
    hexp_inv, offDiagWitnessUnitary_zero_zero, offDiagWitnessUnitary_zero_one,
    offDiagWitnessUnitary_one_zero, offDiagWitnessUnitary_one_one]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination
    -((c₂ : ℂ) * (b₁ : ℂ) + (b₂ : ℂ) * (c₁ : ℂ)) * (r : ℂ) ^ 2 * hexp_half

/-- For real anti-diagonal $2 \times 2$ matrices with $0 \le c_1 \le b_1$ and $0 \le c_2 \le b_2$,
the $C$-numerical range of `Matrix.offDiagTwo b₁ c₁` relative to `Matrix.offDiagTwo b₂ c₂` equals
the axis-aligned solid ellipse `Complex.ellipseSet 0 1 (b₁ * b₂ + c₁ * c₂) (b₁ * b₂ - c₁ * c₂)`. -/
theorem cNumericalRange_offDiagTwo_ofReal_eq_ellipseSet {b₁ c₁ b₂ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hbc₁ : c₁ ≤ b₁) (hc₂ : 0 ≤ c₂) (hbc₂ : c₂ ≤ b₂) :
    (offDiagTwo (b₂ : ℂ) (c₂ : ℂ)).cNumericalRange (offDiagTwo (b₁ : ℂ) (c₁ : ℂ)) =
      Complex.ellipseSet 0 1 (b₁ * b₂ + c₁ * c₂) (b₁ * b₂ - c₁ * c₂) := by
  set a : ℝ := b₁ * b₂ + c₁ * c₂
  set b : ℝ := b₁ * b₂ - c₁ * c₂
  set a' : ℝ := c₂ * b₁ + b₂ * c₁
  set b' : ℝ := |c₂ * b₁ - b₂ * c₁|
  have hb₁ : 0 ≤ b₁ := hc₁.trans hbc₁
  have hb₂ : 0 ≤ b₂ := hc₂.trans hbc₂
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by
    dsimp only [b]
    nlinarith [mul_le_mul hbc₁ hbc₂ hc₂ hb₁]
  have ha' : 0 ≤ a' := by positivity
  have haa : a' ≤ a := by
    have hprod : 0 ≤ (b₁ - c₁) * (b₂ - c₂) := mul_nonneg (sub_nonneg.mpr hbc₁) (sub_nonneg.mpr hbc₂)
    dsimp only [a, a']; nlinarith
  have hbb : b' ≤ b := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hprod : 0 ≤ (b₁ - c₁) * (b₂ + c₂) := by
        exact mul_nonneg (sub_nonneg.mpr hbc₁) (by positivity)
      dsimp only [b]; nlinarith
    · have hprod : 0 ≤ (b₁ + c₁) * (b₂ - c₂) := by
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hbc₂)
      dsimp only [b]; nlinarith
  have hinner_sub : Complex.ellipseBoundary 0 1 a' b' ⊆ Complex.ellipseSet 0 1 a b :=
    Complex.ellipseBoundary_zero_one_subset_ellipseSet_of_le ha' haa (abs_nonneg _) hbb
  have hjouk_outer :
      Complex.weightedJoukowsky ((c₁ * c₂ : ℝ) : ℂ) ((b₁ * b₂ : ℝ) : ℂ) ''
          Metric.sphere (0 : ℂ) 1 =
        Complex.ellipseBoundary 0 1 a b := by
    rw [Complex.image_weightedJoukowsky_ofReal_sphere_eq_ellipseBoundary]
    have hcomm_add : c₁ * c₂ + b₁ * b₂ = a := by dsimp only [a]; ring
    have habs_eq : |c₁ * c₂ - b₁ * b₂| = b := by
      rw [abs_sub_comm]
      exact abs_of_nonneg hb
    rw [hcomm_add, habs_eq]
  have hjouk_inner :
      Complex.weightedJoukowsky ((c₂ * b₁ : ℝ) : ℂ) ((b₂ * c₁ : ℝ) : ℂ) ''
          Metric.sphere (0 : ℂ) 1 =
        Complex.ellipseBoundary 0 1 a' b' :=
    Complex.image_weightedJoukowsky_ofReal_sphere_eq_ellipseBoundary (c₂ * b₁) (b₂ * c₁)
  refine Subset.antisymm ?_ ?_
  · rintro z hz
    rw [mem_cNumericalRange_iff_exists_unitary] at hz
    obtain ⟨U, hU, rfl⟩ := hz
    obtain ⟨r, s, ξ₀, ξ₁, _, _, hrs, hξ₀, hξ₁, htr⟩ :=
      exists_joukowsky_comb_of_unitary_fin_two b₁ c₁ b₂ c₂ hU
    rw [htr]
    have hp₀ : Complex.weightedJoukowsky ((c₂ * b₁ : ℝ) : ℂ) ((b₂ * c₁ : ℝ) : ℂ) ξ₀ ∈
        Complex.ellipseSet 0 1 a b := by
      refine hinner_sub ?_
      rw [← hjouk_inner]
      exact mem_image_of_mem _ hξ₀
    have hp₁ : Complex.weightedJoukowsky ((c₁ * c₂ : ℝ) : ℂ) ((b₁ * b₂ : ℝ) : ℂ) ξ₁ ∈
        Complex.ellipseSet 0 1 a b := by
      refine Complex.subset_ellipseSet 0 1 a b ?_
      rw [← hjouk_outer]
      exact mem_image_of_mem _ hξ₁
    exact Complex.convex_ellipseSet 0 1 a b hp₀ hp₁ (sq_nonneg r) (sq_nonneg s) hrs
  · let p₀ : ℂ := -((c₂ * b₁ + b₂ * c₁ : ℝ) : ℂ)
    have hp₀_mem : p₀ ∈ Complex.ellipseSet 0 1 a b := by
      refine hinner_sub ?_
      rw [← hjouk_inner]
      refine ⟨-1, by simp, ?_⟩
      rw [Complex.weightedJoukowsky_def]
      dsimp only [p₀]
      push_cast
      ring
    have hrad := Complex.eq_radial_frontier_of_isCompact_of_convex
      (Complex.isCompact_ellipseSet 0 1 a b) (Complex.convex_ellipseSet 0 1 a b) hp₀_mem
    have hfr := Complex.frontier_ellipseSet (c := 0) (u := 1) norm_one ha hb
    intro z hz
    rw [hrad] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, w, hw, rfl⟩ := hz
    rw [hfr, ← hjouk_outer, Complex.image_weightedJoukowsky_sphere_one_eq_image_Icc] at hw
    obtain ⟨ζ, _, rfl⟩ := hw
    let r : ℝ := √(1 - t)
    let s : ℝ := √t
    have hr_sq : r ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht1)
    have hs_sq : s ^ 2 = t := Real.sq_sqrt ht0
    have hrs : r ^ 2 + s ^ 2 = 1 := by linarith
    rw [mem_cNumericalRange_iff_exists_unitary]
    refine ⟨offDiagWitnessUnitary r s ζ, offDiagWitnessUnitary_mem_unitaryGroup hrs ζ, ?_⟩
    rw [trace_offDiagWitnessUnitary, hr_sq, hs_sq]

/-- For real anti-diagonal $2 \times 2$ matrices with $0 \le c_1 \le b_1$ and $0 \le c_2 \le b_2$,
the $C$-numerical range of `Matrix.offDiagTwo b₁ c₁` relative to `Matrix.offDiagTwo b₂ c₂` equals
the convex hull of the unit-circle image of `Complex.weightedJoukowsky (c₁ * c₂) (b₁ * b₂)`. -/
theorem cNumericalRange_offDiagTwo_ofReal {b₁ c₁ b₂ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hbc₁ : c₁ ≤ b₁) (hc₂ : 0 ≤ c₂) (hbc₂ : c₂ ≤ b₂) :
    (offDiagTwo (b₂ : ℂ) (c₂ : ℂ)).cNumericalRange (offDiagTwo (b₁ : ℂ) (c₁ : ℂ)) =
      convexHull ℝ
        (Complex.weightedJoukowsky ((c₁ * c₂ : ℝ) : ℂ) ((b₁ * b₂ : ℝ) : ℂ) ''
          Metric.sphere (0 : ℂ) 1) := by
  have hb₁ : 0 ≤ b₁ := hc₁.trans hbc₁
  have hdiff : 0 ≤ b₁ * b₂ - c₁ * c₂ := by nlinarith [mul_le_mul hbc₁ hbc₂ hc₂ hb₁]
  rw [cNumericalRange_offDiagTwo_ofReal_eq_ellipseSet hc₁ hbc₁ hc₂ hbc₂, Complex.ellipseSet_def,
    Complex.image_weightedJoukowsky_ofReal_sphere_eq_ellipseBoundary,
    show c₁ * c₂ + b₁ * b₂ = b₁ * b₂ + c₁ * c₂ by ring, abs_sub_comm, abs_of_nonneg hdiff]

/-- Squared major semi-axis invariant $K_1^2$ of the $2 \times 2$ $C$-numerical range $W_C(A)$,
expressed via the phase-normalized traceless matrices `phaseNormalizedTwo A` and
`phaseNormalizedTwo C` with the factor of $1/2$ included. -/
def cNumericalAxisSqPlus (A C : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (‖phaseNormalizedTwo A‖ ^ 2 * ‖phaseNormalizedTwo C‖ ^ 2 +
    √(‖phaseNormalizedTwo A‖ ^ 4 - 4 * (phaseNormalizedTwo A).det.re ^ 2) *
      √(‖phaseNormalizedTwo C‖ ^ 4 - 4 * (phaseNormalizedTwo C).det.re ^ 2) +
    4 * (phaseNormalizedTwo A).det.re * (phaseNormalizedTwo C).det.re) / 2

/-- Definitional expansion of `Matrix.cNumericalAxisSqPlus`. -/
theorem cNumericalAxisSqPlus_def (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    cNumericalAxisSqPlus A C =
      (‖phaseNormalizedTwo A‖ ^ 2 * ‖phaseNormalizedTwo C‖ ^ 2 +
        √(‖phaseNormalizedTwo A‖ ^ 4 - 4 * (phaseNormalizedTwo A).det.re ^ 2) *
          √(‖phaseNormalizedTwo C‖ ^ 4 - 4 * (phaseNormalizedTwo C).det.re ^ 2) +
        4 * (phaseNormalizedTwo A).det.re * (phaseNormalizedTwo C).det.re) / 2 := by rfl

/-- Squared minor semi-axis invariant $K_2^2$ of the $2 \times 2$ $C$-numerical range $W_C(A)$,
expressed via `phaseNormalizedTwo A` and `phaseNormalizedTwo C` with the factor of $1/2$
included. -/
def cNumericalAxisSqMinus (A C : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (‖phaseNormalizedTwo A‖ ^ 2 * ‖phaseNormalizedTwo C‖ ^ 2 +
    √(‖phaseNormalizedTwo A‖ ^ 4 - 4 * (phaseNormalizedTwo A).det.re ^ 2) *
      √(‖phaseNormalizedTwo C‖ ^ 4 - 4 * (phaseNormalizedTwo C).det.re ^ 2) -
    4 * (phaseNormalizedTwo A).det.re * (phaseNormalizedTwo C).det.re) / 2

/-- Definitional expansion of `Matrix.cNumericalAxisSqMinus`. -/
theorem cNumericalAxisSqMinus_def (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    cNumericalAxisSqMinus A C =
      (‖phaseNormalizedTwo A‖ ^ 2 * ‖phaseNormalizedTwo C‖ ^ 2 +
        √(‖phaseNormalizedTwo A‖ ^ 4 - 4 * (phaseNormalizedTwo A).det.re ^ 2) *
          √(‖phaseNormalizedTwo C‖ ^ 4 - 4 * (phaseNormalizedTwo C).det.re ^ 2) -
        4 * (phaseNormalizedTwo A).det.re * (phaseNormalizedTwo C).det.re) / 2 := by rfl

/-- Vanishing of `Matrix.cNumericalAxisSqPlus` when the first matrix is `0`. -/
@[simp, grind =]
theorem cNumericalAxisSqPlus_zero_left (C : Matrix (Fin 2) (Fin 2) ℂ) :
    cNumericalAxisSqPlus 0 C = 0 := by
  have hnorm : ‖phaseNormalizedTwo (0 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 0 := by
    rw [frobenius_norm_phaseNormalizedTwo]; simp
  have hdet : (phaseNormalizedTwo (0 : Matrix (Fin 2) (Fin 2) ℂ)).det.re = 0 := by
    rw [det_phaseNormalizedTwo_re]; simp
  simp [cNumericalAxisSqPlus_def, hnorm, hdet]

/-- Vanishing of `Matrix.cNumericalAxisSqPlus` when the second matrix is `0`. -/
@[simp, grind =]
theorem cNumericalAxisSqPlus_zero_right (A : Matrix (Fin 2) (Fin 2) ℂ) :
    cNumericalAxisSqPlus A 0 = 0 := by
  have hnorm : ‖phaseNormalizedTwo (0 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 0 := by
    rw [frobenius_norm_phaseNormalizedTwo]; simp
  have hdet : (phaseNormalizedTwo (0 : Matrix (Fin 2) (Fin 2) ℂ)).det.re = 0 := by
    rw [det_phaseNormalizedTwo_re]; simp
  simp [cNumericalAxisSqPlus_def, hnorm, hdet]

/-- Vanishing of `Matrix.cNumericalAxisSqMinus` when the first matrix is `0`. -/
@[simp, grind =]
theorem cNumericalAxisSqMinus_zero_left (C : Matrix (Fin 2) (Fin 2) ℂ) :
    cNumericalAxisSqMinus 0 C = 0 := by
  have hnorm : ‖phaseNormalizedTwo (0 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 0 := by
    rw [frobenius_norm_phaseNormalizedTwo]; simp
  have hdet : (phaseNormalizedTwo (0 : Matrix (Fin 2) (Fin 2) ℂ)).det.re = 0 := by
    rw [det_phaseNormalizedTwo_re]; simp
  simp [cNumericalAxisSqMinus_def, hnorm, hdet]

/-- Vanishing of `Matrix.cNumericalAxisSqMinus` when the second matrix is `0`. -/
@[simp, grind =]
theorem cNumericalAxisSqMinus_zero_right (A : Matrix (Fin 2) (Fin 2) ℂ) :
    cNumericalAxisSqMinus A 0 = 0 := by
  have hnorm : ‖phaseNormalizedTwo (0 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 0 := by
    rw [frobenius_norm_phaseNormalizedTwo]; simp
  have hdet : (phaseNormalizedTwo (0 : Matrix (Fin 2) (Fin 2) ℂ)).det.re = 0 := by
    rw [det_phaseNormalizedTwo_re]; simp
  simp [cNumericalAxisSqMinus_def, hnorm, hdet]

/-- Symmetry of `Matrix.cNumericalAxisSqPlus` in `(A, C)`. -/
theorem cNumericalAxisSqPlus_comm (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    cNumericalAxisSqPlus A C = cNumericalAxisSqPlus C A := by
  rw [cNumericalAxisSqPlus_def, cNumericalAxisSqPlus_def]
  ring

/-- Symmetry of `Matrix.cNumericalAxisSqMinus` in `(A, C)`. -/
theorem cNumericalAxisSqMinus_comm (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    cNumericalAxisSqMinus A C = cNumericalAxisSqMinus C A := by
  rw [cNumericalAxisSqMinus_def, cNumericalAxisSqMinus_def]
  ring

/-- For every $2 \times 2$ complex matrix `A`, the radicand
`‖phaseNormalizedTwo A‖ ^ 4 - 4 * (phaseNormalizedTwo A).det.re ^ 2` appearing in
`Matrix.cNumericalAxisSqPlus` and `Matrix.cNumericalAxisSqMinus` is nonnegative. -/
theorem sub_four_mul_det_re_sq_phaseNormalizedTwo_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ ‖phaseNormalizedTwo A‖ ^ 4 - 4 * (phaseNormalizedTwo A).det.re ^ 2 := by
  have hbound := two_mul_norm_det_le_frobenius_norm_sq_of_trace_eq_zero (trace_phaseNormalizedTwo A)
  have hre : |(phaseNormalizedTwo A).det.re| ≤ ‖(phaseNormalizedTwo A).det‖ :=
    Complex.abs_re_le_norm _
  have hle : 2 * |(phaseNormalizedTwo A).det.re| ≤ ‖phaseNormalizedTwo A‖ ^ 2 := by linarith
  have hsq : (2 * |(phaseNormalizedTwo A).det.re|) ^ 2 ≤ (‖phaseNormalizedTwo A‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, sq_abs] at hsq
  linarith

private lemma exists_offDiagTwo_phase_invariants (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ b c : ℝ, 0 ≤ c ∧ c ≤ b ∧
      offDiagTwo (b : ℂ) (c : ℂ) ∈ (phaseNormalizedTwo A).unitaryOrbit ∧
      b ^ 2 + c ^ 2 = ‖phaseNormalizedTwo A‖ ^ 2 ∧
      b * c = -(phaseNormalizedTwo A).det.re ∧
      b ^ 2 - c ^ 2 = √(‖phaseNormalizedTwo A‖ ^ 4 - 4 * (phaseNormalizedTwo A).det.re ^ 2) := by
  obtain ⟨b, c, hc, hbc, horb, _, _⟩ := phase_normalized_fin_two_spec A
  have hfrob : b ^ 2 + c ^ 2 = ‖phaseNormalizedTwo A‖ ^ 2 := by
    have hn := frobenius_norm_eq_of_mem_unitaryOrbit horb
    have hsq : ‖offDiagTwo (b : ℂ) (c : ℂ)‖ ^ 2 = b ^ 2 + c ^ 2 := by
      rw [frobenius_norm_sq_offDiagTwo, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
    rw [← hsq, hn]
  have hdet : b * c = -(phaseNormalizedTwo A).det.re := by
    have hd := congrArg Complex.re (det_eq_of_mem_unitaryOrbit horb)
    simp only [det_offDiagTwo, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hd
    linarith
  have hdiff :
      b ^ 2 - c ^ 2 = √(‖phaseNormalizedTwo A‖ ^ 4 - 4 * (phaseNormalizedTwo A).det.re ^ 2) := by
    have hnonneg : 0 ≤ b ^ 2 - c ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hc hbc 2)
    have hsq : (b ^ 2 - c ^ 2) ^ 2 =
        ‖phaseNormalizedTwo A‖ ^ 4 - 4 * (phaseNormalizedTwo A).det.re ^ 2 := by
      calc (b ^ 2 - c ^ 2) ^ 2 = (b ^ 2 + c ^ 2) ^ 2 - 4 * (b * c) ^ 2 := by ring
        _ = ‖phaseNormalizedTwo A‖ ^ 4 - 4 * (phaseNormalizedTwo A).det.re ^ 2 := by
              rw [hfrob, hdet]; ring
    rw [← hsq, Real.sqrt_sq hnonneg]
  exact ⟨b, c, hc, hbc, horb, hfrob, hdet, hdiff⟩

private lemma exists_offDiagTwo_axis_sq_eq (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ b₁ c₁ b₂ c₂ : ℝ,
      0 ≤ c₁ ∧ c₁ ≤ b₁ ∧ 0 ≤ c₂ ∧ c₂ ≤ b₂ ∧
      offDiagTwo (b₁ : ℂ) (c₁ : ℂ) ∈ (phaseNormalizedTwo A).unitaryOrbit ∧
      offDiagTwo (b₂ : ℂ) (c₂ : ℂ) ∈ (phaseNormalizedTwo C).unitaryOrbit ∧
      (b₁ * b₂ + c₁ * c₂) ^ 2 = cNumericalAxisSqPlus A C ∧
      (b₁ * b₂ - c₁ * c₂) ^ 2 = cNumericalAxisSqMinus A C := by
  obtain ⟨b₁, c₁, hc₁, hbc₁, horb₁, hfrob₁, hdet₁, hdiff₁⟩ := exists_offDiagTwo_phase_invariants A
  obtain ⟨b₂, c₂, hc₂, hbc₂, horb₂, hfrob₂, hdet₂, hdiff₂⟩ := exists_offDiagTwo_phase_invariants C
  refine ⟨b₁, c₁, b₂, c₂, hc₁, hbc₁, hc₂, hbc₂, horb₁, horb₂, ?_, ?_⟩
  · rw [cNumericalAxisSqPlus_def, ← hfrob₁, ← hfrob₂, ← hdiff₁, ← hdiff₂]
    have hp : 4 * (phaseNormalizedTwo A).det.re * (phaseNormalizedTwo C).det.re =
        4 * (b₁ * c₁) * (b₂ * c₂) := by rw [hdet₁, hdet₂]; ring
    rw [hp]
    ring
  · rw [cNumericalAxisSqMinus_def, ← hfrob₁, ← hfrob₂, ← hdiff₁, ← hdiff₂]
    have hp : 4 * (phaseNormalizedTwo A).det.re * (phaseNormalizedTwo C).det.re =
        4 * (b₁ * c₁) * (b₂ * c₂) := by rw [hdet₁, hdet₂]; ring
    rw [hp]
    ring

/-- The minor squared semi-axis invariant `Matrix.cNumericalAxisSqMinus A C` is nonnegative for all
$2 \times 2$ complex matrices `A` and `C`. -/
theorem cNumericalAxisSqMinus_nonneg (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ cNumericalAxisSqMinus A C := by
  obtain ⟨b₁, c₁, b₂, c₂, _, _, _, _, _, _, _, hminus⟩ := exists_offDiagTwo_axis_sq_eq A C
  rw [← hminus]
  exact sq_nonneg _

/-- The minor squared semi-axis `Matrix.cNumericalAxisSqMinus A C` never exceeds the major squared
semi-axis `Matrix.cNumericalAxisSqPlus A C`. -/
theorem cNumericalAxisSqMinus_le_cNumericalAxisSqPlus (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    cNumericalAxisSqMinus A C ≤ cNumericalAxisSqPlus A C := by
  have hprod : 0 ≤ (phaseNormalizedTwo A).det.re * (phaseNormalizedTwo C).det.re :=
    mul_nonneg_of_nonpos_of_nonpos
      (det_phaseNormalizedTwo_re_nonpos A) (det_phaseNormalizedTwo_re_nonpos C)
  rw [cNumericalAxisSqMinus_def, cNumericalAxisSqPlus_def]
  linarith

/-- The major squared semi-axis invariant `Matrix.cNumericalAxisSqPlus A C` is nonnegative for all
$2 \times 2$ complex matrices `A` and `C`. -/
theorem cNumericalAxisSqPlus_nonneg (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ cNumericalAxisSqPlus A C :=
  (cNumericalAxisSqMinus_nonneg A C).trans (cNumericalAxisSqMinus_le_cNumericalAxisSqPlus A C)

/-- Counterexample refuting the unhalved $2 \times 2$ semi-axis formulas: for $A = E_{1,0}$ and
$C = E_{0,1}$, the unhalved expressions satisfy $2 K_1^2 = 2 K_2^2 = 2$, so both the solid ellipse
and the ellipse boundary with semi-axes $\sqrt{2 K_1^2}, \sqrt{2 K_2^2}$ have radius $\sqrt{2}$ and
strictly disagree with $W_C(A) = \{z \in \mathbb{C} : |z| \le 1\}$ and its topological frontier. -/
theorem exists_counterexample_unhalved_cNumericalRange_fin_two :
    ∃ A C : Matrix (Fin 2) (Fin 2) ℂ,
      2 * cNumericalAxisSqPlus A C = 2 ∧
      2 * cNumericalAxisSqMinus A C = 2 ∧
      C.cNumericalRange A ≠
        Complex.ellipseSet (A.trace * C.trace / 2)
          (Complex.exp (-Complex.I * (tracelessPhaseAngle A + tracelessPhaseAngle C)))
          √(2 * cNumericalAxisSqPlus A C) √(2 * cNumericalAxisSqMinus A C) ∧
      frontier (C.cNumericalRange A) ≠
        Complex.ellipseBoundary (A.trace * C.trace / 2)
          (Complex.exp (-Complex.I * (tracelessPhaseAngle A + tracelessPhaseAngle C)))
          √(2 * cNumericalAxisSqPlus A C) √(2 * cNumericalAxisSqMinus A C) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have htrA : A.trace = 0 := by simp [A, Matrix.trace]
  have htrC : C.trace = 0 := by simp [C, Matrix.trace]
  have hnormA : ‖phaseNormalizedTwo A‖ ^ 2 = 1 := by
    rw [frobenius_norm_phaseNormalizedTwo, htrA, zero_div, zero_smul, sub_zero,
      frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A]
  have hnormC : ‖phaseNormalizedTwo C‖ ^ 2 = 1 := by
    rw [frobenius_norm_phaseNormalizedTwo, htrC, zero_div, zero_smul, sub_zero,
      frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [C]
  have hnormA4 : ‖phaseNormalizedTwo A‖ ^ 4 = 1 := by
    calc ‖phaseNormalizedTwo A‖ ^ 4 = (‖phaseNormalizedTwo A‖ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hnormA]; norm_num
  have hnormC4 : ‖phaseNormalizedTwo C‖ ^ 4 = 1 := by
    calc ‖phaseNormalizedTwo C‖ ^ 4 = (‖phaseNormalizedTwo C‖ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hnormC]; norm_num
  have hdetA : (phaseNormalizedTwo A).det.re = 0 := by
    rw [det_phaseNormalizedTwo_re, htrA, zero_div, zero_smul, sub_zero]
    simp [A, Matrix.det_fin_two]
  have hdetC : (phaseNormalizedTwo C).det.re = 0 := by
    rw [det_phaseNormalizedTwo_re, htrC, zero_div, zero_smul, sub_zero]
    simp [C, Matrix.det_fin_two]
  have hplus : 2 * cNumericalAxisSqPlus A C = 2 := by
    rw [cNumericalAxisSqPlus_def, hnormA, hnormC, hnormA4, hnormC4, hdetA, hdetC]
    norm_num
  have hminus : 2 * cNumericalAxisSqMinus A C = 2 := by
    rw [cNumericalAxisSqMinus_def, hnormA, hnormC, hnormA4, hnormC4, hdetA, hdetC]
    norm_num
  let u : ℂ := Complex.exp (-Complex.I * (tracelessPhaseAngle A + tracelessPhaseAngle C))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [show -Complex.I * ((tracelessPhaseAngle A : ℂ) + (tracelessPhaseAngle C : ℂ)) =
      Complex.I * ((-(tracelessPhaseAngle A + tracelessPhaseAngle C) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  let z₀ : ℂ := u * (√2 : ℂ)
  have hz₀_bd : z₀ ∈ Complex.ellipseBoundary (A.trace * C.trace / 2) u
      √(2 * cNumericalAxisSqPlus A C) √(2 * cNumericalAxisSqMinus A C) := by
    rw [hplus, hminus, htrA, zero_mul, zero_div, Complex.ellipseBoundary_def]
    refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    rw [Complex.ellipseCurve_zero, zero_add]
  have hz₀_set : z₀ ∈ Complex.ellipseSet (A.trace * C.trace / 2) u
      √(2 * cNumericalAxisSqPlus A C) √(2 * cNumericalAxisSqMinus A C) :=
    Complex.subset_ellipseSet _ _ _ _ hz₀_bd
  have hz₀_norm_gt : 1 < ‖z₀‖ := by
    have hnorm_z₀ : ‖z₀‖ = √2 := by
      dsimp only [z₀]
      rw [norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    rw [hnorm_z₀]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hrange : C.cNumericalRange A = Metric.closedBall (0 : ℂ) 1 :=
    cNumericalRange_single_zero_one_single_one_zero_fin_two
  have hz₀_not_range : z₀ ∉ C.cNumericalRange A := by
    rw [hrange, Metric.mem_closedBall, dist_zero_right]
    linarith
  have hz₀_not_fr : z₀ ∉ frontier (C.cNumericalRange A) := fun hfr ↦ by
    have hcl : closure (C.cNumericalRange A) = C.cNumericalRange A := by
      rw [hrange]; exact Metric.isClosed_closedBall.closure_eq
    exact hz₀_not_range (hcl ▸ hfr.1)
  exact ⟨A, C, hplus, hminus,
    fun heq ↦ hz₀_not_range (heq ▸ hz₀_set),
    fun heq ↦ hz₀_not_fr (heq ▸ hz₀_bd)⟩

/-- For arbitrary $2 \times 2$ complex matrices `A` and `C`, the $C$-numerical range
`C.cNumericalRange A` is the solid planar ellipse centered at `A.trace * C.trace / 2`, oriented
along `exp (-I * (tracelessPhaseAngle A + tracelessPhaseAngle C))`, with semi-axes
`√(Matrix.cNumericalAxisSqPlus A C)` and `√(Matrix.cNumericalAxisSqMinus A C)`. -/
theorem cNumericalRange_fin_two_eq_ellipseSet (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    C.cNumericalRange A =
      Complex.ellipseSet (A.trace * C.trace / 2)
        (Complex.exp (-Complex.I * (tracelessPhaseAngle A + tracelessPhaseAngle C)))
        √(cNumericalAxisSqPlus A C) √(cNumericalAxisSqMinus A C) := by
  obtain ⟨b₁, c₁, b₂, c₂, hc₁, hbc₁, hc₂, hbc₂, horb₁, horb₂, hplus_sq, hminus_sq⟩ :=
    exists_offDiagTwo_axis_sq_eq A C
  have hb₁ : 0 ≤ b₁ := hc₁.trans hbc₁
  have hsum_nonneg : 0 ≤ b₁ * b₂ + c₁ * c₂ := by
    have hb₂ : 0 ≤ b₂ := hc₂.trans hbc₂
    positivity
  have hdiff_nonneg : 0 ≤ b₁ * b₂ - c₁ * c₂ := by nlinarith [mul_le_mul hbc₁ hbc₂ hc₂ hb₁]
  have hsqrt_plus : √(cNumericalAxisSqPlus A C) = b₁ * b₂ + c₁ * c₂ := by
    rw [← hplus_sq, Real.sqrt_sq hsum_nonneg]
  have hsqrt_minus : √(cNumericalAxisSqMinus A C) = b₁ * b₂ - c₁ * c₂ := by
    rw [← hminus_sq, Real.sqrt_sq hdiff_nonneg]
  have hnorm_range : (phaseNormalizedTwo C).cNumericalRange (phaseNormalizedTwo A) =
      Complex.ellipseSet 0 1 √(cNumericalAxisSqPlus A C) √(cNumericalAxisSqMinus A C) := by
    rw [← cNumericalRange_of_mem_unitaryOrbit_left horb₂,
      ← cNumericalRange_of_mem_unitaryOrbit_right horb₁,
      cNumericalRange_offDiagTwo_ofReal_eq_ellipseSet hc₁ hbc₁ hc₂ hbc₂, hsqrt_plus, hsqrt_minus]
  conv_lhs =>
    rw [eq_exp_neg_smul_phaseNormalizedTwo_add A, eq_exp_neg_smul_phaseNormalizedTwo_add C]
  rw [cNumericalRange_smul_add_smul_one_right, cNumericalRange_smul_add_smul_one_left,
    Set.image_image, hnorm_range, Complex.ellipseSet_eq_image_zero_one (A.trace * C.trace / 2)]
  refine image_congr fun z _ ↦ ?_
  have htrC :
      (Complex.exp (-Complex.I * tracelessPhaseAngle C) • phaseNormalizedTwo C +
          (C.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = C.trace := by
    rw [← eq_exp_neg_smul_phaseNormalizedTwo_add C]
  rw [htrC, trace_phaseNormalizedTwo A, mul_zero, add_zero, ← mul_assoc, ← Complex.exp_add]
  have hexp_sum :
      -Complex.I * (tracelessPhaseAngle A : ℂ) + -Complex.I * (tracelessPhaseAngle C : ℂ) =
        -Complex.I * ((tracelessPhaseAngle A : ℂ) + (tracelessPhaseAngle C : ℂ)) := by ring
  rw [hexp_sum]
  ring

/-- For arbitrary $2 \times 2$ complex matrices `A` and `C`, the topological frontier
`frontier (C.cNumericalRange A)` equals the parametrized ellipse boundary with center
`A.trace * C.trace / 2`, unit direction
`exp (-I * (tracelessPhaseAngle A + tracelessPhaseAngle C))`, and semi-axes
`√(Matrix.cNumericalAxisSqPlus A C)` and `√(Matrix.cNumericalAxisSqMinus A C)`. -/
theorem frontier_cNumericalRange_fin_two_eq_ellipseBoundary (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    frontier (C.cNumericalRange A) =
      Complex.ellipseBoundary (A.trace * C.trace / 2)
        (Complex.exp (-Complex.I * (tracelessPhaseAngle A + tracelessPhaseAngle C)))
        √(cNumericalAxisSqPlus A C) √(cNumericalAxisSqMinus A C) := by
  have hu :
      ‖Complex.exp (-Complex.I * (tracelessPhaseAngle A + tracelessPhaseAngle C))‖ = 1 := by
    rw [show -Complex.I * ((tracelessPhaseAngle A : ℂ) + (tracelessPhaseAngle C : ℂ)) =
      Complex.I * ((-(tracelessPhaseAngle A + tracelessPhaseAngle C) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  rw [cNumericalRange_fin_two_eq_ellipseSet A C]
  exact Complex.frontier_ellipseSet hu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Every $2 \times 2$ complex $C$-numerical range `C.cNumericalRange A` is convex over `ℝ`. -/
theorem convex_cNumericalRange_fin_two (A C : Matrix (Fin 2) (Fin 2) ℂ) :
    Convex ℝ (C.cNumericalRange A) := by
  rw [cNumericalRange_fin_two_eq_ellipseSet A C]
  exact Complex.convex_ellipseSet _ _ _ _

end FinTwo

/-! ### Rank-One and Single-Row $C$-Numerical Ranges -/

section RankOne

private lemma sum_erase_eq_sum_subtype_ne {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (i₀ : ι) (g : ι → M) :
    ∑ j ∈ Finset.univ.erase i₀, g j = ∑ j : {j : ι // j ≠ i₀}, g j.1 :=
  (Finset.sum_bij (fun (j : {j : ι // j ≠ i₀}) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma exists_linearIsometryEquiv_apply_eq_of_norm_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v : E} (huv : ‖u‖ = ‖v‖) :
    ∃ Φ : E ≃ₗᵢ[ℂ] E, Φ u = v := by
  by_cases hu : u = 0
  · subst hu
    have hv : v = 0 := norm_eq_zero.mp (by simpa using huv.symm)
    subst hv
    exact ⟨LinearIsometryEquiv.refl ℂ E, by simp⟩
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    let u_sph : Metric.sphere (0 : E) 1 := ⟨(‖u‖ : ℂ)⁻¹ • u, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']⟩
    let v_sph : Metric.sphere (0 : E) 1 := ⟨(‖u‖ : ℂ)⁻¹ • v, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, ← huv, inv_mul_cancel₀ hpos.ne']⟩
    obtain ⟨Φ, hΦ⟩ := MulAction.exists_smul_eq (E ≃ₗᵢ[ℂ] E) u_sph v_sph
    have hval : Φ ((‖u‖ : ℂ)⁻¹ • u) = (‖u‖ : ℂ)⁻¹ • v := by
      simpa [u_sph, v_sph] using congrArg Subtype.val hΦ
    refine ⟨Φ, ?_⟩
    calc Φ u = Φ ((‖u‖ : ℂ) • ((‖u‖ : ℂ)⁻¹ • u)) := by rw [smul_inv_smul₀ hne]
      _ = (‖u‖ : ℂ) • Φ ((‖u‖ : ℂ)⁻¹ • u) := Φ.map_smul _ _
      _ = v := by rw [hval, smul_inv_smul₀ hne]

private lemma sum_sq_norm_inner_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) :
    ∑ j : ι, ‖⟪b j, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
  have hiso : ‖b.repr v‖ ^ 2 = ‖v‖ ^ 2 := by rw [b.repr.norm_map]
  rw [← hiso, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [OrthonormalBasis.repr_apply_apply]

private lemma trace_mul_conjTranspose_mul_mul_of_eq_zero_of_ne {ι : Type*} [Fintype ι]
    [DecidableEq ι] {i₀ : ι} {C : Matrix ι ι ℂ} (hC : ∀ i j : ι, i ≠ i₀ → C i j = 0)
    (A U : Matrix ι ι ℂ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (hb : ∀ k j : ι, U k j = (b j).ofLp k) :
    (C * (Uᴴ * A * U)).trace =
      C i₀ i₀ * ⟪b i₀, A.toEuclideanLin (b i₀)⟫_ℂ +
        ∑ j : {j : ι // j ≠ i₀}, C i₀ j.1 * ⟪b j.1, A.toEuclideanLin (b i₀)⟫_ℂ := by
  have hentry (j : ι) : (Uᴴ * A * U) j i₀ = ⟪b j, A.toEuclideanLin (b i₀)⟫_ℂ := by
    simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, hb, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have htr : (C * (Uᴴ * A * U)).trace = ∑ j : ι, C i₀ j * (Uᴴ * A * U) j i₀ := by
    rw [Matrix.trace, Finset.sum_eq_single i₀]
    · simp only [Matrix.diag_apply, Matrix.mul_apply]
    · intro i _ hi
      simp only [Matrix.diag_apply, Matrix.mul_apply, hC i _ hi, zero_mul, Finset.sum_const_zero]
    · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  rw [htr]
  simp_rw [hentry]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  congr 1
  exact sum_erase_eq_sum_subtype_ne i₀ (fun j ↦ C i₀ j * ⟪b j, A.toEuclideanLin (b i₀)⟫_ℂ)

private lemma exists_unitary_of_sphere_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (A C : Matrix ι ι ℂ) (hC : ∀ i j : ι, i ≠ i₀ → C i j = 0)
    (h : EuclideanSpace ℂ ι) (x : {j : ι // j ≠ i₀} → ℂ) (hh : ‖h‖ = 1)
    (hx_sq : ∑ j : {j : ι // j ≠ i₀}, ‖x j‖ ^ 2 =
      ‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2) :
    ∃ U ∈ unitaryGroup ι ℂ,
      (C * (Uᴴ * A * U)).trace =
        C i₀ i₀ * ⟪h, A.toEuclideanLin h⟫_ℂ + ∑ j : {j : ι // j ≠ i₀}, C i₀ j.1 * x j := by
  have hhh : ⟪h, h⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hh, RCLike.ofReal_one, one_pow]
  have horth₀ : Orthonormal ℂ (({i₀} : Set ι).domRestrict fun _ ↦ h) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    subst hi hj
    simp [hh]
  obtain ⟨b₀, hb₀⟩ := horth₀.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb₀_i₀ : b₀ i₀ = h := hb₀ i₀ (Set.mem_singleton i₀)
  let K : Submodule ℂ (EuclideanSpace ℂ ι) :=
    (Submodule.span ℂ ({h} : Set (EuclideanSpace ℂ ι)))ᗮ
  have hb₀_mem (j : ι) (hj : j ≠ i₀) : b₀ j ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← hb₀_i₀]
    exact b₀.orthonormal.2 hj
  let v : EuclideanSpace ℂ ι := A.toEuclideanLin h - ⟪h, A.toEuclideanLin h⟫_ℂ • h
  have hv_mem : v ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left, hhh,
      mul_one, ← inner_conj_symm, sub_self]
  have hv_sq : ‖v‖ ^ 2 = ‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 := by
    have hp := sum_sq_norm_inner_orthonormalBasis b₀ v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hp
    have hi₀_zero : ‖⟪b₀ i₀, v⟫_ℂ‖ ^ 2 = 0 := by
      rw [hb₀_i₀, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_mem, norm_zero,
        zero_pow two_ne_zero]
    have hsum_eq : ∑ j ∈ Finset.univ.erase i₀, ‖⟪b₀ j, v⟫_ℂ‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase i₀, ‖⟪b₀ j, A.toEuclideanLin h⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [inner_sub_right, inner_smul_right, ← hb₀_i₀,
          b₀.orthonormal.2 (Finset.mem_erase.mp hj).1, mul_zero, sub_zero]
    have hpA := sum_sq_norm_inner_orthonormalBasis b₀ (A.toEuclideanLin h)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hb₀_i₀] at hpA
    linarith
  let w : EuclideanSpace ℂ ι := ∑ j : {j : ι // j ≠ i₀}, x j • b₀ j.1
  have hw_mem : w ∈ K := K.sum_mem fun j _ ↦ K.smul_mem (x j) (hb₀_mem j.1 j.2)
  have hw_inner (j : {j : ι // j ≠ i₀}) : ⟪b₀ j.1, w⟫_ℂ = x j := by
    dsimp only [w]
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b₀.orthonormal.1 j.1, RCLike.ofReal_one,
        one_pow, mul_one]
    · intro k _ hkj
      rw [inner_smul_right, b₀.orthonormal.2 fun heq ↦ hkj (Subtype.ext heq.symm), mul_zero]
    · intro hj_abs; exact False.elim (hj_abs (Finset.mem_univ j))
  have hw_sq : ‖w‖ ^ 2 = ∑ j : {j : ι // j ≠ i₀}, ‖x j‖ ^ 2 := by
    have hp := sum_sq_norm_inner_orthonormalBasis b₀ w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hp
    have hi₀_zero : ‖⟪b₀ i₀, w⟫_ℂ‖ ^ 2 = 0 := by
      rw [hb₀_i₀, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw_mem, norm_zero,
        zero_pow two_ne_zero]
    have hsub : ∑ j ∈ Finset.univ.erase i₀, ‖⟪b₀ j, w⟫_ℂ‖ ^ 2 =
        ∑ j : {j : ι // j ≠ i₀}, ‖x j‖ ^ 2 := by
      rw [sum_erase_eq_sum_subtype_ne i₀ (fun j ↦ ‖⟪b₀ j, w⟫_ℂ‖ ^ 2)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_inner j]
    linarith
  have hnorm_vw : ‖(⟨v, hv_mem⟩ : K)‖ = ‖(⟨w, hw_mem⟩ : K)‖ := by
    have hsq_eq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := hv_sq.trans (hx_sq.symm.trans hw_sq.symm)
    have hn : ‖v‖ = ‖w‖ := by nlinarith [norm_nonneg v, norm_nonneg w]
    simpa using hn
  obtain ⟨Φ, hΦ⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq hnorm_vw
  let f : ι → EuclideanSpace ℂ ι := fun j ↦
    if hj : j = i₀ then h else (Φ.symm ⟨b₀ j, hb₀_mem j hj⟩ : EuclideanSpace ℂ ι)
  have hf_eq {u : ι} (hu : u = i₀) : f u = h := by simp [f, hu]
  have hf_ne {u : ι} (hu : u ≠ i₀) :
      f u = (Φ.symm ⟨b₀ u, hb₀_mem u hu⟩ : EuclideanSpace ℂ ι) := by simp [f, hu]
  have hforth_univ : Orthonormal ℂ ((Set.univ : Set ι).domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, -⟩ ⟨k, -⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    by_cases hj : j = i₀ <;> by_cases hk : k = i₀
    · have hjk : (if j = k then (1 : ℂ) else 0) = 1 := by simp [hj.trans hk.symm]
      rw [hf_eq hj, hf_eq hk, hjk]; exact hhh
    · have hjk : (if j = k then (1 : ℂ) else 0) = 0 := by
        simp [show j ≠ k from fun hjk_eq ↦ hk (hjk_eq.symm.trans hj)]
      rw [hf_eq hj, hf_ne hk, hjk]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Subtype.prop _)
    · have hjk : (if j = k then (1 : ℂ) else 0) = 0 := by
        simp [show j ≠ k from fun hjk_eq ↦ hj (hjk_eq.trans hk)]
      rw [hf_ne hj, hf_eq hk, hjk]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Subtype.prop _)
    · rw [hf_ne hj, hf_ne hk]
      change ⟪(Φ.symm ⟨b₀ j, hb₀_mem j hj⟩ : K), (Φ.symm ⟨b₀ k, hb₀_mem k hk⟩ : K)⟫_ℂ = _
      rw [Φ.symm.inner_map_map]
      exact orthonormal_iff_ite.mp b₀.orthonormal j k
  obtain ⟨b, hb_ext⟩ := hforth_univ.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb_def (j : ι) : b j = f j := hb_ext j (Set.mem_univ j)
  let U : Matrix ι ι ℂ := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis
  have hU : U ∈ unitaryGroup ι ℂ :=
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hb_apply (k j : ι) : U k j = (b j).ofLp k := by simp [U, Module.Basis.toMatrix_apply]
  refine ⟨U, hU, ?_⟩
  rw [trace_mul_conjTranspose_mul_mul_of_eq_zero_of_ne hC A U b hb_apply,
    show b i₀ = h by simp [hb_def, f]]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hbj : b j.1 = (Φ.symm ⟨b₀ j.1, hb₀_mem j.1 j.2⟩ : EuclideanSpace ℂ ι) := by
    simp [hb_def, f, j.2]
  have hbj_h : ⟪b j.1, h⟫_ℂ = 0 := by
    rw [hbj]; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Subtype.prop _)
  rw [(sub_add_cancel (A.toEuclideanLin h) (⟪h, A.toEuclideanLin h⟫_ℂ • h)).symm,
    inner_add_right, inner_smul_right, hbj_h, mul_zero, add_zero, hbj]
  change ⟪(Φ.symm ⟨b₀ j.1, hb₀_mem j.1 j.2⟩ : K), (⟨v, hv_mem⟩ : K)⟫_ℂ = x j
  rw [← Φ.inner_map_map, Φ.apply_symm_apply, hΦ]
  exact hw_inner j

/-- Euclidean sphere parametrization of `C.cNumericalRange A` when all entries of `C` outside row
`i₀` vanish: `z ∈ C.cNumericalRange A` if and only if there exist a unit vector
`h : EuclideanSpace ℂ ι` and coordinates `x : {j : ι // j ≠ i₀} → ℂ` with squared Euclidean norm
`‖A h‖ ^ 2 - ‖⟪h, A h⟫_ℂ‖ ^ 2` such that `C i₀ i₀ * ⟪h, A h⟫_ℂ + ∑ j, C i₀ j * x j = z`. -/
theorem cNumericalRange_eq_sphere_of_eq_zero_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (A C : Matrix ι ι ℂ) (hC : ∀ i j : ι, i ≠ i₀ → C i j = 0) :
    C.cNumericalRange A =
      {z : ℂ | ∃ h : EuclideanSpace ℂ ι, ∃ x : {j : ι // j ≠ i₀} → ℂ,
        ‖h‖ = 1 ∧
        ∑ j : {j : ι // j ≠ i₀}, ‖x j‖ ^ 2 =
          ‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 ∧
        C i₀ i₀ * ⟪h, A.toEuclideanLin h⟫_ℂ +
          ∑ j : {j : ι // j ≠ i₀}, C i₀ j.1 * x j = z} := by
  ext z
  rw [mem_cNumericalRange_iff_exists_unitary, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨h, x, hh, hx_sq, hz⟩ ↦
    hz ▸ exists_unitary_of_sphere_coords i₀ A C hC h x hh hx_sq⟩
  rintro ⟨U, hU, rfl⟩
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
    (EuclideanSpace.basisFun ι ℂ).map (UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩)
  have hb_apply (k j : ι) : U k j = (b j).ofLp k := by simp [b]
  let h : EuclideanSpace ℂ ι := b i₀
  let x : {j : ι // j ≠ i₀} → ℂ := fun j ↦ ⟪b j.1, A.toEuclideanLin h⟫_ℂ
  refine ⟨h, x, b.orthonormal.1 i₀, ?_,
    (trace_mul_conjTranspose_mul_mul_of_eq_zero_of_ne hC A U b hb_apply).symm⟩
  have hparseval := sum_sq_norm_inner_orthonormalBasis b (A.toEuclideanLin h)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hparseval
  have hsub : ∑ j ∈ Finset.univ.erase i₀, ‖⟪b j, A.toEuclideanLin h⟫_ℂ‖ ^ 2 =
      ∑ j : {j : ι // j ≠ i₀}, ‖x j‖ ^ 2 :=
    sum_erase_eq_sum_subtype_ne i₀ (fun j ↦ ‖⟪b j, A.toEuclideanLin h⟫_ℂ‖ ^ 2)
  linarith

private lemma sphere_fiber_eq_closedDisk {J : Type*} [Fintype J]
    (hJ : 2 ≤ Fintype.card J) (c : J → ℂ) {S : ℝ} (hS : 0 ≤ S) (y : ℂ) :
    (∃ x : J → ℂ, ∑ j : J, ‖x j‖ ^ 2 = S ∧ ∑ j : J, c j * x j = y) ↔
      ‖y‖ ^ 2 ≤ S * ∑ j : J, ‖c j‖ ^ 2 := by
  classical
  let c_vec : EuclideanSpace ℂ J := WithLp.toLp 2 fun j ↦ conj (c j)
  have hc_norm_sq : ‖c_vec‖ ^ 2 = ∑ j : J, ‖c j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c_vec]
  refine ⟨fun ⟨x, hx_sq, hy⟩ ↦ ?_, fun hy_le ↦ ?_⟩
  · let x_vec : EuclideanSpace ℂ J := WithLp.toLp 2 x
    have hx_norm_sq : ‖x_vec‖ ^ 2 = S := by
      rw [EuclideanSpace.norm_sq_eq]; exact hx_sq
    have hinner : ⟪c_vec, x_vec⟫_ℂ = y := by
      rw [← hy, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [c_vec, x_vec, mul_comm]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) c_vec x_vec
    rw [hinner] at hcs
    calc ‖y‖ ^ 2 ≤ (‖c_vec‖ * ‖x_vec‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hcs 2
      _ = S * ∑ j : J, ‖c j‖ ^ 2 := by rw [mul_pow, hc_norm_sq, hx_norm_sq, mul_comm]
  · rw [← hc_norm_sq] at hy_le
    by_cases hc0 : c_vec = 0
    · have hc_zero : ‖c_vec‖ = 0 := by simp [hc0]
      have hy0 : y = 0 := by
        have hsq0 : ‖y‖ ^ 2 ≤ 0 := by rw [hc_zero] at hy_le; nlinarith
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg y])
      have hc_apply (j : J) : c j = 0 := by
        have hj : conj (c j) = 0 := congrArg (fun v : EuclideanSpace ℂ J ↦ v.ofLp j) hc0
        simpa using congrArg conj hj
      have hneJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨j₀⟩ := hneJ
      refine ⟨fun j ↦ if j = j₀ then (√S : ℂ) else 0, ?_, ?_⟩
      · rw [Finset.sum_eq_single j₀]
        · simp [Real.sq_sqrt hS]
        · intro j _ hj; simp [hj]
        · intro hj₀; exact False.elim (hj₀ (Finset.mem_univ j₀))
      · subst hy0
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hc_apply j]
    · have hc_pos : 0 < ‖c_vec‖ := norm_pos_iff.mpr hc0
      have hc_sq_pos : 0 < ‖c_vec‖ ^ 2 := sq_pos_of_pos hc_pos
      have horth_ne_bot : (Submodule.span ℂ ({c_vec} : Set (EuclideanSpace ℂ J)))ᗮ ≠ ⊥ := by
        intro hbot
        have hdim := Submodule.finrank_add_finrank_orthogonal
          (Submodule.span ℂ ({c_vec} : Set (EuclideanSpace ℂ J)))
        rw [hbot, finrank_bot, add_zero, finrank_span_singleton hc0, finrank_euclideanSpace] at hdim
        omega
      obtain ⟨d₀, hd₀_mem, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
      have hd₀_pos : 0 < ‖d₀‖ := norm_pos_iff.mpr hd₀_ne
      let d : EuclideanSpace ℂ J := (‖d₀‖ : ℂ)⁻¹ • d₀
      have hd_norm : ‖d‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd₀_pos.le,
          inv_mul_cancel₀ hd₀_pos.ne']
      have hcd : ⟪c_vec, d⟫_ℂ = 0 := by
        rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hd₀_mem,
          mul_zero]
      have hrad : 0 ≤ S - ‖y‖ ^ 2 / ‖c_vec‖ ^ 2 := by
        rw [sub_nonneg, div_le_iff₀ hc_sq_pos]
        exact hy_le
      let r₁ : ℂ := y / ((‖c_vec‖ ^ 2 : ℝ) : ℂ)
      let r₂ : ℝ := √(S - ‖y‖ ^ 2 / ‖c_vec‖ ^ 2)
      let x_vec : EuclideanSpace ℂ J := r₁ • c_vec + (r₂ : ℂ) • d
      refine ⟨x_vec.ofLp, ?_, ?_⟩
      · rw [← EuclideanSpace.norm_sq_eq]
        have horth_terms : ⟪r₁ • c_vec, (r₂ : ℂ) • d⟫_ℂ = 0 := by
          rw [inner_smul_left, inner_smul_right, hcd, mul_zero, mul_zero]
        have hpyth : ‖x_vec‖ ^ 2 = ‖r₁ • c_vec‖ ^ 2 + ‖(r₂ : ℂ) • d‖ ^ 2 := by
          have h := norm_add_sq (𝕜 := ℂ) (r₁ • c_vec) ((r₂ : ℂ) • d)
          rw [horth_terms, map_zero, mul_zero, add_zero] at h
          linarith
        rw [hpyth, norm_smul, norm_smul, hd_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hrad]
        have hr₁_sq : (‖r₁‖ * ‖c_vec‖) ^ 2 = ‖y‖ ^ 2 / ‖c_vec‖ ^ 2 := by
          dsimp only [r₁]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_sq_pos.le]
          field_simp [hc_pos.ne']
        linarith
      · have hinner : ∑ j : J, c j * x_vec.ofLp j = ⟪c_vec, x_vec⟫_ℂ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [c_vec, mul_comm]
        rw [hinner]
        dsimp only [x_vec]
        rw [inner_add_right, inner_smul_right, inner_smul_right, hcd, mul_zero, add_zero,
          inner_self_eq_norm_sq_to_K]
        dsimp only [r₁]
        have hne : ((‖c_vec‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_sq_pos.ne'
        rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, div_mul_cancel₀ _ hne]

/-- **Union-of-disks description of single-row $C$-numerical ranges**: for any finite index type
`ι` with `3 ≤ Fintype.card ι`, active row `i₀ : ι`, and complex matrices `A, C : Matrix ι ι ℂ` such
that `C i j = 0` whenever `i ≠ i₀`, `C.cNumericalRange A` is the union over unit vectors
`h : EuclideanSpace ℂ ι` of the closed disks centered at `C i₀ i₀ * ⟪h, A.toEuclideanLin h⟫_ℂ` with
squared radius `(‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2) *
∑ j ∈ Finset.univ.erase i₀, ‖C i₀ j‖ ^ 2`. -/
theorem cNumericalRange_eq_union_disks_of_eq_zero_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 3 ≤ Fintype.card ι) (i₀ : ι) (A C : Matrix ι ι ℂ)
    (hC : ∀ i j : ι, i ≠ i₀ → C i j = 0) :
    C.cNumericalRange A =
      {z : ℂ | ∃ h : EuclideanSpace ℂ ι, ∃ y : ℂ,
        ‖h‖ = 1 ∧
        ‖y‖ ^ 2 ≤ (‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2) *
          ∑ j ∈ Finset.univ.erase i₀, ‖C i₀ j‖ ^ 2 ∧
        C i₀ i₀ * ⟪h, A.toEuclideanLin h⟫_ℂ + y = z} := by
  have hcardJ : 2 ≤ Fintype.card {j : ι // j ≠ i₀} := by
    have heq : Fintype.card {j : ι // j ≠ i₀} = (Finset.univ.erase i₀).card := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun (j : {j : ι // j ≠ i₀}) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    omega
  have hsumC : ∑ j : {j : ι // j ≠ i₀}, ‖C i₀ j.1‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase i₀, ‖C i₀ j‖ ^ 2 :=
    (sum_erase_eq_sum_subtype_ne i₀ (fun j ↦ ‖C i₀ j‖ ^ 2)).symm
  rw [cNumericalRange_eq_sphere_of_eq_zero_of_ne i₀ A C hC]
  ext z
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, x, hh, hx_sq, rfl⟩
    have hS : 0 ≤ ‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 := by
      rw [← hx_sq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let y : ℂ := ∑ j : {j : ι // j ≠ i₀}, C i₀ j.1 * x j
    have hy : ‖y‖ ^ 2 ≤ (‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2) *
        ∑ j ∈ Finset.univ.erase i₀, ‖C i₀ j‖ ^ 2 := by
      rw [← hsumC]
      exact (sphere_fiber_eq_closedDisk hcardJ (fun j ↦ C i₀ j.1) hS y).mp ⟨x, hx_sq, rfl⟩
    exact ⟨h, y, hh, hy, rfl⟩
  · rintro ⟨h, y, hh, hy, rfl⟩
    have hcs : ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ≤ ‖A.toEuclideanLin h‖ := by
      simpa [hh] using norm_inner_le_norm h (A.toEuclideanLin h)
    have hS : 0 ≤ ‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      linarith
    rw [← hsumC] at hy
    obtain ⟨x, hx_sq, rfl⟩ := (sphere_fiber_eq_closedDisk hcardJ (fun j ↦ C i₀ j.1) hS y).mpr hy
    exact ⟨h, x, hh, hx_sq, rfl⟩

/-- Specialization of `Matrix.cNumericalRange_eq_union_disks_of_eq_zero_of_ne` to
`Fin (m + 3)` with `C` supported in row `0`. -/
theorem cNumericalRange_fin_add_three_eq_union_disks (m : ℕ)
    (A C : Matrix (Fin (m + 3)) (Fin (m + 3)) ℂ)
    (hC : ∀ i j : Fin (m + 3), i ≠ 0 → C i j = 0) :
    C.cNumericalRange A =
      {z : ℂ | ∃ h : EuclideanSpace ℂ (Fin (m + 3)), ∃ y : ℂ,
        ‖h‖ = 1 ∧
        ‖y‖ ^ 2 ≤ (‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2) *
          ∑ j ∈ Finset.univ.erase (0 : Fin (m + 3)), ‖C 0 j‖ ^ 2 ∧
        C 0 0 * ⟪h, A.toEuclideanLin h⟫_ℂ + y = z} :=
  cNumericalRange_eq_union_disks_of_eq_zero_of_ne (by simp) 0 A C hC

/-- If `3 ≤ Fintype.card ι` and two complex matrices `C₁, C₂ : Matrix ι ι ℂ` vanish outside row
`i₀`, agree at `(i₀, i₀)`, and have equal off-diagonal squared row norms in row `i₀`, then
`C₁.cNumericalRange A = C₂.cNumericalRange A` for every `A : Matrix ι ι ℂ`. -/
theorem cNumericalRange_eq_of_row_norm_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 3 ≤ Fintype.card ι) (i₀ : ι) (A C₁ C₂ : Matrix ι ι ℂ)
    (hC₁ : ∀ i j : ι, i ≠ i₀ → C₁ i j = 0)
    (hC₂ : ∀ i j : ι, i ≠ i₀ → C₂ i j = 0)
    (hdiag : C₁ i₀ i₀ = C₂ i₀ i₀)
    (hrow : ∑ j ∈ Finset.univ.erase i₀, ‖C₁ i₀ j‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase i₀, ‖C₂ i₀ j‖ ^ 2) :
    C₁.cNumericalRange A = C₂.cNumericalRange A := by
  rw [cNumericalRange_eq_union_disks_of_eq_zero_of_ne hι i₀ A C₁ hC₁,
    cNumericalRange_eq_union_disks_of_eq_zero_of_ne hι i₀ A C₂ hC₂, hdiag, hrow]

/-- Specialization of `Matrix.cNumericalRange_eq_of_row_norm_sq_eq` to `Fin (m + 3)` at row `0`. -/
theorem cNumericalRange_fin_add_three_eq_of_row_norm_sq_eq (m : ℕ)
    (A C₁ C₂ : Matrix (Fin (m + 3)) (Fin (m + 3)) ℂ)
    (hC₁ : ∀ i j : Fin (m + 3), i ≠ 0 → C₁ i j = 0)
    (hC₂ : ∀ i j : Fin (m + 3), i ≠ 0 → C₂ i j = 0)
    (hdiag : C₁ 0 0 = C₂ 0 0)
    (hrow : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 3)), ‖C₁ 0 j‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase (0 : Fin (m + 3)), ‖C₂ 0 j‖ ^ 2) :
    C₁.cNumericalRange A = C₂.cNumericalRange A :=
  cNumericalRange_eq_of_row_norm_sq_eq (by simp) 0 A C₁ C₂ hC₁ hC₂ hdiag hrow

/-- Non-degenerate `Fin 3` witness exhibiting a non-normal matrix `A` and distinct row-`0`
matrices `C₁ ≠ C₂` with strictly positive union-of-disks fiber radius that jointly satisfy all
hypotheses of `Matrix.cNumericalRange_fin_add_three_eq_union_disks` and
`Matrix.cNumericalRange_fin_add_three_eq_of_row_norm_sq_eq`, yielding
`C₁.cNumericalRange A = C₂.cNumericalRange A`. -/
theorem exists_distinct_row_matrices_cNumericalRange_eq_fin_three :
    ∃ (A C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ) (h : EuclideanSpace ℂ (Fin 3)),
      C₁ ≠ C₂ ∧
      ¬ IsStarNormal A ∧
      (∀ i j : Fin 3, i ≠ 0 → C₁ i j = 0) ∧
      (∀ i j : Fin 3, i ≠ 0 → C₂ i j = 0) ∧
      C₁ 0 0 = C₂ 0 0 ∧
      ∑ j ∈ Finset.univ.erase (0 : Fin 3), ‖C₁ 0 j‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase (0 : Fin 3), ‖C₂ 0 j‖ ^ 2 ∧
      ‖h‖ = 1 ∧
      0 < (‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2) *
        ∑ j ∈ Finset.univ.erase (0 : Fin 3), ‖C₁ 0 j‖ ^ 2 ∧
      C₁.cNumericalRange A = C₂.cNumericalRange A := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1 + Matrix.single 1 2 1
  let C₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.single 0 0 1 + Matrix.single 0 1 3 + Matrix.single 0 2 4
  let C₂ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.single 0 0 1 + Matrix.single 0 2 (5 * Complex.I)
  let h : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  have hne : C₁ ≠ C₂ := fun heq ↦ by
    have h01 := congrFun (congrFun heq 0) 1
    simp [C₁, C₂] at h01
  have hnot_norm : ¬ IsStarNormal A := fun hnorm ↦ by
    have hcomm : Aᴴ * A = A * Aᴴ := by
      simpa only [star_eq_conjTranspose] using hnorm.star_comm_self.eq
    have h00 := congrFun (congrFun hcomm 0) 0
    simp [A, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hC₁ : ∀ i j : Fin 3, i ≠ 0 → C₁ i j = 0 := fun i j hi ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [C₁]
  have hC₂ : ∀ i j : Fin 3, i ≠ 0 → C₂ i j = 0 := fun i j hi ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [C₂]
  have hdiag : C₁ 0 0 = C₂ 0 0 := by simp [C₁, C₂]
  have hrow₁ : ∑ j ∈ Finset.univ.erase (0 : Fin 3), ‖C₁ 0 j‖ ^ 2 = 25 := by
    have htot : ∑ j : Fin 3, ‖C₁ 0 j‖ ^ 2 = 26 := by
      rw [Fin.sum_univ_three]
      have hc10 : C₁ 0 0 = 1 := by simp [C₁]
      have hc11 : C₁ 0 1 = 3 := by simp [C₁]
      have hc12 : C₁ 0 2 = 4 := by simp [C₁]
      rw [hc10, hc11, hc12]
      norm_num
    have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
      (fun j : Fin 3 ↦ ‖C₁ 0 j‖ ^ 2) (Finset.mem_univ 0)
    have hc0 : ‖C₁ 0 0‖ ^ 2 = 1 := by
      have h0 : C₁ 0 0 = 1 := by simp [C₁]
      rw [h0]; norm_num
    linarith
  have hrow₂ : ∑ j ∈ Finset.univ.erase (0 : Fin 3), ‖C₂ 0 j‖ ^ 2 = 25 := by
    have htot : ∑ j : Fin 3, ‖C₂ 0 j‖ ^ 2 = 26 := by
      rw [Fin.sum_univ_three]
      have hc20 : C₂ 0 0 = 1 := by simp [C₂]
      have hc21 : C₂ 0 1 = 0 := by simp [C₂]
      have hc22 : C₂ 0 2 = 5 * Complex.I := by simp [C₂]
      rw [hc20, hc21, hc22, norm_mul, Complex.norm_I, mul_one]
      norm_num
    have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
      (fun j : Fin 3 ↦ ‖C₂ 0 j‖ ^ 2) (Finset.mem_univ 0)
    have hc0 : ‖C₂ 0 0‖ ^ 2 = 1 := by
      have h0 : C₂ 0 0 = 1 := by simp [C₂]
      rw [h0]; norm_num
    linarith
  have hrow : ∑ j ∈ Finset.univ.erase (0 : Fin 3), ‖C₁ 0 j‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase (0 : Fin 3), ‖C₂ 0 j‖ ^ 2 := hrow₁.trans hrow₂.symm
  have hh_norm : ‖h‖ = 1 := by simp [h]
  have hAh : A.toEuclideanLin h = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;>
      simp [A, h, toLpLin_apply, EuclideanSpace.single]
  have hAh_norm : ‖A.toEuclideanLin h‖ ^ 2 = 1 := by
    rw [hAh]; simp
  have hAh_inner : ⟪h, A.toEuclideanLin h⟫_ℂ = 0 := by
    rw [hAh, PiLp.inner_apply, Fin.sum_univ_three]
    simp [h, EuclideanSpace.single]
  have hpos : 0 < (‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2) *
      ∑ j ∈ Finset.univ.erase (0 : Fin 3), ‖C₁ 0 j‖ ^ 2 := by
    rw [hAh_norm, hAh_inner, norm_zero, zero_pow two_ne_zero, hrow₁]
    norm_num
  exact ⟨A, C₁, C₂, h, hne, hnot_norm, hC₁, hC₂, hdiag, hrow, hh_norm, hpos,
    cNumericalRange_fin_add_three_eq_of_row_norm_sq_eq 0 A C₁ C₂ hC₁ hC₂ hdiag hrow⟩

end RankOne

end Matrix

end Papers.arxiv_2504_05481

end MatrixDecls
