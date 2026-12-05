module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Ruchiev, Bryn Davies, "Energy
   estimates for wave amplification in quasiperiodic Fibonacci time-modulated media",
   arXiv:2511.11140 (v1), https://arxiv.org/abs/2511.11140v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2511_11140.TransferMatrices

/-!
# Temporal Bloch Dispersion, Stroboscopic Eigenpairs, and $k$ Gaps

This module formalizes the temporal Bloch dispersion relation
`\cos(T\omega) = \frac{1}{2}\mathrm{tr}(\mathcal{M})`, stroboscopic eigenpair evolution
`(M^j)(A v_1 + B v_2) = A \lambda_1^j v_1 + B \lambda_2^j v_2`, and the three-way
characterization of supercell `$k$` gaps for `SU(1,1)` transfer matrices.

## Main declarations

- `HasRealBlochSolution`, `InKGap`: temporal Bloch dispersion solvability
  `\cos(T\omega) = \frac{1}{2}\mathrm{tr}(\mathcal{M})` and supercell `$k$`-gap membership
  `|\mathrm{tr}(\mathcal{M})| > 2`.
- `inKGap_iff_not_hasRealBlochSolution`: for `T \ne 0` and `M \in SU(1,1)`, `InKGap M` holds if
  and only if `\cos(T\omega) = \frac{1}{2}\mathrm{tr}(M)` admits no real solution `\omega`.
- `matrix_pow_mulVec_eigenpair_combination`: stroboscopic iteration
  `M^j (A v_1 + B v_2) = A \lambda_1^j v_1 + B \lambda_2^j v_2`.
- `max_norm_gt_one_iff_two_lt_abs_of_mul_eq_one`, `isSU11_eigenpair_max_norm_gt_one_iff_inKGap`:
  equivalence of `\max(\|\lambda_1\|, \|\lambda_2\|) > 1` with `InKGap M`.
- `bandEdge_identity_hasRealBlochSolution_and_max_eigenvalue_eq_one`: band-edge verification at
  `M = I_2` (`\mathrm{tr}(M) = 2`, `\omega = 0`, `\max(\|\lambda_1\|, \|\lambda_2\|) = 1`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.11140v1`):
- `\eqref{eq:dispersion}`, `\eqref{eig_growth}` (`main.tex:172-189`) — `HasRealBlochSolution`,
  `InKGap`, `inKGap_iff_not_hasRealBlochSolution`, `matrix_pow_mulVec_eigenpair_combination`,
  `max_norm_gt_one_iff_two_lt_abs_of_mul_eq_one`, `isSU11_eigenpair_max_norm_gt_one_iff_inKGap`,
  `bandEdge_identity_hasRealBlochSolution_and_max_eigenvalue_eq_one`.

## Formalization Notes

See `README.md#formalization-notes`
(`bandEdge_identity_hasRealBlochSolution_and_max_eigenvalue_eq_one`) for the band-edge equivalence
refinement at `|\mathrm{tr}(M)| = 2` (`main.tex:185`).
-/

public section

namespace Papers.arxiv_2511_11140

/-- A transfer matrix `M` admits a real-valued Bloch quasifrequency `\omega \in \mathbb{R}` for
supercell duration `T` if `\mathrm{Im}(\mathrm{tr}(M)) = 0` and
`\cos(T \omega) = \frac{1}{2} \mathrm{Re}(\mathrm{tr}(M))`. -/
def HasRealBlochSolution (M : Matrix (Fin 2) (Fin 2) ℂ) (T : ℝ) : Prop :=
  M.trace.im = 0 ∧ ∃ ω : ℝ, Real.cos (T * ω) = M.trace.re / 2

/-- Definitional unfolding of `HasRealBlochSolution`. -/
lemma hasRealBlochSolution_def (M : Matrix (Fin 2) (Fin 2) ℂ) (T : ℝ) :
    HasRealBlochSolution M T ↔
      M.trace.im = 0 ∧ ∃ ω : ℝ, Real.cos (T * ω) = M.trace.re / 2 := by
  simp [HasRealBlochSolution]

/-- A unit-determinant real-trace transfer matrix `M` lies in a `$k$` gap if
`|\mathrm{Re}(\mathrm{tr}(M))| > 2`. -/
def InKGap (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  2 < |M.trace.re|

/-- Definitional unfolding of `InKGap`. -/
lemma inKGap_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    InKGap M ↔ 2 < |M.trace.re| := by
  simp [InKGap]

/-- For `T ≠ 0` and any `M \in SU(1,1)`, `M` lies in a `$k$` gap (`|\mathrm{tr}(M)| > 2`) if and
only if the Bloch dispersion relation `\cos(T\omega) = \frac{1}{2}\mathrm{tr}(M)` has no real
solution `\omega \in \mathbb{R}`. -/
theorem inKGap_iff_not_hasRealBlochSolution {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSU11 M)
    {T : ℝ} (hT : T ≠ 0) :
    InKGap M ↔ ¬ HasRealBlochSolution M T := by
  rw [inKGap_def, hasRealBlochSolution_def]
  have him : M.trace.im = 0 := isSU11_trace_im_eq_zero hM
  constructor
  · intro hgap ⟨_, ω, hω⟩
    have hle : |Real.cos (T * ω)| ≤ 1 := Real.abs_cos_le_one (T * ω)
    rw [hω, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
    linarith
  · intro hnot
    by_contra hle
    push Not at hle
    apply hnot
    refine ⟨him, Real.arccos (M.trace.re / 2) / T, ?_⟩
    have hmul : T * (Real.arccos (M.trace.re / 2) / T) = Real.arccos (M.trace.re / 2) :=
      mul_div_cancel₀ _ hT
    rw [hmul]
    apply Real.cos_arccos
    · linarith [(abs_le.mp hle).1]
    · linarith [(abs_le.mp hle).2]

/-- Stroboscopic supercell evolution (`\eqref{eig_growth}`): if `M v_1 = \lambda_1 v_1` and
`M v_2 = \lambda_2 v_2`, then for any initial state `w_0 = A v_1 + B v_2` and any integer number
of periods `j \in \mathbb{N}`, `(M^j) w_0 = A \lambda_1^j v_1 + B \lambda_2^j v_2`. -/
theorem matrix_pow_mulVec_eigenpair_combination (M : Matrix (Fin 2) (Fin 2) ℂ)
    {lam₁ lam₂ : ℂ} {v₁ v₂ : Fin 2 → ℂ} (hv₁ : M.mulVec v₁ = lam₁ • v₁)
    (hv₂ : M.mulVec v₂ = lam₂ • v₂) (A B : ℂ) (j : ℕ) :
    (M ^ j).mulVec (A • v₁ + B • v₂) = (A * lam₁ ^ j) • v₁ + (B * lam₂ ^ j) • v₂ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hv₁, hv₂, smul_smul, smul_smul, pow_succ, pow_succ,
      mul_assoc, mul_assoc]

/-- Quadratic spectral equivalence for unit-determinant real-trace matrices: if
`\lambda_1 \lambda_2 = 1` and `\lambda_1 + \lambda_2 = x \in \mathbb{R}`, then
`\max(\|\lambda_1\|, \|\lambda_2\|) > 1` if and only if `|x| > 2`. -/
theorem max_norm_gt_one_iff_two_lt_abs_of_mul_eq_one {lam₁ lam₂ : ℂ} {x : ℝ}
    (hprod : lam₁ * lam₂ = 1) (hsum : lam₁ + lam₂ = (x : ℂ)) :
    1 < max ‖lam₁‖ ‖lam₂‖ ↔ 2 < |x| := by
  constructor
  · intro hmax
    have hnorm_prod : ‖lam₁‖ * ‖lam₂‖ = 1 := by
      rw [← norm_mul, hprod, norm_one]
    have hne1 : ‖lam₁‖ ≠ 1 := by
      intro h1
      have h2 : ‖lam₂‖ = 1 := by linarith [mul_one ‖lam₂‖, h1 ▸ hnorm_prod]
      rw [h1, h2, max_self] at hmax
      exact lt_irrefl 1 hmax
    by_contra hx_le
    push Not at hx_le
    have hquad : (lam₁ - (x : ℂ) / 2) ^ 2 = (((x ^ 2 / 4 - 1 : ℝ) : ℂ)) := by
      have hlam₂ : lam₂ = (x : ℂ) - lam₁ := eq_sub_of_add_eq' hsum
      rw [hlam₂] at hprod
      push_cast
      linear_combination -hprod
    have hnonpos : x ^ 2 / 4 - 1 ≤ 0 := by
      have hsq : x ^ 2 ≤ 4 := by nlinarith [abs_le.mp hx_le]
      linarith
    have hre_zero : (lam₁ - (x : ℂ) / 2).re = 0 := by
      have hre := congr_arg Complex.re hquad
      have him := congr_arg Complex.im hquad
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        at hre him
      by_cases him0 : (lam₁ - (x : ℂ) / 2).im = 0
      · rw [him0] at hre
        nlinarith
      · have : 2 * (lam₁ - (x : ℂ) / 2).re * (lam₁ - (x : ℂ) / 2).im = 0 := by linarith
        rcases mul_eq_zero.mp this with h2r | hi
        · linarith
        · exact absurd hi him0
    have hre_lam₁ : lam₁.re = x / 2 := by
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re] at hre_zero
      linarith
    have him_sq : lam₁.im ^ 2 = 1 - x ^ 2 / 4 := by
      have hre := congr_arg Complex.re hquad
      have him_eq : (lam₁ - (x : ℂ) / 2).im = lam₁.im := by simp
      simp only [sq, Complex.mul_re, hre_zero, him_eq, Complex.ofReal_re] at hre
      linarith
    have hnorm_sq : ‖lam₁‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre_lam₁, him_sq]
      ring
    have hnorm_one : ‖lam₁‖ = 1 := by
      nlinarith [norm_nonneg lam₁]
    exact hne1 hnorm_one
  · intro hx
    have hroot : ∃ r : ℝ, 1 < |r| ∧ ((r : ℂ) = lam₁ ∨ (r : ℂ) = lam₂) := by
      let s := Real.sqrt (x ^ 2 - 4)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_abs x])
      have hs_sq : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith [sq_abs x])
      let r₁ : ℝ := (x + s) / 2
      let r₂ : ℝ := (x - s) / 2
      have hfact : (lam₁ - (r₁ : ℂ)) * (lam₁ - (r₂ : ℂ)) = 0 := by
        have hlam₂ : lam₂ = (x : ℂ) - lam₁ := eq_sub_of_add_eq' hsum
        rw [hlam₂] at hprod
        have hs_sq_c : (s : ℂ) ^ 2 = (x : ℂ) ^ 2 - 4 := by exact_mod_cast hs_sq
        dsimp [r₁, r₂]
        push_cast
        linear_combination -hprod - hs_sq_c / 4
      by_cases hx_pos : 0 ≤ x
      · have hx_gt : 2 < x := by rwa [abs_of_nonneg hx_pos] at hx
        have hr₁_gt : 1 < |r₁| := by
          rw [abs_of_pos (by dsimp [r₁]; linarith)]
          dsimp [r₁]; linarith
        rcases mul_eq_zero.mp hfact with h1 | h2
        · exact ⟨r₁, hr₁_gt, Or.inl (sub_eq_zero.mp h1).symm⟩
        · have hlam₁_eq : lam₁ = (r₂ : ℂ) := sub_eq_zero.mp h2
          have hlam₂_eq : (r₁ : ℂ) = lam₂ := by
            dsimp [r₁, r₂] at hlam₁_eq ⊢
            push_cast at hlam₁_eq ⊢
            linear_combination -hsum + hlam₁_eq
          exact ⟨r₁, hr₁_gt, Or.inr hlam₂_eq⟩
      · push Not at hx_pos
        have hx_lt : x < -2 := by
          rw [abs_of_neg hx_pos] at hx
          linarith
        have hr₂_gt : 1 < |r₂| := by
          rw [abs_of_neg (by dsimp [r₂]; linarith)]
          dsimp [r₂]; linarith
        rcases mul_eq_zero.mp hfact with h1 | h2
        · have hlam₁_eq : lam₁ = (r₁ : ℂ) := sub_eq_zero.mp h1
          have hlam₂_eq : (r₂ : ℂ) = lam₂ := by
            dsimp [r₁, r₂] at hlam₁_eq ⊢
            push_cast at hlam₁_eq ⊢
            linear_combination -hsum + hlam₁_eq
          exact ⟨r₂, hr₂_gt, Or.inr hlam₂_eq⟩
        · exact ⟨r₂, hr₂_gt, Or.inl (sub_eq_zero.mp h2).symm⟩
    rcases hroot with ⟨r, hr, hlam | hlam⟩
    · rw [← hlam, Complex.norm_real, Real.norm_eq_abs]
      exact lt_max_of_lt_left hr
    · rw [← hlam, Complex.norm_real, Real.norm_eq_abs]
      exact lt_max_of_lt_right hr

/-- For any `M \in SU(1,1)` whose eigenvalues `\lambda_1, \lambda_2` satisfy
`\lambda_1 \lambda_2 = \det(M)` and `\lambda_1 + \lambda_2 = \mathrm{tr}(M)`,
`\max(\|\lambda_1\|, \|\lambda_2\|) > 1` holds if and only if `M` lies in a `$k$` gap
(`¬ HasRealBlochSolution M T` for `T ≠ 0`). -/
theorem isSU11_eigenpair_max_norm_gt_one_iff_inKGap {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSU11 M) {lam₁ lam₂ : ℂ} (hprod : lam₁ * lam₂ = M.det) (hsum : lam₁ + lam₂ = M.trace) :
    1 < max ‖lam₁‖ ‖lam₂‖ ↔ InKGap M := by
  rw [isSU11_det_eq_one hM] at hprod
  rw [isSU11_trace_eq_re hM] at hsum
  rw [inKGap_def]
  exact max_norm_gt_one_iff_two_lt_abs_of_mul_eq_one hprod hsum

/-- At the band-edge `M = I_2` (`\mathrm{tr}(M) = 2`, `\lambda_1 = \lambda_2 = 1`), `M \in SU(1,1)`
admits the real Bloch solution `\omega = 0` (`\cos(T \cdot 0) = 1`), lies outside the `$k$` gap,
and satisfies `\max(\|\lambda_1\|, \|\lambda_2\|) = 1` (confirming that real Bloch solutions
characterize `\max(\|\lambda_1\|, \|\lambda_2\|) \le 1` while strict growth `> 1` characterizes
the `$k$`-gap complement `¬ HasRealBlochSolution M T`). -/
theorem bandEdge_identity_hasRealBlochSolution_and_max_eigenvalue_eq_one (T : ℝ) :
    IsSU11 (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      HasRealBlochSolution (1 : Matrix (Fin 2) (Fin 2) ℂ) T ∧
      ¬ InKGap (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      max ‖(1 : ℂ)‖ ‖(1 : ℂ)‖ = 1 := by
  refine ⟨isSU11_one, ⟨by simp, 0, by simp⟩, ?_, by simp⟩
  rw [inKGap_def]
  simp

end Papers.arxiv_2511_11140
