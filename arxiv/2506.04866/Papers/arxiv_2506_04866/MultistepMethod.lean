module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. V. Pletnev, "On the construction of a
   gradient method of quadratic optimization, optimal from the point of view of minimizing the
   distance to the exact solution", arXiv:2506.04866 (v1), https://arxiv.org/abs/2506.04866.
   Original paper copyright (c) 2025 N. V. Pletnev (© 2025 г. Н.В. Плетнев), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2506_04866.ZeroMomentMethod

/-!
# Moment and Multistep Minimal-Error Methods for Quadratic Optimization

Formalizes the 1-moment (Section 3.2) and `m`-moment / `∞`-moment multistep minimal-error methods
(Section 3.3, Lemma 1) of N. V. Pletnev (`arXiv:2506.04866v1`, `main.tex` lines 150–354).

## Main declarations
* **Section 3.2**: `momentUpdate_eq_dirUpdate`, `norm_momentUpdate_sub_sq_eq`, `oneMomentGramDet`,
  `oneMomentDir`, `oneMomentStepSize`, `oneMomentMomentum`, `oneMomentUpdate`,
  `oneMomentGramDet_pos`, `oneMoment_normal_equations`, `norm_oneMomentUpdate_sub_sq_le`,
  `norm_momentUpdate_sub_sq_eq_oneMomentUpdate_iff`.
* **Section 3.3**: `mMomentIter`, `mMomentStepVec`, `mMomentDir`, `infMomentIter`,
  `infMomentStepVec`, `infMomentDir`, `inner_mMomentStepVec_eq_zero`,
  `inner_infMomentStepVec_eq_zero`, `norm_mMomentDir_sq_eq`, `mMomentAngle`, `infMomentAngle`,
  `sin_mMomentAngle_pos`, `mMomentIter_succ_eq_minErrorDirStep`, `mMomentDir_eq_recurrent`,
  `mMomentSearchSubspace`, `infMomentSearchSubspace`, `isLeast_norm_sub_sq_mMomentSearchSubspace`,
  `isLeast_norm_sub_sq_infMomentSearchSubspace`.

## Source correspondence
* Section 3.2 (`main.tex` lines 150–235, `\label{moment_dq}`–`\label{alpha_k_2}`): 1-moment method.
* Section 3.3 (`main.tex` lines 237–354, `\label{m_moment_dq}`–`\label{s_m_moment_requrrent}`,
  Lemma 1 `\label{lemma:ortogonality}`): `m`-moment and `∞`-moment minimal-error methods.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2506_04866
open scoped InnerProductSpace Pointwise

/-! ### 1. Section 3.2 — The 1-Moment Minimal-Error Method -/

section OneMomentGeometry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Equivalence between the displacement form `q_k - α_k • g_k + γ_k • (q_k - q_prev)` and the
direction form `q_k + α_k • (-g_k + β_k • s_prev)` when `q_k - q_prev = α_prev • s_prev` and
`γ_k * α_prev = α_k * β_k`. -/
theorem momentUpdate_eq_dirUpdate {q_k q_prev g_k s_prev : H} {α_k γ_k α_prev β_k : ℝ}
    (hdq : q_k - q_prev = α_prev • s_prev) (hcoeff : γ_k * α_prev = α_k * β_k) :
    q_k - α_k • g_k + γ_k • (q_k - q_prev) = q_k + α_k • (-g_k + β_k • s_prev) := by
  rw [hdq, ← mul_smul, hcoeff, smul_add, smul_neg, mul_smul]; abel
/-- Two-parameter squared-distance expansion of `‖q_k - α • g + γ • h - q_star‖ ^ 2`. -/
theorem norm_momentUpdate_sub_sq_eq (q_star q_k g h : H) (α γ : ℝ) :
    ‖q_k - α • g + γ • h - q_star‖ ^ 2 = ‖q_k - q_star‖ ^ 2 + α ^ 2 * ‖g‖ ^ 2 + γ ^ 2 * ‖h‖ ^ 2 -
      2 * α * ⟪q_k - q_star, g⟫_ℝ + 2 * γ * ⟪q_k - q_star, h⟫_ℝ - 2 * α * γ * ⟪g, h⟫_ℝ := by
  have hsub : ‖γ • h - α • g‖ ^ 2 = γ ^ 2 * ‖h‖ ^ 2 - 2 * α * γ * ⟪g, h⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm h g,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  rw [show q_k - α • g + γ • h - q_star = (q_k - q_star) + (γ • h - α • g) by abel,
    norm_add_sq_real, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hsub]; ring
/-- The `2 × 2` Gram determinant `‖g‖ ^ 2 * ‖h‖ ^ 2 - ⟪g, h⟫ ^ 2`. -/
noncomputable def oneMomentGramDet (g h : H) : ℝ := ‖g‖ ^ 2 * ‖h‖ ^ 2 - ⟪g, h⟫_ℝ ^ 2
/-- Definitional expansion of `oneMomentGramDet`. -/
theorem oneMomentGramDet_def (g h : H) :
    oneMomentGramDet g h = ‖g‖ ^ 2 * ‖h‖ ^ 2 - ⟪g, h⟫_ℝ ^ 2 := by rfl
/-- Nonnegativity `0 ≤ oneMomentGramDet g h` by the Cauchy–Schwarz inequality. -/
theorem oneMomentGramDet_nonneg (g h : H) : 0 ≤ oneMomentGramDet g h := by
  simpa [oneMomentGramDet_def, sub_nonneg, sq_abs, mul_pow] using
    pow_le_pow_left₀ (abs_nonneg ⟪g, h⟫_ℝ) (abs_real_inner_le_norm g h) 2
/-- Orthogonalized 1-moment search direction `-g + (⟪g, h⟫ / ‖h‖ ^ 2) • h`. -/
noncomputable def oneMomentDir (g h : H) : H := -g + (⟪g, h⟫_ℝ / ‖h‖ ^ 2) • h
/-- Definitional expansion of `oneMomentDir`. -/
theorem oneMomentDir_def (g h : H) : oneMomentDir g h = -g + (⟪g, h⟫_ℝ / ‖h‖ ^ 2) • h := by rfl
@[simp, grind =] theorem oneMomentDir_zero_right (g : H) : oneMomentDir g 0 = -g := by
  simp [oneMomentDir_def]
/-- Orthogonality `⟪oneMomentDir g h, h⟫_ℝ = 0`. -/
theorem inner_oneMomentDir_right (g h : H) : ⟪oneMomentDir g h, h⟫_ℝ = 0 := by
  rcases eq_or_ne h 0 with rfl | hh; · simp
  rw [oneMomentDir_def, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hh)),
    neg_add_cancel]
/-- Pythagorean decomposition `‖oneMomentDir g h‖ ^ 2 + ⟪g, h⟫ ^ 2 / ‖h‖ ^ 2 = ‖g‖ ^ 2`. -/
theorem norm_oneMomentDir_sq_add (g h : H) :
    ‖oneMomentDir g h‖ ^ 2 + ⟪g, h⟫_ℝ ^ 2 / ‖h‖ ^ 2 = ‖g‖ ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh; · simp
  have hhn := norm_ne_zero_iff.mpr hh; have hsq := congrArg (‖·‖ ^ 2)
    (eq_sub_of_add_eq (oneMomentDir_def g h).symm)
  rw [norm_neg, norm_sub_sq_real, real_inner_smul_right, inner_oneMomentDir_right, mul_zero,
    mul_zero, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq; rw [hsq]; field_simp
/-- Factorization `oneMomentGramDet g h = ‖oneMomentDir g h‖ ^ 2 * ‖h‖ ^ 2`. -/
theorem oneMomentGramDet_eq_norm_oneMomentDir_sq_mul (g h : H) :
    oneMomentGramDet g h = ‖oneMomentDir g h‖ ^ 2 * ‖h‖ ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh; · simp [oneMomentGramDet_def]
  have hhn := norm_ne_zero_iff.mpr hh; rw [oneMomentGramDet_def, ← norm_oneMomentDir_sq_add g h]
  field_simp; ring
/-- Scale invariance of `oneMomentDir` in `h = c • s` (`c ≠ 0`). -/
theorem oneMomentDir_smul_right (g s : H) {c : ℝ} (hc : c ≠ 0) :
    oneMomentDir g (c • s) = -g + (⟪g, s⟫_ℝ / ‖s‖ ^ 2) • s := by
  rcases eq_or_ne s 0 with rfl | hs; · simp [oneMomentDir_def]
  have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  rw [oneMomentDir_def, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    smul_smul]; congr 2; field_simp
end OneMomentGeometry

section OneMomentDefs
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] (A : H →ᴬ[ℝ] F) (f : F)
/-- Optimal 1-moment step size `2 * J(q_k) / ‖oneMomentDir ∇J(q_k) h‖ ^ 2`. -/
noncomputable def oneMomentStepSize (q_k h : H) : ℝ :=
  2 * quadMisfit A f q_k / ‖oneMomentDir (gradient (quadMisfit A f) q_k) h‖ ^ 2
/-- Definitional expansion of `oneMomentStepSize`. -/
theorem oneMomentStepSize_def (q_k h : H) : oneMomentStepSize A f q_k h =
    2 * quadMisfit A f q_k / ‖oneMomentDir (gradient (quadMisfit A f) q_k) h‖ ^ 2 := by rfl
/-- Optimal 1-moment momentum coefficient `α_k * (⟪∇J(q_k), h⟫ / ‖h‖ ^ 2)`. -/
noncomputable def oneMomentMomentum (q_k h : H) : ℝ :=
  oneMomentStepSize A f q_k h * (⟪gradient (quadMisfit A f) q_k, h⟫_ℝ / ‖h‖ ^ 2)
/-- Definitional expansion of `oneMomentMomentum`. -/
theorem oneMomentMomentum_def (q_k h : H) : oneMomentMomentum A f q_k h =
    oneMomentStepSize A f q_k h * (⟪gradient (quadMisfit A f) q_k, h⟫_ℝ / ‖h‖ ^ 2) := by rfl
/-- Single locally optimal 1-moment update `q_k + α_opt • oneMomentDir ∇J(q_k) h`. -/
noncomputable def oneMomentUpdate (q_k h : H) : H :=
  q_k + oneMomentStepSize A f q_k h • oneMomentDir (gradient (quadMisfit A f) q_k) h
/-- Definitional expansion of `oneMomentUpdate`. -/
theorem oneMomentUpdate_def (q_k h : H) : oneMomentUpdate A f q_k h =
    q_k + oneMomentStepSize A f q_k h • oneMomentDir (gradient (quadMisfit A f) q_k) h := by rfl
/-- Equivalence between direction form `oneMomentUpdate A f q_k h` and displacement form
`q_k - oneMomentStepSize A f q_k h • ∇J(q_k) + oneMomentMomentum A f q_k h • h`. -/
theorem oneMomentUpdate_eq_displacement (q_k h : H) : oneMomentUpdate A f q_k h =
    q_k - oneMomentStepSize A f q_k h • gradient (quadMisfit A f) q_k +
      oneMomentMomentum A f q_k h • h := by
  rw [oneMomentUpdate_def, oneMomentDir_def, oneMomentMomentum_def, smul_add, smul_neg, mul_smul]
  abel
end OneMomentDefs

section OneMomentOptimality
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {A : H →ᴬ[ℝ] F} {f : F} {q_star q_k h : H}
/-- Non-vanishing of `oneMomentDir (∇J(q_k)) h` when `A q_star = f`, `⟪q_k - q_star, h⟫_ℝ = 0`,
and `A q_k ≠ f`. -/
theorem oneMomentDir_gradient_ne_zero (hq_star : A q_star = f) (horth : ⟪q_k - q_star, h⟫_ℝ = 0)
    (hne : A q_k ≠ f) : oneMomentDir (gradient (quadMisfit A f) q_k) h ≠ 0 := fun hs0 ↦ by
  rw [oneMomentDir_def, neg_add_eq_zero] at hs0
  have hinner := inner_sub_gradient_quadMisfit hq_star q_k
  rw [hs0, real_inner_smul_right, horth, mul_zero] at hinner
  exact hne ((quadMisfit_eq_zero_iff A f q_k).mp (by linarith))
/-- Positivity `0 < oneMomentGramDet (∇J(q_k)) h` when `A q_star = f`, `⟪q_k - q_star, h⟫_ℝ = 0`,
`h ≠ 0`, and `A q_k ≠ f`. -/
theorem oneMomentGramDet_pos (hq_star : A q_star = f) (horth : ⟪q_k - q_star, h⟫_ℝ = 0)
    (hh : h ≠ 0) (hne : A q_k ≠ f) : 0 < oneMomentGramDet (gradient (quadMisfit A f) q_k) h := by
  rw [oneMomentGramDet_eq_norm_oneMomentDir_sq_mul]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (oneMomentDir_gradient_ne_zero hq_star horth hne)))
    (sq_pos_of_pos (norm_pos_iff.mpr hh))
/-- Identification `oneMomentStepSize A f q_k h = minErrorStepSize q_star q_k (oneMomentDir ...)`
when `A q_star = f` and `⟪q_k - q_star, h⟫_ℝ = 0`. -/
theorem oneMomentStepSize_eq_minErrorStepSize (hq_star : A q_star = f)
    (horth : ⟪q_k - q_star, h⟫_ℝ = 0) : oneMomentStepSize A f q_k h =
      minErrorStepSize q_star q_k (oneMomentDir (gradient (quadMisfit A f) q_k) h) := by
  rw [oneMomentStepSize_def, minErrorStepSize_def]; congr 1
  rw [oneMomentDir_def, inner_add_right, inner_neg_right, real_inner_smul_right, horth, mul_zero,
    add_zero, neg_neg, inner_sub_gradient_quadMisfit hq_star q_k]
/-- `(oneMomentStepSize, oneMomentMomentum)` solves the `2 × 2` normal equations when
`A q_star = f` and `⟪q_k - q_star, h⟫_ℝ = 0`. -/
theorem oneMoment_normal_equations (hq_star : A q_star = f) (horth : ⟪q_k - q_star, h⟫_ℝ = 0) :
    oneMomentStepSize A f q_k h * ‖gradient (quadMisfit A f) q_k‖ ^ 2 -
      oneMomentMomentum A f q_k h * ⟪gradient (quadMisfit A f) q_k, h⟫_ℝ = 2 * quadMisfit A f q_k ∧
      -oneMomentStepSize A f q_k h * ⟪gradient (quadMisfit A f) q_k, h⟫_ℝ +
        oneMomentMomentum A f q_k h * ‖h‖ ^ 2 = 0 := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne (A q_k) f with hAq | hne
    · rw [(gradient_quadMisfit_eq_zero_iff_of_eq hq_star q_k).mpr hAq,
        (quadMisfit_eq_zero_iff A f q_k).mpr hAq]; simp
    · have hs0 := norm_ne_zero_iff.mpr (oneMomentDir_gradient_ne_zero hq_star horth hne)
      rw [← norm_oneMomentDir_sq_add (gradient (quadMisfit A f) q_k) h, oneMomentMomentum_def]
      ring_nf; rw [oneMomentStepSize_def]; field_simp
  · rcases eq_or_ne h 0 with rfl | hh; · simp [oneMomentMomentum_def]
    have hh0 : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh; rw [oneMomentMomentum_def]; field_simp; ring
private lemma norm_momentUpdate_sub_sq_decomp (hq_star : A q_star = f)
    (horth : ⟪q_k - q_star, h⟫_ℝ = 0) (α γ : ℝ) :
    let g := gradient (quadMisfit A f) q_k; let α₀ := oneMomentStepSize A f q_k h
    let γ₀ := oneMomentMomentum A f q_k h
    ‖q_k - α • g + γ • h - q_star‖ ^ 2 = ‖oneMomentUpdate A f q_k h - q_star‖ ^ 2 +
      (α - α₀) ^ 2 * ‖oneMomentDir g h‖ ^ 2 + (γ - γ₀ - (α - α₀) * (⟪g, h⟫_ℝ / ‖h‖ ^ 2)) ^ 2 *
        ‖h‖ ^ 2 := by
  intro g α₀ γ₀; set s := oneMomentDir g h; set β := ⟪g, h⟫_ℝ / ‖h‖ ^ 2
  set q₁ := oneMomentUpdate A f q_k h; have horth_s : ⟪q₁ - q_star, s⟫_ℝ = 0 := by
    dsimp only [q₁, s, g]; rw [oneMomentUpdate_def, oneMomentStepSize_eq_minErrorStepSize hq_star
      horth, ← minErrorDirStep_def, inner_minErrorDirStep_sub_right]
  have horth_h : ⟪q₁ - q_star, h⟫_ℝ = 0 := by
    rw [show q₁ - q_star = (q_k - q_star) + α₀ • s by change (q_k + α₀ • s) - q_star = _; abel,
      inner_add_left, real_inner_smul_left, horth, inner_oneMomentDir_right, mul_zero, add_zero]
  rw [show q_k - α • g + γ • h - q_star = (q₁ - q_star) + ((α - α₀) • s +
      (γ - γ₀ - (α - α₀) * β) • h) by change q_k - α • g + γ • h - q_star =
        (q_k + α₀ • (-g + β • h) - q_star) + ((α - α₀) • (-g + β • h) +
          (γ - α₀ * β - (α - α₀) * β) • h); module,
    norm_add_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_right, horth_s,
    horth_h, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    inner_oneMomentDir_right, norm_smul, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]; ring
/-- Global 2D optimality of `oneMomentUpdate A f q_k h` among updates
`q_k - α • ∇J(q_k) + γ • h` when `A q_star = f` and `⟪q_k - q_star, h⟫_ℝ = 0`. -/
theorem norm_oneMomentUpdate_sub_sq_le (hq_star : A q_star = f) (horth : ⟪q_k - q_star, h⟫_ℝ = 0)
    (α γ : ℝ) : ‖oneMomentUpdate A f q_k h - q_star‖ ^ 2 ≤
      ‖q_k - α • gradient (quadMisfit A f) q_k + γ • h - q_star‖ ^ 2 := by
  rw [norm_momentUpdate_sub_sq_decomp hq_star horth α γ, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
/-- Strict uniqueness of `(oneMomentStepSize, oneMomentMomentum)` when `A q_k ≠ f` and `h ≠ 0`. -/
theorem norm_momentUpdate_sub_sq_eq_oneMomentUpdate_iff (hq_star : A q_star = f)
    (horth : ⟪q_k - q_star, h⟫_ℝ = 0) (hne : A q_k ≠ f) (hh : h ≠ 0) (α γ : ℝ) :
    ‖q_k - α • gradient (quadMisfit A f) q_k + γ • h - q_star‖ ^ 2 =
      ‖oneMomentUpdate A f q_k h - q_star‖ ^ 2 ↔
        α = oneMomentStepSize A f q_k h ∧ γ = oneMomentMomentum A f q_k h := by
  rw [norm_momentUpdate_sub_sq_decomp hq_star horth α γ]
  set α₀ := oneMomentStepSize A f q_k h; set γ₀ := oneMomentMomentum A f q_k h
  have hs_pos := sq_pos_of_pos (norm_pos_iff.mpr (oneMomentDir_gradient_ne_zero hq_star horth hne))
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; ring⟩
  have hα : α = α₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hh)] : (α - α₀) ^ 2 = 0))
  have hγ0 := sq_eq_zero_iff.mp (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hh)] :
    (γ - γ₀ - (α - α₀) * (⟪gradient (quadMisfit A f) q_k, h⟫_ℝ / ‖h‖ ^ 2)) ^ 2 = 0)
  rw [hα, sub_self, zero_mul, sub_zero] at hγ0; exact ⟨hα, sub_eq_zero.mp hγ0⟩
end OneMomentOptimality

/-! ### 2. Section 3.3 — `m`-Moment and `∞`-Moment Recurrences, Lemma 1, and Angles -/
section PrefixHelper
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
private noncomputable def extendPrefix {k : ℕ} (p : Fin (k + 1) → H) (n : ℕ) : H :=
  if hn : n < k + 1 then p ⟨n, hn⟩ else 0
private noncomputable def momentPrefixAux (A : H →ᴬ[ℝ] F) (f : F)
    (dirFn : (ℕ → H) → ℕ → H → H) (q₀ : H) : ∀ k : ℕ, Fin (k + 1) → H
  | 0 => fun _ ↦ q₀
  | k + 1 => let p := momentPrefixAux A f dirFn q₀ k; let q_k := p ⟨k, Nat.lt_succ_self k⟩
    let s_k := dirFn (fun j ↦ extendPrefix p (j + 1) - extendPrefix p j) k q_k
    fun i ↦ if hi : (i : ℕ) < k + 1 then p ⟨i, hi⟩
      else q_k + (2 * quadMisfit A f q_k / ‖s_k‖ ^ 2) • s_k
private noncomputable def momentIterAux (A : H →ᴬ[ℝ] F) (f : F)
    (dirFn : (ℕ → H) → ℕ → H → H) (q₀ : H) (k : ℕ) : H :=
  momentPrefixAux A f dirFn q₀ k ⟨k, Nat.lt_succ_self k⟩
private lemma momentPrefixAux_lt (A : H →ᴬ[ℝ] F) (f : F) (dirFn : (ℕ → H) → ℕ → H → H)
    (q₀ : H) (k : ℕ) {n : ℕ} (hn : n < k + 1) :
    momentPrefixAux A f dirFn q₀ k ⟨n, hn⟩ = momentIterAux A f dirFn q₀ n := by
  induction k with
  | zero => obtain rfl : n = 0 := Nat.lt_one_iff.mp hn; rfl
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · simp only [momentPrefixAux, hlt, ↓reduceDIte]; exact ih hlt
    · rfl
private lemma momentIterAux_succ (A : H →ᴬ[ℝ] F) (f : F) (dirFn : (ℕ → H) → ℕ → H → H)
    (q₀ : H) (k : ℕ) {s_k : H} (hs : let p := momentPrefixAux A f dirFn q₀ k
      (∀ j < k, extendPrefix p (j + 1) - extendPrefix p j =
        momentIterAux A f dirFn q₀ (j + 1) - momentIterAux A f dirFn q₀ j) →
      dirFn (fun j ↦ extendPrefix p (j + 1) - extendPrefix p j) k (momentIterAux A f dirFn q₀ k) =
        s_k) : momentIterAux A f dirFn q₀ (k + 1) = momentIterAux A f dirFn q₀ k +
      (2 * quadMisfit A f (momentIterAux A f dirFn q₀ k) / ‖s_k‖ ^ 2) • s_k := by
  have hs' := hs fun j hj ↦ by simp only [extendPrefix, Nat.succ_lt_succ hj, Nat.lt_succ_of_lt hj,
    ↓reduceDIte, momentPrefixAux_lt]
  unfold momentIterAux at hs' ⊢; simp only [momentPrefixAux, Nat.lt_irrefl, ↓reduceDIte, hs']
private lemma sum_range_eq_sum_Icc_sub {M : Type*} [AddCommMonoid M] (k : ℕ) (φ : ℕ → M) :
    ∑ j ∈ Finset.range k, φ j = ∑ i ∈ Finset.Icc 1 k, φ (k - i) :=
  (Finset.sum_bij (fun i _ ↦ k - i)
    (fun _ hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
    (fun j hj ↦ ⟨k - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
      by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ ↦ rfl)).symm
end PrefixHelper
section MultistepDefs
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] (A : H →ᴬ[ℝ] F) (f : F)
/-- Iterate sequence `q_k` of the `m`-moment minimal-error method starting at `q₀`. -/
noncomputable def mMomentIter (m : ℕ) (q₀ : H) (k : ℕ) : H :=
  momentIterAux A f (fun h k q_k ↦ -gradient (quadMisfit A f) q_k + ∑ i ∈ Finset.Icc 1 (min k m),
    (⟪gradient (quadMisfit A f) q_k, h (k - i)⟫_ℝ / ‖h (k - i)‖ ^ 2) • h (k - i)) q₀ k
/-- Step displacement `h_k = q_{k+1} - q_k` of the `m`-moment minimal-error method. -/
noncomputable def mMomentStepVec (m : ℕ) (q₀ : H) (k : ℕ) : H :=
  mMomentIter A f m q₀ (k + 1) - mMomentIter A f m q₀ k
/-- Definitional expansion of `mMomentStepVec`. -/
theorem mMomentStepVec_def (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentStepVec A f m q₀ k = mMomentIter A f m q₀ (k + 1) - mMomentIter A f m q₀ k := by rfl
/-- Orthogonalized search direction `s_k` of the `m`-moment minimal-error method. -/
noncomputable def mMomentDir (m : ℕ) (q₀ : H) (k : ℕ) : H :=
  -gradient (quadMisfit A f) (mMomentIter A f m q₀ k) + ∑ i ∈ Finset.Icc 1 (min k m),
    (⟪gradient (quadMisfit A f) (mMomentIter A f m q₀ k), mMomentStepVec A f m q₀ (k - i)⟫_ℝ /
      ‖mMomentStepVec A f m q₀ (k - i)‖ ^ 2) • mMomentStepVec A f m q₀ (k - i)
/-- Definitional expansion of `mMomentDir`. -/
theorem mMomentDir_def (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentDir A f m q₀ k = -gradient (quadMisfit A f) (mMomentIter A f m q₀ k) +
      ∑ i ∈ Finset.Icc 1 (min k m), (⟪gradient (quadMisfit A f) (mMomentIter A f m q₀ k),
        mMomentStepVec A f m q₀ (k - i)⟫_ℝ / ‖mMomentStepVec A f m q₀ (k - i)‖ ^ 2) •
        mMomentStepVec A f m q₀ (k - i) := by rfl
@[simp, grind =] theorem mMomentIter_zero (m : ℕ) (q₀ : H) : mMomentIter A f m q₀ 0 = q₀ := by rfl
/-- Explicit recurrence `q_{k+1} = q_k + (2 * J(q_k) / ‖s_k‖ ^ 2) • s_k` for `mMomentIter`. -/
theorem mMomentIter_succ (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentIter A f m q₀ (k + 1) = mMomentIter A f m q₀ k +
      (2 * quadMisfit A f (mMomentIter A f m q₀ k) / ‖mMomentDir A f m q₀ k‖ ^ 2) •
        mMomentDir A f m q₀ k := momentIterAux_succ A f _ q₀ k fun hstep ↦ by
  rw [mMomentDir_def]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; dsimp only; rw [hstep (k - i) (by omega)]; rfl
/-- Definitional expansion of `mMomentIter`. -/
theorem mMomentIter_def (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentIter A f m q₀ k =
      if k = 0 then q₀
      else mMomentIter A f m q₀ (k - 1) +
        (2 * quadMisfit A f (mMomentIter A f m q₀ (k - 1)) /
          ‖mMomentDir A f m q₀ (k - 1)‖ ^ 2) • mMomentDir A f m q₀ (k - 1) := by
  rcases k with _ | k
  · rfl
  · simp [mMomentIter_succ]
/-- At `m = 0`, `mMomentIter` reduces to `zeroMomentIter`. -/
theorem mMomentIter_zero_param (q₀ : H) (k : ℕ) :
    mMomentIter A f 0 q₀ k = zeroMomentIter A f q₀ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [mMomentIter_succ, zeroMomentIter_succ, zeroMomentStep_apply, ih,
      show mMomentDir A f 0 q₀ k = -gradient (quadMisfit A f) (zeroMomentIter A f q₀ k) by
        simp [mMomentDir_def, ih], norm_neg, smul_neg, sub_eq_add_neg]
/-- Iterate sequence `q_k` of the `∞`-moment minimal-error method starting at `q₀`. -/
noncomputable def infMomentIter (q₀ : H) (k : ℕ) : H :=
  momentIterAux A f (fun h k q_k ↦ -gradient (quadMisfit A f) q_k +
    ∑ j ∈ Finset.range k, (⟪gradient (quadMisfit A f) q_k, h j⟫_ℝ / ‖h j‖ ^ 2) • h j) q₀ k
/-- Step displacement `h_k = q_{k+1} - q_k` of the `∞`-moment minimal-error method. -/
noncomputable def infMomentStepVec (q₀ : H) (k : ℕ) : H :=
  infMomentIter A f q₀ (k + 1) - infMomentIter A f q₀ k
/-- Definitional expansion of `infMomentStepVec`. -/
theorem infMomentStepVec_def (q₀ : H) (k : ℕ) :
    infMomentStepVec A f q₀ k = infMomentIter A f q₀ (k + 1) - infMomentIter A f q₀ k := by rfl
/-- Orthogonalized search direction `s_k` of the `∞`-moment minimal-error method. -/
noncomputable def infMomentDir (q₀ : H) (k : ℕ) : H :=
  -gradient (quadMisfit A f) (infMomentIter A f q₀ k) + ∑ j ∈ Finset.range k,
    (⟪gradient (quadMisfit A f) (infMomentIter A f q₀ k), infMomentStepVec A f q₀ j⟫_ℝ /
      ‖infMomentStepVec A f q₀ j‖ ^ 2) • infMomentStepVec A f q₀ j
/-- Definitional expansion of `infMomentDir`. -/
theorem infMomentDir_def (q₀ : H) (k : ℕ) :
    infMomentDir A f q₀ k = -gradient (quadMisfit A f) (infMomentIter A f q₀ k) +
      ∑ j ∈ Finset.range k, (⟪gradient (quadMisfit A f) (infMomentIter A f q₀ k),
        infMomentStepVec A f q₀ j⟫_ℝ / ‖infMomentStepVec A f q₀ j‖ ^ 2) •
        infMomentStepVec A f q₀ j := by rfl
@[simp, grind =] theorem infMomentIter_zero (q₀ : H) : infMomentIter A f q₀ 0 = q₀ := by rfl
/-- Explicit recurrence `q_{k+1} = q_k + (2 * J(q_k) / ‖s_k‖ ^ 2) • s_k` for `infMomentIter`. -/
theorem infMomentIter_succ (q₀ : H) (k : ℕ) :
    infMomentIter A f q₀ (k + 1) = infMomentIter A f q₀ k +
      (2 * quadMisfit A f (infMomentIter A f q₀ k) / ‖infMomentDir A f q₀ k‖ ^ 2) •
        infMomentDir A f q₀ k := momentIterAux_succ A f _ q₀ k fun hstep ↦ by
  rw [infMomentDir_def]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp only; rw [hstep j (Finset.mem_range.mp hj)]; rfl
/-- Definitional expansion of `infMomentIter`. -/
theorem infMomentIter_def (q₀ : H) (k : ℕ) :
    infMomentIter A f q₀ k =
      if k = 0 then q₀
      else infMomentIter A f q₀ (k - 1) +
        (2 * quadMisfit A f (infMomentIter A f q₀ (k - 1)) /
          ‖infMomentDir A f q₀ (k - 1)‖ ^ 2) • infMomentDir A f q₀ (k - 1) := by
  rcases k with _ | k
  · rfl
  · simp [infMomentIter_succ]
/-- Angle `φ_k ∈ [0, π / 2]` between `-∇J(q_k)` and its projection onto the span of the
preceding `min k m` step vectors for the `m`-moment minimal-error method. -/
noncomputable def mMomentAngle (m : ℕ) (q₀ : H) (k : ℕ) : ℝ := by
  classical exact if gradient (quadMisfit A f) (mMomentIter A f m q₀ k) = 0 then Real.pi / 2 else
    Real.arcsin (‖mMomentDir A f m q₀ k‖ / ‖gradient (quadMisfit A f) (mMomentIter A f m q₀ k)‖)
/-- Definitional expansion of `mMomentAngle`. -/
theorem mMomentAngle_def (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentAngle A f m q₀ k =
      let _ := Classical.propDecidable
      if gradient (quadMisfit A f) (mMomentIter A f m q₀ k) = 0 then Real.pi / 2 else
        Real.arcsin (‖mMomentDir A f m q₀ k‖ /
          ‖gradient (quadMisfit A f) (mMomentIter A f m q₀ k)‖) := by rfl
/-- Angle `φ_k ∈ [0, π / 2]` between `-∇J(q_k)` and its projection onto the span of all preceding
step vectors for the `∞`-moment minimal-error method. -/
noncomputable def infMomentAngle (q₀ : H) (k : ℕ) : ℝ := by
  classical exact if gradient (quadMisfit A f) (infMomentIter A f q₀ k) = 0 then Real.pi / 2 else
    Real.arcsin (‖infMomentDir A f q₀ k‖ / ‖gradient (quadMisfit A f) (infMomentIter A f q₀ k)‖)
/-- Definitional expansion of `infMomentAngle`. -/
theorem infMomentAngle_def (q₀ : H) (k : ℕ) :
    infMomentAngle A f q₀ k =
      let _ := Classical.propDecidable
      if gradient (quadMisfit A f) (infMomentIter A f q₀ k) = 0 then Real.pi / 2 else
        Real.arcsin (‖infMomentDir A f q₀ k‖ /
          ‖gradient (quadMisfit A f) (infMomentIter A f q₀ k)‖) := by rfl
/-- Search subspace `span ({-∇J(q_k)} ∪ {h_{k - i} | 1 ≤ i ≤ min k m})` of the `m`-moment
minimal-error method. -/
noncomputable def mMomentSearchSubspace (m : ℕ) (q₀ : H) (k : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (insert (-gradient (quadMisfit A f) (mMomentIter A f m q₀ k))
    ((fun i ↦ mMomentStepVec A f m q₀ (k - i)) '' Set.Icc 1 (min k m)))
/-- Definitional expansion of `mMomentSearchSubspace`. -/
theorem mMomentSearchSubspace_def (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentSearchSubspace A f m q₀ k = Submodule.span ℝ
      (insert (-gradient (quadMisfit A f) (mMomentIter A f m q₀ k))
        ((fun i ↦ mMomentStepVec A f m q₀ (k - i)) '' Set.Icc 1 (min k m))) := by rfl
/-- Search subspace `span ({-∇J(q_k)} ∪ {h_j | j < k})` of the `∞`-moment minimal-error method. -/
noncomputable def infMomentSearchSubspace (q₀ : H) (k : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (insert (-gradient (quadMisfit A f) (infMomentIter A f q₀ k))
    ((fun j ↦ infMomentStepVec A f q₀ j) '' Set.Iio k))
/-- Definitional expansion of `infMomentSearchSubspace`. -/
theorem infMomentSearchSubspace_def (q₀ : H) (k : ℕ) :
    infMomentSearchSubspace A f q₀ k = Submodule.span ℝ
      (insert (-gradient (quadMisfit A f) (infMomentIter A f q₀ k))
        ((fun j ↦ infMomentStepVec A f q₀ j) '' Set.Iio k)) := by rfl
end MultistepDefs
section MultistepGeometry
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] {A : H →ᴬ[ℝ] F} {f : F}
private lemma mMomentStepVec_eq_smul_mMomentDir (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentStepVec A f m q₀ k = (2 * quadMisfit A f (mMomentIter A f m q₀ k) /
      ‖mMomentDir A f m q₀ k‖ ^ 2) • mMomentDir A f m q₀ k := by
  rw [mMomentStepVec_def, mMomentIter_succ, add_sub_cancel_left]
/-- For `k ≤ m + 1`, `mMomentIter A f m q₀ k` coincides with `infMomentIter A f q₀ k`. -/
theorem mMomentIter_eq_infMomentIter_of_le (m : ℕ) {q₀ : H} {k : ℕ} (hk : k ≤ m + 1) :
    mMomentIter A f m q₀ k = infMomentIter A f q₀ k := by
  refine Nat.strong_induction_on k (fun n ih hn ↦ ?_) hk; rcases n with _ | n; · simp
  have heq_dir : mMomentDir A f m q₀ n = infMomentDir A f q₀ n := by
    rw [mMomentDir_def, infMomentDir_def, Nat.min_eq_left (Nat.le_of_succ_le_succ hn),
      ih n (by omega) (by omega), sum_range_eq_sum_Icc_sub]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    rw [show mMomentStepVec A f m q₀ (n - i) = infMomentStepVec A f q₀ (n - i) by
      rw [mMomentStepVec_def, infMomentStepVec_def, ih (n - i + 1) (by omega) (by omega),
        ih (n - i) (by omega) (by omega)]]
  rw [mMomentIter_succ, infMomentIter_succ, ih n (by omega) (by omega), heq_dir]
private lemma mMomentStepVec_eq_infMomentStepVec_of_le (m : ℕ) {q₀ : H} {k : ℕ} (hk : k ≤ m) :
    mMomentStepVec A f m q₀ k = infMomentStepVec A f q₀ k := by
  rw [mMomentStepVec_def, infMomentStepVec_def, mMomentIter_eq_infMomentIter_of_le m
    (Nat.succ_le_succ hk), mMomentIter_eq_infMomentIter_of_le m (hk.trans (Nat.le_succ m))]
/-- For `k ≤ m`, `mMomentDir A f m q₀ k` coincides with `infMomentDir A f q₀ k`. -/
theorem mMomentDir_eq_infMomentDir_of_le (m : ℕ) {q₀ : H} {k : ℕ} (hk : k ≤ m) :
    mMomentDir A f m q₀ k = infMomentDir A f q₀ k := by
  rw [mMomentDir_def, infMomentDir_def, Nat.min_eq_left hk,
    mMomentIter_eq_infMomentIter_of_le m (hk.trans (Nat.le_succ m)), sum_range_eq_sum_Icc_sub]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
  rw [mMomentStepVec_eq_infMomentStepVec_of_le m (by omega)]
private lemma infMomentStepVec_eq_mMomentStepVec_sub {q₀ : H} {k j : ℕ} (hj : j < k) :
    infMomentStepVec A f q₀ j = mMomentStepVec A f k q₀ (k - (k - j)) := by
  rw [show k - (k - j) = j by omega, mMomentStepVec_eq_infMomentStepVec_of_le k hj.le]
private lemma inner_mMomentDir_and_stepVec_aux (m : ℕ) (q₀ : H) (k : ℕ) :
    ∀ i : ℕ, 1 ≤ i → i ≤ min k m →
      ⟪mMomentDir A f m q₀ k, mMomentStepVec A f m q₀ (k - i)⟫_ℝ = 0 ∧
        ⟪mMomentStepVec A f m q₀ k, mMomentStepVec A f m q₀ (k - i)⟫_ℝ = 0 := by
  refine Nat.strong_induction_on k fun k ih i hi1 hikm ↦ ?_
  let h := mMomentStepVec A f m q₀; set g := gradient (quadMisfit A f) (mMomentIter A f m q₀ k)
  have symm : ∀ a b, 1 ≤ a → a ≤ min k m → 1 ≤ b → b ≤ min k m → a < b →
      ⟪h (k - a), h (k - b)⟫_ℝ = 0 := fun a b _ _ _ _ hab ↦ by
    have h0 := (ih (k - a) (by omega) (b - a) (by omega) (by omega)).2
    rwa [show k - a - (b - a) = k - b by omega] at h0
  have hdir_orth : ⟪mMomentDir A f m q₀ k, h (k - i)⟫_ℝ = 0 := by
    rcases eq_or_ne (h (k - i)) 0 with h0 | hne; · rw [h0, inner_zero_right]
    rw [mMomentDir_def, inner_add_left, inner_neg_left, sum_inner]
    have hsum : ∑ r ∈ Finset.Icc 1 (min k m),
        ⟪(⟪g, h (k - r)⟫_ℝ / ‖h (k - r)‖ ^ 2) • h (k - r), h (k - i)⟫_ℝ = ⟪g, h (k - i)⟫_ℝ := by
      rw [Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))]
      · intro r hr hri; obtain ⟨hr1, hrkm⟩ := Finset.mem_Icc.mp hr; rw [real_inner_smul_left]
        rcases lt_or_gt_of_ne hri with hlt | hgt
        · rw [symm r i hr1 hrkm hi1 hikm hlt, mul_zero]
        · rw [real_inner_comm (h (k - i)) (h (k - r)), symm i r hi1 hikm hr1 hrkm hgt, mul_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨hi1, hikm⟩))
    rw [show gradient (quadMisfit A f) (mMomentIter A f m q₀ k) = g from rfl,
      show mMomentStepVec A f m q₀ = h from rfl, hsum, neg_add_cancel]
  exact ⟨hdir_orth, by rw [mMomentStepVec_eq_smul_mMomentDir, real_inner_smul_left, hdir_orth,
    mul_zero]⟩
/-- Orthogonality of `mMomentDir A f m q₀ k` to the `min k m` preceding step vectors. -/
theorem inner_mMomentDir_stepVec_eq_zero {m k i : ℕ} {q₀ : H} (hi1 : 1 ≤ i) (hikm : i ≤ min k m) :
    ⟪mMomentDir A f m q₀ k, mMomentStepVec A f m q₀ (k - i)⟫_ℝ = 0 :=
  (inner_mMomentDir_and_stepVec_aux m q₀ k i hi1 hikm).1
/-- Orthogonality `⟪h_k, h_{k - i}⟫_ℝ = 0` for each step `h_k` of the `m`-moment minimal-error
method and preceding `min k m` step vectors `h_{k - i}` (`1 ≤ i ≤ min k m`). -/
theorem inner_mMomentStepVec_eq_zero {m k i : ℕ} {q₀ : H} (hi1 : 1 ≤ i) (hikm : i ≤ min k m) :
    ⟪mMomentStepVec A f m q₀ k, mMomentStepVec A f m q₀ (k - i)⟫_ℝ = 0 :=
  (inner_mMomentDir_and_stepVec_aux m q₀ k i hi1 hikm).2
private lemma inner_mMomentStepVec_window_eq_zero {m k i j : ℕ} {q₀ : H}
    (hi : i ∈ Finset.Icc 1 (min k m)) (hj : j ∈ Finset.Icc 1 (min k m)) (hij : i ≠ j) :
    ⟪mMomentStepVec A f m q₀ (k - i), mMomentStepVec A f m q₀ (k - j)⟫_ℝ = 0 := by
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · simpa [show k - i - (j - i) = k - j by omega] using inner_mMomentStepVec_eq_zero (A := A)
      (f := f) (m := m) (q₀ := q₀) (k := k - i) (i := j - i) (by omega) (by omega)
  · rw [real_inner_comm]; simpa [show k - j - (i - j) = k - i by omega] using
      inner_mMomentStepVec_eq_zero (A := A) (f := f) (m := m) (q₀ := q₀) (k := k - j) (i := i - j)
        (by omega) (by omega)
/-- Orthogonality of `infMomentDir A f q₀ k` to all preceding step vectors `h_j` (`j < k`). -/
theorem inner_infMomentDir_stepVec_eq_zero {k j : ℕ} {q₀ : H} (hj : j < k) :
    ⟪infMomentDir A f q₀ k, infMomentStepVec A f q₀ j⟫_ℝ = 0 := by
  rw [← mMomentDir_eq_infMomentDir_of_le k le_rfl, infMomentStepVec_eq_mMomentStepVec_sub hj]
  exact inner_mMomentDir_stepVec_eq_zero (by omega) (by omega)
/-- Orthogonality `⟪h_k, h_j⟫_ℝ = 0` of step `h_k` to all preceding step vectors `h_j` (`j < k`)
for the `∞`-moment minimal-error method. -/
theorem inner_infMomentStepVec_eq_zero {k j : ℕ} {q₀ : H} (hj : j < k) :
    ⟪infMomentStepVec A f q₀ k, infMomentStepVec A f q₀ j⟫_ℝ = 0 := by
  rw [← mMomentStepVec_eq_infMomentStepVec_of_le k le_rfl,
    infMomentStepVec_eq_mMomentStepVec_sub hj]; exact inner_mMomentStepVec_eq_zero
      (by omega) (by omega)
/-- Schur complement / Pythagorean norm identity for `mMomentDir A f m q₀ k`. -/
theorem norm_mMomentDir_sq_eq (m : ℕ) (q₀ : H) (k : ℕ) :
    ‖mMomentDir A f m q₀ k‖ ^ 2 = ‖gradient (quadMisfit A f) (mMomentIter A f m q₀ k)‖ ^ 2 -
      ∑ i ∈ Finset.Icc 1 (min k m), ⟪gradient (quadMisfit A f) (mMomentIter A f m q₀ k),
        mMomentStepVec A f m q₀ (k - i)⟫_ℝ ^ 2 / ‖mMomentStepVec A f m q₀ (k - i)‖ ^ 2 := by
  let h := mMomentStepVec A f m q₀; set g := gradient (quadMisfit A f) (mMomentIter A f m q₀ k)
  set s := mMomentDir A f m q₀ k; set I := Finset.Icc 1 (min k m)
  let u : ℕ → H := fun i ↦ (⟪g, h (k - i)⟫_ℝ / ‖h (k - i)‖ ^ 2) • h (k - i)
  have hpyth : ‖g‖ ^ 2 = ‖s‖ ^ 2 + ‖∑ i ∈ I, u i‖ ^ 2 := by
    have hsq := congrArg (‖·‖ ^ 2) (eq_sub_of_add_eq (mMomentDir_def A f m q₀ k).symm)
    rwa [norm_neg, norm_sub_sq_real, inner_sum, Finset.sum_eq_zero fun i hi ↦ by
      obtain ⟨hi1, hikm⟩ := Finset.mem_Icc.mp hi
      rw [real_inner_smul_right, inner_mMomentDir_stepVec_eq_zero hi1 hikm, mul_zero],
      mul_zero, sub_zero] at hsq
  have hu_sq : ‖∑ i ∈ I, u i‖ ^ 2 = ∑ i ∈ I, ⟪g, h (k - i)⟫_ℝ ^ 2 / ‖h (k - i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · dsimp only [u]; rcases eq_or_ne (h (k - i)) 0 with h0 | hne; · simp [h0]
      have hhn : ‖h (k - i)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    · intro j hj hji; dsimp only [u]; rw [real_inner_smul_left, real_inner_smul_right,
        inner_mMomentStepVec_window_eq_zero hi hj hji.symm, mul_zero, mul_zero]
    · exact fun hnot ↦ False.elim (hnot hi)
  linarith
/-- Schur complement / Pythagorean norm identity for `infMomentDir A f q₀ k`. -/
theorem norm_infMomentDir_sq_eq (q₀ : H) (k : ℕ) :
    ‖infMomentDir A f q₀ k‖ ^ 2 = ‖gradient (quadMisfit A f) (infMomentIter A f q₀ k)‖ ^ 2 -
      ∑ j ∈ Finset.range k, ⟪gradient (quadMisfit A f) (infMomentIter A f q₀ k),
        infMomentStepVec A f q₀ j⟫_ℝ ^ 2 / ‖infMomentStepVec A f q₀ j‖ ^ 2 := by
  rw [← mMomentDir_eq_infMomentDir_of_le k le_rfl,
    ← mMomentIter_eq_infMomentIter_of_le k (Nat.le_succ k), norm_mMomentDir_sq_eq, Nat.min_self,
    sum_range_eq_sum_Icc_sub]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; rw [mMomentStepVec_eq_infMomentStepVec_of_le k (by omega)]
private lemma mMomentAngle_eq_infMomentAngle_of_le (m : ℕ) {q₀ : H} {k : ℕ} (hk : k ≤ m) :
    mMomentAngle A f m q₀ k = infMomentAngle A f q₀ k := by
  rw [mMomentAngle_def, infMomentAngle_def, mMomentIter_eq_infMomentIter_of_le m
    (hk.trans (Nat.le_succ m)), mMomentDir_eq_infMomentDir_of_le m hk]
/-- Exact trigonometric identity `‖∇J(q_k)‖ * sin (mMomentAngle A f m q₀ k) = ‖s_k‖`. -/
theorem norm_gradient_mul_sin_mMomentAngle (m : ℕ) (q₀ : H) (k : ℕ) :
    ‖gradient (quadMisfit A f) (mMomentIter A f m q₀ k)‖ * Real.sin (mMomentAngle A f m q₀ k) =
      ‖mMomentDir A f m q₀ k‖ := by
  have hle : ‖mMomentDir A f m q₀ k‖ ≤ ‖gradient (quadMisfit A f) (mMomentIter A f m q₀ k)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((norm_mMomentDir_sq_eq m q₀ k).trans_le
      (sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))))
  rcases eq_or_ne (gradient (quadMisfit A f) (mMomentIter A f m q₀ k)) 0 with hg0 | hg
  · rw [hg0, norm_zero, zero_mul, le_antisymm (hle.trans_eq (by simp [hg0])) (norm_nonneg _)]
  · have hgp : 0 < ‖gradient (quadMisfit A f) (mMomentIter A f m q₀ k)‖ := norm_pos_iff.mpr hg
    rw [mMomentAngle_def]; classical simp only [hg, ↓reduceIte]
    rw [Real.sin_arcsin (by linarith [div_nonneg (norm_nonneg (mMomentDir A f m q₀ k)) hgp.le])
      ((div_le_one hgp).mpr hle), mul_div_cancel₀ _ hgp.ne']
/-- Squared Schur-element identity `‖∇J(q_k)‖ ^ 2 * sin² (mMomentAngle A f m q₀ k) = ‖s_k‖ ^ 2`. -/
theorem norm_gradient_mul_sin_mMomentAngle_sq (m : ℕ) (q₀ : H) (k : ℕ) :
    ‖gradient (quadMisfit A f) (mMomentIter A f m q₀ k)‖ ^ 2 *
      Real.sin (mMomentAngle A f m q₀ k) ^ 2 = ‖mMomentDir A f m q₀ k‖ ^ 2 := by
  rw [← mul_pow, norm_gradient_mul_sin_mMomentAngle]
/-- Upper bound `sin (mMomentAngle A f m q₀ k) ≤ 1`. -/
theorem sin_mMomentAngle_le_one (m : ℕ) (q₀ : H) (k : ℕ) :
    Real.sin (mMomentAngle A f m q₀ k) ≤ 1 := Real.sin_le_one _
/-- Exact relation `‖∇J(q_k)‖ * sin φ_k = ‖s_k‖` for `infMomentAngle`. -/
theorem norm_gradient_mul_sin_infMomentAngle (q₀ : H) (k : ℕ) :
    ‖gradient (quadMisfit A f) (infMomentIter A f q₀ k)‖ * Real.sin (infMomentAngle A f q₀ k) =
      ‖infMomentDir A f q₀ k‖ := by
  rw [← mMomentIter_eq_infMomentIter_of_le k (Nat.le_succ k),
    ← mMomentAngle_eq_infMomentAngle_of_le k le_rfl, ← mMomentDir_eq_infMomentDir_of_le k le_rfl]
  exact norm_gradient_mul_sin_mMomentAngle k q₀ k
/-- Squared Schur-element identity `‖∇J(q_k)‖ ^ 2 * sin² φ_k = ‖s_k‖ ^ 2` for `infMomentAngle`. -/
theorem norm_gradient_mul_sin_infMomentAngle_sq (q₀ : H) (k : ℕ) :
    ‖gradient (quadMisfit A f) (infMomentIter A f q₀ k)‖ ^ 2 *
      Real.sin (infMomentAngle A f q₀ k) ^ 2 = ‖infMomentDir A f q₀ k‖ ^ 2 := by
  rw [← mul_pow, norm_gradient_mul_sin_infMomentAngle]
/-- Upper bound `sin (infMomentAngle A f q₀ k) ≤ 1`. -/
theorem sin_infMomentAngle_le_one (q₀ : H) (k : ℕ) :
    Real.sin (infMomentAngle A f q₀ k) ≤ 1 := Real.sin_le_one _
private lemma image_mMomentStepVec_eq_infMomentStepVec_of_le (m : ℕ) {q₀ : H} {k : ℕ}
    (hk : k ≤ m) : (fun i ↦ mMomentStepVec A f m q₀ (k - i)) '' Set.Icc 1 (min k m) =
      (fun j ↦ infMomentStepVec A f q₀ j) '' Set.Iio k := by
  rw [Nat.min_eq_left hk]; ext v; refine ⟨?_, ?_⟩
  · rintro ⟨i, ⟨_, _⟩, rfl⟩; exact ⟨k - i, Set.mem_Iio.mpr (by omega),
      (mMomentStepVec_eq_infMomentStepVec_of_le m (by omega)).symm⟩
  · rintro ⟨j, hj, rfl⟩; have hjk : j < k := Set.mem_Iio.mp hj
    refine ⟨k - j, ⟨by omega, by omega⟩, ?_⟩; dsimp only; rw [show k - (k - j) = j by omega]
    exact mMomentStepVec_eq_infMomentStepVec_of_le m (by omega)
private lemma mMomentSearchSubspace_eq_infMomentSearchSubspace_of_le (m : ℕ) {q₀ : H} {k : ℕ}
    (hk : k ≤ m) : mMomentSearchSubspace A f m q₀ k = infMomentSearchSubspace A f q₀ k := by
  rw [mMomentSearchSubspace_def, infMomentSearchSubspace_def, mMomentIter_eq_infMomentIter_of_le m
    (hk.trans (Nat.le_succ m)), image_mMomentStepVec_eq_infMomentStepVec_of_le m hk]
/-- Membership `mMomentStepVec A f m q₀ k ∈ mMomentSearchSubspace A f m q₀ k`. -/
theorem mMomentStepVec_mem_mMomentSearchSubspace (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentStepVec A f m q₀ k ∈ mMomentSearchSubspace A f m q₀ k := by
  rw [mMomentStepVec_eq_smul_mMomentDir, mMomentDir_def, mMomentSearchSubspace]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, Finset.mem_Icc.mp hi, rfl⟩))))
/-- Membership `infMomentStepVec A f q₀ k ∈ infMomentSearchSubspace A f q₀ k`. -/
theorem infMomentStepVec_mem_infMomentSearchSubspace (q₀ : H) (k : ℕ) :
    infMomentStepVec A f q₀ k ∈ infMomentSearchSubspace A f q₀ k := by
  rw [← mMomentStepVec_eq_infMomentStepVec_of_le k le_rfl,
    ← mMomentSearchSubspace_eq_infMomentSearchSubspace_of_le k le_rfl]
  exact mMomentStepVec_mem_mMomentSearchSubspace k q₀ k
private lemma mMomentIter_sub_eq_sum_Ico {m k i : ℕ} {q₀ : H} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    mMomentIter A f m q₀ k - mMomentIter A f m q₀ (k - i + 1) =
      ∑ j ∈ Finset.Ico 1 i, mMomentStepVec A f m q₀ (k - j) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases eq_or_lt_of_le hi1 with _ | _
    · obtain rfl : i = 0 := by omega
      rw [show k - (0 + 1) + 1 = k by omega]; simp
    · rw [Finset.sum_Ico_succ_top (by omega), ← ih (by omega) (by omega), mMomentStepVec_def,
        show k - (i + 1) + 1 = k - i by omega]; abel
end MultistepGeometry

/-! ### 3. Error Orthogonality, Non-Degeneracy, Recurrent Formula, and Variational Optimality -/
section SubspaceHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {q_star q₀ q₁ : H}
  {S : Submodule ℝ H}
private lemma subspace_pyth_eq {v : H} (hstep : q₁ - q₀ ∈ S)
    (horth : ∀ w ∈ S, ⟪q₁ - q_star, w⟫_ℝ = 0) (hv : v ∈ S) :
    ‖q₁ - q_star‖ ^ 2 + ‖q₀ + v - q₁‖ ^ 2 = ‖q₀ + v - q_star‖ ^ 2 := by
  rw [show q₀ + v - q_star = (q₁ - q_star) + (q₀ + v - q₁) by abel, norm_add_sq_real,
    horth _ ((show q₀ + v - q₁ = v - (q₁ - q₀) by abel) ▸ Submodule.sub_mem S hv hstep), mul_zero,
    add_zero]
private lemma subspace_isLeast (hstep : q₁ - q₀ ∈ S) (horth : ∀ w ∈ S, ⟪q₁ - q_star, w⟫_ℝ = 0) :
    IsLeast ((fun q : H ↦ ‖q - q_star‖ ^ 2) '' (q₀ +ᵥ (S : Set H))) (‖q₁ - q_star‖ ^ 2) := by
  refine ⟨⟨q₁, ⟨q₁ - q₀, hstep, by dsimp only; rw [vadd_eq_add, add_sub_cancel]⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; dsimp only; rw [vadd_eq_add,
    ← subspace_pyth_eq hstep horth hv]; exact le_add_of_nonneg_right (sq_nonneg _)
private lemma subspace_eq_iff {q : H} (hstep : q₁ - q₀ ∈ S)
    (horth : ∀ w ∈ S, ⟪q₁ - q_star, w⟫_ℝ = 0) (hq : q ∈ q₀ +ᵥ (S : Set H)) :
    ‖q - q_star‖ ^ 2 = ‖q₁ - q_star‖ ^ 2 ↔ q = q₁ := by
  obtain ⟨v, hv, rfl⟩ := hq; dsimp only; rw [vadd_eq_add, ← subspace_pyth_eq hstep horth hv,
    add_eq_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
end SubspaceHelpers
section MultistepOptimality
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {A : H →ᴬ[ℝ] F} {f : F}
omit [CompleteSpace F] in
private lemma mMomentIter_eq_of_apply_eq {m j n : ℕ} {q₀ : H}
    (hj : A (mMomentIter A f m q₀ j) = f) (hjn : j ≤ n) :
    mMomentIter A f m q₀ n = mMomentIter A f m q₀ j := by
  induction n with | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjn; rfl | succ n ih =>
    rcases eq_or_lt_of_le hjn with rfl | hlt; · rfl
    have hprev := ih (Nat.lt_succ_iff.mp hlt); rw [mMomentIter_succ,
      show quadMisfit A f (mMomentIter A f m q₀ n) = 0 from
        hprev ▸ (quadMisfit_eq_zero_iff A f _).mpr hj, mul_zero, zero_div, zero_smul, add_zero,
      hprev]
variable {q_star : H}
private lemma mMoment_minError_and_orth_aux (hq_star : A q_star = f) (m : ℕ) (q₀ : H) (k : ℕ) :
    let q := mMomentIter A f m q₀
    (∀ i, 1 ≤ i → i ≤ min k m → ⟪q k - q_star, mMomentStepVec A f m q₀ (k - i)⟫_ℝ = 0) ∧
      q (k + 1) = minErrorDirStep q_star (q k) (mMomentDir A f m q₀ k) := by
  refine Nat.strong_induction_on k fun k ih ↦ ?_
  let q := mMomentIter A f m q₀; let h := mMomentStepVec A f m q₀
  have horth : ∀ i, 1 ≤ i → i ≤ min k m → ⟪q k - q_star, h (k - i)⟫_ℝ = 0 := fun i hi1 hikm ↦ by
    have hbase : ⟪q (k - i + 1) - q_star, h (k - i)⟫_ℝ = 0 := by dsimp only [q, h]; rw [(ih (k - i)
      (by omega)).2, mMomentStepVec_eq_smul_mMomentDir, real_inner_smul_right,
      inner_minErrorDirStep_sub_right, mul_zero]
    have htel : ⟪q k - q (k - i + 1), h (k - i)⟫_ℝ = 0 := by
      dsimp only [q, h]; rw [mMomentIter_sub_eq_sum_Ico hi1 (by omega), sum_inner]
      refine Finset.sum_eq_zero fun j hj ↦ ?_; obtain ⟨hj1, _⟩ := Finset.mem_Ico.mp hj
      exact inner_mMomentStepVec_window_eq_zero (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
        (Finset.mem_Icc.mpr ⟨hi1, hikm⟩) (by omega)
    rw [show q k - q_star = (q k - q (k - i + 1)) + (q (k - i + 1) - q_star) by abel,
      inner_add_left, htel, hbase, add_zero]
  refine ⟨horth, ?_⟩; rw [mMomentIter_succ, minErrorDirStep_def, minErrorStepSize_def]
  congr 2; congr 1; rw [mMomentDir_def, inner_add_right, inner_neg_right, inner_sum,
    Finset.sum_eq_zero fun i hi ↦ by
      obtain ⟨h1, hm⟩ := Finset.mem_Icc.mp hi; rw [real_inner_smul_right, horth i h1 hm, mul_zero],
    add_zero, neg_neg, inner_sub_gradient_quadMisfit hq_star]
/-- Error-to-step orthogonality `⟪q_k - q_star, h_{k - i}⟫ = 0` (`1 ≤ i ≤ min k m`). -/
theorem inner_mMomentIter_sub_stepVec_eq_zero (hq_star : A q_star = f) {m k i : ℕ} {q₀ : H}
    (hi1 : 1 ≤ i) (hikm : i ≤ min k m) :
    ⟪mMomentIter A f m q₀ k - q_star, mMomentStepVec A f m q₀ (k - i)⟫_ℝ = 0 :=
  (mMoment_minError_and_orth_aux hq_star m q₀ k).1 i hi1 hikm
/-- Identification `mMomentIter A f m q₀ (k + 1) = minErrorDirStep` when `A q_star = f`. -/
theorem mMomentIter_succ_eq_minErrorDirStep (hq_star : A q_star = f) (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentIter A f m q₀ (k + 1) =
      minErrorDirStep q_star (mMomentIter A f m q₀ k) (mMomentDir A f m q₀ k) :=
  (mMoment_minError_and_orth_aux hq_star m q₀ k).2
/-- Error-to-step orthogonality `⟪q_k - q_star, h_j⟫ = 0` (`j < k`) along `infMomentIter`. -/
theorem inner_infMomentIter_sub_stepVec_eq_zero (hq_star : A q_star = f) {k j : ℕ} {q₀ : H}
    (hj : j < k) : ⟪infMomentIter A f q₀ k - q_star, infMomentStepVec A f q₀ j⟫_ℝ = 0 := by
  rw [← mMomentIter_eq_infMomentIter_of_le k (Nat.le_succ k),
    infMomentStepVec_eq_mMomentStepVec_sub hj]
  exact inner_mMomentIter_sub_stepVec_eq_zero hq_star (by omega) (by omega)
/-- Identification `infMomentIter A f q₀ (k + 1) = minErrorDirStep` when `A q_star = f`. -/
theorem infMomentIter_succ_eq_minErrorDirStep (hq_star : A q_star = f) (q₀ : H) (k : ℕ) :
    infMomentIter A f q₀ (k + 1) =
      minErrorDirStep q_star (infMomentIter A f q₀ k) (infMomentDir A f q₀ k) := by
  rw [← mMomentIter_eq_infMomentIter_of_le k le_rfl, ← mMomentIter_eq_infMomentIter_of_le k
    (Nat.le_succ k), ← mMomentDir_eq_infMomentDir_of_le k le_rfl]
  exact mMomentIter_succ_eq_minErrorDirStep hq_star k q₀ k
/-- Non-membership of `∇J(q_k)` in the span of preceding `m`-moment steps when `A q_k ≠ f`. -/
theorem gradient_notMem_span_mMomentStepVec (hq_star : A q_star = f) {m k : ℕ} {q₀ : H}
    (hne : A (mMomentIter A f m q₀ k) ≠ f) : gradient (quadMisfit A f) (mMomentIter A f m q₀ k) ∉
      Submodule.span ℝ ((fun i ↦ mMomentStepVec A f m q₀ (k - i)) '' Set.Icc 1 (min k m)) :=
  fun hmem ↦ hne ((quadMisfit_eq_zero_iff A f _).mp <| by
    let q := mMomentIter A f m q₀ k; have h0 : ⟪q - q_star, gradient (quadMisfit A f) q⟫_ℝ = 0 :=
      Submodule.span_induction (by rintro _ ⟨i, ⟨hi1, hikm⟩, rfl⟩
                                   exact inner_mMomentIter_sub_stepVec_eq_zero hq_star hi1 hikm)
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hmem
    linarith [inner_sub_gradient_quadMisfit hq_star q])
/-- Non-vanishing of `mMomentDir A f m q₀ k` whenever `A q_star = f` and `A q_k ≠ f`. -/
theorem mMomentDir_ne_zero (hq_star : A q_star = f) {m k : ℕ} {q₀ : H}
    (hne : A (mMomentIter A f m q₀ k) ≠ f) : mMomentDir A f m q₀ k ≠ 0 := fun hs0 ↦ by
  rw [mMomentDir_def, neg_add_eq_zero] at hs0
  exact gradient_notMem_span_mMomentStepVec hq_star hne (hs0 ▸ Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Icc.mp hi, rfl⟩))
/-- Non-vanishing of `mMomentStepVec A f m q₀ k` whenever `A q_star = f` and `A q_k ≠ f`. -/
theorem mMomentStepVec_ne_zero (hq_star : A q_star = f) {m k : ℕ} {q₀ : H}
    (hne : A (mMomentIter A f m q₀ k) ≠ f) : mMomentStepVec A f m q₀ k ≠ 0 := by
  have hs := mMomentDir_ne_zero hq_star hne; rw [mMomentStepVec_eq_smul_mMomentDir]
  exact smul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero
    ((quadMisfit_pos_iff A f _).mpr hne).ne') (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs))) hs
/-- Non-membership of `∇J(q_k)` in the span of preceding `∞`-moment steps when `A q_k ≠ f`. -/
theorem gradient_notMem_span_infMomentStepVec (hq_star : A q_star = f) {q₀ : H} {k : ℕ}
    (hne : A (infMomentIter A f q₀ k) ≠ f) : gradient (quadMisfit A f) (infMomentIter A f q₀ k) ∉
      Submodule.span ℝ ((fun j ↦ infMomentStepVec A f q₀ j) '' Set.Iio k) := by
  rw [← mMomentIter_eq_infMomentIter_of_le k (Nat.le_succ k)] at hne ⊢
  rw [← image_mMomentStepVec_eq_infMomentStepVec_of_le k le_rfl]
  exact gradient_notMem_span_mMomentStepVec hq_star hne
/-- Non-vanishing of `infMomentDir A f q₀ k` whenever `A q_star = f` and `A q_k ≠ f`. -/
theorem infMomentDir_ne_zero (hq_star : A q_star = f) {q₀ : H} {k : ℕ}
    (hne : A (infMomentIter A f q₀ k) ≠ f) : infMomentDir A f q₀ k ≠ 0 := by
  rw [← mMomentIter_eq_infMomentIter_of_le k (Nat.le_succ k)] at hne
  rw [← mMomentDir_eq_infMomentDir_of_le k le_rfl]; exact mMomentDir_ne_zero hq_star hne
/-- Non-vanishing of `infMomentStepVec A f q₀ k` whenever `A q_star = f` and `A q_k ≠ f`. -/
theorem infMomentStepVec_ne_zero (hq_star : A q_star = f) {q₀ : H} {k : ℕ}
    (hne : A (infMomentIter A f q₀ k) ≠ f) : infMomentStepVec A f q₀ k ≠ 0 := by
  rw [← mMomentIter_eq_infMomentIter_of_le k (Nat.le_succ k)] at hne
  rw [← mMomentStepVec_eq_infMomentStepVec_of_le k le_rfl]; exact mMomentStepVec_ne_zero hq_star hne
/-- Strict positivity `0 < sin (mMomentAngle A f m q₀ k)` whenever `A q_star = f`. -/
theorem sin_mMomentAngle_pos (hq_star : A q_star = f) (m : ℕ) (q₀ : H) (k : ℕ) :
    0 < Real.sin (mMomentAngle A f m q₀ k) := by
  rcases eq_or_ne (gradient (quadMisfit A f) (mMomentIter A f m q₀ k)) 0 with hg0 | hg
  · rw [mMomentAngle_def]; classical simp only [hg0, ↓reduceIte, Real.sin_pi_div_two, zero_lt_one]
  · exact pos_of_mul_pos_right ((norm_gradient_mul_sin_mMomentAngle (A := A) (f := f) m q₀ k).symm ▸
      norm_pos_iff.mpr (mMomentDir_ne_zero hq_star
        (mt (gradient_quadMisfit_eq_zero_iff_of_eq hq_star _).mpr hg))) (norm_nonneg _)
/-- Strict positivity `0 < sin (infMomentAngle A f q₀ k)` whenever `A q_star = f`. -/
theorem sin_infMomentAngle_pos (hq_star : A q_star = f) (q₀ : H) (k : ℕ) :
    0 < Real.sin (infMomentAngle A f q₀ k) := by
  rw [← mMomentAngle_eq_infMomentAngle_of_le k le_rfl]; exact sin_mMomentAngle_pos hq_star k q₀ k
/-- Recurrent orthogonalization formula for `mMomentDir A f m q₀ k` in terms of preceding
search directions `mMomentDir A f m q₀ (k - i)` whenever `A q_star = f`. -/
theorem mMomentDir_eq_recurrent (hq_star : A q_star = f) (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentDir A f m q₀ k = -gradient (quadMisfit A f) (mMomentIter A f m q₀ k) +
      ∑ i ∈ Finset.Icc 1 (min k m), (⟪gradient (quadMisfit A f) (mMomentIter A f m q₀ k),
        mMomentDir A f m q₀ (k - i)⟫_ℝ / ‖mMomentDir A f m q₀ (k - i)‖ ^ 2) •
        mMomentDir A f m q₀ (k - i) := by
  rcases eq_or_ne (A (mMomentIter A f m q₀ k)) f with hAq | hne
  · simp [mMomentDir_def, (gradient_quadMisfit_eq_zero_iff_of_eq hq_star _).mpr hAq]
  · rw [mMomentDir_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnej : A (mMomentIter A f m q₀ (k - i)) ≠ f := fun hAqj ↦
      hne ((mMomentIter_eq_of_apply_eq hAqj (Nat.sub_le k i)).symm ▸ hAqj)
    set s := mMomentDir A f m q₀ (k - i)
    have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr (mMomentDir_ne_zero hq_star hnej)
    set c := 2 * quadMisfit A f (mMomentIter A f m q₀ (k - i)) / ‖s‖ ^ 2
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero
      ((quadMisfit_pos_iff A f _).mpr hnej).ne') (pow_ne_zero 2 hsn)
    rw [show mMomentStepVec A f m q₀ (k - i) = c • s from
      mMomentStepVec_eq_smul_mMomentDir m q₀ (k - i), real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]; congr 1; field_simp
/-- Recurrent orthogonalization formula for `infMomentDir A f q₀ k` in terms of preceding search
directions `infMomentDir A f q₀ j` (`j < k`) whenever `A q_star = f`. -/
theorem infMomentDir_eq_recurrent (hq_star : A q_star = f) (q₀ : H) (k : ℕ) :
    infMomentDir A f q₀ k = -gradient (quadMisfit A f) (infMomentIter A f q₀ k) +
      ∑ j ∈ Finset.range k, (⟪gradient (quadMisfit A f) (infMomentIter A f q₀ k),
        infMomentDir A f q₀ j⟫_ℝ / ‖infMomentDir A f q₀ j‖ ^ 2) • infMomentDir A f q₀ j := by
  rw [← mMomentDir_eq_infMomentDir_of_le k le_rfl,
    ← mMomentIter_eq_infMomentIter_of_le k (Nat.le_succ k), mMomentDir_eq_recurrent hq_star k q₀ k,
    Nat.min_self, sum_range_eq_sum_Icc_sub]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; rw [mMomentDir_eq_infMomentDir_of_le k (by omega)]
/-- Orthogonality of `q_{k+1} - q_star` to `mMomentSearchSubspace` when `A q_star = f`. -/
theorem inner_mMomentIter_succ_sub_eq_zero_of_mem (hq_star : A q_star = f) {m k : ℕ} {q₀ v : H}
    (hv : v ∈ mMomentSearchSubspace A f m q₀ k) :
    ⟪mMomentIter A f m q₀ (k + 1) - q_star, v⟫_ℝ = 0 := by
  have horth_s : ⟪mMomentIter A f m q₀ (k + 1) - q_star, mMomentDir A f m q₀ k⟫_ℝ = 0 := by
    rw [mMomentIter_succ_eq_minErrorDirStep hq_star, inner_minErrorDirStep_sub_right]
  have horth_h : ∀ i, 1 ≤ i → i ≤ min k m →
      ⟪mMomentIter A f m q₀ (k + 1) - q_star, mMomentStepVec A f m q₀ (k - i)⟫_ℝ = 0 :=
    fun _ h1 hm ↦ by rw [show mMomentIter A f m q₀ (k + 1) - q_star =
        (mMomentIter A f m q₀ k - q_star) + mMomentStepVec A f m q₀ k by
          rw [mMomentStepVec_def]; abel, inner_add_left,
      inner_mMomentIter_sub_stepVec_eq_zero hq_star h1 hm, inner_mMomentStepVec_eq_zero h1 hm,
      add_zero]
  rw [mMomentSearchSubspace_def] at hv; refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hv
  rintro _ (rfl | ⟨i, ⟨hi1, hikm⟩, rfl⟩)
  · rw [eq_sub_of_add_eq (mMomentDir_def A f m q₀ k).symm, inner_sub_right, horth_s, inner_sum,
      zero_sub, neg_eq_zero]; exact Finset.sum_eq_zero fun i hi ↦ by
      obtain ⟨h1, hm⟩ := Finset.mem_Icc.mp hi; rw [real_inner_smul_right, horth_h i h1 hm, mul_zero]
  · exact horth_h i hi1 hikm
/-- Orthogonality of `q_{k+1} - q_star` to `infMomentSearchSubspace` when `A q_star = f`. -/
theorem inner_infMomentIter_succ_sub_eq_zero_of_mem (hq_star : A q_star = f) {k : ℕ} {q₀ v : H}
    (hv : v ∈ infMomentSearchSubspace A f q₀ k) :
    ⟪infMomentIter A f q₀ (k + 1) - q_star, v⟫_ℝ = 0 := by
  rw [← mMomentIter_eq_infMomentIter_of_le k le_rfl]
  rw [← mMomentSearchSubspace_eq_infMomentSearchSubspace_of_le k le_rfl] at hv
  exact inner_mMomentIter_succ_sub_eq_zero_of_mem hq_star hv
/-- Exact Pythagorean optimality identity over `mMomentSearchSubspace A f m q₀ k`. -/
theorem norm_mMomentIter_succ_sub_sq_add_eq_of_mem (hq_star : A q_star = f) {m k : ℕ} {q₀ v : H}
    (hv : v ∈ mMomentSearchSubspace A f m q₀ k) : ‖mMomentIter A f m q₀ (k + 1) - q_star‖ ^ 2 +
      ‖mMomentIter A f m q₀ k + v - mMomentIter A f m q₀ (k + 1)‖ ^ 2 =
        ‖mMomentIter A f m q₀ k + v - q_star‖ ^ 2 :=
  subspace_pyth_eq (mMomentStepVec_mem_mMomentSearchSubspace m q₀ k)
    (fun _ ↦ inner_mMomentIter_succ_sub_eq_zero_of_mem hq_star) hv
/-- Subspace optimality inequality over `mMomentSearchSubspace A f m q₀ k`. -/
theorem norm_mMomentIter_succ_sub_sq_le_of_mem (hq_star : A q_star = f) {m k : ℕ} {q₀ v : H}
    (hv : v ∈ mMomentSearchSubspace A f m q₀ k) :
    ‖mMomentIter A f m q₀ (k + 1) - q_star‖ ^ 2 ≤ ‖mMomentIter A f m q₀ k + v - q_star‖ ^ 2 :=
  (norm_mMomentIter_succ_sub_sq_add_eq_of_mem hq_star hv) ▸ le_add_of_nonneg_right (sq_nonneg _)
/-- Variational characterization of `mMomentIter A f m q₀ (k + 1)` on the affine search manifold
`mMomentIter A f m q₀ k +ᵥ mMomentSearchSubspace A f m q₀ k`. -/
theorem isLeast_norm_sub_sq_mMomentSearchSubspace (hq_star : A q_star = f) (m : ℕ) (q₀ : H)
    (k : ℕ) : IsLeast ((fun q : H ↦ ‖q - q_star‖ ^ 2) ''
      (mMomentIter A f m q₀ k +ᵥ (mMomentSearchSubspace A f m q₀ k : Set H)))
      (‖mMomentIter A f m q₀ (k + 1) - q_star‖ ^ 2) :=
  subspace_isLeast (mMomentStepVec_mem_mMomentSearchSubspace m q₀ k)
    (fun _ ↦ inner_mMomentIter_succ_sub_eq_zero_of_mem hq_star)
/-- Uniqueness of `mMomentIter A f m q₀ (k + 1)` as minimizer on `q_k +ᵥ mMomentSearchSubspace`. -/
theorem norm_sub_sq_eq_mMomentIter_succ_iff_of_mem (hq_star : A q_star = f) {m k : ℕ} {q₀ q : H}
    (hq : q ∈ mMomentIter A f m q₀ k +ᵥ (mMomentSearchSubspace A f m q₀ k : Set H)) :
    ‖q - q_star‖ ^ 2 = ‖mMomentIter A f m q₀ (k + 1) - q_star‖ ^ 2 ↔
      q = mMomentIter A f m q₀ (k + 1) :=
  subspace_eq_iff (mMomentStepVec_mem_mMomentSearchSubspace m q₀ k)
    (fun _ ↦ inner_mMomentIter_succ_sub_eq_zero_of_mem hq_star) hq
/-- Exact Pythagorean optimality identity over `infMomentSearchSubspace`. -/
theorem norm_infMomentIter_succ_sub_sq_add_eq_of_mem (hq_star : A q_star = f) {k : ℕ} {q₀ v : H}
    (hv : v ∈ infMomentSearchSubspace A f q₀ k) : ‖infMomentIter A f q₀ (k + 1) - q_star‖ ^ 2 +
      ‖infMomentIter A f q₀ k + v - infMomentIter A f q₀ (k + 1)‖ ^ 2 =
        ‖infMomentIter A f q₀ k + v - q_star‖ ^ 2 :=
  subspace_pyth_eq (infMomentStepVec_mem_infMomentSearchSubspace q₀ k)
    (fun _ ↦ inner_infMomentIter_succ_sub_eq_zero_of_mem hq_star) hv
/-- Subspace optimality inequality over `infMomentSearchSubspace`. -/
theorem norm_infMomentIter_succ_sub_sq_le_of_mem (hq_star : A q_star = f) {k : ℕ} {q₀ v : H}
    (hv : v ∈ infMomentSearchSubspace A f q₀ k) :
    ‖infMomentIter A f q₀ (k + 1) - q_star‖ ^ 2 ≤ ‖infMomentIter A f q₀ k + v - q_star‖ ^ 2 :=
  (norm_infMomentIter_succ_sub_sq_add_eq_of_mem hq_star hv) ▸ le_add_of_nonneg_right (sq_nonneg _)
/-- Exact variational characterization for `infMomentIter` on `q_k +ᵥ infMomentSearchSubspace`. -/
theorem isLeast_norm_sub_sq_infMomentSearchSubspace (hq_star : A q_star = f) (q₀ : H) (k : ℕ) :
    IsLeast ((fun q : H ↦ ‖q - q_star‖ ^ 2) ''
      (infMomentIter A f q₀ k +ᵥ (infMomentSearchSubspace A f q₀ k : Set H)))
      (‖infMomentIter A f q₀ (k + 1) - q_star‖ ^ 2) :=
  subspace_isLeast (infMomentStepVec_mem_infMomentSearchSubspace q₀ k)
    (fun _ ↦ inner_infMomentIter_succ_sub_eq_zero_of_mem hq_star)
/-- Uniqueness of `infMomentIter A f q₀ (k + 1)` on `q_k +ᵥ infMomentSearchSubspace`. -/
theorem norm_sub_sq_eq_infMomentIter_succ_iff_of_mem (hq_star : A q_star = f) {k : ℕ} {q₀ q : H}
    (hq : q ∈ infMomentIter A f q₀ k +ᵥ (infMomentSearchSubspace A f q₀ k : Set H)) :
    ‖q - q_star‖ ^ 2 = ‖infMomentIter A f q₀ (k + 1) - q_star‖ ^ 2 ↔
      q = infMomentIter A f q₀ (k + 1) :=
  subspace_eq_iff (infMomentStepVec_mem_infMomentSearchSubspace q₀ k)
    (fun _ ↦ inner_infMomentIter_succ_sub_eq_zero_of_mem hq_star) hq
end MultistepOptimality
end Papers.arxiv_2506_04866
