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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2506_04866.MultistepMethod
public import Papers.arxiv_2506_04866.SpectralKrylov

/-!
# Krylov Subspace Optimality, Short-Recurrence Equivalence, and Convergence Rates

Formalizes the Section 3.3 complements and Section 4 convergence, optimality, rate, contraction,
and non-uniformity theorems (Theorems 1, 3, 4, 5, and multistep specializations of Theorem 6) of
N. V. Pletnev (`arXiv:2506.04866v1`, `main.tex` lines 237–579), under standard Lean axioms.

## Main declarations
* **Section 3.3 complements**: `mMomentDir_one_succ`, `mMomentIter_one_one`,
  `mMomentIter_one_succ`,
  `mMomentGamma0`, `mMomentGamma`, `mMomentGamma0_eq_div_norm_mMomentDir_sq`,
  `mMomentIter_succ_eq_sub_add_sum`, `linearIndependent_mMomentSearchFamily`.
* **Krylov membership & residual polynomials**: `mMomentIter_sub_mem_quadKrylovSubspace`,
  `gradient_mMomentIter_mem_quadKrylovSubspace`, `mMomentStepVec_mem_quadKrylovSubspace`,
  `mMomentDir_mem_quadKrylovSubspace`, `zeroMomentIter_sub_mem_quadKrylovSubspace`,
  `infMomentIter_sub_mem_quadKrylovSubspace`, `gradient_infMomentIter_mem_quadKrylovSubspace`,
  `infMomentDir_mem_quadKrylovSubspace`, `infMomentStepVec_mem_quadKrylovSubspace`,
  `mem_quadKrylovSubspace_iff_exists_residualPolySet`.
* **Theorem 1 & short recurrence (`1 ≤ m`)**:
  `inner_sub_eq_zero_of_apply_eq_of_mem_quadKrylovSubspace`,
`span_infMomentStepVec_eq_quadKrylovSubspace`, `gradient_infMomentIter_notMem_quadKrylovSubspace`,
  `infMomentStepVec_notMem_quadKrylovSubspace`,
  `vadd_span_insert_neg_gradient_infMomentStepVec_eq_quadKrylovSubspace`,
  `mem_sdiff_quadKrylovSubspace_of_linearIndependent`,
  `inner_infMomentIter_sub_eq_zero_of_mem_quadKrylovSubspace`,
  `norm_infMomentIter_sub_sq_add_eq_of_mem_quadKrylovSubspace`,
  `norm_infMomentIter_sub_sq_le_of_mem_quadKrylovSubspace`,
  `isLeast_norm_sub_sq_quadKrylovSubspace`, `norm_infMomentIter_sub_sq_le_of_mem_residualPolySet`,
  `apply_infMomentIter_eq_of_finrank_le`, `infMomentIter_eq_of_finrank_le`,
  `inner_gradient_infMomentIter_stepVec_eq_zero`, `mMomentIter_eq_infMomentIter`,
  `mMomentDir_eq_infMomentDir`, `mMomentStepVec_eq_infMomentStepVec`,
  `isLeast_norm_sub_sq_quadKrylovSubspace_mMomentIter`, `mMomentIter_eq_of_finrank_le`.
* **Theorems 3, 4, 5, and 6**: `tendsto_norm_infMomentIter_sub_sq_zero`, `tendsto_infMomentIter`,
  `tendsto_norm_mMomentIter_sub_sq_zero`, `tendsto_mMomentIter`,
  `tendsto_infMomentIter_starProjection_ker`, `tendsto_mMomentIter_starProjection_ker`,
  `quadMisfit_mMomentIter_eq`, `quadMisfit_mMomentIter_le`, `summable_quadMisfit_mMomentIter`,
  `tendsto_mul_inf_quadMisfit_mMomentIter_zero`, `frequently_mul_quadMisfit_mMomentIter_lt`,
  `tendsto_mul_quadMisfit_mMomentIter_zero_of_antitone`,
  `tendsto_mul_quadMisfit_mMomentIter_zero_of_antitone_stepVec`,
`tendsto_mul_quadMisfit_mMomentIter_zero_param`,
  `norm_mMomentIter_succ_sub_sq_le_of_strongConvexOn`,
  `norm_infMomentIter_succ_sub_sq_le_of_strongConvexOn`,
  `exists_init_norm_sub_eq_one_lt_norm_infMomentIter_sub_sq`,
  `exists_init_norm_sub_eq_one_lt_norm_mMomentIter_sub_sq`.

## Source correspondence
* Section 3.3 (`main.tex` lines 240, 253, 306–338): `mMomentIter_one_succ`,
  `mMomentGamma0`, `mMomentGamma`, `mMomentIter_succ_eq_sub_add_sum`,
  `linearIndependent_mMomentSearchFamily`.
* Section 4, Theorem 1 (`main.tex` lines 382–412, 456, 505):
  `isLeast_norm_sub_sq_quadKrylovSubspace`,
  `mem_sdiff_quadKrylovSubspace_of_linearIndependent`, `infMomentIter_eq_of_finrank_le`,
  `mMomentIter_eq_infMomentIter`.
* Section 4, Theorem 3 (`main.tex` lines 447–459): `tendsto_norm_infMomentIter_sub_sq_zero`,
  `tendsto_infMomentIter`, `tendsto_infMomentIter_starProjection_ker`.
* Section 4, Theorem 4 (`main.tex` lines 460–481): `quadMisfit_mMomentIter_eq`,
  `quadMisfit_mMomentIter_le`, `tendsto_mul_inf_quadMisfit_mMomentIter_zero`,
  `tendsto_mul_quadMisfit_mMomentIter_zero_of_antitone`,
  `tendsto_mul_quadMisfit_mMomentIter_zero_param`.
* Section 4, Theorems 5 & 6 (`main.tex` lines 483–509):
  `norm_mMomentIter_succ_sub_sq_le_of_strongConvexOn`,
  `exists_init_norm_sub_eq_one_lt_norm_infMomentIter_sub_sq`,
  `exists_init_norm_sub_eq_one_lt_norm_mMomentIter_sub_sq`.

## Formalization Notes
* **Pointwise vs. running-minimum `o(1 / k)` functional decay for `m ≥ 1` (`arXiv:2506.04866v1`,
  Section 4, Theorem 4, `main.tex` lines 471, 479)**: summability `∑' k, J(q_k) < ∞` implies
  `J(q_k) → 0`, `∃ᶠ k : ℕ in atTop, k * J(q_k) < ε`, and `k * min_{j ≤ k} J(q_j) → 0` for all
`m ≥ 0`, while pointwise `k * J(q_k) → 0` uses misfit or step-norm monotonicity (unconditional at
  `m = 0`, proved under `Antitone` hypotheses for general `m`).
-/

public section
namespace Papers.arxiv_2506_04866
open Filter Polynomial Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### 1. Section 3.3 Complements (`main.tex` lines 240, 253, 306–338) -/
section MultistepComplementsSeminormed
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
/-- For `1 ≤ k`, `mMomentDir A f 1 q₀ k` coincides with `oneMomentDir` on `∇J(q_k)` and `q_k -
q_{k - 1}`. -/
theorem mMomentDir_one_succ (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    mMomentDir A f 1 q₀ k = oneMomentDir (gradient (quadMisfit A f) (mMomentIter A f 1 q₀ k))
      (mMomentIter A f 1 q₀ k - mMomentIter A f 1 q₀ (k - 1)) := by
  rw [mMomentDir_def, Nat.min_eq_right hk, Finset.Icc_self, Finset.sum_singleton,
    mMomentStepVec_def, Nat.sub_add_cancel hk, oneMomentDir_def]
/-- The first iterate `mMomentIter A f 1 q₀ 1` equals `zeroMomentStep A f q₀`. -/
theorem mMomentIter_one_one (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) :
    mMomentIter A f 1 q₀ 1 = zeroMomentStep A f q₀ := by
  have hdir : mMomentDir A f 1 q₀ 0 = -gradient (quadMisfit A f) q₀ := by simp [mMomentDir_def]
  rw [mMomentIter_succ, mMomentIter_zero, hdir, norm_neg, smul_neg, zeroMomentStep_apply,
    sub_eq_add_neg]
/-- Antigradient displacement coefficient `γ_k^0 = 2 * J(q_k) / (‖∇J(q_k)‖ ^ 2 * sin² φ_k)`. -/
noncomputable def mMomentGamma0 (A : H →ᴬ[ℝ] F) (f : F) (m : ℕ) (q₀ : H) (k : ℕ) : ℝ :=
  2 * quadMisfit A f (mMomentIter A f m q₀ k) /
    (‖gradient (quadMisfit A f) (mMomentIter A f m q₀ k)‖ ^ 2 *
      Real.sin (mMomentAngle A f m q₀ k) ^ 2)
/-- Definitional expansion of `mMomentGamma0`. -/
theorem mMomentGamma0_def (A : H →ᴬ[ℝ] F) (f : F) (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentGamma0 A f m q₀ k = 2 * quadMisfit A f (mMomentIter A f m q₀ k) /
      (‖gradient (quadMisfit A f) (mMomentIter A f m q₀ k)‖ ^ 2 *
        Real.sin (mMomentAngle A f m q₀ k) ^ 2) := by rfl
/-- Momentum coefficient `γ_k^i = γ_k^0 * (⟪∇J(q_k), h_{k - i}⟫ / ‖h_{k - i}‖ ^ 2)` on
`h_{k - i}`. -/
noncomputable def mMomentGamma (A : H →ᴬ[ℝ] F) (f : F) (m : ℕ) (q₀ : H) (k i : ℕ) : ℝ :=
  mMomentGamma0 A f m q₀ k * (⟪gradient (quadMisfit A f) (mMomentIter A f m q₀ k),
    mMomentStepVec A f m q₀ (k - i)⟫_ℝ / ‖mMomentStepVec A f m q₀ (k - i)‖ ^ 2)
/-- Definitional expansion of `mMomentGamma`. -/
theorem mMomentGamma_def (A : H →ᴬ[ℝ] F) (f : F) (m : ℕ) (q₀ : H) (k i : ℕ) :
    mMomentGamma A f m q₀ k i = mMomentGamma0 A f m q₀ k *
      (⟪gradient (quadMisfit A f) (mMomentIter A f m q₀ k),
      mMomentStepVec A f m q₀ (k - i)⟫_ℝ / ‖mMomentStepVec A f m q₀ (k - i)‖ ^ 2) := by rfl
/-- Equivalence `mMomentGamma0 A f m q₀ k = 2 * J(q_k) / ‖mMomentDir A f m q₀ k‖ ^ 2`. -/
theorem mMomentGamma0_eq_div_norm_mMomentDir_sq (A : H →ᴬ[ℝ] F) (f : F) (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentGamma0 A f m q₀ k =
      2 * quadMisfit A f (mMomentIter A f m q₀ k) / ‖mMomentDir A f m q₀ k‖ ^ 2 := by
  rw [mMomentGamma0_def, norm_gradient_mul_sin_mMomentAngle_sq]
/-- Displacement expansion `q_{k + 1} = q_k - γ_k^0 • ∇J(q_k) + ∑ i, γ_k^i • h_{k - i}`. -/
theorem mMomentIter_succ_eq_sub_add_sum (A : H →ᴬ[ℝ] F) (f : F) (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentIter A f m q₀ (k + 1) = mMomentIter A f m q₀ k -
      mMomentGamma0 A f m q₀ k • gradient (quadMisfit A f) (mMomentIter A f m q₀ k) +
      ∑ i ∈ Finset.Icc 1 (min k m), mMomentGamma A f m q₀ k i •
        mMomentStepVec A f m q₀ (k - i) := by
  rw [mMomentIter_succ, ← mMomentGamma0_eq_div_norm_mMomentDir_sq, mMomentDir_def, smul_add,
    smul_neg, Finset.smul_sum, Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_smul, ← mMomentGamma_def]]; abel
end MultistepComplementsSeminormed

section MultistepComplementsHilbert
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
private lemma mMomentIter_eq_of_apply_eq_le {A : H →ᴬ[ℝ] F} {f : F} {m r k : ℕ} {q₀ : H}
    (hr : A (mMomentIter A f m q₀ r) = f) (hrk : r ≤ k) :
    mMomentIter A f m q₀ k = mMomentIter A f m q₀ r := by
  induction k, hrk using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [mMomentIter_succ, ih, (quadMisfit_eq_zero_iff A f _).mpr hr,
      mul_zero, zero_div, zero_smul, add_zero]
/-- When `A q_star = f` and `1 ≤ k`, `mMomentIter A f 1 q₀ (k + 1)` equals `oneMomentUpdate` at
`q_k` with step `q_k - q_{k - 1}`. -/
theorem mMomentIter_one_succ {A : H →ᴬ[ℝ] F} {f : F} {q_star : H} (hq_star : A q_star = f)
    (q₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    mMomentIter A f 1 q₀ (k + 1) = oneMomentUpdate A f (mMomentIter A f 1 q₀ k)
      (mMomentIter A f 1 q₀ k - mMomentIter A f 1 q₀ (k - 1)) := by
  set q_k := mMomentIter A f 1 q₀ k; set h := q_k - mMomentIter A f 1 q₀ (k - 1)
  have horth : ⟪q_k - q_star, h⟫_ℝ = 0 :=
    (by rw [mMomentStepVec_def, Nat.sub_add_cancel hk] : h = mMomentStepVec A f 1 q₀ (k - 1)) ▸
      inner_mMomentIter_sub_stepVec_eq_zero hq_star le_rfl (Nat.le_min.mpr ⟨hk, le_rfl⟩)
  rcases eq_or_ne (A q_k) f with hAq | hne
  · have hle := norm_oneMomentUpdate_sub_sq_le hAq (by simp : ⟪q_k - q_k, h⟫_ℝ = 0) 0 0
    simp only [zero_smul, sub_zero, add_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hle
    rw [mMomentIter_succ, show mMomentIter A f 1 q₀ k = q_k from rfl,
      (quadMisfit_eq_zero_iff A f q_k).mpr hAq, mul_zero, zero_div, zero_smul, add_zero,
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))]
  · set g := gradient (quadMisfit A f) q_k
    have hα : oneMomentStepSize A f q_k h = 2 * quadMisfit A f q_k / ‖oneMomentDir g h‖ ^ 2 := by
      rw [oneMomentStepSize_eq_minErrorStepSize hq_star horth, minErrorStepSize_def]; congr 1
      rw [oneMomentDir_def, inner_add_right, inner_neg_right, real_inner_smul_right, horth,
        mul_zero, add_zero, neg_neg, inner_sub_gradient_quadMisfit hq_star q_k]
    rcases eq_or_ne h 0 with hh0 | hh
    · rw [mMomentIter_succ, mMomentDir_one_succ A f q₀ hk,
        show mMomentIter A f 1 q₀ k - mMomentIter A f 1 q₀ (k - 1) = h from rfl,
        show mMomentIter A f 1 q₀ k = q_k from rfl, show gradient (quadMisfit A f) q_k =
          g from rfl,
        oneMomentUpdate_eq_displacement A f q_k h, hα, hh0, oneMomentDir_zero_right, norm_neg,
        smul_zero, add_zero, smul_neg, sub_eq_add_neg]
    · have hγ : oneMomentMomentum A f q_k h =
          oneMomentStepSize A f q_k h * (⟪g, h⟫_ℝ / ‖h‖ ^ 2) := by
        have hmul : oneMomentMomentum A f q_k h * ‖h‖ ^ 2 = oneMomentStepSize A f q_k h * ⟪g,
          h⟫_ℝ :=
          by linarith [(oneMoment_normal_equations hq_star horth).2]
        rw [← mul_div_cancel_right₀ (oneMomentMomentum A f q_k h) (pow_ne_zero 2
          (norm_ne_zero_iff.mpr hh)),
          hmul, mul_div_assoc]
      rw [mMomentIter_succ, mMomentDir_one_succ A f q₀ hk,
        show mMomentIter A f 1 q₀ k - mMomentIter A f 1 q₀ (k - 1) = h from rfl,
        show mMomentIter A f 1 q₀ k = q_k from rfl, show gradient (quadMisfit A f) q_k =
          g from rfl,
        oneMomentUpdate_eq_displacement A f q_k h, hγ, hα, oneMomentDir_def, smul_add, smul_neg,
          mul_smul]
      abel
/-- Linear independence of `none ↦ -∇J(q_k)` and `some j ↦ h_{k - (j + 1)}` when `A q_star = f`
and
`A q_k ≠ f`. -/
theorem linearIndependent_mMomentSearchFamily {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {m k : ℕ} {q₀ : H} (hne : A (mMomentIter A f m q₀ k) ≠ f) :
    LinearIndependent ℝ (fun o : Option (Fin (min k m)) ↦
      o.elim (-gradient (quadMisfit A f) (mMomentIter A f m q₀ k))
        fun j ↦ mMomentStepVec A f m q₀ (k - (j.1 + 1))) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at hc
  set q_k := mMomentIter A f m q₀ k
  have hc_none : c none = 0 := by
    have hinner := congrArg (fun v ↦ ⟪q_k - q_star, v⟫_ℝ) hc
    rw [inner_zero_right, inner_add_right, real_inner_smul_right, inner_neg_right,
      inner_sub_gradient_quadMisfit hq_star q_k, inner_sum, Finset.sum_eq_zero fun j _ ↦ by
        rw [real_inner_smul_right, inner_mMomentIter_sub_stepVec_eq_zero hq_star
          (Nat.le_add_left 1 j.1) j.2, mul_zero], add_zero] at hinner
    nlinarith [(quadMisfit_pos_iff A f q_k).mpr hne]
  rw [hc_none, zero_smul, zero_add] at hc; rintro (_ | j₀); · exact hc_none
  have hnej : A (mMomentIter A f m q₀ (k - (j₀.1 + 1))) ≠ f := fun hAq ↦
    hne (by simpa only [q_k, mMomentIter_eq_of_apply_eq_le hAq (Nat.sub_le k _)] using hAq)
  have hinner := congrArg (fun v ↦ ⟪v, mMomentStepVec A f m q₀ (k - (j₀.1 + 1))⟫_ℝ) hc
  rw [inner_zero_left, sum_inner, Finset.sum_eq_single j₀] at hinner
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
    exact (mul_eq_zero.mp hinner).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (mMomentStepVec_ne_zero hq_star hnej)))
  · intro j _ hjj₀; rw [real_inner_smul_left]
    have hij : j.1 + 1 ≠ j₀.1 + 1 := fun heq ↦ hjj₀ (Fin.ext (Nat.add_right_cancel heq))
    have hj_lt := j.2; have hj₀_lt := j₀.2
    have horth : ⟪mMomentStepVec A f m q₀ (k - (j.1 + 1)),
        mMomentStepVec A f m q₀ (k - (j₀.1 + 1))⟫_ℝ = 0 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [show k - (j₀.1 + 1) = k - (j.1 + 1) - (j₀.1 + 1 - (j.1 + 1)) by omega]
        exact inner_mMomentStepVec_eq_zero (A := A) (f := f) (m := m) (q₀ := q₀)
          (k := k - (j.1 + 1)) (i := j₀.1 + 1 - (j.1 + 1)) (by omega) (by omega)
      · rw [real_inner_comm, show k - (j.1 + 1) = k - (j₀.1 + 1) - (j.1 + 1 - (j₀.1 +
        1)) by omega]
        exact inner_mMomentStepVec_eq_zero (A := A) (f := f) (m := m) (q₀ := q₀)
          (k := k - (j₀.1 + 1)) (i := j.1 + 1 - (j₀.1 + 1)) (by omega) (by omega)
    rw [horth, mul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ j₀))
end MultistepComplementsHilbert

/-! ### 2. Krylov Subspace Membership and Residual-Polynomial Characterization -/
section KrylovMembership
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Unconditional Krylov subspace membership `mMomentIter A f m q₀ k - q₀ ∈ K_k`. -/
theorem mMomentIter_sub_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentIter A f m q₀ k - q₀ ∈ quadKrylovSubspace A f q₀ k := by
  refine Nat.strong_induction_on k fun n ih ↦ ?_; rcases n with _ | n; · simp
  have hqn := ih n (Nat.lt_succ_self n)
  have hgrad : gradient (quadMisfit A f) (mMomentIter A f m q₀ n) ∈ quadKrylovSubspace A f q₀ (n
    + 1) := by
    rw [gradient_quadMisfit_eq_add A f q₀];
      exact Submodule.add_mem _ (gramOp_mem_quadKrylovSubspace_succ hqn)
      (by simpa using pow_gramOp_gradient_mem_quadKrylovSubspace A f q₀ (Nat.zero_lt_succ n))
  have hdir : mMomentDir A f m q₀ n ∈ quadKrylovSubspace A f q₀ (n + 1) := by
    rw [mMomentDir_def]; refine Submodule.add_mem _ (Submodule.neg_mem _ hgrad)
      (Submodule.sum_mem _ fun i hi ↦ ?_); obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    rw [mMomentStepVec_def, show mMomentIter A f m q₀ (n - i + 1) - mMomentIter A f m q₀ (n - i) =
      (mMomentIter A f m q₀ (n - i + 1) - q₀) - (mMomentIter A f m q₀ (n - i) - q₀) by abel]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (quadKrylovSubspace_mono A f q₀ (by omega) (ih (n - i + 1) (by omega)))
      (quadKrylovSubspace_mono A f q₀ (by omega) (ih (n - i) (by omega))))
  rw [mMomentIter_succ, show mMomentIter A f m q₀ n + (2 *
    quadMisfit A f (mMomentIter A f m q₀ n) /
    ‖mMomentDir A f m q₀ n‖ ^ 2) • mMomentDir A f m q₀ n - q₀ = (mMomentIter A f m q₀ n - q₀) +
      (2 * quadMisfit A f (mMomentIter A f m q₀ n) / ‖mMomentDir A f m q₀ n‖ ^ 2) •
        mMomentDir A f m q₀ n by abel]
  exact Submodule.add_mem _ (quadKrylovSubspace_mono A f q₀ (Nat.le_succ n) hqn)
    (Submodule.smul_mem _ _ hdir)
/-- Unconditional membership `gradient (quadMisfit A f) (mMomentIter A f m q₀ k) ∈ K_{k + 1}`. -/
theorem gradient_mMomentIter_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (m : ℕ) (q₀ : H) (k :
  ℕ) :
    gradient (quadMisfit A f) (mMomentIter A f m q₀ k) ∈ quadKrylovSubspace A f q₀ (k + 1) := by
  rw [gradient_quadMisfit_eq_add A f q₀]
  exact Submodule.add_mem _ (gramOp_mem_quadKrylovSubspace_succ
    (mMomentIter_sub_mem_quadKrylovSubspace A f m q₀ k))
    (by simpa using pow_gramOp_gradient_mem_quadKrylovSubspace A f q₀ (Nat.zero_lt_succ k))
/-- Unconditional membership `mMomentStepVec A f m q₀ k ∈ K_{k + 1}`. -/
theorem mMomentStepVec_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentStepVec A f m q₀ k ∈ quadKrylovSubspace A f q₀ (k + 1) := by
  rw [mMomentStepVec_def, show mMomentIter A f m q₀ (k + 1) - mMomentIter A f m q₀ k =
    (mMomentIter A f m q₀ (k + 1) - q₀) - (mMomentIter A f m q₀ k - q₀) by abel]
  exact Submodule.sub_mem _ (mMomentIter_sub_mem_quadKrylovSubspace A f m q₀ (k + 1))
    (quadKrylovSubspace_mono A f q₀ (Nat.le_succ k) (mMomentIter_sub_mem_quadKrylovSubspace A f m
      q₀ k))
/-- Unconditional membership `mMomentDir A f m q₀ k ∈ K_{k + 1}`. -/
theorem mMomentDir_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (m : ℕ) (q₀ : H) (k : ℕ) :
    mMomentDir A f m q₀ k ∈ quadKrylovSubspace A f q₀ (k + 1) := by
  rw [mMomentDir_def]; refine Submodule.add_mem _
    (Submodule.neg_mem _ (gradient_mMomentIter_mem_quadKrylovSubspace A f m q₀ k))
    (Submodule.sum_mem _ fun i hi ↦ ?_); obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
  exact Submodule.smul_mem _ _ (quadKrylovSubspace_mono A f q₀ (by omega)
    (mMomentStepVec_mem_quadKrylovSubspace A f m q₀ (k - i)))
/-- Unconditional Krylov subspace membership `zeroMomentIter A f q₀ k - q₀ ∈ K_k`. -/
theorem zeroMomentIter_sub_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (k : ℕ) :
    zeroMomentIter A f q₀ k - q₀ ∈ quadKrylovSubspace A f q₀ k := by
  rw [← mMomentIter_zero_param]; exact mMomentIter_sub_mem_quadKrylovSubspace A f 0 q₀ k
/-- Unconditional Krylov subspace membership `infMomentIter A f q₀ k - q₀ ∈ K_k`. -/
theorem infMomentIter_sub_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (k : ℕ) :
    infMomentIter A f q₀ k - q₀ ∈ quadKrylovSubspace A f q₀ k := by
  rw [← mMomentIter_eq_infMomentIter_of_le k (Nat.le_succ k)]
  exact mMomentIter_sub_mem_quadKrylovSubspace A f k q₀ k
/-- Unconditional membership `gradient (quadMisfit A f) (infMomentIter A f q₀ k) ∈ K_{k + 1}`. -/
theorem gradient_infMomentIter_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (k : ℕ) :
    gradient (quadMisfit A f) (infMomentIter A f q₀ k) ∈ quadKrylovSubspace A f q₀ (k + 1) := by
  rw [← mMomentIter_eq_infMomentIter_of_le k (Nat.le_succ k)]
  exact gradient_mMomentIter_mem_quadKrylovSubspace A f k q₀ k
/-- Unconditional membership `infMomentDir A f q₀ k ∈ K_{k + 1}`. -/
theorem infMomentDir_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (k : ℕ) :
    infMomentDir A f q₀ k ∈ quadKrylovSubspace A f q₀ (k + 1) := by
  rw [← mMomentDir_eq_infMomentDir_of_le k le_rfl];
    exact mMomentDir_mem_quadKrylovSubspace A f k q₀ k
/-- Unconditional membership `infMomentStepVec A f q₀ k ∈ K_{k + 1}`. -/
theorem infMomentStepVec_mem_quadKrylovSubspace (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (k : ℕ) :
    infMomentStepVec A f q₀ k ∈ quadKrylovSubspace A f q₀ (k + 1) := by
  rw [infMomentStepVec_def, ← mMomentIter_eq_infMomentIter_of_le k le_rfl,
    ← mMomentIter_eq_infMomentIter_of_le k (Nat.le_succ k), ← mMomentStepVec_def]
  exact mMomentStepVec_mem_quadKrylovSubspace A f k q₀ k
/-- Residual-polynomial characterization of `quadKrylovSubspace A f q₀ k` when `A q_star = f`. -/
theorem mem_quadKrylovSubspace_iff_exists_residualPolySet {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) (k : ℕ) (q : H) :
    q - q₀ ∈ quadKrylovSubspace A f q₀ k ↔ ∃ p ∈ Polynomial.residualPolySet ℝ k,
      q - q_star = (Polynomial.aeval (A.contLinear.gramOp : Module.End ℝ H) p) (q₀ - q_star) := by
  let B : Module.End ℝ H := A.contLinear.gramOp
  have hX (r : ℝ[X]) : (Polynomial.aeval B (Polynomial.X * r)) (q₀ - q_star) =
      (Polynomial.aeval B r) (gradient (quadMisfit A f) q₀) := by
    rw [mul_comm, map_mul, mul_apply_eq_comp, Polynomial.aeval_X,
      gradient_quadMisfit_eq_gramOp_sub hq_star]; rfl
  have hmap (r : ℝ[X]) :
      Polynomial.aeval B (1 - Polynomial.X * r) = 1 - Polynomial.aeval B (Polynomial.X * r) := by
    rw [map_sub, map_one]
  rw [quadKrylovSubspace_def, Module.End.mem_krylovSubspace_iff_exists_degreeLT]; constructor
  · rintro ⟨r₀, hr₀, hr₀_eq⟩
    refine ⟨1 - Polynomial.X * (-r₀),
      Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨-r₀, Submodule.neg_mem _ hr₀, rfl⟩,
        ?_⟩
    change q - q_star = (Polynomial.aeval B (1 - Polynomial.X * (-r₀))) (q₀ - q_star)
    rw [hmap, LinearMap.sub_apply, one_apply_eq_self, hX, map_neg, LinearMap.neg_apply, hr₀_eq];
      abel
  · rintro ⟨p, hp, hp_eq⟩
    obtain ⟨r, hr, rfl⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp hp
    change q - q_star = (Polynomial.aeval B (1 - Polynomial.X * r)) (q₀ - q_star) at hp_eq
    rw [hmap, LinearMap.sub_apply, one_apply_eq_self, hX] at hp_eq
    refine ⟨-r, Submodule.neg_mem _ hr, ?_⟩
    change (Polynomial.aeval B (-r)) (gradient (quadMisfit A f) q₀) = q - q₀
    rw [map_neg, LinearMap.neg_apply]
    calc -(Polynomial.aeval B r) (gradient (quadMisfit A f) q₀)
        = ((q₀ - q_star) - (Polynomial.aeval B r) (gradient (quadMisfit A f) q₀)) - (q₀ - q_star)
          := by abel
      _ = (q - q_star) - (q₀ - q_star) := by rw [← hp_eq]
      _ = q - q₀ := by abel
end KrylovMembership

/-! ### 3. Section 4, Theorem 1 — Global Krylov Optimality of `∞`-Moment MMO (`main.tex` 382–412)
-/
section KrylovOptimalityInf
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
private lemma Iio_succ_eq_insert (k : ℕ) : Set.Iio (k + 1) = insert k (Set.Iio k) := by
  ext j; simp only [Set.mem_Iio, Set.mem_insert_iff, Nat.lt_succ_iff_lt_or_eq, or_comm]
omit [CompleteSpace H] in
private lemma sup_span_singleton_eq_of_mem_notMem {W V : Submodule ℝ H} {u v : H}
    (hWV : W ≤ V) (hV : V = W ⊔ (ℝ ∙ u)) (hvV : v ∈ V) (hvW : v ∉ W) : V = W ⊔ (ℝ ∙ v) := by
  refine le_antisymm ?_ (sup_le hWV ((Submodule.span_singleton_le_iff_mem v V).mpr hvV)); rw [hV]
  refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem u _).mpr ?_)
  obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp (hV ▸ hvV)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hc : c ≠ 0 := fun hc0 ↦ hvW (by rw [← hwz, hc0, zero_smul, add_zero]; exact hw)
  rw [show u = -(c⁻¹ • w) + c⁻¹ • v by
    rw [← hwz, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_add_cancel_left]]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.neg_mem _ (Submodule.smul_mem _ _
    hw)))
    (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c⁻¹, rfl⟩))
private lemma quadKrylovSubspace_succ_eq_sup (A : H →ᴬ[ℝ] F) (f : F) (q₀ : H) (k : ℕ) :
    quadKrylovSubspace A f q₀ (k + 1) = quadKrylovSubspace A f q₀ k ⊔
      (ℝ ∙ (((A.contLinear.gramOp : Module.End ℝ H) ^ k) (gradient (quadMisfit A f) q₀))) := by
  rw [quadKrylovSubspace_def, quadKrylovSubspace_def, Module.End.krylovSubspace_def,
    Module.End.krylovSubspace_def, Iio_succ_eq_insert, Set.image_insert_eq, Submodule.span_insert,
      sup_comm]
omit [CompleteSpace F] in
private lemma infMomentIter_eq_of_apply_eq {A : H →ᴬ[ℝ] F} {f : F} {j k : ℕ} {q₀ : H}
    (hj : A (infMomentIter A f q₀ j) = f) (hjk : j ≤ k) :
    infMomentIter A f q₀ k = infMomentIter A f q₀ j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [infMomentIter_succ, ih, (quadMisfit_eq_zero_iff A f _).mpr hj,
      mul_zero, zero_div, zero_smul, add_zero]
private lemma infMomentStepVec_notMem_of_gradient_notMem {A : H →ᴬ[ℝ] F} {f : F} {q_star q₀ : H}
    {k : ℕ} (hq_star : A q_star = f) (hne : A (infMomentIter A f q₀ k) ≠ f)
    (hgrad : gradient (quadMisfit A f) (infMomentIter A f q₀ k) ∉ quadKrylovSubspace A f q₀ k) :
    infMomentStepVec A f q₀ k ∉ quadKrylovSubspace A f q₀ k := fun hmem ↦ by
  set c := 2 * quadMisfit A f (infMomentIter A f q₀ k) / ‖infMomentDir A f q₀ k‖ ^ 2
  have hc_ne : c ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero ((quadMisfit_pos_iff A f _).mpr hne).ne')
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (infMomentDir_ne_zero hq_star hne)))
  have hs_mem : infMomentDir A f q₀ k ∈ quadKrylovSubspace A f q₀ k := by
    have h1 := Submodule.smul_mem (quadKrylovSubspace A f q₀ k) c⁻¹ hmem
    rwa [infMomentStepVec_def, infMomentIter_succ, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hc_ne, one_smul] at h1
  have hsum_mem : (∑ j ∈ Finset.range k,
      (⟪gradient (quadMisfit A f) (infMomentIter A f q₀ k), infMomentStepVec A f q₀ j⟫_ℝ /
        ‖infMomentStepVec A f q₀ j‖ ^ 2) • infMomentStepVec A f q₀ j) ∈
      quadKrylovSubspace A f q₀ k :=
    Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (quadKrylovSubspace_mono A f q₀ (Finset.mem_range.mp hj)
        (infMomentStepVec_mem_quadKrylovSubspace A f q₀ j))
  have hg_eq : gradient (quadMisfit A f) (infMomentIter A f q₀ k) = (∑ j ∈ Finset.range k,
      (⟪gradient (quadMisfit A f) (infMomentIter A f q₀ k), infMomentStepVec A f q₀ j⟫_ℝ /
        ‖infMomentStepVec A f q₀ j‖ ^ 2) • infMomentStepVec A f q₀ j) - infMomentDir A f q₀ k :=
          by
    rw [infMomentDir_def]; abel
  exact hgrad (hg_eq ▸ Submodule.sub_mem _ hsum_mem hs_mem)
/-- If `A q_star = f` and `A z = f`, then `z - q_star` is orthogonal to `quadKrylovSubspace A f q₀
m`
for every `m : ℕ`. -/
theorem inner_sub_eq_zero_of_apply_eq_of_mem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F}
    {q_star z q₀ v : H} {m : ℕ} (hq_star : A q_star = f) (hz : A z = f)
    (hv : v ∈ quadKrylovSubspace A f q₀ m) : ⟪z - q_star, v⟫_ℝ = 0 := by
  have hker : A.contLinear (z - q_star) = 0 := by rw [← apply_sub_apply, hz, hq_star, sub_self]
  rw [quadKrylovSubspace_def, Module.End.krylovSubspace_def] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hv
  rintro _ ⟨_ | j, -, rfl⟩
  · dsimp only; rw [pow_zero, one_apply_eq_self, gradient_quadMisfit,
      ContinuousLinearMap.adjoint_inner_right, hker, inner_zero_left]
  · dsimp only; rw [pow_succ', mul_apply_eq_comp]; change ⟪z - q_star, A.contLinear.gramOp _⟫_ℝ =
    0
    rw [ContinuousLinearMap.gramOp_apply, ContinuousLinearMap.adjoint_inner_right, hker,
      inner_zero_left]
/-- When all preceding iterates `j < k` satisfy `A q_j ≠ f`, `{h_j | j < k}` spans `K_k`. -/
theorem span_infMomentStepVec_eq_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {q₀ : H} {k : ℕ} (hk : ∀ j < k, A (infMomentIter A f q₀ j) ≠ f) :
    Submodule.span ℝ ((fun j ↦ infMomentStepVec A f q₀ j) '' Set.Iio k) =
      quadKrylovSubspace A f q₀ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hspan_n := ih fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
    have hne_n : A (infMomentIter A f q₀ n) ≠ f := hk n (Nat.lt_succ_self n)
    have hgrad_not : gradient (quadMisfit A f) (infMomentIter A f q₀ n) ∉ quadKrylovSubspace A f
      q₀ n := by
      rw [← hspan_n]; exact gradient_notMem_span_infMomentStepVec hq_star hne_n
    have hK_succ :=
      sup_span_singleton_eq_of_mem_notMem (quadKrylovSubspace_mono A f q₀ (Nat.le_succ n))
      (quadKrylovSubspace_succ_eq_sup A f q₀ n) (infMomentStepVec_mem_quadKrylovSubspace A f q₀ n)
      (infMomentStepVec_notMem_of_gradient_notMem hq_star hne_n hgrad_not)
    rw [Iio_succ_eq_insert, Set.image_insert_eq, Submodule.span_insert, hspan_n, sup_comm,
      ← hK_succ]
/-- When `A (infMomentIter A f q₀ k) ≠ f`, the step vectors `{h_j | j < k}` span `K_k`. -/
theorem span_infMomentStepVec_eq_quadKrylovSubspace_of_ne {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {q₀ : H} {k : ℕ} (hne : A (infMomentIter A f q₀ k) ≠ f) :
    Submodule.span ℝ ((fun j ↦ infMomentStepVec A f q₀ j) '' Set.Iio k) =
      quadKrylovSubspace A f q₀ k :=
  span_infMomentStepVec_eq_quadKrylovSubspace hq_star fun _ hj hAq ↦
    hne ((infMomentIter_eq_of_apply_eq hAq hj.le).symm ▸ hAq)
/-- When `A (infMomentIter A f q₀ k) ≠ f`, `∇J(q_k) ∉ quadKrylovSubspace A f q₀ k`. -/
theorem gradient_infMomentIter_notMem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {q₀ : H} {k : ℕ} (hne : A (infMomentIter A f q₀ k) ≠ f) :
    gradient (quadMisfit A f) (infMomentIter A f q₀ k) ∉ quadKrylovSubspace A f q₀ k := by
  rw [← span_infMomentStepVec_eq_quadKrylovSubspace_of_ne hq_star hne]
  exact gradient_notMem_span_infMomentStepVec hq_star hne
/-- When `A (infMomentIter A f q₀ k) ≠ f`, `infMomentStepVec A f q₀ k ∉ K_k`. -/
theorem infMomentStepVec_notMem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {q₀ : H} {k : ℕ} (hne : A (infMomentIter A f q₀ k) ≠ f) :
    infMomentStepVec A f q₀ k ∉ quadKrylovSubspace A f q₀ k :=
  infMomentStepVec_notMem_of_gradient_notMem hq_star hne
    (gradient_infMomentIter_notMem_quadKrylovSubspace hq_star hne)
/-- When `A (infMomentIter A f q₀ k) ≠ f`, `span ({-∇J(q_k)} ∪ {h_j | j < k}) = K_{k + 1}`. -/
theorem span_insert_neg_gradient_infMomentStepVec_eq_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) {q₀ : H} {k : ℕ}
    (hne : A (infMomentIter A f q₀ k) ≠ f) :
    Submodule.span ℝ (insert (-gradient (quadMisfit A f) (infMomentIter A f q₀ k))
      ((fun j ↦ infMomentStepVec A f q₀ j) '' Set.Iio k)) =
      quadKrylovSubspace A f q₀ (k + 1) := by
  have hneg_not : -gradient (quadMisfit A f) (infMomentIter A f q₀ k) ∉
      quadKrylovSubspace A f q₀ k := fun hmem ↦
    gradient_infMomentIter_notMem_quadKrylovSubspace hq_star hne
      (by simpa using Submodule.neg_mem _ hmem)
  have hK_succ := sup_span_singleton_eq_of_mem_notMem
    (quadKrylovSubspace_mono A f q₀ (Nat.le_succ k)) (quadKrylovSubspace_succ_eq_sup A f q₀ k)
    (Submodule.neg_mem _ (gradient_infMomentIter_mem_quadKrylovSubspace A f q₀ k)) hneg_not
  rw [Submodule.span_insert, span_infMomentStepVec_eq_quadKrylovSubspace_of_ne hq_star hne,
    sup_comm, ← hK_succ]
/-- When `A (infMomentIter A f q₀ k) ≠ f`, the affine search manifold
`q_k +ᵥ span ({-∇J(q_k)} ∪ {h_j | j < k})` equals `q₀ +ᵥ quadKrylovSubspace A f q₀ (k + 1)`. -/
theorem vadd_span_insert_neg_gradient_infMomentStepVec_eq_quadKrylovSubspace {A : H →ᴬ[ℝ] F}
    {f : F} {q_star : H} (hq_star : A q_star =
      f) {q₀ : H} {k : ℕ} (hne : A (infMomentIter A f q₀ k) ≠ f) :
    infMomentIter A f q₀ k +ᵥ (Submodule.span ℝ (insert (-gradient (quadMisfit A f)
        (infMomentIter A f q₀ k)) ((fun j ↦ infMomentStepVec A f q₀ j) '' Set.Iio k)) : Set H) =
      q₀ +ᵥ (quadKrylovSubspace A f q₀ (k + 1) : Set H) := by
  rw [span_insert_neg_gradient_infMomentStepVec_eq_quadKrylovSubspace hq_star hne]
  have hq_mem : infMomentIter A f q₀ k - q₀ ∈ quadKrylovSubspace A f q₀ (k + 1) :=
    quadKrylovSubspace_mono A f q₀ (Nat.le_succ k) (infMomentIter_sub_mem_quadKrylovSubspace A f
      q₀ k)
  ext x; simp only [Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
  exact ⟨fun ⟨u, hu, hxu⟩ ↦ ⟨(infMomentIter A f q₀ k - q₀) + u, Submodule.add_mem _ hq_mem hu,
    by rw [← hxu]; abel⟩, fun ⟨v, hv, hxv⟩ ↦ ⟨v - (infMomentIter A f q₀ k - q₀),
    Submodule.sub_mem _ hv hq_mem, by rw [← hxv]; abel⟩⟩
/-- When `A (infMomentIter A f q₀ k) ≠ f`, `{h_j | j < k + 1}` spans `K_{k + 1}`. -/
theorem span_infMomentStepVec_succ_eq_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {q₀ : H} {k : ℕ} (hne : A (infMomentIter A f q₀ k) ≠ f) :
    Submodule.span ℝ ((fun j ↦ infMomentStepVec A f q₀ j) '' Set.Iio (k + 1)) =
      quadKrylovSubspace A f q₀ (k + 1) :=
  span_infMomentStepVec_eq_quadKrylovSubspace hq_star fun _ hj hAq ↦
    hne ((infMomentIter_eq_of_apply_eq hAq (Nat.lt_succ_iff.mp hj)).symm ▸ hAq)
/-- Under linear independence of `g₀, B g₀, ..., B ^ n g₀` and `A q_star = f`, both `∇J(q_n)` and
`h_n` belong to `(quadKrylovSubspace A f q₀ (n + 1) : Set H) \ quadKrylovSubspace A f q₀ n`. -/
theorem mem_sdiff_quadKrylovSubspace_of_linearIndependent {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {q₀ : H} {n : ℕ}
    (hli : LinearIndependent ℝ (fun j : Fin (n + 1) ↦
      (((A.contLinear.gramOp : Module.End ℝ H) ^ j.1) (gradient (quadMisfit A f) q₀)))) :
    gradient (quadMisfit A f) (infMomentIter A f q₀ n) ∈
        (quadKrylovSubspace A f q₀ (n + 1) : Set H) \ quadKrylovSubspace A f q₀ n ∧
      infMomentStepVec A f q₀ n ∈
        (quadKrylovSubspace A f q₀ (n + 1) : Set H) \ quadKrylovSubspace A f q₀ n := by
  have hne : A (infMomentIter A f q₀ n) ≠ f := fun hAq ↦ by
    let B : Module.End ℝ H := A.contLinear.gramOp; let g₀ : H := gradient (quadMisfit A f) q₀
    have hq_mem : q₀ - infMomentIter A f q₀ n ∈ quadKrylovSubspace A f q₀ n := by
      simpa only [neg_sub] using Submodule.neg_mem _ (infMomentIter_sub_mem_quadKrylovSubspace A
        f q₀ n)
    rw [quadKrylovSubspace_def, Module.End.mem_krylovSubspace_iff_exists_degreeLT] at hq_mem
    obtain ⟨r, hr, hr_eq⟩ := hq_mem; let p : ℝ[X] := 1 - Polynomial.X * r
    obtain ⟨hp_deg, hp_eval0⟩ := Polynomial.mem_residualPolySet_iff.mp
      (Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨r, hr,
        rfl⟩ : p ∈ Polynomial.residualPolySet ℝ n)
    have haeval_zero : (Polynomial.aeval B p) g₀ = 0 := by
      have hadd := gradient_quadMisfit_eq_add A f q₀ (infMomentIter A f q₀ n)
      rw [(gradient_quadMisfit_eq_zero_iff_of_eq hq_star _).mpr hAq] at hadd
      change 0 = B (infMomentIter A f q₀ n - q₀) + g₀ at hadd
      have hBg : g₀ = B (q₀ - infMomentIter A f q₀ n) := by
        rw [show q₀ - infMomentIter A f q₀ n = -(infMomentIter A f q₀ n - q₀) by abel, map_neg]
        exact eq_neg_of_add_eq_zero_right hadd.symm
      have hp_map : Polynomial.aeval B p = 1 - B * Polynomial.aeval B r := by simp [p]
      rw [hp_map, LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp, hr_eq, ← hBg,
        sub_self]
    have hsum_zero : ∑ j : Fin (n + 1), p.coeff j.1 • ((B ^ j.1) g₀) = 0 := by
      have hp_sum := Polynomial.as_sum_range' p (n + 1) (Nat.lt_succ_of_le
        (Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hp_deg)))
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i • ((B ^ i) g₀)) (n + 1)]
      have h1 : (Polynomial.aeval B p) g₀ =
          ∑ i ∈ Finset.range (n + 1), p.coeff i • ((B ^ i) g₀) := by
        conv_lhs => rw [hp_sum]
        rw [map_sum, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul, LinearMap.smul_apply]
      exact h1.symm.trans haeval_zero
    have hc0 := Fintype.linearIndependent_iff.mp hli (fun j ↦ p.coeff j.1) hsum_zero ⟨0,
      Nat.zero_lt_succ n⟩
    dsimp only at hc0; rw [Polynomial.coeff_zero_eq_eval_zero, hp_eval0] at hc0;
      exact one_ne_zero hc0
  exact ⟨⟨gradient_infMomentIter_mem_quadKrylovSubspace A f q₀ n,
    gradient_infMomentIter_notMem_quadKrylovSubspace hq_star hne⟩,
    ⟨infMomentStepVec_mem_quadKrylovSubspace A f q₀ n,
      infMomentStepVec_notMem_quadKrylovSubspace hq_star hne⟩⟩
/-- Unconditional Krylov error orthogonality `⟪infMomentIter A f q₀ k - q_star, v⟫ = 0` for all
`v ∈ quadKrylovSubspace A f q₀ k` when `A q_star = f`. -/
theorem inner_infMomentIter_sub_eq_zero_of_mem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F}
    {q_star q₀ v : H} {k : ℕ} (hq_star : A q_star = f) (hv : v ∈ quadKrylovSubspace A f q₀ k) :
    ⟪infMomentIter A f q₀ k - q_star, v⟫_ℝ = 0 := by
  rcases eq_or_ne (A (infMomentIter A f q₀ k)) f with hAq | hne
  · exact inner_sub_eq_zero_of_apply_eq_of_mem_quadKrylovSubspace hq_star hAq hv
  · rw [← span_infMomentStepVec_eq_quadKrylovSubspace_of_ne hq_star hne] at hv
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hv
    rintro _ ⟨j, hj, rfl⟩; exact inner_infMomentIter_sub_stepVec_eq_zero hq_star hj
/-- Exact Pythagorean identity over `q₀ +ᵥ quadKrylovSubspace A f q₀ k` when `A q_star = f`. -/
theorem norm_infMomentIter_sub_sq_add_eq_of_mem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F}
    {q_star q₀ q : H} {k : ℕ} (hq_star : A q_star =
      f) (hq : q - q₀ ∈ quadKrylovSubspace A f q₀ k) :
    ‖infMomentIter A f q₀ k - q_star‖ ^ 2 + ‖q - infMomentIter A f q₀ k‖ ^ 2 =
      ‖q - q_star‖ ^ 2 := by
  have hdiff : q - infMomentIter A f q₀ k ∈ quadKrylovSubspace A f q₀ k := by
    rw [show q - infMomentIter A f q₀ k = (q - q₀) - (infMomentIter A f q₀ k - q₀) by abel]
    exact Submodule.sub_mem _ hq (infMomentIter_sub_mem_quadKrylovSubspace A f q₀ k)
  rw [show q - q_star = (infMomentIter A f q₀ k - q_star) + (q - infMomentIter A f q₀ k) by abel,
    norm_add_sq_real, inner_infMomentIter_sub_eq_zero_of_mem_quadKrylovSubspace hq_star hdiff,
    mul_zero, add_zero]
/-- Global Krylov squared-distance optimality of `infMomentIter` when `A q_star = f`. -/
theorem norm_infMomentIter_sub_sq_le_of_mem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F}
    {q_star q₀ q : H} {k : ℕ} (hq_star : A q_star =
      f) (hq : q - q₀ ∈ quadKrylovSubspace A f q₀ k) :
    ‖infMomentIter A f q₀ k - q_star‖ ^ 2 ≤ ‖q - q_star‖ ^ 2 :=
  (norm_infMomentIter_sub_sq_add_eq_of_mem_quadKrylovSubspace hq_star hq) ▸
    le_add_of_nonneg_right (sq_nonneg _)
/-- Global Krylov norm optimality of `infMomentIter` when `A q_star = f`. -/
theorem norm_infMomentIter_sub_le_of_mem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F}
    {q_star q₀ q : H} {k : ℕ} (hq_star : A q_star =
      f) (hq : q - q₀ ∈ quadKrylovSubspace A f q₀ k) :
    ‖infMomentIter A f q₀ k - q_star‖ ≤ ‖q - q_star‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_infMomentIter_sub_sq_le_of_mem_quadKrylovSubspace hq_star hq)
/-- Variational `IsLeast` optimality of `infMomentIter` over `q₀ +ᵥ quadKrylovSubspace A f q₀ k`.
-/
theorem isLeast_norm_sub_sq_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) (k : ℕ) :
    IsLeast ((fun q : H ↦ ‖q - q_star‖ ^ 2) '' (q₀ +ᵥ (quadKrylovSubspace A f q₀ k : Set H)))
      (‖infMomentIter A f q₀ k - q_star‖ ^ 2) := by
  refine ⟨⟨infMomentIter A f q₀ k, ⟨infMomentIter A f q₀ k - q₀,
    infMomentIter_sub_mem_quadKrylovSubspace A f q₀ k, by dsimp only; rw [vadd_eq_add,
      add_sub_cancel]⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; dsimp only
  exact norm_infMomentIter_sub_sq_le_of_mem_quadKrylovSubspace hq_star (by simpa [vadd_eq_add]
    using hv)
/-- Uniqueness of `infMomentIter A f q₀ k` as error minimizer in `q₀ +ᵥ K_k`. -/
theorem norm_sub_sq_eq_infMomentIter_iff_of_mem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F}
    {q_star q₀ q : H} {k : ℕ} (hq_star : A q_star =
      f) (hq : q - q₀ ∈ quadKrylovSubspace A f q₀ k) :
    ‖q - q_star‖ ^ 2 = ‖infMomentIter A f q₀ k - q_star‖ ^ 2 ↔ q = infMomentIter A f q₀ k := by
  rw [← norm_infMomentIter_sub_sq_add_eq_of_mem_quadKrylovSubspace hq_star hq, add_eq_left,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
/-- Residual-polynomial optimality `‖infMomentIter A f q₀ k - q_star‖ ^ 2 ≤ ‖p(B)(q₀ - q_star)‖ ^
2`
for every `p ∈ Polynomial.residualPolySet ℝ k`. -/
theorem norm_infMomentIter_sub_sq_le_of_mem_residualPolySet {A : H →ᴬ[ℝ] F} {f : F}
    {q_star q₀ : H} {k : ℕ} {p : ℝ[X]} (hq_star : A q_star =
      f) (hp : p ∈ Polynomial.residualPolySet ℝ k) :
    ‖infMomentIter A f q₀ k - q_star‖ ^ 2 ≤
      ‖(Polynomial.aeval (A.contLinear.gramOp : Module.End ℝ H) p) (q₀ - q_star)‖ ^ 2 := by
  let q := q_star + (Polynomial.aeval (A.contLinear.gramOp : Module.End ℝ H) p) (q₀ - q_star)
  simpa only [q,
    add_sub_cancel_left] using norm_infMomentIter_sub_sq_le_of_mem_quadKrylovSubspace hq_star
    ((mem_quadKrylovSubspace_iff_exists_residualPolySet hq_star q₀ k q).mpr ⟨p, hp,
      add_sub_cancel_left _ _⟩)
/-- Finite-dimensional exact termination `A (infMomentIter A f q₀ k) = f` for `k ≥ finrank ℝ H`.
-/
theorem apply_infMomentIter_eq_of_finrank_le [FiniteDimensional ℝ H] {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (q₀ : H) {k : ℕ} (hk : Module.finrank ℝ H ≤ k) :
    A (infMomentIter A f q₀ k) = f := by
  by_contra hne; let v : Fin (k + 1) → H := fun j ↦ infMomentStepVec A f q₀ j.1
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc j₀
    have hnej : A (infMomentIter A f q₀ j₀.1) ≠ f := fun hAq ↦
      hne ((infMomentIter_eq_of_apply_eq hAq (Nat.lt_succ_iff.mp j₀.2)).symm ▸ hAq)
    have hinner := congrArg (fun u ↦ ⟪u, v j₀⟫_ℝ) hc
    rw [inner_zero_left, sum_inner, Finset.sum_eq_single j₀] at hinner
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
      exact (mul_eq_zero.mp hinner).resolve_right
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (infMomentStepVec_ne_zero hq_star hnej)))
    · intro j _ hjj₀; rw [real_inner_smul_left]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj₀) with hlt | hgt
      · rw [real_inner_comm, inner_infMomentStepVec_eq_zero hlt, mul_zero]
      · rw [inner_infMomentStepVec_eq_zero hgt, mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ j₀))
  have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega
/-- Finite-dimensional exact recovery `infMomentIter A f q₀ k = q_star` for injective
`A.contLinear`
and `k ≥ Module.finrank ℝ H`. -/
theorem infMomentIter_eq_of_finrank_le [FiniteDimensional ℝ H] {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear) (q₀ : H)
    {k : ℕ} (hk : Module.finrank ℝ H ≤ k) : infMomentIter A f q₀ k = q_star :=
  ((forall_apply_eq_iff_eq_iff_injective hq_star).mpr hinj _).mp
    (apply_infMomentIter_eq_of_finrank_le hq_star q₀ hk)
end KrylovOptimalityInf

/-! ### 4. Short-Recurrence Equivalence (`mMomentIter = infMomentIter` for `1 ≤ m`) -/
section ShortRecurrence
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Automatic orthogonality `⟪∇J(infMomentIter A f q₀ k), infMomentStepVec A f q₀ j⟫ = 0` for
`j + 1 < k` when `A q_star = f`. -/
theorem inner_gradient_infMomentIter_stepVec_eq_zero {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {q₀ : H} {j k : ℕ} (hjk : j + 1 < k) :
    ⟪gradient (quadMisfit A f) (infMomentIter A f q₀ k), infMomentStepVec A f q₀ j⟫_ℝ = 0 := by
  rw [gradient_quadMisfit_eq_gramOp_sub hq_star,
    show ⟪A.contLinear.gramOp (infMomentIter A f q₀ k - q_star), infMomentStepVec A f q₀ j⟫_ℝ =
      ⟪infMomentIter A f q₀ k - q_star, A.contLinear.gramOp (infMomentStepVec A f q₀ j)⟫_ℝ from
      A.contLinear.isSelfAdjoint_gramOp.isSymmetric _ _]
  exact inner_infMomentIter_sub_eq_zero_of_mem_quadKrylovSubspace hq_star
    (quadKrylovSubspace_mono A f q₀ hjk (gramOp_mem_quadKrylovSubspace_succ
      (infMomentStepVec_mem_quadKrylovSubspace A f q₀ j)))
private lemma sum_Icc_min_eq_sum_range {A : H →ᴬ[ℝ] F} {f : F} {q_star q₀ : H} {m n : ℕ}
    (hq_star : A q_star = f) (hm : 1 ≤ m)
    (hstep : ∀ j < n, mMomentStepVec A f m q₀ j = infMomentStepVec A f q₀ j) :
    ∑ i ∈ Finset.Icc 1 (min n m),
        (⟪gradient (quadMisfit A f) (infMomentIter A f q₀ n), mMomentStepVec A f m q₀ (n - i)⟫_ℝ /
          ‖mMomentStepVec A f m q₀ (n - i)‖ ^ 2) • mMomentStepVec A f m q₀ (n - i) =
      ∑ j ∈ Finset.range n,
        (⟪gradient (quadMisfit A f) (infMomentIter A f q₀ n), infMomentStepVec A f q₀ j⟫_ℝ /
          ‖infMomentStepVec A f q₀ j‖ ^ 2) • infMomentStepVec A f q₀ j := by
  let term : ℕ → H := fun j ↦ (⟪gradient (quadMisfit A f) (infMomentIter A f q₀ n),
    infMomentStepVec A f q₀ j⟫_ℝ / ‖infMomentStepVec A f q₀ j‖ ^ 2) • infMomentStepVec A f q₀ j
  have hlhs : ∑ i ∈ Finset.Icc 1 (min n m),
      (⟪gradient (quadMisfit A f) (infMomentIter A f q₀ n), mMomentStepVec A f m q₀ (n - i)⟫_ℝ /
        ‖mMomentStepVec A f m q₀ (n - i)‖ ^ 2) • mMomentStepVec A f m q₀ (n - i) =
      ∑ i ∈ Finset.Icc 1 (min n m), term (n - i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi; dsimp only [term]; rw [hstep (n - i) (by omega)]
  have hrhs : ∑ j ∈ Finset.range n, term j = ∑ i ∈ Finset.Icc 1 n, term (n - i) :=
    (Finset.sum_bij (fun i _ ↦ n - i)
      (fun _ hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
      (fun j hj ↦ ⟨n - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
        by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ ↦ rfl)).symm
  rw [hlhs, hrhs]; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.min_le_left n m))
    fun i hi hni ↦ ?_
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi; rw [Finset.mem_Icc] at hni; dsimp only [term]
  rw [inner_gradient_infMomentIter_stepVec_eq_zero hq_star (by omega), zero_div, zero_smul]
/-- Short-recurrence equivalence: when `A q_star = f` and `1 ≤ m`, `mMomentIter A f m q₀ k` equals
`infMomentIter A f q₀ k` for all `k : ℕ`. -/
theorem mMomentIter_eq_infMomentIter {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {m : ℕ} (hm : 1 ≤ m) (q₀ : H) (k : ℕ) :
    mMomentIter A f m q₀ k = infMomentIter A f q₀ k := by
  refine Nat.strong_induction_on k fun n ih ↦ ?_; rcases n with _ | n; · simp
  have hdir : mMomentDir A f m q₀ n = infMomentDir A f q₀ n := by
    rw [mMomentDir_def, infMomentDir_def, ih n (Nat.lt_succ_self n)]; congr 1
    exact sum_Icc_min_eq_sum_range hq_star hm fun j hj ↦ by
      rw [mMomentStepVec_def, infMomentStepVec_def, ih (j + 1) (Nat.succ_lt_succ hj),
        ih j (Nat.lt_succ_of_lt hj)]
  rw [mMomentIter_succ, infMomentIter_succ, ih n (Nat.lt_succ_self n), hdir]
/-- When `A q_star = f` and `1 ≤ m`, `mMomentStepVec A f m q₀ k = infMomentStepVec A f q₀ k`. -/
theorem mMomentStepVec_eq_infMomentStepVec {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {m : ℕ} (hm : 1 ≤ m) (q₀ : H) (k : ℕ) :
    mMomentStepVec A f m q₀ k = infMomentStepVec A f q₀ k := by
  rw [mMomentStepVec_def, infMomentStepVec_def, mMomentIter_eq_infMomentIter hq_star hm,
    mMomentIter_eq_infMomentIter hq_star hm]
/-- When `A q_star = f` and `1 ≤ m`, `mMomentDir A f m q₀ k = infMomentDir A f q₀ k`. -/
theorem mMomentDir_eq_infMomentDir {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {m : ℕ} (hm : 1 ≤ m) (q₀ : H) (k : ℕ) :
    mMomentDir A f m q₀ k = infMomentDir A f q₀ k := by
  rw [mMomentDir_def, infMomentDir_def, mMomentIter_eq_infMomentIter hq_star hm]; congr 1
  exact sum_Icc_min_eq_sum_range hq_star hm fun j _ ↦
    mMomentStepVec_eq_infMomentStepVec hq_star hm q₀ j
/-- When `A q_star = f`, `1 ≤ m`, and `A (infMomentIter A f q₀ k) ≠ f`,
`Real.sin (mMomentAngle A f m q₀ k) = Real.sin (infMomentAngle A f q₀ k)`. -/
theorem sin_mMomentAngle_eq_sin_infMomentAngle {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {m : ℕ} (hm : 1 ≤
      m) {q₀ : H} {k : ℕ} (hne : A (infMomentIter A f q₀ k) ≠ f) :
    Real.sin (mMomentAngle A f m q₀ k) = Real.sin (infMomentAngle A f q₀ k) := by
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (mt (gradient_quadMisfit_eq_zero_iff_of_eq hq_star
    _).mp hne))
  have h1 := norm_gradient_mul_sin_mMomentAngle (A := A) (f := f) m q₀ k
  rw [mMomentIter_eq_infMomentIter hq_star hm, mMomentDir_eq_infMomentDir hq_star hm] at h1
  exact h1.trans (norm_gradient_mul_sin_infMomentAngle (A := A) (f := f) q₀ k).symm
/-- Global Krylov squared-distance optimality of `mMomentIter A f m q₀ k` for `1 ≤ m`. -/
theorem norm_mMomentIter_sub_sq_le_of_mem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F}
    {q_star q₀ q : H} {m k : ℕ} (hq_star : A q_star = f) (hm : 1 ≤ m)
    (hq : q - q₀ ∈ quadKrylovSubspace A f q₀ k) :
    ‖mMomentIter A f m q₀ k - q_star‖ ^ 2 ≤ ‖q - q_star‖ ^ 2 := by
  rw [mMomentIter_eq_infMomentIter hq_star hm];
    exact norm_infMomentIter_sub_sq_le_of_mem_quadKrylovSubspace hq_star hq
/-- Variational `IsLeast` Krylov optimality of `mMomentIter A f m q₀ k` for `1 ≤ m`. -/
theorem isLeast_norm_sub_sq_quadKrylovSubspace_mMomentIter {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {m : ℕ} (hm : 1 ≤ m) (q₀ : H) (k : ℕ) :
    IsLeast ((fun q : H ↦ ‖q - q_star‖ ^ 2) '' (q₀ +ᵥ (quadKrylovSubspace A f q₀ k : Set H)))
      (‖mMomentIter A f m q₀ k - q_star‖ ^ 2) := by
  rw [mMomentIter_eq_infMomentIter hq_star hm];
    exact isLeast_norm_sub_sq_quadKrylovSubspace hq_star q₀ k
/-- Uniqueness of `mMomentIter A f m q₀ k` (`1 ≤ m`) as minimizer on `q₀ +ᵥ K_k`. -/
theorem norm_sub_sq_eq_mMomentIter_iff_of_mem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F}
    {q_star q₀ q : H} {m k : ℕ} (hq_star : A q_star = f) (hm : 1 ≤ m)
    (hq : q - q₀ ∈ quadKrylovSubspace A f q₀ k) :
    ‖q - q_star‖ ^ 2 = ‖mMomentIter A f m q₀ k - q_star‖ ^ 2 ↔ q = mMomentIter A f m q₀ k := by
  rw [mMomentIter_eq_infMomentIter hq_star hm];
    exact norm_sub_sq_eq_infMomentIter_iff_of_mem_quadKrylovSubspace hq_star hq
/-- Finite-dimensional termination `A (mMomentIter A f m q₀ k) = f` for `1 ≤ m` and `k ≥ finrank ℝ
H`. -/
theorem apply_mMomentIter_eq_of_finrank_le [FiniteDimensional ℝ H] {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) {m : ℕ} (hm : 1 ≤ m) (q₀ : H) {k : ℕ}
    (hk : Module.finrank ℝ H ≤ k) : A (mMomentIter A f m q₀ k) = f := by
  rw [mMomentIter_eq_infMomentIter hq_star hm];
    exact apply_infMomentIter_eq_of_finrank_le hq_star q₀ hk
/-- Finite-dimensional exact recovery `mMomentIter A f m q₀ k = q_star` for `1 ≤ m`, injective
`A.contLinear`, and `k ≥ Module.finrank ℝ H`. -/
theorem mMomentIter_eq_of_finrank_le [FiniteDimensional ℝ H] {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    {m : ℕ} (hm : 1 ≤ m) (q₀ : H) {k : ℕ} (hk : Module.finrank ℝ H ≤ k) :
    mMomentIter A f m q₀ k = q_star := by
  rw [mMomentIter_eq_infMomentIter hq_star hm];
    exact infMomentIter_eq_of_finrank_le hq_star hinj q₀ hk
end ShortRecurrence

/-! ### 5. Section 4, Theorem 3 — Strong Convergence of `∞`-Moment and `m`-Moment (`1 ≤ m`) MMO -/
section Theorem3StrongConvergence
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Squared-error convergence `‖infMomentIter A f q₀ k - q_star‖ ^ 2 → 0` for injective compact
`A.contLinear` with `A q_star = f`. -/
theorem tendsto_norm_infMomentIter_sub_sq_zero {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) (q₀ : H) :
    Tendsto (fun k ↦ ‖infMomentIter A f q₀ k - q_star‖ ^ 2) atTop (𝓝 0) := by
  let α : ℝ := 1 / (quadLipConst A + 1)
  have hden : 0 < quadLipConst A + 1 := by linarith [quadLipConst_nonneg A]
  have hα_le : α * quadLipConst A ≤ 1 := by
    dsimp only [α]; rw [one_div_mul_eq_div, div_le_one hden]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_norm_gradDescentIter_sub_sq_zero_of_mul_le hq_star hinj hcomp (one_div_pos.mpr hden)
      hα_le q₀)
    (fun _ ↦ sq_nonneg _) fun k ↦ norm_infMomentIter_sub_sq_le_of_mem_quadKrylovSubspace hq_star
      (gradDescentIter_sub_mem_quadKrylovSubspace A f α q₀ k)
/-- Strong argument convergence `infMomentIter A f q₀ → q_star` for injective compact
`A.contLinear` with `A q_star = f`. -/
theorem tendsto_infMomentIter {A : H →ᴬ[ℝ] F} {f : F} {q_star : H} (hq_star : A q_star = f)
    (hinj : Function.Injective A.contLinear) (hcomp : IsCompactOperator A.contLinear) (q₀ : H) :
    Tendsto (infMomentIter A f q₀) atTop (𝓝 q_star) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_norm_infMomentIter_sub_sq_zero hq_star hinj hcomp q₀)
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
/-- Squared-error convergence `‖mMomentIter A f m q₀ k - q_star‖ ^ 2 → 0` for `1 ≤ m` and
injective compact `A.contLinear` with `A q_star = f`. -/
theorem tendsto_norm_mMomentIter_sub_sq_zero {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) {m : ℕ} (hm : 1 ≤ m) (q₀ : H) :
    Tendsto (fun k ↦ ‖mMomentIter A f m q₀ k - q_star‖ ^ 2) atTop (𝓝 0) := by
  simp_rw [mMomentIter_eq_infMomentIter hq_star hm q₀]
  exact tendsto_norm_infMomentIter_sub_sq_zero hq_star hinj hcomp q₀
/-- Strong argument convergence `mMomentIter A f m q₀ → q_star` for `1 ≤ m` and injective compact
`A.contLinear` with `A q_star = f`. -/
theorem tendsto_mMomentIter {A : H →ᴬ[ℝ] F} {f : F} {q_star : H} (hq_star : A q_star = f)
    (hinj : Function.Injective A.contLinear) (hcomp : IsCompactOperator A.contLinear)
    {m : ℕ} (hm : 1 ≤ m) (q₀ : H) : Tendsto (mMomentIter A f m q₀) atTop (𝓝 q_star) := by
  rw [funext (mMomentIter_eq_infMomentIter hq_star hm q₀)]
  exact tendsto_infMomentIter hq_star hinj hcomp q₀
/-- General bounded-operator and non-unique-solution convergence: for any continuous affine map
`A` with `A q_star = f`, `infMomentIter A f q₀` converges strongly to
`q_star + (LinearMap.ker (A.contLinear : H →ₗ[ℝ] F)).starProjection (q₀ - q_star)`. -/
theorem tendsto_infMomentIter_starProjection_ker {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) : Tendsto (infMomentIter A f q₀) atTop
      (𝓝 (q_star + (LinearMap.ker (A.contLinear : H →ₗ[ℝ] F)).starProjection (q₀ - q_star))) := by
  let K : Submodule ℝ H := LinearMap.ker (A.contLinear : H →ₗ[ℝ] F)
  let q_proj : H := q_star + K.starProjection (q₀ - q_star)
  have hq_proj : A q_proj = f := by
    have hdiff := apply_sub_apply A q_proj q_star
    have hker : A.contLinear (K.starProjection (q₀ - q_star)) = 0 :=
      K.starProjection_apply_mem (q₀ - q_star)
    rwa [show q_proj - q_star = K.starProjection (q₀ - q_star) by dsimp only [q_proj]; abel,
      hker, hq_star, sub_eq_zero] at hdiff
  let c : ℝ := 1 / (‖A.contLinear‖ + 1); have hden : 0 < ‖A.contLinear‖ + 1 := by positivity
  have hc_pos : 0 < c := one_div_pos.mpr hden; let L : H →L[ℝ] F := c • A.contLinear
  have hL_norm : ‖L‖ ≤ 1 := by
    dsimp only [L, c]; rw [norm_smul, Real.norm_of_nonneg hc_pos.le, one_div_mul_eq_div,
      div_le_one hden]; linarith
  have hL_ker : LinearMap.ker (L : H →ₗ[ℝ] F) = K :=
    LinearMap.ker_smul (A.contLinear : H →ₗ[ℝ] F) c hc_pos.ne'
  have hA0 (x : H) : A 0 + A.contLinear x = A x := by
    have h := apply_sub_apply A x 0; rw [sub_zero] at h; rw [← h, add_sub_cancel]
  have hL_adj (y : F) : L.adjoint y = c • A.contLinear.adjoint y := ext_inner_right ℝ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
    change ⟪y, (c • A.contLinear) v⟫_ℝ = _; rw [smul_apply, real_inner_smul_right]
  let y₀ : F := c • A 0
  have hy_eq : c • f = y₀ + L q_star := by
    dsimp only [y₀, L]; rw [smul_apply, ← smul_add, hA0 q_star, hq_star]
  have hstep_eq : L.landweberStep y₀ (y₀ + L q_star) = gradDescentStep A f (c ^ 2) := by
    ext x; rw [ContinuousLinearMap.landweberStep_def, ← hy_eq, gradDescentStep_apply,
      gradient_quadMisfit]
    have hres : c • f - (y₀ + L x) = -(c • (A x - f)) := by
      dsimp only [y₀, L]; rw [smul_apply, ← smul_add, hA0 x, ← smul_sub, ← neg_sub (A x) f,
        smul_neg]
    rw [hres, map_neg, hL_adj, map_smul, smul_smul, ← sq]; abel
  have hproj_eq : (LinearMap.ker (L : H →ₗ[ℝ] F)).starProjection (q₀ - q_star) =
      K.starProjection (q₀ - q_star) := by
    have horth_eq (M : Submodule ℝ H) [M.HasOrthogonalProjection] (hM : M = K) :
        M.starProjection (q₀ - q_star) = K.starProjection (q₀ - q_star) := by subst hM; rfl
    exact horth_eq (LinearMap.ker (L : H →ₗ[ℝ] F)) hL_ker
  have hland : Tendsto (gradDescentIter A f (c ^ 2) q₀) atTop (𝓝 q_proj) := by
    have ht := L.tendsto_landweberIter hL_norm y₀ q₀ q_star; rw [hproj_eq] at ht
    exact ht.congr fun k ↦ by
      change (L.landweberStep y₀ (y₀ + L q_star))^[k] q₀ = _; rw [hstep_eq, gradDescentIter_def]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hland ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hland (fun _ ↦ norm_nonneg _)
    fun k ↦ norm_infMomentIter_sub_le_of_mem_quadKrylovSubspace hq_proj
      (gradDescentIter_sub_mem_quadKrylovSubspace A f (c ^ 2) q₀ k)
/-- General bounded-operator and non-unique-solution convergence for `mMomentIter` (`1 ≤ m`) when
`A q_star = f`. -/
theorem tendsto_mMomentIter_starProjection_ker {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {m : ℕ} (hm : 1 ≤ m) (q₀ : H) : Tendsto (mMomentIter A f m q₀) atTop
      (𝓝 (q_star + (LinearMap.ker (A.contLinear : H →ₗ[ℝ] F)).starProjection (q₀ - q_star))) := by
  rw [funext (mMomentIter_eq_infMomentIter hq_star hm q₀)]
  exact tendsto_infMomentIter_starProjection_ker hq_star q₀
end Theorem3StrongConvergence

/-! ### 6. Section 4, Theorem 4 — Functional Convergence Identities and `o(1 / k)` Rates -/
section Theorem4FunctionalRates
private lemma tendsto_mul_inf_zero_of_summable {b : ℕ → ℝ} (hb_nn : ∀ j, 0 ≤ b j)
    (hsum : Summable b) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * (Finset.Iic k).inf' Finset.nonempty_Iic b) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε)
  refine ⟨2 * N, fun k hk ↦ ?_⟩; set mk := (Finset.Iic k).inf' Finset.nonempty_Iic b
  have hmk_nn : 0 ≤ mk := Finset.le_inf' Finset.nonempty_Iic b fun j _ ↦ hb_nn j
  have hSN : dist (∑ j ∈ Finset.range N, b j) (∑' j, b j) < ε / 2 := hN N le_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsum.sum_le_tsum (Finset.range N)
    fun j _ ↦ hb_nn j))] at hSN
  have hSk := hsum.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦ hb_nn j
  have hsplit := Finset.sum_range_add_sum_Ico b (by omega : N ≤ k + 1)
  have hlow : ((k + 1 - N : ℕ) : ℝ) * mk ≤ ∑ j ∈ Finset.Ico N (k + 1), b j :=
    calc ((k + 1 - N : ℕ) : ℝ) * mk = ∑ _j ∈ Finset.Ico N (k + 1), mk := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico N (k + 1), b j := Finset.sum_le_sum fun j hj ↦
          Finset.inf'_le b (Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2))
  have hk_le : (k : ℝ) ≤ 2 * ((k + 1 - N : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k ≤ 2 * (k + 1 - N))
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hmk_nn)]
  calc (k : ℝ) * mk ≤ 2 * (((k + 1 - N : ℕ) : ℝ) * mk) := by nlinarith
    _ ≤ 2 * ∑ j ∈ Finset.Ico N (k + 1), b j := by gcongr
    _ < ε := by linarith
private lemma frequently_mul_lt_of_summable {b : ℕ → ℝ} (hb_nn : ∀ j, 0 ≤ b j)
    (hsum : Summable b) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ k : ℕ in atTop, (k : ℝ) * b k < ε := by
  by_contra hnot; rw [Filter.not_frequently] at hnot; push Not at hnot
  obtain ⟨K, hK⟩ := eventually_atTop.mp hnot
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat (ε / 4) (by positivity)
  let N : ℕ := max (max K N₀) 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hSN : dist (∑ j ∈ Finset.range N, b j) (∑' j, b j) < ε / 4 :=
    hN₀ N ((le_max_right K N₀).trans (le_max_left _ _))
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsum.sum_le_tsum (Finset.range N)
    fun j _ ↦ hb_nn j))] at hSN
  have hS2N := hsum.sum_le_tsum (Finset.range (2 * N)) fun j _ ↦ hb_nn j
  have hsplit := Finset.sum_range_add_sum_Ico b (by omega : N ≤ 2 * N)
  have hlow : (N : ℝ) * ε ≤ ((2 * N : ℕ) : ℝ) * ∑ j ∈ Finset.Ico N (2 * N), b j := by
    rw [Finset.mul_sum]
    calc (N : ℝ) * ε
        = ∑ _j ∈ Finset.Ico N (2 * N), ε := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico N (2 * N), ((2 * N : ℕ) : ℝ) * b j := Finset.sum_le_sum fun j hj ↦
          (hK j (((le_max_left K N₀).trans (le_max_left _ _)).trans
            (Finset.mem_Ico.mp hj).1)).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le) (hb_nn j))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hup := mul_lt_mul_of_pos_left (by linarith : ∑ j ∈ Finset.Ico N (2 * N), b j < ε / 4)
    (by positivity : (0 : ℝ) < ((2 * N : ℕ) : ℝ))
  push_cast at hlow hup; nlinarith
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Exact misfit-step-angle identity `J(q_k) = (1 / 2) * ‖∇J(q_k)‖ * ‖h_k‖ * sin φ_k` along
`mMomentIter` (`m ≥ 0`) when `A q_star = f`. -/
theorem quadMisfit_mMomentIter_eq {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (m : ℕ) (q₀ : H) (k : ℕ) :
    quadMisfit A f (mMomentIter A f m q₀ k) = (1 / 2 : ℝ) * ‖gradient (quadMisfit A f)
      (mMomentIter A f m q₀ k)‖ * ‖mMomentStepVec A f m q₀ k‖ *
        Real.sin (mMomentAngle A f m q₀ k) := by
  set q_k := mMomentIter A f m q₀ k; rcases eq_or_ne (A q_k) f with hAq | hne
  · rw [(quadMisfit_eq_zero_iff A f q_k).mpr hAq,
      (gradient_quadMisfit_eq_zero_iff_of_eq hq_star q_k).mpr hAq, norm_zero]; ring
  · set s_k := mMomentDir A f m q₀ k
    have hs_ne : ‖s_k‖ ≠ 0 := norm_ne_zero_iff.mpr (mMomentDir_ne_zero hq_star hne)
    have hstep : ‖mMomentStepVec A f m q₀ k‖ = 2 * quadMisfit A f q_k / ‖s_k‖ := by
      rw [mMomentStepVec_def, mMomentIter_succ, show mMomentIter A f m q₀ k = q_k from rfl,
        add_sub_cancel_left, show mMomentDir A f m q₀ k = s_k from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg
          (mul_nonneg zero_le_two (quadMisfit_nonneg A f q_k)) (sq_nonneg _))]; field_simp
    calc quadMisfit A f q_k
        = (1 / 2 : ℝ) * ‖s_k‖ * (2 * quadMisfit A f q_k / ‖s_k‖) := by field_simp
      _ = (1 / 2 : ℝ) * (‖gradient (quadMisfit A f) q_k‖ * Real.sin (mMomentAngle A f m q₀ k)) *
            ‖mMomentStepVec A f m q₀ k‖ := by
          rw [norm_gradient_mul_sin_mMomentAngle (A := A) (f := f) m q₀ k, hstep]
      _ = _ := by ring
/-- Exact misfit-step-angle identity `J(q_k) = (1 / 2) * ‖∇J(q_k)‖ * ‖h_k‖ * sin φ_k` along
`infMomentIter` when `A q_star = f`. -/
theorem quadMisfit_infMomentIter_eq {A : H →ᴬ[ℝ] F} {f : F} {q_star : H} (hq_star : A q_star = f)
    (q₀ : H) (k : ℕ) : quadMisfit A f (infMomentIter A f q₀ k) = (1 / 2 : ℝ) *
      ‖gradient (quadMisfit A f) (infMomentIter A f q₀ k)‖ * ‖infMomentStepVec A f q₀ k‖ *
        Real.sin (infMomentAngle A f q₀ k) := by
  rcases eq_or_ne (A (infMomentIter A f q₀ k)) f with hAq | hne
  · rw [(quadMisfit_eq_zero_iff A f _).mpr hAq,
      (gradient_quadMisfit_eq_zero_iff_of_eq hq_star _).mpr hAq, norm_zero]; ring
  · rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀ k,
      ← mMomentStepVec_eq_infMomentStepVec hq_star le_rfl q₀ k,
      ← sin_mMomentAngle_eq_sin_infMomentAngle hq_star le_rfl hne]
    exact quadMisfit_mMomentIter_eq hq_star 1 q₀ k
/-- Upper bound `J(q_k) ≤ (quadLipConst A / 2) * ‖h_k‖ ^ 2 * sin² φ_k` along `mMomentIter`. -/
theorem quadMisfit_mMomentIter_le {A : H →ᴬ[ℝ] F} {f : F} {q_star : H} (hq_star : A q_star = f)
    (m : ℕ) (q₀ : H) (k : ℕ) : quadMisfit A f (mMomentIter A f m q₀ k) ≤ (quadLipConst A / 2) *
      ‖mMomentStepVec A f m q₀ k‖ ^ 2 * Real.sin (mMomentAngle A f m q₀ k) ^ 2 := by
  set q_k := mMomentIter A f m q₀ k
  rcases eq_or_lt_of_le (quadMisfit_nonneg A f q_k) with hJ0 | hJpos
  · rw [← hJ0]; positivity [quadLipConst_nonneg A]
  · have hsq : (quadMisfit A f q_k) ^ 2 ≤ quadMisfit A f q_k * ((quadLipConst A / 2) *
        ‖mMomentStepVec A f m q₀ k‖ ^ 2 * Real.sin (mMomentAngle A f m q₀ k) ^ 2) := by
      calc (quadMisfit A f q_k) ^ 2
          = (1 / 4 : ℝ) * ‖gradient (quadMisfit A f) q_k‖ ^ 2 *
              ‖mMomentStepVec A f m q₀ k‖ ^ 2 * Real.sin (mMomentAngle A f m q₀ k) ^ 2 := by
            rw [show quadMisfit A f q_k = quadMisfit A f (mMomentIter A f m q₀ k) from rfl,
              quadMisfit_mMomentIter_eq hq_star m q₀ k]; ring
        _ ≤ (1 / 4 : ℝ) * (2 * quadLipConst A * quadMisfit A f q_k) *
              ‖mMomentStepVec A f m q₀ k‖ ^ 2 * Real.sin (mMomentAngle A f m q₀ k) ^ 2 := by
            gcongr; exact norm_gradient_quadMisfit_sq_le A f q_k
        _ = _ := by ring
    exact le_of_mul_le_mul_left (by rwa [sq] at hsq) hJpos
/-- Upper bound `J(q_k) ≤ (quadLipConst A / 2) * ‖h_k‖ ^ 2 * sin² φ_k` along `infMomentIter`. -/
theorem quadMisfit_infMomentIter_le {A : H →ᴬ[ℝ] F} {f : F} {q_star : H} (hq_star : A q_star = f)
    (q₀ : H) (k : ℕ) : quadMisfit A f (infMomentIter A f q₀ k) ≤ (quadLipConst A / 2) *
      ‖infMomentStepVec A f q₀ k‖ ^ 2 * Real.sin (infMomentAngle A f q₀ k) ^ 2 := by
  rcases eq_or_ne (A (infMomentIter A f q₀ k)) f with hAq | hne
  · rw [(quadMisfit_eq_zero_iff A f _).mpr hAq]; positivity [quadLipConst_nonneg A]
  · rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀ k,
    ← mMomentStepVec_eq_infMomentStepVec hq_star le_rfl q₀ k,
      ← sin_mMomentAngle_eq_sin_infMomentAngle hq_star le_rfl hne];
        exact quadMisfit_mMomentIter_le hq_star 1 q₀ k
private lemma quadMisfit_mMomentIter_le_stepVec_sq {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (m : ℕ) (q₀ : H) (k : ℕ) :
    quadMisfit A f (mMomentIter A f m q₀ k) ≤ (quadLipConst A / 2) *
      ‖mMomentStepVec A f m q₀ k‖ ^ 2 :=
  (quadMisfit_mMomentIter_le hq_star m q₀ k).trans (mul_le_of_le_one_right
    (mul_nonneg (div_nonneg (quadLipConst_nonneg A) zero_le_two) (sq_nonneg _))
    (pow_le_one₀ (sin_mMomentAngle_pos hq_star m q₀ k).le (sin_mMomentAngle_le_one m q₀ k)))
/-- Summability of `k ↦ quadMisfit A f (mMomentIter A f m q₀ k)` when `A q_star = f`. -/
theorem summable_quadMisfit_mMomentIter {A : H →ᴬ[ℝ] F} {f : F} {q_star : H} (hq_star : A q_star
  = f)
    (m : ℕ) (q₀ : H) : Summable (fun k ↦ quadMisfit A f (mMomentIter A f m q₀ k)) :=
  Summable.of_nonneg_of_le (fun _ ↦
    quadMisfit_nonneg A f _) (quadMisfit_mMomentIter_le_stepVec_sq hq_star m q₀)
    (by simpa only [mMomentStepVec_def] using (summable_norm_succ_sub_sq_of_minErrorDirStep
      (mMomentIter_succ_eq_minErrorDirStep hq_star m q₀)).mul_left (quadLipConst A / 2))
/-- Series bound `∑' k, J(mMomentIter A f m q₀ k) ≤ (quadLipConst A / 2) * ‖q₀ - q_star‖ ^ 2`. -/
theorem tsum_quadMisfit_mMomentIter_le {A : H →ᴬ[ℝ] F} {f : F} {q_star : H} (hq_star : A q_star =
  f)
    (m : ℕ) (q₀ : H) :
    ∑' k, quadMisfit A f (mMomentIter A f m q₀ k) ≤ (quadLipConst A / 2) * ‖q₀ - q_star‖ ^ 2 := by
  have hstep_sum :=
    summable_norm_succ_sub_sq_of_minErrorDirStep (mMomentIter_succ_eq_minErrorDirStep hq_star m
    q₀)
  have hstep_le :=
    tsum_norm_succ_sub_sq_le_of_minErrorDirStep (mMomentIter_succ_eq_minErrorDirStep hq_star m q₀)
  rw [mMomentIter_zero] at hstep_le
  calc ∑' k, quadMisfit A f (mMomentIter A f m q₀ k)
      ≤ ∑' k, (quadLipConst A / 2) * ‖mMomentStepVec A f m q₀ k‖ ^ 2 :=
        (summable_quadMisfit_mMomentIter hq_star m q₀).tsum_le_tsum
          (quadMisfit_mMomentIter_le_stepVec_sq hq_star m q₀)
          (by simpa only [mMomentStepVec_def] using hstep_sum.mul_left (quadLipConst A / 2))
    _ = (quadLipConst A / 2) * ∑' k, ‖mMomentStepVec A f m q₀ k‖ ^ 2 := tsum_mul_left
    _ ≤ (quadLipConst A / 2) * ‖q₀ - q_star‖ ^ 2 := mul_le_mul_of_nonneg_left
        (by simpa only [mMomentStepVec_def] using hstep_le) (div_nonneg (quadLipConst_nonneg A)
          zero_le_two)
/-- Functional convergence `quadMisfit A f (mMomentIter A f m q₀ k) → 0` when `A q_star = f`. -/
theorem tendsto_quadMisfit_mMomentIter_zero {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (m : ℕ) (q₀ : H) :
    Tendsto (fun k ↦ quadMisfit A f (mMomentIter A f m q₀ k)) atTop (𝓝 0) :=
  (summable_quadMisfit_mMomentIter hq_star m q₀).tendsto_atTop_zero
/-- Running-minimum `o(1 / k)` rate `k * min_{j ≤ k} J(mMomentIter A f m q₀ j) → 0`. -/
theorem tendsto_mul_inf_quadMisfit_mMomentIter_zero {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (m : ℕ) (q₀ : H) : Tendsto (fun k : ℕ ↦ (k : ℝ) *
      (Finset.Iic k).inf' Finset.nonempty_Iic (fun j ↦ quadMisfit A f (mMomentIter A f m q₀ j)))
      atTop (𝓝 0) :=
  tendsto_mul_inf_zero_of_summable (fun _ ↦
    quadMisfit_nonneg A f _) (summable_quadMisfit_mMomentIter hq_star m q₀)
/-- Unconditional infinitely-often superlinear bound `∃ᶠ k : ℕ in atTop, k * J(q_k) < ε`. -/
theorem frequently_mul_quadMisfit_mMomentIter_lt {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (m : ℕ) (q₀ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, (k : ℝ) * quadMisfit A f (mMomentIter A f m q₀ k) < ε :=
  frequently_mul_lt_of_summable (fun _ ↦
    quadMisfit_nonneg A f _) (summable_quadMisfit_mMomentIter hq_star m q₀) hε
/-- Pointwise `o(1 / k)` functional rate `k * J(q_k) → 0` along `mMomentIter` under misfit
monotonicity. -/
theorem tendsto_mul_quadMisfit_mMomentIter_zero_of_antitone {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {m : ℕ} {q₀ : H}
    (hant : Antitone (fun k ↦ quadMisfit A f (mMomentIter A f m q₀ k))) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * quadMisfit A f (mMomentIter A f m q₀ k)) atTop (𝓝 0) := by
  have hinf (k : ℕ) : (Finset.Iic k).inf' Finset.nonempty_Iic
      (fun j ↦ quadMisfit A f (mMomentIter A f m q₀ j)) =
        quadMisfit A f (mMomentIter A f m q₀ k) :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_Iic.mpr le_rfl))
      (Finset.le_inf' Finset.nonempty_Iic _ fun j hj ↦ hant (Finset.mem_Iic.mp hj))
  simpa only [hinf] using tendsto_mul_inf_quadMisfit_mMomentIter_zero hq_star m q₀
/-- Pointwise `o(1 / k)` functional rate `k * J(q_k) → 0` along `mMomentIter` under step-norm
monotonicity. -/
theorem tendsto_mul_quadMisfit_mMomentIter_zero_of_antitone_stepVec {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) {m : ℕ} {q₀ : H}
    (hant : Antitone (fun k ↦ ‖mMomentStepVec A f m q₀ k‖)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * quadMisfit A f (mMomentIter A f m q₀ k)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k : ℕ ↦ (quadLipConst A / 2) *
      (Real.sqrt (k : ℝ) * ‖mMomentStepVec A f m q₀ k‖) ^ 2) atTop (𝓝 0) := by
    simpa only [mMomentStepVec_def, zero_pow two_ne_zero, mul_zero] using
      ((tendsto_sqrt_mul_norm_succ_sub_zero_of_minErrorDirStep_of_antitone
        (mMomentIter_succ_eq_minErrorDirStep hq_star m q₀)
        (by simpa only [mMomentStepVec_def] using hant)).pow 2).const_mul (quadLipConst A / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
    (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (quadMisfit_nonneg A f _)) fun k ↦ ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), ← mul_assoc, mul_comm (quadLipConst A / 2),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (quadMisfit_mMomentIter_le_stepVec_sq hq_star m q₀ k)
    (Nat.cast_nonneg k)
/-- Unconditional pointwise `o(1 / k)` rate `k * J(mMomentIter A f 0 q₀ k) → 0` at `m = 0`. -/
theorem tendsto_mul_quadMisfit_mMomentIter_zero_param {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * quadMisfit A f (mMomentIter A f 0 q₀ k)) atTop (𝓝 0) := by
  simp_rw [mMomentIter_zero_param A f q₀];
    exact tendsto_mul_quadMisfit_zeroMomentIter_zero hq_star q₀
/-- Summability of `k ↦ quadMisfit A f (infMomentIter A f q₀ k)` when `A q_star = f`. -/
theorem summable_quadMisfit_infMomentIter {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) : Summable (fun k ↦
      quadMisfit A f (infMomentIter A f q₀ k)) := by
  simp_rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀];
    exact summable_quadMisfit_mMomentIter hq_star 1 q₀
/-- Series bound `∑' k, J(infMomentIter A f q₀ k) ≤ (quadLipConst A / 2) * ‖q₀ - q_star‖ ^ 2`. -/
theorem tsum_quadMisfit_infMomentIter_le {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) :
    ∑' k, quadMisfit A f (infMomentIter A f q₀ k) ≤ (quadLipConst A / 2) * ‖q₀ - q_star‖ ^ 2 := by
  simp_rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀];
    exact tsum_quadMisfit_mMomentIter_le hq_star 1 q₀
/-- Functional convergence `quadMisfit A f (infMomentIter A f q₀ k) → 0` when `A q_star = f`. -/
theorem tendsto_quadMisfit_infMomentIter_zero {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) : Tendsto (fun k ↦
      quadMisfit A f (infMomentIter A f q₀ k)) atTop (𝓝 0) := by
  simp_rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀];
    exact tendsto_quadMisfit_mMomentIter_zero hq_star 1 q₀
/-- Unconditional running-minimum `o(1 / k)` functional rate along `infMomentIter`. -/
theorem tendsto_mul_inf_quadMisfit_infMomentIter_zero {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) : Tendsto (fun k : ℕ ↦ (k : ℝ) *
      (Finset.Iic k).inf' Finset.nonempty_Iic (fun j ↦
        quadMisfit A f (infMomentIter A f q₀ j))) atTop (𝓝 0) := by
  simp_rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀]
  exact tendsto_mul_inf_quadMisfit_mMomentIter_zero hq_star 1 q₀
/-- Unconditional infinitely-often bound `∃ᶠ k : ℕ in atTop, k * J(infMomentIter A f q₀ k) < ε`.
-/
theorem frequently_mul_quadMisfit_infMomentIter_lt {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, (k : ℝ) * quadMisfit A f (infMomentIter A f q₀ k) < ε := by
  simp_rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀]
  exact frequently_mul_quadMisfit_mMomentIter_lt hq_star 1 q₀ hε
/-- Pointwise `o(1 / k)` functional rate along `infMomentIter` under misfit monotonicity. -/
theorem tendsto_mul_quadMisfit_infMomentIter_zero_of_antitone {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {q₀ : H} (hant : Antitone (fun k ↦
      quadMisfit A f (infMomentIter A f q₀ k))) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * quadMisfit A f (infMomentIter A f q₀ k)) atTop (𝓝 0) := by
  simp_rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀] at hant ⊢
  exact tendsto_mul_quadMisfit_mMomentIter_zero_of_antitone hq_star hant
/-- Pointwise `o(1 / k)` functional rate along `infMomentIter` under step-norm monotonicity. -/
theorem tendsto_mul_quadMisfit_infMomentIter_zero_of_antitone_stepVec {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) {q₀ : H} (hant : Antitone (fun k ↦
      ‖infMomentStepVec A f q₀ k‖)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * quadMisfit A f (infMomentIter A f q₀ k)) atTop (𝓝 0) := by
  simp_rw [← mMomentStepVec_eq_infMomentStepVec hq_star le_rfl q₀] at hant
  simp_rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀]
  exact tendsto_mul_quadMisfit_mMomentIter_zero_of_antitone_stepVec hq_star hant
end Theorem4FunctionalRates

/-! ### 7. Section 4, Theorem 5 (Strong Convexity) and Theorem 6 (Arbitrarily Slow Convergence) -/
section Theorem5AndTheorem6
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Angle-refined per-step contraction
`‖q_{k + 1} - q_star‖ ^ 2 ≤ (1 - μ / (L * sin² φ_k)) * ‖q_k - q_star‖ ^ 2` for `mMomentIter` under
`μ`-strong convexity when `A q_star = f`. -/
theorem norm_mMomentIter_succ_sub_sq_le_of_strongConvexOn {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star =
      f) {μ : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn Set.univ μ (quadMisfit A f))
    (m : ℕ) (q₀ : H) (k : ℕ) : ‖mMomentIter A f m q₀ (k + 1) - q_star‖ ^ 2 ≤
      (1 - μ / (quadLipConst A * Real.sin (mMomentAngle A f m q₀ k) ^ 2)) *
        ‖mMomentIter A f m q₀ k - q_star‖ ^ 2 := by
  set q_k := mMomentIter A f m q₀ k; rcases eq_or_ne q_k q_star with hqk | hne
  · simp [show mMomentIter A f m q₀ (k + 1) = q_star by rw [mMomentIter_succ,
      show mMomentIter A f m q₀ k = q_k from rfl,
        (quadMisfit_eq_zero_iff A f q_k).mpr (hqk ▸ hq_star),
      mul_zero, zero_div, zero_smul, add_zero, hqk], hqk]
  · have hq_pos : 0 < ‖q_k - q_star‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hlow := half_mul_norm_sub_sq_le_quadMisfit_of_strongConvexOn hq_star hstrong q_k
    have hup := quadMisfit_mMomentIter_le hq_star m q₀ k
    have hsin_pos : 0 < Real.sin (mMomentAngle A f m q₀ k) ^ 2 :=
      sq_pos_of_pos (sin_mMomentAngle_pos hq_star m q₀ k)
    have hL_pos : 0 < quadLipConst A := by
      by_contra hL_le; push Not at hL_le
      rw [le_antisymm hL_le (quadLipConst_nonneg A), zero_div, zero_mul, zero_mul] at hup
      linarith [show quadMisfit A f (mMomentIter A f m q₀ k) = quadMisfit A f q_k from rfl,
        (by positivity : 0 < (1 / 2 : ℝ) * μ * ‖q_k - q_star‖ ^ 2)]
    have hstep_ge : (μ / (quadLipConst A * Real.sin (mMomentAngle A f m q₀ k) ^ 2)) *
      ‖q_k - q_star‖ ^ 2 ≤
        ‖mMomentStepVec A f m q₀ k‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hL_pos hsin_pos)]
      linarith [show quadMisfit A f (mMomentIter A f m q₀ k) = quadMisfit A f q_k from rfl]
    rw [show ‖mMomentIter A f m q₀ (k + 1) - q_star‖ ^ 2 =
      ‖q_k - q_star‖ ^ 2 - ‖mMomentStepVec A f m q₀ k‖ ^ 2 by
      rw [mMomentStepVec_def, mMomentIter_succ_eq_minErrorDirStep hq_star m q₀ k,
        norm_minErrorDirStep_sub_sq]]
    linarith
/-- Sharpness `1 - μ / (L * sin² φ_k) ≤ 1 - μ / L` when `A q_star = f` and `0 ≤ μ`. -/
theorem one_sub_div_mul_sin_mMomentAngle_sq_le {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) {μ : ℝ} (hμ : 0 ≤ μ) (m : ℕ) (q₀ : H) (k : ℕ) :
    1 - μ / (quadLipConst A * Real.sin (mMomentAngle A f m q₀ k) ^ 2) ≤ 1 - μ / quadLipConst A :=
      by
  rcases eq_or_lt_of_le (quadLipConst_nonneg A) with hL0 | hL_pos; · simp [← hL0]
  have hsin_pos : 0 < Real.sin (mMomentAngle A f m q₀ k) ^ 2 :=
    sq_pos_of_pos (sin_mMomentAngle_pos hq_star m q₀ k)
  linarith [div_le_div_of_nonneg_left hμ (mul_pos hL_pos hsin_pos) (mul_le_of_le_one_right
    hL_pos.le
    (pow_le_one₀ (sin_mMomentAngle_pos hq_star m q₀ k).le (sin_mMomentAngle_le_one m q₀ k)))]
/-- Global `k`-step geometric contraction
`‖mMomentIter A f m q₀ k - q_star‖ ^ 2 ≤ (1 - μ / L) ^ k * ‖q₀ - q_star‖ ^ 2` under `μ`-strong
convexity when `A q_star = f`. -/
theorem norm_mMomentIter_sub_sq_le_pow_of_strongConvexOn {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star =
      f) {μ : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn Set.univ μ (quadMisfit A f))
    (m : ℕ) (q₀ : H) (k : ℕ) :
    ‖mMomentIter A f m q₀ k - q_star‖ ^ 2 ≤ (1 - μ / quadLipConst A) ^ k * ‖q₀ - q_star‖ ^ 2 := by
  rcases eq_or_ne q₀ q_star with rfl | hne
  · rw [mMomentIter_eq_of_apply_eq_le (by simpa using hq_star) (Nat.zero_le k)]; simp
  · have hnonneg : 0 ≤ 1 - μ / quadLipConst A := nonneg_of_mul_nonneg_left
      ((sq_nonneg _).trans (norm_zeroMomentStep_sub_sq_le_of_strongConvexOn hq_star hμ hstrong
        q₀))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    induction k with | zero => simp | succ k ih =>
      calc ‖mMomentIter A f m q₀ (k + 1) - q_star‖ ^ 2
          ≤ (1 - μ / quadLipConst A) * ‖mMomentIter A f m q₀ k - q_star‖ ^ 2 :=
            (norm_mMomentIter_succ_sub_sq_le_of_strongConvexOn hq_star hμ hstrong m q₀ k).trans
              (mul_le_mul_of_nonneg_right (one_sub_div_mul_sin_mMomentAngle_sq_le hq_star hμ.le m
                q₀ k) (sq_nonneg _))
        _ ≤ (1 - μ / quadLipConst A) * ((1 - μ / quadLipConst A) ^ k * ‖q₀ - q_star‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih hnonneg
        _ = (1 - μ / quadLipConst A) ^ (k + 1) * ‖q₀ - q_star‖ ^ 2 := by rw [pow_succ']; ring
/-- Angle-refined per-step contraction
`‖q_{k + 1} - q_star‖ ^ 2 ≤ (1 - μ / (L * sin² φ_k)) * ‖q_k - q_star‖ ^ 2` for `infMomentIter`. -/
theorem norm_infMomentIter_succ_sub_sq_le_of_strongConvexOn {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star =
      f) {μ : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn Set.univ μ (quadMisfit A f))
    (q₀ : H) (k : ℕ) : ‖infMomentIter A f q₀ (k + 1) - q_star‖ ^ 2 ≤
      (1 - μ / (quadLipConst A * Real.sin (infMomentAngle A f q₀ k) ^ 2)) *
        ‖infMomentIter A f q₀ k - q_star‖ ^ 2 := by
  rcases eq_or_ne (A (infMomentIter A f q₀ k)) f with hAq | hne
  · have hqk : infMomentIter A f q₀ k = q_star := by
      by_contra hne_q
      have hlow :=
        half_mul_norm_sub_sq_le_quadMisfit_of_strongConvexOn hq_star hstrong (infMomentIter A f
        q₀ k)
      rw [(quadMisfit_eq_zero_iff A f _).mpr hAq] at hlow
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_q))]
    simp [infMomentIter_eq_of_apply_eq hAq (Nat.le_succ k), hqk]
  · rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀ (k + 1),
    ← mMomentIter_eq_infMomentIter hq_star le_rfl q₀ k,
      ← sin_mMomentAngle_eq_sin_infMomentAngle hq_star le_rfl hne]
    exact norm_mMomentIter_succ_sub_sq_le_of_strongConvexOn hq_star hμ hstrong 1 q₀ k
/-- Global `k`-step geometric contraction
`‖infMomentIter A f q₀ k - q_star‖ ^ 2 ≤ (1 - μ / L) ^ k * ‖q₀ - q_star‖ ^ 2` under `μ`-strong
convexity when `A q_star = f`. -/
theorem norm_infMomentIter_sub_sq_le_pow_of_strongConvexOn {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star =
      f) {μ : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn Set.univ μ (quadMisfit A f))
    (q₀ : H) (k : ℕ) :
    ‖infMomentIter A f q₀ k - q_star‖ ^ 2 ≤ (1 - μ / quadLipConst A) ^ k * ‖q₀ - q_star‖ ^ 2 := by
  rw [← mMomentIter_eq_infMomentIter hq_star le_rfl q₀ k]
  exact norm_mMomentIter_sub_sq_le_pow_of_strongConvexOn hq_star hμ hstrong 1 q₀ k
/-- Arbitrarily slow convergence of `infMomentIter` on infinite-dimensional `H` for injective
compact `A.contLinear` with `A q_star = f`. -/
theorem exists_init_norm_sub_eq_one_lt_norm_infMomentIter_sub_sq {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) (hinf : ¬ FiniteDimensional ℝ H)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (N : ℕ) :
    ∃ q₀ : H, ‖q₀ - q_star‖ = 1 ∧ ε < ‖infMomentIter A f q₀ N - q_star‖ ^ 2 :=
  let ⟨q₀, hnorm, hk⟩ := exists_init_norm_sub_eq_one_forall_mem_quadKrylovSubspace_lt_norm_sub_sq
    hq_star hinj hcomp hinf hε0 hε1 N
  ⟨q₀, hnorm, hk _ (infMomentIter_sub_mem_quadKrylovSubspace A f q₀ N)⟩
/-- Hadamard ill-posedness form of arbitrarily slow convergence for `infMomentIter`. -/
theorem exists_init_lt_norm_infMomentIter_sub_sq_of_not_antilipschitz {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) (hill : ¬ ∃ K : ℝ≥0,
      AntilipschitzWith K A.contLinear)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (N : ℕ) :
    ∃ q₀ : H, ‖q₀ - q_star‖ = 1 ∧ ε < ‖infMomentIter A f q₀ N - q_star‖ ^ 2 :=
  exists_init_norm_sub_eq_one_lt_norm_infMomentIter_sub_sq hq_star hinj hcomp
    ((not_finiteDimensional_iff_not_antilipschitz_of_isCompactOperator hinj hcomp).mpr hill) hε0
      hε1 N
/-- Arbitrarily slow convergence of `mMomentIter` simultaneously across all `m : ℕ` on
infinite-dimensional `H` for injective compact `A.contLinear` with `A q_star = f`. -/
theorem exists_init_norm_sub_eq_one_lt_norm_mMomentIter_sub_sq {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) (hinf : ¬ FiniteDimensional ℝ H)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (N : ℕ) :
    ∃ q₀ : H, ‖q₀ - q_star‖ = 1 ∧ ∀ m : ℕ, ε < ‖mMomentIter A f m q₀ N - q_star‖ ^ 2 :=
  let ⟨q₀, hnorm, hk⟩ := exists_init_norm_sub_eq_one_forall_mem_quadKrylovSubspace_lt_norm_sub_sq
    hq_star hinj hcomp hinf hε0 hε1 N
  ⟨q₀, hnorm, fun m ↦ hk _ (mMomentIter_sub_mem_quadKrylovSubspace A f m q₀ N)⟩
/-- Hadamard ill-posedness form of arbitrarily slow convergence for `mMomentIter` across all `m`.
-/
theorem exists_init_lt_norm_mMomentIter_sub_sq_of_not_antilipschitz {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) (hill : ¬ ∃ K : ℝ≥0,
      AntilipschitzWith K A.contLinear)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (N : ℕ) :
    ∃ q₀ : H, ‖q₀ - q_star‖ = 1 ∧ ∀ m : ℕ, ε < ‖mMomentIter A f m q₀ N - q_star‖ ^ 2 :=
  exists_init_norm_sub_eq_one_lt_norm_mMomentIter_sub_sq hq_star hinj hcomp
    ((not_finiteDimensional_iff_not_antilipschitz_of_isCompactOperator hinj hcomp).mpr hill) hε0
      hε1 N
end Theorem5AndTheorem6

end Papers.arxiv_2506_04866
