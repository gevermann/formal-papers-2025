module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19666.ComparisonFLSQR
public import Papers.arxiv_2506_19666.EquivalenceFCGLS

import Mathlib.Analysis.Matrix.PosDef
import Papers.arxiv_2506_19666.FastFlexibleGKOrthogonality

/-!
# Counterexample to Two-Condition Necessity for Two-Step Span Equality (Section 4.1)

Formalization of an invertible $3 \times 3$ counterexample to the converse assertion on line 499 of
Section 4.1 of Eva Mikušová and Iveta Hnětynková, "Fast Flexible LSQR with a Hybrid Variant for
Efficient Large-Scale Regularization" (`arXiv:2506.19666v1`):

* `exists_fgk_ffgk_span_two_eq_without_cond` exhibits an invertible matrix
  $A \in \mathbb{R}^{3 \times 3}$ ($\det A = 252 / 5$), $b = e_0$, $x_0 = 0$, and varying
  positive-definite diagonal preconditioners $M_0 = \mathrm{diag}(1, 2/5, 1) \neq I_3 = M_1$
  satisfying 2-step non-breakdown for FFGK, FGK, and FCGLS such that neither
  $\beta_1 v_0 = \tilde{t}_{0,1} \tilde{v}_0$ nor $M_1^{-1} v_0 \in \mathrm{span}\{z_0\}$ holds,
  yet $M_1^{-1} A^T u_1 \in \mathrm{span}\{z_0, M_1^{-1} v_0\}$, so
  $\mathrm{span}\{z_0, z_1\} = \mathrm{span}\{\tilde{z}_0, \tilde{z}_1\}$ and
  `faflsqrIterate A b x₀ M 2 = flsqrIterate A b x₀ M 2`.

## Main declarations

* `Papers.«arxiv-2506.19666».exists_fgk_ffgk_span_two_eq_without_cond`.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 4.1 (line 499).

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

section SpanCounterexample

private noncomputable def counterA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 0
    | 1, 0 => 7 | 1, 1 => 0 | 1, 2 => 4
    | 2, 0 => 0 | 2, 1 => 14 / 5 | 2, 2 => -3

private noncomputable def counterB : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

private noncomputable def counterM0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i : Fin 3 ↦ match i with | 0 => 1 | 1 => 2 / 5 | 2 => 1)

private noncomputable def counterM (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if k = 0 then counterM0 else 1

private lemma counterM_posDef (k : ℕ) : (counterM k).PosDef := by
  by_cases hk : k = 0
  · simp only [counterM, hk, ↓reduceIte, counterM0]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  · simpa [counterM, hk] using Matrix.PosDef.one

private lemma counterM0_inv :
    counterM0⁻¹ =
      Matrix.diagonal (fun i : Fin 3 ↦ match i with | 0 => (1 : ℝ) | 1 => 5 / 2 | 2 => 1) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [counterM0, Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; fin_cases i <;> norm_num
  · rfl

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs]

private lemma norm_eq_of_sq {E : Type*} [SeminormedAddCommGroup E] {v : E} {c : ℝ}
    (hc : 0 ≤ c) (hsq : ‖v‖ ^ 2 = c ^ 2) : ‖v‖ = c :=
  (sq_eq_sq₀ (norm_nonneg v) hc).mp hsq

private lemma diag_lin_apply (d : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ((Matrix.diagonal d).toEuclideanLin v) i = d i * v i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

private lemma span_fin_two_eq_pair {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ → V) :
    Submodule.span ℝ (Set.range fun j : Fin 2 ↦ f j) = Submodule.span ℝ {f 0, f 1} := by
  congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]

private lemma counterA_apply (x : EuclideanSpace ℝ (Fin 3)) :
    (counterA.toEuclideanLin x) 0 = 3 * x 0 + 4 * x 1 ∧
      (counterA.toEuclideanLin x) 1 = 7 * x 0 + 4 * x 2 ∧
      (counterA.toEuclideanLin x) 2 = (14 / 5) * x 1 - 3 * x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, counterA]; ring

private lemma counterAT_apply (u : EuclideanSpace ℝ (Fin 3)) :
    (counterAᵀ.toEuclideanLin u) 0 = 3 * u 0 + 7 * u 1 ∧
      (counterAᵀ.toEuclideanLin u) 1 = 4 * u 0 + (14 / 5) * u 2 ∧
      (counterAᵀ.toEuclideanLin u) 2 = 4 * u 1 - 3 * u 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, counterA, Function.swap]; ring

private lemma sub_sum_ne_zero_of_lin {α β : ℝ}
    {u₀ u₁ az : EuclideanSpace ℝ (Fin 3)} (c₀ c₁ : ℝ)
    (hu₀ : α * u₀ 1 - β * u₀ 2 = 0) (hu₁ : α * u₁ 1 - β * u₁ 2 = 0)
    (haz : α * az 1 - β * az 2 ≠ 0) :
    az - (c₀ • u₀ + c₁ • u₁) ≠ 0 := by
  intro h0
  have hsub := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ α * v 1 - β * v 2) h0
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hsub
  apply haz; linear_combination hsub + c₀ * hu₀ + c₁ * hu₁

private lemma counter_step0 :
    ffgkBeta counterA counterB 0 counterM 0 = 1 ∧
      (ffgkU counterA counterB 0 counterM 0) 0 = 1 ∧
      (ffgkU counterA counterB 0 counterM 0) 1 = 0 ∧
      (ffgkU counterA counterB 0 counterM 0) 2 = 0 ∧
      (ffgkVRaw counterA counterB 0 counterM 0) 0 = 3 ∧
      (ffgkVRaw counterA counterB 0 counterM 0) 1 = 4 ∧
      (ffgkVRaw counterA counterB 0 counterM 0) 2 = 0 ∧
      ffgkAlpha counterA counterB 0 counterM 0 = 7 ∧
      (ffgkV counterA counterB 0 counterM 0) 0 = 3 / 7 ∧
      (ffgkV counterA counterB 0 counterM 0) 1 = 4 / 7 ∧
      (ffgkV counterA counterB 0 counterM 0) 2 = 0 ∧
      (ffgkZ counterA counterB 0 counterM 0) 0 = 3 / 7 ∧
      (ffgkZ counterA counterB 0 counterM 0) 1 = 10 / 7 ∧
      (ffgkZ counterA counterB 0 counterM 0) 2 = 0 := by
  have hβ0 : ffgkBeta counterA counterB 0 counterM 0 = 1 := by
    rw [ffgkBeta_zero, map_zero, sub_zero]; simp [counterB]
  have hu0_eq : ffgkU counterA counterB 0 counterM 0 = counterB := by
    rw [ffgkU_zero, hβ0, map_zero, sub_zero, inv_one, one_smul]
  have hu0 : (ffgkU counterA counterB 0 counterM 0) 0 = 1 ∧
      (ffgkU counterA counterB 0 counterM 0) 1 = 0 ∧
      (ffgkU counterA counterB 0 counterM 0) 2 = 0 := by
    rw [hu0_eq]; simp [counterB]
  have hvr0 : (ffgkVRaw counterA counterB 0 counterM 0) 0 = 3 ∧
      (ffgkVRaw counterA counterB 0 counterM 0) 1 = 4 ∧
      (ffgkVRaw counterA counterB 0 counterM 0) 2 = 0 := by
    rw [ffgkVRaw_zero, hu0_eq]; simpa [counterB] using counterAT_apply counterB
  have hM0_inv : (counterM 0)⁻¹ =
      Matrix.diagonal (fun i : Fin 3 ↦ match i with | 0 => (1 : ℝ) | 1 => 5 / 2 | 2 => 1) := by
    simpa [counterM] using counterM0_inv
  have hα0 : ffgkAlpha counterA counterB 0 counterM 0 = 7 := by
    have hsq : ⟪(counterM 0)⁻¹.toEuclideanLin (ffgkVRaw counterA counterB 0 counterM 0),
        ffgkVRaw counterA counterB 0 counterM 0⟫_ℝ = 7 ^ 2 := by
      rw [hM0_inv, inner_fin3, diag_lin_apply, diag_lin_apply, diag_lin_apply,
        hvr0.1, hvr0.2.1, hvr0.2.2]; norm_num
    rw [ffgkAlpha_eq, hsq, Real.sqrt_sq (by norm_num)]
  have hv0 : (ffgkV counterA counterB 0 counterM 0) 0 = 3 / 7 ∧
      (ffgkV counterA counterB 0 counterM 0) 1 = 4 / 7 ∧
      (ffgkV counterA counterB 0 counterM 0) 2 = 0 := by
    rw [ffgkV_eq, hα0]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [PiLp.smul_apply, smul_eq_mul, hvr0.1, hvr0.2.1, hvr0.2.2] <;> norm_num
  have hz0 : (ffgkZ counterA counterB 0 counterM 0) 0 = 3 / 7 ∧
      (ffgkZ counterA counterB 0 counterM 0) 1 = 10 / 7 ∧
      (ffgkZ counterA counterB 0 counterM 0) 2 = 0 := by
    rw [ffgkZ_eq, hM0_inv]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [diag_lin_apply, hv0.1, hv0.2.1, hv0.2.2] <;> norm_num
  exact ⟨hβ0, hu0.1, hu0.2.1, hu0.2.2, hvr0.1, hvr0.2.1, hvr0.2.2, hα0,
    hv0.1, hv0.2.1, hv0.2.2, hz0.1, hz0.2.1, hz0.2.2⟩

private lemma counter_step1 :
    ffgkBeta counterA counterB 0 counterM 1 = 5 ∧
      (ffgkU counterA counterB 0 counterM 1) 0 = 0 ∧
      (ffgkU counterA counterB 0 counterM 1) 1 = 3 / 5 ∧
      (ffgkU counterA counterB 0 counterM 1) 2 = 4 / 5 ∧
      (counterAᵀ.toEuclideanLin (ffgkU counterA counterB 0 counterM 1)) 0 = 21 / 5 ∧
      (counterAᵀ.toEuclideanLin (ffgkU counterA counterB 0 counterM 1)) 1 = 56 / 25 ∧
      (counterAᵀ.toEuclideanLin (ffgkU counterA counterB 0 counterM 1)) 2 = 0 ∧
      (ffgkVRaw counterA counterB 0 counterM 1) 0 = 72 / 35 ∧
      (ffgkVRaw counterA counterB 0 counterM 1) 1 = -108 / 175 ∧
      (ffgkVRaw counterA counterB 0 counterM 1) 2 = 0 ∧
      fgkTDiag counterA counterB 0 counterM 0 = 5 ∧
      (fgkV counterA counterB 0 counterM 0) 0 = 3 / 5 ∧
      fgkTCoeff counterA counterB 0 counterM 0 1 = 539 / 125 ∧
      (fgkVRaw counterA counterB 0 counterM 1) 0 = 1008 / 625 ∧
      (fgkVRaw counterA counterB 0 counterM 1) 1 = -756 / 625 ∧
      (fgkVRaw counterA counterB 0 counterM 1) 2 = 0 := by
  obtain ⟨_, hu0_0, hu0_1, hu0_2, hvr0_0, hvr0_1, hvr0_2, _,
    hv0_0, hv0_1, hv0_2, hz0_0, hz0_1, hz0_2⟩ := counter_step0
  have hAz0 := counterA_apply (ffgkZ counterA counterB 0 counterM 0)
  have hn00 : ffgkNCoeff counterA counterB 0 counterM 0 0 = 7 := by
    rw [ffgkNCoeff_def, inner_fin3, hAz0.1, hz0_0, hz0_1, hu0_0, hu0_1, hu0_2]; norm_num
  have hur1 : (ffgkURaw counterA counterB 0 counterM 1) 0 = 0 ∧
      (ffgkURaw counterA counterB 0 counterM 1) 1 = 3 ∧
      (ffgkURaw counterA counterB 0 counterM 1) 2 = 4 := by
    rw [ffgkURaw_succ, Fin.sum_univ_one, Fin.val_zero, hn00]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · linarith [hAz0.1, hz0_0, hz0_1, hu0_0]
    · linarith [hAz0.2.1, hz0_0, hz0_2, hu0_1]
    · linarith [hAz0.2.2, hz0_1, hz0_2, hu0_2]
  have hβ1 : ffgkBeta counterA counterB 0 counterM 1 = 5 := by
    rw [ffgkBeta_succ]
    refine norm_eq_of_sq (by norm_num) ?_
    rw [norm_sq_fin3, hur1.1, hur1.2.1, hur1.2.2]; norm_num
  have hu1 : (ffgkU counterA counterB 0 counterM 1) 0 = 0 ∧
      (ffgkU counterA counterB 0 counterM 1) 1 = 3 / 5 ∧
      (ffgkU counterA counterB 0 counterM 1) 2 = 4 / 5 := by
    rw [ffgkU_succ, hβ1]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [PiLp.smul_apply, smul_eq_mul, hur1.1, hur1.2.1, hur1.2.2] <;> norm_num
  have hAT := counterAT_apply (ffgkU counterA counterB 0 counterM 1)
  have hATu1 : (counterAᵀ.toEuclideanLin (ffgkU counterA counterB 0 counterM 1)) 0 = 21 / 5 ∧
      (counterAᵀ.toEuclideanLin (ffgkU counterA counterB 0 counterM 1)) 1 = 56 / 25 ∧
      (counterAᵀ.toEuclideanLin (ffgkU counterA counterB 0 counterM 1)) 2 = 0 :=
    ⟨by linarith [hAT.1, hu1.1, hu1.2.1], by linarith [hAT.2.1, hu1.1, hu1.2.2],
      by linarith [hAT.2.2, hu1.2.1, hu1.2.2]⟩
  have hvr1 : (ffgkVRaw counterA counterB 0 counterM 1) 0 = 72 / 35 ∧
      (ffgkVRaw counterA counterB 0 counterM 1) 1 = -108 / 175 ∧
      (ffgkVRaw counterA counterB 0 counterM 1) 2 = 0 := by
    rw [ffgkVRaw_succ, hβ1]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · linarith [hATu1.1, hv0_0]
    · linarith [hATu1.2.1, hv0_1]
    · linarith [hATu1.2.2, hv0_2]
  have ht0 : fgkTDiag counterA counterB 0 counterM 0 = 5 := by
    rw [fgkTDiag_eq, ← ffgkVRaw_zero_eq_fgkVRaw_zero]
    refine norm_eq_of_sq (by norm_num) ?_
    rw [norm_sq_fin3, hvr0_0, hvr0_1, hvr0_2]; norm_num
  have hvg0 : (fgkV counterA counterB 0 counterM 0) 0 = 3 / 5 ∧
      (fgkV counterA counterB 0 counterM 0) 1 = 4 / 5 ∧
      (fgkV counterA counterB 0 counterM 0) 2 = 0 := by
    rw [fgkV_eq, ht0, ← ffgkVRaw_zero_eq_fgkVRaw_zero]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [PiLp.smul_apply, smul_eq_mul, hvr0_0, hvr0_1, hvr0_2] <;> norm_num
  have ht01 : fgkTCoeff counterA counterB 0 counterM 0 1 = 539 / 125 := by
    rw [fgkTCoeff_def, ← ffgkU_one_eq_fgkU_one counterA counterB 0 counterM (counterM_posDef 0),
      inner_fin3, hATu1.1, hATu1.2.1, hATu1.2.2, hvg0.1, hvg0.2.1, hvg0.2.2]; norm_num
  have hvg1 : (fgkVRaw counterA counterB 0 counterM 1) 0 = 1008 / 625 ∧
      (fgkVRaw counterA counterB 0 counterM 1) 1 = -756 / 625 ∧
      (fgkVRaw counterA counterB 0 counterM 1) 2 = 0 := by
    rw [fgkVRaw_eq, Fin.sum_univ_one, Fin.val_zero, ht01,
      ← ffgkU_one_eq_fgkU_one counterA counterB 0 counterM (counterM_posDef 0)]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · linarith [hATu1.1, hvg0.1]
    · linarith [hATu1.2.1, hvg0.2.1]
    · linarith [hATu1.2.2, hvg0.2.2]
  exact ⟨hβ1, hu1.1, hu1.2.1, hu1.2.2, hATu1.1, hATu1.2.1, hATu1.2.2,
    hvr1.1, hvr1.2.1, hvr1.2.2, ht0, hvg0.1, ht01, hvg1.1, hvg1.2.1, hvg1.2.2⟩

private lemma counter_noBreakdown :
    FFGKNoBreakdown counterA counterB 0 counterM 2 ∧
      FGKNoBreakdown counterA counterB 0 counterM 2 := by
  obtain ⟨hβ0_eq, _, hu0_1, hu0_2, _, _, _, hα0_eq, _, _, _, _, _, _⟩ := counter_step0
  obtain ⟨hβ1_eq, _, hu1_1, hu1_2, _, _, _, hvr1_0, hvr1_1, hvr1_2,
    ht0_eq, _, _, hvg1_0, hvg1_1, hvg1_2⟩ := counter_step1
  have hβ0 : 0 < ffgkBeta counterA counterB 0 counterM 0 := by rw [hβ0_eq]; norm_num
  have hβ1 : 0 < ffgkBeta counterA counterB 0 counterM 1 := by rw [hβ1_eq]; norm_num
  have hα0 : 0 < ffgkAlpha counterA counterB 0 counterM 0 := by rw [hα0_eq]; norm_num
  have hα1 : 0 < ffgkAlpha counterA counterB 0 counterM 1 :=
    (ffgkAlpha_pos_iff_vRaw_ne_zero counterA counterB 0 counterM
      (counterM_posDef 1)).mpr fun h0 ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      rw [hvr1_0] at hc; norm_num at hc
  have ht0 : 0 < fgkTDiag counterA counterB 0 counterM 0 := by rw [ht0_eq]; norm_num
  have ht1 : 0 < fgkTDiag counterA counterB 0 counterM 1 := by
    rw [fgkTDiag_eq, norm_pos_iff]; intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    rw [hvg1_0] at hc; norm_num at hc
  have hM1_inv : (counterM 1)⁻¹ = 1 := by simp [counterM]
  have hu0_orth : 4 * (ffgkU counterA counterB 0 counterM 0) 1 -
      3 * (ffgkU counterA counterB 0 counterM 0) 2 = 0 := by linarith
  have hu1_orth : 4 * (ffgkU counterA counterB 0 counterM 1) 1 -
      3 * (ffgkU counterA counterB 0 counterM 1) 2 = 0 := by linarith
  have hβ2 : 0 < ffgkBeta counterA counterB 0 counterM 2 := by
    rw [ffgkBeta_succ, norm_pos_iff, ffgkURaw_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    refine sub_sum_ne_zero_of_lin _ _ hu0_orth hu1_orth ?_
    have hz1 : ffgkZ counterA counterB 0 counterM 1 =
        (ffgkAlpha counterA counterB 0 counterM 1)⁻¹ •
          ffgkVRaw counterA counterB 0 counterM 1 := by
      rw [ffgkZ_eq, ffgkV_eq, hM1_inv, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hAz := counterA_apply (ffgkZ counterA counterB 0 counterM 1)
    rw [hAz.2.1, hAz.2.2, hz1]
    simp only [PiLp.smul_apply, smul_eq_mul, hvr1_0, hvr1_1, hvr1_2]
    have hval : 4 * (7 * ((ffgkAlpha counterA counterB 0 counterM 1)⁻¹ * (72 / 35)) +
          4 * ((ffgkAlpha counterA counterB 0 counterM 1)⁻¹ * 0)) -
        3 * (14 / 5 * ((ffgkAlpha counterA counterB 0 counterM 1)⁻¹ * (-108 / 175)) -
          3 * ((ffgkAlpha counterA counterB 0 counterM 1)⁻¹ * 0)) =
        (ffgkAlpha counterA counterB 0 counterM 1)⁻¹ * (54936 / 875) := by ring
    rw [hval]; exact mul_ne_zero (inv_ne_zero hα1.ne') (by norm_num)
  have hn1 : 0 < fgkNSubdiag counterA counterB 0 counterM 1 := by
    rw [fgkNSubdiag_eq, norm_pos_iff, fgkURaw_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      ← ffgkU_zero_eq_fgkU_zero counterA counterB 0 counterM,
      ← ffgkU_one_eq_fgkU_one counterA counterB 0 counterM (counterM_posDef 0)]
    refine sub_sum_ne_zero_of_lin _ _ hu0_orth hu1_orth ?_
    have hz1 : fgkZ counterA counterB 0 counterM 1 =
        (fgkTDiag counterA counterB 0 counterM 1)⁻¹ •
          fgkVRaw counterA counterB 0 counterM 1 := by
      rw [fgkZ_eq, fgkV_eq, hM1_inv, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hAz := counterA_apply (fgkZ counterA counterB 0 counterM 1)
    rw [hAz.2.1, hAz.2.2, hz1]
    simp only [PiLp.smul_apply, smul_eq_mul, hvg1_0, hvg1_1, hvg1_2]
    have hval : 4 * (7 * ((fgkTDiag counterA counterB 0 counterM 1)⁻¹ * (1008 / 625)) +
          4 * ((fgkTDiag counterA counterB 0 counterM 1)⁻¹ * 0)) -
        3 * (14 / 5 * ((fgkTDiag counterA counterB 0 counterM 1)⁻¹ * (-756 / 625)) -
          3 * ((fgkTDiag counterA counterB 0 counterM 1)⁻¹ * 0)) =
        (fgkTDiag counterA counterB 0 counterM 1)⁻¹ * (172872 / 3125) := by ring
    rw [hval]; exact mul_ne_zero (inv_ne_zero ht1.ne') (by norm_num)
  have hb0 : 0 < fgkBetaZero counterA counterB 0 := by
    rw [← ffgkBeta_zero_eq_fgkBetaZero]; exact hβ0
  have hn0 : 0 < fgkNSubdiag counterA counterB 0 counterM 0 := by
    rwa [← ffgkBeta_one_pos_iff_fgkNSubdiag_zero_pos counterA counterB 0 counterM
      (counterM_posDef 0)]
  refine ⟨ffgkNoBreakdown_iff.mpr ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
    fgkNoBreakdown_iff.mpr ⟨hb0, fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> assumption
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption

/-- **Counterexample to two-condition necessity:** there exist an
invertible matrix `A : Matrix (Fin 3) (Fin 3) ℝ`, `b x₀ : EuclideanSpace ℝ (Fin 3)`, and varying
positive-definite diagonal preconditioners `M` with `M 0 ≠ M 1` satisfying 2-step non-breakdown
for FFGK, FGK, and FCGLS such that neither `β_1 • v_0 = t̃_{0,1} • ṽ_0` nor
`M_1⁻¹ v_0 ∈ span {z_0}` holds, yet `span {z_0, z_1} = span {z̃_0, z̃_1}` and
`faflsqrIterate A b x₀ M 2 = flsqrIterate A b x₀ M 2`. -/
theorem exists_fgk_ffgk_span_two_eq_without_cond :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 3))
      (M : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      IsUnit A ∧
      FFGKNoBreakdown A b x₀ M 2 ∧
      FGKNoBreakdown A b x₀ M 2 ∧
      FCGLSNoBreakdown A b x₀ M 2 ∧
      (∀ j : ℕ, (M j).PosDef) ∧
      M 0 ≠ M 1 ∧
      ffgkBeta A b x₀ M 1 • ffgkV A b x₀ M 0 ≠ fgkTCoeff A b x₀ M 0 1 • fgkV A b x₀ M 0 ∧
      (M 1)⁻¹.toEuclideanLin (ffgkV A b x₀ M 0) ∉ Submodule.span ℝ {ffgkZ A b x₀ M 0} ∧
      Submodule.span ℝ {ffgkZ A b x₀ M 0, ffgkZ A b x₀ M 1} =
        Submodule.span ℝ {fgkZ A b x₀ M 0, fgkZ A b x₀ M 1} ∧
      faflsqrIterate A b x₀ M 2 = flsqrIterate A b x₀ M 2 := by
  obtain ⟨hffgk, hfgk⟩ := counter_noBreakdown
  obtain ⟨_, _, _, _, _, _, _, _, hv0_0, hv0_1, hv0_2, hz0_0, hz0_1, hz0_2⟩ := counter_step0
  obtain ⟨hβ1, _, _, _, hATu1_0, hATu1_1, hATu1_2, _, _, _, _, hvg0_0, ht01, _, _, _⟩ :=
    counter_step1
  have hA_unit : IsUnit counterA := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine IsUnit.mk0 _ ?_
    rw [Matrix.det_fin_three]; norm_num [counterA]
  have hM_lt : ∀ j < 2, (counterM j).PosDef := fun j _ ↦ counterM_posDef j
  have hfcgls := fcglsNoBreakdown_of_ffgkNoBreakdown counterA counterB 0 counterM hffgk hM_lt
  have hM_ne : counterM 0 ≠ counterM 1 := by
    intro h; have h11 := congrFun (congrFun h 1) 1
    simp [counterM, counterM0] at h11; norm_num at h11
  have hM1_inv : (counterM 1)⁻¹ = 1 := by simp [counterM]
  have hnot1 :
      ffgkBeta counterA counterB 0 counterM 1 • ffgkV counterA counterB 0 counterM 0 ≠
        fgkTCoeff counterA counterB 0 counterM 0 1 • fgkV counterA counterB 0 counterM 0 := by
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp only [PiLp.smul_apply, smul_eq_mul, hβ1, hv0_0, ht01, hvg0_0] at hc
    norm_num at hc
  have hnot2 :
      (counterM 1)⁻¹.toEuclideanLin (ffgkV counterA counterB 0 counterM 0) ∉
        Submodule.span ℝ {ffgkZ counterA counterB 0 counterM 0} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
    simp only [hM1_inv, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      PiLp.smul_apply, smul_eq_mul, hv0_0, hv0_1, hz0_0, hz0_1] at hc0 hc1
    linarith
  have hw_mem :
      (counterM 1)⁻¹.toEuclideanLin
          (counterAᵀ.toEuclideanLin (ffgkU counterA counterB 0 counterM 1)) ∈
        Submodule.span ℝ
          {ffgkZ counterA counterB 0 counterM 0,
            (counterM 1)⁻¹.toEuclideanLin (ffgkV counterA counterB 0 counterM 0)} := by
    refine Submodule.mem_span_pair.mpr ⟨-98 / 25, 343 / 25, ?_⟩
    apply WithLp.ofLp_injective 2; ext i
    simp only [hM1_inv, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [hz0_0, hv0_0, hATu1_0]
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [hz0_1, hv0_1, hATu1_1]
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [hz0_2, hv0_2, hATu1_2]
  have hspan_eq :
      Submodule.span ℝ
          {ffgkZ counterA counterB 0 counterM 0, ffgkZ counterA counterB 0 counterM 1} =
        Submodule.span ℝ
          {fgkZ counterA counterB 0 counterM 0, fgkZ counterA counterB 0 counterM 1} :=
    (ffgkZ_span_two_eq_fgkZ_span_two_iff counterA counterB 0 counterM hM_lt hffgk hfgk).mpr
      (Or.inr (Or.inr hw_mem))
  have hiter_eq :
      faflsqrIterate counterA counterB 0 counterM 2 =
        flsqrIterate counterA counterB 0 counterM 2 := by
    refine (ffgkZ_span_two_eq_fgkZ_span_two_iff_faflsqrIterate_eq_flsqrIterate
      counterA counterB 0 counterM hffgk hfgk hM_lt).mp ?_
    rwa [span_fin_two_eq_pair, span_fin_two_eq_pair]
  exact ⟨counterA, counterB, 0, counterM, hA_unit, hffgk, hfgk, hfcgls, counterM_posDef, hM_ne,
    hnot1, hnot2, hspan_eq, hiter_eq⟩

end SpanCounterexample

end Papers.arxiv_2506_19666
