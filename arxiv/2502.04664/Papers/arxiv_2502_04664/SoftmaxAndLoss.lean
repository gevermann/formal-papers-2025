module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Mark Schmidt, Christos
   Thrampoulidis, "Implicit Bias of Spectral Descent and Muon on Multiclass Separable Data",
   arXiv:2502.04664 (v1), https://arxiv.org/abs/2502.04664v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04664.Objectives

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Softmax, Cross-Entropy Hessian Bounds, and Proxy Inequalities (`arXiv:2502.04664v1`)

Formalizes Appendix B (`main.tex:955-1168`) and Section 3 / Appendix C (`main.tex:324-380,
1170-1298`):
1. `frobeniusBilin_neg_ceGrad_ge_min` (`eq:nabla_ineq_basic`) and
   `unnormMargin_mul_ceProxy_le_frobeniusBilin_neg_ceGrad`.
2. `softmaxCov`, `hasDerivAt_ceGrad_line`, exact Lagrange remainder `ceLoss_taylor_lagrange`
   (`lem:hessian`, `eq:taylor_eq1`).
3. `normKind_sandwich` (`lem:snorm dominate`), `sum_softmax_mul_one_sub_le`
   (`lem:trivial softmax`), `quadratic_softmaxCov_le` (`lem:hessian_bound_main`), and
   `quadratic_mulVec_softmaxCov_le` (`lem: hessian_bound_ready`).
4. `abs_softmax_ratio_sub_one_le`, `abs_one_sub_softmax_ratio_sub_one_le`,
   `abs_softmax_prod_ratio_sub_one_le`, `abs_softmax_one_sub_prod_ratio_sub_one_le`, and
   `abs_one_sub_softmax_prod_ratio_sub_one_le` (`lem:unified_helper` `(i)-(v)`).
5. `ceLoss_taylor_cubic_bound`, `ceLoss_taylor_isBigO_cube`, `ceLoss_taylor_isLittleO_sq`.
6. `maxMargin_mul_ceProxy_le_dual_ceGrad` (`lem:lemma_main_G`),
   `dual_ceGrad_le_two_mul_ceProxy` (`lem:properties_of_G_L_main (i)`),
   `abs_ceLoss_sub_le` (`lem:l_fast_bound`), `lem:G and L` (`ceProxy_le_ceLoss` through
   `ceLoss_le_two_mul_ceProxy_of_ceProxy_le`), `logitDiff_nonneg_of_ceLoss_le` (`lem:sep`),
   and `ceProxy_sub_smul_le_entryMaxNorm` / `ceProxy_sub_smul_le` (`lem:G_ratio_main` /
   `lem:G_ratio`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2502_04664

/-! ### 1. Gradient Inner-Product Lower Bound (`eq:nabla_ineq_basic`) -/

section GradAndHessian

variable {n k d : ℕ}

/-- Lower bound `eq:nabla_ineq_basic`: for `2 ≤ k`,
`⟨A, -∇L(W)⟩_F ≥ (1 / n) ∑_i (1 - s_{i, y_i}) * min_{c ≠ y_i} (e_{y_i} - e_c)^T A h_i`. -/
theorem frobeniusBilin_neg_ceGrad_ge_min (data : Dataset n k d)
    (W A : Matrix (Fin k) (Fin d) ℝ) (hk : 2 ≤ k) :
    (1 / (n : ℝ)) * ∑ i : Fin n,
        (1 - ceProb data W i (data.y i)) *
          ((Finset.univ.filter (· ≠ data.y i)).image
            (fun c ↦ logitDiff data A i c)).min' (by
              have _ : Nonempty (Fin k) := ⟨data.y i⟩
              let c₀ : Fin k := if data.y i = ⟨0, by omega⟩ then ⟨1, by omega⟩
                else ⟨0, by omega⟩
              have hc₀ : c₀ ≠ data.y i := by
                dsimp only [c₀]
                split_ifs with h
                · intro heq
                  have hval : (1 : ℕ) = 0 := congrArg Fin.val (heq.trans h)
                  omega
                · exact Ne.symm h
              exact ⟨_, Finset.mem_image.mpr ⟨c₀, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hc₀⟩, rfl⟩⟩) ≤
      Matrix.frobeniusBilin (Fin k) (Fin d) A (-ceGrad data W) := by
  classical
  rw [frobeniusBilin_neg_ceGrad]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [one_sub_ceProb_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (ceProb_nonneg data W i c)
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)

/-- Margin proxy lower bound for `⟨A, -∇L(W)⟩_F` (`0 < n`, `2 ≤ k`):
`unnormMargin data A * ceProxy data W ≤ ⟨A, -∇L(W)⟩_F`. -/
theorem unnormMargin_mul_ceProxy_le_frobeniusBilin_neg_ceGrad (data : Dataset n k d)
    (W A : Matrix (Fin k) (Fin d) ℝ) (hn : 0 < n) (hk : 2 ≤ k) :
    unnormMargin data A * ceProxy data W ≤
      Matrix.frobeniusBilin (Fin k) (Fin d) A (-ceGrad data W) := by
  rw [frobeniusBilin_neg_ceGrad, ceProxy_def, mul_comm (unnormMargin data A), mul_assoc,
    Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [one_sub_ceProb_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  have hcne : c ≠ data.y i := (Finset.mem_filter.mp hc).2
  exact mul_le_mul_of_nonneg_left (unnormMargin_le data A hn hk hcne)
    (ceProb_nonneg data W i c)

/-! ### 2. Softmax Covariance and Exact Second-Order Taylor Remainder (`lem:hessian`) -/

/-- Softmax covariance matrix `diag s - s sᵀ` on `Fin k → ℝ`. -/
def softmaxCov (s : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal s - Matrix.vecMulVec s s

/-- Definitional expansion of `softmaxCov`. -/
theorem softmaxCov_def (s : Fin k → ℝ) :
    softmaxCov s = Matrix.diagonal s - Matrix.vecMulVec s s := (rfl)

/-- Quadratic form evaluation of `softmaxCov s`:
`v ⬝ᵥ (softmaxCov s *ᵥ v) = ∑ c, s c * (v c - ∑ j, s j * v j) * v c`. -/
theorem dotProduct_mulVec_softmaxCov (s v : Fin k → ℝ) :
    v ⬝ᵥ (softmaxCov s *ᵥ v) =
      ∑ c : Fin k, s c * (v c - ∑ j : Fin k, s j * v j) * v c := by
  classical
  simp only [softmaxCov_def, Matrix.sub_mulVec, dotProduct, Pi.sub_apply, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hmv : (Matrix.vecMulVec s s *ᵥ v) c = s c * ∑ j : Fin k, s j * v j := by
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  rw [hmv]
  ring

/-- Entrywise formula for `softmaxCov s`. -/
theorem softmaxCov_apply (s : Fin k → ℝ) (a b : Fin k) :
    softmaxCov s a b = (if a = b then s a else 0) - s a * s b := by
  classical
  simp [softmaxCov_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Second directional derivative of `t ↦ ceLoss data (W + t • Δ)` along `Δ`. -/
theorem hasDerivAt_ceGrad_line (data : Dataset n k d) (W Δ : Matrix (Fin k) (Fin d) ℝ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W + s • Δ)) Δ)
      ((1 / (n : ℝ)) * ∑ i : Fin n,
        (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data (W + t • Δ) i) *ᵥ (Δ *ᵥ data.h i))) t := by
  have hline : ∀ (i : Fin n) (c : Fin k),
      HasDerivAt (fun s : ℝ ↦ logit data (W + s • Δ) i c) (logit data Δ i c) t := fun i c ↦ by
    have hlin : (fun s : ℝ ↦ logit data (W + s • Δ) i c) =
        fun s : ℝ ↦ logit data W i c + s * logit data Δ i c := by
      ext s; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hlin]
    simpa using ((hasDerivAt_id t).mul_const (logit data Δ i c)).const_add (logit data W i c)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt
        (fun s : ℝ ↦
          -((Pi.single (data.y i) (1 : ℝ) - ceProb data (W + s • Δ) i) ⬝ᵥ (Δ *ᵥ data.h i)))
        ((Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data (W + t • Δ) i) *ᵥ (Δ *ᵥ data.h i))) t :=
    fun i _ ↦ by
      have _ : Nonempty (Fin k) := ⟨data.y i⟩
      have hdot : ∀ s : ℝ,
          -((Pi.single (data.y i) (1 : ℝ) - ceProb data (W + s • Δ) i) ⬝ᵥ (Δ *ᵥ data.h i)) =
            -(Δ *ᵥ data.h i) (data.y i) +
              ∑ c : Fin k, ceProb data (W + s • Δ) i c * (Δ *ᵥ data.h i) c := fun s ↦ by
        rw [dotProduct]
        simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        have hsing : ∑ c : Fin k, (Pi.single (data.y i) (1 : ℝ) : Fin k → ℝ) c *
            (Δ *ᵥ data.h i) c = (Δ *ᵥ data.h i) (data.y i) := by
          classical
          simp [Pi.single_apply, ite_mul]
        rw [hsing]
        ring
      have hfn : (fun s : ℝ ↦
          -((Pi.single (data.y i) (1 : ℝ) - ceProb data (W + s • Δ) i) ⬝ᵥ (Δ *ᵥ data.h i))) =
          fun s : ℝ ↦ -(Δ *ᵥ data.h i) (data.y i) +
            ∑ c : Fin k, ceProb data (W + s • Δ) i c * (Δ *ᵥ data.h i) c := by
        ext s
        exact hdot s
      rw [hfn]
      have hsum : HasDerivAt
          (fun s : ℝ ↦ ∑ c : Fin k, ceProb data (W + s • Δ) i c * (Δ *ᵥ data.h i) c)
          (∑ c : Fin k,
            ceProb data (W + t • Δ) i c *
              (logit data Δ i c - ∑ j : Fin k, ceProb data (W + t • Δ) i j * logit data Δ i j) *
            (Δ *ᵥ data.h i) c) t := by
        have hfun : (fun j ↦ logit data (W + t • Δ) i j) = logit data (W + t • Δ) i := rfl
        refine HasDerivAt.fun_sum fun c _ ↦ ?_
        have hsm := Finset.hasDerivAt_softmax_comp (Finset.univ_nonempty (α := Fin k))
          (hline i c) (fun j _ ↦ hline i j)
        rw [hfun] at hsm
        simpa only [← ceProb_def] using hsm.mul_const ((Δ *ᵥ data.h i) c)
      have hconst := hsum.const_add (-(Δ *ᵥ data.h i) (data.y i))
      have hquad : ∑ c : Fin k,
          ceProb data (W + t • Δ) i c *
            (logit data Δ i c - ∑ j : Fin k, ceProb data (W + t • Δ) i j * logit data Δ i j) *
          (Δ *ᵥ data.h i) c =
          (Δ *ᵥ data.h i) ⬝ᵥ
            (softmaxCov (ceProb data (W + t • Δ) i) *ᵥ (Δ *ᵥ data.h i)) := by
        rw [dotProduct_mulVec_softmaxCov]
        simp only [logit_apply]
      rwa [hquad] at hconst
  have hscaled := (HasDerivAt.fun_sum hterm).const_mul (1 / (n : ℝ))
  have hfn : (fun s : ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
        -((Pi.single (data.y i) (1 : ℝ) - ceProb data (W + s • Δ) i) ⬝ᵥ (Δ *ᵥ data.h i))) =
      fun s : ℝ ↦ Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W + s • Δ)) Δ := by
    ext s
    have hterm_bil : ∀ i : Fin n,
        Matrix.frobeniusBilin (Fin k) (Fin d) Δ
            (Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - ceProb data (W + s • Δ) i)
              (data.h i)) =
          (Pi.single (data.y i) (1 : ℝ) - ceProb data (W + s • Δ) i) ⬝ᵥ (Δ *ᵥ data.h i) :=
      fun i ↦ by
        rw [Matrix.frobeniusBilin_apply, dotProduct]
        simp_rw [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    rw [Matrix.frobeniusBilin_symm, ceGrad_def, map_smul, smul_eq_mul, map_sum,
      Finset.sum_neg_distrib, mul_neg, neg_mul]
    simp_rw [hterm_bil]
  rwa [hfn] at hscaled

/-- Abstract second-order Taylor theorem with Lagrange remainder on `[0, 1]`. -/
theorem taylor_lagrange_unit {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t) :
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 1, φ 1 = φ 0 + φ' 0 + (1 / 2 : ℝ) * φ'' ζ := by
  let F : ℝ → ℝ := fun t ↦ φ 1 - φ t - (1 - t) * φ' t
  let G : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (-(1 - t) * φ'' t) t := fun t ht ↦ by
    have hconst : HasDerivAt (fun _ : ℝ ↦ φ 1) 0 t := hasDerivAt_const t (φ 1)
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have hprod := hlin.mul (h2 t ht)
    have hsub := (hconst.sub (h1 t ht)).sub hprod
    convert hsub using 1
    ring
  have hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (-2 * (1 - t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have hpow := hlin.pow 2
    convert hpow using 1
    ring
  have hFc : ContinuousOn F (Set.Icc 0 1) := fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Set.Icc 0 1) := fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt
  obtain ⟨ζ, hζ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun t ↦ -(1 - t) * φ'' t)
    (by norm_num) hFc (fun t ht ↦ hF t ⟨ht.1.le, ht.2.le⟩)
    G (fun t ↦ -2 * (1 - t)) hGc (fun t ht ↦ hG t ⟨ht.1.le, ht.2.le⟩)
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ.2.ne'
  have hF1 : F 1 = 0 := by simp [F]
  have hG1 : G 1 = 0 := by simp [G]
  have hG0 : G 0 = 1 := by simp [G]
  rw [hF1, hG1, hG0, zero_sub, zero_sub] at hratio
  have hF0 : F 0 = φ 1 - φ 0 - φ' 0 := by simp [F]
  rw [hF0] at hratio
  have heq : -(1 - ζ) * (φ'' ζ - 2 * (φ 1 - φ 0 - φ' 0)) = 0 := by linarith
  rcases mul_eq_zero.mp heq with h0 | hval
  · exact absurd (neg_eq_zero.mp h0) h1ζ
  · exact ⟨ζ, hζ, by linarith⟩

/-- Exact second-order Lagrange remainder expansion (`eq:taylor_eq1`, `main.tex:1017`):
`L(W + Δ) = L(W) + ⟨∇L(W), Δ⟩_F + (1 / (2 n)) ∑_i (Δ h_i)^T S'(W_ζ h_i) (Δ h_i)`
for some `ζ ∈ (0, 1)` where `W_ζ = W + ζ • Δ`. -/
theorem ceLoss_taylor_lagrange (data : Dataset n k d) (W Δ : Matrix (Fin k) (Fin d) ℝ) :
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 1,
      ceLoss data (W + Δ) =
        ceLoss data W + Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data W) Δ +
          (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
            (Δ *ᵥ data.h i) ⬝ᵥ
              (softmaxCov (ceProb data (W + ζ • Δ) i) *ᵥ (Δ *ᵥ data.h i)) := by
  obtain ⟨ζ, hζ, hrem⟩ := taylor_lagrange_unit
    (φ := fun t ↦ ceLoss data (W + t • Δ))
    (φ' := fun t ↦ Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W + t • Δ)) Δ)
    (φ'' := fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
      (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data (W + t • Δ) i) *ᵥ (Δ *ᵥ data.h i)))
    (fun t _ ↦ hasDerivAt_ceLoss_line data W Δ t)
    (fun t _ ↦ hasDerivAt_ceGrad_line data W Δ t)
  refine ⟨ζ, hζ, ?_⟩
  rw [one_smul, zero_smul, add_zero] at hrem
  rw [hrem]
  ring

/-! ### 3. Norm Sandwich (`lem:snorm dominate`) and Hessian Bounds (`lem:hessian_bound_main`) -/

/-- Norm sandwich `lem:snorm dominate` (`main.tex:1024-1029`):
`entryMaxNorm A ≤ nk.eval A ≤ entryL1Norm A`. -/
theorem normKind_sandwich (nk : MatrixNormKind) (A : Matrix (Fin k) (Fin d) ℝ) :
    Matrix.entryMaxNorm A ≤ nk.eval A ∧ nk.eval A ≤ Matrix.entryL1Norm A :=
  ⟨nk.entryMaxNorm_le_eval A, nk.eval_le_entryL1Norm A⟩

/-- Softmax sum-of-variances bound (`lem:trivial softmax`, `main.tex:1065-1070`):
for any probability vector `s` (`0 ≤ s c'`, `∑ s c' = 1`),
`∑ c', s c' * (1 - s c') ≤ 2 * (1 - s c)`. -/
theorem sum_softmax_mul_one_sub_le {s : Fin k → ℝ} (_hs0 : ∀ c', 0 ≤ s c')
    (hs1 : ∑ c' : Fin k, s c' = 1) (c : Fin k) :
    ∑ c' : Fin k, s c' * (1 - s c') ≤ 2 * (1 - s c) := by
  classical
  have hsplit : ∑ c' : Fin k, s c' = s c + ∑ c' ∈ Finset.univ.erase c, s c' :=
    (Finset.add_sum_erase Finset.univ s (Finset.mem_univ c)).symm
  have herase : ∑ c' ∈ Finset.univ.erase c, s c' = 1 - s c := by linarith
  have hquad : ∑ c' : Fin k, s c' * (1 - s c') =
      s c * (1 - s c) + ∑ c' ∈ Finset.univ.erase c, s c' -
        ∑ c' ∈ Finset.univ.erase c, (s c') ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun c' ↦ s c' * (1 - s c')) (Finset.mem_univ c),
      add_sub_assoc]
    congr 1
    have hsub : ∑ c' ∈ Finset.univ.erase c, s c' * (1 - s c') =
        ∑ c' ∈ Finset.univ.erase c, (s c' - (s c') ^ 2) :=
      Finset.sum_congr rfl fun c' _ ↦ by ring
    rw [hsub, Finset.sum_sub_distrib]
  have hdiff : 2 * (1 - s c) - ∑ c' : Fin k, s c' * (1 - s c') =
      (1 - s c) ^ 2 + ∑ c' ∈ Finset.univ.erase c, (s c') ^ 2 := by
    rw [hquad, herase]; ring
  have hnn : 0 ≤ (1 - s c) ^ 2 + ∑ c' ∈ Finset.univ.erase c, (s c') ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Entrywise L1 norm of `softmaxCov s` equals `2 * ∑ c', s c' * (1 - s c')`. -/
theorem entryL1Norm_softmaxCov {s : Fin k → ℝ} (hs0 : ∀ c', 0 ≤ s c')
    (hs1 : ∑ c' : Fin k, s c' = 1) :
    Matrix.entryL1Norm (softmaxCov s) = 2 * ∑ c' : Fin k, s c' * (1 - s c') := by
  classical
  rw [Matrix.entryL1Norm_def]
  have hrow : ∀ a : Fin k, ∑ b : Fin k, |softmaxCov s a b| = 2 * (s a * (1 - s a)) := fun a ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ |softmaxCov s a b|) (Finset.mem_univ a)]
    have hdiag : |softmaxCov s a a| = s a * (1 - s a) := by
      simp only [softmaxCov_apply, ↓reduceIte]
      have hsa_le : s a ≤ 1 := by
        have hle := Finset.single_le_sum (fun x _ ↦ hs0 x) (Finset.mem_univ a)
        linarith
      have hnn : 0 ≤ s a - s a * s a := by nlinarith [hs0 a]
      rw [abs_of_nonneg hnn]; ring
    have hoff : ∑ b ∈ Finset.univ.erase a, |softmaxCov s a b| = s a * (1 - s a) := by
      have hterm : ∀ b ∈ Finset.univ.erase a, |softmaxCov s a b| = s a * s b := fun b hb ↦ by
        rw [softmaxCov_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hb), zero_sub,
          abs_neg, abs_of_nonneg (mul_nonneg (hs0 a) (hs0 b))]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsplit : ∑ b : Fin k, s b = s a + ∑ b ∈ Finset.univ.erase a, s b :=
        (Finset.add_sum_erase Finset.univ s (Finset.mem_univ a)).symm
      have herase : ∑ b ∈ Finset.univ.erase a, s b = 1 - s a := by linarith
      rw [herase]
    rw [hdiag, hoff]; ring
  simp_rw [hrow, ← Finset.mul_sum]

/-- Hessian quadratic bound `lem:hessian_bound_main` (`main.tex:332, 1055`):
for any `nk : MatrixNormKind`, probability vector `s` (`0 ≤ s`, `∑ s = 1`), `c : Fin k`, and
`v : Fin k → ℝ`, `v ⬝ᵥ (softmaxCov s *ᵥ v) ≤ 4 * (1 - s c) * nk.eval (vecMulVec v v)`. -/
theorem quadratic_softmaxCov_le (nk : MatrixNormKind) {s : Fin k → ℝ} (hs0 : ∀ c', 0 ≤ s c')
    (hs1 : ∑ c' : Fin k, s c' = 1) (c : Fin k) (v : Fin k → ℝ) :
    v ⬝ᵥ (softmaxCov s *ᵥ v) ≤ 4 * (1 - s c) * nk.eval (Matrix.vecMulVec v v) := by
  open scoped Matrix.Norms.Frobenius in
  have hbil : v ⬝ᵥ (softmaxCov s *ᵥ v) =
      Matrix.frobeniusBilin (Fin k) (Fin k) (softmaxCov s) (Matrix.vecMulVec v v) := by
    rw [Matrix.frobeniusBilin_apply]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [show softmaxCov s a b = softmaxCov s b a by
        classical
        simp only [softmaxCov_apply, eq_comm, mul_comm (s a) (s b)]
        split_ifs with h <;> simp [h]]
      ring
  have hhold : Matrix.frobeniusBilin (Fin k) (Fin k) (softmaxCov s) (Matrix.vecMulVec v v) ≤
      nk.dual.eval (softmaxCov s) * nk.eval (Matrix.vecMulVec v v) := by
    rw [← Matrix.matInner_eq_frobeniusBilin]
    exact nk.isDualNormPair.symm.inner_le (softmaxCov s) (Matrix.vecMulVec v v)
  have hdual_le : nk.dual.eval (softmaxCov s) ≤ 4 * (1 - s c) := by
    calc nk.dual.eval (softmaxCov s)
        ≤ Matrix.entryL1Norm (softmaxCov s) := nk.dual_eval_le_entryL1Norm _
      _ = 2 * ∑ c' : Fin k, s c' * (1 - s c') := entryL1Norm_softmaxCov hs0 hs1
      _ ≤ 2 * (2 * (1 - s c)) :=
          mul_le_mul_of_nonneg_left (sum_softmax_mul_one_sub_le hs0 hs1 c) (by norm_num)
      _ = 4 * (1 - s c) := by ring
  calc v ⬝ᵥ (softmaxCov s *ᵥ v)
      = Matrix.frobeniusBilin (Fin k) (Fin k) (softmaxCov s) (Matrix.vecMulVec v v) := hbil
    _ ≤ nk.dual.eval (softmaxCov s) * nk.eval (Matrix.vecMulVec v v) := hhold
    _ ≤ 4 * (1 - s c) * nk.eval (Matrix.vecMulVec v v) :=
        mul_le_mul_of_nonneg_right hdual_le (nk.eval_nonneg _)

/-- Ready-to-apply Hessian quadratic bound `lem: hessian_bound_ready` (`main.tex:1079-1084`):
under `AssDataBound data B`, for `s` on the simplex, `c : Fin k`, and `Δ`,
`(Δ *ᵥ h_i) ⬝ᵥ (softmaxCov s *ᵥ (Δ *ᵥ h_i)) ≤ 4 * B ^ 2 * (nk.eval Δ) ^ 2 * (1 - s c)`. -/
theorem quadratic_mulVec_softmaxCov_le (nk : MatrixNormKind) {data : Dataset n k d} {B : ℝ}
    (hB : AssDataBound data B) {s : Fin k → ℝ} (hs0 : ∀ c', 0 ≤ s c')
    (hs1 : ∑ c' : Fin k, s c' = 1) (c : Fin k) (Δ : Matrix (Fin k) (Fin d) ℝ) (i : Fin n) :
    (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov s *ᵥ (Δ *ᵥ data.h i)) ≤
      4 * B ^ 2 * (nk.eval Δ) ^ 2 * (1 - s c) := by
  have hs_le1 : s c ≤ 1 := (Finset.single_le_sum (fun x _ ↦ hs0 x) (Finset.mem_univ c)).trans hs1.le
  have h1sc : 0 ≤ 4 * (1 - s c) := by linarith
  have hq := quadratic_softmaxCov_le nk hs0 hs1 c (Δ *ᵥ data.h i)
  have hr := nk.rankOne_mulVec_sq_le Δ (data.h i)
  have hB_sq : ‖WithLp.toLp 1 (data.h i)‖ ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (assDataBound_le hB i) 2
  calc (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov s *ᵥ (Δ *ᵥ data.h i))
      ≤ 4 * (1 - s c) * nk.eval (Matrix.vecMulVec (Δ *ᵥ data.h i) (Δ *ᵥ data.h i)) := hq
    _ ≤ 4 * (1 - s c) * ((nk.eval Δ) ^ 2 * ‖WithLp.toLp 1 (data.h i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hr h1sc
    _ ≤ 4 * (1 - s c) * ((nk.eval Δ) ^ 2 * B ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_sq (sq_nonneg _)) h1sc
    _ = 4 * B ^ 2 * (nk.eval Δ) ^ 2 * (1 - s c) := by ring

/-! ### 4. Softmax Perturbation Ratio Helpers (`lem:unified_helper`) -/

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
  · rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)), neg_sub]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hle : 1 - Real.exp x ≤ Real.exp (-x) - 1 := by
      have hgm : 1 ≤ (Real.exp x + Real.exp (-x)) / 2 := by
        have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-x / 2)) ^ 2 := sq_nonneg _
        have h1 : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
          rw [← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero]
        have h2 : Real.exp (x / 2) ^ 2 = Real.exp x := by
          rw [sq, ← Real.exp_add]; ring_nf
        have h3 : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
          rw [sq, ← Real.exp_add]; ring_nf
        nlinarith
      linarith
    exact hle

private lemma abs_sum_div_sum_sub_one_le {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (a b : ι → ℝ) (hb : ∀ i ∈ T, 0 < b i) {C : ℝ} (hab : ∀ i ∈ T, |a i - b i| ≤ C * b i) :
    |(∑ i ∈ T, a i) / (∑ i ∈ T, b i) - 1| ≤ C := by
  have hsum_pos : 0 < ∑ i ∈ T, b i := Finset.sum_pos hb hT
  rw [div_sub_one hsum_pos.ne', abs_div, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
  calc |∑ i ∈ T, a i - ∑ i ∈ T, b i|
      = |∑ i ∈ T, (a i - b i)| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ T, |a i - b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ T, C * b i := Finset.sum_le_sum fun i hi ↦ hab i hi
    _ = C * ∑ i ∈ T, b i := (Finset.mul_sum _ _ _).symm

private lemma abs_sum_exp_ratio_sub_one_le {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (a b : ι → ℝ) {B : ℝ} (_hB : 0 ≤ B) (hab : ∀ p ∈ T, |a p - b p| ≤ B) :
    |(∑ p ∈ T, Real.exp (a p)) / (∑ p ∈ T, Real.exp (b p)) - 1| ≤ Real.exp B - 1 := by
  refine abs_sum_div_sum_sub_one_le T hT _ _ (fun _ _ ↦ Real.exp_pos _) fun p hp ↦ ?_
  have hdiff : Real.exp (a p) - Real.exp (b p) =
      Real.exp (b p) * (Real.exp (a p - b p) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((abs_exp_sub_one_le _).trans (sub_le_sub_right (Real.exp_le_exp.mpr (hab p hp)) 1))
    (Real.exp_nonneg _)

private lemma one_sub_softmax_eq_div (w : Fin k → ℝ) (c : Fin k) :
    1 - (Finset.univ : Finset (Fin k)).softmax w c =
      (∑ j ∈ Finset.univ.erase c, Real.exp (w j)) / ∑ i : Fin k, Real.exp (w i) := by
  classical
  have _ : Nonempty (Fin k) := ⟨c⟩
  have hsum : ∑ i : Fin k, (Finset.univ : Finset (Fin k)).softmax w i = 1 :=
    Finset.sum_softmax Finset.univ_nonempty w
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun j ↦ (Finset.univ : Finset (Fin k)).softmax w j) (Finset.mem_univ c)).symm
  have hrest : 1 - (Finset.univ : Finset (Fin k)).softmax w c =
      ∑ j ∈ Finset.univ.erase c, (Finset.univ : Finset (Fin k)).softmax w j := by linarith
  rw [hrest]
  simp_rw [Finset.softmax_apply, ← Finset.sum_div]

private lemma univ_erase_nonempty_of_two_le (hk : 2 ≤ k) (c : Fin k) :
    (Finset.univ.erase c : Finset (Fin k)).Nonempty := by
  let c₀ : Fin k := if c = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hc₀ : c₀ ≠ c := by
    dsimp only [c₀]
    split_ifs with h
    · intro heq; have hval : (1 : ℕ) = 0 := congrArg Fin.val (heq.trans h); omega
    · exact Ne.symm h
  exact ⟨c₀, Finset.mem_erase.mpr ⟨hc₀, Finset.mem_univ _⟩⟩

private lemma coord_diff_le_norm (v v' : Fin k → ℝ) (i : Fin k) : |v i - v' i| ≤ ‖v - v'‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - v') i

private lemma sum_exp_pos_fin (w : Fin k → ℝ) (c : Fin k) :
    0 < ∑ i : Fin k, Real.exp (w i) := by
  have _ : Nonempty (Fin k) := ⟨c⟩
  exact Finset.sum_exp_pos Finset.univ_nonempty w

/-- `lem:unified_helper (i)` (`main.tex:1107`):
`|s_c(v') / s_c(v) - 1| ≤ exp(2 * ‖v - v'‖_∞) - 1`. -/
theorem abs_softmax_ratio_sub_one_le (v v' : Fin k → ℝ) (c : Fin k) :
    |(Finset.univ : Finset (Fin k)).softmax v' c /
        (Finset.univ : Finset (Fin k)).softmax v c - 1| ≤
      Real.exp (2 * ‖v - v'‖) - 1 := by
  have hrat : (Finset.univ : Finset (Fin k)).softmax v' c /
      (Finset.univ : Finset (Fin k)).softmax v c =
      (∑ i : Fin k, Real.exp (v' c + v i)) / (∑ i : Fin k, Real.exp (v c + v' i)) := by
    simp only [Finset.softmax_apply, Real.exp_add, ← Finset.mul_sum]
    field_simp [(sum_exp_pos_fin v c).ne', (sum_exp_pos_fin v' c).ne', Real.exp_ne_zero]
  have _ : Nonempty (Fin k) := ⟨c⟩
  rw [hrat]
  refine abs_sum_exp_ratio_sub_one_le Finset.univ Finset.univ_nonempty _ _
    (mul_nonneg zero_le_two (norm_nonneg _)) fun i _ ↦ ?_
  calc |(v' c + v i) - (v c + v' i)|
      = |(v i - v' i) - (v c - v' c)| := by ring_nf
    _ ≤ |v i - v' i| + |v c - v' c| := abs_sub _ _
    _ ≤ ‖v - v'‖ + ‖v - v'‖ := add_le_add (coord_diff_le_norm v v' i) (coord_diff_le_norm v v' c)
    _ = 2 * ‖v - v'‖ := by ring

/-- `lem:unified_helper (ii)` (`main.tex:1108`):
`|(1 - s_c(v')) / (1 - s_c(v)) - 1| ≤ exp(2 * ‖v - v'‖_∞) - 1` (for `2 ≤ k`). -/
theorem abs_one_sub_softmax_ratio_sub_one_le (hk : 2 ≤ k) (v v' : Fin k → ℝ) (c : Fin k) :
    |(1 - (Finset.univ : Finset (Fin k)).softmax v' c) /
        (1 - (Finset.univ : Finset (Fin k)).softmax v c) - 1| ≤
      Real.exp (2 * ‖v - v'‖) - 1 := by
  classical
  have _ : Nonempty (Fin k) := ⟨c⟩
  have herase_pos : 0 < ∑ j ∈ Finset.univ.erase c, Real.exp (v j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) (univ_erase_nonempty_of_two_le hk c)
  rw [one_sub_softmax_eq_div v' c, one_sub_softmax_eq_div v c]
  have hrat : ((∑ j ∈ Finset.univ.erase c, Real.exp (v' j)) / ∑ i : Fin k, Real.exp (v' i)) /
      ((∑ j ∈ Finset.univ.erase c, Real.exp (v j)) / ∑ i : Fin k, Real.exp (v i)) =
      (∑ p ∈ Finset.univ.erase c ×ˢ Finset.univ, Real.exp (v' p.1 + v p.2)) /
        (∑ p ∈ Finset.univ.erase c ×ˢ Finset.univ, Real.exp (v p.1 + v' p.2)) := by
    simp only [Finset.sum_product, Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]
    field_simp [(sum_exp_pos_fin v c).ne', (sum_exp_pos_fin v' c).ne', herase_pos.ne']
  rw [hrat]
  refine abs_sum_exp_ratio_sub_one_le _
    ((univ_erase_nonempty_of_two_le hk c).product Finset.univ_nonempty)
    _ _ (mul_nonneg zero_le_two (norm_nonneg _)) fun p _ ↦ ?_
  calc |(v' p.1 + v p.2) - (v p.1 + v' p.2)|
      = |(v p.2 - v' p.2) - (v p.1 - v' p.1)| := by ring_nf
    _ ≤ |v p.2 - v' p.2| + |v p.1 - v' p.1| := abs_sub _ _
    _ ≤ ‖v - v'‖ + ‖v - v'‖ :=
        add_le_add (coord_diff_le_norm v v' p.2) (coord_diff_le_norm v v' p.1)
    _ = 2 * ‖v - v'‖ := by ring

/-- `lem:unified_helper (iii)` (`main.tex:1109`):
`|(s_c(v') s_c(q')) / (s_c(v) s_c(q)) - 1| ≤ exp(2 * (‖v' - v‖_∞ + ‖q' - q‖_∞)) - 1`. -/
theorem abs_softmax_prod_ratio_sub_one_le (v v' q q' : Fin k → ℝ) (c : Fin k) :
    |((Finset.univ : Finset (Fin k)).softmax v' c *
          (Finset.univ : Finset (Fin k)).softmax q' c) /
        ((Finset.univ : Finset (Fin k)).softmax v c *
          (Finset.univ : Finset (Fin k)).softmax q c) - 1| ≤
      Real.exp (2 * (‖v' - v‖ + ‖q' - q‖)) - 1 := by
  have _ : Nonempty (Fin k) := ⟨c⟩
  have hrat : ((Finset.univ : Finset (Fin k)).softmax v' c *
        (Finset.univ : Finset (Fin k)).softmax q' c) /
      ((Finset.univ : Finset (Fin k)).softmax v c *
        (Finset.univ : Finset (Fin k)).softmax q c) =
      (∑ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)),
          Real.exp (v' c + v p.1 + q' c + q p.2)) /
        (∑ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)),
          Real.exp (v c + v' p.1 + q c + q' p.2)) := by
    simp only [Finset.softmax_apply, Finset.sum_product, Real.exp_add, ← Finset.mul_sum,
      ← Finset.sum_mul]
    field_simp [(sum_exp_pos_fin v c).ne', (sum_exp_pos_fin v' c).ne',
      (sum_exp_pos_fin q c).ne', (sum_exp_pos_fin q' c).ne', Real.exp_ne_zero]
  rw [hrat]
  refine abs_sum_exp_ratio_sub_one_le _
    (Finset.univ_nonempty.product Finset.univ_nonempty) _ _
    (mul_nonneg zero_le_two (add_nonneg (norm_nonneg _) (norm_nonneg _))) fun p _ ↦ ?_
  calc |(v' c + v p.1 + q' c + q p.2) - (v c + v' p.1 + q c + q' p.2)|
      = |((v' c - v c) - (v' p.1 - v p.1)) + ((q' c - q c) - (q' p.2 - q p.2))| := by ring_nf
    _ ≤ |(v' c - v c) - (v' p.1 - v p.1)| + |(q' c - q c) - (q' p.2 - q p.2)| := abs_add_le _ _
    _ ≤ (|v' c - v c| + |v' p.1 - v p.1|) + (|q' c - q c| + |q' p.2 - q p.2|) :=
        add_le_add (abs_sub _ _) (abs_sub _ _)
    _ ≤ (‖v' - v‖ + ‖v' - v‖) + (‖q' - q‖ + ‖q' - q‖) :=
        add_le_add
          (add_le_add (coord_diff_le_norm v' v c) (coord_diff_le_norm v' v p.1))
          (add_le_add (coord_diff_le_norm q' q c) (coord_diff_le_norm q' q p.2))
    _ = 2 * (‖v' - v‖ + ‖q' - q‖) := by ring

/-- `lem:unified_helper (iv)` (`main.tex:1110`):
`|(s_c(v') (1 - s_c(q'))) / (s_c(v) (1 - s_c(q))) - 1| ≤ exp(2 * (‖v' - v‖_∞ + ‖q' - q‖_∞)) - 1`
(for `2 ≤ k`). -/
theorem abs_softmax_one_sub_prod_ratio_sub_one_le (hk : 2 ≤ k) (v v' q q' : Fin k → ℝ)
    (c : Fin k) :
    |((Finset.univ : Finset (Fin k)).softmax v' c *
          (1 - (Finset.univ : Finset (Fin k)).softmax q' c)) /
        ((Finset.univ : Finset (Fin k)).softmax v c *
          (1 - (Finset.univ : Finset (Fin k)).softmax q c)) - 1| ≤
      Real.exp (2 * (‖v' - v‖ + ‖q' - q‖)) - 1 := by
  classical
  have _ : Nonempty (Fin k) := ⟨c⟩
  have herase_pos : 0 < ∑ j ∈ Finset.univ.erase c, Real.exp (q j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) (univ_erase_nonempty_of_two_le hk c)
  rw [one_sub_softmax_eq_div q' c, one_sub_softmax_eq_div q c]
  let T := (Finset.univ.erase c) ×ˢ
    ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)))
  have hT : T.Nonempty := (univ_erase_nonempty_of_two_le hk c).product
    (Finset.univ_nonempty.product Finset.univ_nonempty)
  have hrat : ((Finset.univ : Finset (Fin k)).softmax v' c *
        ((∑ j ∈ Finset.univ.erase c, Real.exp (q' j)) / ∑ i : Fin k, Real.exp (q' i))) /
      ((Finset.univ : Finset (Fin k)).softmax v c *
        ((∑ j ∈ Finset.univ.erase c, Real.exp (q j)) / ∑ i : Fin k, Real.exp (q i))) =
      (∑ p ∈ T, Real.exp (v' c + q' p.1 + v p.2.1 + q p.2.2)) /
        (∑ p ∈ T, Real.exp (v c + q p.1 + v' p.2.1 + q' p.2.2)) := by
    simp only [T, Finset.sum_product, Finset.softmax_apply, Real.exp_add, ← Finset.mul_sum,
      ← Finset.sum_mul]
    field_simp [(sum_exp_pos_fin v c).ne', (sum_exp_pos_fin v' c).ne',
      (sum_exp_pos_fin q c).ne', (sum_exp_pos_fin q' c).ne', herase_pos.ne', Real.exp_ne_zero]
  rw [hrat]
  refine abs_sum_exp_ratio_sub_one_le T hT _ _
    (mul_nonneg zero_le_two (add_nonneg (norm_nonneg _) (norm_nonneg _))) fun p _ ↦ ?_
  calc |(v' c + q' p.1 + v p.2.1 + q p.2.2) - (v c + q p.1 + v' p.2.1 + q' p.2.2)|
      = |((v' c - v c) - (v' p.2.1 - v p.2.1)) + ((q' p.1 - q p.1) - (q' p.2.2 - q p.2.2))| := by
        ring_nf
    _ ≤ |(v' c - v c) - (v' p.2.1 - v p.2.1)| + |(q' p.1 - q p.1) - (q' p.2.2 - q p.2.2)| :=
        abs_add_le _ _
    _ ≤ (|v' c - v c| + |v' p.2.1 - v p.2.1|) + (|q' p.1 - q p.1| + |q' p.2.2 - q p.2.2|) :=
        add_le_add (abs_sub _ _) (abs_sub _ _)
    _ ≤ (‖v' - v‖ + ‖v' - v‖) + (‖q' - q‖ + ‖q' - q‖) :=
        add_le_add
          (add_le_add (coord_diff_le_norm v' v c) (coord_diff_le_norm v' v p.2.1))
          (add_le_add (coord_diff_le_norm q' q p.1) (coord_diff_le_norm q' q p.2.2))
    _ = 2 * (‖v' - v‖ + ‖q' - q‖) := by ring

/-- `lem:unified_helper (v)` (`main.tex:1111`):
`|((1 - s_c(v')) (1 - s_c(q'))) / ((1 - s_c(v)) (1 - s_c(q))) - 1| ≤
  exp(2 * (‖v' - v‖_∞ + ‖q' - q‖_∞)) - 1` (for `2 ≤ k`). -/
theorem abs_one_sub_softmax_prod_ratio_sub_one_le (hk : 2 ≤ k) (v v' q q' : Fin k → ℝ)
    (c : Fin k) :
    |((1 - (Finset.univ : Finset (Fin k)).softmax v' c) *
          (1 - (Finset.univ : Finset (Fin k)).softmax q' c)) /
        ((1 - (Finset.univ : Finset (Fin k)).softmax v c) *
          (1 - (Finset.univ : Finset (Fin k)).softmax q c)) - 1| ≤
      Real.exp (2 * (‖v' - v‖ + ‖q' - q‖)) - 1 := by
  classical
  have _ : Nonempty (Fin k) := ⟨c⟩
  have hev_pos : 0 < ∑ j ∈ Finset.univ.erase c, Real.exp (v j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) (univ_erase_nonempty_of_two_le hk c)
  have heq_pos : 0 < ∑ j ∈ Finset.univ.erase c, Real.exp (q j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) (univ_erase_nonempty_of_two_le hk c)
  rw [one_sub_softmax_eq_div v' c, one_sub_softmax_eq_div q' c,
    one_sub_softmax_eq_div v c, one_sub_softmax_eq_div q c]
  let T := (Finset.univ.erase c ×ˢ Finset.univ.erase c) ×ˢ
    ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)))
  have hT : T.Nonempty :=
    ((univ_erase_nonempty_of_two_le hk c).product (univ_erase_nonempty_of_two_le hk c)).product
      (Finset.univ_nonempty.product Finset.univ_nonempty)
  have hrat : (((∑ j ∈ Finset.univ.erase c, Real.exp (v' j)) / ∑ i : Fin k, Real.exp (v' i)) *
        ((∑ j ∈ Finset.univ.erase c, Real.exp (q' j)) / ∑ i : Fin k, Real.exp (q' i))) /
      (((∑ j ∈ Finset.univ.erase c, Real.exp (v j)) / ∑ i : Fin k, Real.exp (v i)) *
        ((∑ j ∈ Finset.univ.erase c, Real.exp (q j)) / ∑ i : Fin k, Real.exp (q i))) =
      (∑ p ∈ T, Real.exp (v' p.1.1 + q' p.1.2 + v p.2.1 + q p.2.2)) /
        (∑ p ∈ T, Real.exp (v p.1.1 + q p.1.2 + v' p.2.1 + q' p.2.2)) := by
    simp only [T, Finset.sum_product, Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]
    field_simp [(sum_exp_pos_fin v c).ne', (sum_exp_pos_fin v' c).ne',
      (sum_exp_pos_fin q c).ne', (sum_exp_pos_fin q' c).ne', hev_pos.ne', heq_pos.ne']
  rw [hrat]
  refine abs_sum_exp_ratio_sub_one_le T hT _ _
    (mul_nonneg zero_le_two (add_nonneg (norm_nonneg _) (norm_nonneg _))) fun p _ ↦ ?_
  calc |(v' p.1.1 + q' p.1.2 + v p.2.1 + q p.2.2) - (v p.1.1 + q p.1.2 + v' p.2.1 + q' p.2.2)|
      = |((v' p.1.1 - v p.1.1) - (v' p.2.1 - v p.2.1)) +
          ((q' p.1.2 - q p.1.2) - (q' p.2.2 - q p.2.2))| := by ring_nf
    _ ≤ |(v' p.1.1 - v p.1.1) - (v' p.2.1 - v p.2.1)| +
          |(q' p.1.2 - q p.1.2) - (q' p.2.2 - q p.2.2)| := abs_add_le _ _
    _ ≤ (|v' p.1.1 - v p.1.1| + |v' p.2.1 - v p.2.1|) +
          (|q' p.1.2 - q p.1.2| + |q' p.2.2 - q p.2.2|) := add_le_add (abs_sub _ _) (abs_sub _ _)
    _ ≤ (‖v' - v‖ + ‖v' - v‖) + (‖q' - q‖ + ‖q' - q‖) :=
        add_le_add
          (add_le_add (coord_diff_le_norm v' v p.1.1) (coord_diff_le_norm v' v p.2.1))
          (add_le_add (coord_diff_le_norm q' q p.1.2) (coord_diff_le_norm q' q p.2.2))
    _ = 2 * (‖v' - v‖ + ‖q' - q‖) := by ring

/-- Cubic remainder bound `O(‖Δ‖^3)` on the second-order Taylor expansion of `ceLoss`
(repairing the `o(‖Δ‖^3)` claim in `lem:hessian`, `main.tex:991`). -/
theorem ceLoss_taylor_cubic_bound {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W Δ : Matrix (Fin k) (Fin d) ℝ) (hΔ : nk.eval Δ ≤ 1) :
    |ceLoss data (W + Δ) - ceLoss data W -
        Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data W) Δ -
        (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
          (Δ *ᵥ data.h i) ⬝ᵥ
            (softmaxCov (ceProb data W i) *ᵥ (Δ *ᵥ data.h i))| ≤
      3 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3 := by
  obtain ⟨ζ, hζ, hrem⟩ := ceLoss_taylor_lagrange data W Δ
  have hdiff : ceLoss data (W + Δ) - ceLoss data W -
      Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data W) Δ -
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
        (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data W i) *ᵥ (Δ *ᵥ data.h i)) =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
        ((Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data (W + ζ • Δ) i) *ᵥ (Δ *ᵥ data.h i)) -
          (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data W i) *ᵥ (Δ *ᵥ data.h i))) := by
    have hring : ∀ x y z w : ℝ, x + y + z - x - y - w = z - w := fun _ _ _ _ ↦ by ring
    rw [hrem, hring, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, abs_mul,
    abs_of_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (Nat.cast_nonneg n)))]
  by_cases hn : n = 0
  · subst hn; simp only [CharP.cast_eq_zero, mul_zero, div_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (assDataBound_pos hB).le 3))
      (Real.exp_nonneg _)) (pow_nonneg (nk.eval_nonneg Δ) 3)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpt : ∀ i : Fin n,
        |(Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data (W + ζ • Δ) i) *ᵥ (Δ *ᵥ data.h i)) -
            (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data W i) *ᵥ (Δ *ᵥ data.h i))| ≤
          6 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3 := fun i ↦ by
      have _ : Nonempty (Fin k) := ⟨data.y i⟩
      have _ : NeZero k := ⟨(Fin.pos (data.y i)).ne'⟩
      let s₁ := ceProb data (W + ζ • Δ) i
      let s₀ := ceProb data W i
      let u := Δ *ᵥ data.h i
      have hs₁0 : ∀ c, 0 ≤ s₁ c := fun c ↦ ceProb_nonneg data _ i c
      have hs₀0 : ∀ c, 0 ≤ s₀ c := fun c ↦ ceProb_nonneg data _ i c
      have hs₁1 : ∑ c : Fin k, s₁ c = 1 := sum_ceProb data _ i
      have hs₀1 : ∑ c : Fin k, s₀ c = 1 := sum_ceProb data _ i
      have hlin : ‖logit data W i - logit data (W + ζ • Δ) i‖ ≤ B * nk.eval Δ := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (assDataBound_pos hB).le (nk.eval_nonneg Δ))]
        intro c
        have hsub : (logit data W i - logit data (W + ζ • Δ) i) c = -(ζ * u c) := by
          simp [logit_apply, Matrix.add_mulVec, Matrix.smul_mulVec, u]
        rw [Real.norm_eq_abs, hsub, abs_neg, abs_mul, abs_of_pos hζ.1]
        calc ζ * |u c|
            ≤ 1 * (nk.eval Δ * B) :=
              mul_le_mul hζ.2.le (abs_mulVec_le_eval_mul hB nk Δ i c) (abs_nonneg _) zero_le_one
          _ = B * nk.eval Δ := by ring
      have hexp_le : Real.exp (2 * (B * nk.eval Δ)) - 1 ≤
          2 * B * Real.exp (2 * B) * nk.eval Δ := by
        have hx : 0 ≤ 2 * (B * nk.eval Δ) :=
          mul_nonneg zero_le_two (mul_nonneg (assDataBound_pos hB).le (nk.eval_nonneg Δ))
        have h1 : Real.exp (2 * (B * nk.eval Δ)) - 1 ≤
            (2 * (B * nk.eval Δ)) * Real.exp (2 * (B * nk.eval Δ)) := by
          have hadd := Real.add_one_le_exp (-(2 * (B * nk.eval Δ)))
          have hepos := Real.exp_pos (2 * (B * nk.eval Δ))
          have hmul := mul_le_mul_of_nonneg_right hadd hepos.le
          have hid : Real.exp (-(2 * (B * nk.eval Δ))) * Real.exp (2 * (B * nk.eval Δ)) = 1 := by
            rw [← Real.exp_add]; simp
          linarith
        have h2 : Real.exp (2 * (B * nk.eval Δ)) ≤ Real.exp (2 * B) :=
          Real.exp_le_exp.mpr (by nlinarith [(assDataBound_pos hB).le])
        calc Real.exp (2 * (B * nk.eval Δ)) - 1
            ≤ (2 * (B * nk.eval Δ)) * Real.exp (2 * (B * nk.eval Δ)) := h1
          _ ≤ (2 * (B * nk.eval Δ)) * Real.exp (2 * B) :=
              mul_le_mul_of_nonneg_left h2 hx
          _ = 2 * B * Real.exp (2 * B) * nk.eval Δ := by ring
      have hcoord : ∀ c : Fin k,
          |s₁ c - s₀ c| ≤ (2 * B * Real.exp (2 * B) * nk.eval Δ) * s₀ c := fun c ↦ by
        have hs0_pos : 0 < s₀ c := ceProb_pos data W i c
        have hrat := abs_softmax_ratio_sub_one_le (logit data W i) (logit data (W + ζ • Δ) i) c
        rw [← ceProb_def, ← ceProb_def] at hrat
        have hmul : s₀ c * |s₁ c / s₀ c - 1| = |s₁ c - s₀ c| := by
          rw [div_sub_one hs0_pos.ne', abs_div, abs_of_pos hs0_pos, mul_div_cancel₀ _ hs0_pos.ne']
        rw [← hmul, show (2 * B * Real.exp (2 * B) * nk.eval Δ) * s₀ c =
            s₀ c * (2 * B * Real.exp (2 * B) * nk.eval Δ) by ring]
        exact mul_le_mul_of_nonneg_left
          (hrat.trans ((sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1).trans hexp_le))
          (hs₀0 c)
      have hl1 : ∑ c : Fin k, |s₁ c - s₀ c| ≤ 2 * B * Real.exp (2 * B) * nk.eval Δ := by
        calc ∑ c : Fin k, |s₁ c - s₀ c|
            ≤ ∑ c : Fin k, (2 * B * Real.exp (2 * B) * nk.eval Δ) * s₀ c :=
              Finset.sum_le_sum fun c _ ↦ hcoord c
          _ = (2 * B * Real.exp (2 * B) * nk.eval Δ) * ∑ c : Fin k, s₀ c :=
              (Finset.mul_sum _ _ _).symm
          _ = 2 * B * Real.exp (2 * B) * nk.eval Δ := by rw [hs₀1, mul_one]
      have hu_inf : ∀ c : Fin k, |u c| ≤ B * nk.eval Δ := fun c ↦ by
        simpa [mul_comm] using abs_mulVec_le_eval_mul hB nk Δ i c
      have hexp_split : ∀ (s : Fin k → ℝ),
          u ⬝ᵥ (softmaxCov s *ᵥ u) = ∑ c : Fin k, s c * (u c) ^ 2 - (∑ c : Fin k, s c * u c) ^ 2 :=
        fun s ↦ by
          rw [dotProduct_mulVec_softmaxCov]
          have h1 : ∀ c : Fin k, s c * (u c - ∑ j : Fin k, s j * u j) * u c =
              s c * (u c) ^ 2 - (∑ j : Fin k, s j * u j) * (s c * u c) := fun c ↦ by ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
      rw [hexp_split s₁, hexp_split s₀]
      have hsub_eq : (∑ c : Fin k, s₁ c * (u c) ^ 2 - (∑ c : Fin k, s₁ c * u c) ^ 2) -
          (∑ c : Fin k, s₀ c * (u c) ^ 2 - (∑ c : Fin k, s₀ c * u c) ^ 2) =
          ∑ c : Fin k, (s₁ c - s₀ c) * (u c) ^ 2 -
            (∑ c : Fin k, (s₁ c - s₀ c) * u c) * (∑ c : Fin k, (s₁ c + s₀ c) * u c) := by
        simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      rw [hsub_eq]
      have hterm1 : |∑ c : Fin k, (s₁ c - s₀ c) * (u c) ^ 2| ≤
          2 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3 := by
        calc |∑ c : Fin k, (s₁ c - s₀ c) * (u c) ^ 2|
            ≤ ∑ c : Fin k, |(s₁ c - s₀ c) * (u c) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ c : Fin k, |s₁ c - s₀ c| * (u c) ^ 2 := by
              refine Finset.sum_congr rfl fun c _ ↦ by rw [abs_mul, abs_sq]
          _ ≤ ∑ c : Fin k, |s₁ c - s₀ c| * (B * nk.eval Δ) ^ 2 := by
              refine Finset.sum_le_sum fun c _ ↦
                mul_le_mul_of_nonneg_left (sq_le_sq' ?_ ?_) (abs_nonneg _)
              · linarith [neg_abs_le (u c), hu_inf c]
              · linarith [le_abs_self (u c), hu_inf c]
          _ = (∑ c : Fin k, |s₁ c - s₀ c|) * (B * nk.eval Δ) ^ 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * B * Real.exp (2 * B) * nk.eval Δ) * (B * nk.eval Δ) ^ 2 :=
              mul_le_mul_of_nonneg_right hl1 (sq_nonneg _)
          _ = 2 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3 := by ring
      have hterm2a : |∑ c : Fin k, (s₁ c - s₀ c) * u c| ≤
          2 * B ^ 2 * Real.exp (2 * B) * (nk.eval Δ) ^ 2 := by
        calc |∑ c : Fin k, (s₁ c - s₀ c) * u c|
            ≤ ∑ c : Fin k, |(s₁ c - s₀ c) * u c| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ c : Fin k, |s₁ c - s₀ c| * |u c| := by
              refine Finset.sum_congr rfl fun c _ ↦ abs_mul _ _
          _ ≤ ∑ c : Fin k, |s₁ c - s₀ c| * (B * nk.eval Δ) :=
              Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hu_inf c) (abs_nonneg _)
          _ = (∑ c : Fin k, |s₁ c - s₀ c|) * (B * nk.eval Δ) := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * B * Real.exp (2 * B) * nk.eval Δ) * (B * nk.eval Δ) :=
              mul_le_mul_of_nonneg_right hl1
                (mul_nonneg (assDataBound_pos hB).le (nk.eval_nonneg Δ))
          _ = 2 * B ^ 2 * Real.exp (2 * B) * (nk.eval Δ) ^ 2 := by ring
      have hterm2b : |∑ c : Fin k, (s₁ c + s₀ c) * u c| ≤ 2 * B * nk.eval Δ := by
        calc |∑ c : Fin k, (s₁ c + s₀ c) * u c|
            ≤ ∑ c : Fin k, |(s₁ c + s₀ c) * u c| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ c : Fin k, (s₁ c + s₀ c) * |u c| := by
              refine Finset.sum_congr rfl fun c _ ↦ by
                rw [abs_mul, abs_of_nonneg (add_nonneg (hs₁0 c) (hs₀0 c))]
          _ ≤ ∑ c : Fin k, (s₁ c + s₀ c) * (B * nk.eval Δ) :=
              Finset.sum_le_sum fun c _ ↦
                mul_le_mul_of_nonneg_left (hu_inf c) (add_nonneg (hs₁0 c) (hs₀0 c))
          _ = (∑ c : Fin k, (s₁ c + s₀ c)) * (B * nk.eval Δ) := (Finset.sum_mul _ _ _).symm
          _ = 2 * B * nk.eval Δ := by
              rw [Finset.sum_add_distrib, hs₁1, hs₀1]; ring
      have hterm2 : |(∑ c : Fin k, (s₁ c - s₀ c) * u c) * (∑ c : Fin k, (s₁ c + s₀ c) * u c)| ≤
          4 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3 := by
        rw [abs_mul]
        calc |∑ c : Fin k, (s₁ c - s₀ c) * u c| * |∑ c : Fin k, (s₁ c + s₀ c) * u c|
            ≤ (2 * B ^ 2 * Real.exp (2 * B) * (nk.eval Δ) ^ 2) * (2 * B * nk.eval Δ) :=
              mul_le_mul hterm2a hterm2b (abs_nonneg _) (by positivity)
          _ = 4 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3 := by ring
      calc |∑ c : Fin k, (s₁ c - s₀ c) * (u c) ^ 2 -
              (∑ c : Fin k, (s₁ c - s₀ c) * u c) * (∑ c : Fin k, (s₁ c + s₀ c) * u c)|
          ≤ |∑ c : Fin k, (s₁ c - s₀ c) * (u c) ^ 2| +
              |(∑ c : Fin k, (s₁ c - s₀ c) * u c) * (∑ c : Fin k, (s₁ c + s₀ c) * u c)| :=
            abs_sub _ _
        _ ≤ 2 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3 +
              4 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3 := add_le_add hterm1 hterm2
        _ = 6 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3 := by ring
    calc (1 / (2 * (n : ℝ))) * |∑ i : Fin n,
            ((Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data (W + ζ • Δ) i) *ᵥ (Δ *ᵥ data.h i)) -
              (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data W i) *ᵥ (Δ *ᵥ data.h i)))|
        ≤ (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
            |(Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data (W + ζ • Δ) i) *ᵥ (Δ *ᵥ data.h i)) -
              (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data W i) *ᵥ (Δ *ᵥ data.h i))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (2 * (n : ℝ))) * ∑ _ : Fin n, (6 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
      _ = 3 * B ^ 3 * Real.exp (2 * B) * (nk.eval Δ) ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
          ring

/-- Asymptotic `O((nk.eval Δ)^3)` remainder for the 2nd-order Taylor expansion of `ceLoss`
around `W` (when `AssDataBound data B` holds). -/
theorem ceLoss_taylor_isBigO_cube {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W : Matrix (Fin k) (Fin d) ℝ) :
    (fun Δ : Matrix (Fin k) (Fin d) ℝ ↦
        ceLoss data (W + Δ) - ceLoss data W -
          Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data W) Δ -
          (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
            (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data W i) *ᵥ (Δ *ᵥ data.h i)))
      =O[nhds (0 : Matrix (Fin k) (Fin d) ℝ)]
        (fun Δ : Matrix (Fin k) (Fin d) ℝ ↦ (nk.eval Δ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (3 * B ^ 3 * Real.exp (2 * B)) ?_
  have hball : ∀ᶠ Δ in nhds (0 : Matrix (Fin k) (Fin d) ℝ), nk.eval Δ ≤ 1 := by
    have hcont : Continuous (nk.eval (k := k) (d := d)) := nk.continuous_eval
    have hlt : nk.eval (0 : Matrix (Fin k) (Fin d) ℝ) < 1 := by simp
    exact ((hcont.tendsto 0).eventually (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le
  refine hball.mono fun Δ hΔ ↦ ?_
  have hnorm_pow : ‖(nk.eval Δ) ^ 3‖ = (nk.eval Δ) ^ 3 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (nk.eval_nonneg Δ) 3)]
  rw [Real.norm_eq_abs, hnorm_pow]
  exact ceLoss_taylor_cubic_bound hB nk W Δ hΔ

/-- Consequently, the 2nd-order CE Taylor remainder is `o((nk.eval Δ)^2)` as `Δ → 0`. -/
theorem ceLoss_taylor_isLittleO_sq {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W : Matrix (Fin k) (Fin d) ℝ) :
    (fun Δ : Matrix (Fin k) (Fin d) ℝ ↦
        ceLoss data (W + Δ) - ceLoss data W -
          Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data W) Δ -
          (1 / (2 * (n : ℝ))) * ∑ i : Fin n,
            (Δ *ᵥ data.h i) ⬝ᵥ (softmaxCov (ceProb data W i) *ᵥ (Δ *ᵥ data.h i)))
      =o[nhds (0 : Matrix (Fin k) (Fin d) ℝ)]
        (fun Δ : Matrix (Fin k) (Fin d) ℝ ↦ (nk.eval Δ) ^ 2) := by
  have hbig := ceLoss_taylor_isBigO_cube hB nk W
  have hpow : (fun Δ : Matrix (Fin k) (Fin d) ℝ ↦ (nk.eval Δ) ^ 3)
      =o[nhds (0 : Matrix (Fin k) (Fin d) ℝ)]
        (fun Δ : Matrix (Fin k) (Fin d) ℝ ↦ (nk.eval Δ) ^ 2) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : Continuous (nk.eval (k := k) (d := d)) := nk.continuous_eval
    have hlt : nk.eval (0 : Matrix (Fin k) (Fin d) ℝ) < c := by simp [hc]
    refine ((hcont.tendsto 0).eventually (Iio_mem_nhds hlt)).mono fun Δ hΔ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (nk.eval_nonneg Δ) 3),
      abs_of_nonneg (pow_nonneg (nk.eval_nonneg Δ) 2)]
    nlinarith [sq_nonneg (nk.eval Δ), nk.eval_nonneg Δ]
  exact hbig.trans_isLittleO hpow

/-! ### 5. Gradient, Loss, Separability, and Proxy Ratio Lemmas (App. C) -/

/-- Lower bound of `lem:lemma_main_G` / `lem:G and gradient`:
`maxMargin data nk * ceProxy data W ≤ nk.dual.eval (ceGrad data W)` (for `0 < n`, `2 ≤ k`). -/
theorem maxMargin_mul_ceProxy_le_dual_ceGrad (data : Dataset n k d) (nk : MatrixNormKind)
    (W : Matrix (Fin k) (Fin d) ℝ) (hn : 0 < n) (hk : 2 ≤ k) :
    maxMargin data nk * ceProxy data W ≤ nk.dual.eval (ceGrad data W) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨A, hA_norm, hA_max⟩ := exists_isMax_maxMargin data nk
  have h1 := unnormMargin_mul_ceProxy_le_frobeniusBilin_neg_ceGrad data W A hn hk
  rw [hA_max] at h1
  have hhold : Matrix.frobeniusBilin (Fin k) (Fin d) A (-ceGrad data W) ≤
      nk.eval A * nk.dual.eval (-ceGrad data W) := by
    rw [← Matrix.matInner_eq_frobeniusBilin]
    exact nk.isDualNormPair.inner_le A (-ceGrad data W)
  have h2 : nk.eval A * nk.dual.eval (-ceGrad data W) ≤ nk.dual.eval (ceGrad data W) := by
    rw [nk.dual.eval_neg]
    calc nk.eval A * nk.dual.eval (ceGrad data W)
        ≤ 1 * nk.dual.eval (ceGrad data W) :=
          mul_le_mul_of_nonneg_right hA_norm (nk.dual.eval_nonneg _)
      _ = nk.dual.eval (ceGrad data W) := one_mul _
  exact h1.trans (hhold.trans h2)

/-- Upper bound of `lem:properties_of_G_L_main (i)` / `lem:G and gradient`:
under `AssDataBound data B`, `nk.dual.eval (ceGrad data W) ≤ 2 * B * ceProxy data W`. -/
theorem dual_ceGrad_le_two_mul_ceProxy {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W : Matrix (Fin k) (Fin d) ℝ) :
    nk.dual.eval (ceGrad data W) ≤ 2 * B * ceProxy data W := by
  have hl1_term : ∀ i : Fin n,
      Matrix.entryL1Norm
          (Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) (data.h i)) ≤
        2 * B * (1 - ceProb data W i (data.y i)) := fun i ↦ by
    rw [← Matrix.entryLPNorm_one_eq_entryL1Norm, Matrix.entryLPNorm_vecMulVec le_rfl]
    have hl1_vec :
        ‖WithLp.toLp 1 (Pi.single (data.y i) (1 : ℝ) - ceProb data W i)‖ =
          2 * (1 - ceProb data W i (data.y i)) := by
      classical
      rw [PiLp.norm_eq_sum (ENNReal.toReal_one ▸ zero_lt_one)]
      simp only [ENNReal.toReal_one, Real.norm_eq_abs, Real.rpow_one, Pi.sub_apply,
        Pi.single_apply, div_one]
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun c : Fin k ↦ |(if c = data.y i then (1 : ℝ) else 0) - ceProb data W i c|)
        (Finset.mem_univ (data.y i))).symm
      rw [hsplit]
      have hy : |(if data.y i = data.y i then (1 : ℝ) else 0) - ceProb data W i (data.y i)| =
          1 - ceProb data W i (data.y i) := by
        simp only [↓reduceIte, abs_of_nonneg (sub_nonneg.mpr (ceProb_le_one data W i _))]
      have hrest : ∑ c ∈ Finset.univ.erase (data.y i),
          |(if c = data.y i then (1 : ℝ) else 0) - ceProb data W i c| =
          1 - ceProb data W i (data.y i) := by
        have hterm : ∀ c ∈ Finset.univ.erase (data.y i),
            |(if c = data.y i then (1 : ℝ) else 0) - ceProb data W i c| =
              ceProb data W i c := fun c hc ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hc), zero_sub,
            abs_neg, abs_of_nonneg (ceProb_nonneg data W i c)]
        rw [Finset.sum_congr rfl hterm]
        have hfilt : Finset.univ.filter (· ≠ data.y i) = Finset.univ.erase (data.y i) := by
          ext c; simp [Finset.mem_erase]
        rw [← hfilt, one_sub_ceProb_eq_sum]
      rw [hy, hrest]; ring
    rw [hl1_vec]
    have h1nn : 0 ≤ 2 * (1 - ceProb data W i (data.y i)) := by
      linarith [ceProb_le_one data W i (data.y i)]
    calc 2 * (1 - ceProb data W i (data.y i)) * ‖WithLp.toLp 1 (data.h i)‖
        ≤ 2 * (1 - ceProb data W i (data.y i)) * B :=
          mul_le_mul_of_nonneg_left (assDataBound_le hB i) h1nn
      _ = 2 * B * (1 - ceProb data W i (data.y i)) := by ring
  calc nk.dual.eval (ceGrad data W)
      ≤ Matrix.entryL1Norm (ceGrad data W) := nk.dual_eval_le_entryL1Norm _
    _ = (1 / (n : ℝ)) * Matrix.entryL1Norm (∑ i : Fin n,
          Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) (data.h i)) := by
        rw [ceGrad_def, ← Matrix.entryLPNorm_one_eq_entryL1Norm,
          ← Matrix.entryLPNorm_one_eq_entryL1Norm, Matrix.entryLPNorm_smul le_rfl,
          abs_neg, abs_of_nonneg (by positivity)]
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
          Matrix.entryL1Norm
            (Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) (data.h i)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Matrix.entryLPNorm_one_eq_entryL1Norm]
        have hsum : ∀ s : Finset (Fin n),
            Matrix.entryLPNorm 1 (∑ i ∈ s,
                Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) (data.h i)) ≤
              ∑ i ∈ s, Matrix.entryLPNorm 1
                (Matrix.vecMulVec (Pi.single (data.y i) (1 : ℝ) - ceProb data W i) (data.h i)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi]
            exact (Matrix.entryLPNorm_add_le le_rfl _ _).trans (add_le_add le_rfl ih)
        simpa [Matrix.entryLPNorm_one_eq_entryL1Norm] using hsum Finset.univ
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, 2 * B * (1 - ceProb data W i (data.y i)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hl1_term i) (by positivity)
    _ = 2 * B * ceProxy data W := by
        rw [ceProxy_def, ← Finset.mul_sum]; ring

/-- Lipschitz loss difference bound `lem:l_fast_bound` (`main.tex:1201-1206`):
under `AssDataBound data B`, `|ceLoss data W - ceLoss data W₀| ≤ 2 * B * nk.eval (W - W₀)`. -/
theorem abs_ceLoss_sub_le {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W W₀ : Matrix (Fin k) (Fin d) ℝ) :
    |ceLoss data W - ceLoss data W₀| ≤ 2 * B * nk.eval (W - W₀) := by
  open scoped Matrix.Norms.Frobenius in
  let φ : ℝ → ℝ := fun t ↦ ceLoss data (W₀ + t • (W - W₀))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (Matrix.frobeniusBilin (Fin k) (Fin d)
        (ceGrad data (W₀ + t • (W - W₀))) (W - W₀)) t := fun t _ ↦
    hasDerivAt_ceLoss_line data W₀ (W - W₀) t
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one hcont
    fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩
  have hdiff : ceLoss data W - ceLoss data W₀ =
      Matrix.frobeniusBilin (Fin k) (Fin d) (ceGrad data (W₀ + ξ • (W - W₀))) (W - W₀) := by
    have h0 : φ 0 = ceLoss data W₀ := by simp [φ]
    have h1 : φ 1 = ceLoss data W := by simp [φ]
    rw [sub_zero, div_one, h1, h0] at hslope
    exact hslope.symm
  rw [hdiff]
  have hinner : |Matrix.frobeniusBilin (Fin k) (Fin d)
        (ceGrad data (W₀ + ξ • (W - W₀))) (W - W₀)| ≤
      nk.dual.eval (ceGrad data (W₀ + ξ • (W - W₀))) * nk.eval (W - W₀) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [neg_le, ← map_neg, ← Matrix.matInner_eq_frobeniusBilin]
      simpa only [nk.eval_neg] using
        nk.isDualNormPair.symm.inner_le (ceGrad data (W₀ + ξ • (W - W₀))) (-(W - W₀))
    · rw [← Matrix.matInner_eq_frobeniusBilin]
      exact nk.isDualNormPair.symm.inner_le (ceGrad data (W₀ + ξ • (W - W₀))) (W - W₀)
  have hgrad : nk.dual.eval (ceGrad data (W₀ + ξ • (W - W₀))) ≤ 2 * B :=
    (dual_ceGrad_le_two_mul_ceProxy hB nk _).trans
      (mul_le_of_le_one_right (mul_nonneg zero_le_two (assDataBound_pos hB).le)
        (ceProxy_le_one data _))
  exact hinner.trans (mul_le_mul_of_nonneg_right hgrad (nk.eval_nonneg _))

/-- Scalar inequality `e^{-x} ≤ 1 - x + x^2 / 2` for `x ≥ 0` (`main.tex:1234`). -/
private lemma exp_neg_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t - (1 - Real.exp (-t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
      ring
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert (h1.add h2).sub h3 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(hg_deriv t).deriv]
    have hbound : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    linarith
  have hg0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [g, neg_zero, Real.exp_zero] at hg0
  linarith

/-- Lower bound `ceProxy data W ≤ ceLoss data W` (`lem:G and L (i)` upper ratio `≤ 1`,
`main.tex:1219`). -/
theorem ceProxy_le_ceLoss (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    ceProxy data W ≤ ceLoss data W := by
  rw [ceProxy_def, ceLoss_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (one_div_nonneg.mpr (Nat.cast_nonneg n))
  have hpos := ceProb_pos data W i (data.y i)
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- Lower bound `ceLoss data W * (1 - n * ceLoss data W / 2) ≤ ceProxy data W`
(`lem:G and L (i)` lower ratio bound `1 - n L(W) / 2 ≤ G(W) / L(W)`, `main.tex:1219`). -/
theorem ceLoss_mul_one_sub_le_ceProxy (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    ceLoss data W - (n : ℝ) * (ceLoss data W) ^ 2 / 2 ≤ ceProxy data W := by
  by_cases hn : n = 0
  · subst hn; simp [ceLoss_def, ceProxy_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let a : Fin n → ℝ := fun i ↦ -Real.log (ceProb data W i (data.y i))
    have ha_nn : ∀ i : Fin n, 0 ≤ a i := fun i ↦
      neg_nonneg.mpr (Real.log_nonpos (ceProb_nonneg data W i _) (ceProb_le_one data W i _))
    have hpt : ∀ i : Fin n, a i - (a i) ^ 2 / 2 ≤ 1 - ceProb data W i (data.y i) := fun i ↦ by
      have hexp : Real.exp (-a i) = ceProb data W i (data.y i) := by
        simp [a, Real.exp_log (ceProb_pos data W i _)]
      linarith [exp_neg_le_one_sub_add_sq (ha_nn i)]
    have hsq_sum : ∑ i : Fin n, (a i) ^ 2 ≤ (∑ i : Fin n, a i) ^ 2 := by
      have hsub : (∑ i : Fin n, a i) ^ 2 - ∑ i : Fin n, (a i) ^ 2 =
          ∑ i : Fin n, a i * (∑ j ∈ Finset.univ.erase i, a j) := by
        classical
        have h1 : (∑ i : Fin n, a i) ^ 2 = ∑ i : Fin n, a i * ∑ j : Fin n, a j := by
          rw [sq, Finset.sum_mul]
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsplit := (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)).symm
        rw [hsplit]; ring
      have hnn : 0 ≤ ∑ i : Fin n, a i * (∑ j ∈ Finset.univ.erase i, a j) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (Finset.sum_nonneg fun j _ ↦ ha_nn j)
      linarith
    have hL : ceLoss data W = (1 / (n : ℝ)) * ∑ i : Fin n, a i := by
      rw [ceLoss_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    have hG : ceProxy data W = (1 / (n : ℝ)) * ∑ i : Fin n, (1 - ceProb data W i (data.y i)) :=
      ceProxy_def data W
    rw [hL, hG]
    have hsum_ineq : ∑ i : Fin n, a i - (∑ i : Fin n, a i) ^ 2 / 2 ≤
        ∑ i : Fin n, (1 - ceProb data W i (data.y i)) := by
      calc ∑ i : Fin n, a i - (∑ i : Fin n, a i) ^ 2 / 2
          ≤ ∑ i : Fin n, a i - (∑ i : Fin n, (a i) ^ 2) / 2 := by linarith
        _ = ∑ i : Fin n, (a i - (a i) ^ 2 / 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        _ ≤ ∑ i : Fin n, (1 - ceProb data W i (data.y i)) := Finset.sum_le_sum fun i _ ↦ hpt i
    have hdiv := mul_le_mul_of_nonneg_left hsum_ineq (one_div_nonneg.mpr hn_pos.le)
    have hid : (1 / (n : ℝ)) * (∑ i : Fin n, a i - (∑ i : Fin n, a i) ^ 2 / 2) =
        (1 / (n : ℝ)) * ∑ i : Fin n, a i -
          (n : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, a i) ^ 2 / 2 := by
      field_simp [hn_pos.ne']
    linarith

/-- Ratio formulation of `lem:G and L (i)` when `0 < ceLoss data W`:
`1 - (n * ceLoss data W) / 2 ≤ ceProxy data W / ceLoss data W` and
`ceProxy data W / ceLoss data W ≤ 1`. -/
theorem ceProxy_div_ceLoss_bounds {data : Dataset n k d} {W : Matrix (Fin k) (Fin d) ℝ}
    (hL : 0 < ceLoss data W) :
    1 - (n : ℝ) * ceLoss data W / 2 ≤ ceProxy data W / ceLoss data W ∧
      ceProxy data W / ceLoss data W ≤ 1 := by
  refine ⟨?_, (div_le_one hL).mpr (ceProxy_le_ceLoss data W)⟩
  rw [le_div_iff₀ hL]
  have h := ceLoss_mul_one_sub_le_ceProxy data W
  linarith [show (1 - (n : ℝ) * ceLoss data W / 2) * ceLoss data W =
    ceLoss data W - (n : ℝ) * (ceLoss data W) ^ 2 / 2 by ring]

/-- `lem:G and L (ii)` first trigger: if `ceLoss data W ≤ Real.log 2 / n`, then
`ceLoss data W ≤ 2 * ceProxy data W`. -/
theorem ceLoss_le_two_mul_ceProxy_of_ceLoss_le {data : Dataset n k d}
    {W : Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n)
    (hL : ceLoss data W ≤ Real.log 2 / (n : ℝ)) :
    ceLoss data W ≤ 2 * ceProxy data W := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hnL : (n : ℝ) * ceLoss data W ≤ 1 :=
    ((mul_le_mul_of_nonneg_left hL hn_pos.le).trans (by rw [mul_div_cancel₀ _ hn_pos.ne'])).trans
      hlog2
  have h1 : ceLoss data W - (n : ℝ) * (ceLoss data W) ^ 2 / 2 ≤ ceProxy data W :=
    ceLoss_mul_one_sub_le_ceProxy data W
  have h2 : ceLoss data W / 2 ≤ ceLoss data W - (n : ℝ) * (ceLoss data W) ^ 2 / 2 := by
    have hLnn : 0 ≤ ceLoss data W := ceLoss_nonneg data W
    nlinarith
  linarith

/-- Scalar inequality `-log x ≤ 2 * (1 - x)` on `[1 / 2, 1]` (`main.tex:1236`). -/
private lemma neg_log_le_two_mul_one_sub {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 1) :
    -Real.log x ≤ 2 * (1 - x) := by
  have hxpos : 0 < x := by linarith
  have hlog_inv : -Real.log x = Real.log (x⁻¹) := (Real.log_inv x).symm
  have hinv_le : x⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hxpos]
    linarith
  rw [hlog_inv]
  calc Real.log (x⁻¹)
      ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    _ = (1 - x) / x := by field_simp [hxpos.ne']
    _ ≤ (1 - x) / (1 / 2) := div_le_div_of_nonneg_left (sub_nonneg.mpr hx2) (by norm_num) hx1
    _ = 2 * (1 - x) := by ring

/-- `lem:G and L (ii)` second trigger: if `ceProxy data W ≤ 1 / (2 * n)`, then
`ceLoss data W ≤ 2 * ceProxy data W`. -/
theorem ceLoss_le_two_mul_ceProxy_of_ceProxy_le {data : Dataset n k d}
    {W : Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n)
    (hG : ceProxy data W ≤ 1 / (2 * (n : ℝ))) :
    ceLoss data W ≤ 2 * ceProxy data W := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_le : ∑ i : Fin n, (1 - ceProb data W i (data.y i)) ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hG hn_pos.le
    rw [ceProxy_def, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
    refine hmul.trans_eq ?_
    field_simp [hn_pos.ne']
  have hpt_prob : ∀ i : Fin n, 1 / 2 ≤ ceProb data W i (data.y i) := fun i ↦ by
    have hle : 1 - ceProb data W i (data.y i) ≤ ∑ j : Fin n, (1 - ceProb data W j (data.y j)) :=
      Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (ceProb_le_one data W j _))
        (Finset.mem_univ i)
    linarith
  rw [ceLoss_def, ceProxy_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hn_pos.le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    neg_log_le_two_mul_one_sub (hpt_prob i) (ceProb_le_one data W i _)

/-- Low CE loss implies weak separability (`lem:sep`, `main.tex:1244-1249`):
if `ceLoss data W ≤ Real.log 2 / n`, then `0 ≤ logitDiff data W i c` for all `i` and `c ≠ y_i`. -/
theorem logitDiff_nonneg_of_ceLoss_le {data : Dataset n k d} {W : Matrix (Fin k) (Fin d) ℝ}
    (hn : 0 < n) (hL : ceLoss data W ≤ Real.log 2 / (n : ℝ)) (i : Fin n) (c : Fin k)
    (hc : c ≠ data.y i) : 0 ≤ logitDiff data W i c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_log : ∑ j : Fin n,
      Real.log (1 + ∑ c' ∈ Finset.univ.filter (· ≠ data.y j),
        Real.exp (-logitDiff data W j c')) ≤ Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left hL hn_pos.le
    rw [ceLoss_eq_log_one_add_sum_exp, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
    refine hmul.trans_eq ?_
    field_simp [hn_pos.ne']
  have hterm_log : Real.log (1 + ∑ c' ∈ Finset.univ.filter (· ≠ data.y i),
      Real.exp (-logitDiff data W i c')) ≤ Real.log 2 := by
    refine (Finset.single_le_sum
      (f := fun j : Fin n ↦ Real.log (1 + ∑ c' ∈ Finset.univ.filter (· ≠ data.y j),
        Real.exp (-logitDiff data W j c')))
      (fun j _ ↦ Real.log_nonneg ?_) (Finset.mem_univ i)).trans hsum_log
    linarith [Finset.sum_nonneg fun c' (_ : c' ∈ Finset.univ.filter (· ≠ data.y j)) ↦
      Real.exp_nonneg (-logitDiff data W j c')]
  have hsum_exp : 1 + ∑ c' ∈ Finset.univ.filter (· ≠ data.y i),
      Real.exp (-logitDiff data W i c') ≤ 2 := by
    have hpos : 0 < 1 + ∑ c' ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data W i c') := by
      linarith [Finset.sum_nonneg fun c' (_ : c' ∈ Finset.univ.filter (· ≠ data.y i)) ↦
        Real.exp_nonneg (-logitDiff data W i c')]
    exact (Real.log_le_log_iff hpos zero_lt_two).mp hterm_log
  have hexp_le1 : Real.exp (-logitDiff data W i c) ≤ 1 := by
    have hmem : c ∈ Finset.univ.filter (· ≠ data.y i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have hsingle := Finset.single_le_sum (fun c' _ ↦ Real.exp_nonneg (-logitDiff data W i c')) hmem
    linarith
  have hneg_le0 : -logitDiff data W i c ≤ 0 := Real.exp_le_one_iff.mp hexp_le1
  linarith

/-- Ratio of `ceProxy` under max-norm perturbation (`lem:G_ratio_main` / `lem:G_ratio`,
`main.tex:375, 1275`): under `AssDataBound data B`, for `2 ≤ k`,
`ceProxy data (W - (ψ * η) • Δ) ≤ Real.exp (2 * B * |ψ * η| * entryMaxNorm Δ) * ceProxy data W`.
-/
theorem ceProxy_sub_smul_le_entryMaxNorm {data : Dataset n k d} {B : ℝ}
    (hB : AssDataBound data B) (hk : 2 ≤ k) (W Δ : Matrix (Fin k) (Fin d) ℝ) (ψ η : ℝ) :
    ceProxy data (W - (ψ * η) • Δ) ≤
      Real.exp (2 * B * |ψ * η| * Matrix.entryMaxNorm Δ) * ceProxy data W := by
  have hpt : ∀ i : Fin n,
      1 - ceProb data (W - (ψ * η) • Δ) i (data.y i) ≤
        Real.exp (2 * B * |ψ * η| * Matrix.entryMaxNorm Δ) *
          (1 - ceProb data W i (data.y i)) := fun i ↦ by
    have _ : Nonempty (Fin k) := ⟨data.y i⟩
    have hpos : 0 < 1 - ceProb data W i (data.y i) := by
      let c₀ : Fin k := if data.y i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hc₀ : c₀ ≠ data.y i := by
        dsimp only [c₀]
        split_ifs with h
        · intro heq
          have hval : (1 : ℕ) = 0 := congrArg Fin.val (heq.trans h)
          omega
        · exact Ne.symm h
      rw [one_sub_ceProb_eq_sum]
      exact Finset.sum_pos (fun c _ ↦ ceProb_pos data W i c)
        ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩⟩
    have hrat := abs_one_sub_softmax_ratio_sub_one_le hk
      (logit data W i) (logit data (W - (ψ * η) • Δ) i) (data.y i)
    have hle1 : (1 - ceProb data (W - (ψ * η) • Δ) i (data.y i)) /
        (1 - ceProb data W i (data.y i)) ≤
        Real.exp (2 * ‖logit data W i - logit data (W - (ψ * η) • Δ) i‖) := by
      have h := (abs_le.mp hrat).2
      rw [← ceProb_def, ← ceProb_def] at h
      linarith
    have hnorm : ‖logit data W i - logit data (W - (ψ * η) • Δ) i‖ ≤
        B * |ψ * η| * Matrix.entryMaxNorm Δ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (assDataBound_pos hB).le (abs_nonneg _))
        (Matrix.entryMaxNorm_nonneg Δ))]
      intro c
      have hsub : (logit data W i - logit data (W - (ψ * η) • Δ) i) c =
          (ψ * η) * (Δ *ᵥ data.h i) c := by
        simp [logit_apply, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [Real.norm_eq_abs, hsub, abs_mul]
      have hmul := abs_mulVec_le_eval_mul hB MatrixNormKind.signGDNorm Δ i c
      rw [MatrixNormKind.signGDNorm_eval] at hmul
      calc |ψ * η| * |(Δ *ᵥ data.h i) c|
          ≤ |ψ * η| * (Matrix.entryMaxNorm Δ * B) := mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
        _ = B * |ψ * η| * Matrix.entryMaxNorm Δ := by ring
    have hexp : Real.exp (2 * ‖logit data W i - logit data (W - (ψ * η) • Δ) i‖) ≤
        Real.exp (2 * B * |ψ * η| * Matrix.entryMaxNorm Δ) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hnorm zero_le_two])
    exact (div_le_iff₀ hpos).mp (hle1.trans hexp)
  rw [ceProxy_def, ceProxy_def, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg n))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hpt i

/-- `lem:G_ratio_main` / `lem:G_ratio` (`main.tex:375, 1275`) for any `nk : MatrixNormKind`:
for `0 ≤ ψ`, `0 ≤ η`, and `2 ≤ k`,
`ceProxy data (W - (ψ * η) • Δ) ≤ Real.exp (2 * B * ψ * η * nk.eval Δ) * ceProxy data W`. -/
theorem ceProxy_sub_smul_le {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (hk : 2 ≤ k) (W Δ : Matrix (Fin k) (Fin d) ℝ)
    {ψ η : ℝ} (hψ : 0 ≤ ψ) (hη : 0 ≤ η) :
    ceProxy data (W - (ψ * η) • Δ) ≤
      Real.exp (2 * B * ψ * η * nk.eval Δ) * ceProxy data W := by
  have h1 := ceProxy_sub_smul_le_entryMaxNorm hB hk W Δ ψ η
  refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (ceProxy_nonneg data W))
  rw [abs_of_nonneg (mul_nonneg hψ hη)]
  calc 2 * B * (ψ * η) * Matrix.entryMaxNorm Δ
      = 2 * B * ψ * η * Matrix.entryMaxNorm Δ := by ring
    _ ≤ 2 * B * ψ * η * nk.eval Δ :=
        mul_le_mul_of_nonneg_left (nk.entryMaxNorm_le_eval Δ)
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (assDataBound_pos hB).le) hψ) hη)

end GradAndHessian

end Papers.arxiv_2502_04664
