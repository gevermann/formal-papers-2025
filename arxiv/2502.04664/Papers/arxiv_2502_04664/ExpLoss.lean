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

public import Papers.arxiv_2502_04664.NSD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Multiclass Exponential Loss Analysis and NSD Convergence (`arXiv:2502.04664v1`)
Formalizes Appendix F.1 (`sec:app_other_losses`, `main.tex:1622-1641`): `expProxy_eq_expLoss`,
`expLoss_pos`, `expLoss_zero_eq`, `unnormMargin_mul_expProxy_le_frobeniusBilin_neg_expGrad`,
`maxMargin_mul_expProxy_le_dual_expGrad`, `dual_expGrad_le_two_mul_expProxy`,
`hasDerivAt_expGrad_line`, `expLoss_taylor_lagrange`, `expLoss_hessian_bound`,
`expProxy_sub_smul_le`, `expLoss_nsd_descent_add`, `expLoss_nsd_descent`,
`expLoss_nsd_unnormMargin`, `expLoss_nsd_marginGap`, and `expLoss_nsd_marginGap_rates`. -/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_04664

/-! ### 1. Proxy Identity, Positivity, Value at Zero, and Gradient Sandwich -/

section ExpBasics

variable {n k d : ℕ}

/-- Exact coincidence of the exponential proxy and loss (`main.tex:1638-1640`). -/
theorem expProxy_eq_expLoss (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ) :
    expProxy data W = expLoss data W := expProxy_def data W

/-- Strict positivity of `expLoss` when `0 < n` and `2 ≤ k`. -/
theorem expLoss_pos (data : Dataset n k d) (W : Matrix (Fin k) (Fin d) ℝ)
    (hn : 0 < n) (hk : 2 ≤ k) : 0 < expLoss data W := by
  obtain ⟨⟨i₀, c₀⟩, hp⟩ := offDiagPairs_nonempty data hn hk
  have hinner : 0 < ∑ c ∈ Finset.univ.filter (· ≠ data.y i₀),
      Real.exp (-logitDiff data W i₀ c) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
  have hle := Finset.single_le_sum (f := fun i : Fin n ↦
    ∑ c ∈ Finset.univ.filter (· ≠ data.y i), Real.exp (-logitDiff data W i c))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ i₀)
  rw [expLoss_def]; exact mul_pos (div_pos one_pos (Nat.cast_pos.mpr hn)) (hinner.trans_le hle)

/-- Exact value `expLoss data 0 = ((k - 1 : ℕ) : ℝ)` when `0 < n`. -/
theorem expLoss_zero_eq (data : Dataset n k d) (hn : 0 < n) :
    expLoss data 0 = ((k - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      Real.exp (-logitDiff data 0 i c) = ((k - 1 : ℕ) : ℝ) := fun i ↦ by
    simp_rw [show ∀ c : Fin k, Real.exp (-logitDiff data 0 i c) = 1 from fun c ↦ by
      simp [logitDiff_def], Finset.filter_ne', Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [expLoss_def]; simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, one_div, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Margin-proxy lower bound `unnormMargin data A * expProxy data W ≤ ⟨A, -∇L_exp(W)⟩_F`. -/
theorem unnormMargin_mul_expProxy_le_frobeniusBilin_neg_expGrad (data : Dataset n k d)
    (W A : Matrix (Fin k) (Fin d) ℝ) (hn : 0 < n) (hk : 2 ≤ k) :
    unnormMargin data A * expProxy data W ≤
      Matrix.frobeniusBilin (Fin k) (Fin d) A (-expGrad data W) := by
  rw [frobeniusBilin_neg_expGrad, expProxy_def, expLoss_def, mul_comm (unnormMargin data A),
    mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left
    (unnormMargin_le data A hn hk (Finset.mem_filter.mp hc).2) (Real.exp_nonneg _)

/-- Dual-gradient lower bound `maxMargin data nk * expProxy data W ≤ nk.dual.eval (expGrad data W)`
when `0 < n` and `2 ≤ k`. -/
theorem maxMargin_mul_expProxy_le_dual_expGrad (data : Dataset n k d) (nk : MatrixNormKind)
    (W : Matrix (Fin k) (Fin d) ℝ) (hn : 0 < n) (hk : 2 ≤ k) :
    maxMargin data nk * expProxy data W ≤ nk.dual.eval (expGrad data W) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨A, hA_norm, hA_max⟩ := exists_isMax_maxMargin data nk
  have h1 := unnormMargin_mul_expProxy_le_frobeniusBilin_neg_expGrad data W A hn hk
  rw [hA_max] at h1
  have hhold : Matrix.frobeniusBilin (Fin k) (Fin d) A (-expGrad data W) ≤
      nk.eval A * nk.dual.eval (-expGrad data W) := by
    rw [← Matrix.matInner_eq_frobeniusBilin]; exact nk.isDualNormPair.inner_le A (-expGrad data W)
  rw [nk.dual.eval_neg] at hhold
  exact h1.trans (hhold.trans (mul_le_of_le_one_left (nk.dual.eval_nonneg _) hA_norm))

private lemma entryL1Norm_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin k) (Fin d) ℝ) :
    Matrix.entryL1Norm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, Matrix.entryL1Norm (f x) := by
  classical
  simp_rw [← Matrix.entryLPNorm_one_eq_entryL1Norm]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (Matrix.entryLPNorm_add_le le_rfl _ _).trans (add_le_add le_rfl ih)

/-- Dual-gradient upper bound `nk.dual.eval (expGrad data W) ≤ 2 * B * expProxy data W` under
`AssDataBound data B`. -/
theorem dual_expGrad_le_two_mul_expProxy {data : Dataset n k d} {B : ℝ}
    (hB : AssDataBound data B) (nk : MatrixNormKind) (W : Matrix (Fin k) (Fin d) ℝ) :
    nk.dual.eval (expGrad data W) ≤ 2 * B * expProxy data W := by
  have hl1_vec : ∀ (i : Fin n) (c : Fin k),
      ‖WithLp.toLp 1 ((Pi.single (data.y i) (1 : ℝ) : Fin k → ℝ) - Pi.single c 1)‖ ≤ 2 := by
    intro i c; let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    have hsub : WithLp.toLp 1 ((Pi.single (data.y i) (1 : ℝ) : Fin k → ℝ) - Pi.single c 1) =
        WithLp.toLp 1 (Pi.single (data.y i) (1 : ℝ)) - WithLp.toLp 1 (Pi.single c 1) := rfl
    rw [hsub]; refine (norm_sub_le _ _).trans_eq ?_
    rw [PiLp.toLp_single, PiLp.toLp_single, PiLp.norm_single, PiLp.norm_single,
      Real.norm_eq_abs, abs_one]; norm_num
  have hl1_term : ∀ (i : Fin n) (c : Fin k),
      Matrix.entryL1Norm (Real.exp (-logitDiff data W i c) • Matrix.vecMulVec
          ((Pi.single (data.y i) (1 : ℝ) : Fin k → ℝ) - Pi.single c 1) (data.h i)) ≤
        2 * B * Real.exp (-logitDiff data W i c) := fun i c ↦ by
    rw [← Matrix.entryLPNorm_one_eq_entryL1Norm, Matrix.entryLPNorm_smul le_rfl,
      abs_of_pos (Real.exp_pos _), Matrix.entryLPNorm_vecMulVec le_rfl]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hl1_vec i c) (assDataBound_le hB i)
      (norm_nonneg _) zero_le_two) (Real.exp_nonneg _)).trans_eq (by ring)
  have hsum_bd : Matrix.entryL1Norm (∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data W i c) • Matrix.vecMulVec
          ((Pi.single (data.y i) (1 : ℝ) : Fin k → ℝ) - Pi.single c 1) (data.h i)) ≤
      ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        2 * B * Real.exp (-logitDiff data W i c) :=
    (entryL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (entryL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ hl1_term i c))
  calc nk.dual.eval (expGrad data W) ≤ Matrix.entryL1Norm (expGrad data W) :=
        nk.dual_eval_le_entryL1Norm _
    _ = (1 / (n : ℝ)) * Matrix.entryL1Norm (∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          Real.exp (-logitDiff data W i c) • Matrix.vecMulVec
            ((Pi.single (data.y i) (1 : ℝ) : Fin k → ℝ) - Pi.single c 1) (data.h i)) := by
        rw [expGrad_def, ← Matrix.entryLPNorm_one_eq_entryL1Norm,
          ← Matrix.entryLPNorm_one_eq_entryL1Norm, Matrix.entryLPNorm_smul le_rfl, abs_neg,
          abs_of_nonneg (by positivity)]
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          2 * B * Real.exp (-logitDiff data W i c) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = 2 * B * expProxy data W := by simp_rw [← Finset.mul_sum, expProxy_def, expLoss_def]; ring

end ExpBasics

/-! ### 2. Second-Order Taylor Lagrange Remainder and Hessian Bound -/

section ExpTaylor

variable {n k d : ℕ}

/-- Second directional derivative of `t ↦ expLoss data (W + t • Δ)` along `Δ`. -/
theorem hasDerivAt_expGrad_line (data : Dataset n k d) (W Δ : Matrix (Fin k) (Fin d) ℝ)
    (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Matrix.frobeniusBilin (Fin k) (Fin d) (expGrad data (W + s • Δ)) Δ)
      ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data (W + t • Δ) i c) * (logitDiff data Δ i c) ^ 2) t := by
  have hld : ∀ (i : Fin n) (c : Fin k),
      HasDerivAt (fun s : ℝ ↦ -logitDiff data (W + s • Δ) i c) (-logitDiff data Δ i c) t := by
    intro i c
    rw [show (fun s : ℝ ↦ -logitDiff data (W + s • Δ) i c) =
        fun s ↦ -logitDiff data W i c + s * (-logitDiff data Δ i c) by
      ext s; simp [logitDiff_def, Matrix.add_mulVec, Matrix.smul_mulVec]; ring]
    simpa using ((hasDerivAt_id t).mul_const (-logitDiff data Δ i c)).const_add
      (-logitDiff data W i c)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s : ℝ ↦ ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data (W + s • Δ) i c) * logitDiff data Δ i c)
        (∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          -(Real.exp (-logitDiff data (W + t • Δ) i c) * (logitDiff data Δ i c) ^ 2)) t := by
    intro i _; refine HasDerivAt.fun_sum fun c _ ↦ ?_
    convert (hld i c).exp.mul_const (logitDiff data Δ i c) using 1; ring
  have hscaled := (HasDerivAt.fun_sum hterm).const_mul (-(1 / (n : ℝ)))
  have hfn : (fun s : ℝ ↦ -(1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data (W + s • Δ) i c) * logitDiff data Δ i c) =
      fun s : ℝ ↦ Matrix.frobeniusBilin (Fin k) (Fin d) (expGrad data (W + s • Δ)) Δ := by
    ext s; rw [Matrix.frobeniusBilin_symm, ← neg_neg (expGrad data (W + s • Δ)), map_neg,
      frobeniusBilin_neg_expGrad]; ring
  have hval : -(1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        -(Real.exp (-logitDiff data (W + t • Δ) i c) * (logitDiff data Δ i c) ^ 2) =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data (W + t • Δ) i c) * (logitDiff data Δ i c) ^ 2 := by
    simp_rw [Finset.sum_neg_distrib]; ring
  rwa [hfn, hval] at hscaled

/-- Exact second-order Lagrange remainder expansion for `expLoss` (`ζ ∈ (0, 1)`). -/
theorem expLoss_taylor_lagrange (data : Dataset n k d) (W Δ : Matrix (Fin k) (Fin d) ℝ) :
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 1,
      expLoss data (W + Δ) =
        expLoss data W + Matrix.frobeniusBilin (Fin k) (Fin d) (expGrad data W) Δ +
          (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
            Real.exp (-logitDiff data (W + ζ • Δ) i c) * (logitDiff data Δ i c) ^ 2 := by
  obtain ⟨ζ, hζ, hrem⟩ := taylor_lagrange_unit
    (φ := fun t ↦ expLoss data (W + t • Δ))
    (φ' := fun t ↦ Matrix.frobeniusBilin (Fin k) (Fin d) (expGrad data (W + t • Δ)) Δ)
    (φ'' := fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
      Real.exp (-logitDiff data (W + t • Δ) i c) * (logitDiff data Δ i c) ^ 2)
    (fun t _ ↦ hasDerivAt_expLoss_line data W Δ t) (fun t _ ↦ hasDerivAt_expGrad_line data W Δ t)
  refine ⟨ζ, hζ, ?_⟩; rw [one_smul, zero_smul, add_zero] at hrem; rw [hrem]; ring

/-- Second-order Hessian quadratic bound for `expLoss` under `AssDataBound data B`. -/
theorem expLoss_hessian_bound {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W Δ : Matrix (Fin k) (Fin d) ℝ) (ζ : ℝ) :
    (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data (W + ζ • Δ) i c) * (logitDiff data Δ i c) ^ 2 ≤
      2 * B ^ 2 * (nk.eval Δ) ^ 2 * expProxy data (W + ζ • Δ) := by
  have hpt : ∀ (i : Fin n) (c : Fin k),
      Real.exp (-logitDiff data (W + ζ • Δ) i c) * (logitDiff data Δ i c) ^ 2 ≤
        Real.exp (-logitDiff data (W + ζ • Δ) i c) * (4 * B ^ 2 * (nk.eval Δ) ^ 2) := fun i c ↦
    mul_le_mul_of_nonneg_left ((sq_abs (logitDiff data Δ i c)).symm ▸ (pow_le_pow_left₀
      (abs_nonneg _) (abs_logitDiff_le_two_mul_eval_mul hB nk Δ i c) 2).trans_eq (by ring))
      (Real.exp_nonneg _)
  calc (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          Real.exp (-logitDiff data (W + ζ • Δ) i c) * (logitDiff data Δ i c) ^ 2
      ≤ (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
          Real.exp (-logitDiff data (W + ζ • Δ) i c) * (4 * B ^ 2 * (nk.eval Δ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun c _ ↦ hpt i c) (by positivity)
    _ = 2 * B ^ 2 * (nk.eval Δ) ^ 2 * expProxy data (W + ζ • Δ) := by
        simp_rw [← Finset.sum_mul, expProxy_eq_expLoss, expLoss_def, one_div, mul_inv]; ring

end ExpTaylor

/-! ### 3. Perturbation Ratio, NSD Descent, Margin Bound, and Convergence Rates -/

section ExpNSD

variable {n k d : ℕ}

/-- Perturbation ratio bound for `expProxy` under `AssDataBound data B` (`0 ≤ ψ`, `0 ≤ η`). -/
theorem expProxy_sub_smul_le {data : Dataset n k d} {B : ℝ} (hB : AssDataBound data B)
    (nk : MatrixNormKind) (W Δ : Matrix (Fin k) (Fin d) ℝ)
    {ψ η : ℝ} (hψ : 0 ≤ ψ) (hη : 0 ≤ η) :
    expProxy data (W - (ψ * η) • Δ) ≤ Real.exp (2 * B * ψ * η * nk.eval Δ) * expProxy data W := by
  have hpt : ∀ (i : Fin n) (c : Fin k), Real.exp (-logitDiff data (W - (ψ * η) • Δ) i c) ≤
      Real.exp (2 * B * ψ * η * nk.eval Δ) * Real.exp (-logitDiff data W i c) := fun i c ↦ by
    have hlin : -logitDiff data (W - (ψ * η) • Δ) i c =
        ψ * η * logitDiff data Δ i c + (-logitDiff data W i c) := by
      simp [logitDiff_def, Matrix.sub_mulVec, Matrix.smul_mulVec]; ring
    have hbd : ψ * η * logitDiff data Δ i c ≤ 2 * B * ψ * η * nk.eval Δ :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (abs_logitDiff_le_two_mul_eval_mul hB nk Δ i c)) (mul_nonneg hψ hη)).trans_eq (by ring)
    rw [hlin, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbd) (Real.exp_nonneg _)
  rw [expProxy_eq_expLoss, expProxy_eq_expLoss, expLoss_def, expLoss_def, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg n))
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
    by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ ↦ hpt i c

/-- Unfactored one-step NSD descent bound for `expLoss`. -/
theorem expLoss_nsd_descent_add {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ}
    {η : ℕ → ℝ} {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s)
    (hW : IsNSDTraj nk (expGrad data) η W Δ) (t : ℕ) :
    expLoss data (W (t + 1)) ≤
      expLoss data (W t) - maxMargin data nk * η t * expLoss data (W t) +
        2 * (η t) ^ 2 * B ^ 2 * Real.exp (2 * B * η 0) * expLoss data (W t) := by
  have hB_pos := assDataBound_pos hB; have hηt_nn := hη_nn t; let step := -(η t • Δ t)
  obtain ⟨ζ, hζ, hrem⟩ := expLoss_taylor_lagrange data (W t) step
  rw [← show W (t + 1) = W t + step by rw [isNSDTraj_update hW t, sub_eq_add_neg]] at hrem
  have hfo : Matrix.frobeniusBilin (Fin k) (Fin d) (expGrad data (W t)) step ≤
      -(maxMargin data nk * η t * expLoss data (W t)) := by
    simp only [step, map_neg, map_smul, smul_eq_mul, isSteepestStep_inner_eq (isNSDTraj_step hW t)]
    have hdual := maxMargin_mul_expProxy_le_dual_expGrad data nk (W t) hn hk
    rw [expProxy_eq_expLoss] at hdual; nlinarith [mul_le_mul_of_nonneg_left hdual hηt_nn]
  have hsn : nk.eval step ≤ η t := by
    rw [show step = (-η t) • Δ t by simp [step], nk.eval_smul, abs_neg, abs_of_nonneg hηt_nn]
    exact mul_le_of_le_one_right hηt_nn (isSteepestStep_norm_le (isNSDTraj_step hW t))
  have hso : (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (· ≠ data.y i),
        Real.exp (-logitDiff data (W t + ζ • step) i c) * (logitDiff data step i c) ^ 2 ≤
      2 * (η t) ^ 2 * B ^ 2 * expProxy data (W t + ζ • step) :=
    (expLoss_hessian_bound hB nk (W t) step ζ).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nk.eval_nonneg step) hsn 2)
        (by positivity : 0 ≤ 2 * B ^ 2)).trans_eq (by ring))
      (expProxy_eq_expLoss data _ ▸ expLoss_nonneg data _))
  have hratio : expProxy data (W t + ζ • step) ≤ Real.exp (2 * B * η 0) * expLoss data (W t) := by
    rw [show W t + ζ • step = W t - (ζ * η t) • Δ t by simp [step, smul_smul, sub_eq_add_neg]]
    refine (expProxy_sub_smul_le hB nk (W t) (Δ t) hζ.1.le hηt_nn).trans ?_
    rw [expProxy_eq_expLoss]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (expLoss_nonneg data (W t))
    nlinarith [mul_le_of_le_one_right (mul_nonneg hζ.1.le hηt_nn)
      (isSteepestStep_norm_le (isNSDTraj_step hW t)),
      (mul_le_of_le_one_left hηt_nn hζ.2.le).trans (hη_anti (Nat.zero_le t)), hB_pos.le]
  linarith [mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * (η t) ^ 2 * B ^ 2)]

/-- Factored one-step NSD descent bound for `expLoss` under `AssSep`. -/
theorem expLoss_nsd_descent {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s)
    (hW : IsNSDTraj nk (expGrad data) η W Δ) (t : ℕ) :
    expLoss data (W (t + 1)) ≤ expLoss data (W t) - maxMargin data nk * η t *
      (1 - (2 * B ^ 2 * Real.exp (2 * B * η 0) / maxMargin data nk) * η t) *
      expLoss data (W t) := by
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  refine (expLoss_nsd_descent_add hn hk hB hη_anti hη_nn hW t).trans_eq ?_
  field_simp [hγ.ne']; ring

private lemma expLoss_le_exp_range {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ}
    {η : ℕ → ℝ} {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hB : AssDataBound data B)
    (hη_nn : ∀ s, 0 ≤ η s) (hW : IsNSDTraj nk (expGrad data) η W Δ) (m : ℕ) :
    expLoss data (W m) ≤ Real.exp (2 * B * ∑ s ∈ Finset.range m, η s) * expLoss data (W 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr := (show W (m + 1) = W m - (1 * η m) • Δ m by rw [one_mul, isNSDTraj_update hW m]) ▸
      expProxy_sub_smul_le hB nk (W m) (Δ m) zero_le_one (hη_nn m)
    rw [expProxy_eq_expLoss, expProxy_eq_expLoss] at hr
    have hbd : 2 * B * 1 * η m * nk.eval (Δ m) ≤ 2 * B * η m :=
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg zero_le_two (assDataBound_pos hB).le)
        (hη_nn m)) (isSteepestStep_norm_le (isNSDTraj_step hW m))).trans_eq' (by ring)
    have hstep : expLoss data (W (m + 1)) ≤ Real.exp (2 * B * η m) * expLoss data (W m) :=
      hr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbd) (expLoss_nonneg data (W m)))
    refine (hstep.trans (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _))).trans_eq ?_
    rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring

/-- NSD unnormalized margin lower bound for `expLoss` (`t₁ ≤ t`). -/
theorem expLoss_nsd_unnormMargin {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ}
    {η : ℕ → ℝ} {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k)
    (hB : AssDataBound data B) (hη_anti : Antitone η) (hη_nn : ∀ s, 0 ≤ η s)
    (hW : IsNSDTraj nk (expGrad data) η W Δ) {t₁ t : ℕ} (ht : t₁ ≤ t) :
    maxMargin data nk * ∑ s ∈ Finset.Ico t₁ t, η s -
        2 * B ^ 2 * Real.exp (2 * B * η 0) * ∑ s ∈ Finset.Ico t₁ t, (η s) ^ 2 -
        Real.log ((n : ℝ) * expLoss data (W t₁)) ≤ unnormMargin data (W t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let γ := maxMargin data nk; let α₂ := 2 * B ^ 2 * Real.exp (2 * B * η 0)
  have hL_bd : expLoss data (W t) ≤ expLoss data (W t₁) *
      Real.exp (-γ * ∑ s ∈ Finset.Ico t₁ t, η s + α₂ * ∑ s ∈ Finset.Ico t₁ t, (η s) ^ 2) := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hfac : expLoss data (W (m + 1)) ≤ expLoss data (W m) *
          (1 - γ * η m + α₂ * (η m) ^ 2) :=
        (expLoss_nsd_descent_add hn hk hB hη_anti hη_nn hW m).trans_eq (by dsimp only [γ, α₂]; ring)
      have harg := Real.add_one_le_exp (-γ * η m + α₂ * (η m) ^ 2)
      refine ((hfac.trans (mul_le_mul_of_nonneg_left (by linarith) (expLoss_nonneg data _))).trans
        (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _))).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
      dsimp only [γ, α₂]; ring_nf
  obtain ⟨i, c, hc, hmargin⟩ := exists_eq_unnormMargin data (W t) hn hk
  have hexp_bd : Real.exp (-unnormMargin data (W t)) ≤ (n : ℝ) * expLoss data (W t) := by
    rw [hmargin, expLoss_def, one_div, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    exact (Finset.single_le_sum (f := fun c' : Fin k ↦ Real.exp (-logitDiff data (W t) i c'))
      (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)).trans
      (Finset.single_le_sum (f := fun j : Fin n ↦ ∑ c' ∈ Finset.univ.filter (· ≠ data.y j),
        Real.exp (-logitDiff data (W t) j c'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ i))
  have hL_pos : 0 < (n : ℝ) * expLoss data (W t₁) := mul_pos hn_pos (expLoss_pos data (W t₁) hn hk)
  have h1 := hexp_bd.trans (mul_le_mul_of_nonneg_left hL_bd hn_pos.le)
  rw [← mul_assoc, ← Real.exp_log hL_pos, ← Real.exp_add] at h1; linarith [Real.exp_le_exp.mp h1]

/-- General NSD margin-gap convergence theorem for `expLoss` under `AssSep`, `AssLR1`, and
`AssDataBound`. -/
theorem expLoss_nsd_marginGap {data : Dataset n k d} {nk : MatrixNormKind} {B : ℝ} {η : ℕ → ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hη : AssLR1 η) (hB : AssDataBound data B) (hW : IsNSDTraj nk (expGrad data) η W Δ) :
    ∃ (t₁ T₀ : ℕ) (C : ℝ), t₁ ≤ T₀ ∧ 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        C * (1 + Real.log (n : ℝ) + ∑ s ∈ Finset.range t₁, η s +
            ∑ s ∈ Finset.Ico t₁ t, (η s) ^ 2) / ∑ s ∈ Finset.range t, η s := by
  have hγ : 0 < maxMargin data nk := (assSep_iff_maxMargin_pos data nk hn hk).mp hsep
  have hB_pos := assDataBound_pos hB; have hη_anti := assLR1_antitone hη
  have hη_pos := assLR1_pos hη; have hη_nn : ∀ s, 0 ≤ η s := fun s ↦ (hη_pos s).le
  let γ := maxMargin data nk; let α₂ := 2 * B ^ 2 * Real.exp (2 * B * η 0)
  have hγ' : 0 < γ := hγ; have hα₂_pos : 0 < α₂ := by positivity
  obtain ⟨t₁, ht₁⟩ := ((assLR1_tendsto hη).eventually
    (gt_mem_nhds (div_pos hγ' (mul_pos zero_lt_two hα₂_pos)))).exists_forall_of_atTop
  have hsmall : ∀ s, t₁ ≤ s → α₂ * η s ≤ γ / 2 := fun s hs ↦
    (mul_le_mul_of_nonneg_left (ht₁ s hs).le hα₂_pos.le).trans_eq (by field_simp [hα₂_pos.ne'])
  have hdec : ∀ m, t₁ ≤ m → expLoss data (W m) ≤
      expLoss data (W t₁) * Real.exp (-(γ / 2) * ∑ s ∈ Finset.Ico t₁ m, η s) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hfac : expLoss data (W (m + 1)) ≤ (1 - (γ / 2) * η m) * expLoss data (W m) := by
        nlinarith [expLoss_nsd_descent_add hn hk hB hη_anti hη_nn hW m,
          mul_le_mul_of_nonneg_right (hsmall m hm) (hη_nn m), expLoss_nonneg data (W m)]
      refine ((hfac.trans (mul_le_mul_of_nonneg_right ((Real.add_one_le_exp
        (-(γ / 2) * η m)).trans_eq' (by ring)) (expLoss_nonneg data _))).trans
        (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _))).trans_eq ?_
      rw [Finset.sum_Ico_succ_top hm, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf
  let S₁ := ∑ s ∈ Finset.range t₁, η s
  let M := max S₁ (max (4 * max 0 (Real.log ((n : ℝ) * expLoss data (W t₁))) / γ)
    (2 * max 0 (Real.log (expLoss data (W t₁))) / γ + 1))
  have hex : ∃ t : ℕ, max t₁ 1 ≤ t ∧ M < ∑ s ∈ Finset.Ico t₁ t, η s := by
    by_contra! hno; refine assLR1_not_summable hη (summable_of_sum_range_le
      (c := ∑ s ∈ Finset.range (max t₁ 1), η s + max M 0) hη_nn fun t ↦ ?_)
    rcases le_or_gt t (max t₁ 1) with ht | ht
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
        fun _ _ _ ↦ hη_nn _).trans (by linarith [le_max_right M 0])
    · rw [← Finset.sum_range_add_sum_Ico η (le_trans (le_max_left t₁ 1) ht.le)]
      have hsub : S₁ ≤ ∑ s ∈ Finset.range (max t₁ 1), η s :=
        Finset.sum_le_sum_of_subset_of_nonneg (f := η) (Finset.range_mono (le_max_left t₁ 1))
          fun _ _ _ ↦ hη_nn _
      linarith [hno t ht.le, le_max_left M 0]
  obtain ⟨T₀, hT₀_ge, hT₀_sum⟩ := hex
  let C₀ := max (γ * nk.eval (W 0) + max 0 (Real.log (expLoss data (W 0))) + 1)
    (max (γ + 2 * B) (max 1 α₂))
  have h1_le : 1 ≤ C₀ := le_trans (by
    have h0 : 0 ≤ γ * nk.eval (W 0) + max 0 (Real.log (expLoss data (W 0))) :=
      add_nonneg (mul_nonneg hγ.le (nk.eval_nonneg _)) (le_max_left _ _)
    linarith) (le_max_left _ _)
  refine ⟨t₁, T₀, 8 * C₀, (le_max_left t₁ 1).trans hT₀_ge, by positivity, fun t ht ↦ ?_⟩
  have ht₁_le : t₁ ≤ t := (le_max_left t₁ 1).trans (hT₀_ge.trans ht)
  let S₂ := ∑ s ∈ Finset.Ico t₁ t, η s; let S := ∑ s ∈ Finset.range t, η s
  let Q := ∑ s ∈ Finset.Ico t₁ t, (η s) ^ 2
  have hM_lt : M < S₂ := hT₀_sum.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_right ht) fun _ _ _ ↦ hη_nn _)
  have hloss_lt : expLoss data (W t) < 1 := by
    have heq : (γ / 2) * (2 * max 0 (Real.log (expLoss data (W t₁))) / γ + 1) =
        max 0 (Real.log (expLoss data (W t₁))) + γ / 2 := by field_simp [hγ'.ne']
    have harg : Real.log (expLoss data (W t₁)) < (γ / 2) * S₂ := by
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt ((le_max_right _ _).trans
        (le_max_right _ _)) hM_lt) (half_pos hγ'), le_max_right 0 (Real.log (expLoss data (W t₁)))]
    have hexp_lt : Real.exp (-(γ / 2) * S₂) < (expLoss data (W t₁))⁻¹ := by
      rw [← Real.exp_log (expLoss_pos data (W t₁) hn hk), ← Real.exp_neg]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact (hdec t ht₁_le).trans_lt ((mul_lt_mul_of_pos_left hexp_lt
      (expLoss_pos data (W t₁) hn hk)).trans_eq (mul_inv_cancel₀ (expLoss_pos data _ hn hk).ne'))
  have hnorm_pos : 0 < nk.eval (W t) := lt_of_le_of_ne (nk.eval_nonneg _) fun h0 ↦ by
    have h1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    linarith [expLoss_zero_eq data hn, (nk.eval_eq_zero_iff (W t)).mp h0.symm ▸ hloss_lt]
  refine ⟨hnorm_pos, ?_⟩
  have hS_split : S = S₁ + S₂ := (Finset.sum_range_add_sum_Ico η ht₁_le).symm
  have hS_pos : 0 < S := lt_of_lt_of_le (hη_pos 0) (Finset.single_le_sum (f := η)
    (fun _ _ ↦ hη_nn _) (Finset.mem_range.mpr ((le_max_right t₁ 1).trans (hT₀_ge.trans ht))))
  have hmargin := expLoss_nsd_unnormMargin hn hk hB hη_anti hη_nn hW ht₁_le
  have hnorm_ge : S / 8 ≤ nk.eval (W t) := by
    have hQ_le : α₂ * Q ≤ (γ / 2) * S₂ := by
      dsimp only [Q, S₂]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun s hs ↦ by nlinarith [hsmall s (Finset.mem_Ico.mp hs).1, hη_nn s]
    have heq : (γ / 4) * (4 * max 0 (Real.log ((n : ℝ) * expLoss data (W t₁))) / γ) =
        max 0 (Real.log ((n : ℝ) * expLoss data (W t₁))) := by field_simp [hγ'.ne']
    have hlog_le : Real.log ((n : ℝ) * expLoss data (W t₁)) ≤ (γ / 4) * S₂ := by
      linarith [mul_le_mul_of_nonneg_left (((le_max_left _ _).trans (le_max_right S₁ _)).trans
        hM_lt.le) (by positivity : 0 ≤ γ / 4),
        le_max_right 0 (Real.log ((n : ℝ) * expLoss data (W t₁)))]
    have hS_le : S ≤ 2 * S₂ := by linarith [le_max_left S₁ (max (4 * max 0
      (Real.log ((n : ℝ) * expLoss data (W t₁))) / γ)
      (2 * max 0 (Real.log (expLoss data (W t₁))) / γ + 1))]
    have hq : (γ / 4) * S₂ ≤ unnormMargin data (W t) := by
      dsimp only [S₂, Q] at hmargin hQ_le hlog_le ⊢; linarith
    nlinarith [unnormMargin_le_maxMargin_mul data nk (W t) hn hk]
  have hlog_bd : Real.log ((n : ℝ) * expLoss data (W t₁)) ≤
      Real.log (n : ℝ) + 2 * B * S₁ + Real.log (expLoss data (W 0)) := by
    have hL0 := expLoss_pos data (W 0) hn hk
    have hl := Real.log_le_log (mul_pos (Nat.cast_pos.mpr hn) (expLoss_pos data (W t₁) hn hk))
      (mul_le_mul_of_nonneg_left (expLoss_le_exp_range hB hη_nn hW t₁) (Nat.cast_nonneg n))
    rw [Real.log_mul (Nat.cast_pos.mpr hn).ne' (mul_pos (Real.exp_pos _) hL0).ne',
      Real.log_mul (Real.exp_pos _).ne' hL0.ne', Real.log_exp] at hl; linarith
  have hnum_le : γ * nk.eval (W t) - unnormMargin data (W t) ≤
      C₀ * (1 + Real.log (n : ℝ) + S₁ + Q) := by
    have h1 : γ * nk.eval (W 0) + max 0 (Real.log (expLoss data (W 0))) + 1 ≤ C₀ := le_max_left _ _
    have h2 : γ + 2 * B ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : α₂ ≤ C₀ := (le_max_right 1 α₂).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hsub : γ * nk.eval (W t) - unnormMargin data (W t) ≤
        γ * nk.eval (W 0) + max 0 (Real.log (expLoss data (W 0))) + Real.log (n : ℝ) +
          (γ + 2 * B) * S₁ + α₂ * Q := by
      dsimp only [S₁, S, Q, S₂] at hS_split hmargin hlog_bd ⊢
      nlinarith [nsd_eval_le nk hη_nn hW t, hγ.le, le_max_right 0 (Real.log (expLoss data (W 0)))]
    nlinarith [mul_le_mul_of_nonneg_right h1_le (Real.log_nonneg (Nat.one_le_cast.mpr hn)),
      mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun s _ ↦ hη_nn s : 0 ≤ S₁),
      mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun s _ ↦ sq_nonneg (η s) : 0 ≤ Q)]
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hnorm_pos).mpr
    (unnormMargin_le_maxMargin_mul data nk (W t) hn hk))), neg_sub,
    show γ - unnormMargin data (W t) / nk.eval (W t) =
      (γ * nk.eval (W t) - unnormMargin data (W t)) / nk.eval (W t) by field_simp [hnorm_pos.ne']]
  have hRHS_nn : 0 ≤ C₀ * (1 + Real.log (n : ℝ) + S₁ + Q) := mul_nonneg (by positivity)
    (add_nonneg (add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hn)))
      (Finset.sum_nonneg fun _ _ ↦ hη_nn _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact (div_le_div₀ hRHS_nn hnum_le (by positivity) hnorm_ge).trans_eq (by ring)

private lemma expLoss_nsd_marginGap_rate_core {data : Dataset n k d} {nk : MatrixNormKind}
    {B c a : ℝ} {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k)
    (hsep : AssSep data) (hB : AssDataBound data B) (hc : 0 < c) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hW : IsNSDTraj nk (expGrad data) (powerLR c a) W Δ) {T₁ : ℕ} {g den : ℕ → ℝ}
    {M_Q c_den : ℝ} (hMQ : 0 < M_Q) (hcden : 0 < c_den)
    (hlogn_le : ∀ t, T₁ ≤ t → Real.log (n : ℝ) + 1 ≤ g t)
    (hQ_bd : ∀ M t, T₁ ≤ t → ∑ s ∈ Finset.Ico M t, (powerLR c a s) ^ 2 ≤ M_Q * g t)
    (hden_bd : ∀ t, T₁ ≤ t → c_den * den t ≤ ∑ s ∈ Finset.range t, powerLR c a s)
    (hden_pos : ∀ t, T₁ ≤ t → 0 < den t) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤ C * g t / den t := by
  have hη := powerLR_satisfies_assLR1 hc ha0 ha1
  obtain ⟨t₁, T_gap, C, _, hC, hgap⟩ := expLoss_nsd_marginGap hn hk hsep hη hB hW
  let S₁ := ∑ s ∈ Finset.range t₁, powerLR c a s
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun s _ ↦ powerLR_nonneg hc.le a s
  refine ⟨C * (1 + S₁ + M_Q) / c_den, max T_gap T₁, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨hnorm_pos, hbd⟩ := hgap t ((le_max_left _ _).trans ht); refine ⟨hnorm_pos, ?_⟩
  have ht₁ : T₁ ≤ t := (le_max_right _ _).trans ht; have hg := hlogn_le t ht₁
  have hg_nn : 0 ≤ g t :=
    (add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) zero_le_one).trans hg
  have hden := hden_bd t ht₁; have hdpos := hden_pos t ht₁
  have hsum_pos := lt_of_lt_of_le (mul_pos hcden hdpos) hden
  have hnum : 1 + Real.log (n : ℝ) + S₁ + ∑ s ∈ Finset.Ico t₁ t, (powerLR c a s) ^ 2 ≤
      (1 + S₁ + M_Q) * g t := by
    have h1 : 1 + Real.log (n : ℝ) + S₁ ≤ (1 + S₁) * (Real.log (n : ℝ) + 1) := by
      nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hn)]
    nlinarith [hQ_bd t₁ t ht₁, mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1 + S₁)]
  calc |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk|
      ≤ C * ((1 + S₁ + M_Q) * g t) / ∑ s ∈ Finset.range t, powerLR c a s :=
        hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hC.le) hsum_pos.le)
    _ ≤ C * (1 + S₁ + M_Q) * g t / (c_den * den t) :=
        (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hC.le (by positivity)) hg_nn)
          (mul_pos hcden hdpos) hden).trans_eq' (by ring)
    _ = C * (1 + S₁ + M_Q) / c_den * g t / den t := by ring

/-- Unified four-regime margin convergence rates for `expLoss` under `powerLR c a` (`0 < a ≤ 1`).
-/
theorem expLoss_nsd_marginGap_rates {data : Dataset n k d} {nk : MatrixNormKind} {B c a : ℝ}
    {W Δ : ℕ → Matrix (Fin k) (Fin d) ℝ} (hn : 0 < n) (hk : 2 ≤ k) (hsep : AssSep data)
    (hB : AssDataBound data B) (hc : 0 < c) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hW : IsNSDTraj nk (expGrad data) (powerLR c a) W Δ) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ ∀ t, T₀ ≤ t → 0 < nk.eval (W t) ∧
      |unnormMargin data (W t) / nk.eval (W t) - maxMargin data nk| ≤
        if a < 1 / 2 then
          C * ((t : ℝ) ^ (1 - 2 * a) + Real.log (n : ℝ) + 1) / (t : ℝ) ^ (1 - a)
        else if a = 1 / 2 then
          C * (Real.log (t : ℝ) + Real.log (n : ℝ) + 1) / (t : ℝ) ^ (1 / 2 : ℝ)
        else if a < 1 then
          C * (Real.log (n : ℝ) + 1) / (t : ℝ) ^ (1 - a)
        else C * (Real.log (n : ℝ) + 1) / Real.log (t : ℝ) := by
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  by_cases hlt : a < 1 / 2
  · simp only [hlt, ↓reduceIte]
    have ⟨h12a, h1a⟩ : 0 < 1 - 2 * a ∧ 0 < 1 - a := ⟨by linarith, by linarith⟩
    obtain ⟨T_sum, hT_sum, hsum_lb⟩ := sum_powerLR_ge_rpow hc ha0.le (by linarith : a < 1)
    exact expLoss_nsd_marginGap_rate_core hn hk hsep hB hc ha0 ha1 hW
      (g := fun t ↦ (t : ℝ) ^ (1 - 2 * a) + Real.log (n : ℝ) + 1) (den := fun t ↦ (t : ℝ) ^ (1 - a))
      (div_pos (mul_pos (sq_pos_of_pos hc) (Real.rpow_pos_of_pos zero_lt_two _)) h12a)
      (div_pos hc (mul_pos zero_lt_two h1a))
      (fun t _ ↦ by linarith [Real.rpow_nonneg (Nat.cast_nonneg t) (1 - 2 * a)])
      (fun M t ht ↦ (sum_powerLR_sq_le_lt_half ha0.le hlt c M (hT_sum.trans ht)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      hsum_lb (fun t ht ↦ Real.rpow_pos_of_pos (by exact_mod_cast hT_sum.trans ht) _)
  · by_cases heq : a = 1 / 2
    · subst heq; simp only [lt_irrefl, ↓reduceIte]
      obtain ⟨T_sum, hT_sum, hsum_lb⟩ :=
        sum_powerLR_ge_rpow hc (a := 1 / 2) (by norm_num) (by norm_num)
      refine expLoss_nsd_marginGap_rate_core (T₁ := max T_sum 2) hn hk hsep hB hc (by norm_num)
        (by norm_num) hW (g := fun t ↦ Real.log (t : ℝ) + Real.log (n : ℝ) + 1)
        (den := fun t ↦ (t : ℝ) ^ (1 / 2 : ℝ)) (by positivity : 0 < 2 * c ^ 2) hc
        (fun t ht ↦ by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t) :
          (1 : ℝ) ≤ t)])
        (fun M t ht ↦ (sum_powerLR_sq_le_eq_half c M ((le_max_right T_sum 2).trans ht)).trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
        (fun t ht ↦ (hsum_lb t ((le_max_left T_sum 2).trans ht)).trans_eq' (by norm_num))
        (fun t ht ↦ Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 1 ≤ t)) _)
    · by_cases hlt1 : a < 1
      · simp only [hlt, heq, hlt1, ↓reduceIte]
        have ha_gt : 1 / 2 < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have ⟨h2a, h1a⟩ : 0 < 2 * a - 1 ∧ 0 < 1 - a := ⟨by linarith, by linarith⟩
        obtain ⟨T_sum, hT_sum, hsum_lb⟩ := sum_powerLR_ge_rpow hc ha0.le hlt1
        exact expLoss_nsd_marginGap_rate_core hn hk hsep hB hc ha0 ha1 hW
          (g := fun _ ↦ Real.log (n : ℝ) + 1) (den := fun t ↦ (t : ℝ) ^ (1 - a))
          (div_pos (sq_pos_of_pos hc) h2a) (div_pos hc (mul_pos zero_lt_two h1a))
          (fun _ _ ↦ le_rfl) (fun M t _ ↦ (sum_powerLR_sq_le_gt_half ha_gt c M t).trans
            (le_mul_of_one_le_right (div_nonneg (sq_nonneg c) h2a.le) (by linarith)))
          hsum_lb (fun t ht ↦ Real.rpow_pos_of_pos (by exact_mod_cast hT_sum.trans ht) _)
      · simp only [hlt, heq, hlt1, ↓reduceIte]
        have ha_eq : a = 1 := le_antisymm ha1 (not_lt.mp hlt1); subst ha_eq
        exact expLoss_nsd_marginGap_rate_core (T₁ := 2) hn hk hsep hB hc zero_lt_one le_rfl hW
          (g := fun _ ↦ Real.log (n : ℝ) + 1) (den := fun t ↦ Real.log (t : ℝ))
          (by norm_num; exact sq_pos_of_pos hc : 0 < c ^ 2 / (2 * (1 : ℝ) - 1))
          (by positivity : 0 < c / 2) (fun _ _ ↦ le_rfl)
          (fun M t _ ↦ (sum_powerLR_sq_le_gt_half (by norm_num : (1 / 2 : ℝ) < 1) c M t).trans
            (le_mul_of_one_le_right (by positivity) (by linarith)))
          (fun _ ht ↦ sum_powerLR_ge_log hc.le (by omega))
          (fun t ht ↦ Real.log_pos (by exact_mod_cast (by omega : 1 < t)))

end ExpNSD

end Papers.arxiv_2502_04664
