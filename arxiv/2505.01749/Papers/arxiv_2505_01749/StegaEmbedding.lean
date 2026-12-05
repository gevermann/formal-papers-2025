module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Song, Ziyuan Luo, Xiufeng Huang, Sheng
   Li, Renjie Wan, "Unified Steganography via Implicit Neural Representation", arXiv:2505.01749,
   https://arxiv.org/abs/2505.01749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01749.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation

/-!
# U-INR Stega Embedding, Exact Secret Recovery, Orthogonality, and MSE Gradient Isolation

This module proves the algebraic, analytic, and optimization properties of the two-stage U-INR
embedding and decryption framework (Sections 3, 4.3, 4.4, and 5.1 of `arXiv:2505.01749`,
`main.tex:220-253, 336-383, 463-465`):

- **Mask algebra & disjoint parameter composition**: idempotence (`W ⊙ M ⊙ M = W ⊙ M`),
  orthogonality (`W ⊙ M ⊙ M̄ = 0`), partition of unity (`W ⊙ M + W ⊙ M̄ = W`), and exact
  extraction `(W_fix ⊙ M + W_cover ⊙ M̄) ⊙ M = W_fix ⊙ M` (Eqs. (7), (8), (10), (11)).
- **Exact secret recovery & cover-update invariance**: fitting cover weights on `M̄_e` leaves
  both decrypted secret predictions `N[W_st ⊙ M_e](u)` and secret MSE loss identically invariant.
- **Orthogonal parameter energy & unauthorized mask discrepancy**: exact Pythagorean energy
  decomposition `‖W_st‖₂² = ‖W_fix ⊙ M_e‖₂² + ‖W_cover ⊙ M̄_e‖₂²`, plus exact squared-error
  decomposition over the symmetric difference `M_e △ M'` for any unauthorized mask `M'`.
- **MSE loss (`Cslib.MachineLearning.empiricalRisk`), gradient isolation, and RMSE/PSNR
  monotonicity**: Eq. (9) nonnegativity, exact zero-MSE interpolation criterion, vanishing
  coordinate derivatives (`deriv = 0`) for off-mask parameters in Stage 1 and frozen secret
  parameters in Stage 2, optimal constant-predictor MSE via `TauCeti`, and strict monotonicity
  of `rmse` and `psnr`.
-/

public section

namespace Papers.arxiv_2505_01749

/-! ### Mask Algebra and Disjoint Parameter Composition -/

/-- Elementwise masking is idempotent: `(W ⊙ M) ⊙ M = W ⊙ M`. -/
theorem applyMask_idempotent {n : ℕ} (w : Fin n → ℝ) (m : StegaMask n) :
    applyMask (applyMask w m) m = applyMask w m := by
  funext i
  rw [applyMask_eq_mul_indicator, applyMask_eq_mul_indicator, mul_assoc,
    StegaMask.indicator_mul_self]

/-- Masking by `M` then by `M̄` annihilates all weights: `(W ⊙ M) ⊙ M̄ = 0`. -/
theorem applyMask_complement_eq_zero {n : ℕ} (w : Fin n → ℝ) (m : StegaMask n) :
    applyMask (applyMask w m) m.complement = 0 := by
  funext i
  rw [applyMask_eq_mul_indicator, applyMask_eq_mul_indicator, mul_assoc,
    StegaMask.indicator_mul_complement, mul_zero, Pi.zero_apply]

/-- Masking by `M̄` then by `M` annihilates all weights: `(W ⊙ M̄) ⊙ M = 0`. -/
theorem applyMask_complement_left_eq_zero {n : ℕ} (w : Fin n → ℝ) (m : StegaMask n) :
    applyMask (applyMask w m.complement) m = 0 := by
  simpa using applyMask_complement_eq_zero w m.complement

/-- Partition of unity for weight masking: `W ⊙ M + W ⊙ M̄ = W`. -/
theorem applyMask_add_complement {n : ℕ} (w : Fin n → ℝ) (m : StegaMask n) :
    applyMask w m + applyMask w m.complement = w := by
  funext i
  rw [Pi.add_apply, applyMask_eq_mul_indicator, applyMask_eq_mul_indicator, ← mul_add,
    StegaMask.indicator_add_complement, mul_one]

/-- Exact secret-weight extraction from a composed stega network (Eqs. (8) and (11)):
`(W_fix ⊙ M_e + W_cover ⊙ M̄_e) ⊙ M_e = W_fix ⊙ M_e`. -/
theorem composeWeights_applyMask {n : ℕ} (wFix wCover : Fin n → ℝ) (m : StegaMask n) :
    applyMask (composeWeights wFix wCover m) m = applyMask wFix m := by
  funext i
  cases h : m.bit i
  · rw [applyMask_of_false _ h, applyMask_of_false _ h]
  · rw [applyMask_of_true _ h, composeWeights_of_true wFix wCover h, applyMask_of_true _ h]

/-- Exact cover-weight extraction from a composed stega network:
`(W_fix ⊙ M_e + W_cover ⊙ M̄_e) ⊙ M̄_e = W_cover ⊙ M̄_e`. -/
theorem composeWeights_applyMask_complement {n : ℕ} (wFix wCover : Fin n → ℝ) (m : StegaMask n) :
    applyMask (composeWeights wFix wCover m) m.complement = applyMask wCover m.complement := by
  funext i
  cases h : m.bit i
  · have hc : m.complement.bit i = true := by simp [h]
    rw [applyMask_of_true _ hc, composeWeights_of_false wFix wCover h, applyMask_of_true _ hc]
  · have hc : m.complement.bit i = false := by simp [h]
    rw [applyMask_of_false _ hc, applyMask_of_false _ hc]

/-- Composing identical weight vectors across `M` and `M̄` recovers `w`. -/
theorem composeWeights_self {n : ℕ} (w : Fin n → ℝ) (m : StegaMask n) :
    composeWeights w w m = w := by
  funext i
  rw [composeWeights_eq_add]
  exact congrFun (applyMask_add_complement w m) i

/-- Swapping secret and cover weights corresponds to taking the complement mask. -/
theorem composeWeights_swap_complement {n : ℕ} (wFix wCover : Fin n → ℝ) (m : StegaMask n) :
    composeWeights wCover wFix m.complement = composeWeights wFix wCover m := by
  funext i
  rw [composeWeights_eq_add, composeWeights_eq_add, StegaMask.complement_complement, add_comm]

/-! ### Exact Secret Recovery and Cover-Update Invariance (Eqs. (7), (8), (10), (11)) -/

/-- End-to-end exact secret recovery for U-INR (Sections 4.3–4.4, Eqs. (7)–(8), (10)–(11)):
for any INR architecture `net`, shared key `key`, initialization `init`, stega ratio `ratio`,
frozen secret weights `wFix`, cover weights `wCover`, and coordinate `u`, extracting with the
key-derived consensus mask recovers the exact secret prediction `N[W_fix ⊙ M_e](u)`. -/
theorem uInr_secret_exact_recovery {Key U Y : Type*} {n : ℕ}
    (net : ImplicitNeuralRep n U Y) (init : Key → Fin n → ℝ) (key : Key) (ratio : ℝ)
    (wFix wCover : Fin n → ℝ) (u : U) :
    let m := keyConsensusMask init key ratio
    secretEval net (composeWeights wFix wCover m) m u = secretEval net wFix m u := by
  intro m
  rw [secretEval_eq, secretEval_eq, composeWeights_applyMask]

/-- Stage-2 cover optimization preserves scalar secret MSE loss identically for every choice of
cover weights `wCover`. -/
theorem uInr_secret_mse_invariant_under_cover_update {n m : ℕ} {U : Type*}
    (net : ImplicitNeuralRep n U ℝ) (samples : Fin m → U × ℝ)
    (wFix wCover : Fin n → ℝ) (mask : StegaMask n) :
    mseLoss net samples (applyMask (composeWeights wFix wCover mask) mask) =
      mseLoss net samples (applyMask wFix mask) := by
  rw [composeWeights_applyMask]

/-- Stage-2 cover optimization preserves multi-channel secret MSE loss identically for every
choice of cover weights `wCover`. -/
theorem uInr_secret_vecMse_invariant_under_cover_update {n m d : ℕ} {U : Type*}
    (net : ImplicitNeuralRep n U (Fin d → ℝ)) (samples : Fin m → U × (Fin d → ℝ))
    (wFix wCover : Fin n → ℝ) (mask : StegaMask n) :
    vecMseLoss net samples (applyMask (composeWeights wFix wCover mask) mask) =
      vecMseLoss net samples (applyMask wFix mask) := by
  rw [composeWeights_applyMask]

/-! ### Orthogonal Parameter Energy and Unauthorized Mask Error Decomposition -/

/-- Secret-masked and cover-masked weight vectors are Euclidean orthogonal. -/
theorem applyMask_inner_complement_eq_zero {n : ℕ} (w₁ w₂ : Fin n → ℝ) (m : StegaMask n) :
    ∑ i : Fin n, applyMask w₁ m i * applyMask w₂ m.complement i = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [applyMask_eq_mul_indicator, applyMask_eq_mul_indicator]
  have h : w₁ i * m.indicator i * (w₂ i * m.complement.indicator i) =
      w₁ i * w₂ i * (m.indicator i * m.complement.indicator i) := by ring
  rw [h, StegaMask.indicator_mul_complement, mul_zero]

/-- Squared Euclidean norm of `applyMask w m` equals the sum of squared weights over `m.support`. -/
theorem applyMask_sq_norm_eq_sum_support {n : ℕ} (w : Fin n → ℝ) (m : StegaMask n) :
    ∑ i : Fin n, (applyMask w m i) ^ 2 = ∑ i ∈ m.support, (w i) ^ 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ m.bit i = true)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m.bit i = true), (applyMask w m i) ^ 2 =
      ∑ i ∈ m.support, (w i) ^ 2 := by
    have hsupp : Finset.univ.filter (fun i : Fin n ↦ m.bit i = true) = m.support := by
      ext i
      simp [StegaMask.mem_support_iff]
    rw [hsupp]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [applyMask_of_true w ((StegaMask.mem_support_iff m i).mp hi)]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ m.bit i = true), (applyMask w m i) ^ 2 =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hi
    rw [applyMask_of_false w hi]
    norm_num
  rw [h1, h2, add_zero]

/-- Pythagorean energy decomposition of the stega network parameters:
`‖W_st‖₂² = ∑_{i ∈ M_e} W_fix(i)² + ∑_{i ∈ M̄_e} W_cover(i)²`. -/
theorem composeWeights_sq_norm_eq {n : ℕ} (wFix wCover : Fin n → ℝ) (m : StegaMask n) :
    ∑ i : Fin n, (composeWeights wFix wCover m i) ^ 2 =
      (∑ i ∈ m.support, (wFix i) ^ 2) + ∑ i ∈ m.complement.support, (wCover i) ^ 2 := by
  have hexpand : ∀ i : Fin n, (composeWeights wFix wCover m i) ^ 2 =
      (applyMask wFix m i) ^ 2 + (applyMask wCover m.complement i) ^ 2 +
        2 * (applyMask wFix m i * applyMask wCover m.complement i) := by
    intro i
    rw [composeWeights_eq_add]
    ring
  calc ∑ i : Fin n, (composeWeights wFix wCover m i) ^ 2
      = ∑ i : Fin n, ((applyMask wFix m i) ^ 2 + (applyMask wCover m.complement i) ^ 2 +
          2 * (applyMask wFix m i * applyMask wCover m.complement i)) :=
        Finset.sum_congr rfl fun i _ ↦ hexpand i
    _ = (∑ i : Fin n, (applyMask wFix m i) ^ 2) +
          (∑ i : Fin n, (applyMask wCover m.complement i) ^ 2) +
          2 * ∑ i : Fin n, applyMask wFix m i * applyMask wCover m.complement i := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ i ∈ m.support, (wFix i) ^ 2) + ∑ i ∈ m.complement.support, (wCover i) ^ 2 := by
        rw [applyMask_inner_complement_eq_zero, mul_zero, add_zero,
          applyMask_sq_norm_eq_sum_support, applyMask_sq_norm_eq_sum_support]

/-- Exact squared-error decomposition under an unauthorized mask `m'`:
`‖W_st ⊙ m' - W_st ⊙ m‖₂² = ∑_{i ∈ m \ m'} W_fix(i)² + ∑_{i ∈ m' \ m} W_cover(i)²`. -/
theorem wrongMask_sq_error_decomp {n : ℕ} (wFix wCover : Fin n → ℝ) (m m' : StegaMask n) :
    ∑ i : Fin n,
        (applyMask (composeWeights wFix wCover m) m' i -
          applyMask (composeWeights wFix wCover m) m i) ^ 2 =
      (∑ i ∈ m.support \ m'.support, (wFix i) ^ 2) +
        ∑ i ∈ m'.support \ m.support, (wCover i) ^ 2 := by
  set wSt := composeWeights wFix wCover m
  have hterm : ∀ i : Fin n, (applyMask wSt m' i - applyMask wSt m i) ^ 2 =
      (if i ∈ m.support \ m'.support then (wFix i) ^ 2 else 0) +
        (if i ∈ m'.support \ m.support then (wCover i) ^ 2 else 0) := by
    intro i
    cases hm : m.bit i <;> cases hm' : m'.bit i
    · have h1 : i ∉ m.support \ m'.support := by simp [StegaMask.mem_support_iff, hm]
      have h2 : i ∉ m'.support \ m.support := by simp [StegaMask.mem_support_iff, hm']
      simp [applyMask_of_false _ hm, applyMask_of_false _ hm', h1, h2]
    · have h1 : i ∉ m.support \ m'.support := by simp [StegaMask.mem_support_iff, hm]
      have h2 : i ∈ m'.support \ m.support := by simp [StegaMask.mem_support_iff, hm, hm']
      simp [wSt, applyMask_of_false _ hm, applyMask_of_true _ hm',
        composeWeights_of_false wFix wCover hm, h1, h2]
    · have h1 : i ∈ m.support \ m'.support := by simp [StegaMask.mem_support_iff, hm, hm']
      have h2 : i ∉ m'.support \ m.support := by simp [StegaMask.mem_support_iff, hm']
      simp [wSt, applyMask_of_true _ hm, applyMask_of_false _ hm',
        composeWeights_of_true wFix wCover hm, h1, h2]
    · have h1 : i ∉ m.support \ m'.support := by simp [StegaMask.mem_support_iff, hm']
      have h2 : i ∉ m'.support \ m.support := by simp [StegaMask.mem_support_iff, hm]
      simp [applyMask_of_true _ hm, applyMask_of_true _ hm', h1, h2]
  calc ∑ i : Fin n, (applyMask wSt m' i - applyMask wSt m i) ^ 2
      = ∑ i : Fin n, ((if i ∈ m.support \ m'.support then (wFix i) ^ 2 else 0) +
          (if i ∈ m'.support \ m.support then (wCover i) ^ 2 else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : Fin n, if i ∈ m.support \ m'.support then (wFix i) ^ 2 else 0) +
          (∑ i : Fin n, if i ∈ m'.support \ m.support then (wCover i) ^ 2 else 0) :=
        Finset.sum_add_distrib
    _ = (∑ i ∈ m.support \ m'.support, (wFix i) ^ 2) +
          ∑ i ∈ m'.support \ m.support, (wCover i) ^ 2 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        have hf1 : Finset.univ.filter (fun i ↦ i ∈ m.support \ m'.support) =
            m.support \ m'.support := by ext i; simp
        have hf2 : Finset.univ.filter (fun i ↦ i ∈ m'.support \ m.support) =
            m'.support \ m.support := by ext i; simp
        rw [hf1, hf2]

/-- An unauthorized mask `m'` extracts the exact same masked weight vector as `m` if and only if
every missed secret weight vanishes and every spurious cover weight vanishes. -/
theorem wrongMask_exact_recovery_iff {n : ℕ} (wFix wCover : Fin n → ℝ) (m m' : StegaMask n) :
    applyMask (composeWeights wFix wCover m) m' = applyMask (composeWeights wFix wCover m) m ↔
      (∀ i ∈ m.support \ m'.support, wFix i = 0) ∧
        (∀ i ∈ m'.support \ m.support, wCover i = 0) := by
  constructor
  · intro heq
    have hsum : ∑ i : Fin n,
        (applyMask (composeWeights wFix wCover m) m' i -
          applyMask (composeWeights wFix wCover m) m i) ^ 2 = 0 := by
      simp [heq]
    rw [wrongMask_sq_error_decomp] at hsum
    have h1_nn : 0 ≤ ∑ i ∈ m.support \ m'.support, (wFix i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2_nn : 0 ≤ ∑ i ∈ m'.support \ m.support, (wCover i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1_zero : ∑ i ∈ m.support \ m'.support, (wFix i) ^ 2 = 0 := by linarith
    have h2_zero : ∑ i ∈ m'.support \ m.support, (wCover i) ^ 2 = 0 := by linarith
    constructor
    · intro i hi
      have hsq : (wFix i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1_zero i hi
      exact sq_eq_zero_iff.mp hsq
    · intro i hi
      have hsq : (wCover i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h2_zero i hi
      exact sq_eq_zero_iff.mp hsq
  · rintro ⟨hFix, hCov⟩
    funext i
    cases hm : m.bit i <;> cases hm' : m'.bit i
    · rw [applyMask_of_false _ hm', applyMask_of_false _ hm]
    · have hi : i ∈ m'.support \ m.support := by simp [StegaMask.mem_support_iff, hm, hm']
      rw [applyMask_of_true _ hm', applyMask_of_false _ hm,
        composeWeights_of_false wFix wCover hm, hCov i hi]
    · have hi : i ∈ m.support \ m'.support := by simp [StegaMask.mem_support_iff, hm, hm']
      rw [applyMask_of_false _ hm', applyMask_of_true _ hm,
        composeWeights_of_true wFix wCover hm, hFix i hi]
    · rw [applyMask_of_true _ hm', applyMask_of_true _ hm]

/-! ### MSE Loss Properties (Eq. (9)), Gradient Isolation, and RMSE/PSNR Monotonicity -/

/-- Explicit Eq. (9) expansion (`main.tex:364`):
`mseLoss net samples w = (∑ i, (y_gt^(i) - net w u^(i))^2) / m`. -/
theorem mseLoss_eq_sum_div {n m : ℕ} {U : Type*} (net : ImplicitNeuralRep n U ℝ)
    (samples : Fin m → U × ℝ) (w : Fin n → ℝ) :
    mseLoss net samples w = (∑ i : Fin m, ((samples i).2 - net w (samples i).1) ^ 2) / (m : ℝ) := by
  rw [mseLoss_eq_empiricalRisk]
  exact Cslib.MachineLearning.empiricalRisk_eq_sum_div _ samples w

/-- Scalar MSE loss is always nonnegative. -/
theorem mseLoss_nonneg {n m : ℕ} {U : Type*} (net : ImplicitNeuralRep n U ℝ)
    (samples : Fin m → U × ℝ) (w : Fin n → ℝ) :
    0 ≤ mseLoss net samples w := by
  rw [mseLoss_eq_sum_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg m)

/-- Multi-channel MSE loss is always nonnegative. -/
theorem vecMseLoss_nonneg {n m d : ℕ} {U : Type*} (net : ImplicitNeuralRep n U (Fin d → ℝ))
    (samples : Fin m → U × (Fin d → ℝ)) (w : Fin n → ℝ) :
    0 ≤ vecMseLoss net samples w := by
  rw [vecMseLoss_eq_empiricalRisk, Cslib.MachineLearning.empiricalRisk_eq_sum_div]
  refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ ?_) (Nat.cast_nonneg m)
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg d)

/-- For a nonempty dataset (`0 < m`), scalar MSE loss vanishes iff the INR interpolates every
ground-truth sample exactly. -/
theorem mseLoss_eq_zero_iff {n m : ℕ} {U : Type*} (hm : 0 < m)
    (net : ImplicitNeuralRep n U ℝ) (samples : Fin m → U × ℝ) (w : Fin n → ℝ) :
    mseLoss net samples w = 0 ↔ ∀ i : Fin m, net w (samples i).1 = (samples i).2 := by
  rw [mseLoss_eq_sum_div]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [div_eq_zero_iff]
  constructor
  · intro h i
    rcases h with hsum | hm0
    · have hsq : ((samples i).2 - net w (samples i).1) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hsq]
    · exact False.elim (hm_ne hm0)
  · intro hall
    left
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hall i, sub_self, zero_pow (by norm_num)]

/-- Stage-1 coordinate invariance: modifying an off-mask parameter (`mask.bit j = false`) does not
affect `applyMask`, hence leaves secret MSE loss unchanged. -/
theorem secretMseLoss_indep_off_mask {n m : ℕ} {U : Type*}
    (net : ImplicitNeuralRep n U ℝ) (samples : Fin m → U × ℝ)
    (w : Fin n → ℝ) (mask : StegaMask n) {j : Fin n} (hj : mask.bit j = false) (t : ℝ) :
    mseLoss net samples (applyMask (Function.update w j t) mask) =
      mseLoss net samples (applyMask w mask) := by
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij
    rw [applyMask_of_false _ hj, applyMask_of_false _ hj]
  · rw [applyMask_eq_mul_indicator, applyMask_eq_mul_indicator, Function.update_of_ne hij]

/-- Stage-1 gradient isolation: the partial derivative of the masked secret MSE loss with respect
to any non-secret weight (`mask.bit j = false`) vanishes identically. -/
theorem deriv_secretMseLoss_off_mask_eq_zero {n m : ℕ} {U : Type*}
    (net : ImplicitNeuralRep n U ℝ) (samples : Fin m → U × ℝ)
    (w : Fin n → ℝ) (mask : StegaMask n) {j : Fin n} (hj : mask.bit j = false) :
    deriv (fun t ↦ mseLoss net samples (applyMask (Function.update w j t) mask)) (w j) = 0 := by
  have hconst : (fun t ↦ mseLoss net samples (applyMask (Function.update w j t) mask)) =
      fun _ ↦ mseLoss net samples (applyMask w mask) := by
    funext t
    exact secretMseLoss_indep_off_mask net samples w mask hj t
  rw [hconst, deriv_const]

/-- Stage-2 coordinate invariance: modifying `wCover` at a frozen secret slot (`mask.bit j = true`)
leaves `composeWeights wFix wCover mask` and the cover MSE loss completely unchanged. -/
theorem coverMseLoss_indep_on_mask {n m : ℕ} {U : Type*}
    (net : ImplicitNeuralRep n U ℝ) (samples : Fin m → U × ℝ)
    (wFix wCover : Fin n → ℝ) (mask : StegaMask n) {j : Fin n} (hj : mask.bit j = true) (t : ℝ) :
    mseLoss net samples (composeWeights wFix (Function.update wCover j t) mask) =
      mseLoss net samples (composeWeights wFix wCover mask) := by
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij
    rw [composeWeights_of_true wFix _ hj, composeWeights_of_true wFix _ hj]
  · rw [composeWeights_eq_add, composeWeights_eq_add,
      applyMask_eq_mul_indicator (Function.update wCover j t),
      applyMask_eq_mul_indicator wCover, Function.update_of_ne hij]

/-- Stage-2 gradient isolation: the partial derivative of the stega cover MSE loss with respect to
any frozen secret coordinate (`mask.bit j = true`) in `wCover` vanishes identically. -/
theorem deriv_coverMseLoss_on_mask_eq_zero {n m : ℕ} {U : Type*}
    (net : ImplicitNeuralRep n U ℝ) (samples : Fin m → U × ℝ)
    (wFix wCover : Fin n → ℝ) (mask : StegaMask n) {j : Fin n} (hj : mask.bit j = true) :
    deriv (fun t ↦ mseLoss net samples (composeWeights wFix (Function.update wCover j t) mask))
      (wCover j) = 0 := by
  have hconst :
      (fun t ↦ mseLoss net samples (composeWeights wFix (Function.update wCover j t) mask)) =
        fun _ ↦ mseLoss net samples (composeWeights wFix wCover mask) := by
    funext t
    exact coverMseLoss_indep_on_mask net samples wFix wCover mask hj t
  rw [hconst, deriv_const]

/-- Constant-predictor MSE optimality (via `TauCeti.Algebra.BigOperators.Finset.SquaredDeviation`):
the sample mean minimizes MSE among all constant INR outputs. -/
theorem const_mseLoss_ge_sampleMean {n m : ℕ} {U : Type*}
    (samples : Fin m → U × ℝ) (w : Fin n → ℝ) (c : ℝ) :
    mseLoss (fun _ _ ↦ (∑ i : Fin m, (samples i).2) / (m : ℝ)) samples w ≤
      mseLoss (fun _ _ ↦ c) samples w := by
  rw [mseLoss_eq_sum_div, mseLoss_eq_sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  have h := Finset.sum_sq_sub_mean_le Finset.univ (fun i : Fin m ↦ (samples i).2) c
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- Strict monotonicity of RMSE (`main.tex:464`): lower MSE implies strictly lower RMSE. -/
theorem rmse_strictMono {mse₁ mse₂ : ℝ} (h₁ : 0 ≤ mse₁) (hlt : mse₁ < mse₂) :
    rmse mse₁ < rmse mse₂ := by
  rw [rmse_eq_sqrt, rmse_eq_sqrt]
  exact Real.sqrt_lt_sqrt h₁ hlt

/-- Strict anti-monotonicity of PSNR (`main.tex:464`): for positive peak signal and positive MSE,
strictly lower MSE implies strictly higher PSNR. -/
theorem psnr_strictAnti {peak mse₁ mse₂ : ℝ} (hpeak : 0 < peak)
    (h₁ : 0 < mse₁) (hlt : mse₁ < mse₂) :
    psnr peak mse₂ < psnr peak mse₁ := by
  rw [psnr_eq_logb, psnr_eq_logb]
  have h₂ : 0 < mse₂ := lt_trans h₁ hlt
  have hpeak2 : 0 < peak ^ 2 := sq_pos_of_pos hpeak
  have hdiv : peak ^ 2 / mse₂ < peak ^ 2 / mse₁ :=
    div_lt_div_of_pos_left hpeak2 h₁ hlt
  have hlog : Real.logb 10 (peak ^ 2 / mse₂) < Real.logb 10 (peak ^ 2 / mse₁) :=
    Real.logb_lt_logb (by norm_num) (div_pos hpeak2 h₂) hdiv
  linarith

end Papers.arxiv_2505_01749
