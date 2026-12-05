module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "New
   duality in choices of feature spaces via kernel analysis", arXiv:2501.11206,
   https://arxiv.org/abs/2501.11206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2501_11206.KernelLimits
public import Papers.arxiv_2501_11206.Preliminaries

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Szegő Hadamard-Power Asymptotics and Cantor Iterated Function System Kernels

Hadamard-power asymptotics of the Szegő kernel on the open unit disk (demonstrating necessity of
the bounded-diagonal condition in monotone kernel limits) and Koopman / fractal kernel iterations
associated with the middle-third Cantor iterated function system from `arXiv:2501.11206`,
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_11206.szegoKernelPow`,
  `Papers.arxiv_2501_11206.kernelLoewnerLe_szegoKernelPow`:
  Hadamard power `(1 - conj w * z)⁻¹ ^ n` on `unitDisk` and its Loewner monotonicity.
* `Papers.arxiv_2501_11206.szegoPowFrameFun`,
  `Papers.arxiv_2501_11206.hasSum_szegoKernelPow`,
  `Papers.arxiv_2501_11206.szegoPowBasis`: exact binomial-weight power-series expansion and
  orthonormal basis `{√(Nat.choose (k + n) n) * z^k}_{k ∈ ℕ}` of
  `KernelRKHS (szegoKernelPow (n + 1))`.
* `Papers.arxiv_2501_11206.szegoPowMonomial`,
  `Papers.arxiv_2501_11206.norm_szegoPowMonomial_succ_sq`,
  `Papers.arxiv_2501_11206.norm_szegoPowMonomial_sq_eq_one_div_choose`,
  `Papers.arxiv_2501_11206.norm_szegoPowMonomial_two_sq`,
  `Papers.arxiv_2501_11206.tendsto_norm_szegoPowMonomial`,
  `Papers.arxiv_2501_11206.not_bddAbove_szegoKernelPow_diag`: exact monomial norms
  `‖z^k‖_{K_n} = (Nat.choose (k + n - 1) k)⁻¹/² → 0` as `n → ∞` for `k ≥ 1`, and unboundedness of
  the diagonal `(K_n(z, z))_n` at nonzero points `z ∈ unitDisk`.
* `Papers.arxiv_2501_11206.cantorExt`, `Papers.arxiv_2501_11206.cantorKoopmanStep`,
  `Papers.arxiv_2501_11206.cantorKoopman`, `Papers.arxiv_2501_11206.cantorLeftMap`,
  `Papers.arxiv_2501_11206.cantorRightMap`: extension by zero off `[0, 1]` and the iterated
  Cantor Koopman operator `T^n g(x) = T^{n-1} g(3x) + T^{n-1} g(3x - 2)`.
* `Papers.arxiv_2501_11206.cantorKoopman_eq_zero_of_not_mem_preCantorSet`,
  `Papers.arxiv_2501_11206.tendsto_cantorKoopman_eq_zero_of_not_mem_cantorSet`,
  `Papers.arxiv_2501_11206.cantorKoopman_eq_of_mem_cantorSet`,
  `Papers.arxiv_2501_11206.cantorKoopman_eq_const_on_cantorSet`,
  `Papers.arxiv_2501_11206.not_tendsto_cantorKoopman_of_linear`,
  `Papers.arxiv_2501_11206.tendsto_cantorKoopman_eq_zero_off_cantorSet_and_limit`: exact
  pre-Cantor support, vanishing off `cantorSet`, oscillation counterexample `f(x) = x` between
  `1/4` and `3/4`, and pointwise convergence characterization.
* `Papers.arxiv_2501_11206.cantorKernelIter`,
  `Papers.arxiv_2501_11206.cantorKernelAction`,
  `Papers.arxiv_2501_11206.isPosDefKernel_cantorKernelIter`,
  `Papers.arxiv_2501_11206.cantorKernelIter_eq_zero_of_not_mem_preCantorSet`,
  `Papers.arxiv_2501_11206.cantorKernelLimit`,
  `Papers.arxiv_2501_11206.cantorKernelLimit_spec`,
  `Papers.arxiv_2501_11206.exists_nontrivial_cantorKernelLimit_example`,
  `Papers.arxiv_2501_11206.not_tendsto_cantorKernelIter_of_szegoOnInterval`: Cantor iterated
  kernels `K_n(x, y) = ∑' i, T^n g_i(x) conj (T^n g_i(y))`, positive definiteness and
  `T`-invariance of `K_∞` under pointwise convergence hypotheses, nontrivial witness, and
  oscillation counterexample for `f_i(x) = x^i`.

## Source correspondence

* `\label{sec:E}` (end):
  - `\label{rem:e11}`: `szegoKernelPow`, `hasSum_szegoKernelPow`, `szegoPowBasis`,
    `szegoPowMonomial`, `norm_szegoPowMonomial_succ_sq`,
    `norm_szegoPowMonomial_sq_eq_one_div_choose`, `norm_szegoPowMonomial_two_sq`,
    `tendsto_norm_szegoPowMonomial`, `not_bddAbove_szegoKernelPow_diag`.
  - `\label{lem:f11}`: `cantorExt`, `cantorKoopmanStep`,
    `cantorKoopman`, `cantorKoopman_eq_zero_of_not_mem_preCantorSet`,
    `tendsto_cantorKoopman_eq_zero_of_not_mem_cantorSet`, `cantorKoopman_eq_of_mem_cantorSet`,
    `cantorKoopman_eq_const_on_cantorSet`, `not_tendsto_cantorKoopman_of_linear`,
    `tendsto_cantorKoopman_eq_zero_off_cantorSet_and_limit`.
  - Final Cantor kernel theorem & `\label{fig:f2}`: `cantorKernelIter`, `cantorKernelAction`,
    `isPosDefKernel_cantorKernelIter`, `cantorKernelIter_eq_zero_of_not_mem_preCantorSet`,
    `cantorKernelLimit`, `cantorKernelLimit_spec`,
    `exists_nontrivial_cantorKernelLimit_example`,
    `not_tendsto_cantorKernelIter_of_szegoOnInterval`.

## Formalization Notes

* In `\label{lem:f11}` (`\label{eq:f15}`–`\label{eq:f16}`), extending `f ∈ C([0, 1])` by zero
  outside `[0, 1]` and setting `T f(x) = f(3x) + f(3x - 2)` ensures `T^n f(x) = 0` outside
  `preCantorSet n`, hence `T^n f(x) → 0` for every `x ∉ cantorSet`. However, for `x ∈ cantorSet`,
  `(T^n f)(x) = f(σ^n(x))` where `σ` is the Bernoulli shift (`cantorStep`) on `[0, 1/3] ∪ [2/3, 1]`
  (`cantorKoopman_eq_of_mem_cantorSet`). Consequently, `T^n f(x)` does *not* converge pointwise for
  general `f ∈ C([0, 1])`: for `f(x) = x` (`not_tendsto_cantorKoopman_of_linear`), at `x = 1/4`
  (the period-2 orbit `1/4 ↔ 3/4` of `σ`), `(T^{2m} f)(1/4) = 1/4` while
  `(T^{2m+1} f)(1/4) = 3/4`.
* In the final Cantor kernel theorem of `\label{sec:E}` and `\label{fig:f2}`, for the `[0, 1]`
  Szegő family `f_i(x) = x^i`: even on `(0, 1)`, at `x = 1/4 ∈ (0, 1) ∩ C_{1/3}`,
  `K_{2m}(1/4, 1/4) = 16 / 15` while `K_{2m+1}(1/4, 1/4) = 16 / 7`, so `lim_{n → ∞} K_n(x, y)`
  fails to exist (`not_tendsto_cantorKernelIter_of_szegoOnInterval`). Under the repaired assumption
  that `T^n g_i(x) → F_i(x)` pointwise and `K_n → K_∞`, `K_∞` is positive definite, vanishes off
  `cantorSet × cantorSet`, and is `T`-invariant (`cantorKernelLimit_spec`).
-/

public noncomputable section

open Filter Matrix
open scoped ComplexConjugate InnerProductSpace Topology lp ENNReal

namespace Papers.arxiv_2501_11206

/-! ### 1. Hadamard powers of the Szegő kernel and monomial norm asymptotics -/

section SzegoHadamardPowers

/-- `n`-th Hadamard power `K_n(z, w) = ((1 - conj w * z)⁻¹) ^ n` of `szegoKernel` on
`unitDisk`. -/
def szegoKernelPow (n : ℕ) : unitDisk → unitDisk → ℂ := hadamardPow szegoKernel n

/-- Definitional unfolding of `szegoKernelPow`. -/
theorem szegoKernelPow_def (n : ℕ) (z w : unitDisk) :
    szegoKernelPow n z w = (szegoKernel z w) ^ n := by
  simp only [szegoKernelPow, hadamardPow_apply]

/-- Evaluation formula for `szegoKernelPow`. -/
@[simp, grind =]
theorem szegoKernelPow_apply (n : ℕ) (z w : unitDisk) :
    szegoKernelPow n z w = ((1 - conj (w : ℂ) * (z : ℂ))⁻¹) ^ n := by
  simp only [szegoKernelPow, hadamardPow_apply, szegoKernel_apply]

/-- Positive definiteness of `szegoKernelPow n` for every `n : ℕ`. -/
theorem isPosDefKernel_szegoKernelPow (n : ℕ) : IsPosDefKernel (szegoKernelPow n) :=
  isPosDefKernel_szegoKernel.hadamardPow n

/-- Monotonicity of `szegoKernelPow`: `K_m ≤ K_n` in the Loewner order for `m ≤ n`. -/
theorem kernelLoewnerLe_szegoKernelPow {m n : ℕ} (hmn : m ≤ n) :
    KernelLoewnerLe (szegoKernelPow m) (szegoKernelPow n) :=
  KernelLoewnerLe.hadamardPow_mono isPosDefKernel_szegoKernel constOneKernel_le_szegoKernel hmn

/-- Weighted monomial family `k ↦ √(Nat.choose (k + n) n) * (z : ℂ) ^ k` for
`szegoKernelPow (n + 1)`. -/
def szegoPowFrameFun (n k : ℕ) (z : unitDisk) : ℂ :=
  ((√(Nat.choose (k + n) n : ℝ) : ℝ) : ℂ) * (z : ℂ) ^ k

@[simp]
theorem szegoPowFrameFun_zero (k : ℕ) (z : unitDisk) :
    szegoPowFrameFun 0 k z = (z : ℂ) ^ k := by
  simp [szegoPowFrameFun]

private lemma choose_sum_range_add_one (k n : ℕ) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose (j + n) n = Nat.choose (k + (n + 1)) (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + 1 + n = k + n + 1 := by omega
    have h2 : k + 1 + (n + 1) = k + n + 2 := by omega
    have h3 : k + (n + 1) = k + n + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ (k + n + 1) n, add_comm]

private lemma summable_norm_choose_mul_pow (n : ℕ) (z w : unitDisk) :
    Summable fun k : ℕ ↦
      ‖(Nat.choose (k + n) n : ℂ) * (z : ℂ) ^ k * conj ((w : ℂ) ^ k)‖ := by
  let r : ℝ := ‖(z : ℂ)‖ * ‖(w : ℂ)‖
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    have hz := norm_coe_unitDisk_lt_one z
    have hw := norm_coe_unitDisk_lt_one w
    nlinarith [norm_nonneg (z : ℂ), norm_nonneg (w : ℂ)]
  have hnorm_r : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nonneg]
  have hbound : ∀ k : ℕ, ‖(Nat.choose (k + n) n : ℂ) * (z : ℂ) ^ k * conj ((w : ℂ) ^ k)‖ ≤
      ((k + n : ℝ) ^ n) * r ^ k := fun k ↦ by
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_conj, norm_pow,
      mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hch : (Nat.choose (k + n) n : ℝ) ≤ (k + n : ℝ) ^ n / (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_le_pow_div n (k + n)
    have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    exact hch.trans (div_le_self (by positivity) hfac)
  have hshift : Summable fun k : ℕ ↦ ((k + n : ℝ) ^ n) * r ^ k := by
    let g : ℕ → ℝ := fun m ↦ (m : ℝ) ^ n * r ^ m
    have hg : Summable g := summable_pow_mul_geometric_of_norm_lt_one n hnorm_r
    have hg_shift : Summable fun k : ℕ ↦ g (k + n) := (summable_nat_add_iff n).mpr hg
    by_cases hr0 : r = 0
    · let f0 : ℕ → ℝ := fun k ↦ if k = 0 then (n : ℝ) ^ n else 0
      have hf0 : Summable f0 := summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp only [f0, Finset.mem_singleton] at hk ⊢; exact ite_eq_right fun h ↦ absurd h hk
      refine hf0.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      rcases k with _ | k
      · simp [f0, hr0]
      · simp [f0, hr0, pow_succ]
    · have hne : r ^ n ≠ 0 := pow_ne_zero n hr0
      refine (hg_shift.mul_right (r ^ n)⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      simp only [g, Nat.cast_add, pow_add, mul_assoc, mul_inv_cancel₀ hne, mul_one, le_refl]
  exact hshift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound

/-- Exact power-series expansion of `szegoKernelPow (n + 1)` on `unitDisk`. -/
theorem hasSum_szegoKernelPow (n : ℕ) (z w : unitDisk) :
    HasSum (fun k : ℕ ↦ szegoPowFrameFun n k z * conj (szegoPowFrameFun n k w))
      (szegoKernelPow (n + 1) z w) := by
  induction n generalizing z w with
  | zero =>
    simpa [szegoKernelPow, hadamardPow_one] using (hasSum_szegoKernel z w).congr_fun
      fun k ↦ by rw [← map_pow]
  | succ n ih =>
    have h1 := ih z w
    have h0 : HasSum (fun k : ℕ ↦ (z : ℂ) ^ k * conj ((w : ℂ) ^ k)) (szegoKernel z w) :=
      (hasSum_szegoKernel z w).congr_fun fun k ↦ by rw [map_pow]
    let f : ℕ → ℂ := fun k ↦ szegoPowFrameFun n k z * conj (szegoPowFrameFun n k w)
    let g : ℕ → ℂ := fun k ↦ (z : ℂ) ^ k * conj ((w : ℂ) ^ k)
    have hf_norm : Summable fun k ↦ ‖f k‖ := by
      refine (summable_norm_choose_mul_pow n z w).congr fun k ↦ ?_
      simp only [f, szegoPowFrameFun, map_mul, Complex.conj_ofReal]
      congr 1
      calc (Nat.choose (k + n) n : ℂ) * (z : ℂ) ^ k * conj ((w : ℂ) ^ k)
          = ((√(Nat.choose (k + n) n : ℝ) * √(Nat.choose (k + n) n : ℝ) : ℝ) : ℂ) *
              ((z : ℂ) ^ k * conj ((w : ℂ) ^ k)) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; ring
        _ = (√(Nat.choose (k + n) n : ℝ) : ℂ) * (z : ℂ) ^ k *
              ((√(Nat.choose (k + n) n : ℝ) : ℂ) * conj ((w : ℂ) ^ k)) := by
            push_cast; ring
    have hg_norm : Summable fun k ↦ ‖g k‖ := by
      simpa [g] using summable_norm_choose_mul_pow 0 z w
    have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [h1.tsum_eq, h0.tsum_eq] at hprod
    have hval : szegoKernelPow (n + 1) z w * szegoKernel z w = szegoKernelPow (n + 2) z w := by
      simp [szegoKernelPow, pow_succ]
    rw [hval] at hprod
    refine hprod.congr_fun fun k ↦ ?_
    have hterm : ∀ j ∈ Finset.range (k + 1),
        f j * g (k - j) =
          ((Nat.choose (j + n) n : ℂ) * ((z : ℂ) ^ k * conj ((w : ℂ) ^ k))) := fun j hj ↦ by
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [f, g, szegoPowFrameFun, map_mul, Complex.conj_ofReal, map_pow]
      calc ((√(Nat.choose (j + n) n : ℝ) : ℂ) * (z : ℂ) ^ j *
              ((√(Nat.choose (j + n) n : ℝ) : ℂ) * (conj (w : ℂ)) ^ j)) *
            ((z : ℂ) ^ (k - j) * (conj (w : ℂ)) ^ (k - j))
          = ((√(Nat.choose (j + n) n : ℝ) * √(Nat.choose (j + n) n : ℝ) : ℝ) : ℂ) *
              (((z : ℂ) ^ j * (z : ℂ) ^ (k - j)) *
                ((conj (w : ℂ)) ^ j * (conj (w : ℂ)) ^ (k - j))) := by
            push_cast; ring
        _ = (Nat.choose (j + n) n : ℂ) * ((z : ℂ) ^ k * (conj (w : ℂ)) ^ k) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _), ← pow_add, ← pow_add,
              Nat.add_sub_of_le hjk]; push_cast; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum,
      choose_sum_range_add_one k n]
    simp only [szegoPowFrameFun, map_mul, Complex.conj_ofReal]
    calc (√(Nat.choose (k + (n + 1)) (n + 1) : ℝ) : ℂ) * (z : ℂ) ^ k *
          ((√(Nat.choose (k + (n + 1)) (n + 1) : ℝ) : ℂ) * conj ((w : ℂ) ^ k))
        = ((√(Nat.choose (k + (n + 1)) (n + 1) : ℝ) *
            √(Nat.choose (k + (n + 1)) (n + 1) : ℝ) : ℝ) : ℂ) *
            ((z : ℂ) ^ k * conj ((w : ℂ) ^ k)) := by push_cast; ring
      _ = ((Nat.choose (k + (n + 1)) (n + 1) : ℕ) : ℂ) * ((z : ℂ) ^ k * conj ((w : ℂ) ^ k)) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl

private lemma injective_l2SynthesisMap_szegoPowFrameFun (n : ℕ) :
    Function.Injective (l2SynthesisMap (szegoPowFrameFun n)) := by
  intro c₁ c₂ hc
  let d : lp (fun _ : ℕ ↦ ℂ) 2 := c₁ - c₂
  have hmem_l2 (c : lp (fun _ : ℕ ↦ ℂ) 2) (z : unitDisk) :
      Summable fun k : ℕ ↦ c k * szegoPowFrameFun n k z := by
    have hz := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp
      (memℓp_of_hasSum_mul_conj (hasSum_szegoKernelPow n) z)
    have hcz : Summable fun k : ℕ ↦ ‖szegoPowFrameFun n k z‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hz
    have hc2 : Summable fun k : ℕ ↦ ‖c k‖ ^ 2 := by
      have hm := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp c.2
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
    refine ((hc2.mul_left (1 / 2 : ℝ)).add (hcz.mul_left (1 / 2 : ℝ))).of_norm_bounded fun k ↦ ?_
    rw [norm_mul]
    nlinarith [sq_nonneg (‖c k‖ - ‖szegoPowFrameFun n k z‖)]
  have hsub : ∀ z : unitDisk, (∑' k : ℕ, d k * szegoPowFrameFun n k z) = 0 := fun z ↦ by
    have hz := congrFun hc z
    have h1 := hmem_l2 c₁ z
    have h2 := hmem_l2 c₂ z
    simp only [l2SynthesisMap_apply] at hz h1 h2 ⊢
    calc ∑' k : ℕ, d k * szegoPowFrameFun n k z
        = ∑' k : ℕ, (c₁ k * szegoPowFrameFun n k z - c₂ k * szegoPowFrameFun n k z) := by
          refine tsum_congr fun k ↦ ?_; simp [d, sub_mul]
      _ = (∑' k, c₁ k * szegoPowFrameFun n k z) - ∑' k, c₂ k * szegoPowFrameFun n k z :=
          h1.tsum_sub h2
      _ = 0 := sub_eq_zero.mpr hz
  let c' : ℕ → ℂ := fun k ↦ d k * (√(Nat.choose (k + n) n : ℝ) : ℂ)
  have hsum_ball : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), Summable fun k : ℕ ↦ c' k * z ^ k := by
    intro z hz
    have hnorm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball] using hz
    have hdisk : z ∈ unitDisk := mem_unitDisk_iff.mpr (hnorm.trans (by norm_num))
    simpa [c', szegoPowFrameFun, mul_assoc] using hmem_l2 d ⟨z, hdisk⟩
  have htsum_ball : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), (∑' k : ℕ, c' k * z ^ k) = 0 := by
    intro z hz
    have hnorm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball] using hz
    have hdisk : z ∈ unitDisk := mem_unitDisk_iff.mpr (hnorm.trans (by norm_num))
    simpa [c', szegoPowFrameFun, mul_assoc] using hsub ⟨z, hdisk⟩
  have hvan : ∀ m : ℕ, c' m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hdiv : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2) \ {0},
          (∑' k : ℕ, c' (k + m) * z ^ k) = 0 := fun z ⟨hz, hz0⟩ ↦ by
        have hsum_all := hsum_ball z hz
        have hsplit := hsum_all.sum_add_tsum_nat_add m
        have hhead : ∑ k ∈ Finset.range m, c' k * z ^ k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
        rw [htsum_ball z hz, hhead, zero_add] at hsplit
        have hfact : (∑' k : ℕ, c' (k + m) * z ^ (k + m)) =
            (∑' k : ℕ, c' (k + m) * z ^ k) * z ^ m := by
          rw [← tsum_mul_right]
          exact tsum_congr fun k ↦ by rw [pow_add]; ring
        rw [hfact] at hsplit
        exact (mul_eq_zero.mp hsplit).resolve_right (pow_ne_zero m hz0)
      let M : ℕ → ℝ := fun k ↦ ‖c' (k + m)‖ * (1 / 4 : ℝ) ^ k
      have hM_sum : Summable M := by
        have hs := (hsum_ball (1 / 4) (by simp; norm_num)).norm
        have hs_shift := (summable_nat_add_iff m).mpr hs
        refine (hs_shift.mul_right ((1 / 4 : ℝ) ^ m)⁻¹).congr fun k ↦ ?_
        have h14_norm : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
        simp only [M, norm_mul, norm_pow, h14_norm, pow_add, mul_assoc]
        have hne : (1 / 4 : ℝ) ^ m ≠ 0 := by positivity
        rw [mul_inv_cancel₀ hne, mul_one]
      have htend : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, c' (k + m) * (t : ℂ) ^ k)
          (𝓝[>] (0 : ℝ)) (𝓝 (c' m)) := by
        have hcont_seq : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, c' (k + m) * (t : ℂ) ^ k)
            (𝓝[>] (0 : ℝ)) (𝓝 (∑' k : ℕ, c' (k + m) * (0 : ℂ) ^ k)) := by
          refine tendsto_tsum_of_dominated_convergence hM_sum (fun k ↦ ?_) ?_
          · exact ((continuous_const.mul (continuous_pow k)).comp
              Complex.continuous_ofReal).continuousWithinAt
          · rw [eventually_nhdsWithin_iff]
            refine Metric.eventually_nhds_iff.mpr ⟨1 / 4, by norm_num, fun t ht _ k ↦ ?_⟩
            have ht14 : ‖(t : ℂ)‖ ≤ 1 / 4 := by
              rw [Complex.norm_real]; exact (by simpa [Real.dist_eq] using ht.le)
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht14 k)
              (norm_nonneg _)
        have hts0 : (∑' k : ℕ, c' (k + m) * (0 : ℂ) ^ k) = c' m := by
          rw [tsum_eq_single 0]
          · simp
          · intro k hk; simp [hk]
        exact hts0 ▸ hcont_seq
      have htend0 : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, c' (k + m) * (t : ℂ) ^ k)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
        symm
        exact hdiv (t : ℂ) ⟨by simpa [Metric.mem_ball, Real.norm_of_nonneg ht.1.le] using
          (ht.2.trans (by norm_num : (1 / 4 : ℝ) < 1 / 2)), Complex.ofReal_ne_zero.mpr ht.1.ne'⟩
      exact tendsto_nhds_unique htend htend0
  have hd_zero : ∀ k : ℕ, d k = 0 := fun k ↦ by
    have hk := hvan k
    have hpos_ch : 0 < Nat.choose (k + n) n := Nat.choose_pos (Nat.le_add_left n k)
    have hsqrt_ne : (√(Nat.choose (k + n) n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hpos_ch))
    exact (mul_eq_zero.mp hk).resolve_right hsqrt_ne
  exact sub_eq_zero.mp (lp.ext (funext hd_zero))

/-- Orthonormal basis `{√(Nat.choose (k + n) n) * z^k}_{k ∈ ℕ}` of
`KernelRKHS (szegoKernelPow (n + 1))`. -/
def szegoPowBasis (n : ℕ) :
    HilbertBasis ℕ ℂ
      (KernelRKHS (szegoKernelPow (n + 1)) (isPosDefKernel_szegoKernelPow (n + 1))) :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum (hasSum_szegoKernelPow n)
    (isPosDefKernel_szegoKernelPow (n + 1))).2.mpr
    (injective_l2SynthesisMap_szegoPowFrameFun n)).choose

/-- Pointwise evaluation of `szegoPowBasis n k`:
`szegoPowBasis n k z = √(Nat.choose (k + n) n) * (z : ℂ) ^ k`. -/
@[simp, grind =]
theorem szegoPowBasis_apply (n k : ℕ) (z : unitDisk) :
    szegoPowBasis n k z = szegoPowFrameFun n k z :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum (hasSum_szegoKernelPow n)
    (isPosDefKernel_szegoKernelPow (n + 1))).2.mpr
    (injective_l2SynthesisMap_szegoPowFrameFun n)).choose_spec k z

/-- Monomial `z ↦ (z : ℂ) ^ k` viewed in `KernelRKHS (szegoKernelPow (n + 1))`. -/
def szegoPowMonomial (n k : ℕ) :
    KernelRKHS (szegoKernelPow (n + 1)) (isPosDefKernel_szegoKernelPow (n + 1)) :=
  ((√(Nat.choose (k + n) n : ℝ) : ℝ) : ℂ)⁻¹ • szegoPowBasis n k

/-- Pointwise evaluation of `szegoPowMonomial n k`. -/
@[simp, grind =]
theorem szegoPowMonomial_apply (n k : ℕ) (z : unitDisk) :
    szegoPowMonomial n k z = (z : ℂ) ^ k := by
  have hpos_ch : 0 < Nat.choose (k + n) n := Nat.choose_pos (Nat.le_add_left n k)
  have hsqrt_ne : (√(Nat.choose (k + n) n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hpos_ch))
  simp [szegoPowMonomial, szegoPowFrameFun, inv_mul_cancel_left₀ hsqrt_ne]

/-- Exact squared norm `‖z^k‖_{K_{n+1}}^2 = (Nat.choose (k + n) n : ℝ)⁻¹` for `n, k : ℕ`. -/
theorem norm_szegoPowMonomial_succ_sq (n k : ℕ) :
    ‖szegoPowMonomial n k‖ ^ 2 = ((Nat.choose (k + n) n : ℝ)⁻¹) := by
  rw [szegoPowMonomial, norm_smul, (szegoPowBasis n).orthonormal.1 k, mul_one,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- For every `n ≥ 1` and `k : ℕ`, any `f` evaluating to `z^k` in `KernelRKHS (szegoKernelPow n)`
has squared norm `(Nat.choose (k + n - 1) k : ℝ)⁻¹`. -/
theorem norm_szegoPowMonomial_sq_eq_one_div_choose {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (f : KernelRKHS (szegoKernelPow n) (isPosDefKernel_szegoKernelPow n))
    (hf : ∀ z : unitDisk, f z = (z : ℂ) ^ k) :
    ‖f‖ ^ 2 = ((Nat.choose (k + n - 1) k : ℝ)⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have heq : f = szegoPowMonomial m k := RKHS.ext fun z ↦ by simp [hf z]
  rw [heq, norm_szegoPowMonomial_succ_sq]
  have hch : Nat.choose (k + m) m = Nat.choose (k + (m + 1) - 1) k := by
    rw [show k + (m + 1) - 1 = k + m by omega, Nat.choose_symm_of_eq_add rfl]
  rw [hch]

/-- Bergman-space (`n = 2`) exact monomial squared norm `‖z^k‖_{K_2}^2 = (1 + k : ℝ)⁻¹`. -/
theorem norm_szegoPowMonomial_two_sq (k : ℕ) :
    ‖szegoPowMonomial 1 k‖ ^ 2 = ((1 + k : ℝ)⁻¹) := by
  rw [norm_szegoPowMonomial_succ_sq, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, add_comm]

/-- For every `k ≥ 1`, `‖z^k‖_{K_{n+1}} → 0` as `n → ∞`. -/
theorem tendsto_norm_szegoPowMonomial {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ‖szegoPowMonomial n k‖) atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, ‖szegoPowMonomial n k‖ ^ 2 ≤ ((n + 1 : ℝ)⁻¹) := fun n ↦ by
    rw [norm_szegoPowMonomial_succ_sq]
    refine inv_anti₀ (by positivity) ?_
    have h1 : n + 1 = Nat.choose (n + 1) 1 := (Nat.choose_one_right (n + 1)).symm
    have hmono : Nat.choose (n + 1) 1 ≤ Nat.choose (k + n) n := by
      rw [Nat.choose_symm_of_eq_add (show n + 1 = 1 + n by omega)]
      exact Nat.choose_le_choose n (by omega)
    exact_mod_cast (h1 ▸ hmono : n + 1 ≤ Nat.choose (k + n) n)
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsq : Tendsto (fun n : ℕ ↦ ‖szegoPowMonomial n k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ sq_nonneg _) hle
  have hsqrt : Tendsto (fun n : ℕ ↦ √(‖szegoPowMonomial n k‖ ^ 2)) atTop (𝓝 √0) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- At every nonzero point `z ∈ unitDisk`, the diagonal `(szegoKernelPow n z z).re` is unbounded
above as `n → ∞` (showing why `\sup_n K_n(x, x) < ∞` is essential in the monotone limit
theorem). -/
theorem not_bddAbove_szegoKernelPow_diag {z : unitDisk} (hz : (z : ℂ) ≠ 0) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ (szegoKernelPow n z z).re) := by
  have hgt : 1 < (szegoKernel z z).re := by
    have hnorm_pos : 0 < ‖(z : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hnorm_lt : ‖(z : ℂ)‖ ^ 2 < 1 := by
      have := norm_coe_unitDisk_lt_one z
      nlinarith [norm_nonneg (z : ℂ)]
    have hmul : conj (z : ℂ) * (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hval : (szegoKernel z z).re = (1 - ‖(z : ℂ)‖ ^ 2)⁻¹ := by
      rw [szegoKernel_apply, hmul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hval]
    exact (one_lt_inv₀ (sub_pos.mpr hnorm_lt)).mpr (by linarith)
  have hre_pow : ∀ n : ℕ, (szegoKernelPow n z z).re = (szegoKernel z z).re ^ n := fun n ↦ by
    have hmul : conj (z : ℂ) * (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hval : (szegoKernel z z).re = (1 - ‖(z : ℂ)‖ ^ 2)⁻¹ := by
      rw [szegoKernel_apply, hmul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [szegoKernelPow_apply, hmul, hval]
    norm_cast
  intro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt) (B + 1)).exists
  have hle : (szegoKernelPow n z z).re ≤ B := hB ⟨n, rfl⟩
  rw [hre_pow n] at hle
  linarith

end SzegoHadamardPowers

/-! ### 2. Cantor iterated function system Koopman operator -/

section CantorKoopman

/-- Extension of `f : C(Set.Icc (0 : ℝ) 1, ℂ)` to `ℝ → ℂ` by setting `0` outside `[0, 1]`. -/
def cantorExt (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (x : ℝ) : ℂ :=
  if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0

@[simp]
theorem cantorExt_of_mem {f : C(Set.Icc (0 : ℝ) 1, ℂ)} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cantorExt f x = f ⟨x, hx⟩ := by
  simp [cantorExt, hx]

@[simp]
theorem cantorExt_of_not_mem {f : C(Set.Icc (0 : ℝ) 1, ℂ)} {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    cantorExt f x = 0 := by
  simp [cantorExt, hx]

/-- Single-step Cantor Koopman / transfer operator `(T g)(x) = g(3x) + g(3x - 2)` on `ℝ → ℂ`. -/
def cantorKoopmanStep (g : ℝ → ℂ) (x : ℝ) : ℂ := g (3 * x) + g (3 * x - 2)

@[simp]
theorem cantorKoopmanStep_apply (g : ℝ → ℂ) (x : ℝ) :
    cantorKoopmanStep g x = g (3 * x) + g (3 * x - 2) := by rfl

/-- `n`-th iterate `T^n g` of `cantorKoopmanStep`. -/
def cantorKoopman (n : ℕ) (g : ℝ → ℂ) : ℝ → ℂ := cantorKoopmanStep^[n] g

@[simp]
theorem cantorKoopman_zero (g : ℝ → ℂ) : cantorKoopman 0 g = g := by rfl

@[simp]
theorem cantorKoopman_succ (n : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    cantorKoopman (n + 1) g x =
      cantorKoopman n g (3 * x) + cantorKoopman n g (3 * x - 2) :=
  congrFun (Function.iterate_succ_apply' cantorKoopmanStep n g) x

/-- Left branch `τ₁(x) = x / 3` of the middle-third Cantor iterated function system. -/
def cantorLeftMap (x : ℝ) : ℝ := x / 3

/-- Evaluation of `cantorLeftMap`. -/
@[simp, grind =]
theorem cantorLeftMap_apply (x : ℝ) : cantorLeftMap x = x / 3 := by rfl

/-- Right branch `τ₂(x) = (2 + x) / 3` of the middle-third Cantor iterated function system. -/
def cantorRightMap (x : ℝ) : ℝ := (2 + x) / 3

/-- Evaluation of `cantorRightMap`. -/
@[simp, grind =]
theorem cantorRightMap_apply (x : ℝ) : cantorRightMap x = (2 + x) / 3 := by rfl

private lemma mem_preCantorSet_succ_iff {n : ℕ} {x : ℝ} :
    x ∈ preCantorSet (n + 1) ↔ 3 * x ∈ preCantorSet n ∨ 3 * x - 2 ∈ preCantorSet n := by
  rw [preCantorSet_succ, Set.mem_union, Set.mem_image, Set.mem_image]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · left; simpa [show 3 * (y / 3) = y by ring] using hy
    · right; simpa [show 3 * ((2 + y) / 3) - 2 = y by ring] using hy
  · rintro (h | h)
    · left; exact ⟨3 * x, h, by ring⟩
    · right; exact ⟨3 * x - 2, h, by ring⟩

/-- **Pre-Cantor support property**: if `g` vanishes outside `[0, 1]`, then `cantorKoopman n g x`
vanishes whenever `x ∉ preCantorSet n`. -/
theorem cantorKoopman_eq_zero_of_not_mem_preCantorSet {g : ℝ → ℂ}
    (hg : ∀ x ∉ Set.Icc (0 : ℝ) 1, g x = 0) (n : ℕ) {x : ℝ} (hx : x ∉ preCantorSet n) :
    cantorKoopman n g x = 0 := by
  induction n generalizing x with
  | zero => exact hg x (by simpa [preCantorSet_zero] using hx)
  | succ n ih =>
    rw [mem_preCantorSet_succ_iff, not_or] at hx
    rw [cantorKoopman_succ, ih hx.1, ih hx.2, add_zero]

/-- **Cantor support lemma (corrected)**: for any `g : ℝ → ℂ` vanishing outside `[0, 1]`
(in particular `cantorExt f`), `cantorKoopman n g x = 0` for all sufficiently large `n` whenever
`x ∉ cantorSet`, hence `cantorKoopman n g x → 0` as `n → ∞`. -/
theorem tendsto_cantorKoopman_eq_zero_of_not_mem_cantorSet {g : ℝ → ℂ}
    (hg : ∀ x ∉ Set.Icc (0 : ℝ) 1, g x = 0) {x : ℝ} (hx : x ∉ cantorSet) :
    Tendsto (fun n : ℕ ↦ cantorKoopman n g x) atTop (𝓝 0) := by
  simp only [cantorSet, Set.mem_iInter, not_forall] at hx
  obtain ⟨N, hN⟩ := hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  symm
  exact cantorKoopman_eq_zero_of_not_mem_preCantorSet hg n
    (fun hmem ↦ hN (preCantorSet_antitone hn hmem))

/-- Exact formula for `cantorKoopman n g x` on `cantorSet`: `cantorKoopman n g x` equals
`g ((cantorSequence x).get n)` whenever `g` vanishes outside `[0, 1]`. -/
theorem cantorKoopman_eq_of_mem_cantorSet {g : ℝ → ℂ}
    (hg : ∀ x ∉ Set.Icc (0 : ℝ) 1, g x = 0) (n : ℕ) {x : ℝ} (hx : x ∈ cantorSet) :
    cantorKoopman n g x = g ((cantorSequence x).get n) := by
  induction n generalizing x with
  | zero => simp [cantorSequence]
  | succ n ih =>
    have hx1 : x ∈ preCantorSet 1 := (Set.mem_iInter.mp hx) 1
    rw [mem_preCantorSet_succ_iff, preCantorSet_zero] at hx1
    have hstep_mem : cantorStep x ∈ cantorSet := cantorStep_mem_cantorSet hx
    have hget : (cantorSequence x).get (n + 1) = (cantorSequence (cantorStep x)).get n := by
      simp [cantorSequence, Stream'.get_succ_iterate]
    rw [cantorKoopman_succ, hget]
    by_cases hL : x ∈ Set.Icc (0 : ℝ) (1 / 3)
    · have hR_not : 3 * x - 2 ∉ Set.Icc (0 : ℝ) 1 := by
        intro hmem; linarith [hL.1, hL.2, hmem.1, hmem.2]
      have hL_not_pre : 3 * x - 2 ∉ preCantorSet n :=
        fun h ↦ hR_not (preCantorSet_subset_unitInterval h)
      have hstep : cantorStep x = 3 * x := by
        simp only [cantorStep, hL, ↓reduceIte]
      rw [cantorKoopman_eq_zero_of_not_mem_preCantorSet hg n hL_not_pre, add_zero, ← hstep]
      exact ih hstep_mem
    · have hR_mem : 3 * x - 2 ∈ Set.Icc (0 : ℝ) 1 := by
        rcases hx1 with h3 | h32
        · exfalso; exact hL ⟨by linarith [h3.1], by linarith [h3.2]⟩
        · exact h32
      have hL_not : 3 * x ∉ Set.Icc (0 : ℝ) 1 := by
        intro hmem
        exact hL ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hL_not_pre : 3 * x ∉ preCantorSet n :=
        fun h ↦ hL_not (preCantorSet_subset_unitInterval h)
      have hstep : cantorStep x = 3 * x - 2 := by
        simp only [cantorStep, hL, ↓reduceIte]
      rw [cantorKoopman_eq_zero_of_not_mem_preCantorSet hg n hL_not_pre, zero_add, ← hstep]
      exact ih hstep_mem

/-- If `f : C(Set.Icc (0 : ℝ) 1, ℂ)` is constant on `cantorSet` with value `c`, then
`cantorKoopman n (cantorExt f) x = c` for all `n` and `x ∈ cantorSet`. -/
theorem cantorKoopman_eq_const_on_cantorSet {f : C(Set.Icc (0 : ℝ) 1, ℂ)} {c : ℂ}
    (hf : ∀ x (hx : x ∈ cantorSet), f ⟨x, cantorSet_subset_unitInterval hx⟩ = c)
    (n : ℕ) {x : ℝ} (hx : x ∈ cantorSet) :
    cantorKoopman n (cantorExt f) x = c := by
  rw [cantorKoopman_eq_of_mem_cantorSet (fun y hy ↦ cantorExt_of_not_mem hy) n hx]
  have hmem := cantorSequence_mem_cantorSet hx n
  rw [cantorExt_of_mem (cantorSet_subset_unitInterval hmem)]
  exact hf _ hmem

/-- **Oscillation counterexample for `cantorKoopman`**: for the continuous function
`f(x) = (x : ℂ)` on `[0, 1]`, at `x = 1 / 4 ∈ cantorSet`, `cantorKoopman n (cantorExt f) (1 / 4)`
alternates between `1 / 4` (even `n`) and `3 / 4` (odd `n`) and does not converge as `n → ∞`. -/
theorem not_tendsto_cantorKoopman_of_linear :
    let f : C(Set.Icc (0 : ℝ) 1, ℂ) :=
      ⟨fun x ↦ (x.1 : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
    ∀ L : ℂ, ¬ Tendsto (fun n : ℕ ↦ cantorKoopman n (cantorExt f) (1 / 4)) atTop (𝓝 L) := by
  intro f L hL
  have h14 : (1 / 4 : ℝ) ∈ cantorSet := quarter_mem_cantorSet
  have h34 : (3 / 4 : ℝ) ∈ cantorSet := by
    rw [cantorSet_eq_union_halves]
    exact Or.inr ⟨1 / 4, h14, by norm_num⟩
  have hstep14 : cantorStep (1 / 4) = 3 / 4 := by
    have hmem : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := by norm_num
    simp only [cantorStep, hmem, ↓reduceIte]; norm_num
  have hstep34 : cantorStep (3 / 4) = 1 / 4 := by
    have hnot : ¬ (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := by norm_num
    simp only [cantorStep, hnot, ↓reduceIte]; norm_num
  have hseq : ∀ m : ℕ,
      (cantorSequence (1 / 4)).get (2 * m) = 1 / 4 ∧
        (cantorSequence (1 / 4)).get (2 * m + 1) = 3 / 4 := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨by simp [cantorSequence], ?_⟩
      change (cantorSequence (1 / 4)).get (0 + 1) = 3 / 4
      rw [cantorSequence, Stream'.get_succ_iterate']
      change cantorStep (1 / 4) = 3 / 4
      exact hstep14
    | succ m ih =>
      have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have hge1 : (cantorSequence (1 / 4)).get (2 * (m + 1)) = 1 / 4 := by
        rw [h2m2, cantorSequence, Stream'.get_succ_iterate']
        change cantorStep ((cantorSequence (1 / 4)).get (2 * m + 1)) = 1 / 4
        rw [ih.2, hstep34]
      refine ⟨hge1, ?_⟩
      rw [cantorSequence, Stream'.get_succ_iterate']
      change cantorStep ((cantorSequence (1 / 4)).get (2 * (m + 1))) = 3 / 4
      rw [hge1, hstep14]
  have heven : Tendsto (fun m : ℕ ↦ cantorKoopman (2 * m) (cantorExt f) (1 / 4))
      atTop (𝓝 (1 / 4 : ℂ)) := by
    refine tendsto_const_nhds.congr fun m ↦ ?_
    rw [cantorKoopman_eq_of_mem_cantorSet (fun y hy ↦ cantorExt_of_not_mem hy) (2 * m) h14,
      (hseq m).1, cantorExt_of_mem (cantorSet_subset_unitInterval h14)]
    simp [f]
  have hodd : Tendsto (fun m : ℕ ↦ cantorKoopman (2 * m + 1) (cantorExt f) (1 / 4))
      atTop (𝓝 (3 / 4 : ℂ)) := by
    refine tendsto_const_nhds.congr fun m ↦ ?_
    rw [cantorKoopman_eq_of_mem_cantorSet (fun y hy ↦ cantorExt_of_not_mem hy) (2 * m + 1) h14,
      (hseq m).2, cantorExt_of_mem (cantorSet_subset_unitInterval h34)]
    simp [f]
  have hL_even : Tendsto (fun m : ℕ ↦ cantorKoopman (2 * m) (cantorExt f) (1 / 4))
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have hL_odd : Tendsto (fun m : ℕ ↦ cantorKoopman (2 * m + 1) (cantorExt f) (1 / 4))
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have h1 : (1 / 4 : ℂ) = L := tendsto_nhds_unique heven hL_even
  have h2 : (3 / 4 : ℂ) = L := tendsto_nhds_unique hodd hL_odd
  have hneq : (1 / 4 : ℂ) ≠ 3 / 4 := by norm_num
  exact hneq (h1.trans h2.symm)

/-- Pointwise convergence of `cantorKoopman n (cantorExt f)` on `ℝ`: if `F` is a limit function
on `cantorSet` along `cantorSequence`, extending `F` by `0` outside `cantorSet` gives the
pointwise limit on all of `ℝ` (and `F` is supported in `cantorSet`). -/
theorem tendsto_cantorKoopman_eq_zero_off_cantorSet_and_limit {g : ℝ → ℂ}
    (hg : ∀ x ∉ Set.Icc (0 : ℝ) 1, g x = 0) {F : ℝ → ℂ}
    (hF_supp : ∀ x ∉ cantorSet, F x = 0)
    (hF_cantor : ∀ x ∈ cantorSet,
      Tendsto (fun n : ℕ ↦ g ((cantorSequence x).get n)) atTop (𝓝 (F x))) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ cantorKoopman n g x) atTop (𝓝 (F x)) := by
  by_cases hx : x ∈ cantorSet
  · exact (hF_cantor x hx).congr fun n ↦
      (cantorKoopman_eq_of_mem_cantorSet hg n hx).symm
  · rw [hF_supp x hx]
    exact tendsto_cantorKoopman_eq_zero_of_not_mem_cantorSet hg hx

end CantorKoopman

/-! ### 3. Cantor iterated kernels and `T`-invariance -/

section CantorKernelLimits

/-- `n`-th iterated Cantor kernel
`K_n(x, y) = ∑' i, cantorKoopman n (g i) x * conj (cantorKoopman n (g i) y)`. -/
def cantorKernelIter {ι : Type*} (g : ι → ℝ → ℂ) (n : ℕ) (x y : ℝ) : ℂ :=
  ∑' i : ι, cantorKoopman n (g i) x * conj (cantorKoopman n (g i) y)

/-- Single-step action of `cantorKoopmanStep` on a kernel expanded by a family `l : ι → ℝ → ℂ`. -/
def cantorKernelAction {ι : Type*} (l : ι → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∑' i : ι, cantorKoopmanStep (l i) x * conj (cantorKoopmanStep (l i) y)

/-- If `(g i x)_i ∈ ℓ²` for all `x : ℝ`, then `(cantorKoopman n (g i) x)_i ∈ ℓ²` for all
`n : ℕ` and `x : ℝ`. -/
theorem summable_norm_sq_cantorKoopman {ι : Type*} {g : ι → ℝ → ℂ}
    (hg_l2 : ∀ x : ℝ, Summable fun i : ι ↦ ‖g i x‖ ^ 2) (n : ℕ) (x : ℝ) :
    Summable fun i : ι ↦ ‖cantorKoopman n (g i) x‖ ^ 2 := by
  induction n generalizing x with
  | zero => simpa using hg_l2 x
  | succ n ih =>
    have hbound : ∀ i : ι, ‖cantorKoopman (n + 1) (g i) x‖ ^ 2 ≤
        2 * ‖cantorKoopman n (g i) (3 * x)‖ ^ 2 +
          2 * ‖cantorKoopman n (g i) (3 * x - 2)‖ ^ 2 := fun i ↦ by
      rw [cantorKoopman_succ]
      have htri : ‖cantorKoopman n (g i) (3 * x) + cantorKoopman n (g i) (3 * x - 2)‖ ≤
          ‖cantorKoopman n (g i) (3 * x)‖ + ‖cantorKoopman n (g i) (3 * x - 2)‖ :=
        norm_add_le _ _
      have hsq : (‖cantorKoopman n (g i) (3 * x)‖ +
          ‖cantorKoopman n (g i) (3 * x - 2)‖) ^ 2 ≤
          2 * ‖cantorKoopman n (g i) (3 * x)‖ ^ 2 +
            2 * ‖cantorKoopman n (g i) (3 * x - 2)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖cantorKoopman n (g i) (3 * x)‖ -
          ‖cantorKoopman n (g i) (3 * x - 2)‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    exact (((ih (3 * x)).mul_left 2).add ((ih (3 * x - 2)).mul_left 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) hbound

/-- Absolute summability of the series defining `cantorKernelIter g n x y`. -/
theorem hasSum_cantorKernelIter {ι : Type*} {g : ι → ℝ → ℂ}
    (hg_l2 : ∀ x : ℝ, Summable fun i : ι ↦ ‖g i x‖ ^ 2) (n : ℕ) (x y : ℝ) :
    HasSum (fun i : ι ↦ cantorKoopman n (g i) x * conj (cantorKoopman n (g i) y))
      (cantorKernelIter g n x y) := by
  have hx := summable_norm_sq_cantorKoopman hg_l2 n x
  have hy := summable_norm_sq_cantorKoopman hg_l2 n y
  have hsum : Summable fun i : ι ↦ cantorKoopman n (g i) x * conj (cantorKoopman n (g i) y) := by
    refine ((hx.mul_left (1 / 2 : ℝ)).add (hy.mul_left (1 / 2 : ℝ))).of_norm_bounded fun i ↦ ?_
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖cantorKoopman n (g i) x‖ - ‖cantorKoopman n (g i) y‖)]
  exact hsum.hasSum

/-- `cantorKernelIter g n` is a positive-definite kernel on `ℝ × ℝ` for every `n : ℕ`. -/
theorem isPosDefKernel_cantorKernelIter {ι : Type*} {g : ι → ℝ → ℂ}
    (hg_l2 : ∀ x : ℝ, Summable fun i : ι ↦ ‖g i x‖ ^ 2) (n : ℕ) :
    IsPosDefKernel (cantorKernelIter g n) :=
  isPosDefKernel_of_hasSum_mul_conj (hasSum_cantorKernelIter hg_l2 n)

/-- Whenever `g i` vanishes outside `[0, 1]` for all `i`, `cantorKernelIter g n x y = 0`
whenever `x ∉ preCantorSet n` or `y ∉ preCantorSet n`. -/
theorem cantorKernelIter_eq_zero_of_not_mem_preCantorSet {ι : Type*} {g : ι → ℝ → ℂ}
    (hg_supp : ∀ i, ∀ x ∉ Set.Icc (0 : ℝ) 1, g i x = 0) (n : ℕ) {x y : ℝ}
    (hxy : x ∉ preCantorSet n ∨ y ∉ preCantorSet n) :
    cantorKernelIter g n x y = 0 := by
  simp only [cantorKernelIter]
  have hzero : ∀ i : ι,
      cantorKoopman n (g i) x * conj (cantorKoopman n (g i) y) = 0 := fun i ↦ by
    rcases hxy with hx | hy
    · rw [cantorKoopman_eq_zero_of_not_mem_preCantorSet (hg_supp i) n hx, zero_mul]
    · rw [cantorKoopman_eq_zero_of_not_mem_preCantorSet (hg_supp i) n hy, map_zero, mul_zero]
  simp_rw [hzero]; exact tsum_zero

/-- Pointwise limit kernel `K_∞(x, y) = ∑' i, F i x * conj (F i y)` on `ℝ × ℝ`. -/
def cantorKernelLimit {ι : Type*} (F : ι → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∑' i : ι, F i x * conj (F i y)

/-- Definitional unfolding of `cantorKernelLimit`. -/
theorem cantorKernelLimit_def {ι : Type*} (F : ι → ℝ → ℂ) (x y : ℝ) :
    cantorKernelLimit F x y = ∑' i : ι, F i x * conj (F i y) := by rfl

/-- **Cantor kernel limit theorem (repaired formulation)**: let `g : ι → ℝ → ℂ` satisfy
`g i x = 0` outside `[0, 1]` and `(g i x)_i ∈ ℓ²`, and suppose `F : ι → ℝ → ℂ` satisfies
`cantorKoopman n (g i) x → F i x` pointwise with
`cantorKernelIter g n x y → cantorKernelLimit F x y` pointwise as `n → ∞`.
Then:
1. `cantorKernelLimit F` is positive definite on `ℝ × ℝ` (hence on `cantorSet × cantorSet`);
2. `F i x = 0` and `cantorKernelLimit F x y = 0` whenever `x ∉ cantorSet` or `y ∉ cantorSet`;
3. `F i` is fixed by `cantorKoopmanStep` (`T F_i = F_i`), hence `cantorKernelLimit F` is
   `T`-invariant (`cantorKernelAction F x y = cantorKernelLimit F x y`). -/
theorem cantorKernelLimit_spec {ι : Type*} {g F : ι → ℝ → ℂ}
    (hg_supp : ∀ i, ∀ x ∉ Set.Icc (0 : ℝ) 1, g i x = 0)
    (hg_l2 : ∀ x : ℝ, Summable fun i : ι ↦ ‖g i x‖ ^ 2)
    (hF_lim : ∀ i (x : ℝ), Tendsto (fun n ↦ cantorKoopman n (g i) x) atTop (𝓝 (F i x)))
    (hK_lim : ∀ x y : ℝ,
      Tendsto (fun n ↦ cantorKernelIter g n x y) atTop (𝓝 (cantorKernelLimit F x y))) :
    IsPosDefKernel (cantorKernelLimit F) ∧
    (∀ i, ∀ x ∉ cantorSet, F i x = 0) ∧
    (∀ x y : ℝ, x ∉ cantorSet ∨ y ∉ cantorSet → cantorKernelLimit F x y = 0) ∧
    (∀ i : ι, cantorKoopmanStep (F i) = F i) ∧
    (∀ x y : ℝ, cantorKernelAction F x y = cantorKernelLimit F x y) := by
  have hK_pd : IsPosDefKernel (cantorKernelLimit F) :=
    isPosDefKernel_iff.mpr <| Matrix.PosSemidef.of_forall_tendsto
      (fun n ↦ isPosDefKernel_iff.mp (isPosDefKernel_cantorKernelIter hg_l2 n)) hK_lim
  have hF_supp : ∀ i, ∀ x ∉ cantorSet, F i x = 0 := fun i x hx ↦
    tendsto_nhds_unique (hF_lim i x)
      (tendsto_cantorKoopman_eq_zero_of_not_mem_cantorSet (hg_supp i) hx)
  have hK_supp : ∀ x y : ℝ, x ∉ cantorSet ∨ y ∉ cantorSet → cantorKernelLimit F x y = 0 :=
    fun x y hxy ↦ by
      have hzero : ∀ i : ι, F i x * conj (F i y) = 0 := fun i ↦ by
        rcases hxy with hx | hy
        · rw [hF_supp i x hx, zero_mul]
        · rw [hF_supp i y hy, map_zero, mul_zero]
      simp_rw [cantorKernelLimit, hzero]; exact tsum_zero
  have hF_fix : ∀ i : ι, cantorKoopmanStep (F i) = F i := fun i ↦ funext fun x ↦ by
    have hshift : Tendsto (fun n ↦ cantorKoopman (n + 1) (g i) x) atTop (𝓝 (F i x)) :=
      (hF_lim i x).comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun n ↦ cantorKoopman n (g i) (3 * x) +
        cantorKoopman n (g i) (3 * x - 2)) atTop (𝓝 (F i (3 * x) + F i (3 * x - 2))) :=
      (hF_lim i (3 * x)).add (hF_lim i (3 * x - 2))
    exact tendsto_nhds_unique (hrhs.congr fun n ↦ (cantorKoopman_succ n (g i) x).symm) hshift
  have hK_act : ∀ x y : ℝ, cantorKernelAction F x y = cantorKernelLimit F x y := fun x y ↦ by
    simp only [cantorKernelAction, hF_fix, cantorKernelLimit]
  exact ⟨hK_pd, hF_supp, hK_supp, hF_fix, hK_act⟩

/-- Non-vacuous Cantor-kernel limit witness: for `g i x = (1 / 2 : ℂ) ^ i * 1_{[0, 1]}(x)`,
the hypotheses of `cantorKernelLimit_spec` hold with nontrivial limit
`F i x = (1 / 2 : ℂ) ^ i * 1_{cantorSet}(x)` and
`cantorKernelLimit F x y = (4 / 3) * 1_{cantorSet}(x) * 1_{cantorSet}(y)`. -/
theorem exists_nontrivial_cantorKernelLimit_example :
    ∃ (g F : ℕ → ℝ → ℂ),
      (∀ i, ∀ x ∉ Set.Icc (0 : ℝ) 1, g i x = 0) ∧
      (∀ x : ℝ, Summable fun i : ℕ ↦ ‖g i x‖ ^ 2) ∧
      (∀ i (x : ℝ), Tendsto (fun n ↦ cantorKoopman n (g i) x) atTop (𝓝 (F i x))) ∧
      (∀ x y : ℝ,
        Tendsto (fun n ↦ cantorKernelIter g n x y) atTop (𝓝 (cantorKernelLimit F x y))) ∧
      cantorKernelLimit F (1 / 4) (1 / 4) = 4 / 3 := by
  classical
  let g : ℕ → ℝ → ℂ := fun i x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then ((1 / 2 : ℂ) ^ i) else 0
  let F : ℕ → ℝ → ℂ := fun i x ↦ if x ∈ cantorSet then ((1 / 2 : ℂ) ^ i) else 0
  have hg_supp : ∀ i, ∀ x ∉ Set.Icc (0 : ℝ) 1, g i x = 0 := fun i x hx ↦
    ite_eq_right fun h ↦ absurd h hx
  have hg_l2 : ∀ x : ℝ, Summable fun i : ℕ ↦ ‖g i x‖ ^ 2 := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hgeom : Summable fun i : ℕ ↦ ((1 / 4 : ℝ) ^ i) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine hgeom.congr fun i ↦ ?_
      have hgi : g i x = (1 / 2 : ℂ) ^ i := by dsimp only [g]; split_ifs; rfl
      rw [hgi, norm_pow, ← pow_mul, mul_comm i 2, pow_mul]
      norm_num
    · have h0 : ∀ i : ℕ, ‖g i x‖ ^ 2 = 0 := fun i ↦ by rw [hg_supp i x hx]; simp
      simp_rw [h0]; exact summable_zero
  have hF_lim : ∀ i (x : ℝ), Tendsto (fun n ↦ cantorKoopman n (g i) x) atTop (𝓝 (F i x)) := by
    intro i x
    by_cases hx : x ∈ cantorSet
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [cantorKoopman_eq_of_mem_cantorSet (hg_supp i) n hx]
      have hmem := cantorSet_subset_unitInterval (cantorSequence_mem_cantorSet hx n)
      have h1 : g i ((cantorSequence x).get n) = (1 / 2 : ℂ) ^ i := by
        dsimp only [g]; split_ifs; rfl
      have h2 : F i x = (1 / 2 : ℂ) ^ i := by dsimp only [F]; split_ifs; rfl
      rw [h1, h2]
    · have hF0 : F i x = 0 := by dsimp only [F]; split_ifs; rfl
      rw [hF0]
      exact tendsto_cantorKoopman_eq_zero_of_not_mem_cantorSet (hg_supp i) hx
  have hK_lim : ∀ x y : ℝ,
      Tendsto (fun n ↦ cantorKernelIter g n x y) atTop (𝓝 (cantorKernelLimit F x y)) := by
    intro x y
    by_cases hxy : x ∈ cantorSet ∧ y ∈ cantorSet
    · have hconst : ∀ n : ℕ, cantorKernelIter g n x y = cantorKernelLimit F x y := fun n ↦ by
        simp only [cantorKernelIter, cantorKernelLimit]
        refine tsum_congr fun i ↦ ?_
        rw [cantorKoopman_eq_of_mem_cantorSet (hg_supp i) n hxy.1,
          cantorKoopman_eq_of_mem_cantorSet (hg_supp i) n hxy.2]
        have hx_mem := cantorSet_subset_unitInterval (cantorSequence_mem_cantorSet hxy.1 n)
        have hy_mem := cantorSet_subset_unitInterval (cantorSequence_mem_cantorSet hxy.2 n)
        have hgx : g i ((cantorSequence x).get n) = (1 / 2 : ℂ) ^ i := by
          dsimp only [g]; split_ifs; rfl
        have hgy : g i ((cantorSequence y).get n) = (1 / 2 : ℂ) ^ i := by
          dsimp only [g]; split_ifs; rfl
        have hFx : F i x = (1 / 2 : ℂ) ^ i := by
          dsimp only [F]
          split_ifs with h
          · rfl
          · exact absurd hxy.1 h
        have hFy : F i y = (1 / 2 : ℂ) ^ i := by
          dsimp only [F]
          split_ifs with h
          · rfl
          · exact absurd hxy.2 h
        rw [hgx, hgy, hFx, hFy]
      exact tendsto_const_nhds.congr fun n ↦ (hconst n).symm
    · have hF0 : cantorKernelLimit F x y = 0 := by
        have hnot : x ∉ cantorSet ∨ y ∉ cantorSet := not_and_or.mp hxy
        have hzero : ∀ i : ℕ, F i x * conj (F i y) = 0 := fun i ↦ by
          rcases hnot with hx | hy
          · have : F i x = 0 := by dsimp only [F]; split_ifs; rfl
            rw [this, zero_mul]
          · have : F i y = 0 := by dsimp only [F]; split_ifs; rfl
            rw [this, map_zero, mul_zero]
        simp_rw [cantorKernelLimit, hzero]; exact tsum_zero
      rw [hF0]
      have hnot : x ∉ cantorSet ∨ y ∉ cantorSet := not_and_or.mp hxy
      rcases hnot with hx | hy
      · simp only [cantorSet, Set.mem_iInter, not_forall] at hx
        obtain ⟨N, hN⟩ := hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        symm
        exact cantorKernelIter_eq_zero_of_not_mem_preCantorSet hg_supp n
          (Or.inl fun hmem ↦ hN (preCantorSet_antitone hn hmem))
      · simp only [cantorSet, Set.mem_iInter, not_forall] at hy
        obtain ⟨N, hN⟩ := hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        symm
        exact cantorKernelIter_eq_zero_of_not_mem_preCantorSet hg_supp n
          (Or.inr fun hmem ↦ hN (preCantorSet_antitone hn hmem))
  have h14 : (1 / 4 : ℝ) ∈ cantorSet := quarter_mem_cantorSet
  have hval : cantorKernelLimit F (1 / 4) (1 / 4) = 4 / 3 := by
    have hterm : ∀ i : ℕ, F i (1 / 4) * conj (F i (1 / 4)) = ((1 / 4 : ℂ) ^ i) := fun i ↦ by
      have hF14 : F i (1 / 4) = (1 / 2 : ℂ) ^ i := by dsimp only [F]; split_ifs; rfl
      rw [hF14, map_pow, show conj (1 / 2 : ℂ) = 1 / 2 by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one,
          ← Complex.ofReal_div, Complex.conj_ofReal], ← mul_pow]
      norm_num
    simp only [cantorKernelLimit, hterm]
    rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℂ)‖ < 1)]
    norm_num
  exact ⟨g, F, hg_supp, hg_l2, hF_lim, hK_lim, hval⟩

/-- **Divergence / oscillation counterexample for Figure `fig:f2`**: for the `[0, 1]` Szegő
monomial family `f i x = x ^ i` extended by `0` outside `[0, 1]`, at the Cantor point
`x = 1 / 4 ∈ (0, 1) ∩ cantorSet`, `cantorKernelIter g (2 * m) (1 / 4) (1 / 4) = 16 / 15` while
`cantorKernelIter g (2 * m + 1) (1 / 4) (1 / 4) = 16 / 7`, so `K_n(1/4, 1/4)` does not converge
as `n → ∞`. -/
theorem not_tendsto_cantorKernelIter_of_szegoOnInterval :
    let g : ℕ → ℝ → ℂ := fun i x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then ((x : ℂ) ^ i) else 0
    ∀ L : ℂ, ¬ Tendsto (fun n : ℕ ↦ cantorKernelIter g n (1 / 4) (1 / 4)) atTop (𝓝 L) := by
  intro g L hL
  have hg_supp : ∀ i, ∀ x ∉ Set.Icc (0 : ℝ) 1, g i x = 0 := fun i x hx ↦
    ite_eq_right fun h ↦ absurd h hx
  have h14 : (1 / 4 : ℝ) ∈ cantorSet := quarter_mem_cantorSet
  have h34 : (3 / 4 : ℝ) ∈ cantorSet := by
    rw [cantorSet_eq_union_halves]
    exact Or.inr ⟨1 / 4, h14, by norm_num⟩
  have hstep14 : cantorStep (1 / 4) = 3 / 4 := by
    have hmem : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := by norm_num
    simp only [cantorStep, hmem, ↓reduceIte]; norm_num
  have hstep34 : cantorStep (3 / 4) = 1 / 4 := by
    have hnot : ¬ (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := by norm_num
    simp only [cantorStep, hnot, ↓reduceIte]; norm_num
  have hseq : ∀ m : ℕ,
      (cantorSequence (1 / 4)).get (2 * m) = 1 / 4 ∧
        (cantorSequence (1 / 4)).get (2 * m + 1) = 3 / 4 := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨by simp [cantorSequence], ?_⟩
      change (cantorSequence (1 / 4)).get (0 + 1) = 3 / 4
      rw [cantorSequence, Stream'.get_succ_iterate']
      change cantorStep (1 / 4) = 3 / 4
      exact hstep14
    | succ m ih =>
      have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have hge1 : (cantorSequence (1 / 4)).get (2 * (m + 1)) = 1 / 4 := by
        rw [h2m2, cantorSequence, Stream'.get_succ_iterate']
        change cantorStep ((cantorSequence (1 / 4)).get (2 * m + 1)) = 1 / 4
        rw [ih.2, hstep34]
      refine ⟨hge1, ?_⟩
      rw [cantorSequence, Stream'.get_succ_iterate']
      change cantorStep ((cantorSequence (1 / 4)).get (2 * (m + 1))) = 3 / 4
      rw [hge1, hstep14]
  have heven_val : ∀ m : ℕ, cantorKernelIter g (2 * m) (1 / 4) (1 / 4) = 16 / 15 := fun m ↦ by
    have hmem : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval h14
    have hterm : ∀ i : ℕ, cantorKoopman (2 * m) (g i) (1 / 4) *
        conj (cantorKoopman (2 * m) (g i) (1 / 4)) = ((1 / 16 : ℂ) ^ i) := fun i ↦ by
      rw [cantorKoopman_eq_of_mem_cantorSet (hg_supp i) (2 * m) h14, (hseq m).1]
      simp only [g, hmem, ↓reduceIte, ← Complex.ofReal_pow, Complex.conj_ofReal]
      push_cast; rw [← mul_pow]; norm_num
    simp only [cantorKernelIter, hterm]
    rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 16 : ℂ)‖ < 1)]
    norm_num
  have hodd_val : ∀ m : ℕ, cantorKernelIter g (2 * m + 1) (1 / 4) (1 / 4) = 16 / 7 := fun m ↦ by
    have hmem : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval h34
    have hterm : ∀ i : ℕ, cantorKoopman (2 * m + 1) (g i) (1 / 4) *
        conj (cantorKoopman (2 * m + 1) (g i) (1 / 4)) = ((9 / 16 : ℂ) ^ i) := fun i ↦ by
      rw [cantorKoopman_eq_of_mem_cantorSet (hg_supp i) (2 * m + 1) h14, (hseq m).2]
      simp only [g, hmem, ↓reduceIte, ← Complex.ofReal_pow, Complex.conj_ofReal]
      push_cast; rw [← mul_pow]; norm_num
    simp only [cantorKernelIter, hterm]
    rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(9 / 16 : ℂ)‖ < 1)]
    norm_num
  have hL_even : Tendsto (fun m : ℕ ↦ cantorKernelIter g (2 * m) (1 / 4) (1 / 4))
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have hL_odd : Tendsto (fun m : ℕ ↦ cantorKernelIter g (2 * m + 1) (1 / 4) (1 / 4))
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have h1 : (16 / 15 : ℂ) = L :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ (heven_val m).symm) hL_even
  have h2 : (16 / 7 : ℂ) = L :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ (hodd_val m).symm) hL_odd
  have hneq : (16 / 15 : ℂ) ≠ 16 / 7 := by norm_num
  exact hneq (h1.trans h2.symm)

end CantorKernelLimits

end Papers.arxiv_2501_11206

end
