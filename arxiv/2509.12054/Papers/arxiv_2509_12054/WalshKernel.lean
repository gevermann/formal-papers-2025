module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Skvortsov,
"Analogues of s-potential and s-energy of mass distribution on Cantor dyadic group and their
relation to Hausdorff dimension", arXiv:2509.12054 (v1), https://arxiv.org/abs/2509.12054.
Original paper copyright (c) 2025 Valentin Skvortsov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv-2509.12054/README.md.
-/

public import Papers.arxiv_2509_12054.Kernel

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Walsh–Fourier Coefficients and Asymptotics of the Dyadic `s`-Kernels

This module formalizes in Lean 4 (with standard axioms) Lemma 1 (`\label{lemma}`) of Section 3
and the `O(k ^ (s - 1))` coefficient asymptotics of Remark 1 in Subsection 4.2 of Valentin
Skvortsov, *Analogues of `s`-potential and `s`-energy of mass distribution on Cantor dyadic group
and their relation to Hausdorff dimension* (`arXiv:2509.12054v1`), together with the boundary
discontinuity counterexample `not_exists_walshPoly_eq_truncRieszKernel` at `0`.

All declarations live strictly in `namespace Papers.«arxiv-2509.12054»`.
-/

public section

namespace Papers.arxiv_2509_12054

open Asymptotics CantorDyadicGroup Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Walsh–Fourier Coefficients of `truncRieszKernel` and `rieszKernel` (`\label{lemma}`) -/

/-- The unpunctured truncated kernel `walshPolyKernel s n` is constant on level-`n` dyadic
cosets. -/
theorem isCosetConst_walshPolyKernel (s : ℝ) (n : ℕ) : IsCosetConst n (walshPolyKernel s n) :=
  isCosetConst_iff.mpr fun _ _ hy ↦ walshPolyKernel_eq_of_mem_dyadicCoset hy s

/-- Because `truncRieszKernel s n` and `walshPolyKernel s n` agree `haar`-almost everywhere, their
Walsh–Fourier coefficients coincide at every frequency `k`. -/
theorem walshCoeff_truncRieszKernel_eq_walshCoeff_walshPolyKernel (s : ℝ) (n k : ℕ) :
    walshCoeff (truncRieszKernel s n) k = walshCoeff (walshPolyKernel s n) k :=
  walshCoeff_congr_ae (truncRieszKernel_ae_eq_walshPolyKernel s n) k

/-- Finite Walsh polynomial expansion of `walshPolyKernel s n` of degree `< 2 ^ n` with coefficients
`walshCoeff (truncRieszKernel s n) k`. -/
theorem walshPolyKernel_eq_sum_walshCoeff_truncRieszKernel (s : ℝ) (n : ℕ)
    (x : CantorDyadicGroup) :
    walshPolyKernel s n x =
      ∑ k ∈ Finset.range (2 ^ n), walshCoeff (truncRieszKernel s n) k * walsh k x := by
  rw [(isCosetConst_walshPolyKernel s n).eq_sum_walshCoeff_mul_walsh x]
  simp_rw [walshCoeff_truncRieszKernel_eq_walshCoeff_walshPolyKernel]

/-- On `CantorDyadicGroup \ {0}`, `truncRieszKernel s n` equals its finite Walsh–Fourier expansion
of order `2 ^ n`. -/
theorem truncRieszKernel_eq_sum_walshCoeff_mul_walsh_of_ne_zero (s : ℝ) (n : ℕ)
    {x : CantorDyadicGroup} (hx : x ≠ 0) :
    truncRieszKernel s n x =
      ∑ k ∈ Finset.range (2 ^ n), walshCoeff (truncRieszKernel s n) k * walsh k x := by
  rw [← walshPolyKernel_eq_truncRieszKernel_of_ne_zero s n hx,
    walshPolyKernel_eq_sum_walshCoeff_truncRieszKernel]

/-- Under any atomless measure `μ`, `truncRieszKernel s n` agrees `μ`-almost everywhere with its
finite Walsh–Fourier expansion of order `2 ^ n`. -/
theorem truncRieszKernel_ae_eq_sum_walshCoeff_mul_walsh (s : ℝ) (n : ℕ)
    {μ : Measure CantorDyadicGroup} [NullSingletonClass μ] :
    truncRieszKernel s n =ᵐ[μ]
      fun x ↦ ∑ k ∈ Finset.range (2 ^ n), walshCoeff (truncRieszKernel s n) k * walsh k x :=
  (truncRieszKernel_ae_eq_walshPolyKernel s n).trans
    (Eventually.of_forall (walshPolyKernel_eq_sum_walshCoeff_truncRieszKernel s n))

/-- No finite Walsh polynomial agrees with `truncRieszKernel s n` everywhere on
`CantorDyadicGroup`, since every finite Walsh polynomial is continuous whereas
`truncRieszKernel s n` takes value `2 ^ (n * s) > 0` on `dyadicSubgroup n \ {0}` and `0` at `0`. -/
theorem not_exists_walshPoly_eq_truncRieszKernel (s : ℝ) (n : ℕ) :
    ¬ ∃ (N : ℕ) (c : ℕ → ℝ),
      ∀ x : CantorDyadicGroup,
        truncRieszKernel s n x = ∑ k ∈ Finset.range N, c k * walsh k x := by
  rintro ⟨N, c, h⟩
  have hcont : Continuous (truncRieszKernel s n) := by
    rw [funext h]
    fun_prop
  let u : ℕ → CantorDyadicGroup := fun m ↦ ofSeq (fun i ↦ if i = m then 1 else 0)
  have hu_ne : ∀ m : ℕ, u m ≠ 0 := fun m h0 ↦ by
    have h1 := congrArg (fun x : CantorDyadicGroup ↦ x m) h0
    simp [u] at h1
  have hu_mem : ∀ m : ℕ, n ≤ m → u m ∈ dyadicSubgroup n := fun m hm ↦
    mem_dyadicSubgroup_iff.mpr fun i hi ↦ by
      have him : i ≠ m := by omega
      simp [u, him]
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨M, fun m hm ↦ ?_⟩
    have hle : dist (u m) 0 ≤ (2 : ℝ)⁻¹ ^ m :=
      pontryagin_dist_le_of_mem_dyadicCoset (by
        rw [mem_dyadicCoset_iff]
        intro i hi
        have him : i ≠ m := by omega
        simp [u, him])
    exact hle.trans_lt ((pow_le_pow_of_le_one (by positivity) (by norm_num) hm).trans_lt hM)
  have hval : Tendsto (fun m ↦ truncRieszKernel s n (u (m + n))) atTop
      (𝓝 ((2 : ℝ) ^ ((n : ℝ) * s))) := by
    have hconst : (fun m ↦ truncRieszKernel s n (u (m + n))) = fun _ ↦ (2 : ℝ) ^ ((n : ℝ) * s) :=
      funext fun m ↦ truncRieszKernel_of_mem_dyadicSubgroup_of_ne_zero s
        (hu_mem (m + n) (Nat.le_add_left n m)) (hu_ne (m + n))
    rw [hconst]
    exact tendsto_const_nhds
  have hlim0 : Tendsto (fun m ↦ truncRieszKernel s n (u (m + n))) atTop (𝓝 0) := by
    rw [← truncRieszKernel_zero s n]
    exact hcont.continuousAt.tendsto.comp (hu_tendsto.comp (tendsto_add_atTop_nat n))
  exact absurd (tendsto_nhds_unique hval hlim0) (by positivity)

/-- The sum of the first `2 ^ n` Walsh–Fourier coefficients of `truncRieszKernel s n` equals
`2 ^ (n * s)`. -/
theorem sum_walshCoeff_truncRieszKernel (s : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), walshCoeff (truncRieszKernel s n) k =
      (2 : ℝ) ^ ((n : ℝ) * s) := by
  simpa [walshPolyKernel_zero, walsh_apply_zero] using
    (walshPolyKernel_eq_sum_walshCoeff_truncRieszKernel s n 0).symm

/-- High-frequency vanishing: `walshCoeff (truncRieszKernel s n) k = 0` for all `k ≥ 2 ^ n`. -/
theorem walshCoeff_truncRieszKernel_eq_zero (s : ℝ) {n k : ℕ} (hk : 2 ^ n ≤ k) :
    walshCoeff (truncRieszKernel s n) k = 0 := by
  rw [walshCoeff_truncRieszKernel_eq_walshCoeff_walshPolyKernel]
  exact (isCosetConst_walshPolyKernel s n).walshCoeff_eq_zero hk

private theorem walshCoeff_truncRieszKernel_eq_ite_add_sum (s : ℝ) (n k : ℕ) :
    walshCoeff (truncRieszKernel s n) k = (if k = 0 then 1 else 0) +
      ∑ j ∈ Finset.Icc 1 n,
        ((2 : ℝ) ^ ((j : ℝ) * s) - (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) * s)) *
          (if k < 2 ^ j then (2 : ℝ)⁻¹ ^ j else 0) := by
  rw [walshCoeff_truncRieszKernel_eq_walshCoeff_walshPolyKernel]
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : walshPolyKernel s 0 = fun _ ↦ (1 : ℝ) := funext fun x ↦ by
      simpa using walshPolyKernel_of_mem_dyadicSubgroup s
        (by simp : x ∈ dyadicSubgroup 0)
    simp [h0]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [funext (walshPolyKernel_eq_one_add_sum s hn),
      walshCoeff_add (integrable_const 1)
        (IsCosetConst.finset_sum _ fun j hj ↦ (isCosetConst_const n _).mul
          (isCosetConst_indicator_dyadicSubgroup (Finset.mem_Icc.mp hj).2)).integrable,
      walshCoeff_const,
      walshCoeff_finset_sum _ fun j _ ↦
        (isCosetConst_indicator_dyadicSubgroup le_rfl).integrable.const_mul _]
    simp_rw [walshCoeff_const_mul, walshCoeff_indicator_dyadicSubgroup]

private theorem walshCoeff_truncRieszKernel_succ (s : ℝ) (n k : ℕ) :
    walshCoeff (truncRieszKernel s (n + 1)) k = walshCoeff (truncRieszKernel s n) k +
      ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * s) - (2 : ℝ) ^ ((n : ℝ) * s)) *
        (if k < 2 ^ (n + 1) then (2 : ℝ)⁻¹ ^ (n + 1) else 0) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [walshCoeff_truncRieszKernel_eq_ite_add_sum s (n + 1) k,
    walshCoeff_truncRieszKernel_eq_ite_add_sum s n k, hIcc,
    Finset.sum_insert (by simp), Nat.add_sub_cancel]
  ring

private theorem rpow_diff_mul_two_inv_pow (s : ℝ) {j : ℕ} (hj1 : 1 ≤ j) :
    ((2 : ℝ) ^ ((j : ℝ) * s) - (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) * s)) * (2 : ℝ)⁻¹ ^ j =
      (1 - (2 : ℝ) ^ (-s)) * (2 : ℝ) ^ ((j : ℝ) * (s - 1)) := by
  rw [Nat.cast_sub hj1, Nat.cast_one]
  have hpow1 : (2 : ℝ) ^ (((j : ℝ) - 1) * s) = (2 : ℝ) ^ ((j : ℝ) * s) * (2 : ℝ) ^ (-s) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have hpow2 : (2 : ℝ)⁻¹ ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two]
  have hpow3 : (2 : ℝ) ^ ((j : ℝ) * s) * (2 : ℝ) ^ (-(j : ℝ)) =
      (2 : ℝ) ^ ((j : ℝ) * (s - 1)) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [hpow1, hpow2]
  calc
    ((2 : ℝ) ^ ((j : ℝ) * s) - (2 : ℝ) ^ ((j : ℝ) * s) * (2 : ℝ) ^ (-s)) *
        (2 : ℝ) ^ (-(j : ℝ)) =
        (1 - (2 : ℝ) ^ (-s)) * ((2 : ℝ) ^ ((j : ℝ) * s) * (2 : ℝ) ^ (-(j : ℝ))) := by ring
    _ = (1 - (2 : ℝ) ^ (-s)) * (2 : ℝ) ^ ((j : ℝ) * (s - 1)) := by rw [hpow3]

/-- Exact closed-form formula for the zero-th Walsh–Fourier coefficient of
`truncRieszKernel s n`. -/
theorem walshCoeff_truncRieszKernel_zero (s : ℝ) (n : ℕ) :
    walshCoeff (truncRieszKernel s n) 0 = 1 +
      ∑ j ∈ Finset.Icc 1 n,
        ((2 : ℝ) ^ ((j : ℝ) * s) - (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) * s)) * (2 : ℝ)⁻¹ ^ j := by
  rw [walshCoeff_truncRieszKernel_eq_ite_add_sum]
  simp only [↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : 0 < 2 ^ j := by positivity
  simp [hj]

/-- Exact closed-form formula for `walshCoeff (truncRieszKernel s n) k` on the top dyadic block
`2 ^ (n - 1) ≤ k < 2 ^ n` (`1 ≤ n`). -/
theorem walshCoeff_truncRieszKernel_top_block (s : ℝ) {n k : ℕ} (hn : 1 ≤ n)
    (hk_lo : 2 ^ (n - 1) ≤ k) (hk_hi : k < 2 ^ n) :
    walshCoeff (truncRieszKernel s n) k =
      (2 : ℝ) ^ ((n : ℝ) * (s - 1)) * (1 - (2 : ℝ) ^ (-s)) := by
  have hk0 : k ≠ 0 := by
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  rw [walshCoeff_truncRieszKernel_eq_ite_add_sum, ite_eq_right hk0, zero_add,
    Finset.sum_eq_single n]
  · rw [ite_eq_left hk_hi, rpow_diff_mul_two_inv_pow s hn, mul_comm]
  · intro j hjn hne
    have hj_le : j ≤ n - 1 := by
      have := (Finset.mem_Icc.mp hjn).2
      omega
    have hge : 2 ^ j ≤ k := (Nat.pow_le_pow_right (by decide) hj_le).trans hk_lo
    rw [ite_eq_right (not_lt.mpr hge), mul_zero]
  · intro hnot
    exact absurd (Finset.right_mem_Icc.mpr hn) hnot

/-- Exact closed-form formula for `walshCoeff (truncRieszKernel s n) k` on the `m`-th dyadic block
`2 ^ (m - 1) ≤ k < 2 ^ m` with `1 ≤ m ≤ n`. -/
theorem walshCoeff_truncRieszKernel_of_mem_block (s : ℝ) {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hk_lo : 2 ^ (m - 1) ≤ k) (hk_hi : k < 2 ^ m) :
    walshCoeff (truncRieszKernel s n) k =
      (1 - (2 : ℝ) ^ (-s)) * ∑ j ∈ Finset.Icc m n, (2 : ℝ) ^ ((j : ℝ) * (s - 1)) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton,
      walshCoeff_truncRieszKernel_top_block s hm hk_lo hk_hi, mul_comm]
  | succ q hmq ih =>
    have hkj : k < 2 ^ (q + 1) :=
      hk_hi.trans_le (Nat.pow_le_pow_right (by decide) (hmq.trans (Nat.le_succ q)))
    have hIcc : Finset.Icc m (q + 1) = insert (q + 1) (Finset.Icc m q) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep := rpow_diff_mul_two_inv_pow s (Nat.le_add_left 1 q)
    simp only [Nat.add_sub_cancel] at hstep
    rw [walshCoeff_truncRieszKernel_succ, ite_eq_left hkj, hstep, ih, hIcc,
      Finset.sum_insert (by simp)]
    ring

/-- For `0 ≤ s`, all Walsh–Fourier coefficients of `truncRieszKernel s n` are nonnegative. -/
theorem walshCoeff_truncRieszKernel_nonneg {s : ℝ} (hs0 : 0 ≤ s) (n k : ℕ) :
    0 ≤ walshCoeff (truncRieszKernel s n) k := by
  rw [walshCoeff_truncRieszKernel_eq_ite_add_sum]
  refine add_nonneg (by split_ifs <;> positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  refine mul_nonneg (sub_nonneg.mpr ?_) (by split_ifs <;> positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le j 1)) hs0)

/-- For `0 < s` and `1 ≤ k < 2 ^ n`, `walshCoeff (truncRieszKernel s n) k` is strictly positive. -/
theorem walshCoeff_truncRieszKernel_pos {s : ℝ} (hs0 : 0 < s) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < 2 ^ n) :
    0 < walshCoeff (truncRieszKernel s n) k := by
  have hk0 : k ≠ 0 := by omega
  let m := Nat.log 2 k + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hk_lo : 2 ^ (m - 1) ≤ k := Nat.pow_log_le_self 2 hk0
  have hk_hi : k < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) k
  have hmn : m ≤ n := Nat.succ_le_of_lt
    ((Nat.pow_lt_pow_iff_right (by decide)).mp (hk_lo.trans_lt hkn))
  rw [walshCoeff_truncRieszKernel_of_mem_block s hm hmn hk_lo hk_hi]
  have hfac : 0 < 1 - (2 : ℝ) ^ (-s) := by
    have hlt : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hs0)
    rw [Real.rpow_zero] at hlt
    linarith
  exact mul_pos hfac
    (Finset.sum_pos (fun j _ ↦ by positivity) ⟨m, Finset.left_mem_Icc.mpr hmn⟩)

/-- For `0 < s` and `k < 2 ^ n`, `walshCoeff (truncRieszKernel s n) k` is strictly positive
(including at frequency `k = 0`). -/
theorem walshCoeff_truncRieszKernel_pos_of_lt_two_pow {s : ℝ} (hs0 : 0 < s) {n k : ℕ}
    (hkn : k < 2 ^ n) :
    0 < walshCoeff (truncRieszKernel s n) k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [walshCoeff_truncRieszKernel_zero]
    have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 n,
        ((2 : ℝ) ^ ((j : ℝ) * s) - (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) * s)) * (2 : ℝ)⁻¹ ^ j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le j 1)) hs0.le)))
        (by positivity)
    linarith
  · exact walshCoeff_truncRieszKernel_pos hs0 (Nat.pos_of_ne_zero hk0) hkn

/-- For `0 ≤ s` and fixed `k`, `n ↦ walshCoeff (truncRieszKernel s n) k` is monotone. -/
theorem monotone_walshCoeff_truncRieszKernel {s : ℝ} (hs0 : 0 ≤ s) (k : ℕ) :
    Monotone (fun n ↦ walshCoeff (truncRieszKernel s n) k) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [walshCoeff_truncRieszKernel_succ]
  refine le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ?_) (by split_ifs <;> positivity))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hs0)

/-- Strict step monotonicity: for `0 < s` and `k < 2 ^ (n + 1)`,
`walshCoeff (truncRieszKernel s n) k < walshCoeff (truncRieszKernel s (n + 1)) k`. -/
theorem walshCoeff_truncRieszKernel_lt_succ {s : ℝ} (hs0 : 0 < s) {n k : ℕ}
    (hk : k < 2 ^ (n + 1)) :
    walshCoeff (truncRieszKernel s n) k < walshCoeff (truncRieszKernel s (n + 1)) k := by
  rw [walshCoeff_truncRieszKernel_succ, ite_eq_left hk]
  refine lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ?_) (by positivity))
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hs0)

/-- Dominated convergence of Walsh–Fourier coefficients: for `0 < s < 1` and each `k : ℕ`,
`walshCoeff (truncRieszKernel s n) k` converges to `walshCoeff (rieszKernel s) k` as `n → ∞`. -/
theorem tendsto_walshCoeff_truncRieszKernel {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    Tendsto (fun n ↦ walshCoeff (truncRieszKernel s n) k) atTop
      (𝓝 (walshCoeff (rieszKernel s) k)) := by
  simp_rw [walshCoeff_def]
  refine tendsto_integral_of_dominated_convergence (rieszKernel s)
    (fun n ↦ ((measurable_truncRieszKernel s n).mul (measurable_walsh k)).aestronglyMeasurable)
    (integrable_rieszKernel_haar hs0 hs1)
    (fun n ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ (tendsto_truncRieszKernel s x).mul_const (walsh k x))
  rw [norm_mul, norm_walsh, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (truncRieszKernel_nonneg s n x)]
  exact truncRieszKernel_le_rieszKernel hs0.le n x

/-- At the critical exponent `s = 1`, `walshCoeff (truncRieszKernel 1 n) k` diverges to `+∞` as
`n → ∞` for every frequency `k : ℕ`. -/
theorem tendsto_walshCoeff_truncRieszKernel_one_atTop (k : ℕ) :
    Tendsto (fun n ↦ walshCoeff (truncRieszKernel 1 n) k) atTop atTop := by
  have hadd : ∀ m : ℕ, walshCoeff (truncRieszKernel 1 (k + m)) k =
      walshCoeff (truncRieszKernel 1 k) k + (m : ℝ) * (2 : ℝ)⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ d ih =>
      have hk_lt : k < 2 ^ (k + d + 1) :=
        k.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hterm : ((2 : ℝ) ^ (((k + d + 1 : ℕ) : ℝ) * (1 : ℝ)) -
          (2 : ℝ) ^ (((k + d : ℕ) : ℝ) * (1 : ℝ))) * (2 : ℝ)⁻¹ ^ (k + d + 1) = (2 : ℝ)⁻¹ := by
        simp only [mul_one, Real.rpow_natCast]
        rw [pow_succ (2 : ℝ) (k + d), pow_succ (2 : ℝ)⁻¹ (k + d)]
        have hcancel : (2 : ℝ) ^ (k + d) * (2 : ℝ)⁻¹ ^ (k + d) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        calc
          ((2 : ℝ) ^ (k + d) * 2 - (2 : ℝ) ^ (k + d)) * ((2 : ℝ)⁻¹ ^ (k + d) * 2⁻¹) =
              ((2 : ℝ) ^ (k + d) * (2 : ℝ)⁻¹ ^ (k + d)) * (2⁻¹ : ℝ) := by ring
          _ = (2 : ℝ)⁻¹ := by rw [hcancel, one_mul]
      rw [show k + (d + 1) = (k + d) + 1 by omega, walshCoeff_truncRieszKernel_succ,
        ite_eq_left hk_lt, hterm, ih]
      push_cast
      ring
  have hlin : Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) * (2 : ℝ)⁻¹) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat k)).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨k, fun n hkn ↦ ?_⟩) hlin
  have h0 : 0 ≤ walshCoeff (truncRieszKernel 1 k) k :=
    walshCoeff_truncRieszKernel_nonneg zero_le_one k k
  have heq := hadd (n - k)
  rw [Nat.add_sub_of_le hkn] at heq
  linarith

/-- Closed-form zero-th Walsh–Fourier coefficient `walshCoeff (rieszKernel s) 0 = (2 - 2 ^ s)⁻¹`
for `0 < s < 1`. -/
theorem walshCoeff_rieszKernel_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    walshCoeff (rieszKernel s) 0 = (2 - (2 : ℝ) ^ s)⁻¹ := by
  simp [walshCoeff_def, integral_rieszKernel_haar hs0 hs1]

private theorem sum_Icc_add_pow (r : ℝ) (m d : ℕ) :
    ∑ j ∈ Finset.Icc m (m + d), r ^ j = r ^ m * ∑ i ∈ Finset.range (d + 1), r ^ i := by
  induction d with
  | zero => simp
  | succ q ih =>
    have hIcc : Finset.Icc m (m + (q + 1)) = insert (m + q + 1) (Finset.Icc m (m + q)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ (f := fun i ↦ r ^ i) (q + 1)]
    ring

/-- Closed-form Walsh–Fourier coefficient of `rieszKernel s` (`0 < s < 1`) on the `m`-th dyadic
block `2 ^ (m - 1) ≤ k < 2 ^ m` (`1 ≤ m`). -/
theorem walshCoeff_rieszKernel_of_mem_block {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {m k : ℕ}
    (hm : 1 ≤ m) (hk_lo : 2 ^ (m - 1) ≤ k) (hk_hi : k < 2 ^ m) :
    walshCoeff (rieszKernel s) k =
      ((2 : ℝ) ^ s - 1) / (2 - (2 : ℝ) ^ s) * (2 : ℝ) ^ (((m - 1 : ℕ) : ℝ) * (s - 1)) := by
  let r : ℝ := (2 : ℝ) ^ (s - 1)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hlt : (2 : ℝ) ^ (s - 1) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rwa [Real.rpow_zero] at hlt
  have htend1 : Tendsto (fun d : ℕ ↦ walshCoeff (truncRieszKernel s (d + m)) k) atTop
      (𝓝 (walshCoeff (rieszKernel s) k)) :=
    (tendsto_walshCoeff_truncRieszKernel hs0 hs1 k).comp (tendsto_add_atTop_nat m)
  have hrew : ∀ d : ℕ, walshCoeff (truncRieszKernel s (d + m)) k =
      (1 - (2 : ℝ) ^ (-s)) * (r ^ m * ∑ i ∈ Finset.range (d + 1), r ^ i) := fun d ↦ by
    rw [add_comm d m, walshCoeff_truncRieszKernel_of_mem_block s hm (Nat.le_add_right m d)
      hk_lo hk_hi, ← sum_Icc_add_pow]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
  have htend2 : Tendsto (fun d : ℕ ↦ walshCoeff (truncRieszKernel s (d + m)) k) atTop
      (𝓝 ((1 - (2 : ℝ) ^ (-s)) * (r ^ m * (1 - r)⁻¹))) := by
    simp_rw [hrew]
    exact (((hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).const_mul (r ^ m)).const_mul (1 - (2 : ℝ) ^ (-s))
  rw [tendsto_nhds_unique htend1 htend2]
  have hm_split : r ^ m = (2 : ℝ) ^ (((m - 1 : ℕ) : ℝ) * (s - 1)) * r := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    congr 1
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
  have hr_eq : r = (2 : ℝ) ^ s / 2 := by
    dsimp [r]
    rw [Real.rpow_sub two_pos, Real.rpow_one]
  have hneg : (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s)⁻¹ := Real.rpow_neg zero_le_two s
  have h2s_pos : (2 : ℝ) ^ s ≠ 0 := by positivity
  have h2_sub_ne : 2 - (2 : ℝ) ^ s ≠ 0 := by
    have hlt : (2 : ℝ) ^ s < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs1
    rw [Real.rpow_one] at hlt
    linarith
  rw [hm_split, hr_eq, hneg]
  field_simp [h2s_pos, h2_sub_ne]

private theorem block_const_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < ((2 : ℝ) ^ s - 1) / (2 - (2 : ℝ) ^ s) := by
  have h2s_gt : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs0
  have h2s_lt : (2 : ℝ) ^ s < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hs1
  exact div_pos (by linarith) (by linarith)

private theorem walshCoeff_rieszKernel_eq_log {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    walshCoeff (rieszKernel s) k =
      ((2 : ℝ) ^ s - 1) / (2 - (2 : ℝ) ^ s) *
        (2 : ℝ) ^ ((Nat.log 2 k : ℝ) * (s - 1)) := by
  simpa using walshCoeff_rieszKernel_of_mem_block hs0 hs1
    (Nat.le_add_left 1 (Nat.log 2 k))
    (Nat.pow_log_le_self 2 (by omega : k ≠ 0))
    (Nat.lt_pow_succ_log_self (by decide) k)

/-- For `0 < s < 1`, every Walsh–Fourier coefficient of `rieszKernel s` is strictly positive. -/
theorem walshCoeff_rieszKernel_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    0 < walshCoeff (rieszKernel s) k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have h2s_lt : (2 : ℝ) ^ s < 2 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hs1
    rw [walshCoeff_rieszKernel_zero hs0 hs1]
    exact inv_pos.mpr (by linarith)
  · rw [walshCoeff_rieszKernel_eq_log hs0 hs1 (Nat.pos_of_ne_zero hk0)]
    exact mul_pos (block_const_pos hs0 hs1) (by positivity)

/-- For `0 < s < 1`, `walshCoeff (truncRieszKernel s n) k` is bounded above by
`walshCoeff (rieszKernel s) k` for all `n, k : ℕ`. -/
theorem walshCoeff_truncRieszKernel_le_rieszKernel {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (n k : ℕ) :
    walshCoeff (truncRieszKernel s n) k ≤ walshCoeff (rieszKernel s) k :=
  ge_of_tendsto (tendsto_walshCoeff_truncRieszKernel hs0 hs1 k)
    (eventually_atTop.mpr ⟨n, fun _ hnm ↦ monotone_walshCoeff_truncRieszKernel hs0.le k hnm⟩)

/-! ### 2. Asymptotics `O(k ^ (s - 1))` and Weighted Series Criterion (Remark 1) -/

/-- Explicit lower bound `((2 ^ s - 1) / (2 - 2 ^ s)) * k ^ (s - 1) ≤ walshCoeff (rieszKernel s) k`
for `0 < s < 1` and `1 ≤ k`. -/
theorem rpow_le_walshCoeff_rieszKernel {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    ((2 : ℝ) ^ s - 1) / (2 - (2 : ℝ) ^ s) * (k : ℝ) ^ (s - 1) ≤
      walshCoeff (rieszKernel s) k := by
  rw [walshCoeff_rieszKernel_eq_log hs0 hs1 hk]
  refine mul_le_mul_of_nonneg_left ?_ (block_const_pos hs0 hs1).le
  have hpow : (((2 ^ Nat.log 2 k : ℕ) : ℝ)) ^ (s - 1) =
      (2 : ℝ) ^ ((Nat.log 2 k : ℝ) * (s - 1)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  rw [← hpow]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))) (by linarith)

/-- Explicit upper bound
`walshCoeff (rieszKernel s) k ≤ 2 ^ (1 - s) * ((2 ^ s - 1) / (2 - 2 ^ s)) * k ^ (s - 1)` for
`0 < s < 1` and `1 ≤ k`. -/
theorem walshCoeff_rieszKernel_le_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    walshCoeff (rieszKernel s) k ≤
      (2 : ℝ) ^ (1 - s) * (((2 : ℝ) ^ s - 1) / (2 - (2 : ℝ) ^ s)) * (k : ℝ) ^ (s - 1) := by
  let m := Nat.log 2 k + 1
  have hk_hi : k < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) k
  rw [walshCoeff_rieszKernel_eq_log hs0 hs1 hk]
  have hsplit : (2 : ℝ) ^ ((Nat.log 2 k : ℝ) * (s - 1)) =
      (2 : ℝ) ^ (1 - s) * (2 : ℝ) ^ ((m : ℝ) * (s - 1)) := by
    dsimp [m]
    rw [← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  have hle : (2 : ℝ) ^ ((m : ℝ) * (s - 1)) ≤ (k : ℝ) ^ (s - 1) := by
    have hpow : (((2 ^ m : ℕ) : ℝ)) ^ (s - 1) = (2 : ℝ) ^ ((m : ℝ) * (s - 1)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hk_hi.le) (by linarith)
  rw [hsplit]
  calc
    ((2 : ℝ) ^ s - 1) / (2 - (2 : ℝ) ^ s) *
        ((2 : ℝ) ^ (1 - s) * (2 : ℝ) ^ ((m : ℝ) * (s - 1))) =
        (2 : ℝ) ^ (1 - s) * (((2 : ℝ) ^ s - 1) / (2 - (2 : ℝ) ^ s)) *
          (2 : ℝ) ^ ((m : ℝ) * (s - 1)) := by ring
    _ ≤ (2 : ℝ) ^ (1 - s) * (((2 : ℝ) ^ s - 1) / (2 - (2 : ℝ) ^ s)) * (k : ℝ) ^ (s - 1) :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (by positivity) (block_const_pos hs0 hs1).le)

/-- Asymptotic decay `walshCoeff (rieszKernel s) =O[atTop] fun k ↦ (k : ℝ) ^ (s - 1)` for
`0 < s < 1`. -/
theorem isBigO_walshCoeff_rieszKernel {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    walshCoeff (rieszKernel s) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (s - 1) := by
  refine IsBigO.of_bound
    ((2 : ℝ) ^ (1 - s) * (((2 : ℝ) ^ s - 1) / (2 - (2 : ℝ) ^ s)))
    (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (walshCoeff_rieszKernel_pos hs0 hs1 k).le,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
  exact walshCoeff_rieszKernel_le_rpow hs0 hs1 hk

/-- For `0 < s < 1` and any Borel measure `μ` on `CantorDyadicGroup`, summability of
`walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2` is equivalent to summability of the
positive-frequency weighted series `((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff μ (k +
  1) ^ 2`. -/
theorem summable_walshCoeff_rieszKernel_iff_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (μ : Measure CantorDyadicGroup) :
    Summable (fun k : ℕ ↦ walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2) ↔
      Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff μ (k + 1) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  let c₁ : ℝ := ((2 : ℝ) ^ s - 1) / (2 - (2 : ℝ) ^ s)
  have hc₁ : 0 < c₁ := block_const_pos hs0 hs1
  constructor
  · intro hsum
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
      (fun k ↦ ?_) (hsum.mul_left c₁⁻¹)
    have hlow := mul_le_mul_of_nonneg_right
      (rpow_le_walshCoeff_rieszKernel hs0 hs1 (Nat.le_add_left 1 k))
      (sq_nonneg (measureWalshCoeff μ (k + 1)))
    calc
      ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff μ (k + 1) ^ 2 =
          c₁⁻¹ * (c₁ * ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff μ (k + 1) ^ 2) := by
        rw [mul_assoc c₁, inv_mul_cancel_left₀ hc₁.ne']
      _ ≤ c₁⁻¹ * (walshCoeff (rieszKernel s) (k + 1) * measureWalshCoeff μ (k + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc₁.le)
  · intro hsum
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (walshCoeff_rieszKernel_pos hs0 hs1 _).le (sq_nonneg _))
      (fun k ↦ ?_) (hsum.mul_left ((2 : ℝ) ^ (1 - s) * c₁))
    simpa [c₁, mul_assoc] using mul_le_mul_of_nonneg_right
      (walshCoeff_rieszKernel_le_rpow hs0 hs1 (Nat.le_add_left 1 k))
      (sq_nonneg (measureWalshCoeff μ (k + 1)))

end Papers.arxiv_2509_12054
