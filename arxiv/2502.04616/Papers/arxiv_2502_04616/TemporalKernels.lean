module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy Dissipation Law and Maximum Bound Principle-Preserving Linear BDF2
   Schemes with Variable Steps for the Allen–Cahn Equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariableStepBDF.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Temporal Partition, Variable-Step BDF2 Kernels, and Positivity

This module formalizes the non-uniform temporal partition, variable-step BDF2 discrete
convolution kernels, backward difference operators, and the positive definiteness Lemma
(\ref{lem:BDF2_P1}) from Section 2.1 of `arXiv:2502.04616`.

## Main declarations

- `Papers.«arxiv-2502.04616».TemporalPartition`: non-uniform temporal stepsizes $\tau_k > 0$,
  grid times $t_n$, and adjacent step ratios $r_k = \tau_k / \tau_{k-1}$.
- `Papers.«arxiv-2502.04616».TemporalPartition.bdf2Kernel`,
  `Papers.«arxiv-2502.04616».nablaTau`,
  `Papers.«arxiv-2502.04616».bdf1Diff`,
  `Papers.«arxiv-2502.04616».bdf2Diff`,
  `Papers.«arxiv-2502.04616».bdf2Kernel_posDef` (\label{lem:BDF2_P1}).

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:186-222`: `TemporalPartition`, `TemporalPartition.bdf2Kernel`,
  `bdf1Diff`, `bdf2Diff`, `bdf2Kernel_posDef` (\label{lem:BDF2_P1},
  \eqref{Formula:BDF2}--\eqref{BDF:Pd}).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2502_04616

/-! ### 1. Non-Uniform Temporal Partition and Variable-Step BDF2 Kernels -/

/-- A non-uniform temporal partition $0 = t_0 < t_1 < \cdots$ with stepsizes
$\tau_k = t_k - t_{k-1} > 0$ for $k \ge 1$. Indexing matches the paper ($1 \le k$). -/
structure TemporalPartition where
  /-- Step size $\tau_k > 0$ at step $k \ge 1$. -/
  τ : ℕ → ℝ
  /-- Positivity of every temporal step size $\tau_k$ for $k \ge 1$. -/
  τ_pos : ∀ k, 1 ≤ k → 0 < τ k

namespace TemporalPartition

/-- Grid time $t_n = \sum_{k=1}^n \tau_k$ with $t_0 = 0$. -/
noncomputable def time (P : TemporalPartition) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, P.τ k

theorem time_def (P : TemporalPartition) (n : ℕ) :
    P.time n = ∑ k ∈ Finset.Icc 1 n, P.τ k := rfl

@[simp]
theorem time_zero (P : TemporalPartition) : P.time 0 = 0 := by
  simp [time_def]

theorem time_succ (P : TemporalPartition) (n : ℕ) :
    P.time (n + 1) = P.time n + P.τ (n + 1) := by
  rw [time_def, time_def, Finset.sum_Icc_succ_top (by omega)]

theorem time_nonneg (P : TemporalPartition) (n : ℕ) : 0 ≤ P.time n := by
  rw [time_def]
  exact Finset.sum_nonneg fun k hk ↦ (P.τ_pos k (Finset.mem_Icc.mp hk).1).le

/-- Adjacent temporal stepsize ratio $r_k = \tau_k / \tau_{k-1}$ for $k \ge 2$, and $r_1 = 0$. -/
noncomputable def ratio (P : TemporalPartition) (k : ℕ) : ℝ :=
  if 2 ≤ k then P.τ k / P.τ (k - 1) else 0

theorem ratio_def (P : TemporalPartition) (k : ℕ) :
    P.ratio k = if 2 ≤ k then P.τ k / P.τ (k - 1) else 0 := rfl

@[simp]
theorem ratio_one (P : TemporalPartition) : P.ratio 1 = 0 := by
  simp [ratio_def]

theorem ratio_eq_div (P : TemporalPartition) {k : ℕ} (hk : 2 ≤ k) :
    P.ratio k = P.τ k / P.τ (k - 1) := by
  simp [ratio_def, hk]

theorem ratio_pos (P : TemporalPartition) {k : ℕ} (hk : 2 ≤ k) : 0 < P.ratio k := by
  rw [P.ratio_eq_div hk]
  exact div_pos (P.τ_pos k (by omega)) (P.τ_pos (k - 1) (by omega))

theorem ratio_nonneg (P : TemporalPartition) (k : ℕ) : 0 ≤ P.ratio k := by
  rw [ratio_def]
  split_ifs with hk
  · exact (div_pos (P.τ_pos k (by omega)) (P.τ_pos (k - 1) (by omega))).le
  · exact le_rfl

/-- Discrete convolution kernel $b^{(n)}_j$ of the variable-step BDF2 formula
(\eqref{Def:DCK}): $b^{(1)}_0 = 1/\tau_1$, and for $n \ge 2$,
$b^{(n)}_0 = \frac{1 + 2 r_n}{\tau_n (1 + r_n)}$,
$b^{(n)}_1 = -\frac{r_n^2}{\tau_n (1 + r_n)}$, and $b^{(n)}_j = 0$ for $j \ge 2$. -/
noncomputable def bdf2Kernel (P : TemporalPartition) (n j : ℕ) : ℝ :=
  if n = 1 then
    if j = 0 then 1 / P.τ 1 else 0
  else if 2 ≤ n then
    if j = 0 then (1 + 2 * P.ratio n) / (P.τ n * (1 + P.ratio n))
    else if j = 1 then -(P.ratio n) ^ 2 / (P.τ n * (1 + P.ratio n))
    else 0
  else 0

theorem bdf2Kernel_def (P : TemporalPartition) (n j : ℕ) :
    P.bdf2Kernel n j =
      if n = 1 then if j = 0 then 1 / P.τ 1 else 0
      else if 2 ≤ n then
        if j = 0 then (1 + 2 * P.ratio n) / (P.τ n * (1 + P.ratio n))
        else if j = 1 then -(P.ratio n) ^ 2 / (P.τ n * (1 + P.ratio n))
        else 0
      else 0 := rfl

@[simp]
theorem bdf2Kernel_one_zero (P : TemporalPartition) : P.bdf2Kernel 1 0 = 1 / P.τ 1 := by
  simp [bdf2Kernel_def]

theorem bdf2Kernel_one_of_pos (P : TemporalPartition) {j : ℕ} (hj : 1 ≤ j) :
    P.bdf2Kernel 1 j = 0 := by
  have hj0 : j ≠ 0 := by omega
  simp [bdf2Kernel_def, hj0]

@[simp]
theorem bdf2Kernel_ge_two_zero (P : TemporalPartition) {n : ℕ} (hn : 2 ≤ n) :
    P.bdf2Kernel n 0 = (1 + 2 * P.ratio n) / (P.τ n * (1 + P.ratio n)) := by
  have hn1 : n ≠ 1 := by omega
  simp [bdf2Kernel_def, hn1, hn]

@[simp]
theorem bdf2Kernel_ge_two_one (P : TemporalPartition) {n : ℕ} (hn : 2 ≤ n) :
    P.bdf2Kernel n 1 = -(P.ratio n) ^ 2 / (P.τ n * (1 + P.ratio n)) := by
  have hn1 : n ≠ 1 := by omega
  simp [bdf2Kernel_def, hn1, hn]

theorem bdf2Kernel_ge_two_of_ge_two (P : TemporalPartition) {n j : ℕ}
    (hn : 2 ≤ n) (hj : 2 ≤ j) :
    P.bdf2Kernel n j = 0 := by
  have hn1 : n ≠ 1 := by omega
  have hj0 : j ≠ 0 := by omega
  have hj1 : j ≠ 1 := by omega
  simp [bdf2Kernel_def, hn1, hn, hj0, hj1]

theorem bdf2Kernel_zero_eq_vBDF2Coeff0 (P : TemporalPartition) {n : ℕ} (hn : 1 ≤ n) :
    P.bdf2Kernel n 0 = NumericalAnalysis.vBDF2Coeff0 (P.ratio n) / P.τ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [P.bdf2Kernel_one_zero, P.ratio_one, NumericalAnalysis.vBDF2Coeff0_zero, one_div]
  · rw [P.bdf2Kernel_ge_two_zero hn2, NumericalAnalysis.vBDF2Coeff0_def]
    have hτ : P.τ n ≠ 0 := (P.τ_pos n hn).ne'
    have hr : 1 + P.ratio n ≠ 0 := (add_pos zero_lt_one (P.ratio_pos hn2)).ne'
    field_simp [hτ, hr]

theorem bdf2Kernel_zero_pos (P : TemporalPartition) {n : ℕ} (hn : 1 ≤ n) :
    0 < P.bdf2Kernel n 0 := by
  rw [P.bdf2Kernel_zero_eq_vBDF2Coeff0 hn]
  exact div_pos (NumericalAnalysis.vBDF2Coeff0_pos (P.ratio_nonneg n)) (P.τ_pos n hn)

theorem one_div_τ_le_bdf2Kernel_zero (P : TemporalPartition) {n : ℕ} (hn : 1 ≤ n) :
    1 / P.τ n ≤ P.bdf2Kernel n 0 := by
  rw [P.bdf2Kernel_zero_eq_vBDF2Coeff0 hn]
  exact div_le_div_of_nonneg_right
    (NumericalAnalysis.one_le_vBDF2Coeff0 (P.ratio_nonneg n)) (P.τ_pos n hn).le

theorem inv_bdf2Kernel_zero_le_τ (P : TemporalPartition) {n : ℕ} (hn : 1 ≤ n) :
    (P.bdf2Kernel n 0)⁻¹ ≤ P.τ n := by
  have h1 : (P.τ n)⁻¹ ≤ P.bdf2Kernel n 0 := by
    simpa only [one_div] using P.one_div_τ_le_bdf2Kernel_zero hn
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (P.τ_pos n hn)) h1

theorem bdf2Kernel_ge_two_ratio (P : TemporalPartition) {n : ℕ} (hn : 2 ≤ n) :
    -(P.bdf2Kernel n 1) / P.bdf2Kernel n 0 = NumericalAnalysis.vBDF2RatioFactor (P.ratio n) := by
  rw [P.bdf2Kernel_ge_two_one hn, P.bdf2Kernel_ge_two_zero hn,
    NumericalAnalysis.vBDF2RatioFactor_def]
  have hτ : P.τ n ≠ 0 := (P.τ_pos n (by omega)).ne'
  have hr1 : 1 + P.ratio n ≠ 0 := (add_pos zero_lt_one (P.ratio_pos hn)).ne'
  have hr2 : 1 + 2 * P.ratio n ≠ 0 := by linarith [P.ratio_pos hn]
  field_simp [hτ, hr1, hr2]

end TemporalPartition

/-! ### 2. Backward Difference Operators $\nabla_\tau$, $\mathcal{D}_1$, and $\mathcal{D}_2$ -/

section DiscreteTimeDiff

/-- Backward temporal difference $\nabla_\tau w^k = w^k - w^{k-1}$. -/
def nablaTau {E : Type*} [AddCommGroup E] (w : ℕ → E) (k : ℕ) : E := w k - w (k - 1)

theorem nablaTau_def {E : Type*} [AddCommGroup E] (w : ℕ → E) (k : ℕ) :
    nablaTau w k = w k - w (k - 1) := rfl

@[simp]
theorem nablaTau_apply {E : Type*} [AddCommGroup E] (w : ℕ → E) (k : ℕ) :
    nablaTau w k = w k - w (k - 1) := rfl

section ModuleDiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-order backward Euler divided difference $\mathcal{D}_1 w^k = \nabla_\tau w^k / \tau_k$. -/
noncomputable def bdf1Diff (P : TemporalPartition) (w : ℕ → E) (k : ℕ) : E :=
  (1 / P.τ k) • nablaTau w k

theorem bdf1Diff_def (P : TemporalPartition) (w : ℕ → E) (k : ℕ) :
    bdf1Diff P w k = (1 / P.τ k) • nablaTau w k := rfl

@[simp]
theorem bdf1Diff_apply (P : TemporalPartition) (w : ℕ → E) (k : ℕ) :
    bdf1Diff P w k = (1 / P.τ k) • (w k - w (k - 1)) := rfl

/-- Unified discrete convolution form of the variable-step BDF2 time difference
$\mathcal{D}_2 w^n = \sum_{k=1}^n b^{(n)}_{n-k} \nabla_\tau w^k$ (\eqref{Formula:BDF2}). -/
noncomputable def bdf2Diff (P : TemporalPartition) (w : ℕ → E) (n : ℕ) : E :=
  ∑ k ∈ Finset.Icc 1 n, P.bdf2Kernel n (n - k) • nablaTau w k

theorem bdf2Diff_def (P : TemporalPartition) (w : ℕ → E) (n : ℕ) :
    bdf2Diff P w n = ∑ k ∈ Finset.Icc 1 n, P.bdf2Kernel n (n - k) • nablaTau w k := rfl

@[simp]
theorem bdf2Diff_one (P : TemporalPartition) (w : ℕ → E) :
    bdf2Diff P w 1 = bdf1Diff P w 1 := by
  rw [bdf2Diff_def, bdf1Diff_def, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    P.bdf2Kernel_one_zero]

theorem bdf2Diff_eq_two_step (P : TemporalPartition) (w : ℕ → E) {n : ℕ} (hn : 2 ≤ n) :
    bdf2Diff P w n =
      P.bdf2Kernel n 0 • nablaTau w n + P.bdf2Kernel n 1 • nablaTau w (n - 1) := by
  rw [bdf2Diff_def]
  have hIcc : Finset.Icc 1 n = insert n (insert (n - 1) (Finset.Icc 1 (n - 2))) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  have hzero : ∑ k ∈ Finset.Icc 1 (n - 2), P.bdf2Kernel n (n - k) • nablaTau w k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ n - 2 := (Finset.mem_Icc.mp hk).2
    rw [P.bdf2Kernel_ge_two_of_ge_two hn (by omega), zero_smul]
  rw [Nat.sub_self, show n - (n - 1) = 1 by omega, hzero, add_zero]

theorem bdf2Diff_eq_vBDF2Diff (P : TemporalPartition) (w : ℕ → E) {n : ℕ} (hn : 2 ≤ n) :
    bdf2Diff P w n =
      NumericalAnalysis.vBDF2Diff (P.τ n) (P.ratio n) (w n) (w (n - 1)) (w (n - 2)) := by
  rw [bdf2Diff_eq_two_step P w hn, nablaTau_apply, nablaTau_apply,
    show n - 1 - 1 = n - 2 by omega, P.bdf2Kernel_ge_two_zero hn,
    P.bdf2Kernel_ge_two_one hn, NumericalAnalysis.vBDF2Diff_def,
    NumericalAnalysis.vBDF2Coeff0_def, NumericalAnalysis.vBDF2Coeff1_def,
    NumericalAnalysis.vBDF2Coeff2_def]
  have hr1 : 1 + P.ratio n ≠ 0 := (add_pos zero_lt_one (P.ratio_pos hn)).ne'
  have hτ : P.τ n ≠ 0 := (P.τ_pos n (by omega)).ne'
  have hc0 : (1 + 2 * P.ratio n) / (P.τ n * (1 + P.ratio n)) =
      (P.τ n)⁻¹ * ((1 + 2 * P.ratio n) / (1 + P.ratio n)) := by field_simp [hτ, hr1]
  have hc2 : -(P.ratio n ^ 2) / (P.τ n * (1 + P.ratio n)) =
      -((P.τ n)⁻¹ * (P.ratio n ^ 2 / (1 + P.ratio n))) := by field_simp [hτ, hr1]
  have hc1 : -((P.τ n)⁻¹ * ((1 + 2 * P.ratio n) / (1 + P.ratio n))) +
      -((P.τ n)⁻¹ * (P.ratio n ^ 2 / (1 + P.ratio n))) =
      (P.τ n)⁻¹ * -(1 + P.ratio n) := by
    field_simp [hτ, hr1]
    ring
  rw [hc0, hc2, smul_sub, smul_sub]
  have hmid :
      (-((P.τ n)⁻¹ * ((1 + 2 * P.ratio n) / (1 + P.ratio n)))) • w (n - 1) +
        (-((P.τ n)⁻¹ * (P.ratio n ^ 2 / (1 + P.ratio n)))) • w (n - 1) =
        ((P.τ n)⁻¹ * -(1 + P.ratio n)) • w (n - 1) := by
    rw [← add_smul, hc1]
  have hrhs :
      (P.τ n)⁻¹ • (((1 + 2 * P.ratio n) / (1 + P.ratio n)) • w n +
          -(1 + P.ratio n) • w (n - 1) + (P.ratio n ^ 2 / (1 + P.ratio n)) • w (n - 2)) =
        ((P.τ n)⁻¹ * ((1 + 2 * P.ratio n) / (1 + P.ratio n))) • w n +
          ((P.τ n)⁻¹ * -(1 + P.ratio n)) • w (n - 1) +
          ((P.τ n)⁻¹ * (P.ratio n ^ 2 / (1 + P.ratio n))) • w (n - 2) := by
    simp only [smul_add, smul_smul, neg_smul, smul_neg, mul_neg]
  rw [hrhs, ← hmid]
  simp only [neg_smul, sub_eq_add_neg, neg_neg]
  abel

end ModuleDiff

end DiscreteTimeDiff

/-! ### 3. Positive Definiteness of Variable-Step BDF2 Kernels (Lemma \ref{lem:BDF2_P1}) -/

section KernelPosDef

/-- Auxiliary functional $G[w^n] = \frac{r_{n+1}\sqrt{r_{\max}}}{2(1+r_{n+1})} \frac{w_n^2}{\tau_n}$
appearing in Lemma \ref{lem:BDF2_P1}. -/
noncomputable def bdf2EnergyAux (P : TemporalPartition) (rmax : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  (P.ratio (n + 1) * Real.sqrt rmax) / (2 * (1 + P.ratio (n + 1))) * (w n ^ 2 / P.τ n)

theorem bdf2EnergyAux_def (P : TemporalPartition) (rmax : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    bdf2EnergyAux P rmax w n =
      (P.ratio (n + 1) * Real.sqrt rmax) / (2 * (1 + P.ratio (n + 1))) * (w n ^ 2 / P.τ n) :=
  rfl

theorem bdf2EnergyAux_nonneg (P : TemporalPartition) {rmax : ℝ} (_hrmax : 0 ≤ rmax)
    (w : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ bdf2EnergyAux P rmax w n := by
  rw [bdf2EnergyAux_def]
  have hr : 0 ≤ P.ratio (n + 1) := P.ratio_nonneg (n + 1)
  have hτ : 0 < P.τ n := P.τ_pos n hn
  positivity

private lemma bdf2_poly_endpoint_max {s : ℝ} (hs0 : 0 ≤ s) (hs_sq : s ^ 2 ≤ 4.864) :
    0 ≤ 32 * (1 + 2 * s ^ 2 - s ^ 3) + (s ^ 2 - 4.864) * (1 + s ^ 2) := by
  by_cases hs15 : s ≤ 3 / 2
  · have hpoly1 : 0 ≤ 1 + 2 * s ^ 2 - s ^ 3 := by
      have h1 : s ^ 3 ≤ (3 / 2 : ℝ) * s ^ 2 :=
        calc s ^ 3 = s * s ^ 2 := by ring
          _ ≤ (3 / 2 : ℝ) * s ^ 2 := mul_le_mul_of_nonneg_right hs15 (sq_nonneg s)
      linarith [sq_nonneg s]
    have hs2 : s ^ 2 ≤ 9 / 4 := by nlinarith
    have hlow : -4.864 * (1 + 9 / 4) ≤ (s ^ 2 - 4.864) * (1 + s ^ 2) := by
      nlinarith [sq_nonneg s]
    linarith [show (0 : ℝ) ≤ 1 + 2 * s ^ 2 - s ^ 3 from hpoly1,
      show 32 * (1 + 2 * s ^ 2 - s ^ 3) ≥ 32 * (1 + 0) by nlinarith [sq_nonneg s]]
  · push Not at hs15
    have hs_le : s ≤ 2.2055 := by nlinarith
    let t : ℝ := 2.2055 - s
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht_le : t ≤ 0.7055 := by dsimp [t]; linarith
    have hs_eq : s = 2.2055 - t := by dsimp [t]; ring
    rw [hs_eq]
    have hcoeff :
        32 * (1 + 2 * (2.2055 - t) ^ 2 - (2.2055 - t) ^ 3) +
            ((2.2055 - t) ^ 2 - 4.864) * (1 + (2.2055 - t) ^ 2) =
          0.0141721150150625 + t * (158.7939687345 - 122.4066185 * t) +
            23.178 * t ^ 3 + t ^ 4 := by
      ring
    rw [hcoeff]
    have hlin : 0 ≤ 158.7939687345 - 122.4066185 * t := by linarith
    positivity

private lemma bdf2_poly_endpoint_zero {s : ℝ} (hs0 : 0 ≤ s) (hs_sq : s ^ 2 ≤ 4.864) :
    0 ≤ 16 * (2 * (1 + s ^ 2) - s ^ 3) - (4.864 - s ^ 2) * (1 + s ^ 2) := by
  by_cases hs15 : s ≤ 3 / 2
  · have hs3 : s ^ 3 ≤ (3 / 2 : ℝ) * s ^ 2 := by nlinarith [sq_nonneg s]
    have hs2 : s ^ 2 ≤ 9 / 4 := by nlinarith
    have hlow : (4.864 - s ^ 2) * (1 + s ^ 2) ≤ 4.864 * (1 + 9 / 4) := by
      nlinarith [sq_nonneg s]
    linarith [sq_nonneg s]
  · push Not at hs15
    have hs_le : s ≤ 2.2055 := by nlinarith
    have hs3 : s ^ 3 ≤ 2.2055 * s ^ 2 := by nlinarith [sq_nonneg s]
    have hlow : 4.864 - s ^ 2 ≤ 4.864 - 9 / 4 := by nlinarith
    have hhi : 1 + s ^ 2 ≤ 1 + 4.864 := by linarith
    have hprod : (4.864 - s ^ 2) * (1 + s ^ 2) ≤ (4.864 - 9 / 4) * (1 + 4.864) :=
      mul_le_mul hlow hhi (by positivity) (by nlinarith)
    nlinarith [sq_nonneg s]

private lemma bdf2_quad_margin_nonneg {s r δ : ℝ}
    (hs_pos : 0 < s) (hs_sq : s ^ 2 = 4.864 - δ) (hδ_pos : 0 < δ)
    (hr0 : 0 ≤ r) (hr_le : r ≤ s ^ 2) :
    0 ≤ (1 + 2 * r) / (1 + r) - r ^ 2 / (2 * s * (1 + r)) -
      s ^ 3 / (2 * (1 + s ^ 2)) - δ / 32 := by
  have hs_le_bound : s ^ 2 ≤ 4.864 := by linarith
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have h1r : 0 < 1 + r := by linarith
  have hden : 0 < 64 * s * (1 + s ^ 2) * (1 + r) := by positivity
  let Q : ℝ → ℝ := fun x ↦
    64 * s * (1 + s ^ 2) * (1 + 2 * x) - 32 * (1 + s ^ 2) * x ^ 2 -
      (32 * s ^ 4 + 2 * s * δ * (1 + s ^ 2)) * (1 + x)
  have hQ0 : 0 ≤ Q 0 := by
    dsimp [Q]
    have hδ_eq : δ = 4.864 - s ^ 2 := by linarith
    have hid :
        64 * s * (1 + s ^ 2) * (1 + 2 * 0) - 32 * (1 + s ^ 2) * 0 ^ 2 -
            (32 * s ^ 4 + 2 * s * δ * (1 + s ^ 2)) * (1 + 0) =
          2 * s * (16 * (2 * (1 + s ^ 2) - s ^ 3) - (4.864 - s ^ 2) * (1 + s ^ 2)) := by
      rw [hδ_eq]; ring
    rw [hid]
    exact mul_nonneg (by positivity) (bdf2_poly_endpoint_zero hs_pos.le hs_le_bound)
  have hQs2 : 0 ≤ Q (s ^ 2) := by
    dsimp [Q]
    have hδ_eq : δ = 4.864 - s ^ 2 := by linarith
    have hid :
        64 * s * (1 + s ^ 2) * (1 + 2 * s ^ 2) - 32 * (1 + s ^ 2) * (s ^ 2) ^ 2 -
            (32 * s ^ 4 + 2 * s * δ * (1 + s ^ 2)) * (1 + s ^ 2) =
          2 * s * (1 + s ^ 2) *
            (32 * (1 + 2 * s ^ 2 - s ^ 3) + (s ^ 2 - 4.864) * (1 + s ^ 2)) := by
      rw [hδ_eq]; ring
    rw [hid]
    exact mul_nonneg (by positivity) (bdf2_poly_endpoint_max hs_pos.le hs_le_bound)
  have hconv :
      s ^ 2 * Q r = (s ^ 2 - r) * Q 0 + r * Q (s ^ 2) +
        32 * (1 + s ^ 2) * s ^ 2 * r * (s ^ 2 - r) := by
    dsimp [Q]; ring
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  have hQr : 0 ≤ Q r := by
    have hsum : 0 ≤ (s ^ 2 - r) * Q 0 + r * Q (s ^ 2) +
        32 * (1 + s ^ 2) * s ^ 2 * r * (s ^ 2 - r) := by
      have hsr : 0 ≤ s ^ 2 - r := by linarith
      positivity
    rw [← hconv] at hsum
    exact nonneg_of_mul_nonneg_right hsum hs2_pos
  have hfrac :
      (1 + 2 * r) / (1 + r) - r ^ 2 / (2 * s * (1 + r)) -
          s ^ 3 / (2 * (1 + s ^ 2)) - δ / 32 =
        Q r / (64 * s * (1 + s ^ 2) * (1 + r)) := by
    dsimp [Q]
    field_simp [hs_pos.ne', h1s.ne', h1r.ne']
    ring
  rw [hfrac]
  exact div_nonneg hQr hden.le

/-- **Lemma \ref{lem:BDF2_P1} (\eqref{BDF:Pd})**: If $0 < \delta < 4.864$ and
$r_{\max} = 4.864 - \delta$ bounds the stepsize ratios $r_k \le r_{\max}$ for $2 \le k \le n + 1$,
then for any real sequence $w : \mathbb{N} \to \mathbb{R}$,
- for $n = 1$: $w_1 \sum_{k=1}^1 b^{(1)}_{1-k} w_k \ge G[w^1]$;
- for $n \ge 2$: $w_n \sum_{k=1}^n b^{(n)}_{n-k} w_k \ge G[w^n] - G[w^{n-1}] +
  \frac{\delta w_n^2}{32 \tau_n}$. -/
theorem bdf2Kernel_posDef (P : TemporalPartition) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 4.864)
    {n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ k, 2 ≤ k → k ≤ n + 1 → P.ratio k ≤ 4.864 - δ)
    (w : ℕ → ℝ) :
    let rmax := 4.864 - δ
    (n = 1 → bdf2EnergyAux P rmax w 1 ≤
      w 1 * ∑ k ∈ Finset.Icc 1 1, P.bdf2Kernel 1 (1 - k) * w k) ∧
    (2 ≤ n → bdf2EnergyAux P rmax w n - bdf2EnergyAux P rmax w (n - 1) +
      δ * w n ^ 2 / (32 * P.τ n) ≤
      w n * ∑ k ∈ Finset.Icc 1 n, P.bdf2Kernel n (n - k) * w k) := by
  intro rmax
  have hrmax_pos : 0 < rmax := by dsimp [rmax]; linarith
  let s : ℝ := Real.sqrt rmax
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrmax_pos
  have hs_sq : s ^ 2 = rmax := Real.sq_sqrt hrmax_pos.le
  constructor
  · rintro rfl
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, P.bdf2Kernel_one_zero,
      bdf2EnergyAux_def]
    change (P.ratio 2 * s) / (2 * (1 + P.ratio 2)) * (w 1 ^ 2 / P.τ 1) ≤
      w 1 * (1 / P.τ 1 * w 1)
    have hr2 : P.ratio 2 ≤ rmax := hr 2 (le_refl 2) (by omega)
    have hr2_pos : 0 < P.ratio 2 := P.ratio_pos (le_refl 2)
    have hτ1 : 0 < P.τ 1 := P.τ_pos 1 (le_refl 1)
    have hcoeff : (P.ratio 2 * s) / (2 * (1 + P.ratio 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hprod : P.ratio 2 * s ≤ 2 + 2 * P.ratio 2 := by
        by_cases hs2 : s ≤ 2
        · nlinarith
        · have hs_le : s ≤ 2.25 := by nlinarith [show rmax ≤ 4.864 by dsimp [rmax]; linarith]
          have hsq_le : P.ratio 2 ≤ s ^ 2 := by linarith
          nlinarith [sq_nonneg (s - 2)]
      linarith
    calc (P.ratio 2 * s) / (2 * (1 + P.ratio 2)) * (w 1 ^ 2 / P.τ 1)
        ≤ 1 * (w 1 ^ 2 / P.τ 1) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = w 1 * (1 / P.τ 1 * w 1) := by ring
  · intro hn2
    have hIcc : Finset.Icc 1 n = insert n (insert (n - 1) (Finset.Icc 1 (n - 2))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hsum :
        ∑ k ∈ Finset.Icc 1 n, P.bdf2Kernel n (n - k) * w k =
          P.bdf2Kernel n 0 * w n + P.bdf2Kernel n 1 * w (n - 1) := by
      rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
      have hzero : ∑ k ∈ Finset.Icc 1 (n - 2), P.bdf2Kernel n (n - k) * w k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_le : k ≤ n - 2 := (Finset.mem_Icc.mp hk).2
        rw [P.bdf2Kernel_ge_two_of_ge_two hn2 (by omega), zero_mul]
      rw [Nat.sub_self, show n - (n - 1) = 1 by omega, hzero, add_zero]
    rw [hsum, P.bdf2Kernel_ge_two_zero hn2, P.bdf2Kernel_ge_two_one hn2]
    have hτn : 0 < P.τ n := P.τ_pos n hn
    have hτprev : 0 < P.τ (n - 1) := P.τ_pos (n - 1) (by omega)
    have hrn_pos : 0 < P.ratio n := P.ratio_pos hn2
    have hrn_le : P.ratio n ≤ s ^ 2 := by
      rw [hs_sq]; exact hr n hn2 (by omega)
    have hrnext_pos : 0 < P.ratio (n + 1) := P.ratio_pos (by omega)
    have hrnext_le : P.ratio (n + 1) ≤ s ^ 2 := by
      rw [hs_sq]; exact hr (n + 1) (by omega) (le_refl (n + 1))
    have hratio_eq : (P.τ (n - 1))⁻¹ = P.ratio n / P.τ n := by
      rw [P.ratio_eq_div hn2]
      field_simp [hτn.ne', hτprev.ne']
    have hGprev :
        bdf2EnergyAux P rmax w (n - 1) =
          ((P.ratio n ^ 2 * s) / (2 * (1 + P.ratio n))) * (w (n - 1) ^ 2 / P.τ n) := by
      rw [bdf2EnergyAux_def, show n - 1 + 1 = n by omega]
      change (P.ratio n * s) / (2 * (1 + P.ratio n)) * (w (n - 1) ^ 2 / P.τ (n - 1)) = _
      rw [div_eq_mul_inv (w (n - 1) ^ 2), hratio_eq]
      ring
    have hGnext :
        bdf2EnergyAux P rmax w n ≤ (s ^ 3 / (2 * (1 + s ^ 2))) * (w n ^ 2 / P.τ n) := by
      rw [bdf2EnergyAux_def]
      change (P.ratio (n + 1) * s) / (2 * (1 + P.ratio (n + 1))) * (w n ^ 2 / P.τ n) ≤ _
      have hmono : P.ratio (n + 1) / (1 + P.ratio (n + 1)) ≤ s ^ 2 / (1 + s ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hrnext_le]
      have hmono' :
          (P.ratio (n + 1) * s) / (2 * (1 + P.ratio (n + 1))) ≤ s ^ 3 / (2 * (1 + s ^ 2)) := by
        calc (P.ratio (n + 1) * s) / (2 * (1 + P.ratio (n + 1)))
            = (P.ratio (n + 1) / (1 + P.ratio (n + 1))) * (s / 2) := by
              field_simp [(by positivity : 1 + P.ratio (n + 1) ≠ 0)]
          _ ≤ (s ^ 2 / (1 + s ^ 2)) * (s / 2) :=
              mul_le_mul_of_nonneg_right hmono (by positivity)
          _ = s ^ 3 / (2 * (1 + s ^ 2)) := by
              field_simp [(by positivity : 1 + s ^ 2 ≠ 0)]
      exact mul_le_mul_of_nonneg_right hmono' (by positivity)
    have hmargin := bdf2_quad_margin_nonneg hs_pos hs_sq hδ0 hrn_pos.le hrn_le
    let r := P.ratio n
    have hr1 : 0 < 1 + r := by linarith
    have hsquare :
        ((P.ratio n ^ 2 * s) / (2 * (1 + P.ratio n))) * w (n - 1) ^ 2 -
            (P.ratio n ^ 2 / (1 + P.ratio n)) * (w n * w (n - 1)) +
            (P.ratio n ^ 2 / (2 * s * (1 + P.ratio n))) * w n ^ 2 =
          (P.ratio n ^ 2 / (2 * s * (1 + P.ratio n))) *
            (s * w (n - 1) - w n) ^ 2 := by
      field_simp [hs_pos.ne', hr1.ne']
      ring
    have hsq_nn : 0 ≤ (P.ratio n ^ 2 / (2 * s * (1 + P.ratio n))) * (s * w (n - 1) - w n) ^ 2 := by
      positivity
    have hquad_pos :
        0 ≤ ((1 + 2 * r) / (1 + r) - r ^ 2 / (2 * s * (1 + r)) -
            s ^ 3 / (2 * (1 + s ^ 2)) - δ / 32) * w n ^ 2 +
          (P.ratio n ^ 2 / (2 * s * (1 + P.ratio n))) * (s * w (n - 1) - w n) ^ 2 :=
      add_nonneg (mul_nonneg hmargin (sq_nonneg _)) hsq_nn
    rw [← hsquare] at hquad_pos
    have hcomb :
        w n * ((1 + 2 * P.ratio n) / (P.τ n * (1 + P.ratio n)) * w n +
            (-(P.ratio n) ^ 2 / (P.τ n * (1 + P.ratio n))) * w (n - 1)) -
          ((s ^ 3 / (2 * (1 + s ^ 2))) * (w n ^ 2 / P.τ n) -
            ((P.ratio n ^ 2 * s) / (2 * (1 + P.ratio n))) * (w (n - 1) ^ 2 / P.τ n) +
            δ * w n ^ 2 / (32 * P.τ n)) =
          (((1 + 2 * r) / (1 + r) - r ^ 2 / (2 * s * (1 + r)) -
              s ^ 3 / (2 * (1 + s ^ 2)) - δ / 32) * w n ^ 2 +
            ((P.ratio n ^ 2 * s) / (2 * (1 + P.ratio n)) * w (n - 1) ^ 2 -
              (P.ratio n ^ 2 / (1 + P.ratio n)) * (w n * w (n - 1)) +
              (P.ratio n ^ 2 / (2 * s * (1 + P.ratio n))) * w n ^ 2)) / P.τ n := by
      dsimp [r]
      field_simp [hτn.ne', hr1.ne', hs_pos.ne']
      ring
    have hdiv_nn :
        0 ≤ w n * ((1 + 2 * P.ratio n) / (P.τ n * (1 + P.ratio n)) * w n +
            (-(P.ratio n) ^ 2 / (P.τ n * (1 + P.ratio n))) * w (n - 1)) -
          ((s ^ 3 / (2 * (1 + s ^ 2))) * (w n ^ 2 / P.τ n) -
            ((P.ratio n ^ 2 * s) / (2 * (1 + P.ratio n))) * (w (n - 1) ^ 2 / P.τ n) +
            δ * w n ^ 2 / (32 * P.τ n)) := by
      rw [hcomb]
      exact div_nonneg hquad_pos hτn.le
    linarith [hGprev, hGnext]

end KernelPosDef

end Papers.arxiv_2502_04616
