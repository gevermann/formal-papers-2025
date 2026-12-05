module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Dubey, Mrinal Kanti Roychowdhury,
   Saurabh Verma, "Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated
   function system", arXiv:2503.11105 (v2), https://arxiv.org/abs/2503.11105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11105.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 4 (Continued): Example 4.8 and Remark 4.9

This module formalizes Example 4.8 (`\label{exam23}`, lines 581–637) and Remark 4.9 (lines 639–641)
of Shivam Dubey, Mrinal Kanti Roychowdhury, and Saurabh Verma,
*"Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated function system"*
(`arXiv:2503.11105v2`):

* **Infinite discrete distribution of Example 4.8** (`exam23SupportPt`, `exam23RawWeight`,
  `exam23NormConst`, `exam23PMF`, `exam23Measure`): support points $a_j = 4 \cdot 3^{j-1}$ and
  probability mass function
  $f(a_j) = \frac{k (2(j-1)\log(j-1) + (j-2))}{3^{2j} (j-1)(j-2)^3 \log^2(j-1)}$ for $j \ge 3$.
* **Telescoping bounds for the tail series** (`exam23AuxFun`, `exam23TailTerm`,
  `exam23_tsum_tailTerm_ge`, `exam23_tsum_tailTerm_le`): exact comparison with
  $g(x) = \frac{1}{(x-2)^2 \log(x-1)}$.
* **Quantization error lower and upper bounds** (`exam23_quantizationError_lower`,
  `exam23_quantizationError_upper`): for all $n \ge 1$,
  $\frac{k}{9 n^2 \log(n + 2)} \le V_{n,2}(\nu_{\mathrm{ex}}) \le
  \frac{16 k}{9 n^2 \log(n + 1)}$.
* **Positive quantization dimension with zero quantization coefficient**
  (`exam23_hasQuantizationDim_one`, `exam23_hasQuantizationCoeff_zero`,
  `remark_converse_rem24_false`): $D_2(\nu_{\mathrm{ex}}) = 1 > 0$, while the $1$-dimensional
  quantization coefficient of order $2$ is $0$, demonstrating that the converse of Remark 1.1
  (`rem24`) does not hold.
-/

public section

namespace Papers.arxiv_2503_11105

open MeasureTheory Filter Topology Set Metric Dynamics

/-! ### 1. Definitions and Telescoping Bounds for Example 4.8 -/

/-- Support point $a_j := 4 \cdot 3^{j-1}$ of the infinite discrete distribution in Example 4.8
(`\label{exam23}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:582`). -/
noncomputable def exam23SupportPt (j : ℕ) : ℝ :=
  4 * (3 : ℝ) ^ (j - 1)

theorem exam23SupportPt_def (j : ℕ) :
    exam23SupportPt j = 4 * (3 : ℝ) ^ (j - 1) := by rfl

/-- Auxiliary comparison function $g(x) := \frac{1}{(x - 2)^2 \log(x - 1)}$ whose negative
derivative is $\frac{2(x-1)\log(x-1) + (x-2)}{(x-1)(x-2)^3 \log^2(x-1)}$
(Example 4.8, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:604–607`). -/
noncomputable def exam23AuxFun (x : ℝ) : ℝ :=
  1 / ((x - 2) ^ 2 * Real.log (x - 1))

theorem exam23AuxFun_def (x : ℝ) :
    exam23AuxFun x = 1 / ((x - 2) ^ 2 * Real.log (x - 1)) := by rfl

theorem exam23AuxFun_pos {x : ℝ} (hx : 3 ≤ x) : 0 < exam23AuxFun x := by
  unfold exam23AuxFun
  have h1 : 0 < x - 2 := by linarith
  have h2 : 1 < x - 1 := by linarith
  have hlog : 0 < Real.log (x - 1) := Real.log_pos h2
  positivity

/-- The unweighted tail series term $\frac{2(j-1)\log(j-1) + (j-2)}{(j-1)(j-2)^3 \log^2(j-1)}$ for
$j \ge 3$ (Example 4.8, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:604, 619`). -/
noncomputable def exam23TailTerm (j : ℕ) : ℝ :=
  if 3 ≤ j then
    (2 * ((j : ℝ) - 1) * Real.log ((j : ℝ) - 1) + ((j : ℝ) - 2)) /
      (((j : ℝ) - 1) * ((j : ℝ) - 2) ^ 3 * (Real.log ((j : ℝ) - 1)) ^ 2)
  else 0

theorem exam23TailTerm_def (j : ℕ) :
    exam23TailTerm j =
      if 3 ≤ j then
        (2 * ((j : ℝ) - 1) * Real.log ((j : ℝ) - 1) + ((j : ℝ) - 2)) /
          (((j : ℝ) - 1) * ((j : ℝ) - 2) ^ 3 * (Real.log ((j : ℝ) - 1)) ^ 2)
      else 0 := by rfl

theorem exam23TailTerm_pos {j : ℕ} (hj : 3 ≤ j) : 0 < exam23TailTerm j := by
  unfold exam23TailTerm
  simp only [hj, ↓reduceIte]
  have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h1 : 0 < (j : ℝ) - 2 := by linarith
  have h2 : 1 < (j : ℝ) - 1 := by linarith
  have h3 : 0 < (j : ℝ) - 1 := by linarith
  have hlog : 0 < Real.log ((j : ℝ) - 1) := Real.log_pos h2
  positivity

theorem exam23TailTerm_nonneg (j : ℕ) : 0 ≤ exam23TailTerm j := by
  by_cases hj : 3 ≤ j
  · exact (exam23TailTerm_pos hj).le
  · simp [exam23TailTerm, hj]

private theorem exam23TailTerm_split {j : ℕ} (hj : 3 ≤ j) :
    exam23TailTerm j =
      2 / (((j : ℝ) - 2) ^ 3 * Real.log ((j : ℝ) - 1)) +
        1 / (((j : ℝ) - 1) * ((j : ℝ) - 2) ^ 2 * (Real.log ((j : ℝ) - 1)) ^ 2) := by
  unfold exam23TailTerm
  simp only [hj, ↓reduceIte]
  have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h1 : (j : ℝ) - 2 ≠ 0 := by linarith
  have h2 : (j : ℝ) - 1 ≠ 0 := by linarith
  have hlog : Real.log ((j : ℝ) - 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [h1, h2, hlog]

theorem exam23TailTerm_antitoneOn :
    AntitoneOn exam23TailTerm (Set.Ici 3) := by
  intro i hi j hj hij
  rw [Set.mem_Ici] at hi hj
  rw [exam23TailTerm_split hi, exam23TailTerm_split hj]
  have hi_real : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hj_real : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hi2 : 0 < (i : ℝ) - 2 := by linarith
  have hi1_gt : 1 < (i : ℝ) - 1 := by linarith
  have hi1_pos : 0 < (i : ℝ) - 1 := by linarith
  have hj2 : 0 < (j : ℝ) - 2 := by linarith
  have hj1_pos : 0 < (j : ℝ) - 1 := by linarith
  have hlog_i : 0 < Real.log ((i : ℝ) - 1) := Real.log_pos hi1_gt
  have hlog_le : Real.log ((i : ℝ) - 1) ≤ Real.log ((j : ℝ) - 1) :=
    Real.log_le_log hi1_pos (by linarith)
  have hlog_j : 0 < Real.log ((j : ℝ) - 1) := hlog_i.trans_le hlog_le
  have hpow3 : ((i : ℝ) - 2) ^ 3 ≤ ((j : ℝ) - 2) ^ 3 :=
    pow_le_pow_left₀ hi2.le (by linarith) 3
  have hpow2 : ((i : ℝ) - 2) ^ 2 ≤ ((j : ℝ) - 2) ^ 2 :=
    pow_le_pow_left₀ hi2.le (by linarith) 2
  have hlog2 : (Real.log ((i : ℝ) - 1)) ^ 2 ≤ (Real.log ((j : ℝ) - 1)) ^ 2 :=
    pow_le_pow_left₀ hlog_i.le hlog_le 2
  have hterm1 :
      2 / (((j : ℝ) - 2) ^ 3 * Real.log ((j : ℝ) - 1)) ≤
        2 / (((i : ℝ) - 2) ^ 3 * Real.log ((i : ℝ) - 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul hpow3 hlog_le hlog_i.le (by positivity))
  have hterm2 :
      1 / (((j : ℝ) - 1) * ((j : ℝ) - 2) ^ 2 * (Real.log ((j : ℝ) - 1)) ^ 2) ≤
        1 / (((i : ℝ) - 1) * ((i : ℝ) - 2) ^ 2 * (Real.log ((i : ℝ) - 1)) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul (mul_le_mul (by linarith) hpow2 (by positivity) hj1_pos.le)
        hlog2 (by positivity) (by positivity))
  linarith

/-- Lower telescoping comparison: for all $j \ge 3$,
$g(j) - g(j + 1) \le \mathrm{exam23TailTerm}(j)$. -/
theorem exam23AuxFun_sub_le_tailTerm {j : ℕ} (hj : 3 ≤ j) :
    exam23AuxFun (j : ℝ) - exam23AuxFun ((j + 1 : ℕ) : ℝ) ≤ exam23TailTerm j := by
  rw [exam23TailTerm_split hj]
  unfold exam23AuxFun
  push_cast
  set m : ℝ := (j : ℝ) - 2
  have hm : 1 ≤ m := by
    have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    dsimp [m]; linarith
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m + 1 := by linarith
  have hm2_pos : 0 < m + 2 := by linarith
  have h_eq1 : (j : ℝ) - 1 = m + 1 := by dsimp [m]; ring
  have h_eq2 : (j : ℝ) + 1 - 2 = m + 1 := by dsimp [m]; ring
  have h_eq3 : (j : ℝ) + 1 - 1 = m + 2 := by dsimp [m]; ring
  rw [h_eq1, h_eq2, h_eq3]
  set L1 : ℝ := Real.log (m + 1)
  set L2 : ℝ := Real.log (m + 2)
  have hL1_pos : 0 < L1 := Real.log_pos (by linarith)
  have hL1_le_L2 : L1 ≤ L2 := Real.log_le_log hm1_pos (by linarith)
  have hL2_pos : 0 < L2 := hL1_pos.trans_le hL1_le_L2
  have hlog_diff : L2 - L1 ≤ 1 / (m + 1) := by
    have hdiv : L2 - L1 = Real.log ((m + 2) / (m + 1)) := by
      dsimp [L1, L2]; rw [Real.log_div hm2_pos.ne' hm1_pos.ne']
    rw [hdiv]
    have hle := Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
    have hsub : (m + 2) / (m + 1) - 1 = 1 / (m + 1) := by
      field_simp [hm1_pos.ne']; ring
    linarith
  have hpart1 : 1 / (m ^ 2 * L1) - 1 / ((m + 1) ^ 2 * L1) ≤ 2 / (m ^ 3 * L1) := by
    have hsub1 :
        1 / (m ^ 2 * L1) - 1 / ((m + 1) ^ 2 * L1) =
          (2 * m + 1) / (m ^ 2 * (m + 1) ^ 2 * L1) := by
      field_simp [hm_pos.ne', hm1_pos.ne', hL1_pos.ne']; ring
    rw [hsub1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff1 :
        2 * (m ^ 2 * (m + 1) ^ 2 * L1) - (2 * m + 1) * (m ^ 3 * L1) =
          m ^ 2 * L1 * (3 * m + 2) := by ring
    have hnonneg1 : 0 ≤ m ^ 2 * L1 * (3 * m + 2) := by positivity
    linarith
  have hpart2 :
      1 / ((m + 1) ^ 2 * L1) - 1 / ((m + 1) ^ 2 * L2) ≤ 1 / ((m + 1) * m ^ 2 * L1 ^ 2) := by
    have hdiff :
        1 / ((m + 1) ^ 2 * L1) - 1 / ((m + 1) ^ 2 * L2) =
          (L2 - L1) / ((m + 1) ^ 2 * L1 * L2) := by
      field_simp [hm1_pos.ne', hL1_pos.ne', hL2_pos.ne']
    rw [hdiff]
    calc
      (L2 - L1) / ((m + 1) ^ 2 * L1 * L2) ≤
          (1 / (m + 1)) / ((m + 1) ^ 2 * L1 * L1) := by
        refine div_le_div₀ (by positivity) hlog_diff (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hL1_le_L2 (by positivity)
      _ = 1 / ((m + 1) ^ 3 * L1 ^ 2) := by
        field_simp [hm1_pos.ne', hL1_pos.ne']
      _ ≤ 1 / ((m + 1) * m ^ 2 * L1 ^ 2) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have hsq : m ^ 2 ≤ (m + 1) ^ 2 := by nlinarith
        have hcube : (m + 1) * m ^ 2 ≤ (m + 1) ^ 3 := by nlinarith
        exact mul_le_mul_of_nonneg_right hcube (by positivity)
  linarith

/-- Upper telescoping comparison: for all $j \ge 4$,
$\mathrm{exam23TailTerm}(j) \le g(j - 1) - g(j)$. -/
theorem exam23TailTerm_le_auxFun_sub {j : ℕ} (hj : 4 ≤ j) :
    exam23TailTerm j ≤ exam23AuxFun ((j - 1 : ℕ) : ℝ) - exam23AuxFun (j : ℝ) := by
  have hj3 : 3 ≤ j := by omega
  rw [exam23TailTerm_split hj3]
  unfold exam23AuxFun
  have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  rw [hj_cast]
  set m : ℝ := (j : ℝ) - 2
  have hm : 2 ≤ m := by
    have hj_real : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    dsimp [m]; linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hm_pos : 0 < m := by linarith
  have hm_add_pos : 0 < m + 1 := by linarith
  have h_eq1 : (j : ℝ) - 1 - 2 = m - 1 := by dsimp [m]; ring
  have h_eq2 : (j : ℝ) - 1 - 1 = m := by dsimp [m]; ring
  have h_eq3 : (j : ℝ) - 1 = m + 1 := by dsimp [m]; ring
  rw [h_eq1, h_eq2, h_eq3]
  set L0 : ℝ := Real.log m
  set L1 : ℝ := Real.log (m + 1)
  have hL0_pos : 0 < L0 := Real.log_pos (by linarith)
  have hL0_le_L1 : L0 ≤ L1 := Real.log_le_log hm_pos (by linarith)
  have hL1_pos : 0 < L1 := hL0_pos.trans_le hL0_le_L1
  have hlog_diff : 1 / (m + 1) ≤ L1 - L0 := by
    have hdiv : L0 - L1 = Real.log (m / (m + 1)) := by
      dsimp [L0, L1]; rw [Real.log_div hm_pos.ne' hm_add_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hm_pos hm_add_pos)
    rw [← hdiv] at hle
    have hsub : m / (m + 1) - 1 = -(1 / (m + 1)) := by
      field_simp [hm_add_pos.ne']; ring
    linarith
  have hpart1 : 2 / (m ^ 3 * L1) ≤ 1 / ((m - 1) ^ 2 * L0) - 1 / (m ^ 2 * L0) := by
    have hsub1 :
        1 / ((m - 1) ^ 2 * L0) - 1 / (m ^ 2 * L0) =
          (2 * m - 1) / ((m - 1) ^ 2 * m ^ 2 * L0) := by
      field_simp [hm1_pos.ne', hm_pos.ne', hL0_pos.ne']; ring
    calc
      2 / (m ^ 3 * L1) ≤ 2 / (m ^ 3 * L0) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hL0_le_L1 (by positivity))
      _ ≤ 1 / ((m - 1) ^ 2 * L0) - 1 / (m ^ 2 * L0) := by
        rw [hsub1, div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff1 :
            (2 * m - 1) * (m ^ 3 * L0) - 2 * ((m - 1) ^ 2 * m ^ 2 * L0) =
              m ^ 2 * L0 * (3 * m - 2) := by ring
        have h3m : 0 < 3 * m - 2 := by linarith
        have hnonneg1 : 0 ≤ m ^ 2 * L0 * (3 * m - 2) := by positivity
        linarith
  have hpart2 :
      1 / ((m + 1) * m ^ 2 * L1 ^ 2) ≤ 1 / (m ^ 2 * L0) - 1 / (m ^ 2 * L1) := by
    have hdiff :
        1 / (m ^ 2 * L0) - 1 / (m ^ 2 * L1) = (L1 - L0) / (m ^ 2 * L0 * L1) := by
      field_simp [hm_pos.ne', hL0_pos.ne', hL1_pos.ne']
    rw [hdiff]
    calc
      1 / ((m + 1) * m ^ 2 * L1 ^ 2) = (1 / (m + 1)) / (m ^ 2 * L1 * L1) := by
        field_simp [hm_add_pos.ne', hm_pos.ne', hL1_pos.ne']
      _ ≤ (L1 - L0) / (m ^ 2 * L0 * L1) := by
        refine div_le_div₀ (by linarith) hlog_diff (by positivity) ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL0_le_L1 (by positivity)) hL1_pos.le
  linarith

private theorem sum_range_exam23TailTerm_le {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    ∑ i ∈ Finset.range N, exam23TailTerm (k + 1 + i) ≤ exam23AuxFun (k : ℝ) := by
  have htele :
      ∑ i ∈ Finset.range N,
        (exam23AuxFun ((k + i : ℕ) : ℝ) - exam23AuxFun ((k + (i + 1) : ℕ) : ℝ)) =
        exam23AuxFun (k : ℝ) - exam23AuxFun ((k + N : ℕ) : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  calc
    ∑ i ∈ Finset.range N, exam23TailTerm (k + 1 + i) ≤
        ∑ i ∈ Finset.range N,
          (exam23AuxFun ((k + i : ℕ) : ℝ) - exam23AuxFun ((k + (i + 1) : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h := exam23TailTerm_le_auxFun_sub (j := k + 1 + i) (by omega)
      have h1 : k + 1 + i - 1 = k + i := by omega
      have h2 : ((k + 1 + i : ℕ) : ℝ) = ((k + (i + 1) : ℕ) : ℝ) := by
        congr 1; omega
      rw [h1, h2] at h
      exact h
    _ = exam23AuxFun (k : ℝ) - exam23AuxFun ((k + N : ℕ) : ℝ) := htele
    _ ≤ exam23AuxFun (k : ℝ) := by
      have hpos : 0 < exam23AuxFun ((k + N : ℕ) : ℝ) :=
        exam23AuxFun_pos (by exact_mod_cast (by omega : 3 ≤ k + N))
      linarith

private theorem sum_range_exam23TailTerm_shift_le (k N : ℕ) :
    ∑ i ∈ Finset.range N, exam23TailTerm (k + i) ≤
      (∑ i ∈ Finset.range 4, exam23TailTerm (k + i)) + exam23AuxFun ((k + 3 : ℕ) : ℝ) := by
  induction N with
  | zero =>
    have h1 : 0 ≤ ∑ i ∈ Finset.range 4, exam23TailTerm (k + i) :=
      Finset.sum_nonneg fun i _ ↦ exam23TailTerm_nonneg _
    have h2 : 0 ≤ exam23AuxFun ((k + 3 : ℕ) : ℝ) :=
      (exam23AuxFun_pos (by exact_mod_cast (by omega : 3 ≤ k + 3))).le
    rw [Finset.sum_range_zero]
    exact add_nonneg h1 h2
  | succ N ih =>
    by_cases hN : N < 4
    · have hsub : Finset.range (N + 1) ⊆ Finset.range 4 :=
        Finset.range_mono (by omega)
      have h1 : ∑ i ∈ Finset.range (N + 1), exam23TailTerm (k + i) ≤
          ∑ i ∈ Finset.range 4, exam23TailTerm (k + i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ exam23TailTerm_nonneg _)
      have h2 : 0 ≤ exam23AuxFun ((k + 3 : ℕ) : ℝ) :=
        (exam23AuxFun_pos (by exact_mod_cast (by omega : 3 ≤ k + 3))).le
      linarith
    · have hsplit : N + 1 = 4 + (N - 3) := by omega
      rw [hsplit, Finset.sum_range_add]
      have htail :
          ∑ i ∈ Finset.range (N - 3), exam23TailTerm (k + (4 + i)) ≤
            exam23AuxFun ((k + 3 : ℕ) : ℝ) := by
        have h := sum_range_exam23TailTerm_le (k := k + 3) (by omega) (N - 3)
        have hcongr :
            ∑ i ∈ Finset.range (N - 3), exam23TailTerm (k + (4 + i)) =
              ∑ i ∈ Finset.range (N - 3), exam23TailTerm (k + 3 + 1 + i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1; omega
        rwa [hcongr]
      linarith

theorem summable_exam23TailTerm_shift (k : ℕ) :
    Summable (fun i : ℕ ↦ exam23TailTerm (k + i)) :=
  summable_of_sum_range_le (fun _ ↦ exam23TailTerm_nonneg _)
    (sum_range_exam23TailTerm_shift_le k)

theorem summable_exam23TailTerm : Summable exam23TailTerm := by
  simpa using summable_exam23TailTerm_shift 0

/-- Upper bound on the tail sum of `exam23TailTerm`: for all $k \ge 3$,
$\sum_{i=0}^\infty \mathrm{exam23TailTerm}(k + 1 + i) \le g(k) = \frac{1}{(k-2)^2 \log(k-1)}$. -/
theorem exam23_tsum_tailTerm_le {k : ℕ} (hk : 3 ≤ k) :
    (∑' i : ℕ, exam23TailTerm (k + 1 + i)) ≤ exam23AuxFun (k : ℝ) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ exam23TailTerm_nonneg _)
    (sum_range_exam23TailTerm_le hk)

private theorem tendsto_exam23AuxFun_nat_add (k : ℕ) :
    Tendsto (fun N : ℕ ↦ exam23AuxFun ((k + N : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hup : Tendsto (fun N : ℕ ↦ (1 / Real.log 2) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    exact (exam23AuxFun_pos (by exact_mod_cast (by omega : 3 ≤ k + N))).le
  · filter_upwards [eventually_ge_atTop 5] with N hN
    unfold exam23AuxFun
    have hN_real : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hk_real : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log 2 ≤ Real.log (((k + N : ℕ) : ℝ) - 1) := by
      refine Real.log_le_log (by norm_num) ?_
      push_cast; linarith
    have hsq : (N : ℝ) ≤ (((k + N : ℕ) : ℝ) - 2) ^ 2 := by
      push_cast; nlinarith
    rw [div_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith

/-- Lower bound on the tail sum of `exam23TailTerm`: for all $k \ge 3$,
$g(k) = \frac{1}{(k-2)^2 \log(k-1)} \le \sum_{i=0}^\infty \mathrm{exam23TailTerm}(k + i)$. -/
theorem exam23_tsum_tailTerm_ge {k : ℕ} (hk : 3 ≤ k) :
    exam23AuxFun (k : ℝ) ≤ ∑' i : ℕ, exam23TailTerm (k + i) := by
  have hsum := summable_exam23TailTerm_shift k
  have hN : ∀ N : ℕ,
      exam23AuxFun (k : ℝ) - exam23AuxFun ((k + N : ℕ) : ℝ) ≤
        ∑' i : ℕ, exam23TailTerm (k + i) := by
    intro N
    have htele :
        exam23AuxFun (k : ℝ) - exam23AuxFun ((k + N : ℕ) : ℝ) =
          ∑ i ∈ Finset.range N,
            (exam23AuxFun ((k + i : ℕ) : ℝ) - exam23AuxFun ((k + i + 1 : ℕ) : ℝ)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hcast : ((k + (N + 1) : ℕ) : ℝ) = ((k + N + 1 : ℕ) : ℝ) :=
          congrArg Nat.cast (Nat.add_assoc k N 1).symm
        rw [hcast]; ring
    rw [htele]
    calc
      ∑ i ∈ Finset.range N,
          (exam23AuxFun ((k + i : ℕ) : ℝ) - exam23AuxFun ((k + i + 1 : ℕ) : ℝ)) ≤
          ∑ i ∈ Finset.range N, exam23TailTerm (k + i) :=
        Finset.sum_le_sum fun i _ ↦ exam23AuxFun_sub_le_tailTerm (by omega)
      _ ≤ ∑' i : ℕ, exam23TailTerm (k + i) :=
        hsum.sum_le_tsum (Finset.range N) (fun i _ ↦ exam23TailTerm_nonneg _)
  have hlim :
      Tendsto (fun N : ℕ ↦ exam23AuxFun (k : ℝ) - exam23AuxFun ((k + N : ℕ) : ℝ))
        atTop (𝓝 (exam23AuxFun (k : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_exam23AuxFun_nat_add k)
  rw [sub_zero] at hlim
  exact le_of_tendsto' hlim hN

/-! ### 2. Probability Measure $\nu_{\mathrm{ex}}$ of Example 4.8 -/

/-- Unnormalized weight $\frac{2(j-1)\log(j-1) + (j-2)}{3^{2j}(j-1)(j-2)^3 \log^2(j-1)}$ for $j \ge
3$ in Example 4.8 (`\label{exam23}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:603, 619`). -/
noncomputable def exam23RawWeight (j : ℕ) : ℝ :=
  if 3 ≤ j then
    (2 * ((j : ℝ) - 1) * Real.log ((j : ℝ) - 1) + ((j : ℝ) - 2)) /
      ((3 : ℝ) ^ (2 * j) * ((j : ℝ) - 1) * ((j : ℝ) - 2) ^ 3 * (Real.log ((j : ℝ) - 1)) ^ 2)
  else 0

theorem exam23RawWeight_def (j : ℕ) :
    exam23RawWeight j =
      if 3 ≤ j then
        (2 * ((j : ℝ) - 1) * Real.log ((j : ℝ) - 1) + ((j : ℝ) - 2)) /
          ((3 : ℝ) ^ (2 * j) * ((j : ℝ) - 1) * ((j : ℝ) - 2) ^ 3 *
            (Real.log ((j : ℝ) - 1)) ^ 2)
      else 0 := by rfl

theorem exam23RawWeight_eq_tailTerm_div (j : ℕ) :
    exam23RawWeight j = exam23TailTerm j / (3 : ℝ) ^ (2 * j) := by
  unfold exam23RawWeight exam23TailTerm
  split_ifs with hj
  · rw [div_div]; congr 1; ring
  · simp

theorem exam23RawWeight_nonneg (j : ℕ) : 0 ≤ exam23RawWeight j := by
  rw [exam23RawWeight_eq_tailTerm_div]
  exact div_nonneg (exam23TailTerm_nonneg j) (by positivity)

theorem exam23RawWeight_pos {j : ℕ} (hj : 3 ≤ j) : 0 < exam23RawWeight j := by
  rw [exam23RawWeight_eq_tailTerm_div]
  exact div_pos (exam23TailTerm_pos hj) (by positivity)

theorem summable_exam23RawWeight : Summable exam23RawWeight := by
  refine Summable.of_nonneg_of_le exam23RawWeight_nonneg (fun j ↦ ?_) summable_exam23TailTerm
  rw [exam23RawWeight_eq_tailTerm_div]
  exact div_le_self (exam23TailTerm_nonneg j) (one_le_pow₀ (by norm_num))

theorem tsum_exam23RawWeight_pos : 0 < ∑' j : ℕ, exam23RawWeight j := by
  calc
    0 < exam23RawWeight 3 := exam23RawWeight_pos le_rfl
    _ ≤ ∑' j : ℕ, exam23RawWeight j :=
      summable_exam23RawWeight.le_tsum 3 (fun j _ ↦ exam23RawWeight_nonneg j)

/-- Normalizing constant $k := \left(\sum_{j=3}^\infty \mathrm{exam23RawWeight}(j)\right)^{-1} > 0$
(Example 4.8, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:589`). -/
noncomputable def exam23NormConst : ℝ :=
  (∑' j : ℕ, exam23RawWeight j)⁻¹

theorem exam23NormConst_def :
    exam23NormConst = (∑' j : ℕ, exam23RawWeight j)⁻¹ := by rfl

theorem exam23NormConst_pos : 0 < exam23NormConst :=
  inv_pos.mpr tsum_exam23RawWeight_pos

/-- Probability mass function $f(a_j) := k \cdot \mathrm{exam23RawWeight}(j)$ of Example 4.8
(`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:584–589`). -/
noncomputable def exam23PMF (j : ℕ) : ℝ :=
  exam23NormConst * exam23RawWeight j

theorem exam23PMF_def (j : ℕ) :
    exam23PMF j = exam23NormConst * exam23RawWeight j := by rfl

theorem exam23PMF_nonneg (j : ℕ) : 0 ≤ exam23PMF j :=
  mul_nonneg exam23NormConst_pos.le (exam23RawWeight_nonneg j)

theorem summable_exam23PMF : Summable exam23PMF :=
  summable_exam23RawWeight.mul_left exam23NormConst

theorem tsum_exam23PMF : (∑' j : ℕ, exam23PMF j) = 1 := by
  unfold exam23PMF exam23NormConst
  rw [tsum_mul_left, inv_mul_cancel₀ tsum_exam23RawWeight_pos.ne']

/-- Borel probability measure $\nu_{\mathrm{ex}} = \sum_{j=3}^\infty f(a_j) \delta_{a_j}$ on
$\mathbb{R}$ from Example 4.8 (`\label{exam23}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:582–589`). -/
noncomputable def exam23Measure : Measure ℝ :=
  Measure.sum (fun j : ℕ ↦
    ENNReal.ofReal (exam23PMF j) • Measure.dirac (exam23SupportPt j))

theorem exam23Measure_def :
    exam23Measure =
      Measure.sum (fun j : ℕ ↦
        ENNReal.ofReal (exam23PMF j) • Measure.dirac (exam23SupportPt j)) := by rfl

/-- The distribution `exam23Measure` of Example 4.8 is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_exam23Measure :
    IsProbabilityMeasure exam23Measure where
  measure_univ := by
    unfold exam23Measure
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg exam23PMF_nonneg summable_exam23PMF,
      tsum_exam23PMF, ENNReal.ofReal_one]

theorem quantizationDistortion_exam23Measure_two (A : Set ℝ) :
    quantizationDistortion exam23Measure 2 A =
      ∑' j : ℕ, (Metric.infDist (exam23SupportPt j) A) ^ (2 : ℕ) * exam23PMF j := by
  rw [quantizationDistortion_def, exam23Measure_def,
    MeasureTheory.integral_sum_dirac (fun j ↦ ENNReal.ofReal_ne_top)]
  refine tsum_congr fun j ↦ ?_
  rw [ENNReal.toReal_ofReal (exam23PMF_nonneg j), smul_eq_mul, Real.rpow_two, mul_comm]

/-! ### 3. Quantization Error Lower and Upper Bounds in Example 4.8 -/

private theorem three_pow_two_mul {j : ℕ} (hj : 1 ≤ j) :
    (3 : ℝ) ^ (2 * j) = 9 * ((3 : ℝ) ^ (j - 1)) ^ 2 := by
  have h1 : 2 * j = (j - 1) + (j - 1) + 2 := by omega
  rw [h1, pow_add, pow_add, sq]
  norm_num; ring

private theorem dist_exam23SupportPt_ge_of_notMem_Ico {j : ℕ} (hj : 1 ≤ j) {a : ℝ}
    (ha : a ∉ Set.Ico (2 * (3 : ℝ) ^ (j - 1)) (2 * (3 : ℝ) ^ j)) :
    2 * (3 : ℝ) ^ (j - 1) ≤ dist (exam23SupportPt j) a := by
  rw [Real.dist_eq, exam23SupportPt_def]
  simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at ha
  have hj1 : 2 * (3 : ℝ) ^ j = 6 * (3 : ℝ) ^ (j - 1) := by
    have h := pow_succ (3 : ℝ) (j - 1)
    rw [Nat.sub_add_cancel hj] at h
    linarith
  have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (j - 1) := by positivity
  rcases ha with ha | ha
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [hj1] at ha; rw [abs_of_nonpos (by linarith)]; linarith

private theorem card_hit_intervals_le {A : Finset ℝ} (S : Finset ℕ) :
    (S.filter
      (fun j ↦ ∃ a ∈ A, a ∈ Set.Ico (2 * (3 : ℝ) ^ (j - 1)) (2 * (3 : ℝ) ^ j))).card ≤
      A.card := by
  classical
  set H := S.filter
    (fun j ↦ ∃ a ∈ A, a ∈ Set.Ico (2 * (3 : ℝ) ^ (j - 1)) (2 * (3 : ℝ) ^ j))
  have hex : ∀ j : ℕ, ∃ a : ℝ,
      j ∈ H → a ∈ A ∧ a ∈ Set.Ico (2 * (3 : ℝ) ^ (j - 1)) (2 * (3 : ℝ) ^ j) := by
    intro j
    by_cases hj : j ∈ H
    · obtain ⟨a, haA, ham⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨a, fun _ ↦ ⟨haA, ham⟩⟩
    · exact ⟨0, fun h ↦ (hj h).elim⟩
  choose f hf using hex
  have hf_inj : Set.InjOn f (H : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne
    have hlt_or : ∀ u v : ℕ, u ∈ H → v ∈ H → u < v → f u < f v := by
      intro u v hu hv huv
      have hu_mem := (hf u hu).2
      have hv_mem := (hf v hv).2
      have hpow : (3 : ℝ) ^ u ≤ (3 : ℝ) ^ (v - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [hu_mem.2, hv_mem.1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlt_or i j hi hj hlt).ne hij
    · exact (hlt_or j i hj hi hgt).ne hij.symm
  have hsub : Finset.image f H ⊆ A := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact (hf j hj).1
  calc
    H.card = (Finset.image f H).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ A.card := Finset.card_le_card hsub

private theorem sum_tailTerm_le_sum_miss_intervals {n : ℕ} {A : Finset ℝ}
    (hcard : A.card ≤ n) (N : ℕ) :
    ∑ i ∈ Finset.range N, exam23TailTerm (n + 3 + i) ≤
      ∑ j ∈ (Finset.Ico 3 (n + 3 + N)).filter
        (fun j ↦ ¬ ∃ a ∈ A, a ∈ Set.Ico (2 * (3 : ℝ) ^ (j - 1)) (2 * (3 : ℝ) ^ j)),
        exam23TailTerm j := by
  classical
  let P : ℕ → Prop :=
    fun j ↦ ∃ a ∈ A, a ∈ Set.Ico (2 * (3 : ℝ) ^ (j - 1)) (2 * (3 : ℝ) ^ j)
  set L := Finset.Ico 3 (n + 3)
  set R := Finset.Ico (n + 3) (n + 3 + N)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro j hjL hjR
    rw [Finset.mem_Ico] at hjL hjR; omega
  have hunion : L ∪ R = Finset.Ico 3 (n + 3 + N) := by
    ext j
    simp only [L, R, Finset.mem_union, Finset.mem_Ico]; omega
  have hR_sum :
      ∑ i ∈ Finset.range N, exam23TailTerm (n + 3 + i) = ∑ j ∈ R, exam23TailTerm j := by
    refine Finset.sum_bij (fun i _ ↦ n + 3 + i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      simp only [R, Finset.mem_Ico]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj
      simp only [R, Finset.mem_Ico] at hj
      exact ⟨j - (n + 3), Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  rw [hR_sum, ← hunion, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  have hR_split :
      ∑ j ∈ R, exam23TailTerm j =
        ∑ j ∈ R.filter (fun j ↦ ¬ P j), exam23TailTerm j +
          ∑ j ∈ R.filter P, exam23TailTerm j := by
    have h := Finset.sum_filter_add_sum_filter_not R P exam23TailTerm
    linarith
  have hL_ge :
      ((L.filter (fun j ↦ ¬ P j)).card : ℝ) * exam23TailTerm (n + 3) ≤
        ∑ j ∈ L.filter (fun j ↦ ¬ P j), exam23TailTerm j := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjL := (Finset.mem_filter.mp hj).1
    rw [Finset.mem_Ico] at hjL
    exact exam23TailTerm_antitoneOn (Set.mem_Ici.mpr hjL.1) (Set.mem_Ici.mpr (by omega))
      (by omega)
  have hR_le :
      ∑ j ∈ R.filter P, exam23TailTerm j ≤
        ((R.filter P).card : ℝ) * exam23TailTerm (n + 3) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjR := (Finset.mem_filter.mp hj).1
    rw [Finset.mem_Ico] at hjR
    exact exam23TailTerm_antitoneOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
      hjR.1
  have hcard_le : (R.filter P).card ≤ (L.filter (fun j ↦ ¬ P j)).card := by
    have htot : (L.filter P).card + (R.filter P).card ≤ n := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ← Finset.filter_union, hunion]
      exact (card_hit_intervals_le (Finset.Ico 3 (n + 3 + N))).trans hcard
    have hL_card : (L.filter P).card + (L.filter (fun j ↦ ¬ P j)).card = n := by
      rw [Finset.card_filter_add_card_filter_not]
      simp [L, Nat.card_Ico]
    omega
  have hcard_mul :
      ((R.filter P).card : ℝ) * exam23TailTerm (n + 3) ≤
        ((L.filter (fun j ↦ ¬ P j)).card : ℝ) * exam23TailTerm (n + 3) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (exam23TailTerm_nonneg _)
  linarith

private theorem summable_exam23_distortion {A : Finset ℝ} (hA : A.Nonempty) :
    Summable (fun j : ℕ ↦ (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23PMF j) := by
  obtain ⟨a₀, ha₀⟩ := hA
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _) (exam23PMF_nonneg j))
    (fun j ↦ ?_) (summable_exam23TailTerm.mul_left (exam23NormConst * (4 + |a₀|) ^ 2))
  by_cases hj : 3 ≤ j
  · have h1 : Metric.infDist (exam23SupportPt j) (A : Set ℝ) ≤ dist (exam23SupportPt j) a₀ :=
      Metric.infDist_le_dist_of_mem ha₀
    have h2 : dist (exam23SupportPt j) a₀ ≤ (4 + |a₀|) * (3 : ℝ) ^ j := by
      rw [Real.dist_eq, exam23SupportPt_def]
      have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hpow2 : (3 : ℝ) ^ (j - 1) ≤ (3 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have habs : |4 * (3 : ℝ) ^ (j - 1)| ≤ 4 * (3 : ℝ) ^ j := by
        rw [abs_of_nonneg (by positivity)]; linarith
      calc
        |4 * (3 : ℝ) ^ (j - 1) - a₀| ≤ |4 * (3 : ℝ) ^ (j - 1)| + |a₀| := abs_sub _ _
        _ ≤ 4 * (3 : ℝ) ^ j + |a₀| * (3 : ℝ) ^ j :=
          add_le_add habs (le_mul_of_one_le_right (abs_nonneg a₀) hpow1)
        _ = (4 + |a₀|) * (3 : ℝ) ^ j := by ring
    have hsq :
        (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 ≤
          (4 + |a₀|) ^ 2 * (3 : ℝ) ^ (2 * j) := by
      have h0 := Metric.infDist_nonneg (x := exam23SupportPt j) (s := (A : Set ℝ))
      have hpow_sq : ((3 : ℝ) ^ j) ^ 2 = (3 : ℝ) ^ (2 * j) := by
        rw [← pow_mul, mul_comm]
      calc
        (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 ≤
            ((4 + |a₀|) * (3 : ℝ) ^ j) ^ 2 := by nlinarith [h1.trans h2]
        _ = (4 + |a₀|) ^ 2 * ((3 : ℝ) ^ j) ^ 2 := by ring
        _ = (4 + |a₀|) ^ 2 * (3 : ℝ) ^ (2 * j) := by rw [hpow_sq]
    have hpmf := exam23PMF_nonneg j
    calc
      (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23PMF j ≤
          ((4 + |a₀|) ^ 2 * (3 : ℝ) ^ (2 * j)) * exam23PMF j :=
        mul_le_mul_of_nonneg_right hsq hpmf
      _ = exam23NormConst * (4 + |a₀|) ^ 2 * exam23TailTerm j := by
        unfold exam23PMF
        rw [exam23RawWeight_eq_tailTerm_div]
        have h3ne : (3 : ℝ) ^ (2 * j) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [h3ne]
  · unfold exam23PMF exam23RawWeight exam23TailTerm
    simp [hj]

/-- Lower bound on the $n$th quantization error $V_{n,2}(\nu_{\mathrm{ex}})$ in Example 4.8
(`\label{exam23}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:590–609`): for all $n \ge 1$,
$\frac{k}{9 n^2 \log(n + 2)} \le V_{n,2}(\nu_{\mathrm{ex}})$. -/
theorem exam23_quantizationError_lower {n : ℕ} (hn : 1 ≤ n) :
    exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2)) ≤
      quantizationError exam23Measure 2 n := by
  classical
  have hshift_lower :
      4 * exam23NormConst / (9 * ((n : ℝ) + 1) ^ 2 * Real.log ((n : ℝ) + 2)) ≤
        quantizationError exam23Measure 2 n := by
    rw [le_quantizationError_iff hn]
    intro A hA hcard
    rw [quantizationDistortion_exam23Measure_two]
    have hsum := summable_exam23_distortion hA
    have hN : ∀ N : ℕ,
        (4 * exam23NormConst / 9) * ∑ i ∈ Finset.range N, exam23TailTerm (n + 3 + i) ≤
          ∑' j : ℕ, (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23PMF j := by
      intro N
      let S := (Finset.Ico 3 (n + 3 + N)).filter
        (fun j ↦ ¬ ∃ a ∈ A, a ∈ Set.Ico (2 * (3 : ℝ) ^ (j - 1)) (2 * (3 : ℝ) ^ j))
      calc
        (4 * exam23NormConst / 9) * ∑ i ∈ Finset.range N, exam23TailTerm (n + 3 + i) ≤
            (4 * exam23NormConst / 9) * ∑ j ∈ S, exam23TailTerm j :=
          mul_le_mul_of_nonneg_left (sum_tailTerm_le_sum_miss_intervals hcard N)
            (div_nonneg (mul_nonneg (by norm_num) exam23NormConst_pos.le) (by norm_num))
        _ = ∑ j ∈ S, (4 * exam23NormConst / 9) * exam23TailTerm j := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ S, (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23PMF j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_mem := Finset.mem_filter.mp hj
          have hj3 : 3 ≤ j := (Finset.mem_Ico.mp hj_mem.1).1
          have hno : ∀ a ∈ A,
              a ∉ Set.Ico (2 * (3 : ℝ) ^ (j - 1)) (2 * (3 : ℝ) ^ j) := by
            intro a ha hmem
            exact hj_mem.2 ⟨a, ha, hmem⟩
          have hinf :
              2 * (3 : ℝ) ^ (j - 1) ≤ Metric.infDist (exam23SupportPt j) (A : Set ℝ) :=
            (Metric.le_infDist (by simpa using hA)).mpr fun a ha ↦
              dist_exam23SupportPt_ge_of_notMem_Ico (by omega) (hno a ha)
          have hsq :
              4 * ((3 : ℝ) ^ (j - 1)) ^ 2 ≤
                (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (j - 1) by positivity]
          have h2j := three_pow_two_mul (j := j) (by omega)
          have hpmf := exam23PMF_nonneg j
          calc
            (4 * exam23NormConst / 9) * exam23TailTerm j =
                (4 * ((3 : ℝ) ^ (j - 1)) ^ 2) * exam23PMF j := by
              unfold exam23PMF
              rw [exam23RawWeight_eq_tailTerm_div, h2j]
              have hne : ((3 : ℝ) ^ (j - 1)) ^ 2 ≠ 0 := by positivity
              field_simp [hne]
            _ ≤ (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23PMF j :=
              mul_le_mul_of_nonneg_right hsq hpmf
        _ ≤ ∑' j : ℕ, (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23PMF j :=
          hsum.sum_le_tsum S (fun j _ ↦ mul_nonneg (sq_nonneg _) (exam23PMF_nonneg j))
    have htsum_le :
        (4 * exam23NormConst / 9) * (∑' i : ℕ, exam23TailTerm (n + 3 + i)) ≤
          ∑' j : ℕ, (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23PMF j := by
      have hlim := ((summable_exam23TailTerm_shift (n + 3)).hasSum.tendsto_sum_nat).const_mul
        (4 * exam23NormConst / 9)
      exact le_of_tendsto' hlim hN
    have haux :
        4 * exam23NormConst / (9 * ((n : ℝ) + 1) ^ 2 * Real.log ((n : ℝ) + 2)) =
          (4 * exam23NormConst / 9) * exam23AuxFun ((n + 3 : ℕ) : ℝ) := by
      unfold exam23AuxFun; push_cast
      have h1 : (n : ℝ) + 3 - 2 = (n : ℝ) + 1 := by ring
      have h2 : (n : ℝ) + 3 - 1 = (n : ℝ) + 2 := by ring
      rw [h1, h2]
      have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h4 : Real.log ((n : ℝ) + 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [h3, h4]
    rw [haux]
    exact (mul_le_mul_of_nonneg_left (exam23_tsum_tailTerm_ge (by omega))
      (div_nonneg (mul_nonneg (by norm_num) exam23NormConst_pos.le) (by norm_num))).trans
      htsum_le
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_n : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have hk_pos : 0 < exam23NormConst := exam23NormConst_pos
  have hcmp :
      exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2)) ≤
        4 * exam23NormConst / (9 * ((n : ℝ) + 1) ^ 2 * Real.log ((n : ℝ) + 2)) := by
    calc
      exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2)) =
          (4 * exam23NormConst) / (9 * (4 * (n : ℝ) ^ 2) * Real.log ((n : ℝ) + 2)) := by
        ring
      _ ≤ 4 * exam23NormConst / (9 * ((n : ℝ) + 1) ^ 2 * Real.log ((n : ℝ) + 2)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq_n (by norm_num)) hlog_pos.le
  exact hcmp.trans hshift_lower

/-- Upper bound on the $n$th quantization error $V_{n,2}(\nu_{\mathrm{ex}})$ in Example 4.8
(`\label{exam23}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:610–623`): for all $n \ge 1$,
$V_{n,2}(\nu_{\mathrm{ex}}) \le \frac{16 k}{9 n^2 \log(n + 1)}$. -/
theorem exam23_quantizationError_upper {n : ℕ} (hn : 1 ≤ n) :
    quantizationError exam23Measure 2 n ≤
      16 * exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1)) := by
  let B : Finset ℝ := (Finset.Ico 3 (n + 3)).image exam23SupportPt
  have hB_ne : B.Nonempty := by
    refine Finset.Nonempty.image ⟨3, ?_⟩ _
    rw [Finset.mem_Ico]; omega
  have hB_card : B.card ≤ n := by
    calc
      B.card ≤ (Finset.Ico 3 (n + 3)).card := Finset.card_image_le
      _ = n := by rw [Nat.card_Ico]; omega
  have hle_B := quantizationError_le_of_finset exam23Measure 2 hB_ne hB_card
  rw [quantizationDistortion_exam23Measure_two] at hle_B
  have hterm_le : ∀ j : ℕ,
      (Metric.infDist (exam23SupportPt j) (B : Set ℝ)) ^ 2 * exam23PMF j ≤
        if n + 3 ≤ j then (16 * exam23NormConst / 9) * exam23TailTerm j else 0 := by
    intro j
    by_cases hj : n + 3 ≤ j
    · simp only [hj, ↓reduceIte]
      obtain ⟨b₀, hb₀⟩ := hB_ne
      have hb₀_pos : 0 < b₀ := by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb₀
        unfold exam23SupportPt; positivity
      have hpt_gt : b₀ ≤ exam23SupportPt j := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb₀
        rw [Finset.mem_Ico] at hi
        unfold exam23SupportPt
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
      have hinf_le : Metric.infDist (exam23SupportPt j) (B : Set ℝ) ≤ exam23SupportPt j := by
        calc
          Metric.infDist (exam23SupportPt j) (B : Set ℝ) ≤ dist (exam23SupportPt j) b₀ :=
            Metric.infDist_le_dist_of_mem hb₀
          _ = exam23SupportPt j - b₀ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          _ ≤ exam23SupportPt j := by linarith
      have hsq :
          (Metric.infDist (exam23SupportPt j) (B : Set ℝ)) ^ 2 ≤
            (16 / 9 : ℝ) * (3 : ℝ) ^ (2 * j) := by
        have h0 := Metric.infDist_nonneg (x := exam23SupportPt j) (s := (B : Set ℝ))
        have hpt_sq : (exam23SupportPt j) ^ 2 = (16 / 9 : ℝ) * (3 : ℝ) ^ (2 * j) := by
          unfold exam23SupportPt
          rw [three_pow_two_mul (by omega)]; ring
        nlinarith
      have hpmf := exam23PMF_nonneg j
      calc
        (Metric.infDist (exam23SupportPt j) (B : Set ℝ)) ^ 2 * exam23PMF j ≤
            ((16 / 9 : ℝ) * (3 : ℝ) ^ (2 * j)) * exam23PMF j :=
          mul_le_mul_of_nonneg_right hsq hpmf
        _ = (16 * exam23NormConst / 9) * exam23TailTerm j := by
          unfold exam23PMF
          rw [exam23RawWeight_eq_tailTerm_div]
          have hne : (3 : ℝ) ^ (2 * j) ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [hne]
    · simp only [hj, ↓reduceIte]
      by_cases hj3 : 3 ≤ j
      · have hmem : exam23SupportPt j ∈ (B : Set ℝ) := by
          simp only [B, Finset.coe_image, Finset.coe_Ico, Set.mem_image, Set.mem_Ico]
          exact ⟨j, ⟨hj3, by omega⟩, rfl⟩
        rw [Metric.infDist_zero_of_mem hmem]; simp
      · unfold exam23PMF exam23RawWeight; simp [hj3]
  have hpartial : ∀ N : ℕ,
      ∑ j ∈ Finset.range N,
        (Metric.infDist (exam23SupportPt j) (B : Set ℝ)) ^ 2 * exam23PMF j ≤
        16 * exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1)) := by
    intro N
    have haux :
        16 * exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1)) =
          (16 * exam23NormConst / 9) * exam23AuxFun ((n + 2 : ℕ) : ℝ) := by
      unfold exam23AuxFun; push_cast
      have h1 : (n : ℝ) + 2 - 2 = (n : ℝ) := by ring
      have h2 : (n : ℝ) + 2 - 1 = (n : ℝ) + 1 := by ring
      rw [h1, h2]
      have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : (n : ℝ) ≠ 0 := by positivity
      have h4 : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [h3, h4]
    rw [haux]
    calc
      ∑ j ∈ Finset.range N,
          (Metric.infDist (exam23SupportPt j) (B : Set ℝ)) ^ 2 * exam23PMF j ≤
          ∑ j ∈ Finset.range (n + 3 + N),
            (Metric.infDist (exam23SupportPt j) (B : Set ℝ)) ^ 2 * exam23PMF j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun j _ _ ↦ mul_nonneg (sq_nonneg _) (exam23PMF_nonneg j))
      _ ≤ ∑ j ∈ Finset.range (n + 3 + N),
            (if n + 3 ≤ j then (16 * exam23NormConst / 9) * exam23TailTerm j else 0) :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (16 * exam23NormConst / 9) *
            ∑ i ∈ Finset.range N, exam23TailTerm (n + 2 + 1 + i) := by
        rw [Finset.sum_range_add]
        have hinit :
            (∑ j ∈ Finset.range (n + 3),
              if n + 3 ≤ j then (16 * exam23NormConst / 9) * exam23TailTerm j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hnot : ¬ (n + 3 ≤ j) := by omega
          simp [hnot]
        rw [hinit, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hge : n + 3 ≤ n + 3 + i := by omega
        have hidx : n + 3 + i = n + 2 + 1 + i := by omega
        simp [hge, hidx]
      _ ≤ (16 * exam23NormConst / 9) * exam23AuxFun ((n + 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_range_exam23TailTerm_le (by omega) N)
          (div_nonneg (mul_nonneg (by norm_num) exam23NormConst_pos.le) (by norm_num))
  exact hle_B.trans (Real.tsum_le_of_sum_range_le
    (fun j ↦ mul_nonneg (sq_nonneg _) (exam23PMF_nonneg j)) hpartial)

/-! ### 4. Quantization Dimension One and Quantization Coefficient Zero -/

/-- Example 4.8 (`\label{exam23}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:633–636`): The
$1$-dimensional quantization coefficient of order $2$ of $\nu_{\mathrm{ex}}$ exists and equals $0$.
-/
theorem exam23_hasQuantizationCoeff_zero :
    HasQuantizationCoeff exam23Measure 2 1 0 := by
  rw [hasQuantizationCoeff_iff]
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hupper_lim :
      Tendsto (fun n : ℕ ↦ (16 * exam23NormConst / 9) / Real.log ((n : ℝ) + 1))
        atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards with n
    rw [quantizationCoeffSeq_def]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (quantizationError_nonneg exam23Measure 2 n)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [quantizationCoeffSeq_apply, div_one, Real.rpow_two]
    have hup := exam23_quantizationError_upper hn
    have hpos_n : 0 < (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      positivity
    calc
      (n : ℝ) ^ 2 * quantizationError exam23Measure 2 n ≤
          (n : ℝ) ^ 2 * (16 * exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hup hpos_n.le
      _ = (16 * exam23NormConst / 9) / Real.log ((n : ℝ) + 1) := by
        have hne : (n : ℝ) ^ 2 ≠ 0 := hpos_n.ne'
        field_simp [hne]

theorem exam23_lowerQuantizationCoeff_eq_zero :
    lowerQuantizationCoeff exam23Measure 2 1 = 0 := by
  simpa using exam23_hasQuantizationCoeff_zero.lowerQuantizationCoeff_eq

theorem exam23_upperQuantizationCoeff_eq_zero :
    upperQuantizationCoeff exam23Measure 2 1 = 0 := by
  simpa using exam23_hasQuantizationCoeff_zero.upperQuantizationCoeff_eq

/-- Example 4.8 (`\label{exam23}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:624–632`): The
quantization dimension of order $2$ of $\nu_{\mathrm{ex}}$ exists and equals $1$. -/
theorem exam23_hasQuantizationDim_one :
    HasQuantizationDim exam23Measure 2 1 := by
  rw [hasQuantizationDim_iff_tendsto]
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_inv_log : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have h_loglog :
      Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog_top
    refine h.congr fun n ↦ ?_
    simp
  let c₁ : ℝ := 16 * exam23NormConst / (9 * Real.log 2)
  let L : ℕ → ℝ := fun n ↦
    1 - Real.log c₁ / (2 * Real.log (n : ℝ))
  let U : ℕ → ℝ := fun n ↦
    1 + (1 / 2 : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
      (Real.log 2 + Real.log (9 / exam23NormConst)) / (2 * Real.log (n : ℝ))
  have hL_lim : Tendsto L atTop (𝓝 1) := by
    have h1 := h_inv_log.const_mul (Real.log c₁ / 2)
    have h2 := tendsto_const_nhds (x := (1 : ℝ)).sub h1
    rw [mul_zero, sub_zero] at h2
    refine h2.congr fun n ↦ ?_
    dsimp [L]; ring
  have hU_lim : Tendsto U atTop (𝓝 1) := by
    have h1 := h_loglog.const_mul (1 / 2 : ℝ)
    have h2 := h_inv_log.const_mul ((Real.log 2 + Real.log (9 / exam23NormConst)) / 2)
    have h3 := (tendsto_const_nhds (x := (1 : ℝ)).add h1).add h2
    rw [mul_zero, add_zero, mul_zero, add_zero] at h3
    refine h3.congr fun n ↦ ?_
    dsimp [U]; ring
  have h_inv_ratio :
      Tendsto (fun n : ℕ ↦ (-Real.log (quantizationError exam23Measure 2 n)) /
        (2 * Real.log (n : ℝ))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
      dsimp [L]
      have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hlog_np1 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hlow_pos :
          0 < exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2)) := by
        have hlog_np2 : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
        have hpos_k := exam23NormConst_pos
        positivity
      have hV_pos : 0 < quantizationError exam23Measure 2 n :=
        hlow_pos.trans_le (exam23_quantizationError_lower (by omega))
      have hc₁_pos : 0 < c₁ := by
        dsimp [c₁]
        have hpos_k := exam23NormConst_pos
        positivity
      have hV_le : quantizationError exam23Measure 2 n ≤ c₁ / (n : ℝ) ^ 2 := by
        calc
          quantizationError exam23Measure 2 n ≤
              16 * exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1)) :=
            exam23_quantizationError_upper (by omega)
          _ ≤ 16 * exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (by norm_num) exam23NormConst_pos.le)
              (by positivity) (mul_le_mul_of_nonneg_left hlog_np1 (by positivity))
          _ = c₁ / (n : ℝ) ^ 2 := by
            dsimp [c₁]; ring
      have hlog_V :
          2 * Real.log (n : ℝ) - Real.log c₁ ≤
            -Real.log (quantizationError exam23Measure 2 n) := by
        have h1 := Real.log_le_log hV_pos hV_le
        rw [Real.log_div hc₁_pos.ne' (by positivity), Real.log_pow] at h1
        push_cast at h1; linarith
      have hdiv := (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * Real.log (n : ℝ))).mpr
        hlog_V
      have halg :
          (2 * Real.log (n : ℝ) - Real.log c₁) / (2 * Real.log (n : ℝ)) =
            1 - Real.log c₁ / (2 * Real.log (n : ℝ)) := by
        rw [sub_div, div_self (by positivity)]
      linarith
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
      dsimp [U]
      have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hlog_np2_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
      have hlow := exam23_quantizationError_lower (n := n) (by omega)
      have hlow_pos :
          0 < exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2)) := by
        have hk := exam23NormConst_pos; positivity
      have hlog_V :
          -Real.log (quantizationError exam23Measure 2 n) ≤
            Real.log (9 / exam23NormConst) + 2 * Real.log (n : ℝ) +
              Real.log (Real.log ((n : ℝ) + 2)) := by
        have h1 := Real.log_le_log hlow_pos hlow
        have hk := exam23NormConst_pos
        have hrew :
            exam23NormConst / (9 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2)) =
              ((9 / exam23NormConst) * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2))⁻¹ := by
          field_simp [hk.ne']
        rw [hrew, Real.log_inv, Real.log_mul (by positivity) hlog_np2_pos.ne',
          Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
        push_cast at h1; linarith
      have h_np2 : Real.log (Real.log ((n : ℝ) + 2)) ≤
          Real.log 2 + Real.log (Real.log (n : ℝ)) := by
        have hle_sq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
        have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
          have h2 := Real.log_le_log (by positivity) hle_sq
          rw [Real.log_pow] at h2; push_cast at h2; exact h2
        have hmul := Real.log_mul (x := (2 : ℝ)) (y := Real.log (n : ℝ))
          two_ne_zero hlog_n_pos.ne'
        rw [← hmul]
        exact Real.log_le_log hlog_np2_pos hlog_le
      have hnum :
          -Real.log (quantizationError exam23Measure 2 n) ≤
            2 * Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) +
              (Real.log 2 + Real.log (9 / exam23NormConst)) := by
        linarith
      have hdiv := (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * Real.log (n : ℝ))).mpr
        hnum
      have halg :
          (2 * Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) +
            (Real.log 2 + Real.log (9 / exam23NormConst))) / (2 * Real.log (n : ℝ)) =
            1 + (1 / 2 : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
              (Real.log 2 + Real.log (9 / exam23NormConst)) / (2 * Real.log (n : ℝ)) := by
        field_simp [hlog_n_pos.ne']
      linarith
  have h_inv := h_inv_ratio.inv₀ one_ne_zero
  rw [inv_one] at h_inv
  refine h_inv.congr' ?_
  filter_upwards with n
  simp [quantizationDimRatio_apply]

theorem exam23_quantizationDim_eq_one :
    quantizationDim exam23Measure 2 = 1 :=
  exam23_hasQuantizationDim_one.quantizationDim_eq

theorem exam23_lowerQuantizationDim_eq_one :
    lowerQuantizationDim exam23Measure 2 = 1 := by
  simpa using exam23_hasQuantizationDim_one.lowerQuantizationDim_eq

theorem exam23_upperQuantizationDim_eq_one :
    upperQuantizationDim exam23Measure 2 = 1 := by
  simpa using exam23_hasQuantizationDim_one.upperQuantizationDim_eq

/-- Remark 4.9 (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:639–641`): The converse of Remark
1.1 is false — there exists a Borel probability measure $\nu$ on $\mathbb{R}$
(`exam23Measure`) whose quantization dimension of order $2$ exists and equals $\kappa = 1 > 0$, yet
its $\kappa$-dimensional quantization coefficient of order $2$ is $0$ (not positive). -/
theorem remark_converse_rem24_false :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      HasQuantizationDim ν 2 1 ∧ HasQuantizationCoeff ν 2 1 0 ∧
        lowerQuantizationCoeff ν 2 1 = 0 ∧ upperQuantizationCoeff ν 2 1 = 0 :=
  ⟨exam23Measure, isProbabilityMeasure_exam23Measure, exam23_hasQuantizationDim_one,
    exam23_hasQuantizationCoeff_zero, exam23_lowerQuantizationCoeff_eq_zero,
    exam23_upperQuantizationCoeff_eq_zero⟩

/-! ### 5. Disproof for the Literal 3^j Denominator (`v2 TeX:585, 589`) -/

/-- Literal unnormalized weight
$\frac{2(j-1)\log(j-1) + (j-2)}{3^j (j-1)(j-2)^3 \log^2(j-1)}$ for $j \ge 3$ printed in the
definition of the probability mass function in Example 4.8 (with $3^j$ in place of $3^{2j}$). -/
noncomputable def exam23LiteralRawWeight (j : ℕ) : ℝ :=
  if 3 ≤ j then
    (2 * ((j : ℝ) - 1) * Real.log ((j : ℝ) - 1) + ((j : ℝ) - 2)) /
      ((3 : ℝ) ^ j * ((j : ℝ) - 1) * ((j : ℝ) - 2) ^ 3 * (Real.log ((j : ℝ) - 1)) ^ 2)
  else 0

theorem exam23LiteralRawWeight_def (j : ℕ) :
    exam23LiteralRawWeight j =
      if 3 ≤ j then
        (2 * ((j : ℝ) - 1) * Real.log ((j : ℝ) - 1) + ((j : ℝ) - 2)) /
          ((3 : ℝ) ^ j * ((j : ℝ) - 1) * ((j : ℝ) - 2) ^ 3 *
            (Real.log ((j : ℝ) - 1)) ^ 2)
      else 0 := by rfl

theorem exam23LiteralRawWeight_eq_tailTerm_div (j : ℕ) :
    exam23LiteralRawWeight j = exam23TailTerm j / (3 : ℝ) ^ j := by
  unfold exam23LiteralRawWeight exam23TailTerm
  split_ifs with hj
  · rw [div_div]; congr 1; ring
  · simp

theorem exam23LiteralRawWeight_nonneg (j : ℕ) : 0 ≤ exam23LiteralRawWeight j := by
  rw [exam23LiteralRawWeight_eq_tailTerm_div]
  exact div_nonneg (exam23TailTerm_nonneg j) (by positivity)

theorem exam23LiteralRawWeight_pos {j : ℕ} (hj : 3 ≤ j) : 0 < exam23LiteralRawWeight j := by
  rw [exam23LiteralRawWeight_eq_tailTerm_div]
  exact div_pos (exam23TailTerm_pos hj) (by positivity)

theorem summable_exam23LiteralRawWeight : Summable exam23LiteralRawWeight := by
  refine Summable.of_nonneg_of_le exam23LiteralRawWeight_nonneg (fun j ↦ ?_)
    summable_exam23TailTerm
  rw [exam23LiteralRawWeight_eq_tailTerm_div]
  exact div_le_self (exam23TailTerm_nonneg j) (one_le_pow₀ (by norm_num))

theorem tsum_exam23LiteralRawWeight_pos : 0 < ∑' j : ℕ, exam23LiteralRawWeight j := by
  calc
    0 < exam23LiteralRawWeight 3 := exam23LiteralRawWeight_pos le_rfl
    _ ≤ ∑' j : ℕ, exam23LiteralRawWeight j :=
      summable_exam23LiteralRawWeight.le_tsum 3 (fun j _ ↦ exam23LiteralRawWeight_nonneg j)

/-- Normalizing constant for the literal $3^j$-denominator mass function in Example 4.8. -/
noncomputable def exam23LiteralNormConst : ℝ :=
  (∑' j : ℕ, exam23LiteralRawWeight j)⁻¹

theorem exam23LiteralNormConst_def :
    exam23LiteralNormConst = (∑' j : ℕ, exam23LiteralRawWeight j)⁻¹ := by rfl

theorem exam23LiteralNormConst_pos : 0 < exam23LiteralNormConst :=
  inv_pos.mpr tsum_exam23LiteralRawWeight_pos

/-- Literal probability mass function $f_{\mathrm{lit}}(a_j)$ using the printed $3^j$
denominator in Example 4.8. -/
noncomputable def exam23LiteralPMF (j : ℕ) : ℝ :=
  exam23LiteralNormConst * exam23LiteralRawWeight j

theorem exam23LiteralPMF_def (j : ℕ) :
    exam23LiteralPMF j = exam23LiteralNormConst * exam23LiteralRawWeight j := by rfl

theorem exam23LiteralPMF_nonneg (j : ℕ) : 0 ≤ exam23LiteralPMF j :=
  mul_nonneg exam23LiteralNormConst_pos.le (exam23LiteralRawWeight_nonneg j)

theorem summable_exam23LiteralPMF : Summable exam23LiteralPMF :=
  summable_exam23LiteralRawWeight.mul_left exam23LiteralNormConst

theorem tsum_exam23LiteralPMF : (∑' j : ℕ, exam23LiteralPMF j) = 1 := by
  unfold exam23LiteralPMF exam23LiteralNormConst
  rw [tsum_mul_left, inv_mul_cancel₀ tsum_exam23LiteralRawWeight_pos.ne']

/-- Borel probability measure $\nu_{\mathrm{lit}} = \sum_{j=3}^\infty f_{\mathrm{lit}}(a_j)
\delta_{a_j}$ on $\mathbb{R}$ corresponding to the literal $3^j$ denominator in Example 4.8. -/
noncomputable def exam23LiteralMeasure : Measure ℝ :=
  Measure.sum (fun j : ℕ ↦
    ENNReal.ofReal (exam23LiteralPMF j) • Measure.dirac (exam23SupportPt j))

theorem exam23LiteralMeasure_def :
    exam23LiteralMeasure =
      Measure.sum (fun j : ℕ ↦
        ENNReal.ofReal (exam23LiteralPMF j) • Measure.dirac (exam23SupportPt j)) := by rfl

/-- The literal $3^j$-denominator distribution `exam23LiteralMeasure` is a probability measure on
$\mathbb{R}$. -/
instance isProbabilityMeasure_exam23LiteralMeasure :
    IsProbabilityMeasure exam23LiteralMeasure where
  measure_univ := by
    unfold exam23LiteralMeasure
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg exam23LiteralPMF_nonneg summable_exam23LiteralPMF,
      tsum_exam23LiteralPMF, ENNReal.ofReal_one]

private theorem pow_six_le_three_pow_sub_two {j : ℕ} (hj : 18 ≤ j) :
    (j : ℝ) ^ 6 ≤ (3 : ℝ) ^ (j - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 18 := ⟨j - 18, by omega⟩
  have hsub : k + 18 - 2 = k + 16 := by omega
  rw [hsub]
  clear hj hsub
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hlin : ((k + 1 + 18 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) * ((k + 18 : ℕ) : ℝ) := by
      push_cast; linarith
    have hpow6 : ((k + 1 + 18 : ℕ) : ℝ) ^ 6 ≤ 3 * ((k + 18 : ℕ) : ℝ) ^ 6 := by
      calc
        ((k + 1 + 18 : ℕ) : ℝ) ^ 6 ≤ ((6 / 5 : ℝ) * ((k + 18 : ℕ) : ℝ)) ^ 6 :=
          pow_le_pow_left₀ (by positivity) hlin 6
        _ = (6 / 5 : ℝ) ^ 6 * ((k + 18 : ℕ) : ℝ) ^ 6 := by ring
        _ ≤ 3 * ((k + 18 : ℕ) : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc
      ((k + 1 + 18 : ℕ) : ℝ) ^ 6 ≤ 3 * ((k + 18 : ℕ) : ℝ) ^ 6 := hpow6
      _ ≤ 3 * (3 : ℝ) ^ (k + 16) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (3 : ℝ) ^ (k + 1 + 16) := by
        rw [show k + 1 + 16 = (k + 16) + 1 by omega, pow_succ' (3 : ℝ) (k + 16)]

private theorem inv_pow_six_le_exam23TailTerm {j : ℕ} (hj : 3 ≤ j) :
    1 / (j : ℝ) ^ 6 ≤ exam23TailTerm j := by
  unfold exam23TailTerm
  simp only [hj, ↓reduceIte]
  have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj2_pos : 0 < (j : ℝ) - 2 := by linarith
  have hj1_pos : 0 < (j : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((j : ℝ) - 1) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((j : ℝ) - 1) ≤ (j : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hj1_pos
    linarith
  have hnum :
      1 ≤ 2 * ((j : ℝ) - 1) * Real.log ((j : ℝ) - 1) + ((j : ℝ) - 2) := by
    have h2 : 0 ≤ 2 * ((j : ℝ) - 1) * Real.log ((j : ℝ) - 1) := by positivity
    linarith
  have hden :
      ((j : ℝ) - 1) * ((j : ℝ) - 2) ^ 3 * (Real.log ((j : ℝ) - 1)) ^ 2 ≤
        (j : ℝ) ^ 6 := by
    have hp3 : ((j : ℝ) - 2) ^ 3 ≤ (j : ℝ) ^ 3 :=
      pow_le_pow_left₀ hj2_pos.le (by linarith) 3
    have hp2 : (Real.log ((j : ℝ) - 1)) ^ 2 ≤ (j : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 2
    calc
      ((j : ℝ) - 1) * ((j : ℝ) - 2) ^ 3 * (Real.log ((j : ℝ) - 1)) ^ 2 ≤
          (j : ℝ) * (j : ℝ) ^ 3 * (j : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul (by linarith) hp3 (by positivity) (by positivity))
          hp2 (by positivity) (by positivity)
      _ = (j : ℝ) ^ 6 := by ring
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

private theorem exam23LiteralNormConst_le_sq_mul_literalPMF {j : ℕ} (hj : 18 ≤ j) :
    exam23LiteralNormConst ≤ ((3 : ℝ) ^ (j - 1)) ^ 2 * exam23LiteralPMF j := by
  have hpow6 : (j : ℝ) ^ 6 ≤ (3 : ℝ) ^ (j - 2) := pow_six_le_three_pow_sub_two hj
  have htail : 1 / (j : ℝ) ^ 6 ≤ exam23TailTerm j :=
    inv_pow_six_le_exam23TailTerm (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) ^ 6 := by
    have : (18 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    positivity
  have hprod : 1 ≤ (3 : ℝ) ^ (j - 2) * exam23TailTerm j := by
    calc
      (1 : ℝ) = (j : ℝ) ^ 6 * (1 / (j : ℝ) ^ 6) := by field_simp [hj_pos.ne']
      _ ≤ (3 : ℝ) ^ (j - 2) * exam23TailTerm j :=
        mul_le_mul hpow6 htail (by positivity) (by positivity)
  have hexp : ((3 : ℝ) ^ (j - 1)) ^ 2 = (3 : ℝ) ^ j * (3 : ℝ) ^ (j - 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have heq :
      ((3 : ℝ) ^ (j - 1)) ^ 2 * exam23LiteralPMF j =
        exam23LiteralNormConst * ((3 : ℝ) ^ (j - 2) * exam23TailTerm j) := by
    unfold exam23LiteralPMF
    rw [exam23LiteralRawWeight_eq_tailTerm_div, hexp]
    have hne : (3 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]
  rw [heq]
  exact le_mul_of_one_le_right exam23LiteralNormConst_pos.le hprod

/-- Disproof for the literal $3^j$ denominator printed in Example 4.8 (`\label{exam23}`,
`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:585, 589`): although `exam23LiteralMeasure` is a valid
Borel probability measure on $\mathbb{R}$, for every finite nonempty codebook $A \subseteq
\mathbb{R}$, the squared distortion Lebesgue integral diverges to $+\infty$. -/
theorem exam23LiteralMeasure_lintegral_infDist_sq_eq_top (A : Finset ℝ) (hA : A.Nonempty) :
    ∫⁻ x, ENNReal.ofReal ((Metric.infDist x (A : Set ℝ)) ^ (2 : ℝ))
      ∂exam23LiteralMeasure = ⊤ := by
  have hlint :
      ∫⁻ x, ENNReal.ofReal ((Metric.infDist x (A : Set ℝ)) ^ (2 : ℝ))
          ∂exam23LiteralMeasure =
        ∑' j : ℕ, ENNReal.ofReal
          ((Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23LiteralPMF j) := by
    rw [exam23LiteralMeasure_def, MeasureTheory.lintegral_sum_measure]
    refine tsum_congr fun j ↦ ?_
    rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac, smul_eq_mul,
      ← ENNReal.ofReal_mul (exam23LiteralPMF_nonneg j), Real.rpow_two, mul_comm]
  rw [hlint]
  have hpow_top : Tendsto (fun j : ℕ ↦ (3 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hpow_top.eventually_gt_atTop (A.max' hA))
  let J : ℕ := max (J₁ + 1) 18
  have hle_term : ∀ j : ℕ, J ≤ j →
      exam23LiteralNormConst ≤
        (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23LiteralPMF j := by
    intro j hj
    have hjJ₁ : J₁ ≤ j - 1 := by omega
    have hj18 : 18 ≤ j := (le_max_right (J₁ + 1) 18).trans hj
    have hlt_pow : A.max' hA < (3 : ℝ) ^ (j - 1) := hJ₁ (j - 1) hjJ₁
    have hno : ∀ a ∈ A, a ∉ Set.Ico (2 * (3 : ℝ) ^ (j - 1)) (2 * (3 : ℝ) ^ j) := by
      intro a ha hmem
      have ha_le : a ≤ A.max' hA := Finset.le_max' A a ha
      have hpow_nonneg : (0 : ℝ) ≤ (3 : ℝ) ^ (j - 1) := by positivity
      linarith [hmem.1]
    have hinf : (3 : ℝ) ^ (j - 1) ≤ Metric.infDist (exam23SupportPt j) (A : Set ℝ) := by
      refine (Metric.le_infDist (by simpa using hA)).mpr fun a ha ↦ ?_
      have hdist := dist_exam23SupportPt_ge_of_notMem_Ico (by omega) (hno a ha)
      have hpow_nonneg : (0 : ℝ) ≤ (3 : ℝ) ^ (j - 1) := by positivity
      linarith
    have hsq :
        ((3 : ℝ) ^ (j - 1)) ^ 2 ≤
          (Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (j - 1) by positivity]
    exact (exam23LiteralNormConst_le_sq_mul_literalPMF hj18).trans
      (mul_le_mul_of_nonneg_right hsq (exam23LiteralPMF_nonneg j))
  by_contra h_ne_top
  have hc_ne : ENNReal.ofReal exam23LiteralNormConst ≠ 0 :=
    (ENNReal.ofReal_pos.mpr exam23LiteralNormConst_pos).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hc_ne h_ne_top
  let S : Finset ℕ := Finset.Ico J (J + N)
  have hS_le :
      (N : ENNReal) * ENNReal.ofReal exam23LiteralNormConst ≤
        ∑' j : ℕ, ENNReal.ofReal
          ((Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23LiteralPMF j) := by
    calc
      (N : ENNReal) * ENNReal.ofReal exam23LiteralNormConst =
          ∑ _j ∈ S, ENNReal.ofReal exam23LiteralNormConst := by
        rw [Finset.sum_const, Nat.card_Ico, show J + N - J = N by omega, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, ENNReal.ofReal
            ((Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23LiteralPMF j) :=
        Finset.sum_le_sum fun j hj ↦
          ENNReal.ofReal_le_ofReal (hle_term j (Finset.mem_Ico.mp hj).1)
      _ ≤ ∑' j : ℕ, ENNReal.ofReal
            ((Metric.infDist (exam23SupportPt j) (A : Set ℝ)) ^ 2 * exam23LiteralPMF j) :=
        sum_le_tsum S
  exact absurd hN (not_lt_of_ge hS_le)

/-- For every finite nonempty codebook $A \subseteq \mathbb{R}$, the squared distance function
$x \mapsto \mathrm{dist}(x, A)^2$ is not integrable with respect to `exam23LiteralMeasure`. -/
theorem not_integrable_infDist_sq_exam23LiteralMeasure (A : Finset ℝ) (hA : A.Nonempty) :
    ¬ Integrable (fun x : ℝ ↦ (Metric.infDist x (A : Set ℝ)) ^ (2 : ℝ))
      exam23LiteralMeasure := by
  intro hInt
  have hfin := (hasFiniteIntegral_iff_eNorm.mp hInt.hasFiniteIntegral)
  have hcongr :
      (∫⁻ x : ℝ, ‖(Metric.infDist x (A : Set ℝ)) ^ (2 : ℝ)‖ₑ ∂exam23LiteralMeasure) =
        ∫⁻ x : ℝ, ENNReal.ofReal ((Metric.infDist x (A : Set ℝ)) ^ (2 : ℝ))
          ∂exam23LiteralMeasure :=
    lintegral_congr fun x ↦
      Real.eNorm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg 2)
  rw [hcongr, exam23LiteralMeasure_lintegral_infDist_sq_eq_top A hA] at hfin
  exact lt_irrefl ⊤ hfin

end Papers.arxiv_2503_11105
end
