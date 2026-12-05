module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2501_05853.StieltjesFractions

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Infinite Resolvent Convergence, Series Criteria Bridge, and Stieltjes Indeterminacy

This module builds on `Papers.arxiv-2501.05853.StieltjesFractions` to formalize the full-problem
convergence and indeterminacy theory of `arXiv:2501.05853v1`:

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `summable_jPoly_eval_zero_sq_div_bTilde_of_summable_atoms`,
  `summable_mConst_of_summable_jPolyP`: equivalence and comparison bridge via Seidel–Stern
  contraction between the J-fraction series criterion `\eqref{20.3.eert_2}` and the S-fraction
  atom summability criterion `\eqref{20.3.20}`.
* `resolventMatrixInf`, `tendsto_resolventMatrix_even_inf`, `det_resolventMatrixInf`,
  `tendsto_evenSFraction_inf`: locally uniform exponential product bounds on $W_{2N}(w)$,
  entrywise convergence $W_{2N}(w) \to W_\infty^+(w)$ with $\det W_\infty^+(w) = 1$, and
  fractional-linear convergence of even S-fractions (`\eqref{20.3.19x_1}`, `\eqref{20.4.19x_1x2}`,
  `\eqref{20.4.19x_1}`).
* `evenConvergentNeg`, `oddConvergentNeg`, `evenConvergentInfNeg`, `oddConvergentInfNeg`,
  `stieltjes_indeterminate_iff_series_summable`, `jFraction_convergent_eq_evenSFraction_convergent`,
  `tendsto_jFraction_infty_inf`: Stieltjes's negative-real-axis indeterminacy characterization
  (`\eqref{20.3.20}`, `\eqref{20.4.29}`) and infinite contracted J-fraction convergence
  (`\eqref{20.3.eert_1}`).

## Source correspondence

* `\eqref{20.3.eert_2}`, `\eqref{20.3.20}` —
  `summable_jPoly_eval_zero_sq_div_bTilde_of_summable_atoms`, `summable_mConst_of_summable_jPolyP`
* `\eqref{20.3.19x_1}`, `\eqref{20.4.19x_1x2}`, `\eqref{20.4.19x_1}` — `resolventMatrixInf`,
  `tendsto_resolventMatrix_even_inf`, `det_resolventMatrixInf`, `tendsto_evenSFraction_inf`
* `\eqref{20.3.20}`, `\eqref{20.4.29}` — `evenConvergentInfNeg`, `oddConvergentInfNeg`,
  `stieltjes_indeterminate_iff_series_summable`
* `\eqref{20.3.eert_1}` — `jFraction_convergent_eq_evenSFraction_convergent`,
  `tendsto_jFraction_infty_inf`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open scoped OnePoint Topology
open Filter Matrix Polynomial

/-! ### 1. Series Criteria Bridge via Seidel–Stern Contraction -/

/-- Norm-squared reformulation of `jPolyP_eval_zero_sq_div_bTilde`:
$\frac{|P_i(0)|^2}{\tilde{b}_i} = m_{i+1}$. -/
theorem jPolyP_eval_zero_abs_sq_div_bTilde {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (i : ℕ) :
    |(jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0| ^ 2 /
        bTilde mConst lConst i = mConst (i + 1) := by
  rw [sq_abs]
  exact jPolyP_eval_zero_sq_div_bTilde hml i

/-- Norm-squared reformulation of `jPolyQ_eval_zero_sq_div_bTilde`:
$\frac{|Q_i(0)|^2}{\tilde{b}_i} = m_{i+1} (\sum_{r=1}^i l_r)^2$. -/
theorem jPolyQ_eval_zero_abs_sq_div_bTilde {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (i : ℕ) :
    |(jPolyQ (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0| ^ 2 /
        bTilde mConst lConst i =
      mConst (i + 1) * (∑ r ∈ Finset.Icc 1 i, lConst r) ^ 2 := by
  rw [sq_abs]
  exact jPolyQ_eval_zero_sq_div_bTilde hml i

/-- Exact equivalence between summability of $\frac{|P_i(0)|^2}{\tilde{b}_i}$ and summability
of the S-fraction atom sequence $m_{j+1}$. -/
theorem summable_jPolyP_eval_zero_sq_div_bTilde_iff {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) :
    Summable (fun i ↦
        |(jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0| ^ 2 /
          bTilde mConst lConst i) ↔
      Summable (fun j ↦ mConst (j + 1)) := by
  simp_rw [jPolyP_eval_zero_abs_sq_div_bTilde hml]

/-- Sharpness / converse direction for $P_i(0)$: summability of
$\frac{|P_i(0)|^2}{\tilde{b}_i}$ implies summability of $m_{j+1}$. -/
theorem summable_mConst_of_summable_jPolyP {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0)
    (hsum : Summable (fun i ↦
      |(jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0| ^ 2 /
        bTilde mConst lConst i)) :
    Summable (fun j ↦ mConst (j + 1)) :=
  (summable_jPolyP_eval_zero_sq_div_bTilde_iff hml).mp hsum

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (i : ℕ) :
    ∑ r ∈ Finset.Icc 1 i, f r = ∑ j ∈ Finset.range i, f (j + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hIcc : Finset.Icc 1 (i + 1) = Insert.insert (i + 1) (Finset.Icc 1 i) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

/-- If both positive atom sequences $m_{j+1}$ and $l_{j+1}$ are summable, then
$m_{i+1} (\sum_{r=1}^i l_r)^2$ is summable. -/
theorem summable_mConst_mul_partialSum_lConst_sq_of_summable {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) :
    Summable (fun i ↦ mConst (i + 1) * (∑ r ∈ Finset.Icc 1 i, lConst r) ^ 2) := by
  set L : ℝ := ∑' j, lConst (j + 1)
  have hL_nonneg : 0 ≤ L := tsum_nonneg fun j ↦ (hpos (j + 1) (by omega)).2.le
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hm_sum.mul_left (L ^ 2))
  · exact mul_nonneg (hpos (i + 1) (by omega)).1.le (sq_nonneg _)
  · have hpart_nonneg : 0 ≤ ∑ r ∈ Finset.Icc 1 i, lConst r :=
      Finset.sum_nonneg fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).2.le
    have hpart_le : ∑ r ∈ Finset.Icc 1 i, lConst r ≤ L := by
      rw [sum_Icc_one_eq_sum_range]
      exact hl_sum.sum_le_tsum (Finset.range i) fun j _ ↦ (hpos (j + 1) (by omega)).2.le
    have hsq_le : (∑ r ∈ Finset.Icc 1 i, lConst r) ^ 2 ≤ L ^ 2 := by nlinarith
    calc
      mConst (i + 1) * (∑ r ∈ Finset.Icc 1 i, lConst r) ^ 2 ≤
          mConst (i + 1) * L ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (hpos (i + 1) (by omega)).1.le
      _ = L ^ 2 * mConst (i + 1) := mul_comm _ _

/-- Series criteria bridge (`\eqref{20.3.20}` $\Rightarrow$ `\eqref{20.3.eert_2}`): for positive
constant S-fraction atoms $m_j, l_j$, summability of both $\sum m_{j+1}$ and $\sum l_{j+1}$
implies summability of both J-fraction series $\sum \frac{|P_i(0)|^2}{\tilde{b}_i}$ and
$\sum \frac{|Q_i(0)|^2}{\tilde{b}_i}$. -/
theorem summable_jPoly_eval_zero_sq_div_bTilde_of_summable_atoms {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) :
    Summable (fun i ↦
        |(jPolyP (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0| ^ 2 /
          bTilde mConst lConst i) ∧
      Summable (fun i ↦
        |(jPolyQ (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0| ^ 2 /
          bTilde mConst lConst i) := by
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  refine ⟨(summable_jPolyP_eval_zero_sq_div_bTilde_iff hml).mpr hm_sum, ?_⟩
  simp_rw [jPolyQ_eval_zero_abs_sq_div_bTilde hml]
  exact summable_mConst_mul_partialSum_lConst_sq_of_summable hpos hm_sum hl_sum

/-- Summability of $\frac{|Q_i(0)|^2}{\tilde{b}_i}$ for positive atoms also implies summability
of $m_{j+1}$. -/
theorem summable_mConst_of_summable_jPolyQ {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j)
    (hsum : Summable (fun i ↦
      |(jPolyQ (contractedJA mConst lConst) (contractedJB mConst lConst) i).eval 0| ^ 2 /
        bTilde mConst lConst i)) :
    Summable (fun j ↦ mConst (j + 1)) := by
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  simp_rw [jPolyQ_eval_zero_abs_sq_div_bTilde hml] at hsum
  have hl1 : 0 < lConst 1 := (hpos 1 le_rfl).2
  have hsum_shift :
      Summable (fun k ↦ mConst (k + 2) * (∑ r ∈ Finset.Icc 1 (k + 1), lConst r) ^ 2) :=
    (summable_nat_add_iff 1).mpr hsum
  have hm_shift : Summable (fun k ↦ mConst (k + 2)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ (hpos (k + 2) (by omega)).1.le) (fun k ↦ ?_)
      (hsum_shift.mul_left ((lConst 1 ^ 2)⁻¹))
    have hle_sum : lConst 1 ≤ ∑ r ∈ Finset.Icc 1 (k + 1), lConst r :=
      Finset.single_le_sum (fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).2.le) (by simp)
    have hsq : lConst 1 ^ 2 ≤ (∑ r ∈ Finset.Icc 1 (k + 1), lConst r) ^ 2 := by nlinarith
    have hm_nonneg : 0 ≤ mConst (k + 2) := (hpos (k + 2) (by omega)).1.le
    calc
      mConst (k + 2) = (lConst 1 ^ 2)⁻¹ * (mConst (k + 2) * lConst 1 ^ 2) := by
        field_simp [hl1.ne']
      _ ≤ (lConst 1 ^ 2)⁻¹ *
            (mConst (k + 2) * (∑ r ∈ Finset.Icc 1 (k + 1), lConst r) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hm_nonneg)
          (inv_nonneg.mpr (sq_nonneg _))
  exact (summable_nat_add_iff 1).mp hm_shift

/-! ### 2. Infinite Resolvent Matrix Convergence $W_{2N}(w) \to W_\infty^+(w)$ -/

/-- Step-perturbation radius $R m_j + l_j + R m_j l_j$ controlling the `j`-th even step
$M_j(w) L_j(w) - I_2$ on the disc `‖w‖ ≤ R`. -/
def resolventStepRadius (mConst lConst : ℕ → ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  R * mConst j + lConst j + R * mConst j * lConst j

/-- Defining formula for `resolventStepRadius`. -/
theorem resolventStepRadius_def (mConst lConst : ℕ → ℝ) (R : ℝ) (j : ℕ) :
    resolventStepRadius mConst lConst R j = R * mConst j + lConst j + R * mConst j * lConst j := by
  simp only [resolventStepRadius]

/-- Nonnegativity of `resolventStepRadius` for `0 ≤ R` and nonnegative atoms. -/
theorem resolventStepRadius_nonneg {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j) {R : ℝ} (hR : 0 ≤ R) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ resolventStepRadius mConst lConst R j := by
  have hm := (hnonneg j hj).1
  have hl := (hnonneg j hj).2
  unfold resolventStepRadius
  positivity

/-- Summability of `resolventStepRadius mConst lConst R (j + 1)` when `mConst (j + 1)` and
`lConst (j + 1)` are summable. -/
theorem summable_resolventStepRadius {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1)))
    {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun j ↦ resolventStepRadius mConst lConst R (j + 1)) := by
  set L : ℝ := ∑' j, lConst (j + 1)
  have hprod : Summable (fun j ↦ R * mConst (j + 1) * lConst (j + 1)) := by
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (hm_sum.mul_left (R * L))
    · have hm := (hnonneg (j + 1) (by omega)).1
      have hl := (hnonneg (j + 1) (by omega)).2
      positivity
    · have hm := (hnonneg (j + 1) (by omega)).1
      have hl_le : lConst (j + 1) ≤ L :=
        hl_sum.le_tsum j fun k _ ↦ (hnonneg (k + 1) (by omega)).2
      calc
        R * mConst (j + 1) * lConst (j + 1) ≤ R * mConst (j + 1) * L :=
          mul_le_mul_of_nonneg_left hl_le (mul_nonneg hR hm)
        _ = R * L * mConst (j + 1) := by ring
  exact ((hm_sum.mul_left R).add hl_sum).add hprod

private lemma norm_resolventMatrix_step_diff_le {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j) {R : ℝ} (hR : 0 ≤ R)
    {w : ℂ} (hw : ‖w‖ ≤ R) (N : ℕ) {B : ℝ} (hB_nonneg : 0 ≤ B)
    (hB : ∀ r c : Fin 2,
      ‖resolventMatrix (fun j ↦ Polynomial.C (mConst j))
        (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c‖ ≤ B) (r c : Fin 2) :
    ‖resolventMatrix (fun j ↦ Polynomial.C (mConst j))
        (fun j ↦ Polynomial.C (lConst j)) (2 * (N + 1)) w r c -
      resolventMatrix (fun j ↦ Polynomial.C (mConst j))
        (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c‖ ≤
      2 * resolventStepRadius mConst lConst R (N + 1) * B := by
  let m := fun j ↦ Polynomial.C (mConst j)
  let l := fun j ↦ Polynomial.C (lConst j)
  have hm : 0 ≤ mConst (N + 1) := (hnonneg (N + 1) (by omega)).1
  have hl : 0 ≤ lConst (N + 1) := (hnonneg (N + 1) (by omega)).2
  have hstep : resolventMatrix m l (2 * (N + 1)) w =
      resolventMatrix m l (2 * N) w * (stepMatrixM (m (N + 1)) w * stepMatrixL (l (N + 1)) w) := by
    rw [show 2 * (N + 1) = 2 * N + 2 by omega, resolventMatrix_two_mul_add_two,
      resolventMatrix_two_mul_add_one, Matrix.mul_assoc]
  rw [hstep]
  have h1 : ‖resolventMatrix m l (2 * N) w r 1‖ ≤ B := hB r 1
  have h0 : ‖resolventMatrix m l (2 * N) w r 0‖ ≤ B := hB r 0
  have hprod : ‖resolventMatrix m l (2 * N) w r 1‖ * mConst (N + 1) ≤ B * mConst (N + 1) :=
    mul_le_mul_of_nonneg_right h1 hm
  have hwm : ‖w‖ * (‖resolventMatrix m l (2 * N) w r 1‖ * mConst (N + 1)) ≤
      R * (B * mConst (N + 1)) :=
    mul_le_mul hw hprod (mul_nonneg (norm_nonneg _) hm) hR
  fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hentry : (resolventMatrix m l (2 * N) w *
        (stepMatrixM (m (N + 1)) w * stepMatrixL (l (N + 1)) w)) r 0 -
        resolventMatrix m l (2 * N) w r 0 =
        -w * (mConst (N + 1) : ℂ) * resolventMatrix m l (2 * N) w r 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, stepMatrixM_def, stepMatrixL_def, m, l]; ring
    change ‖(resolventMatrix m l (2 * N) w *
        (stepMatrixM (m (N + 1)) w * stepMatrixL (l (N + 1)) w)) r 0 -
      resolventMatrix m l (2 * N) w r 0‖ ≤ 2 * resolventStepRadius mConst lConst R (N + 1) * B
    rw [hentry, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hm]
    have hle1 : ‖w‖ * mConst (N + 1) * ‖resolventMatrix m l (2 * N) w r 1‖ ≤
        R * mConst (N + 1) * B := by nlinarith
    have hrad0 : R * mConst (N + 1) ≤ 2 * resolventStepRadius mConst lConst R (N + 1) := by
      unfold resolventStepRadius; nlinarith [mul_nonneg (mul_nonneg hR hm) hl]
    have hle2 : R * mConst (N + 1) * B ≤
        2 * resolventStepRadius mConst lConst R (N + 1) * B :=
      mul_le_mul_of_nonneg_right hrad0 hB_nonneg
    exact hle1.trans hle2
  · have hentry : (resolventMatrix m l (2 * N) w *
        (stepMatrixM (m (N + 1)) w * stepMatrixL (l (N + 1)) w)) r 1 -
        resolventMatrix m l (2 * N) w r 1 =
        (lConst (N + 1) : ℂ) * resolventMatrix m l (2 * N) w r 0 -
          w * (mConst (N + 1) : ℂ) * (lConst (N + 1) : ℂ) *
            resolventMatrix m l (2 * N) w r 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, stepMatrixM_def, stepMatrixL_def, m, l]; ring
    change ‖(resolventMatrix m l (2 * N) w *
        (stepMatrixM (m (N + 1)) w * stepMatrixL (l (N + 1)) w)) r 1 -
      resolventMatrix m l (2 * N) w r 1‖ ≤ 2 * resolventStepRadius mConst lConst R (N + 1) * B
    rw [hentry]
    calc
      ‖(lConst (N + 1) : ℂ) * resolventMatrix m l (2 * N) w r 0 -
          w * (mConst (N + 1) : ℂ) * (lConst (N + 1) : ℂ) *
            resolventMatrix m l (2 * N) w r 1‖ ≤
        ‖(lConst (N + 1) : ℂ) * resolventMatrix m l (2 * N) w r 0‖ +
          ‖w * (mConst (N + 1) : ℂ) * (lConst (N + 1) : ℂ) *
            resolventMatrix m l (2 * N) w r 1‖ := norm_sub_le _ _
      _ = lConst (N + 1) * ‖resolventMatrix m l (2 * N) w r 0‖ +
            ‖w‖ * mConst (N + 1) * lConst (N + 1) * ‖resolventMatrix m l (2 * N) w r 1‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm, Real.norm_of_nonneg hl]
      _ ≤ lConst (N + 1) * B + R * mConst (N + 1) * lConst (N + 1) * B := by
          have hterm1 : lConst (N + 1) * ‖resolventMatrix m l (2 * N) w r 0‖ ≤ lConst (N + 1) * B :=
            mul_le_mul_of_nonneg_left h0 hl
          have hterm2 : ‖w‖ * mConst (N + 1) * lConst (N + 1) *
              ‖resolventMatrix m l (2 * N) w r 1‖ ≤ R * mConst (N + 1) * lConst (N + 1) * B := by
            nlinarith
          linarith
      _ = (lConst (N + 1) + R * mConst (N + 1) * lConst (N + 1)) * B := by ring
      _ ≤ 2 * resolventStepRadius mConst lConst R (N + 1) * B := by
          have hrad1 : lConst (N + 1) + R * mConst (N + 1) * lConst (N + 1) ≤
              2 * resolventStepRadius mConst lConst R (N + 1) := by
            unfold resolventStepRadius; nlinarith [mul_nonneg hR hm]
          exact mul_le_mul_of_nonneg_right hrad1 hB_nonneg

/-- Finite-product entrywise bound on $W_{2N}(w)$ over the disc `‖w‖ ≤ R`. -/
theorem norm_resolventMatrix_even_entry_le_prod {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j) {R : ℝ} (hR : 0 ≤ R)
    {w : ℂ} (hw : ‖w‖ ≤ R) (N : ℕ) (r c : Fin 2) :
    ‖resolventMatrix (fun j ↦ Polynomial.C (mConst j))
        (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c‖ ≤
      ∏ j ∈ Finset.Icc 1 N, (1 + 2 * resolventStepRadius mConst lConst R j) := by
  induction N generalizing r c with
  | zero =>
    simp only [mul_zero, resolventMatrix_zero, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one),
      Finset.prod_empty]
    fin_cases r <;> fin_cases c <;> simp
  | succ N ih =>
    have hB_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 N, (1 + 2 * resolventStepRadius mConst lConst R j) :=
      Finset.prod_nonneg fun j hj ↦ by
        linarith [resolventStepRadius_nonneg hnonneg hR (Finset.mem_Icc.mp hj).1]
    have hdiff := norm_resolventMatrix_step_diff_le hnonneg hR hw N hB_nonneg ih r c
    have hIcc : Finset.Icc 1 (N + 1) = Insert.insert (N + 1) (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    calc
      ‖resolventMatrix (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * (N + 1)) w r c‖ ≤
        ‖resolventMatrix (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c‖ +
          ‖resolventMatrix (fun j ↦ Polynomial.C (mConst j))
            (fun j ↦ Polynomial.C (lConst j)) (2 * (N + 1)) w r c -
          resolventMatrix (fun j ↦ Polynomial.C (mConst j))
            (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c‖ := by
        simpa using norm_add_le
          (resolventMatrix (fun j ↦ Polynomial.C (mConst j))
            (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c)
          (resolventMatrix (fun j ↦ Polynomial.C (mConst j))
            (fun j ↦ Polynomial.C (lConst j)) (2 * (N + 1)) w r c -
          resolventMatrix (fun j ↦ Polynomial.C (mConst j))
            (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c)
      _ ≤ (1 + 2 * resolventStepRadius mConst lConst R (N + 1)) *
            ∏ j ∈ Finset.Icc 1 N, (1 + 2 * resolventStepRadius mConst lConst R j) := by
        linarith [ih r c]

/-- Uniform exponential entrywise bound on $W_{2N}(w)$ over `‖w‖ ≤ R` when $\sum m_{j+1} < \infty$
and $\sum l_{j+1} < \infty$. -/
theorem norm_resolventMatrix_even_entry_le_exp {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1)))
    {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R) (N : ℕ) (r c : Fin 2) :
    ‖resolventMatrix (fun j ↦ Polynomial.C (mConst j))
        (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c‖ ≤
      Real.exp (2 * ∑' j, resolventStepRadius mConst lConst R (j + 1)) := by
  have hrad_sum := summable_resolventStepRadius hnonneg hm_sum hl_sum hR
  calc
    ‖resolventMatrix (fun j ↦ Polynomial.C (mConst j))
        (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c‖ ≤
      ∏ j ∈ Finset.Icc 1 N, (1 + 2 * resolventStepRadius mConst lConst R j) :=
      norm_resolventMatrix_even_entry_le_prod hnonneg hR hw N r c
    _ ≤ ∏ j ∈ Finset.Icc 1 N, Real.exp (2 * resolventStepRadius mConst lConst R j) := by
      refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_)
      · linarith [resolventStepRadius_nonneg hnonneg hR (Finset.mem_Icc.mp hj).1]
      · linarith [Real.add_one_le_exp (2 * resolventStepRadius mConst lConst R j)]
    _ = Real.exp (∑ j ∈ Finset.Icc 1 N, 2 * resolventStepRadius mConst lConst R j) :=
      (Real.exp_sum _ _).symm
    _ ≤ Real.exp (2 * ∑' j, resolventStepRadius mConst lConst R (j + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [← Finset.mul_sum, sum_Icc_one_eq_sum_range]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact hrad_sum.sum_le_tsum (Finset.range N) fun j _ ↦
        resolventStepRadius_nonneg hnonneg hR (by omega)

/-- Uniform exponential bound on consecutive step differences
`‖W_{2(N+1)}(w) r c - W_{2N}(w) r c‖` over `‖w‖ ≤ R`. -/
theorem norm_resolventMatrix_even_sub_le_exp {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1)))
    {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R) (N : ℕ) (r c : Fin 2) :
    ‖resolventMatrix (fun j ↦ Polynomial.C (mConst j))
        (fun j ↦ Polynomial.C (lConst j)) (2 * (N + 1)) w r c -
      resolventMatrix (fun j ↦ Polynomial.C (mConst j))
        (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c‖ ≤
      2 * resolventStepRadius mConst lConst R (N + 1) *
        Real.exp (2 * ∑' j, resolventStepRadius mConst lConst R (j + 1)) :=
  norm_resolventMatrix_step_diff_le hnonneg hR hw N (Real.exp_pos _).le
    (norm_resolventMatrix_even_entry_le_exp hnonneg hm_sum hl_sum hR hw N) r c

/-- Absolute summability of consecutive entry differences of $W_{2N}(w)$ at every `w : ℂ`. -/
theorem summable_norm_resolventMatrix_even_sub {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) (w : ℂ) (r c : Fin 2) :
    Summable (fun N ↦
      ‖resolventMatrix (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * (N + 1)) w r c -
        resolventMatrix (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c‖) := by
  have hrad_sum := summable_resolventStepRadius hnonneg hm_sum hl_sum (norm_nonneg w)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun N ↦ norm_resolventMatrix_even_sub_le_exp hnonneg hm_sum hl_sum (norm_nonneg w) le_rfl
      N r c)
    ((hrad_sum.mul_left 2).mul_right _)

private lemma exists_tendsto_resolventMatrix_even {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) (w : ℂ) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto (fun N ↦
        resolventMatrix (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * N) w) atTop (𝓝 W) := by
  have hentry : ∀ r c : Fin 2, ∃ z : ℂ,
      Tendsto (fun N ↦
        resolventMatrix (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c) atTop (𝓝 z) := by
    intro r c
    have hsum := summable_norm_resolventMatrix_even_sub hnonneg hm_sum hl_sum w r c
    have hcauchy : CauchySeq (fun N ↦
        resolventMatrix (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c) := by
      refine cauchySeq_of_summable_dist ?_
      simpa only [dist_eq_norm_sub'] using hsum
    exact cauchySeq_tendsto_of_complete hcauchy
  choose W hW using hentry
  exact ⟨Matrix.of W, tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun c ↦ hW r c⟩

/-- Infinite resolvent matrix $W_\infty^+(w) = \lim_{N \to \infty} W_{2N}(w)$ (`\eqref{20.3.19x_1}`,
`\eqref{20.4.19x_1x2}`). -/
def resolventMatrixInf (mConst lConst : ℕ → ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  limUnder atTop fun N ↦
    resolventMatrix (fun j ↦ Polynomial.C (mConst j))
      (fun j ↦ Polynomial.C (lConst j)) (2 * N) w

/-- Defining formula for `resolventMatrixInf`. -/
theorem resolventMatrixInf_def (mConst lConst : ℕ → ℝ) (w : ℂ) :
    resolventMatrixInf mConst lConst w =
      limUnder atTop fun N ↦
        resolventMatrix (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * N) w := by
  simp only [resolventMatrixInf]

/-- Convergence $W_{2N}(w) \to W_\infty^+(w)$ as $N \to \infty$ for every `w : ℂ`. -/
theorem tendsto_resolventMatrix_even_inf {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) (w : ℂ) :
    Tendsto (fun N ↦
        resolventMatrix (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * N) w)
      atTop (𝓝 (resolventMatrixInf mConst lConst w)) := by
  simp only [resolventMatrixInf]
  exact tendsto_nhds_limUnder (exists_tendsto_resolventMatrix_even hnonneg hm_sum hl_sum w)

/-- The infinite resolvent matrix $W_\infty^+(w)$ is unimodular: $\det W_\infty^+(w) = 1$. -/
theorem det_resolventMatrixInf {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) (w : ℂ) :
    (resolventMatrixInf mConst lConst w).det = 1 := by
  have hW := tendsto_resolventMatrix_even_inf hnonneg hm_sum hl_sum w
  have hentry : ∀ r c : Fin 2,
      Tendsto (fun N ↦
        resolventMatrix (fun j ↦ Polynomial.C (mConst j))
          (fun j ↦ Polynomial.C (lConst j)) (2 * N) w r c)
        atTop (𝓝 (resolventMatrixInf mConst lConst w r c)) :=
    fun r c ↦ ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW r)) c)
  have hdet : Tendsto (fun N ↦
      (resolventMatrix (fun j ↦ Polynomial.C (mConst j))
        (fun j ↦ Polynomial.C (lConst j)) (2 * N) w).det)
      atTop (𝓝 (resolventMatrixInf mConst lConst w).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  simp only [det_resolventMatrix] at hdet
  exact tendsto_nhds_unique hdet tendsto_const_nhds

private lemma tendsto_onePoint_ratio {numSeq denSeq : ℕ → ℂ} {num den : ℂ}
    (hnum : Tendsto numSeq atTop (𝓝 num)) (hden : Tendsto denSeq atTop (𝓝 den))
    (hne : num ≠ 0 ∨ den ≠ 0) :
    Tendsto (fun N ↦
        @ite _ (denSeq N = 0) (Classical.propDecidable _) ∞
          ((numSeq N / denSeq N : ℂ) : OnePoint ℂ))
      atTop
      (𝓝 (@ite _ (den = 0) (Classical.propDecidable _) ∞ ((num / den : ℂ) : OnePoint ℂ))) := by
  classical
  by_cases hden0 : den = 0
  · subst hden0
    have hnum_ne : num ≠ 0 := hne.resolve_right (not_not.mpr rfl)
    simp only [↓reduceIte]
    rw [tendsto_nhds]
    intro U hU hinf
    rw [OnePoint.isOpen_iff_of_mem hinf] at hU
    obtain ⟨R, hR⟩ := hU.2.isBounded.exists_norm_le
    set M : ℝ := max R 0 + 1
    have hM_pos : 0 < M := by positivity
    have hnum_norm : Tendsto (fun N ↦ ‖numSeq N‖) atTop (𝓝 ‖num‖) := hnum.norm
    have hden_norm : Tendsto (fun N ↦ ‖denSeq N‖) atTop (𝓝 0) := by simpa using hden.norm
    have hhalf : ‖num‖ / 2 < ‖num‖ := half_lt_self (norm_pos_iff.mpr hnum_ne)
    have hhalf_pos : 0 < ‖num‖ / 2 := half_pos (norm_pos_iff.mpr hnum_ne)
    have hev1 : ∀ᶠ N in atTop, ‖num‖ / 2 < ‖numSeq N‖ :=
      (tendsto_order.mp hnum_norm).1 _ hhalf
    have hev2 : ∀ᶠ N in atTop, ‖denSeq N‖ < (‖num‖ / 2) / M :=
      (tendsto_order.mp hden_norm).2 _ (div_pos hhalf_pos hM_pos)
    filter_upwards [hev1, hev2] with N h1 h2
    change (if denSeq N = 0 then ∞ else ((numSeq N / denSeq N : ℂ) : OnePoint ℂ)) ∈ U
    split_ifs with hdN
    · exact hinf
    · by_contra hnotU
      have hmemK : numSeq N / denSeq N ∈ ((↑) ⁻¹' U : Set ℂ)ᶜ := hnotU
      have hleR : ‖numSeq N / denSeq N‖ ≤ R := hR _ hmemK
      have hdenN_pos : 0 < ‖denSeq N‖ := norm_pos_iff.mpr hdN
      have hgtM : M < ‖numSeq N / denSeq N‖ := by
        rw [norm_div]
        have hmul : ‖denSeq N‖ * M < ‖num‖ / 2 := by
          calc
            ‖denSeq N‖ * M < ((‖num‖ / 2) / M) * M := mul_lt_mul_of_pos_right h2 hM_pos
            _ = ‖num‖ / 2 := div_mul_cancel₀ _ hM_pos.ne'
        exact (lt_div_iff₀ hdenN_pos).mpr (by linarith)
      have : R < M := by linarith [le_max_left R 0]
      linarith
  · simp only [hden0, ↓reduceIte]
    have hev : ∀ᶠ N in atTop, denSeq N ≠ 0 := hden.eventually_ne hden0
    have hdiv : Tendsto (fun N ↦ ((numSeq N / denSeq N : ℂ) : OnePoint ℂ)) atTop
        (𝓝 ((num / den : ℂ) : OnePoint ℂ)) :=
      (OnePoint.isOpenEmbedding_coe.continuous.tendsto _).comp (hnum.div hden hden0)
    refine hdiv.congr' ?_
    filter_upwards [hev] with N hdN
    simp [hdN]

/-- Continuity of the Möbius action `A ↦ mobiusAct A τ` at any invertible matrix `WInf` for
every point `τ : OnePoint ℂ`. -/
theorem tendsto_mobiusAct_of_tendsto_det_ne_zero {W : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    {WInf : Matrix (Fin 2) (Fin 2) ℂ} (hW : Tendsto W atTop (𝓝 WInf))
    (hdet : WInf.det ≠ 0) (τ : OnePoint ℂ) :
    Tendsto (fun N ↦ mobiusAct (W N) τ) atTop (𝓝 (mobiusAct WInf τ)) := by
  have hentry : ∀ r c : Fin 2, Tendsto (fun N ↦ W N r c) atTop (𝓝 (WInf r c)) :=
    fun r c ↦ ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW r)) c)
  cases τ using OnePoint.rec with
  | infty =>
    simp only [mobiusAct_def, OnePoint.elim_infty]
    refine tendsto_onePoint_ratio (hentry 0 0) (hentry 1 0) ?_
    by_contra! hboth
    rw [Matrix.det_fin_two, hboth.1, hboth.2] at hdet
    simp at hdet
  | coe z =>
    simp only [mobiusAct_def, OnePoint.elim_some]
    refine tendsto_onePoint_ratio
      (((hentry 0 0).mul tendsto_const_nhds).add (hentry 0 1))
      (((hentry 1 0).mul tendsto_const_nhds).add (hentry 1 1)) ?_
    by_contra! hboth
    apply hdet
    rw [Matrix.det_fin_two]
    linear_combination WInf 0 0 * hboth.2 - WInf 1 0 * hboth.1

/-- Infinite S-fraction convergence (`\eqref{20.3.19x_1}`, `\eqref{20.4.19x_1}`): for every
`w : ℂ` and `τ : OnePoint ℂ`, the even S-fraction convergents converge to the Möbius action
of $W_\infty^+(w)$ on `τ`. -/
theorem tendsto_evenSFraction_inf {mConst lConst : ℕ → ℝ}
    (hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) (w : ℂ) (τ : OnePoint ℂ) :
    Tendsto (fun N ↦
        evenSFraction (fun r ↦ Polynomial.C (mConst r))
          (fun r ↦ Polynomial.C (lConst r)) N w τ)
      atTop (𝓝 (mobiusAct (resolventMatrixInf mConst lConst w) τ)) := by
  have hmob := tendsto_mobiusAct_of_tendsto_det_ne_zero
    (tendsto_resolventMatrix_even_inf hnonneg hm_sum hl_sum w)
    (by rw [det_resolventMatrixInf hnonneg hm_sum hl_sum w]; exact one_ne_zero) τ
  refine hmob.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (evenSFraction_eq_mobiusAct_resolventMatrix _ _ hN w τ).symm

/-! ### 3. Stieltjes's Indeterminacy Theorem on the Negative Real Axis -/

/-- Even Stieltjes convergent $Q_{2N}^+(-x) / P_{2N}^+(-x)$ on the negative real axis `-x`. -/
def evenConvergentNeg (mConst lConst : ℕ → ℝ) (x : ℝ) (N : ℕ) : ℝ :=
  (stieltjesQPlus (fun r ↦ Polynomial.C (mConst r))
      (fun r ↦ Polynomial.C (lConst r)) (2 * N)).eval (-x) /
    (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
      (fun r ↦ Polynomial.C (lConst r)) (2 * N)).eval (-x)

/-- Defining formula for `evenConvergentNeg`. -/
theorem evenConvergentNeg_def (mConst lConst : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    evenConvergentNeg mConst lConst x N =
      (stieltjesQPlus (fun r ↦ Polynomial.C (mConst r))
          (fun r ↦ Polynomial.C (lConst r)) (2 * N)).eval (-x) /
        (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
          (fun r ↦ Polynomial.C (lConst r)) (2 * N)).eval (-x) := by
  simp only [evenConvergentNeg]

/-- Odd Stieltjes convergent $Q_{2N-1}^+(-x) / P_{2N-1}^+(-x)$ on the negative real axis `-x`. -/
def oddConvergentNeg (mConst lConst : ℕ → ℝ) (x : ℝ) (N : ℕ) : ℝ :=
  (stieltjesQPlus (fun r ↦ Polynomial.C (mConst r))
      (fun r ↦ Polynomial.C (lConst r)) (2 * N - 1)).eval (-x) /
    (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
      (fun r ↦ Polynomial.C (lConst r)) (2 * N - 1)).eval (-x)

/-- Defining formula for `oddConvergentNeg`. -/
theorem oddConvergentNeg_def (mConst lConst : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    oddConvergentNeg mConst lConst x N =
      (stieltjesQPlus (fun r ↦ Polynomial.C (mConst r))
          (fun r ↦ Polynomial.C (lConst r)) (2 * N - 1)).eval (-x) /
        (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
          (fun r ↦ Polynomial.C (lConst r)) (2 * N - 1)).eval (-x) := by
  simp only [oddConvergentNeg]

/-- Strict monotonicity of `evenConvergentNeg mConst lConst x` for `x > 0`. -/
theorem evenConvergentNeg_strictMono {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) :
    StrictMono (evenConvergentNeg mConst lConst x) :=
  strictMono_nat_of_lt_succ fun j ↦ stieltjes_even_convergent_strictMono hpos hx j

/-- Exact gap identity `oddConvergentNeg N - evenConvergentNeg N` for `1 ≤ N` and `x > 0`. -/
theorem oddConvergentNeg_sub_evenConvergentNeg {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x)
    {N : ℕ} (hN : 1 ≤ N) :
    oddConvergentNeg mConst lConst x N - evenConvergentNeg mConst lConst x N =
      ((stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
          (fun r ↦ Polynomial.C (lConst r)) (2 * N - 1)).eval (-x) *
        (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
          (fun r ↦ Polynomial.C (lConst r)) (2 * N)).eval (-x))⁻¹ :=
  stieltjes_convergent_gap_neg hpos hx hN

/-- Strict inequality `evenConvergentNeg N < oddConvergentNeg N` for `1 ≤ N` and `x > 0`. -/
theorem evenConvergentNeg_lt_oddConvergentNeg {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x)
    {N : ℕ} (hN : 1 ≤ N) :
    evenConvergentNeg mConst lConst x N < oddConvergentNeg mConst lConst x N := by
  have hp := stieltjesPPlus_eval_neg_pos hpos hx
  have hgap := oddConvergentNeg_sub_evenConvergentNeg hpos hx hN
  have hpos_inv : 0 < ((stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
      (fun r ↦ Polynomial.C (lConst r)) (2 * N - 1)).eval (-x) *
    (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
      (fun r ↦ Polynomial.C (lConst r)) (2 * N)).eval (-x))⁻¹ :=
    inv_pos.mpr (mul_pos (hp.2 N hN) (hp.1 N))
  linarith

/-- Antitonicity of `oddConvergentNeg mConst lConst x` on `{N | 1 ≤ N}` for `x > 0`. -/
theorem oddConvergentNeg_anti_of_one_le {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x)
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    oddConvergentNeg mConst lConst x N ≤ oddConvergentNeg mConst lConst x M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := stieltjes_odd_convergent_strictAnti hpos hx (show 1 ≤ M + k by omega)
    have heq0 : oddConvergentNeg mConst lConst x (M + k) =
        (stieltjesQPlus (fun r ↦ Polynomial.C (mConst r))
            (fun r ↦ Polynomial.C (lConst r)) (2 * (M + k) - 1)).eval (-x) /
          (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
            (fun r ↦ Polynomial.C (lConst r)) (2 * (M + k) - 1)).eval (-x) := by
      simp only [oddConvergentNeg_def]
    have heq1 : oddConvergentNeg mConst lConst x (M + (k + 1)) =
        (stieltjesQPlus (fun r ↦ Polynomial.C (mConst r))
            (fun r ↦ Polynomial.C (lConst r)) (2 * (M + k) + 1)).eval (-x) /
          (stieltjesPPlus (fun r ↦ Polynomial.C (mConst r))
            (fun r ↦ Polynomial.C (lConst r)) (2 * (M + k) + 1)).eval (-x) := by
      simp only [oddConvergentNeg_def, show 2 * (M + (k + 1)) - 1 = 2 * (M + k) + 1 by omega]
    dsimp only at hstep
    have hlt := ih (by omega)
    linarith

/-- Limit of even Stieltjes convergents on the negative real axis `-x`. -/
def evenConvergentInfNeg (mConst lConst : ℕ → ℝ) (x : ℝ) : ℝ :=
  limUnder atTop (evenConvergentNeg mConst lConst x)

/-- Defining formula for `evenConvergentInfNeg`. -/
theorem evenConvergentInfNeg_def (mConst lConst : ℕ → ℝ) (x : ℝ) :
    evenConvergentInfNeg mConst lConst x = limUnder atTop (evenConvergentNeg mConst lConst x) := by
  simp only [evenConvergentInfNeg]

/-- Limit of odd Stieltjes convergents on the negative real axis `-x`. -/
def oddConvergentInfNeg (mConst lConst : ℕ → ℝ) (x : ℝ) : ℝ :=
  limUnder atTop (oddConvergentNeg mConst lConst x)

/-- Defining formula for `oddConvergentInfNeg`. -/
theorem oddConvergentInfNeg_def (mConst lConst : ℕ → ℝ) (x : ℝ) :
    oddConvergentInfNeg mConst lConst x = limUnder atTop (oddConvergentNeg mConst lConst x) := by
  simp only [oddConvergentInfNeg]

/-- Monotone convergence of `evenConvergentNeg` to `evenConvergentInfNeg` for `x > 0`. -/
theorem tendsto_evenConvergentNeg {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) :
    Tendsto (evenConvergentNeg mConst lConst x) atTop
      (𝓝 (evenConvergentInfNeg mConst lConst x)) := by
  have hmono : Monotone (evenConvergentNeg mConst lConst x) :=
    (evenConvergentNeg_strictMono hpos hx).monotone
  have hbdd : BddAbove (Set.range (evenConvergentNeg mConst lConst x)) := by
    refine ⟨oddConvergentNeg mConst lConst x 1, ?_⟩
    rintro _ ⟨N, rfl⟩
    cases N with
    | zero =>
      have h01 := evenConvergentNeg_strictMono hpos hx zero_lt_one
      have h1 := evenConvergentNeg_lt_oddConvergentNeg hpos hx le_rfl
      linarith
    | succ k =>
      have h1 := evenConvergentNeg_lt_oddConvergentNeg hpos hx (Nat.succ_le_succ (Nat.zero_le k))
      have h2 := oddConvergentNeg_anti_of_one_le hpos hx le_rfl (Nat.succ_le_succ (Nat.zero_le k))
      linarith
  exact tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup hmono hbdd⟩

/-- Antitone convergence of `oddConvergentNeg` to `oddConvergentInfNeg` for `x > 0`. -/
theorem tendsto_oddConvergentNeg {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) :
    Tendsto (oddConvergentNeg mConst lConst x) atTop
      (𝓝 (oddConvergentInfNeg mConst lConst x)) := by
  have hanti : Antitone (fun k ↦ oddConvergentNeg mConst lConst x (k + 1)) := fun a b hab ↦
    oddConvergentNeg_anti_of_one_le hpos hx (Nat.succ_le_succ (Nat.zero_le a))
      (Nat.add_le_add_right hab 1)
  have hbdd : BddBelow (Set.range fun k ↦ oddConvergentNeg mConst lConst x (k + 1)) := by
    refine ⟨evenConvergentNeg mConst lConst x 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : evenConvergentNeg mConst lConst x 1 ≤ evenConvergentNeg mConst lConst x (k + 1) :=
      (evenConvergentNeg_strictMono hpos hx).monotone (Nat.succ_le_succ (Nat.zero_le k))
    have h2 := evenConvergentNeg_lt_oddConvergentNeg hpos hx (Nat.succ_le_succ (Nat.zero_le k))
    linarith
  have hshift : Tendsto (fun k ↦ oddConvergentNeg mConst lConst x (k + 1)) atTop
      (𝓝 (⨅ k, oddConvergentNeg mConst lConst x (k + 1))) :=
    tendsto_atTop_ciInf hanti hbdd
  exact tendsto_nhds_limUnder ⟨_, (tendsto_add_atTop_iff_nat 1).mp hshift⟩

/-- Ordering between the lower and upper Stieltjes convergent limits on `-x`:
`evenConvergentInfNeg ≤ oddConvergentInfNeg`. -/
theorem evenConvergentInfNeg_le_oddConvergentInfNeg {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) :
    evenConvergentInfNeg mConst lConst x ≤ oddConvergentInfNeg mConst lConst x := by
  refine le_of_tendsto_of_tendsto' (tendsto_evenConvergentNeg hpos hx)
    (tendsto_oddConvergentNeg hpos hx) fun N ↦ ?_
  cases N with
  | zero =>
    have h0_odd : oddConvergentNeg mConst lConst x 0 = 0 := by simp [oddConvergentNeg]
    have h0_even : evenConvergentNeg mConst lConst x 0 = 0 := by simp [evenConvergentNeg]
    rw [h0_even, h0_odd]
  | succ k =>
    exact (evenConvergentNeg_lt_oddConvergentNeg hpos hx (Nat.succ_le_succ (Nat.zero_le k))).le

private lemma stieltjesPPlus_neg_max_bound {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) (j : ℕ) :
    let m := fun r ↦ Polynomial.C (mConst r)
    let l := fun r ↦ Polynomial.C (lConst r)
    max ((stieltjesPPlus m l (2 * j)).eval (-x)) ((stieltjesPPlus m l (2 * j + 1)).eval (-x)) ≤
      Real.exp (∑' k, (x * mConst (k + 1) + lConst (k + 1))) := by
  intro m l
  set S : ℝ := ∑' k, (x * mConst (k + 1) + lConst (k + 1))
  have hS_sum : Summable (fun k ↦ x * mConst (k + 1) + lConst (k + 1)) :=
    (hm_sum.mul_left x).add hl_sum
  have hstep : ∀ k : ℕ,
      max ((stieltjesPPlus m l (2 * (k + 1))).eval (-x))
        ((stieltjesPPlus m l (2 * (k + 1) + 1)).eval (-x)) ≤
      (1 + x * mConst (k + 2)) * (1 + lConst (k + 1)) *
        max ((stieltjesPPlus m l (2 * k)).eval (-x))
          ((stieltjesPPlus m l (2 * k + 1)).eval (-x)) := by
    intro k
    set u := max ((stieltjesPPlus m l (2 * k)).eval (-x))
      ((stieltjesPPlus m l (2 * k + 1)).eval (-x))
    have hu0 : (stieltjesPPlus m l (2 * k)).eval (-x) ≤ u := le_max_left _ _
    have hu1 : (stieltjesPPlus m l (2 * k + 1)).eval (-x) ≤ u := le_max_right _ _
    have hm2 : 0 ≤ x * mConst (k + 2) := mul_nonneg hx.le (hpos (k + 2) (by omega)).1.le
    have hl1 : 0 ≤ lConst (k + 1) := (hpos (k + 1) (by omega)).2.le
    have hu_nonneg : 0 ≤ u :=
      ((stieltjesPPlus_eval_neg_pos hpos hx).1 k).le.trans hu0
    have hev : (stieltjesPPlus m l (2 * (k + 1))).eval (-x) ≤
        (1 + x * mConst (k + 2)) * (1 + lConst (k + 1)) * u := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, stieltjesPPlus_even_succ]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, l]
      have hle1 : (stieltjesPPlus m l (2 * k)).eval (-x) +
          lConst (k + 1) * (stieltjesPPlus m l (2 * k + 1)).eval (-x) ≤
          (1 + lConst (k + 1)) * u := by
        nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + lConst (k + 1)) hu_nonneg]
    have hodd : (stieltjesPPlus m l (2 * (k + 1) + 1)).eval (-x) ≤
        (1 + x * mConst (k + 2)) * (1 + lConst (k + 1)) * u := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, stieltjesPPlus_odd_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, m]
      have hev' : (stieltjesPPlus m l (2 * k + 2)).eval (-x) ≤ (1 + lConst (k + 1)) * u := by
        simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using
          (show (stieltjesPPlus m l (2 * (k + 1))).eval (-x) ≤ (1 + lConst (k + 1)) * u by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, stieltjesPPlus_even_succ]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, l]
            nlinarith)
      nlinarith
    exact max_le hev hodd
  have hprod : max ((stieltjesPPlus m l (2 * j)).eval (-x))
      ((stieltjesPPlus m l (2 * j + 1)).eval (-x)) ≤
      (1 + x * mConst 1) *
        ∏ k ∈ Finset.range j, ((1 + x * mConst (k + 2)) * (1 + lConst (k + 1))) := by
    induction j with
    | zero =>
      simp only [mul_zero, zero_add, stieltjesPPlus_zero, stieltjesPPlus_one, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C,
        Finset.range_zero, Finset.prod_empty, mul_one, m]
      have hm1 : 0 ≤ x * mConst 1 := mul_nonneg hx.le (hpos 1 le_rfl).1.le
      exact max_le (by linarith) (by linarith)
    | succ j ih =>
      rw [Finset.prod_range_succ]
      calc
        max ((stieltjesPPlus m l (2 * (j + 1))).eval (-x))
            ((stieltjesPPlus m l (2 * (j + 1) + 1)).eval (-x)) ≤
          (1 + x * mConst (j + 2)) * (1 + lConst (j + 1)) *
            max ((stieltjesPPlus m l (2 * j)).eval (-x))
              ((stieltjesPPlus m l (2 * j + 1)).eval (-x)) := hstep j
        _ ≤ (1 + x * mConst (j + 2)) * (1 + lConst (j + 1)) *
              ((1 + x * mConst 1) *
                ∏ k ∈ Finset.range j, ((1 + x * mConst (k + 2)) * (1 + lConst (k + 1)))) :=
          mul_le_mul_of_nonneg_left ih
            (mul_nonneg (by linarith [mul_nonneg hx.le (hpos (j + 2) (by omega)).1.le])
              (by linarith [(hpos (j + 1) (by omega)).2.le]))
        _ = (1 + x * mConst 1) *
              ((∏ k ∈ Finset.range j, ((1 + x * mConst (k + 2)) * (1 + lConst (k + 1)))) *
                ((1 + x * mConst (j + 2)) * (1 + lConst (j + 1)))) := by ring
  calc
    max ((stieltjesPPlus m l (2 * j)).eval (-x)) ((stieltjesPPlus m l (2 * j + 1)).eval (-x)) ≤
      (1 + x * mConst 1) *
        ∏ k ∈ Finset.range j, ((1 + x * mConst (k + 2)) * (1 + lConst (k + 1))) := hprod
    _ = ((1 + x * mConst 1) * ∏ k ∈ Finset.range j, (1 + x * mConst (k + 2))) *
          ∏ k ∈ Finset.range j, (1 + lConst (k + 1)) := by
      rw [Finset.prod_mul_distrib]; ring
    _ = (∏ k ∈ Finset.range (j + 1), (1 + x * mConst (k + 1))) *
          ∏ k ∈ Finset.range j, (1 + lConst (k + 1)) := by
      rw [Finset.prod_range_succ']; simp only [zero_add]; ring
    _ ≤ (∏ k ∈ Finset.range (j + 1), Real.exp (x * mConst (k + 1))) *
          ∏ k ∈ Finset.range (j + 1), Real.exp (lConst (k + 1)) := by
      refine mul_le_mul ?_ ?_
        (Finset.prod_nonneg fun k _ ↦ by linarith [(hpos (k + 1) (by omega)).2.le])
        (Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le)
      · refine Finset.prod_le_prod₀
          (fun k _ ↦ by linarith [mul_nonneg hx.le (hpos (k + 1) (by omega)).1.le])
          (fun k _ ↦ by linarith [Real.add_one_le_exp (x * mConst (k + 1))])
      · calc
          ∏ k ∈ Finset.range j, (1 + lConst (k + 1)) ≤
              (∏ k ∈ Finset.range j, (1 + lConst (k + 1))) * (1 + lConst (j + 1)) :=
            le_mul_of_one_le_right
              (Finset.prod_nonneg fun k _ ↦ by linarith [(hpos (k + 1) (by omega)).2.le])
              (by linarith [(hpos (j + 1) (by omega)).2.le])
          _ = ∏ k ∈ Finset.range (j + 1), (1 + lConst (k + 1)) :=
            (Finset.prod_range_succ _ _).symm
          _ ≤ ∏ k ∈ Finset.range (j + 1), Real.exp (lConst (k + 1)) :=
            Finset.prod_le_prod₀
              (fun k _ ↦ by linarith [(hpos (k + 1) (by omega)).2.le])
              (fun k _ ↦ by linarith [Real.add_one_le_exp (lConst (k + 1))])
    _ = Real.exp (∑ k ∈ Finset.range (j + 1), (x * mConst (k + 1) + lConst (k + 1))) := by
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
    _ ≤ Real.exp S := by
      refine Real.exp_le_exp.mpr (hS_sum.sum_le_tsum (Finset.range (j + 1)) fun k _ ↦ ?_)
      have hm := (hpos (k + 1) (by omega)).1.le
      have hl := (hpos (k + 1) (by omega)).2.le
      positivity

/-- Uniform upper bound on $P_{2N-1}^+(-x) P_{2N}^+(-x)$ (`N ≥ 1`, `x > 0`) when both atom
series $\sum m_{j+1}$ and $\sum l_{j+1}$ are summable. -/
theorem stieltjesPPlus_neg_even_mul_odd_le_exp {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) {N : ℕ} (hN : 1 ≤ N) :
    let m := fun r ↦ Polynomial.C (mConst r)
    let l := fun r ↦ Polynomial.C (lConst r)
    (stieltjesPPlus m l (2 * N - 1)).eval (-x) * (stieltjesPPlus m l (2 * N)).eval (-x) ≤
      (Real.exp (∑' k, (x * mConst (k + 1) + lConst (k + 1)))) ^ 2 := by
  intro m l
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hN
  set B : ℝ := Real.exp (∑' k, (x * mConst (k + 1) + lConst (k + 1)))
  have hB_pos : 0 < B := Real.exp_pos _
  have hodd_le : (stieltjesPPlus m l (2 * (r + 1) - 1)).eval (-x) ≤ B := by
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
    exact (le_max_right _ _).trans (stieltjesPPlus_neg_max_bound hpos hx hm_sum hl_sum r)
  have hev_le : (stieltjesPPlus m l (2 * (r + 1))).eval (-x) ≤ B :=
    (le_max_left _ _).trans (stieltjesPPlus_neg_max_bound hpos hx hm_sum hl_sum (r + 1))
  have hp := stieltjesPPlus_eval_neg_pos hpos hx
  nlinarith [hp.2 (r + 1) hN, hp.1 (r + 1)]

/-- **Stieltjes's indeterminacy theorem on the negative real axis (`\eqref{20.3.20}`,
`\eqref{20.4.29}`)**: for positive constant S-fraction atoms $m_j, l_j$ and any `x > 0`, the
even and odd convergent limits at `-x` strictly separate (`evenConvergentInfNeg <
oddConvergentInfNeg`, i.e. the moment problem is indeterminate) if and only if both series
$\sum_{j=0}^\infty m_{j+1}$ and $\sum_{j=0}^\infty l_{j+1}$ converge. -/
theorem stieltjes_indeterminate_iff_series_summable {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j) {x : ℝ} (hx : 0 < x) :
    evenConvergentInfNeg mConst lConst x < oddConvergentInfNeg mConst lConst x ↔
      Summable (fun j ↦ mConst (j + 1)) ∧ Summable (fun j ↦ lConst (j + 1)) := by
  let m := fun r ↦ Polynomial.C (mConst r)
  let l := fun r ↦ Polynomial.C (lConst r)
  have hp := stieltjesPPlus_eval_neg_pos hpos hx
  constructor
  · intro hgap
    set δ : ℝ := oddConvergentInfNeg mConst lConst x - evenConvergentInfNeg mConst lConst x
    have hδ : 0 < δ := sub_pos.mpr hgap
    have hev_le_inf : ∀ N : ℕ, evenConvergentNeg mConst lConst x N ≤
        evenConvergentInfNeg mConst lConst x := fun N ↦
      ge_of_tendsto (tendsto_evenConvergentNeg hpos hx)
        ((eventually_ge_atTop N).mono fun _ hNM ↦
          (evenConvergentNeg_strictMono hpos hx).monotone hNM)
    have hinf_le_odd : ∀ {N : ℕ}, 1 ≤ N →
        oddConvergentInfNeg mConst lConst x ≤ oddConvergentNeg mConst lConst x N := fun hN ↦
      le_of_tendsto (tendsto_oddConvergentNeg hpos hx)
        ((eventually_ge_atTop _).mono fun _ hNM ↦ oddConvergentNeg_anti_of_one_le hpos hx hN hNM)
    have hprod_le : ∀ {N : ℕ}, 1 ≤ N →
        (stieltjesPPlus m l (2 * N - 1)).eval (-x) *
          (stieltjesPPlus m l (2 * N)).eval (-x) ≤ δ⁻¹ := by
      intro N hN
      have hgapN := oddConvergentNeg_sub_evenConvergentNeg hpos hx hN
      have hle : δ ≤ ((stieltjesPPlus m l (2 * N - 1)).eval (-x) *
          (stieltjesPPlus m l (2 * N)).eval (-x))⁻¹ := by
        linarith [hev_le_inf N, hinf_le_odd hN]
      have hp_prod : 0 < (stieltjesPPlus m l (2 * N - 1)).eval (-x) *
          (stieltjesPPlus m l (2 * N)).eval (-x) := mul_pos (hp.2 N hN) (hp.1 N)
      rw [le_inv_comm₀ hp_prod hδ]
      exact hle
    have hm_sum : Summable (fun j ↦ mConst (j + 1)) := by
      refine summable_of_sum_range_le (c := (x * δ)⁻¹)
        (fun j ↦ (hpos (j + 1) (by omega)).1.le) fun N ↦ ?_
      cases N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
      | succ k =>
        have hN : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hp_odd_ge := stieltjesPPlus_odd_eval_neg_ge hpos hx hN
        have hp_ev_ge := stieltjesPPlus_even_eval_neg_ge hpos hx hN
        have hsum_l_nonneg : 0 ≤ x * mConst 1 * ∑ r ∈ Finset.Icc 1 (k + 1), lConst r :=
          mul_nonneg (mul_nonneg hx.le (hpos 1 le_rfl).1.le)
            (Finset.sum_nonneg fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).2.le)
        have hp_ev_ge1 : 1 ≤ (stieltjesPPlus m l (2 * (k + 1))).eval (-x) := by linarith
        have hmul : x * ∑ r ∈ Finset.Icc 1 (k + 1), mConst r ≤ δ⁻¹ := by
          calc
            x * ∑ r ∈ Finset.Icc 1 (k + 1), mConst r ≤
                (stieltjesPPlus m l (2 * (k + 1) - 1)).eval (-x) * 1 := by linarith
            _ ≤ (stieltjesPPlus m l (2 * (k + 1) - 1)).eval (-x) *
                  (stieltjesPPlus m l (2 * (k + 1))).eval (-x) :=
              mul_le_mul_of_nonneg_left hp_ev_ge1 (hp.2 (k + 1) hN).le
            _ ≤ δ⁻¹ := hprod_le hN
        rw [← sum_Icc_one_eq_sum_range]
        have hsum_pos : 0 < ∑ r ∈ Finset.Icc 1 (k + 1), mConst r :=
          Finset.sum_pos (fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).1) ⟨1, by simp⟩
        rw [le_inv_comm₀ hsum_pos (mul_pos hx hδ), ← one_div, le_div_iff₀ hsum_pos]
        have : x * (∑ r ∈ Finset.Icc 1 (k + 1), mConst r) * δ ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hmul hδ.le
          rwa [inv_mul_cancel₀ hδ.ne'] at this
        linarith
    have hl_sum : Summable (fun j ↦ lConst (j + 1)) := by
      have hxm1 : 0 < x * mConst 1 := mul_pos hx (hpos 1 le_rfl).1
      refine summable_of_sum_range_le (c := ((x * mConst 1) ^ 2 * δ)⁻¹)
        (fun j ↦ (hpos (j + 1) (by omega)).2.le) fun N ↦ ?_
      cases N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
      | succ k =>
        have hN : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hp_odd_ge := stieltjesPPlus_odd_eval_neg_ge hpos hx hN
        have hp_ev_ge := stieltjesPPlus_even_eval_neg_ge hpos hx hN
        have hm1_le : mConst 1 ≤ ∑ r ∈ Finset.Icc 1 (k + 1), mConst r :=
          Finset.single_le_sum (fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).1.le) (by simp)
        have hp_odd_ge1 : x * mConst 1 ≤ (stieltjesPPlus m l (2 * (k + 1) - 1)).eval (-x) := by
          nlinarith
        have hmul : (x * mConst 1) ^ 2 * ∑ r ∈ Finset.Icc 1 (k + 1), lConst r ≤ δ⁻¹ := by
          calc
            (x * mConst 1) ^ 2 * ∑ r ∈ Finset.Icc 1 (k + 1), lConst r ≤
                (x * mConst 1) * (1 + x * mConst 1 * ∑ r ∈ Finset.Icc 1 (k + 1), lConst r) := by
              nlinarith
            _ ≤ (stieltjesPPlus m l (2 * (k + 1) - 1)).eval (-x) *
                  (stieltjesPPlus m l (2 * (k + 1))).eval (-x) :=
              mul_le_mul hp_odd_ge1 hp_ev_ge
                (by nlinarith [Finset.sum_nonneg fun r (hr : r ∈ Finset.Icc 1 (k + 1)) ↦
                  (hpos r (Finset.mem_Icc.mp hr).1).2.le])
                (hp.2 (k + 1) hN).le
            _ ≤ δ⁻¹ := hprod_le hN
        rw [← sum_Icc_one_eq_sum_range]
        have hmul2 := mul_le_mul_of_nonneg_right hmul hδ.le
        rw [inv_mul_cancel₀ hδ.ne'] at hmul2
        have hsum_pos : 0 < ∑ r ∈ Finset.Icc 1 (k + 1), lConst r :=
          Finset.sum_pos (fun r hr ↦ (hpos r (Finset.mem_Icc.mp hr).1).2) ⟨1, by simp⟩
        rw [le_inv_comm₀ hsum_pos (mul_pos (sq_pos_of_pos hxm1) hδ), ← one_div,
          le_div_iff₀ hsum_pos]
        linarith
    exact ⟨hm_sum, hl_sum⟩
  · rintro ⟨hm_sum, hl_sum⟩
    set B : ℝ := Real.exp (∑' k, (x * mConst (k + 1) + lConst (k + 1)))
    have hB_pos : 0 < B := Real.exp_pos _
    have hgap_ge : ∀ N : ℕ, (B ^ 2)⁻¹ ≤
        oddConvergentNeg mConst lConst x (N + 1) - evenConvergentNeg mConst lConst x (N + 1) := by
      intro N
      have hN : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
      rw [oddConvergentNeg_sub_evenConvergentNeg hpos hx hN]
      have hprod_pos : 0 < (stieltjesPPlus m l (2 * (N + 1) - 1)).eval (-x) *
          (stieltjesPPlus m l (2 * (N + 1))).eval (-x) := mul_pos (hp.2 (N + 1) hN) (hp.1 (N + 1))
      exact inv_anti₀ hprod_pos
        (stieltjesPPlus_neg_even_mul_odd_le_exp hpos hx hm_sum hl_sum hN)
    have hdiff_tendsto : Tendsto
        (fun N ↦ oddConvergentNeg mConst lConst x (N + 1) -
          evenConvergentNeg mConst lConst x (N + 1))
        atTop (𝓝 (oddConvergentInfNeg mConst lConst x - evenConvergentInfNeg mConst lConst x)) :=
      ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_oddConvergentNeg hpos hx)).sub
        ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_evenConvergentNeg hpos hx))
    have hlim_ge : (B ^ 2)⁻¹ ≤
        oddConvergentInfNeg mConst lConst x - evenConvergentInfNeg mConst lConst x :=
      ge_of_tendsto' hdiff_tendsto hgap_ge
    have hinv_pos : 0 < (B ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hB_pos)
    linarith

/-- Seidel–Stern convergent bridge at `∞` (`\eqref{20.3.eert_1}`): for nonzero constant
S-fraction atoms `mConst, lConst`, the `(N + 1)`-th convergent at `∞` of the contracted
J-fraction coincides with the `N`-th even S-fraction convergent at `0`. -/
theorem jFraction_convergent_eq_evenSFraction_convergent {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) (N : ℕ) (w : ℂ) :
    jFraction (contractedJA mConst lConst) (contractedJB mConst lConst) (N + 1) w ∞ =
      evenSFraction (fun r ↦ Polynomial.C (mConst r)) (fun r ↦ Polynomial.C (lConst r))
        N w ((0 : ℂ) : OnePoint ℂ) := by
  have hb : ∀ r < N + 1, contractedJB mConst lConst r ≠ 0 := by
    intro r _
    cases r with
    | zero =>
      rw [contractedJB_zero]
      exact inv_ne_zero (hml 1 le_rfl).1
    | succ r =>
      rw [contractedJB_succ]
      have h1 := hml (r + 1) (by omega)
      have h2 := hml (r + 2) (by omega)
      exact inv_ne_zero (mul_ne_zero (mul_ne_zero h1.1 h2.1) (pow_ne_zero 2 h1.2))
  rw [jFraction_eq_mobiusAct_jResolventMatrix _ _ (N + 1) hb w ∞,
    jResolventMatrix_eq _ _ (Nat.succ_le_succ (Nat.zero_le N)) w]
  rw [show N + 1 - 1 = N by omega]
  rw [jPolyP_contracted_eq_scale_mul_stieltjesPPlus hml N,
    jPolyQ_contracted_eq_scale_mul_stieltjesQPlus hml N]
  set m := fun r ↦ Polynomial.C (mConst r)
  set l := fun r ↦ Polynomial.C (lConst r)
  set s : ℂ := (contractionScale mConst lConst N : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (contractionScale_ne_zero hml N)
  set pVal : ℂ := Polynomial.aeval w (stieltjesPPlus m l (2 * N))
  set qVal : ℂ := Polynomial.aeval w (stieltjesQPlus m l (2 * N))
  have hp_aeval : Polynomial.aeval w (Polynomial.C (contractionScale mConst lConst N) *
      stieltjesPPlus m l (2 * N)) = s * pVal := by simp [s, pVal]
  have hq_aeval : Polynomial.aeval w (Polynomial.C (contractionScale mConst lConst N) *
      stieltjesQPlus m l (2 * N)) = s * qVal := by simp [s, qVal]
  cases N with
  | zero =>
    rw [evenSFraction_zero, mobiusAct_infty_eq_div (by simp)]
    simp [m, l]
  | succ k =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rw [evenSFraction_eq_mobiusAct_resolventMatrix m l hk w ((0 : ℂ) : OnePoint ℂ),
      resolventMatrix_even m l hk w]
    by_cases hp0 : pVal = 0
    · rw [mobiusAct_infty_of_eq_zero (by simp [hp_aeval, hp0]),
        mobiusAct_coe_of_eq_zero (by simp [pVal, hp0])]
    · rw [mobiusAct_infty_eq_div (by simpa [hp_aeval] using mul_ne_zero hs hp0),
        mobiusAct_coe_eq_div (by simpa [pVal] using hp0)]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hq_aeval, hp_aeval]
      simp only [OnePoint.coe_eq_coe, mul_zero, zero_add]
      exact mul_div_mul_left qVal pVal hs

/-- Infinite contracted J-fraction convergence (`\eqref{20.3.eert_1}`): for positive summable
constant S-fraction atoms `mConst, lConst`, the contracted J-fraction convergents at `∞`
converge to `mobiusAct (resolventMatrixInf mConst lConst w) ↑0` for every `w : ℂ`. -/
theorem tendsto_jFraction_infty_inf {mConst lConst : ℕ → ℝ}
    (hpos : ∀ j ≥ 1, 0 < mConst j ∧ 0 < lConst j)
    (hm_sum : Summable (fun j ↦ mConst (j + 1)))
    (hl_sum : Summable (fun j ↦ lConst (j + 1))) (w : ℂ) :
    Tendsto (fun N ↦
        jFraction (contractedJA mConst lConst) (contractedJB mConst lConst) N w ∞)
      atTop (𝓝 (mobiusAct (resolventMatrixInf mConst lConst w) ((0 : ℂ) : OnePoint ℂ))) := by
  have hnonneg : ∀ j ≥ 1, 0 ≤ mConst j ∧ 0 ≤ lConst j := fun j hj ↦
    ⟨(hpos j hj).1.le, (hpos j hj).2.le⟩
  have hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0 := fun j hj ↦
    ⟨(hpos j hj).1.ne', (hpos j hj).2.ne'⟩
  have hshift : Tendsto (fun N ↦
      jFraction (contractedJA mConst lConst) (contractedJB mConst lConst) (N + 1) w ∞)
      atTop (𝓝 (mobiusAct (resolventMatrixInf mConst lConst w) ((0 : ℂ) : OnePoint ℂ))) := by
    simp_rw [jFraction_convergent_eq_evenSFraction_convergent hml]
    exact tendsto_evenSFraction_inf hnonneg hm_sum hl_sum w ((0 : ℂ) : OnePoint ℂ)
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

end Papers.arxiv_2501_05853

end

end
