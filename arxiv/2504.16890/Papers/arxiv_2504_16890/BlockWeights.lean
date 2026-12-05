module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Franca Hoffmann, Ricardo
   Baptista, Eric Mazumdar, "Computing Optimal Transport Plans via Min-Max Gradient Flows",
   arXiv:2504.16890, https://arxiv.org/abs/2504.16890. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16890.BlockGrid

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Diagonal-Block Gibbs Weights, Candidate Coupling, and Potential Identities

Defines the explicit diagonal-block partition sums `blockAK`, `blockS`, best-response Gibbs weights
`blockR`, `blockR1`, `blockR2`, and packaged `WassersteinSpace 2` candidate coupling
`blockBestCoupling`, together with the discrete KL decompositions and Euler-Lagrange potential
identities needed in `BlockBestResponse.lean`.

## Main declarations

* `Papers.arxiv_2504_16890.blockAK`, `Papers.arxiv_2504_16890.blockS`,
  `Papers.arxiv_2504_16890.blockR`, `Papers.arxiv_2504_16890.blockR1`,
  `Papers.arxiv_2504_16890.blockR2`: diagonal-block normalizers and probability weights.
* `Papers.arxiv_2504_16890.blockBestCouplingMeasure`,
  `Papers.arxiv_2504_16890.blockBestCoupling`: explicit `WassersteinSpace 2` coupling and
  marginal moment bounds.
* `Papers.arxiv_2504_16890.block_potential_decomp`,
  `Papers.arxiv_2504_16890.block_offdiag_gap_ge`: discrete Euler-Lagrange potential identities
  and positive off-diagonal gap `\ge 3 / \Lambda`.

## Source correspondence

* Section 3.2–3.3 (`arxiv.tex:330-332, 373-375, 497-499`): explicit Gibbs weights and potential
  identities on the 3-state block counterexample family.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_16890

open Filter InformationTheory MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Block normalizers `blockAK`, `blockS` and best-response weights `blockR` -/

/-- Unnormalized diagonal block partition sum
`A_k(\Lambda) = a_k + b_k e^{-d_k/\Lambda} + p_{k,2} e^{-M_k/\Lambda}`. -/
def blockAK (βstar : ℕ → ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  blockA βstar k + blockB βstar k * Real.exp (-blockD k / lam) +
    blockP2 βstar k * Real.exp (-blockM k / lam)

/-- Total square-root partition normalizer
`S(\Lambda) = \sum_{k=0}^\infty \sqrt{q_k A_k(\Lambda)}`. -/
def blockS (βstar : ℕ → ℝ) (lam : ℝ) : ℝ :=
  ∑' k : ℕ, Real.sqrt (blockQ k * blockAK βstar k lam)

/-- Best-response probability weight `r_{k,i}(\Lambda)` on diagonal block atom `(x_{k,i}, y_k)`.
-/
def blockR (βstar : ℕ → ℝ) (k : ℕ) (i : Fin 3) (lam : ℝ) : ℝ :=
  (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) *
    blockP βstar k i * Real.exp (-blockCostVal k i k / lam)

/-- Flattened first-marginal best-response weight indexed by `ℕ × Fin 3`. -/
def blockR1 (βstar : ℕ → ℝ) (a : ℕ × Fin 3) (lam : ℝ) : ℝ :=
  blockR βstar a.1 a.2 lam

/-- Second-marginal best-response weight `r_{2,k}(\Lambda) = \sum_{i=0}^2 r_{k,i}(\Lambda)`. -/
def blockR2 (βstar : ℕ → ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  ∑ i : Fin 3, blockR βstar k i lam

theorem blockAK_def (βstar : ℕ → ℝ) (k : ℕ) (lam : ℝ) :
    blockAK βstar k lam =
      blockA βstar k + blockB βstar k * Real.exp (-blockD k / lam) +
        blockP2 βstar k * Real.exp (-blockM k / lam) := (rfl)

theorem blockS_def (βstar : ℕ → ℝ) (lam : ℝ) :
    blockS βstar lam = ∑' k : ℕ, Real.sqrt (blockQ k * blockAK βstar k lam) := (rfl)

theorem blockR_def (βstar : ℕ → ℝ) (k : ℕ) (i : Fin 3) (lam : ℝ) :
    blockR βstar k i lam =
      (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) *
        blockP βstar k i * Real.exp (-blockCostVal k i k / lam) := (rfl)

theorem blockR1_def (βstar : ℕ → ℝ) (a : ℕ × Fin 3) (lam : ℝ) :
    blockR1 βstar a lam = blockR βstar a.1 a.2 lam := (rfl)

theorem blockR2_def (βstar : ℕ → ℝ) (k : ℕ) (lam : ℝ) :
    blockR2 βstar k lam = ∑ i : Fin 3, blockR βstar k i lam := (rfl)

theorem blockA_le_blockAK {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) (lam : ℝ) :
    blockA βstar k ≤ blockAK βstar k lam := by
  have hb : 0 ≤ blockB βstar k := (blockB_pos βstar k).le
  have hp2 : 0 ≤ blockP2 βstar k :=
    (mul_pos (by norm_num) (blockQ_pos k)).le.trans (blockP2_ge hβ k)
  rw [blockAK]
  have h1 : 0 ≤ blockB βstar k * Real.exp (-blockD k / lam) :=
    mul_nonneg hb (Real.exp_pos _).le
  have h2 : 0 ≤ blockP2 βstar k * Real.exp (-blockM k / lam) :=
    mul_nonneg hp2 (Real.exp_pos _).le
  linarith

theorem blockAK_pos {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) (lam : ℝ) :
    0 < blockAK βstar k lam :=
  (blockA_pos βstar k).trans_le (blockA_le_blockAK hβ k lam)

theorem blockAK_le_blockQ {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ)
    {lam : ℝ} (hlam : 0 < lam) :
    blockAK βstar k lam ≤ blockQ k := by
  have hd : Real.exp (-blockD k / lam) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by linarith [blockD_ge_one k]) hlam.le)
  have hm : Real.exp (-blockM k / lam) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by linarith [blockM_ge_four k]) hlam.le)
  have hb : blockB βstar k * Real.exp (-blockD k / lam) ≤ blockB βstar k :=
    mul_le_of_le_one_right (blockB_pos βstar k).le hd
  have hp2_nn : 0 ≤ blockP2 βstar k :=
    (mul_pos (by norm_num) (blockQ_pos k)).le.trans (blockP2_ge hβ k)
  have hp2 : blockP2 βstar k * Real.exp (-blockM k / lam) ≤ blockP2 βstar k :=
    mul_le_of_le_one_right hp2_nn hm
  have hsum : blockA βstar k + blockB βstar k + blockP2 βstar k = blockQ k := by
    simpa only [Fin.sum_univ_three, blockP_zero, blockP_one, blockP_two] using sum_blockP βstar k
  rw [blockAK]; linarith

theorem blockQ_mul_exp_le_blockAK {βstar : ℕ → ℝ} (k : ℕ)
    {lam : ℝ} (hlam : 0 < lam) :
    blockQ k * Real.exp (-blockM k / lam) ≤ blockAK βstar k lam := by
  have hm1 : Real.exp (-blockM k / lam) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by linarith [blockM_ge_four k]) hlam.le)
  have hmd : Real.exp (-blockM k / lam) ≤ Real.exp (-blockD k / lam) := by
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (by linarith [blockM_eq k, blockD_ge_one k]) hlam.le
  have ha : blockA βstar k * Real.exp (-blockM k / lam) ≤ blockA βstar k :=
    mul_le_of_le_one_right (blockA_pos βstar k).le hm1
  have hb : blockB βstar k * Real.exp (-blockM k / lam) ≤
      blockB βstar k * Real.exp (-blockD k / lam) :=
    mul_le_mul_of_nonneg_left hmd (blockB_pos βstar k).le
  have hsum : blockA βstar k + blockB βstar k + blockP2 βstar k = blockQ k := by
    simpa only [Fin.sum_univ_three, blockP_zero, blockP_one, blockP_two] using sum_blockP βstar k
  rw [blockAK, ← hsum, add_mul, add_mul]; linarith

theorem blockAK_at_inv_le {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) :
    blockAK βstar k ((βstar k)⁻¹) ≤ 2 * blockQ k * Real.exp (-blockM k * βstar k) := by
  have hβk : 0 < βstar k := (div_pos one_pos (by positivity)).trans_le (hβ.lo k)
  have hd : Real.exp (-blockD k / (βstar k)⁻¹) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      rw [div_inv_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [blockD_ge_one k]) hβk.le)
  have hb : blockB βstar k * Real.exp (-blockD k / (βstar k)⁻¹) ≤ blockA βstar k :=
    (mul_le_of_le_one_right (blockB_pos βstar k).le hd).trans (blockB_le_blockA hβ k)
  have hp2_le : blockP2 βstar k ≤ blockQ k := by
    simpa only [blockP_two] using blockP_le_blockQ hβ k 2
  have hm : Real.exp (-blockM k / (βstar k)⁻¹) = Real.exp (-blockM k * βstar k) := by
    rw [div_inv_eq_mul]
  have hp2 : blockP2 βstar k * Real.exp (-blockM k / (βstar k)⁻¹) ≤
      blockQ k * Real.exp (-blockM k * βstar k) := by
    rw [hm]; exact mul_le_mul_of_nonneg_right hp2_le (Real.exp_pos _).le
  have ha : blockA βstar k = (blockQ k / 2) * Real.exp (-blockM k * βstar k) := blockA_def _ _
  rw [blockAK]; linarith

theorem summable_blockS_term {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    Summable fun k : ℕ ↦ Real.sqrt (blockQ k * blockAK βstar k lam) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ ?_) summable_blockQ
  calc Real.sqrt (blockQ k * blockAK βstar k lam)
      ≤ Real.sqrt (blockQ k * blockQ k) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (blockAK_le_blockQ hβ k hlam)
          (blockQ_pos k).le)
    _ = blockQ k := Real.sqrt_mul_self (blockQ_pos k).le

theorem blockS_pos {βstar : ℕ → ℝ} (hβ : BlockParam βstar) {lam : ℝ} (hlam : 0 < lam) :
    0 < blockS βstar lam := by
  have h0 : 0 < Real.sqrt (blockQ 0 * blockAK βstar 0 lam) :=
    Real.sqrt_pos.mpr (mul_pos (blockQ_pos 0) (blockAK_pos hβ 0 lam))
  have hle := (summable_blockS_term hβ hlam).le_tsum 0 (fun _ _ ↦ Real.sqrt_nonneg _)
  exact h0.trans_le hle

theorem blockS_le_one {βstar : ℕ → ℝ} (hβ : BlockParam βstar) {lam : ℝ} (hlam : 0 < lam) :
    blockS βstar lam ≤ 1 := by
  calc blockS βstar lam
      ≤ ∑' k : ℕ, blockQ k :=
        (summable_blockS_term hβ hlam).tsum_le_tsum (fun k ↦ by
          calc Real.sqrt (blockQ k * blockAK βstar k lam)
              ≤ Real.sqrt (blockQ k * blockQ k) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (blockAK_le_blockQ hβ k hlam)
                  (blockQ_pos k).le)
            _ = blockQ k := Real.sqrt_mul_self (blockQ_pos k).le) summable_blockQ
    _ = 1 := tsum_blockQ

theorem blockR_pos {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) (i : Fin 3)
    {lam : ℝ} (hlam : 0 < lam) : 0 < blockR βstar k i lam := by
  unfold blockR
  have hS := inv_pos.mpr (blockS_pos hβ hlam)
  have hsq : 0 < Real.sqrt (blockQ k / blockAK βstar k lam) :=
    Real.sqrt_pos.mpr (div_pos (blockQ_pos k) (blockAK_pos hβ k lam))
  exact mul_pos (mul_pos (mul_pos hS hsq) (blockP_pos hβ k i)) (Real.exp_pos _)

theorem blockR2_eq {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) {lam : ℝ} :
    blockR2 βstar k lam =
      (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k * blockAK βstar k lam) := by
  have hAK_pos : 0 < blockAK βstar k lam := blockAK_pos hβ k lam
  have hq_nn : 0 ≤ blockQ k := (blockQ_pos k).le
  rw [blockR2, Fin.sum_univ_three]
  simp only [blockR, blockCostVal_self_zero, blockCostVal_self_one, blockCostVal_self_two,
    neg_zero, zero_div, Real.exp_zero, mul_one, blockP_zero, blockP_one, blockP_two]
  have hsum : blockA βstar k + blockB βstar k * Real.exp (-blockD k / lam) +
      blockP2 βstar k * Real.exp (-blockM k / lam) = blockAK βstar k lam := rfl
  have hsq : Real.sqrt (blockQ k / blockAK βstar k lam) * blockAK βstar k lam =
      Real.sqrt (blockQ k * blockAK βstar k lam) := by
    calc Real.sqrt (blockQ k / blockAK βstar k lam) * blockAK βstar k lam
        = (Real.sqrt (blockQ k) / Real.sqrt (blockAK βstar k lam)) *
            (Real.sqrt (blockAK βstar k lam) * Real.sqrt (blockAK βstar k lam)) := by
          rw [Real.sqrt_div hq_nn, Real.mul_self_sqrt hAK_pos.le]
      _ = Real.sqrt (blockQ k) * Real.sqrt (blockAK βstar k lam) := by
          field_simp [Real.sqrt_ne_zero'.mpr hAK_pos]
      _ = Real.sqrt (blockQ k * blockAK βstar k lam) := (Real.sqrt_mul hq_nn _).symm
  calc (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) * blockA βstar k +
        (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) * blockB βstar k *
          Real.exp (-blockD k / lam) +
        (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) * blockP2 βstar k *
          Real.exp (-blockM k / lam)
      = (blockS βstar lam)⁻¹ * (Real.sqrt (blockQ k / blockAK βstar k lam) *
          (blockA βstar k + blockB βstar k * Real.exp (-blockD k / lam) +
            blockP2 βstar k * Real.exp (-blockM k / lam))) := by ring
    _ = (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k * blockAK βstar k lam) := by
          rw [hsum, hsq]

theorem blockR2_pos {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ)
    {lam : ℝ} (hlam : 0 < lam) : 0 < blockR2 βstar k lam := by
  rw [blockR2_eq hβ k]
  exact mul_pos (inv_pos.mpr (blockS_pos hβ hlam))
    (Real.sqrt_pos.mpr (mul_pos (blockQ_pos k) (blockAK_pos hβ k lam)))

theorem blockR2_le {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ)
    {lam : ℝ} (hlam : 0 < lam) :
    blockR2 βstar k lam ≤ (blockS βstar lam)⁻¹ * blockQ k := by
  rw [blockR2_eq hβ k]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (blockS_pos hβ hlam).le)
  calc Real.sqrt (blockQ k * blockAK βstar k lam)
      ≤ Real.sqrt (blockQ k * blockQ k) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (blockAK_le_blockQ hβ k hlam)
          (blockQ_pos k).le)
    _ = blockQ k := Real.sqrt_mul_self (blockQ_pos k).le

theorem summable_blockR2 {βstar : ℕ → ℝ} (hβ : BlockParam βstar) {lam : ℝ} (hlam : 0 < lam) :
    Summable fun k : ℕ ↦ blockR2 βstar k lam := by
  have heq : (fun k ↦ blockR2 βstar k lam) =
      fun k ↦ (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k * blockAK βstar k lam) :=
    funext fun k ↦ blockR2_eq hβ k
  rw [heq]; exact (summable_blockS_term hβ hlam).mul_left _

theorem tsum_blockR2 {βstar : ℕ → ℝ} (hβ : BlockParam βstar) {lam : ℝ} (hlam : 0 < lam) :
    ∑' k : ℕ, blockR2 βstar k lam = 1 := by
  have heq : (fun k ↦ blockR2 βstar k lam) =
      fun k ↦ (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k * blockAK βstar k lam) :=
    funext fun k ↦ blockR2_eq hβ k
  rw [heq, tsum_mul_left]
  change (blockS βstar lam)⁻¹ * blockS βstar lam = 1
  exact inv_mul_cancel₀ (blockS_pos hβ hlam).ne'

theorem summable_blockR1 {βstar : ℕ → ℝ} (hβ : BlockParam βstar) {lam : ℝ} (hlam : 0 < lam) :
    Summable fun a : ℕ × Fin 3 ↦ blockR1 βstar a lam := by
  refine (summable_prod_of_nonneg fun a ↦ (blockR_pos hβ a.1 a.2 hlam).le).2
    ⟨fun _ ↦ Summable.of_finite, ?_⟩
  exact (summable_blockR2 hβ hlam).congr fun k ↦ by
    rw [tsum_fintype, blockR2_def]

theorem tsum_blockR1 {βstar : ℕ → ℝ} (hβ : BlockParam βstar) {lam : ℝ} (hlam : 0 < lam) :
    ∑' a : ℕ × Fin 3, blockR1 βstar a lam = 1 := by
  rw [(summable_blockR1 hβ hlam).tsum_prod' (fun _ ↦ Summable.of_finite)]
  have heq : (fun k : ℕ ↦ ∑' i : Fin 3, blockR1 βstar (k, i) lam) =
      fun k ↦ blockR2 βstar k lam := funext fun k ↦ by
    rw [tsum_fintype, blockR2_def]
    rfl
  rw [heq, tsum_blockR2 hβ hlam]

theorem blockR_one_mul_H_sq_le {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ)
    {lam : ℝ} (hlam : 0 < lam) :
    blockR βstar k 1 lam * blockH k ^ 2 ≤
      (Real.sqrt 2 / (10 * blockS βstar lam)) *
        ((k : ℝ) + 1) * Real.exp (-blockD k * |lam⁻¹ - βstar k|) := by
  have hS_nn : 0 ≤ (blockS βstar lam)⁻¹ := inv_nonneg.mpr (blockS_pos hβ hlam).le
  have hR1 : blockR βstar k 1 lam * blockH k ^ 2 =
      (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) *
        ((1 / 10 : ℝ) * ((k : ℝ) + 1)) *
        Real.exp (-blockD k * (βstar k + lam⁻¹)) := by
    rw [blockR, blockP_one, blockCostVal_self_one]
    calc (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) *
          blockB βstar k * Real.exp (-blockD k / lam) * blockH k ^ 2
        = (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) *
            (blockB βstar k * blockH k ^ 2) * Real.exp (-blockD k / lam) := by ring
      _ = (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) *
            ((1 / 10 : ℝ) * ((k : ℝ) + 1) * Real.exp (-blockD k * βstar k)) *
            Real.exp (-blockD k / lam) := by rw [blockB_mul_H_sq, blockB_moment_def]
      _ = (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) *
            ((1 / 10 : ℝ) * ((k : ℝ) + 1)) *
            (Real.exp (-blockD k * βstar k) * Real.exp (-blockD k / lam)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; rw [div_eq_mul_inv]; ring
  rw [hR1]
  rcases le_total (βstar k) lam⁻¹ with hle | hle
  · have hAK_ge : (blockQ k / 2) * Real.exp (-blockM k * βstar k) ≤ blockAK βstar k lam := by
      rw [← blockA_def]; exact blockA_le_blockAK hβ k lam
    have hdiv_le : blockQ k / blockAK βstar k lam ≤ 2 * Real.exp (blockM k * βstar k) := by
      rw [div_le_iff₀ (blockAK_pos hβ k lam)]
      have hexp : Real.exp (-blockM k * βstar k) * Real.exp (blockM k * βstar k) = 1 := by
        rw [← Real.exp_add, show -blockM k * βstar k + blockM k * βstar k = 0 by ring,
          Real.exp_zero]
      calc blockQ k = 2 * Real.exp (blockM k * βstar k) *
            ((blockQ k / 2) * Real.exp (-blockM k * βstar k)) := by
              calc blockQ k = 2 * (blockQ k / 2) * 1 := by ring
                _ = 2 * (blockQ k / 2) *
                      (Real.exp (-blockM k * βstar k) * Real.exp (blockM k * βstar k)) := by
                    rw [hexp]
                _ = _ := by ring
        _ ≤ 2 * Real.exp (blockM k * βstar k) * blockAK βstar k lam :=
            mul_le_mul_of_nonneg_left hAK_ge (by positivity)
    have hsq_le : Real.sqrt (blockQ k / blockAK βstar k lam) ≤
        Real.sqrt 2 * Real.exp (2 * blockD k * βstar k) := by
      have heq : 2 * Real.exp (blockM k * βstar k) =
          2 * (Real.exp (2 * blockD k * βstar k) * Real.exp (2 * blockD k * βstar k)) := by
        rw [← Real.exp_add, blockM_eq]; ring_nf
      calc Real.sqrt (blockQ k / blockAK βstar k lam)
          ≤ Real.sqrt (2 * Real.exp (blockM k * βstar k)) := Real.sqrt_le_sqrt hdiv_le
        _ = Real.sqrt 2 * Real.sqrt (Real.exp (2 * blockD k * βstar k) *
              Real.exp (2 * blockD k * βstar k)) := by
            rw [heq, Real.sqrt_mul (by norm_num)]
        _ = Real.sqrt 2 * Real.exp (2 * blockD k * βstar k) := by
            rw [Real.sqrt_mul_self (Real.exp_pos _).le]
    have hexp_eq : Real.exp (2 * blockD k * βstar k) * Real.exp (-blockD k * (βstar k + lam⁻¹)) =
        Real.exp (-blockD k * |lam⁻¹ - βstar k|) := by
      rw [← Real.exp_add, abs_of_nonneg (sub_nonneg.mpr hle)]
      congr 1; ring
    calc (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) *
          ((1 / 10 : ℝ) * ((k : ℝ) + 1)) * Real.exp (-blockD k * (βstar k + lam⁻¹))
        ≤ (blockS βstar lam)⁻¹ * (Real.sqrt 2 * Real.exp (2 * blockD k * βstar k)) *
            ((1 / 10 : ℝ) * ((k : ℝ) + 1)) * Real.exp (-blockD k * (βstar k + lam⁻¹)) := by
          gcongr
      _ = (Real.sqrt 2 / (10 * blockS βstar lam)) * ((k : ℝ) + 1) *
            (Real.exp (2 * blockD k * βstar k) * Real.exp (-blockD k * (βstar k + lam⁻¹))) := by
          ring
      _ = _ := by rw [hexp_eq]
  · have hAK_ge : blockQ k * Real.exp (-blockM k / lam) ≤ blockAK βstar k lam :=
      blockQ_mul_exp_le_blockAK k hlam
    have hdiv_le : blockQ k / blockAK βstar k lam ≤ Real.exp (blockM k / lam) := by
      rw [div_le_iff₀ (blockAK_pos hβ k lam)]
      have hexp : Real.exp (-blockM k / lam) * Real.exp (blockM k / lam) = 1 := by
        rw [← Real.exp_add, show -blockM k / lam + blockM k / lam = 0 by ring, Real.exp_zero]
      calc blockQ k = Real.exp (blockM k / lam) * (blockQ k * Real.exp (-blockM k / lam)) := by
            calc blockQ k = blockQ k * 1 := (mul_one _).symm
              _ = blockQ k * (Real.exp (-blockM k / lam) * Real.exp (blockM k / lam)) := by
                  rw [hexp]
              _ = _ := by ring
        _ ≤ Real.exp (blockM k / lam) * blockAK βstar k lam :=
            mul_le_mul_of_nonneg_left hAK_ge (Real.exp_pos _).le
    have hsq_le : Real.sqrt (blockQ k / blockAK βstar k lam) ≤
        Real.sqrt 2 * Real.exp (2 * blockD k * lam⁻¹) := by
      have h1le : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      have heq : Real.exp (blockM k / lam) =
          Real.exp (2 * blockD k * lam⁻¹) * Real.exp (2 * blockD k * lam⁻¹) := by
        rw [← Real.exp_add, blockM_eq, div_eq_mul_inv]; ring_nf
      calc Real.sqrt (blockQ k / blockAK βstar k lam)
          ≤ Real.sqrt (Real.exp (blockM k / lam)) := Real.sqrt_le_sqrt hdiv_le
        _ = Real.exp (2 * blockD k * lam⁻¹) := by
            rw [heq, Real.sqrt_mul_self (Real.exp_pos _).le]
        _ ≤ Real.sqrt 2 * Real.exp (2 * blockD k * lam⁻¹) :=
            le_mul_of_one_le_left (Real.exp_pos _).le h1le
    have hexp_eq : Real.exp (2 * blockD k * lam⁻¹) * Real.exp (-blockD k * (βstar k + lam⁻¹)) =
        Real.exp (-blockD k * |lam⁻¹ - βstar k|) := by
      rw [← Real.exp_add, abs_of_nonpos (sub_nonpos.mpr hle)]
      congr 1; ring
    calc (blockS βstar lam)⁻¹ * Real.sqrt (blockQ k / blockAK βstar k lam) *
          ((1 / 10 : ℝ) * ((k : ℝ) + 1)) * Real.exp (-blockD k * (βstar k + lam⁻¹))
        ≤ (blockS βstar lam)⁻¹ * (Real.sqrt 2 * Real.exp (2 * blockD k * lam⁻¹)) *
            ((1 / 10 : ℝ) * ((k : ℝ) + 1)) * Real.exp (-blockD k * (βstar k + lam⁻¹)) := by
          gcongr
      _ = (Real.sqrt 2 / (10 * blockS βstar lam)) * ((k : ℝ) + 1) *
            (Real.exp (2 * blockD k * lam⁻¹) * Real.exp (-blockD k * (βstar k + lam⁻¹))) := by
          ring
      _ = _ := by rw [hexp_eq]

theorem blockR_one_mul_H_sq_at_inv {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) :
    ((k : ℝ) + 1) / (10 * Real.sqrt 2) ≤
      blockR βstar k 1 ((βstar k)⁻¹) * blockH k ^ 2 := by
  have hβk : 0 < βstar k := (div_pos one_pos (by positivity)).trans_le (hβ.lo k)
  have hlam : 0 < (βstar k)⁻¹ := inv_pos.mpr hβk
  have hS_pos : 0 < blockS βstar ((βstar k)⁻¹) := blockS_pos hβ hlam
  have hS_le : blockS βstar ((βstar k)⁻¹) ≤ 1 := blockS_le_one hβ hlam
  have hS_inv : 1 ≤ (blockS βstar ((βstar k)⁻¹))⁻¹ := (one_le_inv₀ hS_pos).mpr hS_le
  have hAK_le := blockAK_at_inv_le hβ k
  have hdiv_ge : Real.exp (blockM k * βstar k) / 2 ≤
      blockQ k / blockAK βstar k ((βstar k)⁻¹) := by
    rw [le_div_iff₀ (blockAK_pos hβ k (βstar k)⁻¹)]
    have hexp : Real.exp (blockM k * βstar k) * Real.exp (-blockM k * βstar k) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    calc Real.exp (blockM k * βstar k) / 2 * blockAK βstar k ((βstar k)⁻¹)
        ≤ Real.exp (blockM k * βstar k) / 2 *
            (2 * blockQ k * Real.exp (-blockM k * βstar k)) := by gcongr
      _ = blockQ k * (Real.exp (blockM k * βstar k) * Real.exp (-blockM k * βstar k)) := by ring
      _ = blockQ k := by rw [hexp, mul_one]
  have hsq_ge : Real.exp (2 * blockD k * βstar k) / Real.sqrt 2 ≤
      Real.sqrt (blockQ k / blockAK βstar k ((βstar k)⁻¹)) := by
    have heq : Real.exp (blockM k * βstar k) / 2 =
        (Real.exp (2 * blockD k * βstar k) * Real.exp (2 * blockD k * βstar k)) / 2 := by
      rw [← Real.exp_add, blockM_eq]; ring_nf
    calc Real.exp (2 * blockD k * βstar k) / Real.sqrt 2
        = Real.sqrt ((Real.exp (2 * blockD k * βstar k) *
            Real.exp (2 * blockD k * βstar k)) / 2) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul_self (Real.exp_pos _).le]
      _ = Real.sqrt (Real.exp (blockM k * βstar k) / 2) := by rw [← heq]
      _ ≤ Real.sqrt (blockQ k / blockAK βstar k ((βstar k)⁻¹)) := Real.sqrt_le_sqrt hdiv_ge
  have hR1 : blockR βstar k 1 ((βstar k)⁻¹) * blockH k ^ 2 =
      (blockS βstar ((βstar k)⁻¹))⁻¹ *
        Real.sqrt (blockQ k / blockAK βstar k ((βstar k)⁻¹)) *
        ((1 / 10 : ℝ) * ((k : ℝ) + 1)) * Real.exp (-2 * blockD k * βstar k) := by
    rw [blockR, blockP_one, blockCostVal_self_one]
    calc (blockS βstar ((βstar k)⁻¹))⁻¹ * Real.sqrt (blockQ k / blockAK βstar k ((βstar k)⁻¹)) *
          blockB βstar k * Real.exp (-blockD k / (βstar k)⁻¹) * blockH k ^ 2
        = (blockS βstar ((βstar k)⁻¹))⁻¹ *
            Real.sqrt (blockQ k / blockAK βstar k ((βstar k)⁻¹)) *
            (blockB βstar k * blockH k ^ 2) * Real.exp (-blockD k / (βstar k)⁻¹) := by ring
      _ = (blockS βstar ((βstar k)⁻¹))⁻¹ *
            Real.sqrt (blockQ k / blockAK βstar k ((βstar k)⁻¹)) *
            ((1 / 10 : ℝ) * ((k : ℝ) + 1) * Real.exp (-blockD k * βstar k)) *
            Real.exp (-blockD k * βstar k) := by
          rw [blockB_mul_H_sq, blockB_moment_def, div_inv_eq_mul]
      _ = (blockS βstar ((βstar k)⁻¹))⁻¹ *
            Real.sqrt (blockQ k / blockAK βstar k ((βstar k)⁻¹)) *
            ((1 / 10 : ℝ) * ((k : ℝ) + 1)) *
            (Real.exp (-blockD k * βstar k) * Real.exp (-blockD k * βstar k)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hexp1 : Real.exp (2 * blockD k * βstar k) * Real.exp (-2 * blockD k * βstar k) = 1 := by
    rw [← Real.exp_add, show 2 * blockD k * βstar k + -2 * blockD k * βstar k = 0 by ring,
      Real.exp_zero]
  rw [hR1]
  calc ((k : ℝ) + 1) / (10 * Real.sqrt 2)
      = 1 * (Real.exp (2 * blockD k * βstar k) / Real.sqrt 2) *
          ((1 / 10 : ℝ) * ((k : ℝ) + 1)) * Real.exp (-2 * blockD k * βstar k) := by
        rw [show 1 * (Real.exp (2 * blockD k * βstar k) / Real.sqrt 2) *
            ((1 / 10 : ℝ) * ((k : ℝ) + 1)) * Real.exp (-2 * blockD k * βstar k) =
            ((k : ℝ) + 1) / (10 * Real.sqrt 2) *
              (Real.exp (2 * blockD k * βstar k) * Real.exp (-2 * blockD k * βstar k)) by ring,
          hexp1, mul_one]
    _ ≤ (blockS βstar ((βstar k)⁻¹))⁻¹ *
          Real.sqrt (blockQ k / blockAK βstar k ((βstar k)⁻¹)) *
          ((1 / 10 : ℝ) * ((k : ℝ) + 1)) * Real.exp (-2 * blockD k * βstar k) := by
        gcongr

/-! ### 2. Best-response coupling measure and finite second moments -/

/-- Explicit diagonal-block coupling `\rho_\Lambda` on `ℝ^1 × ℝ^1`. -/
def blockBestCouplingMeasure (βstar : ℕ → ℝ) (lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  Measure.sum fun a : ℕ × Fin 3 ↦
    ENNReal.ofReal (blockR1 βstar a lam) • Measure.dirac (blockPtX a, blockPtY a.1)

theorem blockBestCouplingMeasure_def (βstar : ℕ → ℝ) (lam : ℝ) :
    blockBestCouplingMeasure βstar lam =
      Measure.sum fun a : ℕ × Fin 3 ↦
        ENNReal.ofReal (blockR1 βstar a lam) • Measure.dirac (blockPtX a, blockPtY a.1) := (rfl)

theorem blockBestCouplingMeasure_isProbabilityMeasure {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (blockBestCouplingMeasure βstar lam) := by
  refine ⟨?_⟩
  rw [blockBestCouplingMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun a : ℕ × Fin 3 ↦ blockR1 βstar a lam)
      (fun a ↦ (blockR_pos hβ a.1 a.2 hlam).le) (summable_blockR1 hβ hlam),
    tsum_blockR1 hβ hlam, ENNReal.ofReal_one]

theorem blockBestCouplingMeasure_singleton (βstar : ℕ → ℝ) (a : ℕ × Fin 3) (j : ℕ) (lam : ℝ) :
    blockBestCouplingMeasure βstar lam {(blockPtX a, blockPtY j)} =
      if j = a.1 then ENNReal.ofReal (blockR1 βstar a lam) else 0 := by
  rw [blockBestCouplingMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
  split_ifs with hja
  · subst hja
    rw [tsum_eq_single a]
    · simp
    · intro b hb
      have hne : (blockPtX a, blockPtY a.1) ≠ (blockPtX b, blockPtY b.1) := fun h ↦ by
        rw [Prod.mk.injEq] at h
        exact hb (blockPtX_injective h.1).symm
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]
  · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hzero : ∀ b : ℕ × Fin 3,
        ENNReal.ofReal (blockR1 βstar b lam) *
          Set.indicator {(blockPtX a, blockPtY j)} 1 (blockPtX b, blockPtY b.1) = 0 :=
      fun b ↦ by
        have hne : (blockPtX b, blockPtY b.1) ≠ (blockPtX a, blockPtY j) := fun h ↦ by
          rw [Prod.mk.injEq] at h
          have ha : b = a := blockPtX_injective h.1
          have hj : b.1 = j := blockPtY_injective h.2
          exact hja (ha ▸ hj.symm)
        rw [Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne), mul_zero]
    simp_rw [hzero, tsum_zero]

theorem blockBestCouplingMeasure_fst_eq (βstar : ℕ → ℝ) (lam : ℝ) :
    (blockBestCouplingMeasure βstar lam).fst =
      Measure.sum fun a : ℕ × Fin 3 ↦
        ENNReal.ofReal (blockR1 βstar a lam) • Measure.dirac (blockPtX a) := by
  ext s hs
  rw [Measure.fst_apply hs, blockBestCouplingMeasure,
    Measure.sum_apply _ (measurable_fst hs), Measure.sum_apply _ hs]
  congr 1; ext a
  by_cases h : blockPtX a ∈ s <;>
    simp [Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs, h]

theorem blockBestCouplingMeasure_snd_eq {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    (blockBestCouplingMeasure βstar lam).snd =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (blockR2 βstar k lam) • Measure.dirac (blockPtY k) := by
  ext s hs
  rw [Measure.snd_apply hs, blockBestCouplingMeasure,
    Measure.sum_apply _ (measurable_snd hs), Measure.sum_apply _ hs]
  rw [tsum_prod' (f := fun a : ℕ × Fin 3 ↦
    (ENNReal.ofReal (blockR1 βstar a lam) •
      Measure.dirac (blockPtX a, blockPtY a.1)) (Prod.snd ⁻¹' s))]
  congr 1; ext k
  by_cases h : blockPtY k ∈ s
  · simp [Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs, h,
      tsum_fintype, blockR1_def, blockR2_def,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (blockR_pos hβ k i hlam).le]
  · simp [Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs, h]

theorem blockBestCouplingMeasure_fst_singleton (βstar : ℕ → ℝ) (a : ℕ × Fin 3) (lam : ℝ) :
    (blockBestCouplingMeasure βstar lam).fst {blockPtX a} =
      ENNReal.ofReal (blockR1 βstar a lam) := by
  rw [blockBestCouplingMeasure_fst_eq, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single a]
  · simp
  · intro b hb
    have hne : blockPtX a ≠ blockPtX b := fun h ↦ hb (blockPtX_injective h).symm
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]

theorem blockBestCouplingMeasure_snd_singleton {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    (j : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (blockBestCouplingMeasure βstar lam).snd {blockPtY j} =
      ENNReal.ofReal (blockR2 βstar j lam) := by
  rw [blockBestCouplingMeasure_snd_eq hβ hlam, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single j]
  · simp
  · intro m hm
    have hne : blockPtY j ≠ blockPtY m := fun h ↦ hm (blockPtY_injective h).symm
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]

theorem blockBestCouplingMeasure_fst_compl_range (βstar : ℕ → ℝ) (lam : ℝ) :
    (blockBestCouplingMeasure βstar lam).fst (Set.range blockPtX)ᶜ = 0 := by
  rw [blockBestCouplingMeasure_fst_eq, Measure.sum_apply_eq_zero]
  intro a
  simp [Measure.dirac_apply' _ (Set.Countable.measurableSet (Set.countable_range _)).compl]

theorem blockBestCouplingMeasure_snd_compl_range {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    (blockBestCouplingMeasure βstar lam).snd (Set.range blockPtY)ᶜ = 0 := by
  rw [blockBestCouplingMeasure_snd_eq hβ hlam, Measure.sum_apply_eq_zero]
  intro j
  simp [Measure.dirac_apply' _ (Set.Countable.measurableSet (Set.countable_range _)).compl]

theorem blockBestCouplingMeasure_fst_hasFiniteMoment {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.HasFiniteMoment 2 (blockBestCouplingMeasure βstar lam).fst := by
  have hs_sum : Summable fun a : ℕ × Fin 3 ↦ blockR1 βstar a lam * ‖blockPtX a‖ ^ 2 := by
    refine (summable_prod_of_nonneg fun a ↦
      mul_nonneg (blockR_pos hβ a.1 a.2 hlam).le (sq_nonneg _)).2
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simp only [tsum_fintype, Fin.sum_univ_three]
    have h02 : Summable fun k : ℕ ↦
        (blockS βstar lam)⁻¹ * (9 * (blockQ k * ((k : ℝ) + 1) ^ 2)) :=
      ((summable_blockQ_mul_pow 2).mul_left 9).mul_left (blockS βstar lam)⁻¹
    have h1 : Summable fun k : ℕ ↦
        (Real.sqrt 2 / (10 * blockS βstar lam)) *
          ((k : ℝ) + 1) * Real.exp (-blockD k * |lam⁻¹ - βstar k|) := by
      have htail := (hβ.summable_tail lam⁻¹ (inv_pos.mpr hlam)).mul_left
        (Real.sqrt 2 / (10 * blockS βstar lam))
      simpa only [blockD_def, mul_assoc] using htail
    refine Summable.of_nonneg_of_le (fun k ↦ add_nonneg (add_nonneg
      (mul_nonneg (blockR_pos hβ k 0 hlam).le (sq_nonneg _))
      (mul_nonneg (blockR_pos hβ k 1 hlam).le (sq_nonneg _)))
      (mul_nonneg (blockR_pos hβ k 2 hlam).le (sq_nonneg _))) (fun k ↦ ?_)
      ((h02.add h02).add h1)
    have hle_r : ∀ i : Fin 3, blockR βstar k i lam ≤ (blockS βstar lam)⁻¹ * blockQ k :=
      fun i ↦ by
        calc blockR βstar k i lam
            ≤ blockR2 βstar k lam :=
              Finset.single_le_sum (fun j _ ↦ (blockR_pos hβ k j hlam).le) (Finset.mem_univ i)
          _ ≤ (blockS βstar lam)⁻¹ * blockQ k := blockR2_le hβ k hlam
    have hle0 : blockR βstar k 0 lam * ‖blockPtX (k, 0)‖ ^ 2 ≤
        (blockS βstar lam)⁻¹ * (9 * (blockQ k * ((k : ℝ) + 1) ^ 2)) := by
      calc blockR βstar k 0 lam * ‖blockPtX (k, 0)‖ ^ 2
          ≤ ((blockS βstar lam)⁻¹ * blockQ k) * (9 * ((k : ℝ) + 1) ^ 2) :=
            mul_le_mul (hle_r 0) (norm_blockPtX_sq_le k 0 (Or.inl rfl))
              (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr (blockS_pos hβ hlam).le)
                (blockQ_pos k).le)
        _ = _ := by ring
    have hle2 : blockR βstar k 2 lam * ‖blockPtX (k, 2)‖ ^ 2 ≤
        (blockS βstar lam)⁻¹ * (9 * (blockQ k * ((k : ℝ) + 1) ^ 2)) := by
      calc blockR βstar k 2 lam * ‖blockPtX (k, 2)‖ ^ 2
          ≤ ((blockS βstar lam)⁻¹ * blockQ k) * (9 * ((k : ℝ) + 1) ^ 2) :=
            mul_le_mul (hle_r 2) (norm_blockPtX_sq_le k 2 (Or.inr rfl))
              (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr (blockS_pos hβ hlam).le)
                (blockQ_pos k).le)
        _ = _ := by ring
    have hle1 : blockR βstar k 1 lam * ‖blockPtX (k, 1)‖ ^ 2 ≤
        (Real.sqrt 2 / (10 * blockS βstar lam)) *
          ((k : ℝ) + 1) * Real.exp (-blockD k * |lam⁻¹ - βstar k|) := by
      rw [norm_blockPtX_one]
      exact blockR_one_mul_H_sq_le hβ k hlam
    linarith
  have : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam) :=
    blockBestCouplingMeasure_isProbabilityMeasure hβ hlam
  have : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam).fst := inferInstance
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
    ENNReal.ofNat_ne_top 0]
  simp only [ENNReal.toReal_ofNat, edist_zero_left]
  rw [blockBestCouplingMeasure_fst_eq, lintegral_sum_measure]
  have heq : ∀ a : ℕ × Fin 3,
      ∫⁻ x, (‖x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂
        (ENNReal.ofReal (blockR1 βstar a lam) • Measure.dirac (blockPtX a)) =
      ENNReal.ofReal (blockR1 βstar a lam * ‖blockPtX a‖ ^ 2) := fun a ↦ by
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.rpow_two,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_pow (norm_nonneg _),
      blockR1_def, ← ENNReal.ofReal_mul (blockR_pos hβ a.1 a.2 hlam).le]
  simp_rw [heq]
  exact hs_sum.tsum_ofReal_ne_top

theorem blockBestCouplingMeasure_snd_hasFiniteMoment {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.HasFiniteMoment 2 (blockBestCouplingMeasure βstar lam).snd := by
  have hs_sum : Summable fun j : ℕ ↦ blockR2 βstar j lam * ((j : ℝ) + 1) ^ 2 := by
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (blockR2_pos hβ j hlam).le (sq_nonneg _)) (fun j ↦ ?_)
      ((summable_blockQ_mul_pow 2).mul_left (blockS βstar lam)⁻¹)
    calc blockR2 βstar j lam * ((j : ℝ) + 1) ^ 2
        ≤ ((blockS βstar lam)⁻¹ * blockQ j) * ((j : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (blockR2_le hβ j hlam) (sq_nonneg _)
      _ = (blockS βstar lam)⁻¹ * (blockQ j * ((j : ℝ) + 1) ^ 2) := by ring
  have : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam) :=
    blockBestCouplingMeasure_isProbabilityMeasure hβ hlam
  have : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam).snd := inferInstance
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
    ENNReal.ofNat_ne_top 0]
  simp only [ENNReal.toReal_ofNat, edist_zero_left]
  rw [blockBestCouplingMeasure_snd_eq hβ hlam, lintegral_sum_measure]
  have heq : ∀ j : ℕ,
      ∫⁻ y, (‖y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂
        (ENNReal.ofReal (blockR2 βstar j lam) • Measure.dirac (blockPtY j)) =
      ENNReal.ofReal (blockR2 βstar j lam * ((j : ℝ) + 1) ^ 2) := fun j ↦ by
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.rpow_two,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_blockPtY_eq,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (blockR2_pos hβ j hlam).le]
  simp_rw [heq]
  exact hs_sum.tsum_ofReal_ne_top

/-- Packaged `WassersteinSpace 2` best-response candidate coupling for `(blockCost, blockMu βstar,
blockNu)` at `\Lambda > 0`. -/
def blockBestCoupling {βstar : ℕ → ℝ} (hβ : BlockParam βstar) {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
  have : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam) :=
    blockBestCouplingMeasure_isProbabilityMeasure hβ hlam
  wassersteinOfCoupling (blockBestCouplingMeasure βstar lam)
    (blockBestCouplingMeasure_fst_hasFiniteMoment hβ hlam)
    (blockBestCouplingMeasure_snd_hasFiniteMoment hβ hlam)

theorem coe_blockBestCoupling {βstar : ℕ → ℝ} (hβ : BlockParam βstar) {lam : ℝ} (hlam : 0 < lam) :
    (blockBestCoupling hβ hlam).toProbabilityMeasure.toMeasure =
      jointOfCoupling (blockBestCouplingMeasure βstar lam) := by
  have : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam) :=
    blockBestCouplingMeasure_isProbabilityMeasure hβ hlam
  exact coe_wassersteinOfCoupling _ _ _

theorem blockBestCoupling_fst_eq {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    (marginalFst (blockBestCoupling hβ hlam).toProbabilityMeasure).toMeasure =
      (blockBestCouplingMeasure βstar lam).fst := by
  have : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam) :=
    blockBestCouplingMeasure_isProbabilityMeasure hβ hlam
  rw [blockBestCoupling, coe_marginalFst, coe_wassersteinOfCoupling, jointOfCoupling_def,
    Measure.map_map (jointProjLeft 1 1).continuous.measurable (MeasurableEquiv.measurable _)]
  have hcomp : ((jointProjLeft 1 1) ∘ ⇑(MeasurableEquiv.toLp 2
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) = Prod.fst :=
    funext fun z ↦ by simp
  rw [hcomp]; rfl

theorem blockBestCoupling_snd_eq {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    (marginalSnd (blockBestCoupling hβ hlam).toProbabilityMeasure).toMeasure =
      (blockBestCouplingMeasure βstar lam).snd := by
  have : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam) :=
    blockBestCouplingMeasure_isProbabilityMeasure hβ hlam
  rw [blockBestCoupling, coe_marginalSnd, coe_wassersteinOfCoupling, jointOfCoupling_def,
    Measure.map_map (jointProjRight 1 1).continuous.measurable (MeasurableEquiv.measurable _)]
  have hcomp : ((jointProjRight 1 1) ∘ ⇑(MeasurableEquiv.toLp 2
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) = Prod.snd :=
    funext fun z ↦ by simp
  rw [hcomp]; rfl

theorem blockBestCoupling_singleton {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) (a : ℕ × Fin 3) (j : ℕ) :
    (blockBestCoupling hβ hlam).toProbabilityMeasure.toMeasure {blockPtZ a j} =
      if j = a.1 then ENNReal.ofReal (blockR1 βstar a lam) else 0 := by
  have : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam) :=
    blockBestCouplingMeasure_isProbabilityMeasure hβ hlam
  rw [blockBestCoupling, coe_wassersteinOfCoupling, jointOfCoupling_def,
    Measure.map_apply (MeasurableEquiv.measurable _) (measurableSet_singleton _)]
  have hpre : (MeasurableEquiv.toLp 2
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ⁻¹' {blockPtZ a j} =
      {(blockPtX a, blockPtY j)} := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, MeasurableEquiv.coe_toLp,
      blockPtZ_def]
    constructor <;> intro h
    · exact congrArg WithLp.ofLp h
    · exact congrArg (WithLp.toLp 2) h
  rw [hpre, blockBestCouplingMeasure_singleton]

theorem blockBestCoupling_compl_range {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    (blockBestCoupling hβ hlam).toProbabilityMeasure.toMeasure
      (Set.range fun p : (ℕ × Fin 3) × ℕ ↦ blockPtZ p.1 p.2)ᶜ = 0 := by
  have : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam) :=
    blockBestCouplingMeasure_isProbabilityMeasure hβ hlam
  have hm_compl : MeasurableSet
      ((MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ⁻¹'
        (Set.range fun p : (ℕ × Fin 3) × ℕ ↦ blockPtZ p.1 p.2)ᶜ) :=
    (Set.Countable.measurableSet (Set.countable_range _)).compl.preimage
      (MeasurableEquiv.measurable _)
  rw [blockBestCoupling, coe_wassersteinOfCoupling, jointOfCoupling_def,
    Measure.map_apply (MeasurableEquiv.measurable _)
      (Set.Countable.measurableSet (Set.countable_range _)).compl]
  rw [blockBestCouplingMeasure, Measure.sum_apply_eq_zero]
  intro a
  have hnot : (blockPtX a, blockPtY a.1) ∉
      ((MeasurableEquiv.toLp 2 _) ⁻¹'
        (Set.range fun p : (ℕ × Fin 3) × ℕ ↦ blockPtZ p.1 p.2)ᶜ) := by
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not, Set.mem_range,
      MeasurableEquiv.coe_toLp]
    exact ⟨(a, a.1), blockPtZ_def a a.1⟩
  rw [smul_apply, Measure.dirac_apply' _ hm_compl, Set.indicator_of_notMem hnot, smul_zero]

/-! ### 3. Discrete measure/KL helpers and Euler-Lagrange potential identities -/

theorem measure_eq_of_discrete_range_eq {ι X : Type*} [Countable ι]
    [MeasurableSpace X] [MeasurableSingletonClass X] {f : ι → X} (hf : Function.Injective f)
    {μ ν : Measure X} (hμ : μ (Set.range f)ᶜ = 0) (hν : ν (Set.range f)ᶜ = 0)
    (heq : ∀ i : ι, μ {f i} = ν {f i}) : μ = ν := by
  ext E hE
  have hsplit : ∀ τ : Measure X, τ (Set.range f)ᶜ = 0 →
      τ E = ∑' i : ι, τ (E ∩ {f i}) := fun τ hτ ↦ by
    have hE_eq : τ E = τ (E ∩ Set.range f) := by
      have hdisj : Disjoint (E ∩ Set.range f) (E \ Set.range f) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
      have hunion : (E ∩ Set.range f) ∪ (E \ Set.range f) = E := Set.inter_union_sdiff E _
      have hnull : τ (E \ Set.range f) = 0 :=
        measure_mono_null (fun _ h ↦ h.2) hτ
      have hm2 : MeasurableSet (E \ Set.range f) :=
        hE.diff (Set.countable_range f).measurableSet
      calc τ E = τ ((E ∩ Set.range f) ∪ (E \ Set.range f)) := by rw [hunion]
        _ = τ (E ∩ Set.range f) + τ (E \ Set.range f) := measure_union hdisj hm2
        _ = τ (E ∩ Set.range f) := by rw [hnull, add_zero]
    have hEi : E ∩ Set.range f = ⋃ i : ι, (E ∩ {f i}) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
      tauto
    have hpair : Pairwise (Function.onFun Disjoint fun i : ι ↦ E ∩ {f i}) := fun i j hij ↦
      Set.disjoint_left.2 fun x hx1 hx2 ↦
        hij (hf (by rw [← Set.mem_singleton_iff.mp hx1.2, ← Set.mem_singleton_iff.mp hx2.2]))
    rw [hE_eq, hEi, measure_iUnion hpair fun i ↦ hE.inter (measurableSet_singleton _)]
  rw [hsplit μ hμ, hsplit ν hν]
  congr 1; ext i
  by_cases hi : f i ∈ E
  · have h1 : E ∩ {f i} = {f i} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hi)
    rw [h1, heq i]
  · have h1 : E ∩ {f i} = ∅ := Set.inter_singleton_eq_empty.mpr hi
    rw [h1, measure_empty, measure_empty]

theorem lintegral_discrete_range {ι X : Type*} [Countable ι]
    [MeasurableSpace X] [MeasurableSingletonClass X] {f : ι → X} (hf : Function.Injective f)
    {μ : Measure X} (hμ : μ (Set.range f)ᶜ = 0) (g : X → ℝ≥0∞) :
    ∫⁻ x, g x ∂μ = ∑' i : ι, g (f i) * μ {f i} := by
  have hm : MeasurableSet (Set.range f) := (Set.countable_range f).measurableSet
  have h1 : ∫⁻ x, g x ∂μ = ∫⁻ x in Set.range f, g x ∂μ := by
    have hdisj : Disjoint (Set.range f) (Set.range f)ᶜ := disjoint_compl_right
    calc ∫⁻ x, g x ∂μ
        = ∫⁻ x in (Set.range f ∪ (Set.range f)ᶜ), g x ∂μ := by
          rw [Set.union_compl_self, Measure.restrict_univ]
      _ = (∫⁻ x in Set.range f, g x ∂μ) + ∫⁻ x in (Set.range f)ᶜ, g x ∂μ :=
          lintegral_union hm.compl hdisj
      _ = ∫⁻ x in Set.range f, g x ∂μ := by
          rw [Measure.restrict_eq_zero.2 hμ, lintegral_zero_measure, add_zero]
  rw [h1, lintegral_countable _ (Set.countable_range f)]
  let e : ι ≃ Set.range f := Equiv.ofInjective f hf
  rw [← e.tsum_eq fun x : Set.range f ↦ g x * μ {x.1}]
  rfl

theorem ac_of_discrete_compl_null {ι X : Type*}
    [MeasurableSpace X] {f : ι → X} {μ ν : Measure X}
    (hμ : μ (Set.range f)ᶜ = 0) (hν : ∀ i : ι, 0 < ν {f i}) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun E _ hνE ↦ ?_
  have hsub : E ⊆ (Set.range f)ᶜ := by
    rintro x hxE ⟨i, rfl⟩
    exact (hν i).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hxE) hνE)
  exact measure_mono_null hsub hμ

theorem rnDeriv_discrete_atom {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (x : X) (hν_pos : 0 < ν {x}) :
    (μ.rnDeriv ν x).toReal = (μ {x}).toReal / (ν {x}).toReal := by
  have heq : μ.rnDeriv ν x * ν {x} = μ {x} := by
    calc μ.rnDeriv ν x * ν {x}
        = ∫⁻ y in {x}, μ.rnDeriv ν y ∂ν := (lintegral_singleton (μ.rnDeriv ν) x).symm
      _ = μ {x} := Measure.setLIntegral_rnDeriv hμν {x}
  have hν_ne : ν {x} ≠ ⊤ := measure_ne_top ν {x}
  have hμ_ne : μ {x} ≠ ⊤ := measure_ne_top μ {x}
  have hrn_ne : μ.rnDeriv ν x ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_mul hν_pos.ne'] at heq
    exact hμ_ne heq.symm
  have htoReal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul] at htoReal
  have hν_real : 0 < (ν {x}).toReal := ENNReal.toReal_pos hν_pos.ne' hν_ne
  exact (eq_div_iff hν_real.ne').mpr htoReal

theorem klDiv_discrete_eq_tsum {ι X : Type*} [Countable ι]
    [MeasurableSpace X] [MeasurableSingletonClass X] {f : ι → X} (hf : Function.Injective f)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hν_c : ν (Set.range f)ᶜ = 0)
    (w s : ι → ℝ) (hw : ∀ i, 0 < w i) (hν_eq : ∀ i, ν {f i} = ENNReal.ofReal (w i))
    (hμ_eq : ∀ i, μ {f i} = ENNReal.ofReal (s i)) (hs : ∀ i, 0 ≤ s i) :
    klDiv μ ν = ∑' i : ι, ENNReal.ofReal (w i * klFun (s i / w i)) := by
  rw [klDiv_eq_lintegral_klFun_of_ac hμν, lintegral_discrete_range hf hν_c]
  congr 1; ext i
  have hν_pos : 0 < ν {f i} := by rw [hν_eq i, ENNReal.ofReal_pos]; exact hw i
  have hrn : (μ.rnDeriv ν (f i)).toReal = s i / w i := by
    rw [rnDeriv_discrete_atom hμν (f i) hν_pos, hμ_eq i, hν_eq i,
      ENNReal.toReal_ofReal (hs i), ENNReal.toReal_ofReal (hw i).le]
  rw [hrn, hν_eq i, ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg (hs i) (hw i).le)), mul_comm]

theorem klFun_change_base {w r s : ℝ} (hw : 0 < w) (hr : 0 < r) (hs : 0 ≤ s) :
    w * klFun (s / w) = r * klFun (s / r) + s * Real.log (r / w) + (w - r) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [klFun_zero]
  · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    simp only [klFun_apply]
    rw [Real.log_div hsp.ne' hw.ne', Real.log_div hsp.ne' hr.ne', Real.log_div hr.ne' hw.ne']
    field_simp [hw.ne', hr.ne']
    ring

theorem block_potential_decomp (βstar : ℕ → ℝ) (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) (a : ℕ × Fin 3) (j : ℕ) :
    Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) +
        Real.log (blockR2 βstar j lam / blockQ j) +
        blockCostVal a.1 a.2 j / lam + 2 * Real.log (blockS βstar lam) =
      if j = a.1 then 0
      else (Real.log (blockQ a.1 / blockAK βstar a.1 lam) -
          Real.log (blockQ j / blockAK βstar j lam)) / 2 +
        (blockM a.1 + blockM j + 1 - blockCostVal a.1 a.2 a.1) / lam := by
  have hS : 0 < blockS βstar lam := blockS_pos hβ hlam
  have hq1 : 0 < blockQ a.1 := blockQ_pos a.1
  have hq2 : 0 < blockQ j := blockQ_pos j
  have hAK1 : 0 < blockAK βstar a.1 lam := blockAK_pos hβ a.1 lam
  have hAK2 : 0 < blockAK βstar j lam := blockAK_pos hβ j lam
  have hp : 0 < blockP βstar a.1 a.2 := blockP_pos hβ a.1 a.2
  have h1 : blockR1 βstar a lam / blockP βstar a.1 a.2 =
      (blockS βstar lam)⁻¹ * Real.sqrt (blockQ a.1 / blockAK βstar a.1 lam) *
        Real.exp (-blockCostVal a.1 a.2 a.1 / lam) := by
    rw [blockR1, blockR]
    field_simp [hp.ne']
  have h2 : blockR2 βstar j lam / blockQ j =
      (blockS βstar lam)⁻¹ * Real.sqrt (blockAK βstar j lam / blockQ j) := by
    rw [blockR2_eq hβ j]
    have hsq : Real.sqrt (blockQ j * blockAK βstar j lam) / blockQ j =
        Real.sqrt (blockAK βstar j lam / blockQ j) := by
      calc Real.sqrt (blockQ j * blockAK βstar j lam) / blockQ j
          = (Real.sqrt (blockQ j) * Real.sqrt (blockAK βstar j lam)) /
              (Real.sqrt (blockQ j) * Real.sqrt (blockQ j)) := by
            rw [Real.sqrt_mul hq2.le, Real.mul_self_sqrt hq2.le]
        _ = Real.sqrt (blockAK βstar j lam) / Real.sqrt (blockQ j) := by
            field_simp [Real.sqrt_ne_zero'.mpr hq2]
        _ = Real.sqrt (blockAK βstar j lam / blockQ j) := (Real.sqrt_div hAK2.le _).symm
    calc (blockS βstar lam)⁻¹ * Real.sqrt (blockQ j * blockAK βstar j lam) / blockQ j
        = (blockS βstar lam)⁻¹ * (Real.sqrt (blockQ j * blockAK βstar j lam) / blockQ j) := by
          ring
      _ = _ := by rw [hsq]
  have hlog1 : Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) =
      -Real.log (blockS βstar lam) +
        Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 - blockCostVal a.1 a.2 a.1 / lam := by
    rw [h1, Real.log_mul (mul_pos (inv_pos.mpr hS) (Real.sqrt_pos.mpr (div_pos hq1 hAK1))).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (inv_pos.mpr hS).ne' (Real.sqrt_pos.mpr (div_pos hq1 hAK1)).ne',
      Real.log_inv, Real.log_sqrt (div_nonneg hq1.le hAK1.le), Real.log_exp]
    ring
  have hlog2 : Real.log (blockR2 βstar j lam / blockQ j) =
      -Real.log (blockS βstar lam) - Real.log (blockQ j / blockAK βstar j lam) / 2 := by
    rw [h2, Real.log_mul (inv_pos.mpr hS).ne' (Real.sqrt_pos.mpr (div_pos hAK2 hq2)).ne',
      Real.log_inv, Real.log_sqrt (div_nonneg hAK2.le hq2.le),
      ← inv_div (blockQ j) (blockAK βstar j lam), Real.log_inv]
    ring
  rw [hlog1, hlog2]
  split_ifs with hj
  · subst hj; ring
  · rw [blockCostVal_of_ne _ _ hj]; ring

theorem block_log_ratio_bounds {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ)
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ Real.log (blockQ k / blockAK βstar k lam) ∧
      Real.log (blockQ k / blockAK βstar k lam) ≤ blockM k / lam := by
  have hq : 0 < blockQ k := blockQ_pos k
  have hAK : 0 < blockAK βstar k lam := blockAK_pos hβ k lam
  constructor
  · exact Real.log_nonneg ((one_le_div hAK).mpr (blockAK_le_blockQ hβ k hlam))
  · have hle : blockQ k / blockAK βstar k lam ≤ Real.exp (blockM k / lam) := by
      rw [div_le_iff₀ hAK]
      have hexp : Real.exp (blockM k / lam) * Real.exp (-blockM k / lam) = 1 := by
        rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
      calc blockQ k = Real.exp (blockM k / lam) * (blockQ k * Real.exp (-blockM k / lam)) := by
            rw [mul_left_comm, hexp, mul_one]
        _ ≤ Real.exp (blockM k / lam) * blockAK βstar k lam :=
            mul_le_mul_of_nonneg_left (blockQ_mul_exp_le_blockAK k hlam) (Real.exp_pos _).le
    exact (Real.log_le_iff_le_exp (div_pos hq hAK)).mpr hle

theorem block_offdiag_gap_ge {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) (a : ℕ × Fin 3) {j : ℕ} (hj : j ≠ a.1) :
    3 / lam ≤
      Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) +
        Real.log (blockR2 βstar j lam / blockQ j) +
        blockCostVal a.1 a.2 j / lam + 2 * Real.log (blockS βstar lam) := by
  rw [block_potential_decomp βstar hβ hlam a j]
  simp only [hj, ↓reduceIte]
  have ⟨h1_lo, _⟩ := block_log_ratio_bounds hβ a.1 hlam
  have ⟨_, h2_hi⟩ := block_log_ratio_bounds hβ j hlam
  have hc_le : blockCostVal a.1 a.2 a.1 ≤ blockM a.1 := blockCostVal_self_le_blockM a.1 a.2
  have hm_ge := blockM_ge_four j
  have hdiff : (blockM j / 2 + 1) / lam ≤
      (Real.log (blockQ a.1 / blockAK βstar a.1 lam) -
          Real.log (blockQ j / blockAK βstar j lam)) / 2 +
        (blockM a.1 + blockM j + 1 - blockCostVal a.1 a.2 a.1) / lam := by
    have hdiv1 : -(blockM j / lam) / 2 ≤
        (Real.log (blockQ a.1 / blockAK βstar a.1 lam) -
          Real.log (blockQ j / blockAK βstar j lam)) / 2 := by
      calc -(blockM j / lam) / 2 = (0 - blockM j / lam) / 2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub h1_lo h2_hi) zero_le_two
    have hdiv2 : (blockM j + 1) / lam ≤
        (blockM a.1 + blockM j + 1 - blockCostVal a.1 a.2 a.1) / lam :=
      div_le_div_of_nonneg_right (by linarith) hlam.le
    have hsplit : (blockM j / 2 + 1) / lam = -(blockM j / lam) / 2 + (blockM j + 1) / lam := by
      ring
    linarith
  have h3 : 3 / lam ≤ (blockM j / 2 + 1) / lam :=
    div_le_div_of_nonneg_right (by linarith) hlam.le
  exact h3.trans hdiff

theorem log_blockR1_div_blockP_abs_le {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) (a : ℕ × Fin 3) :
    |Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2)| ≤
      |Real.log (blockS βstar lam)| + 3 / (2 * lam) * blockM a.1 := by
  have hS := blockS_pos hβ hlam
  have hq1 := blockQ_pos a.1
  have hAK1 := blockAK_pos hβ a.1 lam
  have hp := blockP_pos hβ a.1 a.2
  have h1 : blockR1 βstar a lam / blockP βstar a.1 a.2 =
      (blockS βstar lam)⁻¹ * Real.sqrt (blockQ a.1 / blockAK βstar a.1 lam) *
        Real.exp (-blockCostVal a.1 a.2 a.1 / lam) := by
    rw [blockR1, blockR]; field_simp [hp.ne']
  have hlog1 : Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) =
      -Real.log (blockS βstar lam) +
        Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 - blockCostVal a.1 a.2 a.1 / lam := by
    rw [h1, Real.log_mul (mul_pos (inv_pos.mpr hS) (Real.sqrt_pos.mpr (div_pos hq1 hAK1))).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (inv_pos.mpr hS).ne' (Real.sqrt_pos.mpr (div_pos hq1 hAK1)).ne',
      Real.log_inv, Real.log_sqrt (div_nonneg hq1.le hAK1.le), Real.log_exp]
    ring
  rw [hlog1]
  have ⟨h1_lo, h1_hi⟩ := block_log_ratio_bounds hβ a.1 hlam
  have hc_nn := blockCostVal_nonneg a.1 a.2 a.1
  have hc_le : blockCostVal a.1 a.2 a.1 ≤ blockM a.1 := blockCostVal_self_le_blockM a.1 a.2
  have htri : |-Real.log (blockS βstar lam) +
        (Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 - blockCostVal a.1 a.2 a.1 / lam)| ≤
      |-Real.log (blockS βstar lam)| +
        |Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 - blockCostVal a.1 a.2 a.1 / lam| :=
    abs_add_le _ _
  have hmid : |Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 -
        blockCostVal a.1 a.2 a.1 / lam| ≤
      3 / (2 * lam) * blockM a.1 := by
    rw [abs_le]
    constructor
    · have hlo : -(blockM a.1 / lam) ≤
          Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 - blockCostVal a.1 a.2 a.1 / lam := by
        have hdiv : -(blockM a.1 / lam) ≤ -(blockCostVal a.1 a.2 a.1 / lam) :=
          neg_le_neg (div_le_div_of_nonneg_right hc_le hlam.le)
        have hlog_nn : 0 ≤ Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 :=
          div_nonneg h1_lo zero_le_two
        linarith
      have h32 : -(3 / (2 * lam) * blockM a.1) ≤ -(blockM a.1 / lam) := by
        have hpos : 0 ≤ blockM a.1 / lam := div_nonneg (by linarith [blockM_ge_four a.1]) hlam.le
        rw [show 3 / (2 * lam) * blockM a.1 = (3 / 2) * (blockM a.1 / lam) by ring]
        linarith
      exact h32.trans hlo
    · have hhi : Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 -
          blockCostVal a.1 a.2 a.1 / lam ≤ blockM a.1 / (2 * lam) := by
        have hdiv : 0 ≤ blockCostVal a.1 a.2 a.1 / lam := div_nonneg hc_nn hlam.le
        calc Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 -
              blockCostVal a.1 a.2 a.1 / lam
            ≤ (blockM a.1 / lam) / 2 - 0 :=
              sub_le_sub (div_le_div_of_nonneg_right h1_hi zero_le_two) hdiv
          _ = blockM a.1 / (2 * lam) := by ring
      have h32 : blockM a.1 / (2 * lam) ≤ 3 / (2 * lam) * blockM a.1 := by
        have hpos : 0 ≤ blockM a.1 / (2 * lam) :=
          div_nonneg (by linarith [blockM_ge_four a.1]) (by positivity)
        rw [show 3 / (2 * lam) * blockM a.1 = 3 * (blockM a.1 / (2 * lam)) by ring]
        linarith
      exact hhi.trans h32
  rw [show -Real.log (blockS βstar lam) +
      Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 - blockCostVal a.1 a.2 a.1 / lam =
      -Real.log (blockS βstar lam) +
      (Real.log (blockQ a.1 / blockAK βstar a.1 lam) / 2 - blockCostVal a.1 a.2 a.1 / lam) by ring]
  rw [abs_neg] at htri
  exact htri.trans (add_le_add le_rfl hmid)

theorem log_blockR2_div_blockQ_abs_le {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    |Real.log (blockR2 βstar j lam / blockQ j)| ≤
      |Real.log (blockS βstar lam)| + 1 / (2 * lam) * blockM j := by
  have hS := blockS_pos hβ hlam
  have hq2 := blockQ_pos j
  have hAK2 := blockAK_pos hβ j lam
  have h2 : blockR2 βstar j lam / blockQ j =
      (blockS βstar lam)⁻¹ * Real.sqrt (blockAK βstar j lam / blockQ j) := by
    rw [blockR2_eq hβ j]
    have hsq : Real.sqrt (blockQ j * blockAK βstar j lam) / blockQ j =
        Real.sqrt (blockAK βstar j lam / blockQ j) := by
      calc Real.sqrt (blockQ j * blockAK βstar j lam) / blockQ j
          = (Real.sqrt (blockQ j) * Real.sqrt (blockAK βstar j lam)) /
              (Real.sqrt (blockQ j) * Real.sqrt (blockQ j)) := by
            rw [Real.sqrt_mul hq2.le, Real.mul_self_sqrt hq2.le]
        _ = Real.sqrt (blockAK βstar j lam) / Real.sqrt (blockQ j) := by
            field_simp [Real.sqrt_ne_zero'.mpr hq2]
        _ = Real.sqrt (blockAK βstar j lam / blockQ j) := (Real.sqrt_div hAK2.le _).symm
    calc (blockS βstar lam)⁻¹ * Real.sqrt (blockQ j * blockAK βstar j lam) / blockQ j
        = (blockS βstar lam)⁻¹ * (Real.sqrt (blockQ j * blockAK βstar j lam) / blockQ j) := by
          ring
      _ = _ := by rw [hsq]
  have hlog2 : Real.log (blockR2 βstar j lam / blockQ j) =
      -Real.log (blockS βstar lam) - Real.log (blockQ j / blockAK βstar j lam) / 2 := by
    rw [h2, Real.log_mul (inv_pos.mpr hS).ne' (Real.sqrt_pos.mpr (div_pos hAK2 hq2)).ne',
      Real.log_inv, Real.log_sqrt (div_nonneg hAK2.le hq2.le),
      ← inv_div (blockQ j) (blockAK βstar j lam), Real.log_inv]
    ring
  rw [hlog2]
  have ⟨h2_lo, h2_hi⟩ := block_log_ratio_bounds hβ j hlam
  have htri : |-Real.log (blockS βstar lam) +
        (-(Real.log (blockQ j / blockAK βstar j lam) / 2))| ≤
      |-Real.log (blockS βstar lam)| + |-(Real.log (blockQ j / blockAK βstar j lam) / 2)| :=
    abs_add_le _ _
  rw [abs_neg, abs_neg, abs_of_nonneg (div_nonneg h2_lo zero_le_two)] at htri
  rw [sub_eq_add_neg]
  refine htri.trans (add_le_add le_rfl ?_)
  rw [show 1 / (2 * lam) * blockM j = (blockM j / lam) / 2 by ring]
  exact div_le_div_of_nonneg_right h2_hi zero_le_two

end Papers.arxiv_2504_16890

end
