module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_07674.MultiStageRecursion

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-!
# Multi-Stage Adaptive-Order Tikhonov Convergence (`arxiv-2507.07674`)

This module formalizes the asymptotic inner, outer, and joint convergence bounds in Theorem 4.2
(`\label{thm6}`) from Section 4 of Barsha Shaw and Md Abu Talhamainuddin Ansary, *An Adaptive Order
Caputo Fractional Gradient Descent Method for Multi-objective Optimization Problems*
(`arXiv:2507.07674v1`):

- `thm6_tendsto_inner`: fixed-stage asymptotic bound as `k → ∞`.
- `thm6_finite_stage_uniform_sum_bound`: finite-stage geometric-series bound with explicit uniform
  difference supremum `Mdiff` on `|γ i - γ (i + 1)|`.
- `thm6_tendsto_stages_zero`: exact outer-stage convergence `multiStageSeq ... (s + 1) → x*` as
  `s → ∞` for any fixed inner step count `k ≥ 1` whenever `γ s → 0`.
- `thm6_tendsto_joint_zero`: joint convergence as `min k s → ∞` (`1 ≤ k`).

## Main declarations

- `Papers.arxiv_2507_07674.thm6_tendsto_inner`,
  `Papers.arxiv_2507_07674.thm6_finite_stage_uniform_sum_bound`,
  `Papers.arxiv_2507_07674.thm6_tendsto_stages_zero`,
  `Papers.arxiv_2507_07674.thm6_tendsto_joint_zero`.

## Source correspondence

Anchored to `AOCFGD.tex` (`arXiv:2507.07674v1`, Section 4,
Theorem 4.2, `\label{thm6}`, lines 389–484):

- Asymptotic stage and iteration limits: `thm6_tendsto_inner`,
  `thm6_finite_stage_uniform_sum_bound`, `thm6_tendsto_stages_zero`, `thm6_tendsto_joint_zero`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Filter Matrix Topology
open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Private sequence helpers -/

section Helpers

private lemma abs_sub_succ_bounded_of_tendsto_zero {γ : ℕ → ℝ}
    (hγ_lim : Tendsto γ atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m, |γ m - γ (m + 1)| ≤ M := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hγ_lim) 1 zero_lt_one
  let M : ℝ := 2 + (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun m ↦ |γ m - γ (m + 1)|
  refine ⟨M, ?_, fun m ↦ ?_⟩
  · have hle : |γ 0 - γ 1| ≤
        (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
          fun m ↦ |γ m - γ (m + 1)| :=
      Finset.le_sup' (fun m ↦ |γ m - γ (m + 1)|) (Finset.mem_range.mpr (Nat.succ_pos N))
    linarith [abs_nonneg (γ 0 - γ 1)]
  · by_cases hm : m ≤ N
    · have hle : |γ m - γ (m + 1)| ≤
          (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
            fun m ↦ |γ m - γ (m + 1)| :=
        Finset.le_sup' (fun m ↦ |γ m - γ (m + 1)|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      linarith
    · have hm_ge : N ≤ m := by omega
      have h1 : |γ m| < 1 := by simpa [Real.dist_eq] using hN m hm_ge
      have h2 : |γ (m + 1)| < 1 := by simpa [Real.dist_eq] using hN (m + 1) (by omega)
      have hsup_nn : 0 ≤ (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
          fun m ↦ |γ m - γ (m + 1)| :=
        (abs_nonneg (γ 0 - γ 1)).trans (Finset.le_sup' (fun m ↦ |γ m - γ (m + 1)|)
          (Finset.mem_range.mpr (Nat.succ_pos N)))
      have htri : |γ m - γ (m + 1)| ≤ |γ m| + |γ (m + 1)| := abs_sub _ _
      linarith

end Helpers

/-! ### Section 4.4: Multi-stage asymptotic convergence (`\label{thm6}`) -/

section Theorem42

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Nonempty d]

private lemma stageRate_weighted_nonneg {A : ι → Matrix d d ℝ} {lam : ι → ℝ}
    (hM : (weightedGramMatrix A lam).PosDef) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) {γ η : ℕ → ℝ} (hγ : ∀ s, 0 ≤ γ s)
    (hη₀ : ∀ s, 0 < η s) (hη₂ : ∀ s, η s < 2) (l k : ℕ) :
    0 ≤ stageRate (weightedTikhonovMatrix A lam (γ l))
      (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) k :=
  pow_nonneg (norm_sub_stepsize_toEuclideanLin_le
    (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (hη₀ l) (hη₂ l) 0).2.1 _

private lemma thm6_uniform_stage_bound {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} (hM : (weightedGramMatrix A lam).PosDef) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) {γ η : ℕ → ℝ} (hγ : ∀ s, 0 ≤ γ s)
    (hη₀ : ∀ s, 0 < η s) (hη₂ : ∀ s, η s < 2) (c x₀ : EuclideanSpace ℝ d)
    {k : ℕ} {q : ℝ}
    (hq : ∀ l, stageRate (weightedTikhonovMatrix A lam (γ l))
      (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) k ≤ q) (s : ℕ) :
    let C : ℝ := (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
      ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖
    ‖multiStageSeq A b lam γ η (fun _ ↦ k) c x₀ (s + 1) - tikhonovSol A b lam 0 c‖ ≤
      q ^ (s + 1) * ‖x₀ - tikhonovSol A b lam (γ 0) c‖ +
        C * ((∑ i ∈ Finset.range s, q ^ (s - i) * |γ i - γ (i + 1)|) + |γ s|) := by
  intro C
  have hbound := thm6_stage_error_bound b hM hlam hdiag hγ hη₀ hη₂ (fun _ ↦ k) c x₀ s
  have hR_nn : ∀ l, 0 ≤ stageRate (weightedTikhonovMatrix A lam (γ l))
      (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) k :=
    fun l ↦ stageRate_weighted_nonneg hM hlam hdiag hγ hη₀ hη₂ l k
  have hprod_main : (∏ l ∈ Finset.range (s + 1), stageRate (weightedTikhonovMatrix A lam (γ l))
      (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) k) ≤ q ^ (s + 1) := by
    calc ∏ l ∈ Finset.range (s + 1), stageRate _ _ _ _
        ≤ ∏ _l ∈ Finset.range (s + 1), q :=
          Finset.prod_le_prod₀ (fun l _ ↦ hR_nn l) (fun l _ ↦ hq l)
      _ = q ^ (s + 1) := by simp
  have hterm_le : ∀ i ∈ Finset.range s,
      (∏ l ∈ Finset.Ico (i + 1) (s + 1), stageRate (weightedTikhonovMatrix A lam (γ l))
        (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) k) * |γ i - γ (i + 1)| ≤
      q ^ (s - i) * |γ i - γ (i + 1)| := by
    intro i hi
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc ∏ l ∈ Finset.Ico (i + 1) (s + 1), stageRate _ _ _ _
        ≤ ∏ _l ∈ Finset.Ico (i + 1) (s + 1), q :=
          Finset.prod_le_prod₀ (fun l _ ↦ hR_nn l) (fun l _ ↦ hq l)
      _ = q ^ (s - i) := by rw [Finset.prod_const, Nat.card_Ico]; congr 1; omega
  have hC_nn : 0 ≤ C := by positivity
  exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_right hprod_main (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum hterm_le) le_rfl) hC_nn))

private lemma thm6_tail_split_bound {γ : ℕ → ℝ} {q M δ : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hMdiff : ∀ m, |γ m - γ (m + 1)| ≤ M) {N₀ s : ℕ} (hN₀_le : N₀ ≤ s)
    (hN₀_diff : ∀ m ≥ N₀, |γ m - γ (m + 1)| ≤ 2 * δ) (hδ_nn : 0 ≤ δ) :
    ∑ i ∈ Finset.range s, q ^ (s - i) * |γ i - γ (i + 1)| ≤
      q ^ (s - N₀ + 1) * (M * (N₀ : ℝ)) + 2 * δ * (1 / (1 - q)) := by
  rw [← Finset.sum_range_add_sum_Ico _ hN₀_le]
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hhead : ∑ i ∈ Finset.range N₀, q ^ (s - i) * |γ i - γ (i + 1)| ≤
      q ^ (s - N₀ + 1) * (M * (N₀ : ℝ)) := by
    calc ∑ i ∈ Finset.range N₀, q ^ (s - i) * |γ i - γ (i + 1)|
        ≤ ∑ _i ∈ Finset.range N₀, q ^ (s - N₀ + 1) * M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i < N₀ := Finset.mem_range.mp hi
          exact mul_le_mul (pow_le_pow_of_le_one hq_nn hq_lt.le (by omega))
            (hMdiff i) (abs_nonneg _) (pow_nonneg hq_nn _)
      _ = q ^ (s - N₀ + 1) * (M * (N₀ : ℝ)) := by simp [nsmul_eq_mul]; ring
  have htail : ∑ i ∈ Finset.Ico N₀ s, q ^ (s - i) * |γ i - γ (i + 1)| ≤
      2 * δ * (1 / (1 - q)) := by
    have h1 : ∑ i ∈ Finset.Ico N₀ s, q ^ (s - i) * |γ i - γ (i + 1)| ≤
        (2 * δ) * ∑ j ∈ Finset.range (s - N₀), q ^ (j + 1) := by
      calc ∑ i ∈ Finset.Ico N₀ s, q ^ (s - i) * |γ i - γ (i + 1)|
          ≤ ∑ i ∈ Finset.Ico N₀ s, q ^ (s - i) * (2 * δ) :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hN₀_diff i (Finset.mem_Ico.mp hi).1) (pow_nonneg hq_nn _)
        _ = (2 * δ) * ∑ j ∈ Finset.range (s - N₀), q ^ (j + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun i _ ↦ s - 1 - i)
              (fun i hi ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
              (fun a ha b hb h ↦ by simp only [Finset.mem_Ico] at ha hb; omega)
              (fun b hb ↦ ⟨s - 1 - b,
                by simp only [Finset.mem_range, Finset.mem_Ico] at hb ⊢; omega,
                by simp only [Finset.mem_range] at hb; omega⟩)
              (fun i hi ↦ by
                have hi' := Finset.mem_Ico.mp hi
                rw [mul_comm (2 * δ)]
                congr 2; omega)
    have h2 : ∑ j ∈ Finset.range (s - N₀), q ^ (j + 1) ≤ 1 / (1 - q) := by
      have hgeom : ∑ j ∈ Finset.range (s - N₀), q ^ (j + 1) ≤
          ∑ j ∈ Finset.range (s - N₀), q ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hq_nn j) hq_lt.le
      rw [geom_sum_eq hq_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub] at hgeom
      exact hgeom.trans
        (div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn (s - N₀)]) h1q.le)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact add_le_add hhead htail

/-- Fixed-stage asymptotic bound as the inner iteration count `k → ∞` under uniform contraction
`stageRate ≤ ρ ^ k` (`ρ ∈ [0, 1)`): the distance to `x*` stays asymptotically bounded by
`C * |γ s|`. -/
theorem thm6_tendsto_inner {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} (hM : (weightedGramMatrix A lam).PosDef) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) {γ η : ℕ → ℝ} (hγ : ∀ s, 0 ≤ γ s)
    (hη₀ : ∀ s, 0 < η s) (hη₂ : ∀ s, η s < 2) (c x₀ : EuclideanSpace ℝ d)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hRate : ∀ l k, stageRate (weightedTikhonovMatrix A lam (γ l))
      (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) k ≤ ρ ^ k)
    (s : ℕ) :
    let C : ℝ := (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
      ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K,
      ‖multiStageSeq A b lam γ η (fun _ ↦ k) c x₀ (s + 1) - tikhonovSol A b lam 0 c‖ <
        C * |γ s| + ε := by
  intro C ε hε
  let Mdiff : ℝ := ∑ i ∈ Finset.range s, |γ i - γ (i + 1)|
  let tailScale : ℝ := ‖x₀ - tikhonovSol A b lam (γ 0) c‖ + C * Mdiff
  have hts_nn : 0 ≤ tailScale := by
    have hC_nn : 0 ≤ C := by positivity
    exact add_nonneg (norm_nonneg _)
      (mul_nonneg hC_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k * tailScale) atTop (𝓝 (0 * tailScale)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const tailScale
  rw [zero_mul] at hpow
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  refine ⟨max K 1, fun k hk ↦ ?_⟩
  have hkK : K ≤ k := (le_max_left K 1).trans hk
  have hbound := thm6_stage_error_bound b hM hlam hdiag hγ hη₀ hη₂ (fun _ ↦ k) c x₀ s
  let R : ℕ → ℝ := fun l ↦ stageRate (weightedTikhonovMatrix A lam (γ l))
    (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) k
  have hR_nn : ∀ l, 0 ≤ R l := fun l ↦ stageRate_weighted_nonneg hM hlam hdiag hγ hη₀ hη₂ l k
  have hρk_le_one : ρ ^ k ≤ 1 := pow_le_one₀ hρ₀ hρ₁.le
  have hprod_main : (∏ l ∈ Finset.range (s + 1), R l) ≤ ρ ^ k := by
    rw [Finset.prod_range_succ]
    have hprod_le_one : (∏ l ∈ Finset.range s, R l) ≤ 1 :=
      Finset.prod_le_one₀ (fun l _ ↦ hR_nn l) (fun l _ ↦ (hRate l k).trans hρk_le_one)
    calc (∏ l ∈ Finset.range s, R l) * R s ≤ 1 * ρ ^ k :=
          mul_le_mul hprod_le_one (hRate s k) (hR_nn s) zero_le_one
      _ = ρ ^ k := one_mul _
  have hsum_le : (∑ i ∈ Finset.range s,
      (∏ l ∈ Finset.Ico (i + 1) (s + 1), R l) * |γ i - γ (i + 1)|) ≤ ρ ^ k * Mdiff := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < s := Finset.mem_range.mp hi
    have hprod_ico : (∏ l ∈ Finset.Ico (i + 1) (s + 1), R l) ≤ ρ ^ k := by
      rw [← Finset.insert_erase
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ : s ∈ Finset.Ico (i + 1) (s + 1)),
        Finset.prod_insert (Finset.notMem_erase _ _)]
      have hrest_le : (∏ l ∈ (Finset.Ico (i + 1) (s + 1)).erase s, R l) ≤ 1 :=
        Finset.prod_le_one₀ (fun l _ ↦ hR_nn l) (fun l _ ↦ (hRate l k).trans hρk_le_one)
      calc R s * ∏ l ∈ (Finset.Ico (i + 1) (s + 1)).erase s, R l ≤ ρ ^ k * 1 :=
            mul_le_mul (hRate s k) hrest_le
              (Finset.prod_nonneg fun l _ ↦ hR_nn l) (pow_nonneg hρ₀ k)
        _ = ρ ^ k := mul_one _
    exact mul_le_mul_of_nonneg_right hprod_ico (abs_nonneg _)
  have hC_nn : 0 ≤ C := by positivity
  have hcomb : (∏ l ∈ Finset.range (s + 1), R l) * ‖x₀ - tikhonovSol A b lam (γ 0) c‖ +
        C * ((∑ i ∈ Finset.range s, (∏ l ∈ Finset.Ico (i + 1) (s + 1), R l) *
          |γ i - γ (i + 1)|) + |γ s|) ≤
      ρ ^ k * tailScale + C * |γ s| := by
    have hxd : 0 ≤ ‖x₀ - tikhonovSol A b lam (γ 0) c‖ := norm_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hprod_main hxd
    have h2 := mul_le_mul_of_nonneg_left hsum_le hC_nn
    dsimp only [tailScale]
    linarith
  have hk_err := hK k hkK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ₀ k) hts_nn)] at hk_err
  dsimp only [C] at hcomb hk_err ⊢
  calc ‖multiStageSeq A b lam γ η (fun _ ↦ k) c x₀ (s + 1) - tikhonovSol A b lam 0 c‖
      ≤ ρ ^ k * tailScale + C * |γ s| := hbound.trans hcomb
    _ < C * |γ s| + ε := by linarith

/-- Finite-stage geometric-series bound with explicit uniform difference supremum `Mdiff`
on `|γ i - γ (i + 1)|`. -/
theorem thm6_finite_stage_uniform_sum_bound {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} (hM : (weightedGramMatrix A lam).PosDef) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) {γ η : ℕ → ℝ} (hγ : ∀ s, 0 ≤ γ s)
    (hη₀ : ∀ s, 0 < η s) (hη₂ : ∀ s, η s < 2) (c x₀ : EuclideanSpace ℝ d)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hRate : ∀ l k, stageRate (weightedTikhonovMatrix A lam (γ l))
      (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) k ≤ ρ ^ k)
    {Mdiff : ℝ} (hMdiff : ∀ i, |γ i - γ (i + 1)| ≤ Mdiff)
    {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    let C : ℝ := (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
      ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖
    ‖multiStageSeq A b lam γ η (fun _ ↦ k) c x₀ (s + 1) - tikhonovSol A b lam 0 c‖ ≤
      (ρ ^ k) ^ (s + 1) * ‖x₀ - tikhonovSol A b lam (γ 0) c‖ +
        C * (Mdiff * (ρ ^ k / (1 - ρ ^ k)) + |γ s|) := by
  intro C
  have hq_nn : 0 ≤ ρ ^ k := pow_nonneg hρ₀ k
  have hq_lt : ρ ^ k < 1 := pow_lt_one₀ hρ₀ hρ₁ (by omega)
  have hbound := thm6_uniform_stage_bound b hM hlam hdiag hγ hη₀ hη₂ c x₀
    (fun l ↦ hRate l k) s
  have hMdiff_nn : 0 ≤ Mdiff := (abs_nonneg _).trans (hMdiff 0)
  have hsum_le : (∑ i ∈ Finset.range s, (ρ ^ k) ^ (s - i) * |γ i - γ (i + 1)|) ≤
      Mdiff * (ρ ^ k / (1 - ρ ^ k)) := by
    have hrev : (∑ i ∈ Finset.range s, Mdiff * (ρ ^ k) ^ (s - i)) =
        Mdiff * (∑ j ∈ Finset.range s, (ρ ^ k) ^ (j + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ s - 1 - i)
        (fun i hi ↦ by simp only [Finset.mem_range] at hi ⊢; omega)
        (fun a ha b hb h ↦ by simp only [Finset.mem_range] at ha hb; omega)
        (fun b hb ↦ ⟨s - 1 - b, by simp only [Finset.mem_range] at hb ⊢; omega, by
          simp only [Finset.mem_range] at hb; omega⟩)
        (fun i hi ↦ by have hi' := Finset.mem_range.mp hi; congr 2; omega)
    have hgeom : (∑ j ∈ Finset.range s, (ρ ^ k) ^ (j + 1)) ≤ ρ ^ k / (1 - ρ ^ k) := by
      have hpull : (∑ j ∈ Finset.range s, (ρ ^ k) ^ (j + 1)) =
          ρ ^ k * ∑ j ∈ Finset.range s, (ρ ^ k) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpull, geom_sum_eq hq_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have h1q : 0 < 1 - ρ ^ k := sub_pos.mpr hq_lt
      have hnum : 1 - (ρ ^ k) ^ s ≤ 1 := by linarith [pow_nonneg hq_nn s]
      calc ρ ^ k * ((1 - (ρ ^ k) ^ s) / (1 - ρ ^ k))
          = (ρ ^ k * (1 - (ρ ^ k) ^ s)) / (1 - ρ ^ k) := by ring
        _ ≤ (ρ ^ k * 1) / (1 - ρ ^ k) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hq_nn) h1q.le
        _ = ρ ^ k / (1 - ρ ^ k) := by rw [mul_one]
    calc ∑ i ∈ Finset.range s, (ρ ^ k) ^ (s - i) * |γ i - γ (i + 1)|
        ≤ ∑ i ∈ Finset.range s, Mdiff * (ρ ^ k) ^ (s - i) :=
          Finset.sum_le_sum fun i _ ↦
            (mul_le_mul_of_nonneg_left (hMdiff i) (pow_nonneg hq_nn _)).trans_eq
              (mul_comm ((ρ ^ k) ^ (s - i)) Mdiff)
      _ = Mdiff * (∑ j ∈ Finset.range s, (ρ ^ k) ^ (j + 1)) := hrev
      _ ≤ Mdiff * (ρ ^ k / (1 - ρ ^ k)) := mul_le_mul_of_nonneg_left hgeom hMdiff_nn
  have hC_nn : 0 ≤ C := by positivity
  exact hbound.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hsum_le le_rfl) hC_nn))

/-- **Exact outer-stage convergence**: for any fixed inner step count `k ≥ 1`, if
`stageRate ≤ ρ ^ k` (`ρ ∈ [0, 1)`) and `γ s → 0`, then `multiStageSeq ... (s + 1) → x*`
as `s → ∞`. -/
theorem thm6_tendsto_stages_zero {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} (hM : (weightedGramMatrix A lam).PosDef) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) {γ η : ℕ → ℝ} (hγ : ∀ s, 0 ≤ γ s)
    (hγ_lim : Tendsto γ atTop (𝓝 0)) (hη₀ : ∀ s, 0 < η s) (hη₂ : ∀ s, η s < 2)
    (c x₀ : EuclideanSpace ℝ d) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hRate : ∀ l m, stageRate (weightedTikhonovMatrix A lam (γ l))
      (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) m ≤ ρ ^ m)
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun s ↦ multiStageSeq A b lam γ η (fun _ ↦ k) c x₀ (s + 1))
      atTop (𝓝 (tikhonovSol A b lam 0 c)) := by
  let C : ℝ := (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
    ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖
  have hC_nn : 0 ≤ C := by positivity
  have hq_nn : 0 ≤ ρ ^ k := pow_nonneg hρ₀ k
  have hq_lt : ρ ^ k < 1 := pow_lt_one₀ hρ₀ hρ₁ (by omega)
  obtain ⟨M, _, hMdiff⟩ := abs_sub_succ_bounded_of_tendsto_zero hγ_lim
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (4 * (C + 1) * (1 / (1 - ρ ^ k) + 1))
  have hden : 0 < 4 * (C + 1) * (1 / (1 - ρ ^ k) + 1) := by positivity
  have hδ_pos : 0 < δ := div_pos hε hden
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hγ_lim) δ hδ_pos
  have hN₀_diff : ∀ m ≥ N₀, |γ m - γ (m + 1)| ≤ 2 * δ := fun m hm ↦ by
    have h1 : |γ m| < δ := by simpa [Real.dist_eq] using hN₀ m hm
    have h2 : |γ (m + 1)| < δ := by simpa [Real.dist_eq] using hN₀ (m + 1) (by omega)
    exact (abs_sub (γ m) (γ (m + 1))).trans (by linarith)
  have htail_pow : Tendsto (fun t : ℕ ↦ (ρ ^ k) ^ t *
      (‖x₀ - tikhonovSol A b lam (γ 0) c‖ + C * M * ((N₀ : ℝ) + 1)))
      atTop (𝓝 (0 * (‖x₀ - tikhonovSol A b lam (γ 0) c‖ + C * M * ((N₀ : ℝ) + 1)))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _
  rw [zero_mul] at htail_pow
  obtain ⟨S₁, hS₁⟩ := (Metric.tendsto_atTop.mp htail_pow) (ε / 2) (half_pos hε)
  refine ⟨N₀ + S₁ + 1, fun s hs ↦ ?_⟩
  have hbound := thm6_uniform_stage_bound b hM hlam hdiag hγ hη₀ hη₂ c x₀
    (fun l ↦ hRate l k) s
  have hN₀_le : N₀ ≤ s := by omega
  have hsplit := thm6_tail_split_bound hq_nn hq_lt hMdiff hN₀_le hN₀_diff hδ_pos.le
  have hprod_mono : (ρ ^ k) ^ (s + 1) ≤ (ρ ^ k) ^ (s - N₀ + 1) :=
    pow_le_pow_of_le_one hq_nn hq_lt.le (by omega)
  have htail_val : |γ s| < δ := by simpa [Real.dist_eq] using hN₀ s hN₀_le
  have hS₁_bound := hS₁ (s - N₀ + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hS₁_bound
  have h_small : C * (2 * δ * (1 / (1 - ρ ^ k)) + |γ s|) < ε / 2 := by
    have h1 : 2 * δ * (1 / (1 - ρ ^ k)) + |γ s| ≤ 2 * δ * (1 / (1 - ρ ^ k) + 1) := by
      linarith [htail_val.le]
    have h2 : 0 < 2 * δ * (1 / (1 - ρ ^ k) + 1) := by positivity
    have h3 : C * (2 * δ * (1 / (1 - ρ ^ k)) + |γ s|) <
        (C + 1) * (2 * δ * (1 / (1 - ρ ^ k) + 1)) :=
      (mul_le_mul_of_nonneg_left h1 hC_nn).trans_lt (mul_lt_mul_of_pos_right (by linarith) h2)
    have h4 : (C + 1) * (2 * δ * (1 / (1 - ρ ^ k) + 1)) = ε / 2 := by
      dsimp only [δ]; field_simp [hden.ne']; ring
    linarith
  have h_head_full : (ρ ^ k) ^ (s + 1) * ‖x₀ - tikhonovSol A b lam (γ 0) c‖ +
      C * ((ρ ^ k) ^ (s - N₀ + 1) * (M * (N₀ : ℝ))) ≤
      (ρ ^ k) ^ (s - N₀ + 1) *
        (‖x₀ - tikhonovSol A b lam (γ 0) c‖ + C * M * ((N₀ : ℝ) + 1)) := by
    have hxd : 0 ≤ ‖x₀ - tikhonovSol A b lam (γ 0) c‖ := norm_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hprod_mono hxd
    have h2 : 0 ≤ C * M * (ρ ^ k) ^ (s - N₀ + 1) := by positivity
    linarith
  have hmain_le := hbound.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hsplit le_rfl) hC_nn))
  rw [dist_eq_norm]
  linarith

/-- **Joint multi-stage convergence**: if `γ s → 0` and `stageRate ≤ ρ ^ k` with
`ρ ∈ [0, 1)`, then `‖multiStageSeq ... (s + 1) - x*‖ → 0` jointly as `min k s → ∞`
(with `1 ≤ k`). -/
theorem thm6_tendsto_joint_zero {A : ι → Matrix d d ℝ} (b : ι → EuclideanSpace ℝ d)
    {lam : ι → ℝ} (hM : (weightedGramMatrix A lam).PosDef) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) {γ η : ℕ → ℝ} (hγ : ∀ s, 0 ≤ γ s)
    (hγ_lim : Tendsto γ atTop (𝓝 0)) (hη₀ : ∀ s, 0 < η s) (hη₂ : ∀ s, η s < 2)
    (c x₀ : EuclideanSpace ℝ d) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hRate : ∀ l m, stageRate (weightedTikhonovMatrix A lam (γ l))
      (posDef_weightedTikhonovMatrix hM (hγ l) hlam hdiag) (η l) m ≤ ρ ^ m) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k s, N ≤ k → N ≤ s → 1 ≤ k →
      ‖multiStageSeq A b lam γ η (fun _ ↦ k) c x₀ (s + 1) - tikhonovSol A b lam 0 c‖ < ε := by
  intro ε hε
  let C : ℝ := (hM.isHermitian.minEigenvalue⁻¹) ^ 2 * ‖weightedDiagMatrix A lam‖ *
    ‖∑ j, lam j • (b j + (A j).toEuclideanLin c)‖
  have hC_nn : 0 ≤ C := by positivity
  obtain ⟨M, _, hMdiff⟩ := abs_sub_succ_bounded_of_tendsto_zero hγ_lim
  let δ : ℝ := ε / (4 * (C + 1) * (1 / (1 - ρ) + 1))
  have hden : 0 < 4 * (C + 1) * (1 / (1 - ρ) + 1) := by positivity
  have hδ_pos : 0 < δ := div_pos hε hden
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hγ_lim) δ hδ_pos
  have hN₀_diff : ∀ m ≥ N₀, |γ m - γ (m + 1)| ≤ 2 * δ := fun m hm ↦ by
    have h1 : |γ m| < δ := by simpa [Real.dist_eq] using hN₀ m hm
    have h2 : |γ (m + 1)| < δ := by simpa [Real.dist_eq] using hN₀ (m + 1) (by omega)
    exact (abs_sub (γ m) (γ (m + 1))).trans (by linarith)
  have hpow : Tendsto (fun t : ℕ ↦ ρ ^ t *
      (‖x₀ - tikhonovSol A b lam (γ 0) c‖ + C * M * ((N₀ : ℝ) + 1)))
      atTop (𝓝 (0 * (‖x₀ - tikhonovSol A b lam (γ 0) c‖ + C * M * ((N₀ : ℝ) + 1)))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const _
  rw [zero_mul] at hpow
  obtain ⟨S₁, hS₁⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (half_pos hε)
  refine ⟨N₀ + S₁ + 1, fun k s hk hs hk₁ ↦ ?_⟩
  have hq_le_ρ : ρ ^ k ≤ ρ := by
    rcases eq_or_lt_of_le hρ₀ with rfl | _
    · rw [zero_pow (by omega)]
    · exact pow_le_of_le_one hρ₀ hρ₁.le (by omega)
  have hbound := thm6_uniform_stage_bound b hM hlam hdiag hγ hη₀ hη₂ c x₀
    (fun l ↦ (hRate l k).trans hq_le_ρ) s
  have hN₀_le : N₀ ≤ s := by omega
  have hsplit := thm6_tail_split_bound hρ₀ hρ₁ hMdiff hN₀_le hN₀_diff hδ_pos.le
  have hprod_mono : ρ ^ (s + 1) ≤ ρ ^ (s - N₀ + 1) :=
    pow_le_pow_of_le_one hρ₀ hρ₁.le (by omega)
  have htail_val : |γ s| < δ := by simpa [Real.dist_eq] using hN₀ s hN₀_le
  have hS₁_bound := hS₁ (s - N₀ + 1) (by omega)
  have hscale_nn : 0 ≤ ‖x₀ - tikhonovSol A b lam (γ 0) c‖ + C * M * ((N₀ : ℝ) + 1) := by
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ₀ _) hscale_nn)] at hS₁_bound
  have h_small : C * (2 * δ * (1 / (1 - ρ)) + |γ s|) < ε / 2 := by
    have h1 : 2 * δ * (1 / (1 - ρ)) + |γ s| ≤ 2 * δ * (1 / (1 - ρ) + 1) := by
      linarith [htail_val.le]
    have h2 : 0 < 2 * δ * (1 / (1 - ρ) + 1) := by positivity
    have h3 : C * (2 * δ * (1 / (1 - ρ)) + |γ s|) <
        (C + 1) * (2 * δ * (1 / (1 - ρ) + 1)) :=
      (mul_le_mul_of_nonneg_left h1 hC_nn).trans_lt (mul_lt_mul_of_pos_right (by linarith) h2)
    have h4 : (C + 1) * (2 * δ * (1 / (1 - ρ) + 1)) = ε / 2 := by
      dsimp only [δ]; field_simp [hden.ne']; ring
    linarith
  have h_head_full : ρ ^ (s + 1) * ‖x₀ - tikhonovSol A b lam (γ 0) c‖ +
      C * (ρ ^ (s - N₀ + 1) * (M * (N₀ : ℝ))) ≤
      ρ ^ (s - N₀ + 1) *
        (‖x₀ - tikhonovSol A b lam (γ 0) c‖ + C * M * ((N₀ : ℝ) + 1)) := by
    have hxd : 0 ≤ ‖x₀ - tikhonovSol A b lam (γ 0) c‖ := norm_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hprod_mono hxd
    have h2 : 0 ≤ C * M * ρ ^ (s - N₀ + 1) := by positivity
    linarith
  have hmain_le := hbound.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hsplit le_rfl) hC_nn))
  linarith

end Theorem42

end Papers.arxiv_2507_07674
