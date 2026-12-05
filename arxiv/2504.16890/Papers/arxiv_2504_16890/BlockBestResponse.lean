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

public import Papers.arxiv_2504_16890.BlockWeights

import all Papers.arxiv_2504_16890.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Explicit Best-Response Coupling and Uniqueness on the Block Counterexample Grid

Proves that `blockBestCoupling hβ hlam` is the unique minimizer of `E(\cdot, \Lambda; \mu, \nu)`
in `\mathcal{P}_2` for every `BlockParam βstar` and `\Lambda > 0`, establishing Assumption 3.3
(`AssumpUniqueMinimizer`), bounding second moments at `\Lambda = (\beta^*_k)^{-1}`, and showing
strict positivity `V(\Lambda) > 0` for all `\Lambda > 0`.

## Main declarations

* `Papers.arxiv_2504_16890.blockParam_isMinOn_blockBestCoupling`: optimality of
  `blockBestCoupling hβ hlam`.
* `Papers.arxiv_2504_16890.blockParam_uniqueMinimizer`: proof of `AssumpUniqueMinimizer
  blockCost (blockMu βstar) blockNu` for every `BlockParam βstar`.
* `Papers.arxiv_2504_16890.blockBestResponse_eq`: identification of `bestResponse` with
  `blockBestCoupling hβ hlam`.
* `Papers.arxiv_2504_16890.blockBestResponse_secondMoment_at_inv_ge`: lower bound
  `(k + 1) / (10 * \sqrt{2}) \le \int \|z\|^2\,db[(\beta^*_k)^{-1}](z)`.
* `Papers.arxiv_2504_16890.blockParam_klResidual_pos`: strict positivity `0 < V(\Lambda)` for
  all `\Lambda > 0`.

## Source correspondence

* Section 3.2–3.3 (`arxiv.tex:330-332, 373-375, 497-499`): best-response optimality, Assumption 3.3
  verification, diverging second moments, and strict positivity of `V(\Lambda)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_16890

open Filter InformationTheory MeasureTheory Set Topology
open scoped ENNReal NNReal

private theorem klResidualENN_eq_klResidualOf {d_x d_y : ℕ}
    (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d_x))) (ν : Measure (EuclideanSpace ℝ (Fin d_y)))
    (huniq : AssumpUniqueMinimizer c μ ν) (lam : ℝ) :
    klResidualENN c μ ν huniq lam =
      klResidualOf μ ν (bestResponse c μ ν huniq lam).toProbabilityMeasure :=
  (rfl)

private lemma blockR1_pos {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (a : ℕ × Fin 3)
    {lam : ℝ} (hlam : 0 < lam) : 0 < blockR1 βstar a lam := by
  rw [blockR1_def]
  exact blockR_pos hβ a.1 a.2 hlam

private lemma blockPtZ_fst (a : ℕ × Fin 3) (j : ℕ) :
    (WithLp.ofLp (blockPtZ a j)).1 = blockPtX a := by
  rw [blockPtZ_def]

private lemma blockPtZ_snd (a : ℕ × Fin 3) (j : ℕ) :
    (WithLp.ofLp (blockPtZ a j)).2 = blockPtY j := by
  rw [blockPtZ_def]

private lemma jointProjLeft_blockPtZ (a : ℕ × Fin 3) (j : ℕ) :
    jointProjLeft 1 1 (blockPtZ a j) = blockPtX a := by
  rw [blockPtZ_def, jointProjLeft_apply]

private lemma jointProjRight_blockPtZ (a : ℕ × Fin 3) (j : ℕ) :
    jointProjRight 1 1 (blockPtZ a j) = blockPtY j := by
  rw [blockPtZ_def, jointProjRight_apply]

private lemma entropicEnergy_blockBestCoupling_eq {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    entropicEnergy blockCost (blockMu βstar) blockNu lam (blockBestCoupling hβ hlam) =
      ENNReal.ofReal (-2 * lam * Real.log (blockS βstar lam)) := by
  let ρ := blockBestCoupling hβ hlam
  have hμ_prob : IsProbabilityMeasure (blockMu βstar) := blockMu_isProbabilityMeasure hβ
  have hν_prob : IsProbabilityMeasure blockNu := blockNu_isProbabilityMeasure
  have hbm_prob : IsProbabilityMeasure (blockBestCouplingMeasure βstar lam) :=
    blockBestCouplingMeasure_isProbabilityMeasure hβ hlam
  have hfst_prob : IsProbabilityMeasure (marginalFst ρ.toProbabilityMeasure).toMeasure :=
    (marginalFst ρ.toProbabilityMeasure).prop
  have hsnd_prob : IsProbabilityMeasure (marginalSnd ρ.toProbabilityMeasure).toMeasure :=
    (marginalSnd ρ.toProbabilityMeasure).prop
  have hfst_eq : (marginalFst ρ.toProbabilityMeasure).toMeasure =
      (blockBestCouplingMeasure βstar lam).fst := blockBestCoupling_fst_eq hβ hlam
  have hsnd_eq : (marginalSnd ρ.toProbabilityMeasure).toMeasure =
      (blockBestCouplingMeasure βstar lam).snd := blockBestCoupling_snd_eq hβ hlam
  have hcost_eq : ∫⁻ z, ENNReal.ofReal (blockCost (WithLp.ofLp z)) ∂
        ρ.toProbabilityMeasure.toMeasure =
      ∑' a : ℕ × Fin 3, ENNReal.ofReal (blockR1 βstar a lam * blockCostVal a.1 a.2 a.1) := by
    have hm_c : Measurable
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
          ENNReal.ofReal (blockCost (WithLp.ofLp z))) :=
      (lowerSemicontinuous_blockCost.measurable.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.measurable).ennreal_ofReal
    rw [coe_blockBestCoupling hβ hlam, jointOfCoupling_def,
      lintegral_map hm_c (MeasurableEquiv.measurable _)]
    change ∫⁻ z, ENNReal.ofReal (blockCost z) ∂(blockBestCouplingMeasure βstar lam) = _
    rw [blockBestCouplingMeasure_def, lintegral_sum_measure]
    congr 1; ext a
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, blockCost_apply_grid,
      ← ENNReal.ofReal_mul (blockR1_pos hβ a hlam).le]
  have hsum_cost : Summable fun a : ℕ × Fin 3 ↦
      blockR1 βstar a lam * blockCostVal a.1 a.2 a.1 := by
    have hQa : Summable fun a : ℕ × Fin 3 ↦ blockQ a.1 * blockM a.1 := by
      have hM : Summable fun k : ℕ ↦ blockQ k * blockM k := by
        have heq : (fun k : ℕ ↦ blockQ k * blockM k) =
            fun k ↦ 4 * (blockQ k * ((k : ℝ) + 1) ^ 3) := funext fun k ↦ by
          rw [blockM_eq, blockD_def]; ring
        rw [heq]; exact (summable_blockQ_mul_pow 3).mul_left 4
      simpa only [mul_one] using hM.mul_of_nonneg
        (Summable.of_finite (f := fun _ : Fin 3 ↦ (1 : ℝ)))
        (fun k ↦ mul_nonneg (blockQ_pos k).le (by linarith [blockM_ge_four k]))
        (fun _ ↦ zero_le_one)
    refine Summable.of_nonneg_of_le
      (fun a ↦ mul_nonneg (blockR1_pos hβ a hlam).le (blockCostVal_nonneg a.1 a.2 a.1))
      (fun a ↦ ?_) (hQa.mul_left (blockS βstar lam)⁻¹)
    have hle_r : blockR1 βstar a lam ≤ (blockS βstar lam)⁻¹ * blockQ a.1 := by
      rw [blockR1_def]
      exact (Finset.single_le_sum (fun j _ ↦ (blockR_pos hβ a.1 j hlam).le)
        (Finset.mem_univ a.2)).trans (by rw [← blockR2_def]; exact blockR2_le hβ a.1 hlam)
    have hc_le : blockCostVal a.1 a.2 a.1 ≤ blockM a.1 := blockCostVal_self_le_blockM a.1 a.2
    calc blockR1 βstar a lam * blockCostVal a.1 a.2 a.1
        ≤ ((blockS βstar lam)⁻¹ * blockQ a.1) * blockM a.1 :=
          mul_le_mul hle_r hc_le (blockCostVal_nonneg _ _ _)
            (mul_nonneg (inv_nonneg.mpr (blockS_pos hβ hlam).le) (blockQ_pos _).le)
      _ = (blockS βstar lam)⁻¹ * (blockQ a.1 * blockM a.1) := by ring
  have hkl1_ac : (marginalFst ρ.toProbabilityMeasure).toMeasure ≪ blockMu βstar := by
    rw [hfst_eq]
    exact ac_of_discrete_compl_null (blockBestCouplingMeasure_fst_compl_range βstar lam)
      fun a ↦ by rw [blockMu_singleton, ENNReal.ofReal_pos]; exact blockP_pos hβ a.1 a.2
  have hkl2_ac : (marginalSnd ρ.toProbabilityMeasure).toMeasure ≪ blockNu := by
    rw [hsnd_eq]
    exact ac_of_discrete_compl_null (blockBestCouplingMeasure_snd_compl_range hβ hlam)
      fun j ↦ by rw [blockNu_singleton, ENNReal.ofReal_pos]; exact blockQ_pos j
  have hkl1_eq : klDiv (marginalFst ρ.toProbabilityMeasure).toMeasure (blockMu βstar) =
      ∑' a : ℕ × Fin 3, ENNReal.ofReal
        (blockP βstar a.1 a.2 * klFun (blockR1 βstar a lam / blockP βstar a.1 a.2)) := by
    refine klDiv_discrete_eq_tsum blockPtX_injective hkl1_ac (blockMu_compl_range βstar)
      (fun a ↦ blockP βstar a.1 a.2) (fun a ↦ blockR1 βstar a lam)
      (fun a ↦ blockP_pos hβ a.1 a.2) (fun a ↦ blockMu_singleton βstar a)
      (fun a ↦ by rw [hfst_eq, blockBestCouplingMeasure_fst_singleton])
      (fun a ↦ (blockR1_pos hβ a hlam).le)
  have hkl2_eq : klDiv (marginalSnd ρ.toProbabilityMeasure).toMeasure blockNu =
      ∑' j : ℕ, ENNReal.ofReal (blockQ j * klFun (blockR2 βstar j lam / blockQ j)) := by
    refine klDiv_discrete_eq_tsum blockPtY_injective hkl2_ac blockNu_compl_range
      blockQ (fun j ↦ blockR2 βstar j lam) blockQ_pos blockNu_singleton
      (fun j ↦ by rw [hsnd_eq, blockBestCouplingMeasure_snd_singleton hβ j hlam])
      (fun j ↦ (blockR2_pos hβ j hlam).le)
  have hsum_kl1 : Summable fun a : ℕ × Fin 3 ↦
      blockP βstar a.1 a.2 * klFun (blockR1 βstar a lam / blockP βstar a.1 a.2) := by
    have heq : (fun a : ℕ × Fin 3 ↦
          blockP βstar a.1 a.2 * klFun (blockR1 βstar a lam / blockP βstar a.1 a.2)) =
        fun a ↦ blockR1 βstar a lam * Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) +
          (blockP βstar a.1 a.2 - blockR1 βstar a lam) := funext fun a ↦ by
      have h := klFun_change_base (blockP_pos hβ a.1 a.2) (blockR1_pos hβ a hlam)
        (blockR1_pos hβ a hlam).le
      rw [div_self (blockR1_pos hβ a hlam).ne', klFun_one, mul_zero, zero_add] at h
      exact h
    rw [heq]
    have hlog_sum : Summable fun a : ℕ × Fin 3 ↦
        blockR1 βstar a lam * Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) := by
      have hQ1 : Summable fun a : ℕ × Fin 3 ↦ blockQ a.1 := by
        simpa only [mul_one] using summable_blockQ.mul_of_nonneg
          (Summable.of_finite (f := fun _ : Fin 3 ↦ (1 : ℝ)))
          (fun k ↦ (blockQ_pos k).le) (fun _ ↦ zero_le_one)
      have hQM1 : Summable fun a : ℕ × Fin 3 ↦ blockQ a.1 * blockM a.1 := by
        have hM : Summable fun k : ℕ ↦ blockQ k * blockM k := by
          have heq : (fun k : ℕ ↦ blockQ k * blockM k) =
              fun k ↦ 4 * (blockQ k * ((k : ℝ) + 1) ^ 3) := funext fun k ↦ by
            rw [blockM_eq, blockD_def]; ring
          rw [heq]; exact (summable_blockQ_mul_pow 3).mul_left 4
        simpa only [mul_one] using hM.mul_of_nonneg
          (Summable.of_finite (f := fun _ : Fin 3 ↦ (1 : ℝ)))
          (fun k ↦ mul_nonneg (blockQ_pos k).le (by linarith [blockM_ge_four k]))
          (fun _ ↦ zero_le_one)
      refine Summable.of_norm_bounded
        ((hQ1.mul_left ((blockS βstar lam)⁻¹ * |Real.log (blockS βstar lam)|)).add
          (hQM1.mul_left ((blockS βstar lam)⁻¹ * (3 / (2 * lam))))) fun a ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (blockR1_pos hβ a hlam)]
      have hle_r : blockR1 βstar a lam ≤ (blockS βstar lam)⁻¹ * blockQ a.1 := by
        rw [blockR1_def]
        exact (Finset.single_le_sum (fun j _ ↦ (blockR_pos hβ a.1 j hlam).le)
          (Finset.mem_univ a.2)).trans (by rw [← blockR2_def]; exact blockR2_le hβ a.1 hlam)
      calc blockR1 βstar a lam * |Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2)|
          ≤ ((blockS βstar lam)⁻¹ * blockQ a.1) *
              (|Real.log (blockS βstar lam)| + 3 / (2 * lam) * blockM a.1) :=
            mul_le_mul hle_r (log_blockR1_div_blockP_abs_le hβ hlam a) (abs_nonneg _)
              (mul_nonneg (inv_nonneg.mpr (blockS_pos hβ hlam).le) (blockQ_pos _).le)
        _ = _ := by ring
    exact hlog_sum.add ((summable_blockP hβ).sub (summable_blockR1 hβ hlam))
  have hsum_kl2 : Summable fun j : ℕ ↦
      blockQ j * klFun (blockR2 βstar j lam / blockQ j) := by
    have heq : (fun j : ℕ ↦ blockQ j * klFun (blockR2 βstar j lam / blockQ j)) =
        fun j ↦ blockR2 βstar j lam * Real.log (blockR2 βstar j lam / blockQ j) +
          (blockQ j - blockR2 βstar j lam) := funext fun j ↦ by
      have h := klFun_change_base (blockQ_pos j) (blockR2_pos hβ j hlam)
        (blockR2_pos hβ j hlam).le
      rw [div_self (blockR2_pos hβ j hlam).ne', klFun_one, mul_zero, zero_add] at h
      exact h
    rw [heq]
    have hlog_sum : Summable fun j : ℕ ↦
        blockR2 βstar j lam * Real.log (blockR2 βstar j lam / blockQ j) := by
      have hM : Summable fun k : ℕ ↦ blockQ k * blockM k := by
        have heq : (fun k : ℕ ↦ blockQ k * blockM k) =
            fun k ↦ 4 * (blockQ k * ((k : ℝ) + 1) ^ 3) := funext fun k ↦ by
          rw [blockM_eq, blockD_def]; ring
        rw [heq]; exact (summable_blockQ_mul_pow 3).mul_left 4
      refine Summable.of_norm_bounded
        ((summable_blockQ.mul_left ((blockS βstar lam)⁻¹ * |Real.log (blockS βstar lam)|)).add
          (hM.mul_left ((blockS βstar lam)⁻¹ * (1 / (2 * lam))))) fun j ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (blockR2_pos hβ j hlam)]
      calc blockR2 βstar j lam * |Real.log (blockR2 βstar j lam / blockQ j)|
          ≤ ((blockS βstar lam)⁻¹ * blockQ j) *
              (|Real.log (blockS βstar lam)| + 1 / (2 * lam) * blockM j) :=
            mul_le_mul (blockR2_le hβ j hlam) (log_blockR2_div_blockQ_abs_le hβ hlam j)
              (abs_nonneg _)
              (mul_nonneg (inv_nonneg.mpr (blockS_pos hβ hlam).le) (blockQ_pos _).le)
        _ = _ := by ring
    exact hlog_sum.add (summable_blockQ.sub (summable_blockR2 hβ hlam))
  let c_tsum := ∑' a : ℕ × Fin 3, blockR1 βstar a lam * blockCostVal a.1 a.2 a.1
  let k1_tsum := ∑' a : ℕ × Fin 3,
    blockP βstar a.1 a.2 * klFun (blockR1 βstar a lam / blockP βstar a.1 a.2)
  let k2_tsum := ∑' j : ℕ, blockQ j * klFun (blockR2 βstar j lam / blockQ j)
  have heq_real : c_tsum / lam + k1_tsum + k2_tsum = -2 * Real.log (blockS βstar lam) := by
    let F : ℕ → ℝ := fun N ↦
      (∑ a ∈ Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Fin 3)),
          blockR1 βstar a lam * blockCostVal a.1 a.2 a.1) / lam +
        (∑ a ∈ Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Fin 3)),
          blockP βstar a.1 a.2 * klFun (blockR1 βstar a lam / blockP βstar a.1 a.2)) +
        (∑ j ∈ Finset.range (N + 1), blockQ j * klFun (blockR2 βstar j lam / blockQ j))
    let G : ℕ → ℝ := fun N ↦
      (∑ a ∈ Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Fin 3)),
          (blockP βstar a.1 a.2 - blockR1 βstar a lam)) +
        (∑ j ∈ Finset.range (N + 1), (blockQ j - blockR2 βstar j lam)) -
        2 * Real.log (blockS βstar lam) *
          (∑ a ∈ Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Fin 3)), blockR1 βstar a lam)
    have hFG : F = G := funext fun N ↦ by
      have hk1 : ∀ a : ℕ × Fin 3,
          blockP βstar a.1 a.2 * klFun (blockR1 βstar a lam / blockP βstar a.1 a.2) =
            blockR1 βstar a lam * Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) +
              (blockP βstar a.1 a.2 - blockR1 βstar a lam) := fun a ↦ by
        have h := klFun_change_base (blockP_pos hβ a.1 a.2) (blockR1_pos hβ a hlam)
          (blockR1_pos hβ a hlam).le
        rw [div_self (blockR1_pos hβ a hlam).ne', klFun_one, mul_zero, zero_add] at h
        exact h
      have hk2 : ∀ j : ℕ,
          blockQ j * klFun (blockR2 βstar j lam / blockQ j) =
            blockR2 βstar j lam * Real.log (blockR2 βstar j lam / blockQ j) +
              (blockQ j - blockR2 βstar j lam) := fun j ↦ by
        have h := klFun_change_base (blockQ_pos j) (blockR2_pos hβ j hlam)
          (blockR2_pos hβ j hlam).le
        rw [div_self (blockR2_pos hβ j hlam).ne', klFun_one, mul_zero, zero_add] at h
        exact h
      have hr2 : ∑ j ∈ Finset.range (N + 1),
            blockR2 βstar j lam * Real.log (blockR2 βstar j lam / blockQ j) =
          ∑ a ∈ Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Fin 3)),
            blockR1 βstar a lam * Real.log (blockR2 βstar a.1 lam / blockQ a.1) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [blockR2_def, blockR1_def, Finset.sum_mul]
      have hpot : ∀ a : ℕ × Fin 3,
          blockR1 βstar a lam * (blockCostVal a.1 a.2 a.1 / lam) +
            blockR1 βstar a lam * Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) +
            blockR1 βstar a lam * Real.log (blockR2 βstar a.1 lam / blockQ a.1) =
          -(2 * Real.log (blockS βstar lam)) * blockR1 βstar a lam := fun a ↦ by
        have hp := block_potential_decomp βstar hβ hlam a a.1
        simp only [↓reduceIte] at hp
        have heq0 : Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) +
            Real.log (blockR2 βstar a.1 lam / blockQ a.1) +
            blockCostVal a.1 a.2 a.1 / lam = -(2 * Real.log (blockS βstar lam)) := by
          linarith
        calc blockR1 βstar a lam * (blockCostVal a.1 a.2 a.1 / lam) +
              blockR1 βstar a lam * Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) +
              blockR1 βstar a lam * Real.log (blockR2 βstar a.1 lam / blockQ a.1)
            = blockR1 βstar a lam *
                (Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2) +
                  Real.log (blockR2 βstar a.1 lam / blockQ a.1) +
                  blockCostVal a.1 a.2 a.1 / lam) := by ring
          _ = _ := by rw [heq0]; ring
      dsimp only [F, G]
      simp_rw [hk1, hk2, Finset.sum_add_distrib, hr2, Finset.sum_div, mul_div_assoc]
      have hsum_pot := Finset.sum_congr rfl fun a (_ : a ∈ Finset.range (N + 1) ×ˢ
        (Finset.univ : Finset (Fin 3))) ↦ hpot a
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pot
      linarith
    have h_tendsto : ∀ (f : ℕ × Fin 3 → ℝ), Summable f →
        Tendsto (fun N ↦ ∑ a ∈ Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Fin 3)), f a)
          atTop (𝓝 (∑' a, f a)) := fun f hf ↦ by
      have hsum_k : Summable fun k : ℕ ↦ ∑ i : Fin 3, f (k, i) := by
        simpa only [tsum_fintype] using hf.prod
      have heq_N : ∀ N : ℕ,
          ∑ a ∈ Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Fin 3)), f a =
            ∑ k ∈ Finset.range (N + 1), ∑ i : Fin 3, f (k, i) := fun N ↦ by
        rw [Finset.sum_product]
      simp_rw [heq_N]
      rw [hf.tsum_prod' (fun _ ↦ Summable.of_finite)]
      simpa only [tsum_fintype, Function.comp_def] using
        hsum_k.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hF_lim : Tendsto F atTop (𝓝 (c_tsum / lam + k1_tsum + k2_tsum)) := by
      refine ((h_tendsto _ hsum_cost).div_const lam).add (h_tendsto _ hsum_kl1) |>.add ?_
      simpa only [Function.comp_def] using
        hsum_kl2.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hG_lim : Tendsto G atTop (𝓝 (-2 * Real.log (blockS βstar lam))) := by
      have h1 : Tendsto (fun N ↦ ∑ a ∈ Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Fin 3)),
            (blockP βstar a.1 a.2 - blockR1 βstar a lam))
          atTop (𝓝 0) := by
        have hsum_sub := (summable_blockP hβ).sub (summable_blockR1 hβ hlam)
        have htsum0 : ∑' a : ℕ × Fin 3, (blockP βstar a.1 a.2 - blockR1 βstar a lam) = 0 := by
          rw [(summable_blockP hβ).tsum_sub (summable_blockR1 hβ hlam),
            tsum_blockP hβ, tsum_blockR1 hβ hlam, sub_self]
        exact htsum0 ▸ h_tendsto _ hsum_sub
      have h2 : Tendsto (fun N ↦ ∑ j ∈ Finset.range (N + 1),
            (blockQ j - blockR2 βstar j lam)) atTop (𝓝 0) := by
        have hsum_sub := summable_blockQ.sub (summable_blockR2 hβ hlam)
        have htsum0 : ∑' j : ℕ, (blockQ j - blockR2 βstar j lam) = 0 := by
          rw [summable_blockQ.tsum_sub (summable_blockR2 hβ hlam),
            tsum_blockQ, tsum_blockR2 hβ hlam, sub_self]
        simpa only [Function.comp_def] using
          (htsum0 ▸ hsum_sub.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      have h3 : Tendsto (fun N ↦ ∑ a ∈ Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Fin 3)),
            blockR1 βstar a lam) atTop (𝓝 1) := by
        exact (tsum_blockR1 hβ hlam) ▸ h_tendsto _ (summable_blockR1 hβ hlam)
      have hlim : Tendsto G atTop (𝓝 ((0 + 0) - 2 * Real.log (blockS βstar lam) * 1)) :=
        (h1.add h2).sub ((tendsto_const_nhds (x := 2 * Real.log (blockS βstar lam))).mul h3)
      rw [zero_add, mul_one, zero_sub, ← neg_mul] at hlim
      exact hlim
    rw [hFG] at hF_lim
    exact tendsto_nhds_unique hF_lim hG_lim
  have hc_nn : 0 ≤ c_tsum :=
    tsum_nonneg fun a ↦ mul_nonneg (blockR1_pos hβ a hlam).le (blockCostVal_nonneg _ _ _)
  have hk1_nn : 0 ≤ k1_tsum := tsum_nonneg fun a ↦
    mul_nonneg (blockP_pos hβ a.1 a.2).le
      (klFun_nonneg (div_nonneg (blockR1_pos hβ a hlam).le (blockP_pos hβ a.1 a.2).le))
  have hk2_nn : 0 ≤ k2_tsum := tsum_nonneg fun j ↦
    mul_nonneg (blockQ_pos j).le
      (klFun_nonneg (div_nonneg (blockR2_pos hβ j hlam).le (blockQ_pos j).le))
  rw [entropicEnergy_def, entropicEnergyProb_def, klResidualOf_def, hcost_eq, hkl1_eq, hkl2_eq,
    ← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg (blockR1_pos hβ a hlam).le
      (blockCostVal_nonneg _ _ _)) hsum_cost,
    ← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg (blockP_pos hβ a.1 a.2).le
      (klFun_nonneg (div_nonneg (blockR1_pos hβ a hlam).le (blockP_pos hβ a.1 a.2).le)))
      hsum_kl1,
    ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (blockQ_pos j).le
      (klFun_nonneg (div_nonneg (blockR2_pos hβ j hlam).le (blockQ_pos j).le))) hsum_kl2]
  change ENNReal.ofReal c_tsum +
      ENNReal.ofReal lam * (ENNReal.ofReal k1_tsum + ENNReal.ofReal k2_tsum) = _
  rw [← ENNReal.ofReal_add hk1_nn hk2_nn, ← ENNReal.ofReal_mul hlam.le,
    ← ENNReal.ofReal_add hc_nn (mul_nonneg hlam.le (add_nonneg hk1_nn hk2_nn))]
  congr 1
  calc c_tsum + lam * (k1_tsum + k2_tsum)
      = lam * (c_tsum / lam + k1_tsum + k2_tsum) := by field_simp [hlam.ne']; ring
    _ = lam * (-2 * Real.log (blockS βstar lam)) := by rw [heq_real]
    _ = -2 * lam * Real.log (blockS βstar lam) := by ring

private lemma tendsto_tail_finset_compl_zero {α : Type*} {g : α → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg : Summable g) (F : ℕ → Finset α)
    (hcov : ∀ x : α, ∃ N₀ : ℕ, ∀ N ≥ N₀, x ∈ F N) :
    Tendsto (fun N : ℕ ↦ ∑' x : α, (F N : Set α)ᶜ.indicator g x) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK'⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hg.hasSum ε hε)
  have hK : dist (∑ b ∈ K, g b) (∑' b, g b) < ε := hK' K le_rfl
  choose N₀ hN₀ using fun x : K ↦ hcov x.1
  let Nmax : ℕ := K.attach.sup N₀
  refine ⟨Nmax, fun N hN ↦ ?_⟩
  have hsub : K ⊆ F N := fun x hx ↦
    hN₀ ⟨x, hx⟩ N ((Finset.le_sup (f := N₀) (Finset.mem_attach K ⟨x, hx⟩)).trans hN)
  have hsum_ind : Summable ((F N : Set α)ᶜ.indicator g) := hg.indicator (F N : Set α)ᶜ
  have hsum_in : Summable ((F N : Set α).indicator g) := hg.indicator (F N : Set α)
  have hsum_eq : ∑' x : α, (F N : Set α)ᶜ.indicator g x +
      ∑' x : α, (F N : Set α).indicator g x = ∑' x : α, g x := by
    rw [← hsum_ind.tsum_add hsum_in]
    congr 1; ext x
    exact congr_fun (Set.indicator_compl_add_self (F N : Set α) g) x
  have hge_K : ∑ x ∈ K, g x ≤ ∑' x : α, (F N : Set α).indicator g x := by
    calc ∑ x ∈ K, g x = ∑ x ∈ K, (F N : Set α).indicator g x :=
          Finset.sum_congr rfl fun x hx ↦
            (Set.indicator_of_mem (Finset.mem_coe.2 (hsub hx)) g).symm
      _ ≤ ∑' x : α, (F N : Set α).indicator g x :=
          hsum_in.sum_le_tsum K fun x _ ↦
            Set.indicator_apply_nonneg fun _ ↦ hg_nn x
  have hdiff : ∑' x : α, g x - ∑ x ∈ K, g x < ε := by
    rw [Real.dist_eq, abs_sub_comm] at hK
    exact (le_abs_self _).trans_lt hK
  have hnn : 0 ≤ ∑' x : α, (F N : Set α)ᶜ.indicator g x :=
    tsum_nonneg fun x ↦ Set.indicator_apply_nonneg fun _ ↦ hg_nn x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private lemma summable_indicator_of_nonneg {α : Type*} {g : α → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg : Summable g) (S : Set α) :
    Summable (S.indicator g) :=
  hg.of_nonneg_of_le (fun x ↦ Set.indicator_apply_nonneg fun _ ↦ hg_nn x)
    (fun x ↦ Set.indicator_le_self' (fun y _ ↦ hg_nn y) x)

private lemma tendsto_blockR1_tail_zero {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) {s : (ℕ × Fin 3) × ℕ → ℝ} (hs_nn : ∀ p, 0 ≤ s p)
    (hs_sum : Summable s) (hsum_cost : Summable fun p : (ℕ × Fin 3) × ℕ ↦
      s p * blockCostVal p.1.1 p.1.2 p.2) :
    Tendsto (fun N : ℕ ↦
      ∑ a ∈ Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Fin 3)),
        (∑' m : ℕ, s (a, m + (N + 1))) *
          Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2)) atTop (𝓝 0) := by
  let A : ℕ → Finset (ℕ × Fin 3) := fun N ↦ Finset.range (N + 1) ×ˢ Finset.univ
  let B : ℕ → Finset ℕ := fun N ↦ Finset.range (N + 1)
  let AB : ℕ → Finset ((ℕ × Fin 3) × ℕ) := fun N ↦ A N ×ˢ B N
  let g_dom : (ℕ × Fin 3) × ℕ → ℝ := fun p ↦
    s p * (|Real.log (blockS βstar lam)| + 3 / (2 * lam) * blockCostVal p.1.1 p.1.2 p.2)
  have hg_nn : ∀ p, 0 ≤ g_dom p := fun p ↦ mul_nonneg (hs_nn p)
    (add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (blockCostVal_nonneg _ _ _)))
  have hg_sum : Summable g_dom := by
    have heq : g_dom = fun p ↦ |Real.log (blockS βstar lam)| * s p +
        3 / (2 * lam) * (s p * blockCostVal p.1.1 p.1.2 p.2) := funext fun p ↦ by
      dsimp [g_dom]; ring
    rw [heq]; exact (hs_sum.mul_left _).add (hsum_cost.mul_left _)
  have hcov : ∀ p : (ℕ × Fin 3) × ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, p ∈ AB N := fun p ↦
    ⟨max p.1.1 p.2, fun N hN ↦ Finset.mem_product.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_univ _⟩,
        Finset.mem_range.2 (by omega)⟩⟩
  have htail := tendsto_tail_finset_compl_zero hg_nn hg_sum AB hcov
  have hbd : ∀ N : ℕ,
      |∑ a ∈ A N, (∑' m : ℕ, s (a, m + (N + 1))) *
          Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2)| ≤
        ∑' p : (ℕ × Fin 3) × ℕ, (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator g_dom p := fun N ↦ by
    have htri : |∑ a ∈ A N, (∑' m : ℕ, s (a, m + (N + 1))) *
          Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2)| ≤
        ∑ a ∈ A N, (∑' m : ℕ, s (a, m + (N + 1))) *
          |Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (tsum_nonneg fun m ↦ hs_nn _)]
    have hstep1 : ∑ a ∈ A N, (∑' m : ℕ, s (a, m + (N + 1))) *
          |Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2)| ≤
        ∑ a ∈ A N, ∑' m : ℕ, g_dom (a, m + (N + 1)) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      rw [← tsum_mul_right]
      have hsum_m : Summable fun m : ℕ ↦ s (a, m + (N + 1)) :=
        (hs_sum.prod_factor a).comp_injective (add_left_injective (N + 1))
      have hsum_gm : Summable fun m : ℕ ↦ g_dom (a, m + (N + 1)) :=
        (hg_sum.prod_factor a).comp_injective (add_left_injective (N + 1))
      refine (hsum_m.mul_right _).tsum_le_tsum (fun m ↦ ?_) hsum_gm
      have hne : m + (N + 1) ≠ a.1 := by
        have := Finset.mem_range.1 (Finset.mem_product.1 ha).1
        omega
      have ha_le : blockM a.1 ≤ blockCostVal a.1 a.2 (m + (N + 1)) := by
        rw [blockCostVal_of_ne a.1 a.2 hne]; linarith [blockM_ge_four (m + (N + 1))]
      have hcoef : (0 : ℝ) ≤ 3 / (2 * lam) := by positivity
      have hf0 := (log_blockR1_div_blockP_abs_le hβ hlam a).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha_le hcoef))
      exact mul_le_mul_of_nonneg_left hf0 (hs_nn _)
    have hstep2 : ∑ a ∈ A N, ∑' m : ℕ, g_dom (a, m + (N + 1)) ≤
        ∑' p : (ℕ × Fin 3) × ℕ, (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator g_dom p := by
      have hsum_ind : Summable ((AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator g_dom) :=
        summable_indicator_of_nonneg hg_nn hg_sum (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ
      rw [hsum_ind.tsum_prod' fun a ↦ hsum_ind.prod_factor a]
      have hslice : ∀ a ∈ A N, ∑' m : ℕ, g_dom (a, m + (N + 1)) =
          ∑' j : ℕ, (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator g_dom (a, j) := fun a ha ↦ by
        have hj_sum := hsum_ind.prod_factor a
        rw [← hj_sum.sum_add_tsum_nat_add (N + 1)]
        have hzero : ∑ j ∈ Finset.range (N + 1),
            (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator g_dom (a, j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem
            (not_not.2 (Finset.mem_coe.2 (Finset.mem_product.2 ⟨ha, hj⟩))) g_dom
        rw [hzero, zero_add]
        congr 1; ext m
        have hnot : (a, m + (N + 1)) ∈ (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ := fun hmem ↦ by
          have := Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_coe.1 hmem)).2
          omega
        exact (Set.indicator_of_mem hnot g_dom).symm
      calc ∑ a ∈ A N, ∑' m : ℕ, g_dom (a, m + (N + 1))
          = ∑ a ∈ A N, ∑' j : ℕ, (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator g_dom (a, j) :=
            Finset.sum_congr rfl hslice
        _ ≤ ∑' a : ℕ × Fin 3, ∑' j : ℕ,
              (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator g_dom (a, j) :=
            hsum_ind.prod.sum_le_tsum (A N) fun a _ ↦
              tsum_nonneg fun j ↦ Set.indicator_apply_nonneg fun _ ↦ hg_nn _
    exact htri.trans (hstep1.trans hstep2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using htail.neg) htail
    (Eventually.of_forall fun N ↦ (abs_le.1 (hbd N)).1)
    (Eventually.of_forall fun N ↦ (abs_le.1 (hbd N)).2)

private lemma tendsto_blockR2_tail_zero {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) {s : (ℕ × Fin 3) × ℕ → ℝ} (hs_nn : ∀ p, 0 ≤ s p)
    (hs_sum : Summable s) (hsum_cost : Summable fun p : (ℕ × Fin 3) × ℕ ↦
      s p * blockCostVal p.1.1 p.1.2 p.2) :
    Tendsto (fun N : ℕ ↦
      ∑ j ∈ Finset.range (N + 1),
        (∑' m : ℕ, ∑ i : Fin 3, s ((m + (N + 1), i), j)) *
          Real.log (blockR2 βstar j lam / blockQ j)) atTop (𝓝 0) := by
  let A : ℕ → Finset (ℕ × Fin 3) := fun N ↦ Finset.range (N + 1) ×ˢ Finset.univ
  let B : ℕ → Finset ℕ := fun N ↦ Finset.range (N + 1)
  let AB : ℕ → Finset ((ℕ × Fin 3) × ℕ) := fun N ↦ A N ×ˢ B N
  let g_dom : (ℕ × Fin 3) × ℕ → ℝ := fun p ↦
    s p * (|Real.log (blockS βstar lam)| + 1 / (2 * lam) * blockCostVal p.1.1 p.1.2 p.2)
  have hg_nn : ∀ p, 0 ≤ g_dom p := fun p ↦ mul_nonneg (hs_nn p)
    (add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (blockCostVal_nonneg _ _ _)))
  have hg_sum : Summable g_dom := by
    have heq : g_dom = fun p ↦ |Real.log (blockS βstar lam)| * s p +
        1 / (2 * lam) * (s p * blockCostVal p.1.1 p.1.2 p.2) := funext fun p ↦ by
      dsimp [g_dom]; ring
    rw [heq]; exact (hs_sum.mul_left _).add (hsum_cost.mul_left _)
  have hcov : ∀ p : (ℕ × Fin 3) × ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, p ∈ AB N := fun p ↦
    ⟨max p.1.1 p.2, fun N hN ↦ Finset.mem_product.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_univ _⟩,
        Finset.mem_range.2 (by omega)⟩⟩
  have htail := tendsto_tail_finset_compl_zero hg_nn hg_sum AB hcov
  have hbd : ∀ N : ℕ,
      |∑ j ∈ B N, (∑' m : ℕ, ∑ i : Fin 3, s ((m + (N + 1), i), j)) *
          Real.log (blockR2 βstar j lam / blockQ j)| ≤
        ∑' p : (ℕ × Fin 3) × ℕ, (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator g_dom p := fun N ↦ by
    have htri : |∑ j ∈ B N, (∑' m : ℕ, ∑ i : Fin 3, s ((m + (N + 1), i), j)) *
          Real.log (blockR2 βstar j lam / blockQ j)| ≤
        ∑ j ∈ B N, (∑' m : ℕ, ∑ i : Fin 3, s ((m + (N + 1), i), j)) *
          |Real.log (blockR2 βstar j lam / blockQ j)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (tsum_nonneg fun m ↦ Finset.sum_nonneg fun i _ ↦ hs_nn _)]
    have hstep1 : ∑ j ∈ B N, (∑' m : ℕ, ∑ i : Fin 3, s ((m + (N + 1), i), j)) *
          |Real.log (blockR2 βstar j lam / blockQ j)| ≤
        ∑ j ∈ B N, ∑' m : ℕ, ∑ i : Fin 3, g_dom ((m + (N + 1), i), j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hsum_m : Summable fun m : ℕ ↦ ∑ i : Fin 3, s ((m + (N + 1), i), j) := by
        have ha : Summable fun a : ℕ × Fin 3 ↦ s (a, j) :=
          hs_sum.comp_injective (Prod.mk_left_injective j)
        have hk : Summable fun k : ℕ ↦ ∑ i : Fin 3, s ((k, i), j) := by
          simpa only [tsum_fintype] using ha.prod
        exact hk.comp_injective (add_left_injective (N + 1))
      have hsum_gm : Summable fun m : ℕ ↦ ∑ i : Fin 3, g_dom ((m + (N + 1), i), j) := by
        have ha : Summable fun a : ℕ × Fin 3 ↦ g_dom (a, j) :=
          hg_sum.comp_injective (Prod.mk_left_injective j)
        have hk : Summable fun k : ℕ ↦ ∑ i : Fin 3, g_dom ((k, i), j) := by
          simpa only [tsum_fintype] using ha.prod
        exact hk.comp_injective (add_left_injective (N + 1))
      rw [← tsum_mul_right]
      refine (hsum_m.mul_right _).tsum_le_tsum (fun m ↦ ?_) hsum_gm
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hne : j ≠ m + (N + 1) := by have := Finset.mem_range.1 hj; omega
      have hj_le : blockM j ≤ blockCostVal (m + (N + 1)) i j := by
        rw [blockCostVal_of_ne (m + (N + 1)) i hne]; linarith [blockM_ge_four (m + (N + 1))]
      have hcoef : (0 : ℝ) ≤ 1 / (2 * lam) := by positivity
      have hg0 := (log_blockR2_div_blockQ_abs_le hβ hlam j).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj_le hcoef))
      exact mul_le_mul_of_nonneg_left hg0 (hs_nn _)
    have hstep2 : ∑ j ∈ B N, ∑' m : ℕ, ∑ i : Fin 3, g_dom ((m + (N + 1), i), j) ≤
        ∑' p : (ℕ × Fin 3) × ℕ, (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator g_dom p := by
      let f_ind : (ℕ × Fin 3) × ℕ → ℝ :=
        (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator g_dom
      have hsum_ind : Summable f_ind :=
        summable_indicator_of_nonneg hg_nn hg_sum (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ
      have hslice : ∀ j ∈ B N,
          ∑' m : ℕ, ∑ i : Fin 3, g_dom ((m + (N + 1), i), j) =
            ∑' a : ℕ × Fin 3, f_ind (a, j) := fun j hj ↦ by
        have ha_sum : Summable fun a : ℕ × Fin 3 ↦ f_ind (a, j) :=
          hsum_ind.prod_symm.prod_factor j
        have hk_sum : Summable fun k : ℕ ↦ ∑ i : Fin 3, f_ind ((k, i), j) := by
          simpa only [tsum_fintype] using ha_sum.prod
        rw [ha_sum.tsum_prod' (fun _ ↦ Summable.of_finite)]
        simp_rw [tsum_fintype]
        rw [← hk_sum.sum_add_tsum_nat_add (N + 1)]
        have hzero : ∑ k ∈ Finset.range (N + 1), ∑ i : Fin 3, f_ind ((k, i), j) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun i _ ↦
            Set.indicator_of_notMem (not_not.2 (Finset.mem_coe.2
              (Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hk, Finset.mem_univ i⟩, hj⟩))) g_dom
        rw [hzero, zero_add]
        congr 1; ext m; congr 1; ext i
        have hnot : ((m + (N + 1), i), j) ∈ (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ := fun hmem ↦ by
          have h1 : m + (N + 1) < N + 1 := Finset.mem_range.1
            (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_coe.1 hmem)).1).1
          omega
        exact (Set.indicator_of_mem hnot g_dom).symm
      have hcomm : ∑' j : ℕ, ∑' a : ℕ × Fin 3, f_ind (a, j) =
          ∑' p : (ℕ × Fin 3) × ℕ, f_ind p := by
        rw [hsum_ind.tsum_prod' (fun a ↦ hsum_ind.prod_factor a)]
        exact (hsum_ind.tsum_comm' (f := fun a j ↦ f_ind (a, j))
          (fun a ↦ hsum_ind.prod_factor a) (fun j ↦ hsum_ind.prod_symm.prod_factor j))
      calc ∑ j ∈ B N, ∑' m : ℕ, ∑ i : Fin 3, g_dom ((m + (N + 1), i), j)
          = ∑ j ∈ B N, ∑' a : ℕ × Fin 3, f_ind (a, j) := Finset.sum_congr rfl hslice
        _ ≤ ∑' j : ℕ, ∑' a : ℕ × Fin 3, f_ind (a, j) :=
            hsum_ind.prod_symm.prod.sum_le_tsum (B N) fun j _ ↦
              tsum_nonneg fun a ↦ Set.indicator_apply_nonneg fun _ ↦ hg_nn _
        _ = ∑' p : (ℕ × Fin 3) × ℕ, f_ind p := hcomm
    exact htri.trans (hstep1.trans hstep2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using htail.neg) htail
    (Eventually.of_forall fun N ↦ (abs_le.1 (hbd N)).1)
    (Eventually.of_forall fun N ↦ (abs_le.1 (hbd N)).2)

private lemma entropicEnergy_blockBestCoupling_le_and_eq {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam)
    {σ : TauCeti.WassersteinSpace 2
      (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))}
    (hfin : entropicEnergy blockCost (blockMu βstar) blockNu lam σ < ⊤) :
    entropicEnergy blockCost (blockMu βstar) blockNu lam (blockBestCoupling hβ hlam) ≤
        entropicEnergy blockCost (blockMu βstar) blockNu lam σ ∧
      (entropicEnergy blockCost (blockMu βstar) blockNu lam σ ≤
        entropicEnergy blockCost (blockMu βstar) blockNu lam (blockBestCoupling hβ hlam) →
        σ = blockBestCoupling hβ hlam) := by
  classical
  have hμ_prob := blockMu_isProbabilityMeasure hβ
  have hν_prob := blockNu_isProbabilityMeasure
  let σm := σ.toProbabilityMeasure.toMeasure
  let σ₁ := (marginalFst σ.toProbabilityMeasure).toMeasure
  let σ₂ := (marginalSnd σ.toProbabilityMeasure).toMeasure
  have hσ_prob : IsProbabilityMeasure σm := σ.toProbabilityMeasure.prop
  have hσ₁_prob : IsProbabilityMeasure σ₁ := (marginalFst σ.toProbabilityMeasure).prop
  have hσ₂_prob : IsProbabilityMeasure σ₂ := (marginalSnd σ.toProbabilityMeasure).prop
  have hbest_eq := entropicEnergy_blockBestCoupling_eq hβ hlam
  have hlt_top := hfin
  rw [entropicEnergy_def, entropicEnergyProb_def, klResidualOf_def] at hlt_top
  have hcost_lt : ∫⁻ z, ENNReal.ofReal (blockCost (WithLp.ofLp z)) ∂σm < ⊤ :=
    lt_of_le_of_lt le_self_add hlt_top
  have hkl_mul_lt : ENNReal.ofReal lam * (klDiv σ₁ (blockMu βstar) + klDiv σ₂ blockNu) < ⊤ :=
    lt_of_le_of_lt le_add_self hlt_top
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  have hkl1_lt : klDiv σ₁ (blockMu βstar) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, top_add, ENNReal.mul_top hlam0] at hkl_mul_lt
    exact lt_irrefl ⊤ hkl_mul_lt
  have hkl2_lt : klDiv σ₂ blockNu < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, add_top, ENNReal.mul_top hlam0] at hkl_mul_lt
    exact lt_irrefl ⊤ hkl_mul_lt
  have hσ₁_ac : σ₁ ≪ blockMu βstar := by
    by_contra hnac; exact hkl1_lt.ne (klDiv_of_not_ac hnac)
  have hσ₂_ac : σ₂ ≪ blockNu := by
    by_contra hnac; exact hkl2_lt.ne (klDiv_of_not_ac hnac)
  have hσ₁_c : σ₁ (Set.range blockPtX)ᶜ = 0 := hσ₁_ac (blockMu_compl_range βstar)
  have hσ₂_c : σ₂ (Set.range blockPtY)ᶜ = 0 := hσ₂_ac blockNu_compl_range
  let fZ : (ℕ × Fin 3) × ℕ →
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun p ↦ blockPtZ p.1 p.2
  have hσ_c : σm (Set.range fZ)ᶜ = 0 := by
    have hsub : (Set.range fZ)ᶜ ⊆
        (jointProjLeft 1 1 ⁻¹' (Set.range blockPtX)ᶜ) ∪
          (jointProjRight 1 1 ⁻¹' (Set.range blockPtY)ᶜ) := by
      intro z hz
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hnot
      rcases hnot.1 with ⟨a, ha⟩
      rcases hnot.2 with ⟨j, hj⟩
      apply hz
      refine ⟨(a, j), ?_⟩
      dsimp only [fZ]
      rw [blockPtZ_def]
      exact congrArg (WithLp.toLp 2) (Prod.ext ha hj)
    have hnull1 : σm (jointProjLeft 1 1 ⁻¹' (Set.range blockPtX)ᶜ) = 0 := by
      rw [← Measure.map_apply (jointProjLeft 1 1).continuous.measurable
        (Set.Countable.measurableSet (Set.countable_range _)).compl, ← coe_marginalFst]
      exact hσ₁_c
    have hnull2 : σm (jointProjRight 1 1 ⁻¹' (Set.range blockPtY)ᶜ) = 0 := by
      rw [← Measure.map_apply (jointProjRight 1 1).continuous.measurable
        (Set.Countable.measurableSet (Set.countable_range _)).compl, ← coe_marginalSnd]
      exact hσ₂_c
    exact measure_mono_null hsub (measure_union_null hnull1 hnull2)
  let s : (ℕ × Fin 3) × ℕ → ℝ := fun p ↦ (σm {fZ p}).toReal
  let s₁ : ℕ × Fin 3 → ℝ := fun a ↦ (σ₁ {blockPtX a}).toReal
  let s₂ : ℕ → ℝ := fun j ↦ (σ₂ {blockPtY j}).toReal
  have hs_nn : ∀ p, 0 ≤ s p := fun _ ↦ ENNReal.toReal_nonneg
  have hs₁_nn : ∀ a, 0 ≤ s₁ a := fun _ ↦ ENNReal.toReal_nonneg
  have hs₂_nn : ∀ j, 0 ≤ s₂ j := fun _ ↦ ENNReal.toReal_nonneg
  have hs_ofReal : ∀ p, ENNReal.ofReal (s p) = σm {fZ p} :=
    fun p ↦ ENNReal.ofReal_toReal (measure_ne_top σm _)
  have hs₁_ofReal : ∀ a, ENNReal.ofReal (s₁ a) = σ₁ {blockPtX a} :=
    fun a ↦ ENNReal.ofReal_toReal (measure_ne_top σ₁ _)
  have hs₂_ofReal : ∀ j, ENNReal.ofReal (s₂ j) = σ₂ {blockPtY j} :=
    fun j ↦ ENNReal.ofReal_toReal (measure_ne_top σ₂ _)
  have hσ_tsum1 : ∑' p : (ℕ × Fin 3) × ℕ, σm {fZ p} = 1 := by
    have h1 := lintegral_discrete_range blockPtZ_injective hσ_c (fun _ ↦ (1 : ℝ≥0∞))
    simp only [lintegral_one, measure_univ, one_mul] at h1
    exact h1.symm
  have hs_sum : Summable s := ENNReal.summable_toReal (by rw [hσ_tsum1]; exact ENNReal.one_ne_top)
  have hs_tsum : ∑' p, s p = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun p ↦ measure_ne_top σm _), hσ_tsum1, ENNReal.toReal_one]
  have hs_row : ∀ a : ℕ × Fin 3, Summable (fun j ↦ s (a, j)) ∧ s₁ a = ∑' j, s (a, j) := by
    intro a
    have hsum_j : Summable (fun j ↦ s (a, j)) := hs_sum.prod_factor a
    have heq_a : σ₁ {blockPtX a} = ∑' j : ℕ, σm {fZ (a, j)} := by
      have hm_x : MeasurableSet (jointProjLeft 1 1 ⁻¹' {blockPtX a}) :=
        (jointProjLeft 1 1).continuous.measurable (measurableSet_singleton _)
      calc σ₁ {blockPtX a}
          = σm (jointProjLeft 1 1 ⁻¹' {blockPtX a}) := by
            rw [← Measure.map_apply (jointProjLeft 1 1).continuous.measurable
              (measurableSet_singleton _)]
            rfl
        _ = ∫⁻ z, Set.indicator (jointProjLeft 1 1 ⁻¹' {blockPtX a}) (fun _ ↦ 1) z ∂σm := by
            rw [lintegral_indicator hm_x, lintegral_one, Measure.restrict_apply_univ]
        _ = ∑' p : (ℕ × Fin 3) × ℕ,
              Set.indicator (jointProjLeft 1 1 ⁻¹' {blockPtX a}) (fun _ ↦ 1) (fZ p) *
                σm {fZ p} :=
            lintegral_discrete_range blockPtZ_injective hσ_c _
        _ = ∑' a' : ℕ × Fin 3, ∑' j : ℕ,
              Set.indicator (jointProjLeft 1 1 ⁻¹' {blockPtX a}) (fun _ ↦ 1) (fZ (a', j)) *
                σm {fZ (a', j)} := tsum_prod'
        _ = ∑' j : ℕ, σm {fZ (a, j)} := by
            rw [tsum_eq_single a]
            · congr 1; ext j
              have hmem : fZ (a, j) ∈ jointProjLeft 1 1 ⁻¹' {blockPtX a} := by
                simp only [fZ, Set.mem_preimage, Set.mem_singleton_iff, jointProjLeft_blockPtZ]
              rw [Set.indicator_of_mem hmem, one_mul]
            · intro a' ha'
              have hzero : ∀ j : ℕ,
                  Set.indicator (jointProjLeft 1 1 ⁻¹' {blockPtX a}) (fun _ ↦ 1) (fZ (a', j)) *
                    σm {fZ (a', j)} = 0 := fun j ↦ by
                have hne : blockPtX a' ≠ blockPtX a := fun h ↦ ha' (blockPtX_injective h)
                have hnot : fZ (a', j) ∉ jointProjLeft 1 1 ⁻¹' {blockPtX a} := by
                  simpa only [fZ, Set.mem_preimage, Set.mem_singleton_iff,
                    jointProjLeft_blockPtZ] using hne
                rw [Set.indicator_of_notMem hnot, zero_mul]
              simp_rw [hzero, tsum_zero]
    refine ⟨hsum_j, ?_⟩
    have heq_real := congrArg ENNReal.toReal heq_a
    rw [ENNReal.tsum_toReal_eq (fun j ↦ measure_ne_top σm _)] at heq_real
    exact heq_real
  have hs_col : ∀ j : ℕ, Summable (fun a ↦ s (a, j)) ∧ s₂ j = ∑' a, s (a, j) := by
    intro j
    have hsum_a : Summable (fun a ↦ s (a, j)) := hs_sum.prod_symm.prod_factor j
    have heq_j : σ₂ {blockPtY j} = ∑' a : ℕ × Fin 3, σm {fZ (a, j)} := by
      have hm_y : MeasurableSet (jointProjRight 1 1 ⁻¹' {blockPtY j}) :=
        (jointProjRight 1 1).continuous.measurable (measurableSet_singleton _)
      calc σ₂ {blockPtY j}
          = σm (jointProjRight 1 1 ⁻¹' {blockPtY j}) := by
            rw [← Measure.map_apply (jointProjRight 1 1).continuous.measurable
              (measurableSet_singleton _)]
            rfl
        _ = ∫⁻ z, Set.indicator (jointProjRight 1 1 ⁻¹' {blockPtY j}) (fun _ ↦ 1) z ∂σm := by
            rw [lintegral_indicator hm_y, lintegral_one, Measure.restrict_apply_univ]
        _ = ∑' p : (ℕ × Fin 3) × ℕ,
              Set.indicator (jointProjRight 1 1 ⁻¹' {blockPtY j}) (fun _ ↦ 1) (fZ p) *
                σm {fZ p} :=
            lintegral_discrete_range blockPtZ_injective hσ_c _
        _ = ∑' a : ℕ × Fin 3, ∑' j' : ℕ,
              Set.indicator (jointProjRight 1 1 ⁻¹' {blockPtY j}) (fun _ ↦ 1) (fZ (a, j')) *
                σm {fZ (a, j')} := tsum_prod'
        _ = ∑' a : ℕ × Fin 3, σm {fZ (a, j)} := by
            congr 1; ext a
            rw [tsum_eq_single j]
            · have hmem : fZ (a, j) ∈ jointProjRight 1 1 ⁻¹' {blockPtY j} := by
                simp only [fZ, Set.mem_preimage, Set.mem_singleton_iff, jointProjRight_blockPtZ]
              rw [Set.indicator_of_mem hmem, one_mul]
            · intro j' hj'
              have hne : blockPtY j' ≠ blockPtY j := fun h ↦ hj' (blockPtY_injective h)
              have hnot : fZ (a, j') ∉ jointProjRight 1 1 ⁻¹' {blockPtY j} := by
                simpa only [fZ, Set.mem_preimage, Set.mem_singleton_iff,
                  jointProjRight_blockPtZ] using hne
              rw [Set.indicator_of_notMem hnot, zero_mul]
    refine ⟨hsum_a, ?_⟩
    have heq_real := congrArg ENNReal.toReal heq_j
    rw [ENNReal.tsum_toReal_eq (fun a ↦ measure_ne_top σm _)] at heq_real
    exact heq_real
  have hcost_σ : ∫⁻ z, ENNReal.ofReal (blockCost (WithLp.ofLp z)) ∂σm =
      ∑' p : (ℕ × Fin 3) × ℕ, ENNReal.ofReal (s p * blockCostVal p.1.1 p.1.2 p.2) := by
    rw [lintegral_discrete_range blockPtZ_injective hσ_c]
    congr 1; ext p
    have hxy : WithLp.ofLp (fZ p) = (blockPtX p.1, blockPtY p.2) :=
      Prod.ext (blockPtZ_fst p.1 p.2) (blockPtZ_snd p.1 p.2)
    rw [hxy, blockCost_apply_grid, ← hs_ofReal p,
      ← ENNReal.ofReal_mul (blockCostVal_nonneg _ _ _), mul_comm]
  have hsum_cost : Summable fun p : (ℕ × Fin 3) × ℕ ↦ s p * blockCostVal p.1.1 p.1.2 p.2 := by
    have hne : ∑' p : (ℕ × Fin 3) × ℕ,
        ENNReal.ofReal (s p * blockCostVal p.1.1 p.1.2 p.2) ≠ ⊤ :=
      hcost_σ ▸ hcost_lt.ne
    exact (ENNReal.summable_toReal hne).congr fun p ↦
      ENNReal.toReal_ofReal (mul_nonneg (hs_nn p) (blockCostVal_nonneg _ _ _))
  have hkl1_σ : klDiv σ₁ (blockMu βstar) =
      ∑' a : ℕ × Fin 3, ENNReal.ofReal
        (blockP βstar a.1 a.2 * klFun (s₁ a / blockP βstar a.1 a.2)) :=
    klDiv_discrete_eq_tsum blockPtX_injective hσ₁_ac (blockMu_compl_range βstar)
      (fun a ↦ blockP βstar a.1 a.2) s₁ (fun a ↦ blockP_pos hβ a.1 a.2)
      (fun a ↦ blockMu_singleton βstar a) (fun a ↦ (hs₁_ofReal a).symm) hs₁_nn
  have hkl2_σ : klDiv σ₂ blockNu =
      ∑' j : ℕ, ENNReal.ofReal (blockQ j * klFun (s₂ j / blockQ j)) :=
    klDiv_discrete_eq_tsum blockPtY_injective hσ₂_ac blockNu_compl_range
      blockQ s₂ blockQ_pos blockNu_singleton (fun j ↦ (hs₂_ofReal j).symm) hs₂_nn
  have hsum_kl1 : Summable fun a : ℕ × Fin 3 ↦
      blockP βstar a.1 a.2 * klFun (s₁ a / blockP βstar a.1 a.2) := by
    have h0 := ENNReal.summable_toReal (by rw [← hkl1_σ]; exact hkl1_lt.ne)
    refine h0.congr fun a ↦ ENNReal.toReal_ofReal (mul_nonneg (blockP_pos hβ a.1 a.2).le
      (klFun_nonneg (div_nonneg (hs₁_nn a) (blockP_pos hβ a.1 a.2).le)))
  have hsum_kl2 : Summable fun j : ℕ ↦ blockQ j * klFun (s₂ j / blockQ j) := by
    have h0 := ENNReal.summable_toReal (by rw [← hkl2_σ]; exact hkl2_lt.ne)
    refine h0.congr fun j ↦ ENNReal.toReal_ofReal (mul_nonneg (blockQ_pos j).le
      (klFun_nonneg (div_nonneg (hs₂_nn j) (blockQ_pos j).le)))
  have hc_tsum_nn : 0 ≤ ∑' p : (ℕ × Fin 3) × ℕ, s p * blockCostVal p.1.1 p.1.2 p.2 :=
    tsum_nonneg fun p ↦ mul_nonneg (hs_nn p) (blockCostVal_nonneg _ _ _)
  have hk1_tsum_nn : 0 ≤ ∑' a : ℕ × Fin 3,
      blockP βstar a.1 a.2 * klFun (s₁ a / blockP βstar a.1 a.2) :=
    tsum_nonneg fun a ↦ mul_nonneg (blockP_pos hβ a.1 a.2).le
      (klFun_nonneg (div_nonneg (hs₁_nn a) (blockP_pos hβ a.1 a.2).le))
  have hk2_tsum_nn : 0 ≤ ∑' j : ℕ, blockQ j * klFun (s₂ j / blockQ j) :=
    tsum_nonneg fun j ↦ mul_nonneg (blockQ_pos j).le
      (klFun_nonneg (div_nonneg (hs₂_nn j) (blockQ_pos j).le))
  let E_norm := (∑' p, s p * blockCostVal p.1.1 p.1.2 p.2) / lam +
    (∑' a, blockP βstar a.1 a.2 * klFun (s₁ a / blockP βstar a.1 a.2)) +
    (∑' j, blockQ j * klFun (s₂ j / blockQ j))
  have hE_σ_eq : entropicEnergy blockCost (blockMu βstar) blockNu lam σ =
      ENNReal.ofReal (lam * E_norm) := by
    rw [entropicEnergy_def, entropicEnergyProb_def, klResidualOf_def, hcost_σ, hkl1_σ, hkl2_σ,
      ← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ mul_nonneg (hs_nn p) (blockCostVal_nonneg _ _ _))
        hsum_cost,
      ← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg (blockP_pos hβ a.1 a.2).le
        (klFun_nonneg (div_nonneg (hs₁_nn a) (blockP_pos hβ a.1 a.2).le))) hsum_kl1,
      ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (blockQ_pos j).le
        (klFun_nonneg (div_nonneg (hs₂_nn j) (blockQ_pos j).le))) hsum_kl2,
      ← ENNReal.ofReal_add hk1_tsum_nn hk2_tsum_nn, ← ENNReal.ofReal_mul hlam.le,
      ← ENNReal.ofReal_add hc_tsum_nn (mul_nonneg hlam.le (add_nonneg hk1_tsum_nn hk2_tsum_nn))]
    congr 1
    dsimp only [E_norm]
    field_simp [hlam.ne']
    ring
  let f₀ : ℕ × Fin 3 → ℝ := fun a ↦ Real.log (blockR1 βstar a lam / blockP βstar a.1 a.2)
  let g₀ : ℕ → ℝ := fun j ↦ Real.log (blockR2 βstar j lam / blockQ j)
  let A : ℕ → Finset (ℕ × Fin 3) := fun N ↦ Finset.range (N + 1) ×ˢ Finset.univ
  let B : ℕ → Finset ℕ := fun N ↦ Finset.range (N + 1)
  let Δ : ℕ → ℝ := fun N ↦
    (∑ a ∈ A N, blockR1 βstar a lam * klFun (s₁ a / blockR1 βstar a lam)) +
      (∑ j ∈ B N, blockR2 βstar j lam * klFun (s₂ j / blockR2 βstar j lam)) +
      ∑ a ∈ A N, ∑ j ∈ B N,
        if j = a.1 then 0 else
          s (a, j) * (f₀ a + g₀ j + blockCostVal a.1 a.2 j / lam +
            2 * Real.log (blockS βstar lam))
  let R₁ : ℕ → ℝ := fun N ↦ ∑ a ∈ A N, (∑' m : ℕ, s (a, m + (N + 1))) * f₀ a
  let R₂ : ℕ → ℝ := fun N ↦
    ∑ j ∈ B N, (∑' m : ℕ, ∑ i : Fin 3, s ((m + (N + 1), i), j)) * g₀ j
  have hΔ_nn : ∀ N, 0 ≤ Δ N := fun N ↦ by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (blockR1_pos hβ a hlam).le
        (klFun_nonneg (div_nonneg (hs₁_nn a) (blockR1_pos hβ a hlam).le))
    · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (blockR2_pos hβ j hlam).le
        (klFun_nonneg (div_nonneg (hs₂_nn j) (blockR2_pos hβ j hlam).le))
    · refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs with hj
      · exact le_rfl
      · exact mul_nonneg (hs_nn (a, j))
          ((div_pos (by norm_num) hlam).le.trans (block_offdiag_gap_ge hβ hlam a hj))
  have hΔ_mono : Monotone Δ := fun M N hMN ↦ by
    have hAM : A M ⊆ A N := Finset.product_subset_product (Finset.range_mono (by omega))
      (Finset.Subset.refl _)
    have hBM : B M ⊆ B N := Finset.range_mono (by omega)
    have h1 : ∑ a ∈ A M, blockR1 βstar a lam * klFun (s₁ a / blockR1 βstar a lam) ≤
        ∑ a ∈ A N, blockR1 βstar a lam * klFun (s₁ a / blockR1 βstar a lam) :=
      Finset.sum_le_sum_of_subset_of_nonneg hAM fun a _ _ ↦
        mul_nonneg (blockR1_pos hβ a hlam).le
          (klFun_nonneg (div_nonneg (hs₁_nn a) (blockR1_pos hβ a hlam).le))
    have h2 : ∑ j ∈ B M, blockR2 βstar j lam * klFun (s₂ j / blockR2 βstar j lam) ≤
        ∑ j ∈ B N, blockR2 βstar j lam * klFun (s₂ j / blockR2 βstar j lam) :=
      Finset.sum_le_sum_of_subset_of_nonneg hBM fun j _ _ ↦
        mul_nonneg (blockR2_pos hβ j hlam).le
          (klFun_nonneg (div_nonneg (hs₂_nn j) (blockR2_pos hβ j hlam).le))
    have h3 : ∑ a ∈ A M, ∑ j ∈ B M, (if j = a.1 then 0 else
          s (a, j) * (f₀ a + g₀ j + blockCostVal a.1 a.2 j / lam +
            2 * Real.log (blockS βstar lam))) ≤
        ∑ a ∈ A N, ∑ j ∈ B N, (if j = a.1 then 0 else
          s (a, j) * (f₀ a + g₀ j + blockCostVal a.1 a.2 j / lam +
            2 * Real.log (blockS βstar lam))) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hAM (fun a _ _ ↦
        Finset.sum_nonneg fun j _ ↦ ?_) |>.trans' ?_
      · split_ifs with hj
        · exact le_rfl
        · exact mul_nonneg (hs_nn (a, j))
            ((div_pos (by norm_num) hlam).le.trans (block_offdiag_gap_ge hβ hlam a hj))
      · refine Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg hBM fun j _ _ ↦ ?_
        split_ifs with hj
        · exact le_rfl
        · exact mul_nonneg (hs_nn (a, j))
            ((div_pos (by norm_num) hlam).le.trans (block_offdiag_gap_ge hβ hlam a hj))
    exact add_le_add (add_le_add h1 h2) h3
  let RHS : ℕ → ℝ := fun N ↦
    E_norm - (∑ a ∈ A N, (blockP βstar a.1 a.2 - blockR1 βstar a lam)) -
      (∑ j ∈ B N, (blockQ j - blockR2 βstar j lam)) +
      2 * Real.log (blockS βstar lam) * (∑ a ∈ A N, ∑ j ∈ B N, s (a, j)) - R₁ N - R₂ N
  have hΔ_le : ∀ N : ℕ, Δ N ≤ RHS N := by
    intro N
    have hcost_N : (∑ a ∈ A N, ∑ j ∈ B N, s (a, j) * blockCostVal a.1 a.2 j) / lam ≤
        (∑' p, s p * blockCostVal p.1.1 p.1.2 p.2) / lam := by
      refine div_le_div_of_nonneg_right ?_ hlam.le
      have heq_sum : ∑ a ∈ A N, ∑ j ∈ B N, s (a, j) * blockCostVal a.1 a.2 j =
          ∑ p ∈ A N ×ˢ B N, s p * blockCostVal p.1.1 p.1.2 p.2 := by
        conv_rhs => rw [Finset.sum_product]
      rw [heq_sum]
      exact hsum_cost.sum_le_tsum (A N ×ˢ B N) fun p _ ↦
        mul_nonneg (hs_nn p) (blockCostVal_nonneg _ _ _)
    have hkl1_N : ∑ a ∈ A N, blockP βstar a.1 a.2 * klFun (s₁ a / blockP βstar a.1 a.2) ≤
        ∑' a, blockP βstar a.1 a.2 * klFun (s₁ a / blockP βstar a.1 a.2) :=
      hsum_kl1.sum_le_tsum (A N) fun a _ ↦ mul_nonneg (blockP_pos hβ a.1 a.2).le
        (klFun_nonneg (div_nonneg (hs₁_nn a) (blockP_pos hβ a.1 a.2).le))
    have hkl2_N : ∑ j ∈ B N, blockQ j * klFun (s₂ j / blockQ j) ≤
        ∑' j, blockQ j * klFun (s₂ j / blockQ j) :=
      hsum_kl2.sum_le_tsum (B N) fun j _ ↦ mul_nonneg (blockQ_pos j).le
        (klFun_nonneg (div_nonneg (hs₂_nn j) (blockQ_pos j).le))
    have hsplit_s1 : ∀ a : ℕ × Fin 3,
        s₁ a = (∑ j ∈ B N, s (a, j)) + ∑' m : ℕ, s (a, m + (N + 1)) := fun a ↦ by
      rw [(hs_row a).2]
      exact ((hs_row a).1.sum_add_tsum_nat_add (N + 1)).symm
    have hsplit_s2 : ∀ j : ℕ,
        s₂ j = (∑ a ∈ A N, s (a, j)) +
          ∑' m : ℕ, ∑ i : Fin 3, s ((m + (N + 1), i), j) := fun j ↦ by
      rw [(hs_col j).2, (hs_col j).1.tsum_prod' (fun _ ↦ Summable.of_finite)]
      simp_rw [tsum_fintype]
      have hk : Summable fun k : ℕ ↦ ∑ i : Fin 3, s ((k, i), j) := by
        simpa only [tsum_fintype] using (hs_col j).1.prod
      rw [← hk.sum_add_tsum_nat_add (N + 1), Finset.sum_product]
    have hk1_id : ∀ a : ℕ × Fin 3,
        blockP βstar a.1 a.2 * klFun (s₁ a / blockP βstar a.1 a.2) =
          blockR1 βstar a lam * klFun (s₁ a / blockR1 βstar a lam) + s₁ a * f₀ a +
            (blockP βstar a.1 a.2 - blockR1 βstar a lam) := fun a ↦
      klFun_change_base (blockP_pos hβ a.1 a.2) (blockR1_pos hβ a hlam) (hs₁_nn a)
    have hk2_id : ∀ j : ℕ,
        blockQ j * klFun (s₂ j / blockQ j) =
          blockR2 βstar j lam * klFun (s₂ j / blockR2 βstar j lam) + s₂ j * g₀ j +
            (blockQ j - blockR2 βstar j lam) := fun j ↦
      klFun_change_base (blockQ_pos j) (blockR2_pos hβ j hlam) (hs₂_nn j)
    have hid : (∑ a ∈ A N, ∑ j ∈ B N, s (a, j) * blockCostVal a.1 a.2 j) / lam +
          (∑ a ∈ A N, blockP βstar a.1 a.2 * klFun (s₁ a / blockP βstar a.1 a.2)) +
          (∑ j ∈ B N, blockQ j * klFun (s₂ j / blockQ j)) =
        Δ N + (∑ a ∈ A N, (blockP βstar a.1 a.2 - blockR1 βstar a lam)) +
          (∑ j ∈ B N, (blockQ j - blockR2 βstar j lam)) -
          2 * Real.log (blockS βstar lam) * (∑ a ∈ A N, ∑ j ∈ B N, s (a, j)) +
          R₁ N + R₂ N := by
      simp_rw [hk1_id, hk2_id, Finset.sum_add_distrib]
      have hs1_sum : ∑ a ∈ A N, s₁ a * f₀ a =
          (∑ a ∈ A N, ∑ j ∈ B N, s (a, j) * f₀ a) + R₁ N := by
        simp_rw [hsplit_s1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]; rfl
      have hs2_sum : ∑ j ∈ B N, s₂ j * g₀ j =
          (∑ a ∈ A N, ∑ j ∈ B N, s (a, j) * g₀ j) + R₂ N := by
        simp_rw [hsplit_s2, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hdiag : ∀ a ∈ A N, ∀ j ∈ B N,
          s (a, j) * (blockCostVal a.1 a.2 j / lam) + s (a, j) * f₀ a + s (a, j) * g₀ j =
            (if j = a.1 then 0 else
              s (a, j) * (f₀ a + g₀ j + blockCostVal a.1 a.2 j / lam +
                2 * Real.log (blockS βstar lam))) -
            2 * Real.log (blockS βstar lam) * s (a, j) := fun a _ j _ ↦ by
        split_ifs with hj
        · subst hj
          have hp0 := block_potential_decomp βstar hβ hlam a a.1
          simp only [↓reduceIte] at hp0
          dsimp only [f₀, g₀]
          linear_combination s (a, a.1) * hp0
        · ring
      rw [hs1_sum, hs2_sum, Finset.sum_div]
      simp_rw [Finset.sum_div, mul_div_assoc]
      have hcomb : ∑ a ∈ A N, ∑ j ∈ B N, s (a, j) * (blockCostVal a.1 a.2 j / lam) +
            ∑ a ∈ A N, ∑ j ∈ B N, s (a, j) * f₀ a +
            ∑ a ∈ A N, ∑ j ∈ B N, s (a, j) * g₀ j =
          ∑ a ∈ A N, ∑ j ∈ B N, (if j = a.1 then 0 else
            s (a, j) * (f₀ a + g₀ j + blockCostVal a.1 a.2 j / lam +
              2 * Real.log (blockS βstar lam))) -
            2 * Real.log (blockS βstar lam) * (∑ a ∈ A N, ∑ j ∈ B N, s (a, j)) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun j hj ↦ hdiag a ha j hj
      dsimp only [Δ]
      linarith
    have hE_N' : (∑ a ∈ A N, ∑ j ∈ B N, s (a, j) * blockCostVal a.1 a.2 j) / lam +
          (∑ a ∈ A N, blockP βstar a.1 a.2 * klFun (s₁ a / blockP βstar a.1 a.2)) +
          (∑ j ∈ B N, blockQ j * klFun (s₂ j / blockQ j)) ≤ E_norm :=
      add_le_add (add_le_add hcost_N hkl1_N) hkl2_N
    dsimp only [RHS]
    linarith
  have hcov : ∀ p : (ℕ × Fin 3) × ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, p ∈ A N ×ˢ B N := fun p ↦
    ⟨max p.1.1 p.2, fun N hN ↦ Finset.mem_product.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_univ _⟩,
        Finset.mem_range.2 (by omega)⟩⟩
  have hR₁_lim : Tendsto R₁ atTop (𝓝 0) :=
    tendsto_blockR1_tail_zero hβ hlam hs_nn hs_sum hsum_cost
  have hR₂_lim : Tendsto R₂ atTop (𝓝 0) :=
    tendsto_blockR2_tail_zero hβ hlam hs_nn hs_sum hsum_cost
  have hRHS_lim : Tendsto RHS atTop (𝓝 (E_norm + 2 * Real.log (blockS βstar lam))) := by
    have h_tendsto : ∀ (f : ℕ × Fin 3 → ℝ), Summable f →
        Tendsto (fun N ↦ ∑ a ∈ A N, f a) atTop (𝓝 (∑' a, f a)) := fun f hf ↦ by
      have hsum_k : Summable fun k : ℕ ↦ ∑ i : Fin 3, f (k, i) := by
        simpa only [tsum_fintype] using hf.prod
      have heq_N : ∀ N : ℕ, ∑ a ∈ A N, f a = ∑ k ∈ B N, ∑ i : Fin 3, f (k, i) := fun N ↦ by
        rw [Finset.sum_product]
      simp_rw [heq_N]
      rw [hf.tsum_prod' (fun _ ↦ Summable.of_finite)]
      simpa only [tsum_fintype, Function.comp_def] using
        hsum_k.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun N ↦ ∑ a ∈ A N, (blockP βstar a.1 a.2 - blockR1 βstar a lam))
        atTop (𝓝 0) := by
      have hsum_sub := (summable_blockP hβ).sub (summable_blockR1 hβ hlam)
      have htsum0 : ∑' a : ℕ × Fin 3, (blockP βstar a.1 a.2 - blockR1 βstar a lam) = 0 := by
        rw [(summable_blockP hβ).tsum_sub (summable_blockR1 hβ hlam),
          tsum_blockP hβ, tsum_blockR1 hβ hlam, sub_self]
      exact htsum0 ▸ h_tendsto _ hsum_sub
    have h2 : Tendsto (fun N ↦ ∑ j ∈ B N, (blockQ j - blockR2 βstar j lam)) atTop (𝓝 0) := by
      have hsum_sub := summable_blockQ.sub (summable_blockR2 hβ hlam)
      have htsum0 : ∑' j : ℕ, (blockQ j - blockR2 βstar j lam) = 0 := by
        rw [summable_blockQ.tsum_sub (summable_blockR2 hβ hlam),
          tsum_blockQ, tsum_blockR2 hβ hlam, sub_self]
      simpa only [Function.comp_def] using
        (htsum0 ▸ hsum_sub.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    have h3 : Tendsto (fun N ↦ ∑ a ∈ A N, ∑ j ∈ B N, s (a, j)) atTop (𝓝 1) := by
      let AB : ℕ → Finset ((ℕ × Fin 3) × ℕ) := fun N ↦ A N ×ˢ B N
      have htail_s := tendsto_tail_finset_compl_zero hs_nn hs_sum AB hcov
      have heq_s : (fun N ↦ ∑ a ∈ A N, ∑ j ∈ B N, s (a, j)) =
          fun N ↦ 1 - ∑' p, (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator s p := funext fun N ↦ by
        have hsum_in : Summable ((AB N : Set ((ℕ × Fin 3) × ℕ)).indicator s) :=
          summable_indicator_of_nonneg hs_nn hs_sum (AB N : Set ((ℕ × Fin 3) × ℕ))
        have hsum_out : Summable ((AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator s) :=
          summable_indicator_of_nonneg hs_nn hs_sum (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ
        have hadd : ∑' p, (AB N : Set ((ℕ × Fin 3) × ℕ)).indicator s p +
            ∑' p, (AB N : Set ((ℕ × Fin 3) × ℕ))ᶜ.indicator s p = 1 := by
          rw [← hsum_in.tsum_add hsum_out, ← hs_tsum]
          congr 1; ext p
          exact congr_fun (Set.indicator_self_add_compl (AB N : Set ((ℕ × Fin 3) × ℕ)) s) p
        have hfin : ∑' p, (AB N : Set ((ℕ × Fin 3) × ℕ)).indicator s p =
            ∑ a ∈ A N, ∑ j ∈ B N, s (a, j) := by
          rw [tsum_eq_sum (s := AB N) fun p hp ↦ Set.indicator_of_notMem hp s]
          conv_lhs => rw [Finset.sum_product]
          exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun j hj ↦
            Set.indicator_of_mem (Finset.mem_coe.2 (Finset.mem_product.2 ⟨ha, hj⟩)) s
        linarith
      rw [heq_s]
      simpa only [sub_zero] using tendsto_const_nhds.sub htail_s
    have hlim : Tendsto RHS atTop
        (𝓝 (E_norm - 0 - 0 + 2 * Real.log (blockS βstar lam) * 1 - 0 - 0)) :=
      ((((tendsto_const_nhds (x := E_norm)).sub h1).sub h2).add
        ((tendsto_const_nhds (x := 2 * Real.log (blockS βstar lam))).mul h3)).sub
          hR₁_lim |>.sub hR₂_lim
    rw [sub_zero, sub_zero, mul_one, sub_zero, sub_zero] at hlim
    exact hlim
  have hnonneg_diff : 0 ≤ E_norm + 2 * Real.log (blockS βstar lam) :=
    ge_of_tendsto' hRHS_lim fun N ↦ (hΔ_nn N).trans (hΔ_le N)
  have hle_energy :
      entropicEnergy blockCost (blockMu βstar) blockNu lam (blockBestCoupling hβ hlam) ≤
        entropicEnergy blockCost (blockMu βstar) blockNu lam σ := by
    rw [hbest_eq, hE_σ_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul : 0 ≤ lam * (E_norm + 2 * Real.log (blockS βstar lam)) :=
      mul_nonneg hlam.le hnonneg_diff
    linarith
  refine ⟨hle_energy, fun hle ↦ ?_⟩
  rw [hE_σ_eq, hbest_eq] at hle
  have hlog_nonneg : 0 ≤ -2 * lam * Real.log (blockS βstar lam) := by
    have := Real.log_nonpos (blockS_pos hβ hlam).le (blockS_le_one hβ hlam)
    nlinarith
  have hle_real := (ENNReal.ofReal_le_ofReal_iff hlog_nonneg).1 hle
  have hnonpos_diff : E_norm + 2 * Real.log (blockS βstar lam) ≤ 0 := by
    have : lam * (E_norm + 2 * Real.log (blockS βstar lam)) ≤ 0 := by linarith
    exact (mul_nonpos_iff.mp this).resolve_right (fun ⟨h1, _⟩ ↦ not_lt.mpr h1 hlam) |>.2
  have hΔ_zero : ∀ N₀ : ℕ, Δ N₀ = 0 := fun N₀ ↦ by
    have hN₀_le : Δ N₀ ≤ E_norm + 2 * Real.log (blockS βstar lam) :=
      ge_of_tendsto hRHS_lim ((eventually_ge_atTop N₀).mono fun N hN ↦
        (hΔ_mono hN).trans (hΔ_le N))
    exact le_antisymm (hN₀_le.trans hnonpos_diff) (hΔ_nn N₀)
  have hs₁_eq : ∀ a : ℕ × Fin 3, s₁ a = blockR1 βstar a lam := fun a ↦ by
    have h0 := hΔ_zero a.1
    dsimp only [Δ] at h0
    have hsum1_nn : 0 ≤ ∑ b ∈ A a.1, blockR1 βstar b lam * klFun (s₁ b / blockR1 βstar b lam) :=
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (blockR1_pos hβ b hlam).le
        (klFun_nonneg (div_nonneg (hs₁_nn b) (blockR1_pos hβ b hlam).le))
    have hsum2_nn : 0 ≤ ∑ j ∈ B a.1, blockR2 βstar j lam * klFun (s₂ j / blockR2 βstar j lam) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (blockR2_pos hβ j hlam).le
        (klFun_nonneg (div_nonneg (hs₂_nn j) (blockR2_pos hβ j hlam).le))
    have hsum3_nn : 0 ≤ ∑ b ∈ A a.1, ∑ j ∈ B a.1, if j = b.1 then 0 else
        s (b, j) * (f₀ b + g₀ j + blockCostVal b.1 b.2 j / lam +
          2 * Real.log (blockS βstar lam)) :=
      Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun j _ ↦ by
        split_ifs with hj
        · exact le_rfl
        · exact mul_nonneg (hs_nn (b, j))
            ((div_pos (by norm_num) hlam).le.trans (block_offdiag_gap_ge hβ hlam b hj))
    have h12 : (∑ b ∈ A a.1, blockR1 βstar b lam * klFun (s₁ b / blockR1 βstar b lam)) +
        (∑ j ∈ B a.1, blockR2 βstar j lam * klFun (s₂ j / blockR2 βstar j lam)) = 0 :=
      (add_eq_zero_iff_of_nonneg (add_nonneg hsum1_nn hsum2_nn) hsum3_nn).1 h0 |>.1
    have h1 : ∑ b ∈ A a.1, blockR1 βstar b lam * klFun (s₁ b / blockR1 βstar b lam) = 0 :=
      (add_eq_zero_iff_of_nonneg hsum1_nn hsum2_nn).1 h12 |>.1
    have ha_mem : a ∈ A a.1 :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _), Finset.mem_univ _⟩
    have ha_zero : blockR1 βstar a lam * klFun (s₁ a / blockR1 βstar a lam) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_nonneg (blockR1_pos hβ b hlam).le
        (klFun_nonneg (div_nonneg (hs₁_nn b) (blockR1_pos hβ b hlam).le))).1 h1 a ha_mem
    have hkl0 : klFun (s₁ a / blockR1 βstar a lam) = 0 :=
      (mul_eq_zero.mp ha_zero).resolve_left (blockR1_pos hβ a hlam).ne'
    have hdiv1 : s₁ a / blockR1 βstar a lam = 1 :=
      (klFun_eq_zero_iff (div_nonneg (hs₁_nn a) (blockR1_pos hβ a hlam).le)).1 hkl0
    exact (div_eq_one_iff_eq (blockR1_pos hβ a hlam).ne').1 hdiv1
  have hs_offdiag : ∀ (a : ℕ × Fin 3) (j : ℕ), j ≠ a.1 → s (a, j) = 0 := fun a j hj ↦ by
    let N₀ := max a.1 j
    have h0 := hΔ_zero N₀
    dsimp only [Δ] at h0
    have hsum1_nn : 0 ≤ ∑ b ∈ A N₀, blockR1 βstar b lam * klFun (s₁ b / blockR1 βstar b lam) :=
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (blockR1_pos hβ b hlam).le
        (klFun_nonneg (div_nonneg (hs₁_nn b) (blockR1_pos hβ b hlam).le))
    have hsum2_nn : 0 ≤ ∑ m ∈ B N₀, blockR2 βstar m lam * klFun (s₂ m / blockR2 βstar m lam) :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (blockR2_pos hβ m hlam).le
        (klFun_nonneg (div_nonneg (hs₂_nn m) (blockR2_pos hβ m hlam).le))
    have hsum3_nn : 0 ≤ ∑ b ∈ A N₀, ∑ m ∈ B N₀, if m = b.1 then 0 else
        s (b, m) * (f₀ b + g₀ m + blockCostVal b.1 b.2 m / lam +
          2 * Real.log (blockS βstar lam)) :=
      Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun m _ ↦ by
        split_ifs with hm
        · exact le_rfl
        · exact mul_nonneg (hs_nn (b, m))
            ((div_pos (by norm_num) hlam).le.trans (block_offdiag_gap_ge hβ hlam b hm))
    have h3 : ∑ b ∈ A N₀, ∑ m ∈ B N₀, (if m = b.1 then 0 else
        s (b, m) * (f₀ b + g₀ m + blockCostVal b.1 b.2 m / lam +
          2 * Real.log (blockS βstar lam))) = 0 :=
      (add_eq_zero_iff_of_nonneg (add_nonneg hsum1_nn hsum2_nn) hsum3_nn).1 h0 |>.2
    have ha_mem : a ∈ A N₀ :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_left _ _)),
        Finset.mem_univ _⟩
    have hj_mem : j ∈ B N₀ := Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_right _ _))
    have ha_row : ∑ m ∈ B N₀, (if m = a.1 then 0 else
        s (a, m) * (f₀ a + g₀ m + blockCostVal a.1 a.2 m / lam +
          2 * Real.log (blockS βstar lam))) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ Finset.sum_nonneg fun m _ ↦ by
        split_ifs with hm
        · exact le_rfl
        · exact mul_nonneg (hs_nn (b, m))
            ((div_pos (by norm_num) hlam).le.trans (block_offdiag_gap_ge hβ hlam b hm))).1 h3 a
        ha_mem
    have haj_term := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ by
      split_ifs with hm
      · exact le_rfl
      · exact mul_nonneg (hs_nn (a, m))
          ((div_pos (by norm_num) hlam).le.trans (block_offdiag_gap_ge hβ hlam a hm))).1 ha_row j
      hj_mem
    simp only [hj, ↓reduceIte] at haj_term
    have hgap_pos : 0 < f₀ a + g₀ j + blockCostVal a.1 a.2 j / lam +
        2 * Real.log (blockS βstar lam) :=
      (div_pos (by norm_num) hlam).trans_le (block_offdiag_gap_ge hβ hlam a hj)
    exact (mul_eq_zero.mp haj_term).resolve_right hgap_pos.ne'
  have hs_diag : ∀ a : ℕ × Fin 3, s (a, a.1) = blockR1 βstar a lam := fun a ↦ by
    have hsum := (hs_row a).2
    rw [tsum_eq_single a.1 fun j hj ↦ hs_offdiag a j hj] at hsum
    rw [← hsum, hs₁_eq a]
  have hmeas_eq : σm = (blockBestCoupling hβ hlam).toProbabilityMeasure.toMeasure := by
    refine measure_eq_of_discrete_range_eq blockPtZ_injective hσ_c
      (blockBestCoupling_compl_range hβ hlam) fun p ↦ ?_
    rw [← hs_ofReal p]
    change ENNReal.ofReal (s (p.1, p.2)) =
      (blockBestCoupling hβ hlam).toProbabilityMeasure.toMeasure {blockPtZ p.1 p.2}
    rw [blockBestCoupling_singleton hβ hlam]
    split_ifs with hp
    · rw [hp, hs_diag p.1]
    · rw [hs_offdiag p.1 p.2 hp, ENNReal.ofReal_zero]
  exact TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective hmeas_eq)

/-- `blockBestCoupling` minimizes `entropicEnergy` over `\mathcal{P}_2` for every
`BlockParam βstar` and `\Lambda > 0`. -/
theorem blockParam_isMinOn_blockBestCoupling {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (entropicEnergy blockCost (blockMu βstar) blockNu lam) Set.univ
      (blockBestCoupling hβ hlam) := by
  intro σ _
  dsimp only [Set.mem_ofPred_eq]
  by_cases htop : entropicEnergy blockCost (blockMu βstar) blockNu lam σ = ⊤
  · rw [htop]; exact le_top
  · exact (entropicEnergy_blockBestCoupling_le_and_eq hβ hlam (lt_top_iff_ne_top.2 htop)).1

/-- Verification of Assumption 3.3 (`AssumpUniqueMinimizer`) for `(blockCost, blockMu βstar,
blockNu)` for every `BlockParam βstar`. -/
theorem blockParam_uniqueMinimizer {βstar : ℕ → ℝ} (hβ : BlockParam βstar) :
    AssumpUniqueMinimizer blockCost (blockMu βstar) blockNu := by
  rw [assumpUniqueMinimizer_def]
  intro lam hlam
  refine ⟨blockBestCoupling hβ hlam, blockParam_isMinOn_blockBestCoupling hβ hlam, fun σ hσ ↦ ?_⟩
  have hle : entropicEnergy blockCost (blockMu βstar) blockNu lam σ ≤
      entropicEnergy blockCost (blockMu βstar) blockNu lam (blockBestCoupling hβ hlam) :=
    hσ (Set.mem_univ _)
  have hfin : entropicEnergy blockCost (blockMu βstar) blockNu lam σ < ⊤ :=
    hle.trans_lt (entropicEnergy_blockBestCoupling_eq hβ hlam ▸ ENNReal.ofReal_lt_top)
  exact (entropicEnergy_blockBestCoupling_le_and_eq hβ hlam hfin).2 hle

/-- Identification of the abstract best response `bestResponse` with `blockBestCoupling`. -/
theorem blockBestResponse_eq {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    (huniq : AssumpUniqueMinimizer blockCost (blockMu βstar) blockNu)
    {lam : ℝ} (hlam : 0 < lam) :
    bestResponse blockCost (blockMu βstar) blockNu huniq lam = blockBestCoupling hβ hlam :=
  (eq_bestResponse_of_isMinOn huniq hlam (blockParam_isMinOn_blockBestCoupling hβ hlam)).symm

/-- Lower bound on the second moment of `b[(\beta^*_k)^{-1}]`:
`(k + 1) / (10 * \sqrt{2}) \le \int \|z\|^2 \, db[(\beta^*_k)^{-1}](z)`. -/
theorem blockBestResponse_secondMoment_at_inv_ge {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    (huniq : AssumpUniqueMinimizer blockCost (blockMu βstar) blockNu) (k : ℕ) :
    ((k : ℝ) + 1) / (10 * Real.sqrt 2) ≤
      ∫ z, ‖z‖ ^ 2 ∂
        (bestResponse blockCost (blockMu βstar) blockNu huniq
          ((βstar k)⁻¹)).toProbabilityMeasure.toMeasure := by
  have hβk : 0 < βstar k := (div_pos one_pos (by positivity)).trans_le (hβ.lo k)
  have hlam : 0 < (βstar k)⁻¹ := inv_pos.mpr hβk
  rw [blockBestResponse_eq hβ huniq hlam]
  let ρ := blockBestCoupling hβ hlam
  have hbm_prob : IsProbabilityMeasure (blockBestCouplingMeasure βstar ((βstar k)⁻¹)) :=
    blockBestCouplingMeasure_isProbabilityMeasure hβ hlam
  have hmom : TauCeti.HasFiniteMoment 2 ρ.toProbabilityMeasure.toMeasure := ρ.hasFiniteMoment
  have hmem : MemLp id 2 ρ.toProbabilityMeasure.toMeasure := hmom.memLp_id
  have hint : Integrable (fun z ↦ ‖z‖ ^ 2) ρ.toProbabilityMeasure.toMeasure :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hlint : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂ρ.toProbabilityMeasure.toMeasure =
      ∑' a : ℕ × Fin 3,
        ENNReal.ofReal (blockR1 βstar a ((βstar k)⁻¹) * ‖blockPtZ a a.1‖ ^ 2) := by
    rw [coe_blockBestCoupling hβ hlam, jointOfCoupling_def,
      lintegral_map (by fun_prop) (MeasurableEquiv.measurable _)]
    change ∫⁻ z, ENNReal.ofReal (‖WithLp.toLp 2 z‖ ^ 2) ∂
        (blockBestCouplingMeasure βstar ((βstar k)⁻¹)) = _
    rw [blockBestCouplingMeasure_def, lintegral_sum_measure]
    congr 1; ext a
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      ← blockPtZ_def a a.1, ← ENNReal.ofReal_mul (blockR1_pos hβ a hlam).le]
  have hle_enn : ENNReal.ofReal (((k : ℝ) + 1) / (10 * Real.sqrt 2)) ≤
      ENNReal.ofReal (∫ z, ‖z‖ ^ 2 ∂ρ.toProbabilityMeasure.toMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _), hlint]
    refine le_trans ?_ (le_tsum
      (fun a : ℕ × Fin 3 ↦ ENNReal.ofReal (blockR1 βstar a ((βstar k)⁻¹) * ‖blockPtZ a a.1‖ ^ 2))
      (k, 1))
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((k : ℝ) + 1) / (10 * Real.sqrt 2)
        ≤ blockR βstar k 1 ((βstar k)⁻¹) * blockH k ^ 2 := blockR_one_mul_H_sq_at_inv hβ k
      _ ≤ blockR1 βstar (k, 1) ((βstar k)⁻¹) * ‖blockPtZ (k, 1) k‖ ^ 2 := by
          rw [blockR1_def, norm_blockPtZ_sq, norm_blockPtX_one]
          have hsq : blockH k ^ 2 ≤ blockH k ^ 2 + ‖blockPtY k‖ ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hsq (blockR_pos hβ k 1 hlam).le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).1 hle_enn

/-- Strict positivity `V(\Lambda) > 0` for all `\Lambda > 0` on the block counterexample
family. -/
theorem blockParam_klResidual_pos {βstar : ℕ → ℝ} (hβ : BlockParam βstar)
    (huniq : AssumpUniqueMinimizer blockCost (blockMu βstar) blockNu)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < klResidual blockCost (blockMu βstar) blockNu huniq lam := by
  have hμ_prob := blockMu_isProbabilityMeasure hβ
  have hν_prob := blockNu_isProbabilityMeasure
  have hbest : bestResponse blockCost (blockMu βstar) blockNu huniq lam =
      blockBestCoupling hβ hlam := blockBestResponse_eq hβ huniq hlam
  have hlt_top : entropicEnergy blockCost (blockMu βstar) blockNu lam
      (bestResponse blockCost (blockMu βstar) blockNu huniq lam) < ⊤ := by
    rw [hbest, entropicEnergy_blockBestCoupling_eq hβ hlam]
    exact ENNReal.ofReal_lt_top
  rw [entropicEnergy_def, entropicEnergyProb_def, ← klResidualENN_eq_klResidualOf] at hlt_top
  have hmul_lt : ENNReal.ofReal lam *
      klResidualENN blockCost (blockMu βstar) blockNu huniq lam < ⊤ :=
    lt_of_le_of_lt le_add_self hlt_top
  have hkl_ne_top : klResidualENN blockCost (blockMu βstar) blockNu huniq lam ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hlam).ne'] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  by_contra hnot
  have hzero : klResidual blockCost (blockMu βstar) blockNu huniq lam = 0 :=
    le_antisymm (not_lt.1 hnot) (klResidual_nonneg _ _ _ _ lam)
  rw [klResidual_def, ENNReal.toReal_eq_zero_iff] at hzero
  have hkl0 : klResidualENN blockCost (blockMu βstar) blockNu huniq lam = 0 :=
    hzero.resolve_right hkl_ne_top
  rw [klResidualENN_eq_klResidualOf, klResidualOf_def, add_eq_zero, klDiv_eq_zero_iff] at hkl0
  have hfst_eq : (marginalFst (blockBestCoupling hβ hlam).toProbabilityMeasure).toMeasure =
      blockMu βstar := by
    simpa only [hbest] using hkl0.1
  have hatom : ∀ i : Fin 3, blockR1 βstar (0, i) lam = blockP βstar 0 i := fun i ↦ by
    have hsing : (marginalFst (blockBestCoupling hβ hlam).toProbabilityMeasure).toMeasure
          {blockPtX (0, i)} = blockMu βstar {blockPtX (0, i)} := by
      rw [hfst_eq]
    rw [blockBestCoupling_fst_eq hβ hlam, blockBestCouplingMeasure_fst_singleton,
      blockMu_singleton] at hsing
    exact (ENNReal.ofReal_eq_ofReal_iff (blockR1_pos hβ (0, i) hlam).le
      (blockP_pos hβ 0 i).le).1 hsing
  have h0 := hatom 0
  have h2 := hatom 2
  rw [blockR1_def, blockR_def, blockCostVal_self_zero] at h0
  rw [blockR1_def, blockR_def, blockCostVal_self_two] at h2
  have hc0 : (blockS βstar lam)⁻¹ * Real.sqrt (blockQ 0 / blockAK βstar 0 lam) = 1 := by
    have hp0 : blockP βstar 0 0 ≠ 0 := (blockP_pos hβ 0 0).ne'
    dsimp only at h0
    rw [neg_zero, zero_div, Real.exp_zero, mul_one] at h0
    exact mul_right_cancel₀ hp0 (by simpa only [one_mul] using h0)
  have hexp_eq : Real.exp (-blockM 0 / lam) = 1 := by
    have hp2 : blockP βstar 0 2 ≠ 0 := (blockP_pos hβ 0 2).ne'
    dsimp only at h2
    have h2' : blockP βstar 0 2 * Real.exp (-blockM 0 / lam) = blockP βstar 0 2 := by
      calc blockP βstar 0 2 * Real.exp (-blockM 0 / lam)
          = 1 * blockP βstar 0 2 * Real.exp (-blockM 0 / lam) := by ring
        _ = (blockS βstar lam)⁻¹ * Real.sqrt (blockQ 0 / blockAK βstar 0 lam) *
              blockP βstar 0 2 * Real.exp (-blockM 0 / lam) := by rw [hc0]
        _ = blockP βstar 0 2 := h2
    exact mul_left_cancel₀ hp2 (by simpa only [mul_one] using h2')
  have hlt : Real.exp (-blockM 0 / lam) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (by linarith [blockM_ge_four 0]) hlam)
  rw [hexp_eq, Real.exp_zero] at hlt
  exact lt_irrefl 1 hlt

end Papers.arxiv_2504_16890

end
