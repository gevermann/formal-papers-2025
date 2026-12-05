/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791 (2025-05-26), https://arxiv.org/abs/2505.19791. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import Papers.arxiv_2505_19791.PopulationGrowth

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Well-Posedness of the Microscopic Consensus Model

This module establishes the uniform $L^\infty$ a priori bound (`Lemma 1`), classical–mild solution
equivalence on `D_T`, and global existence/uniqueness of classical solutions (`Theorem 1`) for the
symmetric continuous-agent consensus model with population growth in `arXiv:2505.19791`.

## Main declarations

* `isClassicalConsensusSolution_iff_isMildConsensusSolution` (`Theorem 1`, strict `N`,
  `x₀ (N 0) = X 0 (N 0)`).
* `norm_le_of_isClassicalConsensusSolution*`, `norm_le_of_isMildConsensusSolution*` (`Lemma 1`).
* `eqOn_of_is{Mild,Classical}ConsensusSolution`,
  `existsUnique_isClassicalConsensusSolution{,_of_pos}`.
* `not_exists_isClassicalConsensusSolution_of_{plateau,init_ne_boundary}`,
  `witness_existsUnique_isClassicalConsensusSolution`.

## Source correspondence & errata

* Section 3: uniform bound, mild↔classical
  equivalence, global well-posedness.
* Remark 2 / Theorem 1 errata: plateau `N` intervals overdetermine `x t (N t) = X t (N t)`
  (`not_exists_isClassicalConsensusSolution_of_plateau`), and `t ∈ [0, T]` requires
  `x₀ (N 0) = X 0 (N 0)` (`not_exists_isClassicalConsensusSolution_of_init_ne_boundary`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2505_19791

section Helpers

variable {d : ℕ} {b : ℝ → ℝ → ℝ} {N ψ : ℝ → ℝ}

private lemma isLipschitzCommWeight_continuousOn {Lψ : ℝ}
    (hψ : IsLipschitzCommWeight ψ Lψ) : ContinuousOn ψ (Ici 0) := by
  rw [isLipschitzCommWeight_iff] at hψ; rw [Metric.continuousOn_iff]
  intro r hr ε hε; refine ⟨ε / (Lψ + 1), div_pos hε (by linarith [hψ.1]), fun r' hr' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |ψ r' - ψ r| ≤ Lψ * |r' - r| := hψ.2.2 r' hr' r hr
    _ ≤ Lψ * (ε / (Lψ + 1)) := mul_le_mul_of_nonneg_left hdist.le hψ.1
    _ < (Lψ + 1) * (ε / (Lψ + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith [hψ.1]))
    _ = ε := mul_div_cancel₀ ε (by linarith [hψ.1])

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b c with h2 | h2
  · simp [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (h1.trans h2))]; linarith
  · rw [min_eq_right h1, min_eq_left h2, abs_of_nonneg (sub_nonneg.2 h2),
      abs_of_nonneg (sub_nonneg.2 (h2.trans h1))]; linarith
  · simp [min_eq_right h1, min_eq_right h2]

private lemma abs_max_sub_max_le (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rcases le_total c a with h1 | h1 <;> rcases le_total c b with h2 | h2
  · simp [max_eq_left h1, max_eq_left h2]
  · rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg (sub_nonneg.2 h1),
      abs_of_nonneg (sub_nonneg.2 (h2.trans h1))]; linarith
  · rw [max_eq_right h1, max_eq_left h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (h1.trans h2))]; linarith
  · simp [max_eq_right h1, max_eq_right h2]

private def truncatedWeight (ψ : ℝ → ℝ) (B r : ℝ) : ℝ := ψ (min (max r 0) B)

private lemma isLipschitzCommWeight_truncatedWeight {Lψ B : ℝ}
    (hψ : IsLipschitzCommWeight ψ Lψ) (hB : 0 ≤ B) :
    IsLipschitzCommWeight (truncatedWeight ψ B) Lψ := by
  rw [isLipschitzCommWeight_iff] at hψ ⊢
  refine ⟨hψ.1, fun r _ ↦ hψ.2.1 _ (le_min (le_max_right _ _) hB), fun r₁ _ r₂ _ ↦ ?_⟩
  exact (hψ.2.2 _ (le_min (le_max_right _ _) hB) _ (le_min (le_max_right _ _) hB)).trans
    ((mul_le_mul_of_nonneg_left (abs_min_sub_min_le _ _ _) hψ.1).trans
      (mul_le_mul_of_nonneg_left (abs_max_sub_max_le _ _ _) hψ.1))

private lemma truncatedWeight_le {Lψ B : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ) (hB : 0 ≤ B)
    (r : ℝ) : truncatedWeight ψ B r ≤ ψ 0 + Lψ * B := by
  rw [isLipschitzCommWeight_iff] at hψ
  have h0 : 0 ≤ min (max r 0) B := le_min (le_max_right _ _) hB
  have h1 := hψ.2.2 _ h0 0 le_rfl; rw [sub_zero, abs_of_nonneg h0] at h1
  dsimp only [truncatedWeight]
  linarith [(le_abs_self _).trans h1, mul_le_mul_of_nonneg_left (min_le_right (max r 0) B) hψ.1]

private lemma integral_exp_mul_eq {c a b' : ℝ} (hc : c ≠ 0) :
    ∫ t' in a..b', Real.exp (c * t') = c⁻¹ * (Real.exp (c * b') - Real.exp (c * a)) := by
  have hd (u : ℝ) (_ : u ∈ uIcc a b') :
      HasDerivAt (fun r ↦ c⁻¹ * Real.exp (c * r)) (Real.exp (c * u)) u :=
    (((hasDerivAt_id u).const_mul c).exp).const_mul c⁻¹ |>.congr_deriv
      (by dsimp [id]; field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.intervalIntegrable]
  ring

private def agentStartTime (N : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ N 0 then 0 else populationGrowthInv N s

private def agentInit (N : ℝ → ℝ) (x₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if s ≤ N 0 then x₀ s else X (populationGrowthInv N s) s

private lemma consensusIntegralOp_eq_agentInit (N : ℝ → ℝ)
    (x₀ : ℝ → EuclideanSpace ℝ (Fin d)) (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    consensusIntegralOp ψ N x₀ X x t s =
      agentInit N x₀ X s + ∫ t' in agentStartTime N s..t, consensusKernelField ψ N x t' s := by
  by_cases hs : s ≤ N 0 <;> simp [agentInit, agentStartTime, hs, lt_of_not_ge]

private lemma agentStartTime_nonneg (N : ℝ → ℝ) (s : ℝ) : 0 ≤ agentStartTime N s := by
  dsimp only [agentStartTime]; split_ifs <;> [exact le_rfl; exact populationGrowthInv_nonneg N s]

private lemma agentStartTime_spec (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T s : ℝ} (hT : 0 ≤ T) (hsNT : s ≤ N T) :
    0 ≤ agentStartTime N s ∧ agentStartTime N s ≤ T ∧ s ≤ N (agentStartTime N s) := by
  refine ⟨agentStartTime_nonneg N s, ?_, ?_⟩ <;> dsimp only [agentStartTime] <;> split_ifs with hs
  · exact hT
  · exact (le_apply_iff_populationGrowthInv_le hN hstrict hT ⟨le_of_not_ge hs, hsNT⟩ hT).1 hsNT
  · exact hs
  · rw [apply_populationGrowthInv hN hstrict hT ⟨le_of_not_ge hs, hsNT⟩]

private lemma agentStartTime_le_of_mem (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T s t : ℝ} (hT : 0 ≤ T)
    (hp : (s, t) ∈ consensusDomain N T) : agentStartTime N s ≤ t := by
  rw [mem_consensusDomain_iff] at hp; dsimp only [agentStartTime]; split_ifs with hs
  · exact hp.1
  · exact (le_apply_iff_populationGrowthInv_le hN hstrict hT
      ⟨le_of_not_ge hs, hp.2.2.2.trans (hN.monotoneOn hp.1 hT hp.2.1)⟩ hp.1).1 hp.2.2.2

private lemma agentStartTime_pos_of_gt (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T s : ℝ} (hT : 0 ≤ T)
    (hs1 : N 0 < s) (hs2 : s ≤ N T) : 0 < agentStartTime N s := by
  dsimp only [agentStartTime]; rw [ite_eq_right (not_le_of_gt hs1)]
  refine lt_of_le_of_ne (populationGrowthInv_nonneg N s) fun heq ↦ ?_
  have hNs := apply_populationGrowthInv hN hstrict hT ⟨hs1.le, hs2⟩
  rw [← heq] at hNs; linarith

private lemma mem_consensusDomain_of_ge_start (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T s t : ℝ} (hT : 0 ≤ T)
    (hs0 : 0 ≤ s) (hsNT : s ≤ N T) (ht_lo : agentStartTime N s ≤ t) (ht_hi : t ≤ T) :
    (s, t) ∈ consensusDomain N T := by
  have ht0 := (agentStartTime_nonneg N s).trans ht_lo
  rw [mem_consensusDomain_iff]; refine ⟨ht0, ht_hi, hs0, ?_⟩
  dsimp only [agentStartTime] at ht_lo; split_ifs at ht_lo with hs
  · exact hs.trans (hN.le_self ht0)
  · exact (le_apply_iff_populationGrowthInv_le hN hstrict hT ⟨le_of_not_ge hs, hsNT⟩ ht0).2 ht_lo

private lemma isClosed_consensusDomain (hN : HasPopulationGrowth b N) (T : ℝ) :
    IsClosed (consensusDomain N T) := by
  let N₀ : ℝ → ℝ := fun t ↦ N (max t 0)
  have hN₀ : Continuous N₀ :=
    hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have heq : consensusDomain N T = {p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ T} ∩
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ N₀ p.2} := by
    ext ⟨s, t⟩; simp only [mem_consensusDomain_iff, mem_inter_iff, mem_ofPred_eq, N₀, and_assoc]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, by simpa [max_eq_left h1] using h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, by simpa [max_eq_left h1] using h4⟩⟩
  rw [heq]
  exact (((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_const)).inter
    (isClosed_le continuous_const continuous_fst)).inter
    (isClosed_le continuous_fst (hN₀.comp continuous_snd))

private def clampedKernelField (ψ N : ℝ → ℝ) (T : ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (N (max t 0))⁻¹ • ∫ s' in Ioc (0 : ℝ) (N T),
    if s' ≤ N (max t 0) then ψ (max ‖x t s' - x t s‖ 0) • (x t s' - x t s) else 0

private lemma clampedKernelField_eq (hN : HasPopulationGrowth b N) {T : ℝ}
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (s : ℝ) :
    clampedKernelField ψ N T x t s = consensusKernelField ψ N x t s := by
  dsimp only [clampedKernelField]; simp only [max_eq_left ht0]; rw [consensusKernelField_def]
  congr 1; rw [intervalIntegral.integral_of_le (hN.pos ht0).le]
  have hset : Ioc (0 : ℝ) (N T) ∩ Iic (N t) = Ioc (0 : ℝ) (N t) := by
    ext s'; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (hN.monotoneOn ht0 (ht0.trans htT) htT)⟩, h2⟩⟩
  have hind : (fun s' ↦ if s' ≤ N t then ψ (max ‖x t s' - x t s‖ 0) • (x t s' - x t s) else 0) =
      (Iic (N t)).indicator (fun s' ↦ ψ ‖x t s' - x t s‖ • (x t s' - x t s)) := by
    ext s'; simp only [Set.indicator, mem_Iic, max_eq_left (norm_nonneg _)]
  rw [hind, setIntegral_indicator measurableSet_Iic, hset]

private lemma measurable_clampedKernelField (hN : HasPopulationGrowth b N)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (T : ℝ)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx_meas : Measurable (Function.uncurry x)) :
    Measurable (Function.uncurry (clampedKernelField ψ N T x)) := by
  let N₀ : ℝ → ℝ := fun τ ↦ N (max τ 0); let ψ₀ : ℝ → ℝ := fun r ↦ ψ (max r 0)
  have hN₀ : Continuous N₀ :=
    hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0
  have hψ₀ : Continuous ψ₀ :=
    hψ_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  have hG : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      if q.2 ≤ N₀ q.1.1 then ψ₀ ‖x q.1.1 q.2 - x q.1.1 q.1.2‖ •
        (x q.1.1 q.2 - x q.1.1 q.1.2) else 0) :=
    ((hψ₀.measurable.comp ((hx_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).sub (hx_meas.comp measurable_fst)).norm).smul
      ((hx_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
      (hx_meas.comp measurable_fst))).ite (measurableSet_le measurable_snd
      (hN₀.measurable.comp (measurable_fst.comp measurable_fst))) measurable_const
  exact (hN₀.measurable.comp measurable_fst).inv.smul
    hG.stronglyMeasurable.integral_prod_right'.measurable

private lemma intervalIntegrable_kernelIntegrand (hN : HasPopulationGrowth b N)
    (hψ_cont : ContinuousOn ψ (Ici 0)) {Mt Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ_bd : ∀ r ∈ Icc 0 (2 * Mt), |ψ r| ≤ Cψ)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx_meas : Measurable (Function.uncurry x))
    {t s : ℝ} (ht0 : 0 ≤ t) (hx_t : ∀ s' ∈ Icc 0 (N t), ‖x t s'‖ ≤ Mt)
    (hs0 : 0 ≤ s) (hsNt : s ≤ N t) :
    IntervalIntegrable (fun s' ↦ ψ ‖x t s' - x t s‖ • (x t s' - x t s)) volume 0 (N t) := by
  let ψ₀ : ℝ → ℝ := fun r ↦ ψ (max r 0)
  have hψ₀ : Continuous ψ₀ :=
    hψ_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  have hxt : Measurable (x t) := hx_meas.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun s' ↦ ψ₀ ‖x t s' - x t s‖ • (x t s' - x t s)) :=
    (hψ₀.measurable.comp (hxt.sub measurable_const).norm).smul (hxt.sub measurable_const)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hN.pos ht0).le]
  refine (Integrable.mono' (integrableOn_const (C := Cψ * (2 * Mt)) (hs := measure_Ioc_lt_top.ne))
    hm.aestronglyMeasurable ?_).congr (ae_of_all _ fun s' ↦ by simp [ψ₀])
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s' hs'
  have hdiff : ‖x t s' - x t s‖ ≤ 2 * Mt := (norm_sub_le _ _).trans
    ((add_le_add (hx_t s' ⟨hs'.1.le, hs'.2⟩) (hx_t s ⟨hs0, hsNt⟩)).trans_eq (by ring))
  rw [norm_smul, Real.norm_eq_abs]; simp only [ψ₀, max_eq_left (norm_nonneg _)]
  exact mul_le_mul (hψ_bd _ ⟨norm_nonneg _, hdiff⟩) hdiff (norm_nonneg _) hCψ

private lemma norm_consensusKernelField_le (hN : HasPopulationGrowth b N)
    {Mt Cψ : ℝ} (hCψ : 0 ≤ Cψ) (hψ_bd : ∀ r ∈ Icc 0 (2 * Mt), |ψ r| ≤ Cψ)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    {t s : ℝ} (ht0 : 0 ≤ t) (hx_t : ∀ s' ∈ Icc 0 (N t), ‖x t s'‖ ≤ Mt)
    (hs0 : 0 ≤ s) (hsNt : s ≤ N t) :
    ‖consensusKernelField ψ N x t s‖ ≤ Cψ * (2 * Mt) := by
  have hNt := hN.pos ht0
  rw [consensusKernelField_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt.le)]
  have hint_norm : ‖∫ s' in (0 : ℝ)..N t, ψ ‖x t s' - x t s‖ • (x t s' - x t s)‖ ≤
      N t * (Cψ * (2 * Mt)) := by
    by_cases hint : IntervalIntegrable (fun s' ↦ ψ ‖x t s' - x t s‖ • (x t s' - x t s))
        volume 0 (N t)
    · have hm : ∫ s' in (0 : ℝ)..N t, ‖ψ ‖x t s' - x t s‖ • (x t s' - x t s)‖ ≤
          ∫ _ in (0 : ℝ)..N t, Cψ * (2 * Mt) :=
        intervalIntegral.integral_mono_on hNt.le hint.norm intervalIntegrable_const fun s' hs' ↦ by
          have hdiff : ‖x t s' - x t s‖ ≤ 2 * Mt := (norm_sub_le _ _).trans
            ((add_le_add (hx_t s' hs') (hx_t s ⟨hs0, hsNt⟩)).trans_eq (by ring))
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hψ_bd _ ⟨norm_nonneg _, hdiff⟩) hdiff (norm_nonneg _) hCψ
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      exact (intervalIntegral.norm_integral_le_integral_norm hNt.le).trans hm
    · rw [intervalIntegral.integral_undef hint, norm_zero]
      exact mul_nonneg hNt.le (mul_nonneg hCψ
        (by linarith [norm_nonneg (x t 0), hx_t 0 ⟨le_rfl, hNt.le⟩]))
  calc (N t)⁻¹ * ‖∫ s' in (0 : ℝ)..N t, _‖
      ≤ (N t)⁻¹ * (N t * (Cψ * (2 * Mt))) :=
        mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.2 hNt.le)
    _ = Cψ * (2 * Mt) := by rw [← mul_assoc, inv_mul_cancel₀ hNt.ne', one_mul]

private lemma intervalIntegrable_consensusKernelField (hN : HasPopulationGrowth b N)
    (hψ_cont : ContinuousOn ψ (Ici 0)) {T M : ℝ}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx_meas : Measurable (Function.uncurry x))
    (hx_bd : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M)
    {a b' s : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b') (hbT : b' ≤ T)
    (hs0 : 0 ≤ s) (hsNa : s ≤ N a) :
    IntervalIntegrable (fun t ↦ consensusKernelField ψ N x t s) volume a b' := by
  let M₀ := max M 0; let ψ₀ : ℝ → ℝ := fun r ↦ ψ (max r 0)
  have hψ₀ : Continuous ψ₀ :=
    hψ_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ₀.continuousOn (s := Icc 0 (2 * M₀)))
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg (ψ₀ 0)).trans (hCψ 0 ⟨le_rfl, by positivity⟩)
  have hψ_bd : ∀ r ∈ Icc 0 (2 * M₀), |ψ r| ≤ Cψ := fun r hr ↦ by
    simpa [ψ₀, max_eq_left hr.1, Real.norm_eq_abs] using hCψ r hr
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hm := (measurable_clampedKernelField hN hψ_cont T hx_meas).comp
    (measurable_id.prodMk (measurable_const (a := s)))
  refine (Integrable.mono'
    (integrableOn_const (C := Cψ * (2 * M₀)) (hs := measure_Ioc_lt_top.ne))
    hm.aestronglyMeasurable ?_).congr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := ha0.trans ht.1.le
    change ‖clampedKernelField ψ N T x t s‖ ≤ Cψ * (2 * M₀)
    rw [clampedKernelField_eq hN x ht0 (ht.2.trans hbT) s]
    exact norm_consensusKernelField_le hN hCψ0 hψ_bd ht0 (fun s' hs' ↦
      (hx_bd (s', t) (mem_consensusDomain_iff.2 ⟨ht0, ht.2.trans hbT, hs'.1, hs'.2⟩)).trans
        (le_max_left _ _)) hs0 (hsNa.trans (hN.monotoneOn ha0 ht0 ht.1.le))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact clampedKernelField_eq (ψ := ψ) hN x (ha0.trans ht.1.le) (ht.2.trans hbT) s

private lemma continuousOn_consensusKernelField (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) (hψ_cont : ContinuousOn ψ (Ici 0))
    {T M : ℝ} (hT : 0 ≤ T) {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_meas : Measurable (Function.uncurry x))
    (hx_bd : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M)
    (hx_cont : ∀ s' ∈ Icc 0 (N T), ContinuousOn (fun t ↦ x t s') (Icc (agentStartTime N s') T))
    {s : ℝ} (hs0 : 0 ≤ s) (hsNT : s ≤ N T) :
    ContinuousOn (fun t ↦ consensusKernelField ψ N x t s) (Icc (agentStartTime N s) T) := by
  let t₀ := agentStartTime N s; have ht₀0 := agentStartTime_nonneg N s
  let M₀ := max M 0; let ψ₀ : ℝ → ℝ := fun r ↦ ψ (max r 0)
  have hψ₀ : Continuous ψ₀ :=
    hψ_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ₀.continuousOn (s := Icc 0 (2 * M₀)))
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg (ψ₀ 0)).trans (hCψ 0 ⟨le_rfl, by positivity⟩)
  let F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun t s' ↦
    if s' ≤ N t then ψ₀ ‖x t s' - x t s‖ • (x t s' - x t s) else 0
  have hker_eq (t : ℝ) (ht : t ∈ Icc t₀ T) :
      consensusKernelField ψ N x t s = (N t)⁻¹ • ∫ s' in (0 : ℝ)..N T, F t s' := by
    have ht0 := ht₀0.trans ht.1; rw [consensusKernelField_def]; congr 1
    rw [intervalIntegral.integral_of_le (hN.pos ht0).le,
      intervalIntegral.integral_of_le (hN.pos hT).le]
    have hset : Ioc (0 : ℝ) (N T) ∩ Iic (N t) = Ioc (0 : ℝ) (N t) := by
      ext s'; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨h, h3⟩ ↦ ⟨h.1, h3⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (hN.monotoneOn ht0 hT ht.2)⟩, h2⟩⟩
    have hind : F t = (Iic (N t)).indicator (fun s' ↦ ψ ‖x t s' - x t s‖ • (x t s' - x t s)) := by
      ext s'; simp [F, Set.indicator, ψ₀]
    rw [hind, setIntegral_indicator measurableSet_Iic, hset]
  have hcont_int : ContinuousOn (fun t ↦ ∫ s' in (0 : ℝ)..N T, F t s') (Icc t₀ T) := by
    intro t₁ ht₁; have ht₁0 := ht₀0.trans ht₁.1
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (f := F t₁)
      (fun _ ↦ Cψ * (2 * M₀)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      have hxt : Measurable (x t) := hx_meas.comp (measurable_const.prodMk measurable_id)
      exact (((hψ₀.measurable.comp (hxt.sub measurable_const).norm).smul
        (hxt.sub measurable_const)).ite measurableSet_Iic measurable_const).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Icc t₀ T)
      refine Eventually.of_forall fun s' hs' ↦ ?_
      rw [uIoc_of_le (hN.pos hT).le] at hs'; dsimp only [F]; split_ifs with hs'Nt
      · have hp1 : (s', t) ∈ consensusDomain N T :=
          mem_consensusDomain_iff.2 ⟨ht₀0.trans ht.1, ht.2, hs'.1.le, hs'Nt⟩
        have hp2 := mem_consensusDomain_of_ge_start hN hstrict hT hs0 hsNT ht.1 ht.2
        have hdiff : ‖x t s' - x t s‖ ≤ 2 * M₀ := (norm_sub_le _ _).trans
          ((add_le_add ((hx_bd _ hp1).trans (le_max_left _ _))
            ((hx_bd _ hp2).trans (le_max_left _ _))).trans_eq (by ring))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCψ _ ⟨norm_nonneg _, hdiff⟩) hdiff
          (norm_nonneg _) hCψ0
      · rw [norm_zero]; positivity
    · rw [uIoc_of_le (hN.pos hT).le]
      filter_upwards [volume.ae_ne (N t₁)] with s' hs'_ne hs'
      have hN_cwa := (hN.continuousOn t₁ ht₁0).mono fun t (ht : t ∈ Icc t₀ T) ↦ ht₀0.trans ht.1
      rcases lt_or_gt_of_ne hs'_ne with hs'_lt | hs'_gt
      · have hev : ∀ᶠ t in 𝓝[Icc t₀ T] t₁, s' < N t := hN_cwa.eventually (lt_mem_nhds hs'_lt)
        have hxs'_cwa : ContinuousWithinAt (fun t ↦ x t s') (Icc t₀ T) t₁ := by
          by_cases hs'N0 : s' ≤ N 0
          · have hst0 : agentStartTime N s' = 0 := by simp [agentStartTime, hs'N0]
            exact ((hst0 ▸ hx_cont s' ⟨hs'.1.le, hs'.2⟩) t₁ ⟨ht₁0, ht₁.2⟩).mono
              fun t ht ↦ ⟨ht₀0.trans ht.1, ht.2⟩
          · have hinv_lt : agentStartTime N s' < t₁ := by
              have hst0 : agentStartTime N s' = populationGrowthInv N s' := by
                simp [agentStartTime, hs'N0]
              rw [hst0]; by_contra hcon; push Not at hcon
              have hs'_eq := apply_populationGrowthInv hN hstrict hT
                ⟨(lt_of_not_ge hs'N0).le, hs'.2⟩
              linarith [hN.monotoneOn ht₁0 (populationGrowthInv_nonneg N s') hcon]
            have hle_nhds : 𝓝[Icc t₀ T] t₁ ≤ 𝓝[Icc (agentStartTime N s') T] t₁ :=
              nhdsWithin_le_iff.2 <| mem_nhdsWithin.2
                ⟨Ioi (agentStartTime N s'), isOpen_Ioi, hinv_lt, fun _ hu ↦ ⟨hu.1.le, hu.2.2⟩⟩
            exact (hx_cont s' ⟨hs'.1.le, hs'.2⟩ t₁ ⟨hinv_lt.le, ht₁.2⟩).mono_left hle_nhds
        have hdiff := hxs'_cwa.sub (hx_cont s ⟨hs0, hsNT⟩ t₁ ht₁)
        have hbody := (hψ₀.continuousAt.comp_continuousWithinAt hdiff.norm).smul hdiff
        rw [show F t₁ s' = ψ₀ ‖x t₁ s' - x t₁ s‖ • (x t₁ s' - x t₁ s) by simp [F, hs'_lt.le]]
        exact hbody.tendsto.congr' (hev.mono fun t ht ↦ by simp [F, ht.le])
      · have hev : ∀ᶠ t in 𝓝[Icc t₀ T] t₁, N t < s' := hN_cwa.eventually (gt_mem_nhds hs'_gt)
        rw [show F t₁ s' = 0 by simp [F, not_le_of_gt hs'_gt]]
        exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ by simp [F, not_le_of_gt ht])
  have hinv_cont : ContinuousOn (fun t ↦ (N t)⁻¹) (Icc t₀ T) :=
    (hN.continuousOn.mono fun t (ht : t ∈ Icc t₀ T) ↦ ht₀0.trans ht.1).inv₀ fun t ht ↦
      (hN.pos (ht₀0.trans ht.1)).ne'
  exact (hinv_cont.fun_smul hcont_int).congr hker_eq

private lemma consensusKernelField_truncatedWeight_eq (hN : HasPopulationGrowth b N)
    {T M B : ℝ} (hMB : 2 * M ≤ B) {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_bd : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M)
    {t s : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hs0 : 0 ≤ s) (hsNt : s ≤ N t) :
    consensusKernelField (truncatedWeight ψ B) N x t s = consensusKernelField ψ N x t s := by
  simp only [consensusKernelField_def]
  refine congrArg ((N t)⁻¹ • ·) (intervalIntegral.integral_congr fun s' hs' ↦ ?_)
  rw [uIcc_of_le (hN.pos ht0).le] at hs'
  have hp1 : (s', t) ∈ consensusDomain N T := mem_consensusDomain_iff.2 ⟨ht0, htT, hs'.1, hs'.2⟩
  have hp2 : (s, t) ∈ consensusDomain N T := mem_consensusDomain_iff.2 ⟨ht0, htT, hs0, hsNt⟩
  have hdiff : ‖x t s' - x t s‖ ≤ B :=
    (norm_sub_le _ _).trans
      ((add_le_add (hx_bd (s', t) hp1) (hx_bd (s, t) hp2)).trans (by linarith))
  simp [truncatedWeight, min_eq_left hdiff]

private lemma consensusIntegralOp_truncatedWeight_eq (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T M B : ℝ} (hT : 0 ≤ T) (hMB : 2 * M ≤ B)
    {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx_bd : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M) :
    ∀ p ∈ consensusDomain N T,
      consensusIntegralOp (truncatedWeight ψ B) N x₀ X x p.2 p.1 =
        consensusIntegralOp ψ N x₀ X x p.2 p.1 := by
  rintro ⟨s, t⟩ hp; have hp' := hp; rw [mem_consensusDomain_iff] at hp'
  rw [consensusIntegralOp_eq_agentInit, consensusIntegralOp_eq_agentInit]; congr 1
  refine intervalIntegral.integral_congr fun t' ht' ↦ ?_
  rw [uIcc_of_le (agentStartTime_le_of_mem hN hstrict hT hp)] at ht'
  have hst' := mem_consensusDomain_of_ge_start hN hstrict hT hp'.2.2.1
    (hp'.2.2.2.trans (hN.monotoneOn hp'.1 hT hp'.2.1)) ht'.1 (ht'.2.trans hp'.2.1)
  rw [mem_consensusDomain_iff] at hst'
  exact consensusKernelField_truncatedWeight_eq hN hMB hx_bd hst'.1 hst'.2.1 hst'.2.2.1 hst'.2.2.2

end Helpers

section Equivalence

variable {d : ℕ} {b : ℝ → ℝ → ℝ} {N ψ : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma mild_to_classical_of_continuousOn (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) (hψ_cont : ContinuousOn ψ (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (hx₀_bdry : x₀ (N 0) = X 0 (N 0))
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsMildConsensusSolution ψ N x₀ X T x) :
    IsClassicalConsensusSolution ψ N x₀ X T x := by
  rw [isMildConsensusSolution_iff] at hx
  rcases hx with ⟨hx_meas, ⟨M, hx_bd⟩, hx_eq⟩
  have hxs_cont : ∀ s ∈ Icc 0 (N T),
      ContinuousOn (fun t ↦ x t s) (Icc (agentStartTime N s) T) := by
    intro s hs; obtain ⟨ht₀0, ht₀T, hsNt₀⟩ := agentStartTime_spec hN hstrict hT hs.2
    have hint := intervalIntegrable_consensusKernelField hN hψ_cont hx_meas hx_bd ht₀0 ht₀T
      le_rfl hs.1 hsNt₀
    have hc : ContinuousOn (fun t ↦ agentInit N x₀ X s +
        ∫ t' in agentStartTime N s..t, consensusKernelField ψ N x t' s)
        (Icc (agentStartTime N s) T) := continuousOn_const.add (by
      simpa only [uIcc_of_le ht₀T] using intervalIntegral.continuousOn_primitive_interval'
        (a := agentStartTime N s) hint (by simpa [uIcc_of_le ht₀T] using left_mem_Icc.2 ht₀T))
    refine hc.congr fun t ht ↦ ?_
    rw [hx_eq (s, t) (mem_consensusDomain_of_ge_start hN hstrict hT hs.1 hs.2 ht.1 ht.2),
      consensusIntegralOp_eq_agentInit]
  have hker_cont := fun s (hs : s ∈ Icc 0 (N T)) ↦
    continuousOn_consensusKernelField hN hstrict hψ_cont hT hx_meas hx_bd hxs_cont hs.1 hs.2
  rw [isClassicalConsensusSolution_def]
  refine ⟨hx_meas, ⟨M, hx_bd⟩, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [hx_eq (s, 0) (mem_consensusDomain_iff.2 ⟨le_rfl, hT, hs.1, hs.2⟩),
      consensusIntegralOp_of_le ψ N x₀ X x hs.2, intervalIntegral.integral_same, add_zero]
  · intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hx_eq (N 0, 0) (mem_consensusDomain_iff.2 ⟨le_rfl, hT, hN.zero_pos.le, le_rfl⟩),
        consensusIntegralOp_of_le ψ N x₀ X x le_rfl, intervalIntegral.integral_same, add_zero,
        hx₀_bdry]
    · rw [hx_eq (N t, t) (mem_consensusDomain_iff.2 ⟨ht.1, ht.2, (hN.pos ht.1).le, le_rfl⟩),
        consensusIntegralOp_of_gt ψ N x₀ X x (hstrict le_rfl ht.1 ht_pos),
        populationGrowthInv_apply_self hstrict ht.1, intervalIntegral.integral_same, add_zero]
  · rintro ⟨s, t⟩ hp; rw [mem_consensusDomain₁_iff] at hp
    have hs_mem : s ∈ Icc 0 (N T) := ⟨hp.1, hp.2.1.trans (hN.monotoneOn le_rfl hT hT)⟩
    have hc : ContinuousOn (fun t' ↦ consensusKernelField ψ N x t' s) (Icc 0 T) := by
      simpa [agentStartTime, hp.2.1] using hker_cont s hs_mem
    have hci : ContinuousOn (fun t' ↦ consensusKernelField ψ N x t' s) (uIcc 0 t) := by
      rw [uIcc_of_le hp.2.2.1]; exact hc.mono (Icc_subset_Icc_right hp.2.2.2)
    have hfact : Fact (t ∈ Icc 0 T) := ⟨⟨hp.2.2.1, hp.2.2.2⟩⟩
    refine ((intervalIntegral.integral_hasDerivWithinAt_right hci.intervalIntegrable
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hc.continuousWithinAt ⟨hp.2.2.1, hp.2.2.2⟩)).const_add (x₀ s)).congr_of_eventuallyEq_of_mem
      ?_ ⟨hp.2.2.1, hp.2.2.2⟩
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hmemτ := mem_consensusDomain_of_ge_start hN hstrict hT hp.1 hs_mem.2
      (by simpa [agentStartTime, hp.2.1] using hτ.1) hτ.2
    rw [hx_eq (s, τ) hmemτ, consensusIntegralOp_of_le ψ N x₀ X x hp.2.1]
  · rintro ⟨s, t⟩ hp; rw [mem_consensusDomain₂_iff] at hp
    have hs0 := hN.zero_pos.le.trans hp.1.le
    have hc : ContinuousOn (fun t' ↦ consensusKernelField ψ N x t' s)
        (Icc (populationGrowthInv N s) T) := by
      simpa [agentStartTime, not_le_of_gt hp.1] using hker_cont s ⟨hs0, hp.2.1⟩
    have hci : ContinuousOn (fun t' ↦ consensusKernelField ψ N x t' s)
        (uIcc (populationGrowthInv N s) t) := by
      rw [uIcc_of_le hp.2.2.1]; exact hc.mono (Icc_subset_Icc_right hp.2.2.2)
    have hfact : Fact (t ∈ Icc (populationGrowthInv N s) T) := ⟨⟨hp.2.2.1, hp.2.2.2⟩⟩
    refine ((intervalIntegral.integral_hasDerivWithinAt_right hci.intervalIntegrable
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hc.continuousWithinAt ⟨hp.2.2.1, hp.2.2.2⟩)).const_add
        (X (populationGrowthInv N s) s)).congr_of_eventuallyEq_of_mem ?_ ⟨hp.2.2.1, hp.2.2.2⟩
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hmemτ := mem_consensusDomain_of_ge_start hN hstrict hT hs0 hp.2.1
      (by simpa [agentStartTime, not_le_of_gt hp.1] using hτ.1) hτ.2
    rw [hx_eq (s, τ) hmemτ, consensusIntegralOp_of_gt ψ N x₀ X x hp.1]

private lemma classical_to_mild_of_continuousOn (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) (hψ_cont : ContinuousOn ψ (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) :
    IsMildConsensusSolution ψ N x₀ X T x := by
  rw [isClassicalConsensusSolution_def] at hx
  rcases hx with ⟨hx_meas, ⟨M, hx_bd⟩, hx_init, hx_bdry, hx_der1, hx_der2⟩
  have hxs_cont : ∀ s ∈ Icc 0 (N T),
      ContinuousOn (fun t ↦ x t s) (Icc (agentStartTime N s) T) := by
    intro s hs t ht; by_cases hsN0 : s ≤ N 0
    · have ht0 : t ∈ Icc 0 T := by simpa [agentStartTime, hsN0] using ht
      simpa [agentStartTime, hsN0] using (hx_der1 (s, t)
        (mem_consensusDomain₁_iff.2 ⟨hs.1, hsN0, ht0.1, ht0.2⟩)).continuousWithinAt
    · have ht0 : t ∈ Icc (populationGrowthInv N s) T := by simpa [agentStartTime, hsN0] using ht
      simpa [agentStartTime, hsN0] using (hx_der2 (s, t)
        (mem_consensusDomain₂_iff.2 ⟨lt_of_not_ge hsN0, hs.2, ht0.1, ht0.2⟩)).continuousWithinAt
  have hker_cont := fun s (hs : s ∈ Icc 0 (N T)) ↦
    continuousOn_consensusKernelField hN hstrict hψ_cont hT hx_meas hx_bd hxs_cont hs.1 hs.2
  rw [isMildConsensusSolution_iff]
  refine ⟨hx_meas, ⟨M, hx_bd⟩, fun ⟨s, t⟩ hp ↦ ?_⟩
  rw [consensusDomain_eq_union hN hstrict hT, mem_union] at hp
  rcases hp with hp1 | hp2
  · rw [mem_consensusDomain₁_iff] at hp1
    have hs_mem : s ∈ Icc 0 (N T) := ⟨hp1.1, hp1.2.1.trans (hN.monotoneOn le_rfl hT hT)⟩
    have hst0 : agentStartTime N s = 0 := by simp [agentStartTime, hp1.2.1]
    have hc_ker : ContinuousOn (fun τ ↦ consensusKernelField ψ N x τ s) (uIcc 0 t) := by
      rw [uIcc_of_le hp1.2.2.1]
      exact (hst0 ▸ hker_cont s hs_mem).mono (Icc_subset_Icc_right hp1.2.2.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp1.2.2.1
      ((hst0 ▸ hxs_cont s hs_mem).mono (Icc_subset_Icc_right hp1.2.2.2))
      (fun τ hτ ↦ (hx_der1 (s, τ) (mem_consensusDomain₁_iff.2
        ⟨hp1.1, hp1.2.1, hτ.1.le, hτ.2.le.trans hp1.2.2.2⟩)).hasDerivAt
        (Icc_mem_nhds hτ.1 (hτ.2.trans_le hp1.2.2.2))) hc_ker.intervalIntegrable
    rw [consensusIntegralOp_of_le ψ N x₀ X x hp1.2.1, hftc,
      hx_init s ⟨hp1.1, hp1.2.1⟩, add_sub_cancel]
  · rw [mem_consensusDomain₂_iff] at hp2
    let t₀ := populationGrowthInv N s; have hs0 := hN.zero_pos.le.trans hp2.1.le
    have hst0 : agentStartTime N s = t₀ := by simp [agentStartTime, not_le_of_gt hp2.1, t₀]
    have ht₀_pos : 0 < t₀ := by
      simpa [hst0] using agentStartTime_pos_of_gt hN hstrict hT hp2.1 hp2.2.1
    have hNt₀ := apply_populationGrowthInv hN hstrict hT ⟨hp2.1.le, hp2.2.1⟩
    have hxt₀ : x t₀ s = X t₀ s := by
      calc x t₀ s = x t₀ (N t₀) := by rw [hNt₀]
        _ = X t₀ (N t₀) := hx_bdry t₀ ⟨ht₀_pos.le, hp2.2.2.1.trans hp2.2.2.2⟩
        _ = X t₀ s := by rw [hNt₀]
    have hc_ker : ContinuousOn (fun τ ↦ consensusKernelField ψ N x τ s) (uIcc t₀ t) := by
      rw [uIcc_of_le hp2.2.2.1]
      exact (hst0 ▸ hker_cont s ⟨hs0, hp2.2.1⟩).mono (Icc_subset_Icc_right hp2.2.2.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp2.2.2.1
      ((hst0 ▸ hxs_cont s ⟨hs0, hp2.2.1⟩).mono (Icc_subset_Icc_right hp2.2.2.2))
      (fun τ hτ ↦ (hx_der2 (s, τ) (mem_consensusDomain₂_iff.2
        ⟨hp2.1, hp2.2.1, hτ.1.le, hτ.2.le.trans hp2.2.2.2⟩)).hasDerivAt
        (Icc_mem_nhds hτ.1 (hτ.2.trans_le hp2.2.2.2))) hc_ker.intervalIntegrable
    rw [consensusIntegralOp_of_gt ψ N x₀ X x hp2.1, hftc, hxt₀, add_sub_cancel]

/-- Equivalence between `IsClassicalConsensusSolution` and `IsMildConsensusSolution` on `D_T`
for a strictly increasing population profile `N`, continuous `ψ`, and compatible `t = 0` boundary
condition `x₀ (N 0) = X 0 (N 0)`. -/
theorem isClassicalConsensusSolution_iff_isMildConsensusSolution_of_continuousOn
    (hN : HasPopulationGrowth b N) (hstrict : StrictMonoOn N (Ici 0))
    (hψ_cont : ContinuousOn ψ (Ici 0)) {T : ℝ} (hT : 0 ≤ T)
    (hx₀_bdry : x₀ (N 0) = X 0 (N 0)) {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsClassicalConsensusSolution ψ N x₀ X T x ↔ IsMildConsensusSolution ψ N x₀ X T x :=
  ⟨classical_to_mild_of_continuousOn hN hstrict hψ_cont hT,
    mild_to_classical_of_continuousOn hN hstrict hψ_cont hT hx₀_bdry⟩

/-- Equivalence between `IsClassicalConsensusSolution` and `IsMildConsensusSolution` on `D_T`
for a strictly increasing population profile `N`, Lipschitz `ψ`, and compatible `t = 0` boundary
condition `x₀ (N 0) = X 0 (N 0)`. -/
theorem isClassicalConsensusSolution_iff_isMildConsensusSolution
    (hN : HasPopulationGrowth b N) (hstrict : StrictMonoOn N (Ici 0))
    {Lψ : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ) {T : ℝ} (hT : 0 ≤ T)
    (hx₀_bdry : x₀ (N 0) = X 0 (N 0)) {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsClassicalConsensusSolution ψ N x₀ X T x ↔ IsMildConsensusSolution ψ N x₀ X T x :=
  isClassicalConsensusSolution_iff_isMildConsensusSolution_of_continuousOn hN hstrict
    (isLipschitzCommWeight_continuousOn hψ) hT hx₀_bdry

/-- Equivalence between `IsClassicalConsensusSolution` and `IsMildConsensusSolution` on `D_T`
under positivity of the growth rate `b t (N t) > 0` and `x₀ (N 0) = X 0 (N 0)`. -/
theorem isClassicalConsensusSolution_iff_isMildConsensusSolution_of_pos
    (hN : HasPopulationGrowth b N) (hb_pos : ∀ t ≥ (0 : ℝ), 0 < b t (N t))
    {Lψ : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ) {T : ℝ} (hT : 0 ≤ T)
    (hx₀_bdry : x₀ (N 0) = X 0 (N 0)) {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsClassicalConsensusSolution ψ N x₀ X T x ↔ IsMildConsensusSolution ψ N x₀ X T x :=
  isClassicalConsensusSolution_iff_isMildConsensusSolution hN (hN.strictMonoOn_of_pos hb_pos)
    hψ hT hx₀_bdry

end Equivalence

section UniformBound

variable {d : ℕ} {b : ℝ → ℝ → ℝ} {N ψ : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma inner_consensusKernelField_le (hN : HasPopulationGrowth b N)
    {ψM T R K : ℝ} (hψM0 : 0 ≤ ψM) (hψ_nn : ∀ r ≥ (0 : ℝ), 0 ≤ ψ r)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ_le : ∀ τ ∈ Icc 0 T, ∀ s₁ ∈ Icc 0 (N τ), ∀ s₂ ∈ Icc 0 (N τ), ψ ‖x τ s₁ - x τ s₂‖ ≤ ψM)
    (hx_RK : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ R + K)
    {τ s : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hs0 : 0 ≤ s) (hsNτ : s ≤ N τ) :
    ⟪x τ s, consensusKernelField ψ N x τ s⟫ ≤ ψM * (R + K - ‖x τ s‖) * ‖x τ s‖ := by
  have hxτs := hx_RK (s, τ) (mem_consensusDomain_iff.2 ⟨hτ0, hτT, hs0, hsNτ⟩)
  have hNτ := hN.pos hτ0; rw [consensusKernelField_def, inner_smul_right]
  by_cases hint : IntervalIntegrable (fun s' ↦ ψ ‖x τ s' - x τ s‖ • (x τ s' - x τ s))
      volume 0 (N τ)
  · let L := innerSL ℝ (x τ s)
    have hcomm : ⟪x τ s, ∫ s' in (0 : ℝ)..N τ, ψ ‖x τ s' - x τ s‖ • (x τ s' - x τ s)⟫ =
        ∫ s' in (0 : ℝ)..N τ, ψ ‖x τ s' - x τ s‖ * ⟪x τ s, x τ s' - x τ s⟫ := by
      have hL := L.intervalIntegral_comp_comm hint; rw [innerSL_apply_apply] at hL; rw [← hL]
      exact intervalIntegral.integral_congr fun s' _ ↦ by rw [innerSL_apply_apply, inner_smul_right]
    have hint_real : IntervalIntegrable
        (fun s' ↦ ψ ‖x τ s' - x τ s‖ * ⟪x τ s, x τ s' - x τ s⟫) volume 0 (N τ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hNτ.le] at hint ⊢
      exact (L.integrable_comp hint).congr (ae_of_all _ fun s' ↦ by simp [L, innerSL_apply_apply])
    have hmono : ∫ s' in (0 : ℝ)..N τ, ψ ‖x τ s' - x τ s‖ * ⟪x τ s, x τ s' - x τ s⟫ ≤
        N τ * (ψM * (R + K - ‖x τ s‖) * ‖x τ s‖) := by
      have hm : ∫ s' in (0 : ℝ)..N τ, ψ ‖x τ s' - x τ s‖ * ⟪x τ s, x τ s' - x τ s⟫ ≤
          ∫ _ in (0 : ℝ)..N τ, ψM * (R + K - ‖x τ s‖) * ‖x τ s‖ :=
        intervalIntegral.integral_mono_on hNτ.le hint_real intervalIntegrable_const fun s' hs' ↦ by
          have hxs' := hx_RK (s', τ) (mem_consensusDomain_iff.2 ⟨hτ0, hτT, hs'.1, hs'.2⟩)
          have hdiff_in : ⟪x τ s, x τ s' - x τ s⟫ ≤ (R + K - ‖x τ s‖) * ‖x τ s‖ := by
            rw [inner_sub_right, real_inner_self_eq_norm_sq]
            linarith [real_inner_le_norm (x τ s) (x τ s'),
              mul_le_mul_of_nonneg_left hxs' (norm_nonneg (x τ s))]
          calc ψ ‖x τ s' - x τ s‖ * ⟪x τ s, x τ s' - x τ s⟫
              ≤ ψ ‖x τ s' - x τ s‖ * ((R + K - ‖x τ s‖) * ‖x τ s‖) :=
                mul_le_mul_of_nonneg_left hdiff_in (hψ_nn _ (norm_nonneg _))
            _ ≤ ψM * (R + K - ‖x τ s‖) * ‖x τ s‖ :=
                (mul_le_mul_of_nonneg_right (hψ_le τ ⟨hτ0, hτT⟩ s' hs' s ⟨hs0, hsNτ⟩)
                  (mul_nonneg (sub_nonneg.2 hxτs) (norm_nonneg (x τ s)))).trans_eq
                  (mul_assoc _ _ _).symm
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm; exact hm.trans_eq (by ring)
    rw [hcomm]; calc (N τ)⁻¹ * ∫ s' in (0 : ℝ)..N τ, _
        ≤ (N τ)⁻¹ * (N τ * (ψM * (R + K - ‖x τ s‖) * ‖x τ s‖)) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hNτ.le)
      _ = ψM * (R + K - ‖x τ s‖) * ‖x τ s‖ := by rw [← mul_assoc, inv_mul_cancel₀ hNτ.ne', one_mul]
  · rw [intervalIntegral.integral_undef hint, inner_zero_right, mul_zero]
    exact mul_nonneg (mul_nonneg hψM0 (sub_nonneg.2 hxτs)) (norm_nonneg _)

private lemma trajectory_exp_damping_le (hN : HasPopulationGrowth b N)
    {ψM T R K : ℝ} (hψM0 : 0 ≤ ψM) (hψ_nn : ∀ r ≥ (0 : ℝ), 0 ≤ ψ r)
    (hR0 : 0 ≤ R) (hK0 : 0 ≤ K) {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ_le : ∀ τ ∈ Icc 0 T, ∀ s₁ ∈ Icc 0 (N τ), ∀ s₂ ∈ Icc 0 (N τ), ψ ‖x τ s₁ - x τ s₂‖ ≤ ψM)
    (hx_RK : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ R + K)
    {s t t_init : ℝ} (hp : (s, t) ∈ consensusDomain N T)
    (ht_init0 : 0 ≤ t_init) (ht_init_le : t_init ≤ t) (hsN_init : s ≤ N t_init)
    (hinit_leR : ‖x t_init s‖ ≤ R)
    (hx_der : ∀ τ ∈ Icc t_init T,
      HasDerivWithinAt (fun u ↦ x u s) (consensusKernelField ψ N x τ s) (Icc t_init T) τ) :
    ‖x t s‖ - R ≤ (1 - Real.exp (-ψM * T)) * K := by
  have hp' := mem_consensusDomain_iff.1 hp
  by_cases hleR : ‖x t s‖ ≤ R
  · exact (sub_nonpos.2 hleR).trans (mul_nonneg
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [hp'.1, hp'.2.1]))) hK0)
  have hgtR : R < ‖x t s‖ := lt_of_not_ge hleR
  have hx_cont : ContinuousOn (fun τ ↦ x τ s) (Icc t_init t) := fun τ hτ ↦
    (hx_der τ ⟨hτ.1, hτ.2.trans hp'.2.1⟩).continuousWithinAt.mono (Icc_subset_Icc_right hp'.2.1)
  let A : Set ℝ := {τ : ℝ | τ ∈ Icc t_init t ∧ ‖x τ s‖ ≤ R}
  have hA_bdd : BddAbove A := ⟨t, fun _ hτ ↦ hτ.1.2⟩; let τ₀ := sSup A
  have hτ₀_mem : τ₀ ∈ A := (hx_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic).csSup_mem ⟨t_init, ⟨le_rfl, ht_init_le⟩, hinit_leR⟩ hA_bdd
  have hτ₀_lt : τ₀ < t := lt_of_le_of_ne hτ₀_mem.1.2 fun heq ↦ hgtR.not_ge (heq ▸ hτ₀_mem.2)
  have hτ_gt : ∀ τ ∈ Ioc τ₀ t, R < ‖x τ s‖ := fun τ hτ ↦ by
    by_contra hcon; push Not at hcon
    exact hτ.1.not_ge (le_csSup hA_bdd ⟨⟨hτ₀_mem.1.1.trans hτ.1.le, hτ.2⟩, hcon⟩)
  let g : ℝ → ℝ := fun τ ↦ Real.exp (ψM * τ) * (‖x τ s‖ - (R + K))
  let g' : ℝ → ℝ := fun τ ↦ Real.exp (ψM * τ) *
    (⟪x τ s, consensusKernelField ψ N x τ s⟫ / ‖x τ s‖ + ψM * (‖x τ s‖ - (R + K)))
  have hg_cont : ContinuousOn g (Icc τ₀ t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hx_cont.mono (Icc_subset_Icc_left hτ₀_mem.1.1)).norm.sub continuousOn_const)
  have hg_anti : AntitoneOn g (Icc τ₀ t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc τ₀ t) hg_cont ?_ ?_
    · intro τ hτ; rw [interior_Icc] at hτ
      have hnp : 0 < ‖x τ s‖ := hR0.trans_lt (hτ_gt τ ⟨hτ.1, hτ.2.le⟩)
      have hlt1 : t_init < τ := hτ₀_mem.1.1.trans_lt hτ.1
      have hda := (hx_der τ ⟨hlt1.le, hτ.2.le.trans hp'.2.1⟩).hasDerivAt
        (Icc_mem_nhds hlt1 (hτ.2.trans_le hp'.2.1))
      have hnd : HasDerivAt (fun u ↦ ‖x u s‖)
          (⟪x τ s, consensusKernelField ψ N x τ s⟫ / ‖x τ s‖) τ := by
        have hs := hda.norm_sq.sqrt (pow_ne_zero 2 hnp.ne')
        have hf : (fun u ↦ Real.sqrt (‖x u s‖ ^ 2)) = fun u ↦ ‖x u s‖ :=
          funext fun u ↦ Real.sqrt_sq (norm_nonneg _)
        rw [hf, Real.sqrt_sq hnp.le] at hs; exact hs.congr_deriv (by field_simp [hnp.ne'])
      have hed : HasDerivAt (fun u ↦ Real.exp (ψM * u)) (ψM * Real.exp (ψM * τ)) τ :=
        (((hasDerivAt_id τ).const_mul ψM).exp).congr_deriv (by dsimp [id]; ring)
      exact (hed.mul (hnd.sub_const (R + K))).hasDerivWithinAt.congr_deriv (by dsimp [g']; ring)
    · intro τ hτ; rw [interior_Icc] at hτ
      have hnp : 0 < ‖x τ s‖ := hR0.trans_lt (hτ_gt τ ⟨hτ.1, hτ.2.le⟩)
      have hτm : t_init ≤ τ := hτ₀_mem.1.1.trans hτ.1.le
      have hdl := (div_le_iff₀ hnp).2 (inner_consensusKernelField_le hN hψM0 hψ_nn hψ_le hx_RK
        (ht_init0.trans hτm) (hτ.2.le.trans hp'.2.1) hp'.2.2.1
        (hsN_init.trans (hN.monotoneOn ht_init0 (ht_init0.trans hτm) hτm)))
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hexp_mul : g t ≤ Real.exp (ψM * τ₀) * (-K) :=
    (hg_anti (left_mem_Icc.2 hτ₀_lt.le) (right_mem_Icc.2 hτ₀_lt.le) hτ₀_lt.le).trans
      (mul_le_mul_of_nonneg_left (show ‖x τ₀ s‖ - (R + K) ≤ -K by linarith [hτ₀_mem.2])
        (Real.exp_pos _).le)
  have hsub_le : ‖x t s‖ - (R + K) ≤ -Real.exp (-ψM * (t - τ₀)) * K := by
    have h1 := mul_le_mul_of_nonneg_left hexp_mul (Real.exp_pos (-(ψM * t))).le
    have h2 : Real.exp (-(ψM * t)) * g t = ‖x t s‖ - (R + K) := by
      dsimp only [g]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h3 : Real.exp (-(ψM * t)) * (Real.exp (ψM * τ₀) * (-K)) =
        -Real.exp (-ψM * (t - τ₀)) * K := by
      rw [← mul_assoc, ← Real.exp_add, show -(ψM * t) + ψM * τ₀ = -ψM * (t - τ₀) by ring]; ring
    linarith
  have hexp_ge : Real.exp (-ψM * T) ≤ Real.exp (-ψM * (t - τ₀)) :=
    Real.exp_le_exp.2 (by nlinarith [hp'.2.1, ht_init0.trans hτ₀_mem.1.1])
  calc ‖x t s‖ - R ≤ (1 - Real.exp (-ψM * (t - τ₀))) * K := by linarith
    _ ≤ (1 - Real.exp (-ψM * T)) * K := mul_le_mul_of_nonneg_right (by linarith) hK0

private lemma inv_props_of_lt (hN : HasPopulationGrowth b N) {t s : ℝ} (ht : 0 ≤ t)
    (hs0 : N 0 < s) (hst : s < N t) :
    0 < populationGrowthInv N s ∧ populationGrowthInv N s ≤ t ∧
      N (populationGrowthInv N s) = s := by
  let S : Set ℝ := {u : ℝ | 0 ≤ u ∧ s < N u}; have hS_ne : S.Nonempty := ⟨t, ht, hst⟩
  have ht₀_pos : 0 < populationGrowthInv N s := by
    obtain ⟨δ, hδ, hδN⟩ := Metric.continuousWithinAt_iff.1 (hN.continuousOn 0 le_rfl)
      (s - N 0) (sub_pos.2 hs0)
    refine hδ.trans_le (populationGrowthInv_def N s ▸ le_csInf hS_ne fun u hu ↦ by
      by_contra hlt; push Not at hlt
      have hd := hδN hu.1 (by simpa [Real.dist_eq, abs_of_nonneg hu.1] using hlt)
      rw [Real.dist_eq] at hd; linarith [(le_abs_self (N u - N 0)).trans_lt hd, hu.2])
  refine ⟨ht₀_pos, populationGrowthInv_le_of_lt N ht hst, le_antisymm ?_ ?_⟩
  · by_contra hlt; push Not at hlt
    rcases hN.populationGrowthInv_lt_of_lt ht₀_pos.le hlt with h | h <;>
      [exact h.ne rfl; exact ht₀_pos.ne' h]
  · by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hδN⟩ := Metric.continuousWithinAt_iff.1 (hN.continuousOn _ ht₀_pos.le)
      (s - N (populationGrowthInv N s)) (sub_pos.2 hgt)
    have hle : populationGrowthInv N s + δ / 2 ≤ populationGrowthInv N s := by
      nth_rw 2 [populationGrowthInv_def N s]
      refine le_csInf hS_ne fun u hu ↦ by
        by_contra hlt; push Not at hlt
        rcases le_or_gt u (populationGrowthInv N s) with hu_le | hu_gt
        · exact hu.2.not_ge ((hN.monotoneOn hu.1 ht₀_pos.le hu_le).trans hgt.le)
        · have hd := hδN hu.1 (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hu_gt)]; linarith)
          rw [Real.dist_eq] at hd; linarith [(le_abs_self _).trans_lt hd, hu.2]
    linarith

private lemma norm_le_of_isClassicalConsensusSolution_core (hN : HasPopulationGrowth b N)
    {ψM : ℝ} (hψM0 : 0 ≤ ψM) (hψ_nn : ∀ r ≥ (0 : ℝ), 0 ≤ ψ r)
    {R₀ : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB T : ℝ} (hX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖X t (N t)‖ ≤ XB) (hT : 0 ≤ T)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hψ_le : ∀ τ ∈ Icc 0 T, ∀ s₁ ∈ Icc 0 (N τ), ∀ s₂ ∈ Icc 0 (N τ), ψ ‖x τ s₁ - x τ s₂‖ ≤ ψM) :
    ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ max R₀ XB := by
  rw [isClassicalConsensusSolution_def] at hx
  rcases hx with ⟨_, ⟨M, hx_bd⟩, hx_init, hx_bdry, hx_der1, hx_der2⟩
  let R := max R₀ XB
  have hR0 : 0 ≤ R :=
    (norm_nonneg (x₀ 0)).trans ((hx₀_bd 0 ⟨le_rfl, hN.zero_pos.le⟩).trans (le_max_left _ _))
  let S : Set ℝ := (fun p : ℝ × ℝ ↦ max (‖x p.2 p.1‖ - R) 0) '' consensusDomain N T
  have h00 : (0, 0) ∈ consensusDomain N T := by simp [hT, hN.zero_pos.le]
  have hS_bdd : BddAbove S := ⟨max (M - R) 0, by
    rintro _ ⟨p, hp, rfl⟩; exact max_le_max (sub_le_sub_right (hx_bd p hp) R) le_rfl⟩
  let K := sSup S; have hK0 : 0 ≤ K := (le_max_right _ _).trans (le_csSup hS_bdd ⟨(0, 0), h00, rfl⟩)
  have hx_RK : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ R + K := fun p hp ↦ by
    linarith [le_max_left (‖x p.2 p.1‖ - R) 0, le_csSup hS_bdd ⟨p, hp, rfl⟩]
  let c := 1 - Real.exp (-ψM * T)
  have hc0 : 0 ≤ c := by linarith [Real.exp_le_one_iff.2 (by nlinarith : -ψM * T ≤ 0)]
  have hK_le : K ≤ c * K := by
    refine csSup_le ⟨_, (0, 0), h00, rfl⟩ ?_; rintro _ ⟨⟨s, t⟩, hp, rfl⟩
    refine max_le ?_ (mul_nonneg hc0 hK0); have hp' := mem_consensusDomain_iff.1 hp
    by_cases hleR : ‖x t s‖ ≤ R
    · exact (sub_nonpos.2 hleR).trans (mul_nonneg hc0 hK0)
    push Not at hleR; have hsNT := hp'.2.2.2.trans (hN.monotoneOn hp'.1 hT hp'.2.1)
    by_cases hsN0 : s ≤ N 0
    · exact trajectory_exp_damping_le hN hψM0 hψ_nn hR0 hK0 hψ_le hx_RK hp le_rfl hp'.1 hsN0
        ((hx_init s ⟨hp'.2.2.1, hsN0⟩).symm ▸ (hx₀_bd s ⟨hp'.2.2.1, hsN0⟩).trans
          (le_max_left _ _))
        fun τ hτ ↦ hx_der1 (s, τ) (mem_consensusDomain₁_iff.2 ⟨hp'.2.2.1, hsN0, hτ.1, hτ.2⟩)
    · push Not at hsN0
      have ht_pos : 0 < t := lt_of_le_of_ne hp'.1 fun h0 ↦ hsN0.not_ge (h0 ▸ hp'.2.2.2)
      have hs_lt : s < N t := lt_of_le_of_ne hp'.2.2.2 fun heq ↦ hleR.not_ge <| by
        rw [heq, hx_bdry t ⟨ht_pos.le, hp'.2.1⟩]
        exact (hX_bd t ⟨ht_pos.le, hp'.2.1⟩).trans (le_max_right R₀ XB)
      obtain ⟨ht₀_pos, ht₀_le, hNt₀⟩ := inv_props_of_lt hN hp'.1 hsN0 hs_lt
      have hinit : ‖x (populationGrowthInv N s) s‖ ≤ R := by
        have h1 := (hX_bd _ ⟨ht₀_pos.le, ht₀_le.trans hp'.2.1⟩).trans (le_max_right R₀ XB)
        rwa [← hx_bdry _ ⟨ht₀_pos.le, ht₀_le.trans hp'.2.1⟩, hNt₀] at h1
      exact trajectory_exp_damping_le hN hψM0 hψ_nn hR0 hK0 hψ_le hx_RK hp ht₀_pos.le ht₀_le
        (le_of_eq hNt₀.symm) hinit fun τ hτ ↦
          hx_der2 (s, τ) (mem_consensusDomain₂_iff.2 ⟨hsN0, hsNT, hτ.1, hτ.2⟩)
  have hK_eq : K = 0 := le_antisymm (nonpos_of_mul_nonpos_right (by linarith)
    (by linarith [Real.exp_pos (-ψM * T)])) hK0
  intro p hp; have hle := (le_csSup hS_bdd ⟨p, hp, rfl⟩).trans_eq hK_eq
  linarith [le_max_left (‖x p.2 p.1‖ - R) 0]

/-- **Lemma 1** for bounded nonnegative communication weights `ψ`:
any classical solution on `D_T` satisfies the uniform bound `‖x t s‖ ≤ max R₀ XB`. -/
theorem norm_le_of_isClassicalConsensusSolution_of_bdd (hN : HasPopulationGrowth b N)
    {ψM : ℝ} (hψ_nn : ∀ r ≥ (0 : ℝ), 0 ≤ ψ r) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    {R₀ : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB T : ℝ} (hX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖X t (N t)‖ ≤ XB) (hT : 0 ≤ T)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalConsensusSolution ψ N x₀ X T x) :
    ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ max R₀ XB :=
  norm_le_of_isClassicalConsensusSolution_core hN ((hψ_nn 0 le_rfl).trans (hψ_bd 0 le_rfl))
    hψ_nn hx₀_bd hX_bd hT hx fun _ _ _ _ _ _ ↦ hψ_bd _ (norm_nonneg _)

/-- **Lemma 1** for Lipschitz communication weights `ψ`:
any classical solution on `D_T` satisfies `‖x t s‖ ≤ max R₀ XB`. -/
theorem norm_le_of_isClassicalConsensusSolution (hN : HasPopulationGrowth b N)
    {Lψ : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ)
    {R₀ : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB T : ℝ} (hX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖X t (N t)‖ ≤ XB) (hT : 0 ≤ T)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalConsensusSolution ψ N x₀ X T x) :
    ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ max R₀ XB := by
  have hx' := hx; rw [isClassicalConsensusSolution_def] at hx'
  rcases hx' with ⟨_, ⟨M, hx_bd⟩, _⟩
  let M₀ := max M 0; let ψM := ψ 0 + Lψ * (2 * M₀)
  have hψM0 : 0 ≤ ψM :=
    add_nonneg (hψ.nonneg 0 le_rfl) (mul_nonneg hψ.lipConst_nonneg (by positivity))
  refine norm_le_of_isClassicalConsensusSolution_core hN hψM0 hψ.nonneg hx₀_bd hX_bd hT hx
    fun τ hτ s₁ hs₁ s₂ hs₂ ↦ ?_
  have hr : ‖x τ s₁ - x τ s₂‖ ≤ 2 * M₀ := ((norm_sub_le _ _).trans (add_le_add
    ((hx_bd (s₁, τ) (mem_consensusDomain_iff.2 ⟨hτ.1, hτ.2, hs₁.1, hs₁.2⟩)).trans
      (le_max_left M 0))
    ((hx_bd (s₂, τ) (mem_consensusDomain_iff.2 ⟨hτ.1, hτ.2, hs₂.1, hs₂.2⟩)).trans
      (le_max_left M 0)))).trans_eq (two_mul M₀).symm
  have h1 := hψ.lip ‖x τ s₁ - x τ s₂‖ (norm_nonneg _) 0 le_rfl
  rw [sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
  linarith [(le_abs_self _).trans h1, mul_le_mul_of_nonneg_left hr hψ.lipConst_nonneg]

private lemma isMildConsensusSolution_bdry_fix (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsMildConsensusSolution ψ N x₀ X T x) :
    IsMildConsensusSolution ψ N x₀ (fun t n ↦ if t = 0 then x₀ (N 0) else X t n) T x := by
  rw [isMildConsensusSolution_iff] at hx ⊢
  refine ⟨hx.1, hx.2.1, fun ⟨s, t⟩ hp ↦ ?_⟩; rw [hx.2.2 (s, t) hp]
  by_cases hsN0 : s ≤ N 0
  · simp [consensusIntegralOp_of_le, hsN0]
  · have hp' := mem_consensusDomain_iff.1 hp
    have ht₀ := agentStartTime_pos_of_gt hN hstrict hT (lt_of_not_ge hsN0)
      (hp'.2.2.2.trans (hN.monotoneOn hp'.1 hT hp'.2.1))
    have ht₀' : populationGrowthInv N s ≠ 0 := by simpa [agentStartTime, hsN0] using ht₀.ne'
    simp only [consensusIntegralOp_of_gt _ _ _ _ _ (lt_of_not_ge hsN0), ite_eq_right ht₀']

private lemma bdry_fix_bound {R₀ XB T : ℝ} (hN : HasPopulationGrowth b N)
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖X t (N t)‖ ≤ XB) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖(if t = 0 then x₀ (N 0) else X t (N t))‖ ≤ max R₀ XB := fun t ht ↦ by
  split_ifs; exacts [(hx₀_bd _ ⟨hN.zero_pos.le, le_rfl⟩).trans (le_max_left _ _),
    (hX_bd t ht).trans (le_max_right _ _)]

/-- **Lemma 1** for mild solutions with continuous bounded nonnegative
communication weights `ψ`: any mild solution on `D_T` satisfies `‖x t s‖ ≤ max R₀ XB`. -/
theorem norm_le_of_isMildConsensusSolution_of_bdd (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) (hψ_cont : ContinuousOn ψ (Ici 0)) {ψM : ℝ}
    (hψ_nn : ∀ r ≥ (0 : ℝ), 0 ≤ ψ r) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    {R₀ : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB T : ℝ} (hX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖X t (N t)‖ ≤ XB) (hT : 0 ≤ T)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsMildConsensusSolution ψ N x₀ X T x) :
    ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ max R₀ XB := by
  have hcl : IsClassicalConsensusSolution ψ N x₀
      (fun t n ↦ if t = 0 then x₀ (N 0) else X t n) T x :=
    (isClassicalConsensusSolution_iff_isMildConsensusSolution_of_continuousOn hN hstrict hψ_cont hT
      (X := fun t n ↦ if t = 0 then x₀ (N 0) else X t n) (by simp)).2
      (isMildConsensusSolution_bdry_fix hN hstrict hT hx)
  have hbd := norm_le_of_isClassicalConsensusSolution_of_bdd hN hψ_nn hψ_bd hx₀_bd
    (X := fun t n ↦ if t = 0 then x₀ (N 0) else X t n) (bdry_fix_bound hN hx₀_bd hX_bd) hT hcl
  exact fun p hp ↦ (hbd p hp).trans_eq (max_eq_right (le_max_left R₀ XB))

/-- **Lemma 1** for mild solutions with Lipschitz communication weights
`ψ`: any mild solution on `D_T` satisfies `‖x t s‖ ≤ max R₀ XB`. -/
theorem norm_le_of_isMildConsensusSolution (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {Lψ : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ)
    {R₀ : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB T : ℝ} (hX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖X t (N t)‖ ≤ XB) (hT : 0 ≤ T)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsMildConsensusSolution ψ N x₀ X T x) :
    ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ max R₀ XB := by
  have hcl : IsClassicalConsensusSolution ψ N x₀
      (fun t n ↦ if t = 0 then x₀ (N 0) else X t n) T x :=
    (isClassicalConsensusSolution_iff_isMildConsensusSolution hN hstrict hψ hT
      (X := fun t n ↦ if t = 0 then x₀ (N 0) else X t n) (by simp)).2
      (isMildConsensusSolution_bdry_fix hN hstrict hT hx)
  have hbd := norm_le_of_isClassicalConsensusSolution hN hψ hx₀_bd
    (X := fun t n ↦ if t = 0 then x₀ (N 0) else X t n) (bdry_fix_bound hN hx₀_bd hX_bd) hT hcl
  exact fun p hp ↦ (hbd p hp).trans_eq (max_eq_right (le_max_left R₀ XB))

end UniformBound

section WellPosedness

variable {d : ℕ} {b : ℝ → ℝ → ℝ} {N ψ : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private def bieleckiDist (N : ℝ → ℝ) (T β : ℝ) (x y : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ Real.exp (-β * p.2) * ‖x p.2 p.1 - y p.2 p.1‖) '' consensusDomain N T)

private lemma bieleckiDist_nonneg {T β : ℝ} {x y : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} :
    0 ≤ bieleckiDist N T β x y := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)

private lemma bieleckiDist_bddAbove {T β M₁ M₂ : ℝ} (hβ : 0 ≤ β)
    {x y : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx_bd : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M₁)
    (hy_bd : ∀ p ∈ consensusDomain N T, ‖y p.2 p.1‖ ≤ M₂) :
    BddAbove ((fun p : ℝ × ℝ ↦
      Real.exp (-β * p.2) * ‖x p.2 p.1 - y p.2 p.1‖) '' consensusDomain N T) := by
  refine ⟨max (M₁ + M₂) 0, ?_⟩; rintro _ ⟨p, hp, rfl⟩
  have hp' := mem_consensusDomain_iff.1 hp
  exact (mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith [hp'.1])) ((norm_sub_le _ _).trans
    (add_le_add (hx_bd p hp) (hy_bd p hp))) (norm_nonneg _) zero_le_one).trans
    (by rw [one_mul]; exact le_max_left _ _)

private lemma norm_sub_le_bieleckiDist {T β M₁ M₂ : ℝ} (hβ : 0 ≤ β)
    {x y : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx_bd : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M₁)
    (hy_bd : ∀ p ∈ consensusDomain N T, ‖y p.2 p.1‖ ≤ M₂) {p : ℝ × ℝ}
    (hp : p ∈ consensusDomain N T) :
    ‖x p.2 p.1 - y p.2 p.1‖ ≤ bieleckiDist N T β x y * Real.exp (β * p.2) := by
  have hle := le_csSup (bieleckiDist_bddAbove hβ hx_bd hy_bd) ⟨p, hp, rfl⟩
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos (β * p.2)).le).trans_eq' (by
    rw [mul_right_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul])

private def picardStep (ψ N : ℝ → ℝ) (x₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let t₀ : ℝ → ℝ := fun u ↦
    if u ≤ N 0 then 0 else (Icc (N 0) (N T)).indicator (populationGrowthInv N) u
  if 0 ≤ t ∧ t ≤ T ∧ 0 ≤ s ∧ s ≤ N t then
    (if s ≤ N 0 then x₀ s else X (t₀ s) s) +
      ∫ t' in Icc (0 : ℝ) T, if t₀ s ≤ t' ∧ t' ≤ t then clampedKernelField ψ N T x t' s else 0
  else 0

private lemma picardStep_eq_consensusIntegralOp (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {t s : ℝ} (hp : (s, t) ∈ consensusDomain N T) :
    picardStep ψ N x₀ X T x t s = consensusIntegralOp ψ N x₀ X x t s := by
  have hp' : 0 ≤ t ∧ t ≤ T ∧ 0 ≤ s ∧ s ≤ N t := mem_consensusDomain_iff.1 hp
  dsimp only [picardStep]; rw [ite_eq_left hp']
  have hsNT := hp'.2.2.2.trans (hN.monotoneOn hp'.1 hT hp'.2.1)
  have ht₀_eq : (if s ≤ N 0 then (0 : ℝ) else
      (Icc (N 0) (N T)).indicator (populationGrowthInv N) s) = agentStartTime N s := by
    dsimp only [agentStartTime]; split_ifs with hsN0
    · rfl
    · exact Set.indicator_of_mem (mem_Icc.2 ⟨le_of_not_ge hsN0, hsNT⟩) _
  have ht₀_le := agentStartTime_le_of_mem hN hstrict hT hp
  have ht₀_nn := agentStartTime_nonneg N s
  have hint_eq : ∫ t' in Icc (0 : ℝ) T,
        (if agentStartTime N s ≤ t' ∧ t' ≤ t then clampedKernelField ψ N T x t' s else 0) =
      ∫ t' in (agentStartTime N s)..t, consensusKernelField ψ N x t' s := by
    have hset : Icc (0 : ℝ) T ∩ Icc (agentStartTime N s) t = Icc (agentStartTime N s) t :=
      inter_eq_right.2 (Icc_subset_Icc ht₀_nn hp'.2.1)
    rw [show (fun t' ↦ if agentStartTime N s ≤ t' ∧ t' ≤ t then
        clampedKernelField ψ N T x t' s else 0) = (Icc (agentStartTime N s) t).indicator
        (fun t' ↦ clampedKernelField ψ N T x t' s) from funext fun t' ↦ by
          simp [Set.indicator, mem_Icc],
      setIntegral_indicator measurableSet_Icc, hset, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht₀_le]
    exact intervalIntegral.integral_congr fun t' ht' ↦ by
      rw [uIcc_of_le ht₀_le] at ht'
      exact clampedKernelField_eq hN x (ht₀_nn.trans ht'.1) (ht'.2.trans hp'.2.1) s
  simp only [ht₀_eq]; rw [hint_eq, consensusIntegralOp_eq_agentInit]
  by_cases hsN0 : s ≤ N 0 <;> simp [agentInit, agentStartTime, hsN0]

private lemma picardStep_of_not_mem {T : ℝ} {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    {t s : ℝ} (hp : (s, t) ∉ consensusDomain N T) : picardStep ψ N x₀ X T x t s = 0 := by
  dsimp only [picardStep]; exact ite_eq_right fun h ↦ hp (mem_consensusDomain_iff.2 h)

private lemma measurable_picardStep (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) (hψ_cont : ContinuousOn ψ (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (hx₀_meas : Measurable x₀) (hX_meas : Measurable (Function.uncurry X))
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx_meas : Measurable (Function.uncurry x)) :
    Measurable (Function.uncurry (picardStep ψ N x₀ X T x)) := by
  let t₀ : ℝ → ℝ := fun u ↦
    if u ≤ N 0 then 0 else (Icc (N 0) (N T)).indicator (populationGrowthInv N) u
  have ht₀_meas : Measurable t₀ :=
    measurable_const.ite measurableSet_Iic (measurableOn_populationGrowthInv hN hstrict hT)
  have hinit_meas : Measurable (fun p : ℝ × ℝ ↦ if p.2 ≤ N 0 then x₀ p.2 else X (t₀ p.2) p.2) :=
    (hx₀_meas.comp measurable_snd).ite (measurableSet_le measurable_snd measurable_const)
      (hX_meas.comp ((ht₀_meas.comp measurable_snd).prodMk measurable_snd))
  have hK_meas := measurable_clampedKernelField hN hψ_cont T hx_meas
  let H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin d) := fun ⟨p, t'⟩ ↦
    if t₀ p.2 ≤ t' ∧ t' ≤ p.1 then clampedKernelField ψ N T x t' p.2 else 0
  have hH_meas : Measurable H := by
    have hc1 : MeasurableSet {q : (ℝ × ℝ) × ℝ | t₀ q.1.2 ≤ q.2} :=
      measurableSet_le (ht₀_meas.comp (measurable_snd.comp measurable_fst)) measurable_snd
    have hc2 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ≤ q.1.1} :=
      measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
    exact (hK_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).ite
      (hc1.inter hc2) measurable_const
  have hdom_meas : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ T ∧ 0 ≤ p.2 ∧ p.2 ≤ N p.1} :=
    ((isClosed_consensusDomain hN T).measurableSet.preimage measurable_swap).congr (by
      ext ⟨t, s⟩; simp [mem_consensusDomain_iff])
  exact (hinit_meas.add hH_meas.stronglyMeasurable.integral_prod_right'.measurable).ite hdom_meas
    measurable_const

private lemma picardStep_mem_invariant (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) (hψ_cont : ContinuousOn ψ (Ici 0))
    {T ψM R₀ XB M₀ : ℝ} (hψ_nn : ∀ r ≥ (0 : ℝ), 0 ≤ ψ r) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖X t (N t)‖ ≤ XB)
    (hT : 0 ≤ T) (hM₀ : max R₀ XB ≤ M₀) (hM₀_pos : 0 ≤ M₀)
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx_meas : Measurable (Function.uncurry x))
    (hx_inv : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M₀ * Real.exp ((2 * ψM + 1) * p.2)) :
    ∀ p ∈ consensusDomain N T,
      ‖picardStep ψ N x₀ X T x p.2 p.1‖ ≤ M₀ * Real.exp ((2 * ψM + 1) * p.2) := by
  let C := 2 * ψM + 1; have hψM0 := (hψ_nn 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have hx_bdT : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M₀ * Real.exp (C * T) := fun p hp ↦ by
    have hp' := hp; rw [mem_consensusDomain_iff] at hp'
    exact (hx_inv p hp).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hp'.2.1 hC_pos.le)) hM₀_pos)
  rintro ⟨s, t⟩ hp; rw [picardStep_eq_consensusIntegralOp hN hstrict hT hp]
  have hp' := hp; rw [mem_consensusDomain_iff] at hp'
  have hsNT := hp'.2.2.2.trans (hN.monotoneOn hp'.1 hT hp'.2.1)
  obtain ⟨ht₀0, _, hsNt₀⟩ := agentStartTime_spec hN hstrict hT hsNT
  have ht₀_le := agentStartTime_le_of_mem hN hstrict hT hp
  have hint_ker := intervalIntegrable_consensusKernelField hN hψ_cont hx_meas hx_bdT ht₀0 ht₀_le
    hp'.2.1 hp'.2.2.1 hsNt₀
  have hinit_le : ‖agentInit N x₀ X s‖ ≤ M₀ := by
    dsimp only [agentInit]; split_ifs with hsN0
    · exact (hx₀_bd s ⟨hp'.2.2.1, hsN0⟩).trans ((le_max_left _ _).trans hM₀)
    · have ht₀_mem : populationGrowthInv N s ∈ Icc 0 T := ⟨populationGrowthInv_nonneg N s,
        by simpa [agentStartTime, hsN0] using ht₀_le.trans hp'.2.1⟩
      have hNs := apply_populationGrowthInv hN hstrict hT ⟨(lt_of_not_ge hsN0).le, hsNT⟩
      rw [show X (populationGrowthInv N s) s = X (populationGrowthInv N s)
        (N (populationGrowthInv N s)) by rw [hNs]]
      exact (hX_bd (populationGrowthInv N s) ht₀_mem).trans ((le_max_right _ _).trans hM₀)
  have hker_bound : ∀ t' ∈ Icc (agentStartTime N s) t,
      ‖consensusKernelField ψ N x t' s‖ ≤ ψM * (2 * (M₀ * Real.exp (C * t'))) := fun t' ht' ↦
    norm_consensusKernelField_le hN hψM0
      (fun r hr ↦ by rw [abs_of_nonneg (hψ_nn r hr.1)]; exact hψ_bd r hr.1) (ht₀0.trans ht'.1)
      (fun s' hs' ↦ hx_inv (s', t') (mem_consensusDomain_iff.2
        ⟨ht₀0.trans ht'.1, ht'.2.trans hp'.2.1, hs'.1, hs'.2⟩))
      hp'.2.2.1 (hsNt₀.trans (hN.monotoneOn ht₀0 (ht₀0.trans ht'.1) ht'.1))
  have hint_norm : ‖∫ t' in agentStartTime N s..t, consensusKernelField ψ N x t' s‖ ≤
      M₀ * (Real.exp (C * t) - 1) := by
    have hc_maj : ContinuousOn (fun t' ↦ 2 * ψM * M₀ * Real.exp (C * t'))
        (uIcc (agentStartTime N s) t) := (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    calc ‖∫ t' in agentStartTime N s..t, consensusKernelField ψ N x t' s‖
        ≤ ∫ t' in agentStartTime N s..t, ‖consensusKernelField ψ N x t' s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht₀_le
      _ ≤ ∫ t' in agentStartTime N s..t, 2 * ψM * M₀ * Real.exp (C * t') :=
          intervalIntegral.integral_mono_on ht₀_le hint_ker.norm hc_maj.intervalIntegrable
            fun t' ht' ↦ (hker_bound t' ht').trans_eq (by ring)
      _ = (2 * ψM * C⁻¹) * M₀ * (Real.exp (C * t) - Real.exp (C * agentStartTime N s)) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_mul_eq hC_pos.ne']; ring
      _ ≤ 1 * M₀ * (Real.exp (C * t) - Real.exp (C * agentStartTime N s)) := by
          have hfrac : 2 * ψM * C⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hC_pos]; dsimp only [C]; linarith
          nlinarith [mul_nonneg hM₀_pos (sub_nonneg.2
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht₀_le hC_pos.le)))]
      _ ≤ M₀ * (Real.exp (C * t) - 1) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left
            (by linarith [Real.one_le_exp (mul_nonneg hC_pos.le ht₀0)]) hM₀_pos
  rw [consensusIntegralOp_eq_agentInit]
  exact (norm_add_le _ _).trans ((add_le_add hinit_le hint_norm).trans_eq (by ring))

private lemma consensusKernelField_sub_norm_le (hN : HasPopulationGrowth b N)
    {Lψ ψM T β Mx My : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hβ : 0 ≤ β) (hMy : 0 ≤ My)
    {x y : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx_meas : Measurable (Function.uncurry x)) (hy_meas : Measurable (Function.uncurry y))
    (hx_bd : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ Mx)
    (hy_bd : ∀ p ∈ consensusDomain N T, ‖y p.2 p.1‖ ≤ My)
    {t' s : ℝ} (ht'0 : 0 ≤ t') (ht'T : t' ≤ T) (hs0 : 0 ≤ s) (hsNt' : s ≤ N t') :
    ‖consensusKernelField ψ N x t' s - consensusKernelField ψ N y t' s‖ ≤
      2 * (ψM + 2 * Lψ * My) * bieleckiDist N T β x y * Real.exp (β * t') := by
  have hψ_cont := isLipschitzCommWeight_continuousOn hψ; rw [isLipschitzCommWeight_iff] at hψ
  have hψM0 := (hψ.2.1 0 le_rfl).trans (hψ_bd 0 le_rfl); have hNt'_pos := hN.pos ht'0
  have hst' : (s, t') ∈ consensusDomain N T := mem_consensusDomain_iff.2 ⟨ht'0, ht'T, hs0, hsNt'⟩
  have hdx_s := norm_sub_le_bieleckiDist hβ hx_bd hy_bd hst'
  have hψ_abs : ∀ r, 0 ≤ r → |ψ r| ≤ ψM := fun r hr ↦ by
    rw [abs_of_nonneg (hψ.2.1 r hr)]; exact hψ_bd r hr
  have hFx := intervalIntegrable_kernelIntegrand hN hψ_cont (Mt := max Mx 0) hψM0
    (fun r hr ↦ hψ_abs r hr.1) hx_meas ht'0
    (fun s' hs' ↦ (hx_bd (s', t') (mem_consensusDomain_iff.2 ⟨ht'0, ht'T, hs'.1, hs'.2⟩)).trans
      (le_max_left _ _)) hs0 hsNt'
  have hFy := intervalIntegrable_kernelIntegrand hN hψ_cont (Mt := My) hψM0
    (fun r hr ↦ hψ_abs r hr.1) hy_meas ht'0
    (fun s' hs' ↦ hy_bd (s', t') (mem_consensusDomain_iff.2 ⟨ht'0, ht'T, hs'.1, hs'.2⟩))
    hs0 hsNt'
  rw [consensusKernelField_def, consensusKernelField_def, ← smul_sub,
    ← intervalIntegral.integral_sub hFx hFy, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hNt'_pos.le)]
  have hint_s' : ‖∫ s' in (0 : ℝ)..N t', (ψ ‖x t' s' - x t' s‖ • (x t' s' - x t' s) -
        ψ ‖y t' s' - y t' s‖ • (y t' s' - y t' s))‖ ≤
      ∫ _ in (0 : ℝ)..N t',
        2 * (ψM + 2 * Lψ * My) * bieleckiDist N T β x y * Real.exp (β * t') := by
    refine (intervalIntegral.norm_integral_le_integral_norm hNt'_pos.le).trans
      (intervalIntegral.integral_mono_on hNt'_pos.le (hFx.sub hFy).norm
        intervalIntegrable_const fun s' hs' ↦ ?_)
    have hs't' : (s', t') ∈ consensusDomain N T :=
      mem_consensusDomain_iff.2 ⟨ht'0, ht'T, hs'.1, hs'.2⟩
    have hdx_s' := norm_sub_le_bieleckiDist hβ hx_bd hy_bd hs't'
    let u := x t' s' - x t' s; let v := y t' s' - y t' s
    have huv_split : ψ ‖u‖ • u - ψ ‖v‖ • v = ψ ‖u‖ • (u - v) + (ψ ‖u‖ - ψ ‖v‖) • v := by module
    have huv_norm : ‖u - v‖ ≤ 2 * bieleckiDist N T β x y * Real.exp (β * t') := by
      rw [show u - v = (x t' s' - y t' s') - (x t' s - y t' s) by dsimp only [u, v]; module]
      exact (norm_sub_le _ _).trans (by linarith)
    have hv_norm : ‖v‖ ≤ 2 * My :=
      (norm_sub_le _ _).trans ((add_le_add (hy_bd (s', t') hs't') (hy_bd (s, t') hst')).trans_eq
        (by ring))
    have hψ_diff := (hψ.2.2 _ (norm_nonneg u) _ (norm_nonneg v)).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) hψ.1)
    have ht1 : ‖ψ ‖u‖ • (u - v)‖ ≤ ψM * ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hψ.2.1 _ (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hψ_bd _ (norm_nonneg _)) (norm_nonneg _)
    have ht2 : ‖(ψ ‖u‖ - ψ ‖v‖) • v‖ ≤ (Lψ * ‖u - v‖) * (2 * My) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hψ_diff hv_norm (norm_nonneg _) (mul_nonneg hψ.1 (norm_nonneg _))
    rw [huv_split]
    have hsum : ‖ψ ‖u‖ • (u - v)‖ + ‖(ψ ‖u‖ - ψ ‖v‖) • v‖ ≤ (ψM + 2 * Lψ * My) * ‖u - v‖ := by
      linarith
    have hm := mul_le_mul_of_nonneg_left huv_norm (by linarith [mul_nonneg hψ.1 hMy] :
      0 ≤ ψM + 2 * Lψ * My)
    exact (norm_add_le _ _).trans (hsum.trans (hm.trans_eq (by ring)))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_s'
  exact ((mul_le_mul_of_nonneg_left hint_s' (inv_nonneg.2 hNt'_pos.le)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ hNt'_pos.ne', one_mul]))

private lemma bieleckiDist_picardStep_le (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T Lψ ψM My Mx : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hT : 0 ≤ T) (hMy : 0 ≤ My)
    {x y : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hx_meas : Measurable (Function.uncurry x))
    (hy_meas : Measurable (Function.uncurry y))
    (hx_bd : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ Mx)
    (hy_bd : ∀ p ∈ consensusDomain N T, ‖y p.2 p.1‖ ≤ My) :
    let β : ℝ := 4 * (ψM + 2 * Lψ * My) + 1
    bieleckiDist N T β (picardStep ψ N x₀ X T x) (picardStep ψ N x₀ X T y) ≤
      (1 / 2 : ℝ) * bieleckiDist N T β x y := by
  intro β; have hψ_cont := isLipschitzCommWeight_continuousOn hψ
  have hψM0 := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hβ_pos : 0 < β := by dsimp [β]; have := hψ.lipConst_nonneg; positivity
  refine csSup_le ⟨_, (0, 0), mem_consensusDomain_iff.2 ⟨le_rfl, hT, le_rfl, hN.zero_pos.le⟩,
    rfl⟩ ?_; rintro _ ⟨⟨s, t⟩, hp, rfl⟩; dsimp only
  rw [picardStep_eq_consensusIntegralOp hN hstrict hT hp,
    picardStep_eq_consensusIntegralOp hN hstrict hT hp]
  have hp' := mem_consensusDomain_iff.1 hp
  have hsNT := hp'.2.2.2.trans (hN.monotoneOn hp'.1 hT hp'.2.1)
  obtain ⟨ht₀0, _, hsNt₀⟩ := agentStartTime_spec hN hstrict hT hsNT
  have ht₀_le := agentStartTime_le_of_mem hN hstrict hT hp
  have hint_x := intervalIntegrable_consensusKernelField hN hψ_cont hx_meas hx_bd ht₀0 ht₀_le
    hp'.2.1 hp'.2.2.1 hsNt₀
  have hint_y := intervalIntegrable_consensusKernelField hN hψ_cont hy_meas hy_bd ht₀0 ht₀_le
    hp'.2.1 hp'.2.2.1 hsNt₀
  have hc_maj : ContinuousOn (fun t' ↦ 2 * (ψM + 2 * Lψ * My) * bieleckiDist N T β x y *
      Real.exp (β * t')) (uIcc (agentStartTime N s) t) := (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hnorm_diff : ‖consensusIntegralOp ψ N x₀ X x t s - consensusIntegralOp ψ N x₀ X y t s‖ ≤
      (1 / 2 : ℝ) * bieleckiDist N T β x y * Real.exp (β * t) := by
    rw [consensusIntegralOp_eq_agentInit, consensusIntegralOp_eq_agentInit,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint_x hint_y]
    have hfrac : 2 * (ψM + 2 * Lψ * My) * β⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hβ_pos zero_lt_two]; dsimp only [β]; linarith
    have hdist0 : 0 ≤ bieleckiDist N T β x y := bieleckiDist_nonneg
    have hdiff_nn : 0 ≤ Real.exp (β * t) - Real.exp (β * agentStartTime N s) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht₀_le hβ_pos.le))
    calc ‖∫ t' in agentStartTime N s..t, _‖
        ≤ ∫ t' in agentStartTime N s..t,
            ‖consensusKernelField ψ N x t' s - consensusKernelField ψ N y t' s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht₀_le
      _ ≤ ∫ t' in agentStartTime N s..t, 2 * (ψM + 2 * Lψ * My) * bieleckiDist N T β x y *
            Real.exp (β * t') := intervalIntegral.integral_mono_on ht₀_le (hint_x.sub hint_y).norm
          hc_maj.intervalIntegrable fun t' ht' ↦ consensusKernelField_sub_norm_le hN hψ hψ_bd
            hβ_pos.le hMy hx_meas hy_meas hx_bd hy_bd (ht₀0.trans ht'.1) (ht'.2.trans hp'.2.1)
            hp'.2.2.1 (hsNt₀.trans (hN.monotoneOn ht₀0 (ht₀0.trans ht'.1) ht'.1))
      _ = (2 * (ψM + 2 * Lψ * My) * β⁻¹) * bieleckiDist N T β x y *
            (Real.exp (β * t) - Real.exp (β * agentStartTime N s)) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_mul_eq hβ_pos.ne']; ring
      _ ≤ (1 / 2 : ℝ) * bieleckiDist N T β x y * Real.exp (β * t) := by
          gcongr; linarith [Real.exp_pos (β * agentStartTime N s)]
  exact (mul_le_mul_of_nonneg_left hnorm_diff (Real.exp_pos _).le).trans_eq (by
    rw [← mul_assoc, mul_comm (Real.exp (-β * t)), mul_assoc, ← Real.exp_add]; simp)

/-- Uniqueness of mild solutions on `D_T` for a strictly increasing population profile `N`
and Lipschitz communication weight `ψ`. -/
theorem eqOn_of_isMildConsensusSolution (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {Lψ : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ)
    {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsMildConsensusSolution ψ N x₀ X T x) (hy : IsMildConsensusSolution ψ N x₀ X T y) :
    ∀ p ∈ consensusDomain N T, x p.2 p.1 = y p.2 p.1 := by
  rw [isMildConsensusSolution_iff] at hx hy
  rcases hx with ⟨hx_meas, ⟨Mx, hx_bd⟩, hx_eq⟩; rcases hy with ⟨hy_meas, ⟨My, hy_bd⟩, hy_eq⟩
  let M := max (max Mx My) 0; have hM0 : 0 ≤ M := le_max_right _ _
  have hx_bdM : ∀ p ∈ consensusDomain N T, ‖x p.2 p.1‖ ≤ M :=
    fun p hp ↦ (hx_bd p hp).trans ((le_max_left Mx My).trans (le_max_left _ _))
  have hy_bdM : ∀ p ∈ consensusDomain N T, ‖y p.2 p.1‖ ≤ M :=
    fun p hp ↦ (hy_bd p hp).trans ((le_max_right Mx My).trans (le_max_left _ _))
  let ψ_tr := truncatedWeight ψ (2 * M)
  have hψ_tr := isLipschitzCommWeight_truncatedWeight hψ (by positivity : 0 ≤ 2 * M)
  let ψM := ψ 0 + Lψ * (2 * M); let β := 4 * (ψM + 2 * Lψ * M) + 1
  have hψ_bd : ∀ r ≥ (0 : ℝ), ψ_tr r ≤ ψM := fun r _ ↦ truncatedWeight_le hψ (by positivity) r
  have hβ0 : 0 ≤ β := by
    have hψM0 : 0 ≤ ψM :=
      (hψ.nonneg 0 le_rfl).trans (by linarith [mul_nonneg hψ.lipConst_nonneg hM0])
    dsimp only [β]; linarith [mul_nonneg hψ.lipConst_nonneg hM0]
  have hpic (z : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
      (hz_bd : ∀ p ∈ consensusDomain N T, ‖z p.2 p.1‖ ≤ M)
      (hz_eq : ∀ p ∈ consensusDomain N T, z p.2 p.1 = consensusIntegralOp ψ N x₀ X z p.2 p.1)
      : ∀ p ∈ consensusDomain N T, picardStep ψ_tr N x₀ X T z p.2 p.1 = z p.2 p.1 :=
    fun ⟨s, t⟩ hp ↦ by
      rw [picardStep_eq_consensusIntegralOp hN hstrict hT hp,
        consensusIntegralOp_truncatedWeight_eq hN hstrict hT le_rfl hz_bd (s, t) hp, ← hz_eq _ hp]
  have hdist_eq : bieleckiDist N T β (picardStep ψ_tr N x₀ X T x)
      (picardStep ψ_tr N x₀ X T y) = bieleckiDist N T β x y := by
    dsimp only [bieleckiDist]; congr 1; ext r; simp only [mem_image]
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by rw [hpic x hx_bdM hx_eq p hp,
        hpic y hy_bdM hy_eq p hp]⟩,
      by rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by rw [hpic x hx_bdM hx_eq p hp,
        hpic y hy_bdM hy_eq p hp]⟩⟩
  have hcontr := bieleckiDist_picardStep_le hN hstrict hψ_tr hψ_bd hT hM0 hx_meas hy_meas
    hx_bdM hy_bdM (x₀ := x₀) (X := X)
  dsimp only at hcontr; rw [hdist_eq] at hcontr
  have hdist0 : bieleckiDist N T β x y = 0 := le_antisymm (by linarith) bieleckiDist_nonneg
  intro p hp; have hle := norm_sub_le_bieleckiDist hβ0 hx_bdM hy_bdM hp
  rw [hdist0, zero_mul] at hle; exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

/-- Uniqueness of classical solutions on `D_T` for a strictly increasing population profile `N`
and Lipschitz communication weight `ψ`. -/
theorem eqOn_of_isClassicalConsensusSolution (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {Lψ : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ)
    {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    (hy : IsClassicalConsensusSolution ψ N x₀ X T y) :
    ∀ p ∈ consensusDomain N T, x p.2 p.1 = y p.2 p.1 :=
  eqOn_of_isMildConsensusSolution hN hstrict hψ hT
    (classical_to_mild_of_continuousOn hN hstrict (isLipschitzCommWeight_continuousOn hψ) hT hx)
    (classical_to_mild_of_continuousOn hN hstrict (isLipschitzCommWeight_continuousOn hψ) hT hy)

private lemma exists_isMildConsensusSolution_of_bdd (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {T Lψ ψM R₀ XB : ℝ}
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hx₀_meas : Measurable x₀) (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_meas : Measurable (Function.uncurry X))
    (hX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖X t (N t)‖ ≤ XB) (hT : 0 ≤ T) :
    ∃ x : ℝ → ℝ → EuclideanSpace ℝ (Fin d), IsMildConsensusSolution ψ N x₀ X T x := by
  have hψ_cont := isLipschitzCommWeight_continuousOn hψ; have hψ_nn := hψ.nonneg
  have hψM0 := (hψ_nn 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hR0 : 0 ≤ max R₀ XB :=
    (norm_nonneg (x₀ 0)).trans ((hx₀_bd 0 ⟨le_rfl, hN.zero_pos.le⟩).trans (le_max_left _ _))
  let M₀ := max (max R₀ XB) 1; have hM₀_le : max R₀ XB ≤ M₀ := le_max_left _ 1
  have hM₀_pos : 0 ≤ M₀ := hR0.trans hM₀_le; let C := 2 * ψM + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith
  let M_T := M₀ * Real.exp (C * T); have hMT0 : 0 ≤ M_T := mul_nonneg hM₀_pos (Real.exp_pos _).le
  let β := 4 * (ψM + 2 * Lψ * M_T) + 1
  have hβ0 : 0 ≤ β := by have := hψ.lipConst_nonneg; dsimp [β]; positivity
  let Φ := picardStep ψ N x₀ X T
  let xseq : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin d) := Nat.rec (fun _ _ ↦ 0) (fun _ prev ↦ Φ prev)
  have hxseq_prop : ∀ n : ℕ, Measurable (Function.uncurry (xseq n)) ∧
      (∀ p ∈ consensusDomain N T, ‖xseq n p.2 p.1‖ ≤ M₀ * Real.exp (C * p.2)) ∧
      (∀ t s : ℝ, (s, t) ∉ consensusDomain N T → xseq n t s = 0) := fun n ↦ by
    induction n with
    | zero => exact ⟨measurable_const, fun _ _ ↦ by
        simpa [xseq] using mul_nonneg hM₀_pos (Real.exp_pos _).le, fun _ _ _ ↦ rfl⟩
    | succ n ih => exact ⟨measurable_picardStep hN hstrict hψ_cont hT hx₀_meas hX_meas ih.1,
        picardStep_mem_invariant hN hstrict hψ_cont hψ_nn hψ_bd hx₀_bd hX_bd hT hM₀_le hM₀_pos
          ih.1 ih.2.1, fun _ _ hnot ↦ picardStep_of_not_mem hnot⟩
  have hxseq_bdT (n : ℕ) : ∀ p ∈ consensusDomain N T, ‖xseq n p.2 p.1‖ ≤ M_T := fun p hp ↦
    ((hxseq_prop n).2.1 p hp).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (mem_consensusDomain_iff.1 hp).2.1 hC_pos.le)) hM₀_pos)
  let D₀ := bieleckiDist N T β (xseq 0) (xseq 1)
  have hdist_iter (n : ℕ) : bieleckiDist N T β (xseq n) (xseq (n + 1)) ≤ (1 / 2 : ℝ) ^ n * D₀ := by
    induction n with
    | zero => simp [D₀]
    | succ n ih =>
      have hstep := bieleckiDist_picardStep_le hN hstrict hψ hψ_bd hT hMT0 (hxseq_prop n).1
        (hxseq_prop (n + 1)).1 (hxseq_bdT n) (hxseq_bdT (n + 1)) (Mx := M_T) (My := M_T)
        (x₀ := x₀) (X := X)
      dsimp only at hstep
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by
        rw [pow_succ']; ring))
  let C_geom := 2 * D₀ * Real.exp (β * T)
  have hdist_pt (t s : ℝ) (n : ℕ) :
      dist (xseq n t s) (xseq (n + 1) t s) ≤ C_geom / 2 / 2 ^ n := by
    have : 0 ≤ D₀ := bieleckiDist_nonneg
    by_cases hp : (s, t) ∈ consensusDomain N T
    · have hp' := mem_consensusDomain_iff.1 hp; rw [dist_eq_norm]
      exact ((norm_sub_le_bieleckiDist hβ0 (hxseq_bdT n) (hxseq_bdT (n + 1)) hp).trans
        (mul_le_mul (hdist_iter n) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hp'.2.1
          hβ0)) (Real.exp_pos _).le (by positivity))).trans_eq (by
        dsimp [C_geom]; rw [one_div, inv_pow]; ring)
    · rw [(hxseq_prop n).2.2 t s hp, (hxseq_prop (n + 1)).2.2 t s hp, dist_self]; positivity
  let x_lim : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun t s ↦ limUnder atTop (fun n ↦ xseq n t s)
  have htend (t s : ℝ) : Tendsto (fun n ↦ xseq n t s) atTop (𝓝 (x_lim t s)) :=
    (cauchySeq_of_le_geometric_two (hdist_pt t s)).tendsto_limUnder
  have hlim_meas : Measurable (Function.uncurry x_lim) := measurable_of_tendsto_metrizable
    (fun n ↦ (hxseq_prop n).1) (tendsto_pi_nhds.2 fun p ↦ htend p.1 p.2)
  have hlim_inv : ∀ p ∈ consensusDomain N T, ‖x_lim p.2 p.1‖ ≤ M₀ * Real.exp (C * p.2) :=
    fun p hp ↦ le_of_tendsto (htend p.2 p.1).norm (Eventually.of_forall fun n ↦
      (hxseq_prop n).2.1 p hp)
  have hlim_bd : ∀ p ∈ consensusDomain N T, ‖x_lim p.2 p.1‖ ≤ M_T := fun p hp ↦
    le_of_tendsto (htend p.2 p.1).norm (Eventually.of_forall fun n ↦ hxseq_bdT n p hp)
  have hdist_lim (n : ℕ) : bieleckiDist N T β (xseq n) x_lim ≤ C_geom / 2 ^ n := by
    refine csSup_le ⟨_, (0, 0), mem_consensusDomain_iff.2 ⟨le_rfl, hT, le_rfl, hN.zero_pos.le⟩,
      rfl⟩ ?_; rintro _ ⟨p, hp, rfl⟩; have hp' := mem_consensusDomain_iff.1 hp
    have hpt := dist_le_of_le_geometric_two_of_tendsto (hdist_pt p.2 p.1) (htend p.2 p.1) n
    rw [dist_eq_norm] at hpt
    exact (mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith [hp'.1])) hpt (norm_nonneg _)
      zero_le_one).trans (by rw [one_mul])
  refine ⟨x_lim,
    (isMildConsensusSolution_iff _ _ _ _ _ _).2 ⟨hlim_meas, ⟨M_T, hlim_bd⟩, fun p hp ↦ ?_⟩⟩
  have hp' := mem_consensusDomain_iff.1 hp
  have hstep_tend : Tendsto (fun n ↦ xseq (n + 1) p.2 p.1) atTop (𝓝 (Φ x_lim p.2 p.1)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (C_geom / 2 ^ n) * Real.exp (β * T))
        atTop (𝓝 0) := by
      simpa [one_div, inv_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).const_mul ((1 / 2 : ℝ) * C_geom * Real.exp (β * T))
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hpow ε hε
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hcontr := bieleckiDist_picardStep_le hN hstrict hψ hψ_bd hT hMT0 (hxseq_prop n).1
      hlim_meas (hxseq_bdT n) hlim_bd (Mx := M_T) (My := M_T) (x₀ := x₀) (X := X)
    dsimp only at hcontr
    have hbd2 : ∀ q ∈ consensusDomain N T, ‖Φ x_lim q.2 q.1‖ ≤ M_T := fun q hq ↦
      (picardStep_mem_invariant hN hstrict hψ_cont hψ_nn hψ_bd hx₀_bd hX_bd hT hM₀_le
        hM₀_pos hlim_meas hlim_inv q hq).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (mem_consensusDomain_iff.1 hq).2.1 hC_pos.le)) hM₀_pos)
    have hD₀0 : 0 ≤ D₀ := bieleckiDist_nonneg
    have hbound : dist (xseq (n + 1) p.2 p.1) (Φ x_lim p.2 p.1) ≤
        (1 / 2 : ℝ) * (C_geom / 2 ^ n) * Real.exp (β * T) := by
      rw [dist_eq_norm]
      refine ((norm_sub_le_bieleckiDist hβ0 (fun q hq ↦ hxseq_bdT (n + 1) q hq) hbd2 hp).trans
        (mul_le_mul hcontr (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hp'.2.1 hβ0))
          (Real.exp_pos _).le (mul_nonneg (by norm_num) bieleckiDist_nonneg))).trans ?_
      gcongr; exact hdist_lim n
    have hlt := hN₁ n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hbound.trans_lt hlt
  rw [tendsto_nhds_unique ((htend p.2 p.1).comp (tendsto_add_atTop_nat 1)) hstep_tend]
  exact picardStep_eq_consensusIntegralOp hN hstrict hT hp

/-- **Theorem 1**: Global existence and uniqueness of classical
solutions on `D_T` for any `T ≥ 0`, strictly increasing population `N` satisfying
`HasPopulationGrowth`, Lipschitz communication weight `ψ`, measurable bounded initial condition
`x₀`, and measurable bounded incoming profile `X`. -/
theorem existsUnique_isClassicalConsensusSolution (hN : HasPopulationGrowth b N)
    (hstrict : StrictMonoOn N (Ici 0)) {Lψ : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ)
    {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} (hx₀_meas : Measurable x₀)
    {R₀ : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable (Function.uncurry X))
    {XB T : ℝ} (hX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖X t (N t)‖ ≤ XB) (hT : 0 ≤ T)
    (hx₀_bdry : x₀ (N 0) = X 0 (N 0)) :
    ∃ x : ℝ → ℝ → EuclideanSpace ℝ (Fin d),
      IsClassicalConsensusSolution ψ N x₀ X T x ∧
      ∀ y : ℝ → ℝ → EuclideanSpace ℝ (Fin d),
        IsClassicalConsensusSolution ψ N x₀ X T y →
        ∀ p ∈ consensusDomain N T, y p.2 p.1 = x p.2 p.1 := by
  let R := max R₀ XB; let B := 2 * max R 0; have hB0 : 0 ≤ B := by positivity
  let ψ_tr := truncatedWeight ψ B; have hψ_tr := isLipschitzCommWeight_truncatedWeight hψ hB0
  obtain ⟨x, hx_mild_tr⟩ := exists_isMildConsensusSolution_of_bdd hN hstrict hψ_tr
    (fun r _ ↦ truncatedWeight_le hψ hB0 r) hx₀_meas hx₀_bd hX_meas hX_bd hT
  have htight := norm_le_of_isMildConsensusSolution hN hstrict hψ_tr hx₀_bd hX_bd hT hx_mild_tr
  have hx_mild : IsMildConsensusSolution ψ N x₀ X T x := by
    rw [isMildConsensusSolution_iff] at hx_mild_tr ⊢
    refine ⟨hx_mild_tr.1, ⟨R, htight⟩, fun p hp ↦ ?_⟩; rw [hx_mild_tr.2.2 p hp]
    exact consensusIntegralOp_truncatedWeight_eq hN hstrict hT (by linarith [le_max_left R 0])
      htight p hp
  have hx_class :=
    (isClassicalConsensusSolution_iff_isMildConsensusSolution hN hstrict hψ hT hx₀_bdry).2 hx_mild
  exact ⟨x, hx_class, fun y hy ↦ eqOn_of_isClassicalConsensusSolution hN hstrict hψ hT hy hx_class⟩

/-- **Theorem 1** corollary assuming positive growth rate
`b t (N t) > 0` for all `t ≥ 0`. -/
theorem existsUnique_isClassicalConsensusSolution_of_pos (hN : HasPopulationGrowth b N)
    (hb_pos : ∀ t ≥ (0 : ℝ), 0 < b t (N t)) {Lψ : ℝ} (hψ : IsLipschitzCommWeight ψ Lψ)
    {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} (hx₀_meas : Measurable x₀)
    {R₀ : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable (Function.uncurry X))
    {XB T : ℝ} (hX_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖X t (N t)‖ ≤ XB) (hT : 0 ≤ T)
    (hx₀_bdry : x₀ (N 0) = X 0 (N 0)) :
    ∃ x : ℝ → ℝ → EuclideanSpace ℝ (Fin d),
      IsClassicalConsensusSolution ψ N x₀ X T x ∧
      ∀ y : ℝ → ℝ → EuclideanSpace ℝ (Fin d),
        IsClassicalConsensusSolution ψ N x₀ X T y →
        ∀ p ∈ consensusDomain N T, y p.2 p.1 = x p.2 p.1 :=
  existsUnique_isClassicalConsensusSolution hN (hN.strictMonoOn_of_pos hb_pos) hψ hx₀_meas
    hx₀_bd hX_meas hX_bd hT hx₀_bdry

/-- **Erratum counterexample (Theorem 1 under plateaus)**: if `b ≡ 0`, `N ≡ 1`,
`ψ r = max (1 - r) 0`, `x₀ _ = 0`, and `X t _ = !₂[t]` (`x₀ (N 0) = X 0 (N 0)`), then `(1, t)` lies
in `D_1` so `x t 1 = !₂[t]` forces `∂_t x(1/2, 1) = !₂[1]`, contradicting
`‖consensusKernelField‖ ≤ 1/4`. -/
theorem not_exists_isClassicalConsensusSolution_of_plateau :
    ∃ (b : ℝ → ℝ → ℝ) (N ψ : ℝ → ℝ) (x₀ : ℝ → EuclideanSpace ℝ (Fin 1))
      (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1)),
      HasPopulationGrowth b N ∧ IsLipschitzCommWeight ψ 1 ∧
      Continuous x₀ ∧ Continuous (Function.uncurry X) ∧ x₀ (N 0) = X 0 (N 0) ∧
      ¬ ∃ x, IsClassicalConsensusSolution ψ N x₀ X 1 x := by
  let ψ : ℝ → ℝ := fun r ↦ max (1 - r) 0; let x₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ !₂[t]
  have hN : HasPopulationGrowth (fun _ _ ↦ 0) (fun _ ↦ 1) := (hasPopulationGrowth_iff _ _).2
    ⟨zero_lt_one, continuousOn_const, fun _ _ _ _ ↦ le_rfl,
      fun t _ ↦ (hasDerivWithinAt_const t _ 1).congr_deriv (by ring)⟩
  have hψ : IsLipschitzCommWeight ψ 1 := (isLipschitzCommWeight_iff ψ 1).2 ⟨zero_le_one,
    fun _ _ ↦ le_max_right _ _, fun r₁ _ r₂ _ ↦ by
      rw [one_mul]; exact (abs_max_sub_max_le _ _ _).trans_eq (by rw [abs_sub_comm]; congr 1; ring)⟩
  have hXc : Continuous (Function.uncurry X) := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi_iff.2 fun i ↦ by fin_cases i; exact continuous_fst)
  refine ⟨fun _ _ ↦ 0, fun _ ↦ 1, ψ, x₀, X, hN, hψ, continuous_const, hXc,
    by ext i; fin_cases i; simp [x₀, X], fun ⟨x, hx⟩ ↦ ?_⟩
  rw [isClassicalConsensusSolution_def] at hx; rcases hx with ⟨_, _, _, hx_bdry, hx_der1, _⟩
  let e1 : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  have hx1 : (fun u ↦ x u 1) =ᶠ[𝓝[Icc (0 : ℝ) 1] (1 / 2)] (fun u ↦ !₂[u]) :=
    Filter.Eventually.mono self_mem_nhdsWithin fun u hu ↦ by simpa using hx_bdry u hu
  have hd_X : HasDerivAt (fun u : ℝ ↦ (!₂[u] : EuclideanSpace ℝ (Fin 1))) e1 (1 / 2) := by
    rw [show (fun u : ℝ ↦ (!₂[u] : EuclideanSpace ℝ (Fin 1))) = fun u ↦ u • e1 from
      funext fun u ↦ by ext i; fin_cases i; simp [e1]]
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).smul_const e1
  have hder := (hx_der1 (1, 1 / 2) (mem_consensusDomain₁_iff.2
    ⟨zero_le_one, le_rfl, by norm_num, by norm_num⟩)).hasDerivAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hd_X_w : HasDerivWithinAt (fun u ↦ x u 1) e1 (Icc (0 : ℝ) 1) (1 / 2) :=
    (hd_X.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).congr_of_eventuallyEq hx1
      (by simpa using hx_bdry (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hker_eq := hder.unique (hd_X_w.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num)))
  have hker_bd : ‖consensusKernelField ψ (fun _ ↦ 1) x (1 / 2) 1‖ ≤ 1 / 4 := by
    rw [consensusKernelField_def, inv_one, one_smul]
    by_cases hint : IntervalIntegrable (fun s' ↦ ψ ‖x (1 / 2) s' - x (1 / 2) 1‖ •
        (x (1 / 2) s' - x (1 / 2) 1)) volume 0 1
    · refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (by
        simpa using intervalIntegral.integral_mono_on zero_le_one hint.norm intervalIntegrable_const
          fun s' _ ↦ show ‖ψ ‖x (1 / 2) s' - x (1 / 2) 1‖ • (x (1 / 2) s' - x (1 / 2) 1)‖ ≤ 1 / 4 by
            set v := x (1 / 2) s' - x (1 / 2) 1
            rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
            rcases le_total ‖v‖ 1 with h1 | h1
            · rw [max_eq_left (sub_nonneg.2 h1)]; nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
            · rw [max_eq_right (sub_nonpos.2 h1), zero_mul]; norm_num)
    · rw [intervalIntegral.integral_undef hint, norm_zero]; norm_num
  have h1norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e1]
    nlinarith [norm_nonneg e1]
  rw [hker_eq, h1norm] at hker_bd; norm_num at hker_bd

/-- **Erratum note (compatibility at `t = 0`)**: enforcing `x t (N t) = X t (N t)` for all
`t ∈ [0, T]` requires `x₀ (N 0) = X 0 (N 0)`. -/
theorem not_exists_isClassicalConsensusSolution_of_init_ne_boundary
    {ψ N : ℝ → ℝ} {x₀ : ℝ → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hN0 : 0 ≤ N 0) (hT : 0 ≤ T) (hne : x₀ (N 0) ≠ X 0 (N 0)) :
    ¬ ∃ x, IsClassicalConsensusSolution ψ N x₀ X T x := fun ⟨x, hx⟩ ↦ by
  rw [isClassicalConsensusSolution_def] at hx
  exact hne (by rw [← hx.2.2.1 (N 0) ⟨hN0, le_rfl⟩, hx.2.2.2.1 0 ⟨le_rfl, hT⟩])

end WellPosedness

/-- Concrete non-degenerate intended-domain witness inhabiting all hypotheses of
`existsUnique_isClassicalConsensusSolution`: `d = 2`, `N t = Real.exp t`,
`ψ r = max (1 - r) 0` (`Lψ = 1`), nonconstant `x₀ s = !₂[1 - s, (1 + s ^ 2)⁻¹]`, and nonconstant
`X t n = !₂[t, (1 + n ^ 2)⁻¹]` on `D_1` with `x₀ (N 0) = X 0 (N 0)`. -/
theorem witness_existsUnique_isClassicalConsensusSolution :
    let b : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let N : ℝ → ℝ := Real.exp
    let ψ : ℝ → ℝ := fun r ↦ max (1 - r) 0
    let x₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[1 - s, (1 + s ^ 2)⁻¹]
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t n ↦ !₂[t, (1 + n ^ 2)⁻¹]
    HasPopulationGrowth b N ∧ StrictMonoOn N (Ici 0) ∧ IsLipschitzCommWeight ψ 1 ∧
    Measurable x₀ ∧ (∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ 2) ∧
    Measurable (Function.uncurry X) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖X t (N t)‖ ≤ 2) ∧
    x₀ (N 0) = X 0 (N 0) ∧ x₀ 0 ≠ x₀ 1 ∧ X 0 1 ≠ X 1 1 ∧
    (∃ x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2), IsClassicalConsensusSolution ψ N x₀ X 1 x ∧
      ∀ y : ℝ → ℝ → EuclideanSpace ℝ (Fin 2), IsClassicalConsensusSolution ψ N x₀ X 1 y →
        ∀ p ∈ consensusDomain N 1, y p.2 p.1 = x p.2 p.1) := by
  intro b N ψ x₀ X
  have hN : HasPopulationGrowth b N := (hasPopulationGrowth_iff _ _).2
    ⟨by simp [N], continuousOn_const, fun _ _ _ _ ↦ zero_le_one,
      fun t _ ↦ by simpa [b, N] using (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
  have hstrict : StrictMonoOn N (Ici 0) := fun _ _ _ _ h ↦ Real.exp_lt_exp.2 h
  have hψ : IsLipschitzCommWeight ψ 1 := (isLipschitzCommWeight_iff ψ 1).2 ⟨zero_le_one,
    fun _ _ ↦ le_max_right _ _, fun r₁ _ r₂ _ ↦ by
      rw [one_mul]; exact (abs_max_sub_max_le _ _ _).trans_eq (by rw [abs_sub_comm]; congr 1; ring)⟩
  have hx₀_cont : Continuous x₀ := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi_iff.2 fun i ↦ by fin_cases i <;> [exact continuous_const.sub continuous_id;
      exact ((continuous_const.add (continuous_id.pow 2)).inv₀
        fun s ↦ show 1 + s ^ 2 ≠ 0 by positivity)])
  have hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ 2 := fun s hs ↦ by
    dsimp only [N] at hs; rw [Real.exp_zero] at hs
    have hinv_sq : ((1 + s ^ 2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
    have hsq : ‖x₀ s‖ ^ 2 ≤ 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, x₀]; nlinarith [hs.1, hs.2, hinv_sq]
    nlinarith [norm_nonneg (x₀ s)]
  have hX_cont : Continuous (Function.uncurry X) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi_iff.2 fun i ↦ by
      fin_cases i <;> [exact continuous_fst;
        exact ((continuous_const.add (continuous_snd.pow 2)).inv₀
          fun p ↦ show 1 + p.2 ^ 2 ≠ 0 by positivity)])
  have hX_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖X t (N t)‖ ≤ 2 := fun t ht ↦ by
    have hinv : (1 + (N t) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (N t)])
    have hinv0 : 0 ≤ (1 + (N t) ^ 2)⁻¹ := by dsimp [N]; positivity
    have hsq : ‖X t (N t)‖ ^ 2 ≤ 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp only [Fin.sum_univ_two, X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (X t (N t))]
  exact ⟨hN, hstrict, hψ, hx₀_cont.measurable, hx₀_bd, hX_cont.measurable, hX_bd,
    by ext i; fin_cases i <;> simp [x₀, X, N],
    fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [x₀] at h0,
    fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [X] at h0,
    existsUnique_isClassicalConsensusSolution hN hstrict hψ hx₀_cont.measurable
      hx₀_bd hX_cont.measurable hX_bd zero_le_one (by ext i; fin_cases i <;> simp [x₀, X, N])⟩
end Papers.arxiv_2505_19791
