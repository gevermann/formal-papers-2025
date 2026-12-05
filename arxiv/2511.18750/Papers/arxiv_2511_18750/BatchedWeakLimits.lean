module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.BatchedBandits
public import Papers.arxiv_2511_18750.BatchedJointCLT
public import TauCeti.Probability.Distributions.Gaussian.Basic

import Papers.arxiv_2511_18750.BatchedConcentration
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Batched Bandit Limiting Random Variables and Weak Convergence (Appendix B)

This module defines the limiting random variables and proves weak convergence of the standardized
arm-0 empirical mean for two-epoch batched `ε`-greedy ETC, batched UCB, and clipped batched
Thompson sampling (`main.tex:1700-1714`) of `arXiv:2511.18750v1`.

## Main declarations

* `Papers.«arxiv-2511.18750».etcLimitRV`, `Papers.«arxiv-2511.18750».ucbLimitRV`,
  `Papers.«arxiv-2511.18750».thompsonClipProb`, `Papers.«arxiv-2511.18750».thompsonLimitRV`,
  `Papers.«arxiv-2511.18750».thompsonLiteralRV`, `Papers.«arxiv-2511.18750».linearDiffRV`:
  limiting random variables and the literal `main.tex:1711` expression.
* `Papers.«arxiv-2511.18750».measurable_p2_of_local`,
  `Papers.«arxiv-2511.18750».ep2_pull_div_sub_tendsto_of_local`: local measurability and
  concentration around `1 / 4 + p₂(T) / 2`.
* `Papers.«arxiv-2511.18750».tendstoInDistribution_batched_arm0`,
  `Papers.«arxiv-2511.18750».etc_arm0_tendstoInDistribution`,
  `Papers.«arxiv-2511.18750».ucb_arm0_tendstoInDistribution`,
  `Papers.«arxiv-2511.18750».thompson_arm0_tendstoInDistribution`: weak convergence of the
  standardized arm-0 empirical mean (`main.tex:1703-1714`).

## Source correspondence

* Batched limiting distributions (`main.tex:1700-1714`): `etcLimitRV`, `ucbLimitRV`,
  `thompsonLimitRV`, `etc_arm0_tendstoInDistribution`, `ucb_arm0_tendstoInDistribution`,
  `thompson_arm0_tendstoInDistribution`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section LimitRandomVariables

/-- Limiting random variable for `ε`-greedy ETC (`main.tex:1707`). -/
noncomputable def etcLimitRV (eps : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  if z.ofLp 1 < z.ofLp 0 then √(1 / (3 - eps)) * (z.ofLp 0 - √(2 - eps) * z.ofLp 2)
  else √(1 / (1 + eps)) * (z.ofLp 0 - √eps * z.ofLp 2)

theorem etcLimitRV_def (eps : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    etcLimitRV eps z =
      if z.ofLp 1 < z.ofLp 0 then √(1 / (3 - eps)) * (z.ofLp 0 - √(2 - eps) * z.ofLp 2)
      else √(1 / (1 + eps)) * (z.ofLp 0 - √eps * z.ofLp 2) := by rfl

@[simp]
theorem etcLimitRV_apply (eps : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    etcLimitRV eps z =
      if z.ofLp 1 < z.ofLp 0 then √(1 / (3 - eps)) * (z.ofLp 0 - √(2 - eps) * z.ofLp 2)
      else √(1 / (1 + eps)) * (z.ofLp 0 - √eps * z.ofLp 2) := by rfl

/-- Limiting random variable for batched UCB (`main.tex:1710`). -/
noncomputable def ucbLimitRV (piMax : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  if z.ofLp 1 < z.ofLp 0 then
    √((1 / 2) / (1 / 2 + piMax)) * z.ofLp 0 + √(piMax / (1 / 2 + piMax)) * z.ofLp 2
  else
    √((1 / 2) / (3 / 2 - piMax)) * z.ofLp 0 + √((1 - piMax) / (3 / 2 - piMax)) * z.ofLp 2

theorem ucbLimitRV_def (piMax : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    ucbLimitRV piMax z =
      if z.ofLp 1 < z.ofLp 0 then
        √((1 / 2) / (1 / 2 + piMax)) * z.ofLp 0 + √(piMax / (1 / 2 + piMax)) * z.ofLp 2
      else
        √((1 / 2) / (3 / 2 - piMax)) * z.ofLp 0 +
          √((1 - piMax) / (3 / 2 - piMax)) * z.ofLp 2 := by rfl

@[simp]
theorem ucbLimitRV_apply (piMax : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    ucbLimitRV piMax z =
      if z.ofLp 1 < z.ofLp 0 then
        √((1 / 2) / (1 / 2 + piMax)) * z.ofLp 0 + √(piMax / (1 / 2 + piMax)) * z.ofLp 2
      else
        √((1 / 2) / (3 / 2 - piMax)) * z.ofLp 0 +
          √((1 - piMax) / (3 / 2 - piMax)) * z.ofLp 2 := by rfl

/-- Clipped limiting posterior superiority probability `π_*(Z₁, Z₂)` for batched Thompson
sampling. -/
noncomputable def thompsonClipProb (piMin piMax : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  max piMin (min piMax (cdf (gaussianReal 0 1) ((z.ofLp 0 - z.ofLp 1) / √2)))

theorem thompsonClipProb_def (piMin piMax : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    thompsonClipProb piMin piMax z =
      max piMin (min piMax (cdf (gaussianReal 0 1) ((z.ofLp 0 - z.ofLp 1) / √2))) := by rfl

/-- Corrected limiting random variable for clipped batched Thompson sampling. -/
noncomputable def thompsonLimitRV (piMin piMax : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let p := thompsonClipProb piMin piMax z
  √((1 / 2) / (1 / 2 + p)) * z.ofLp 0 + √(p / (1 / 2 + p)) * z.ofLp 2

theorem thompsonLimitRV_def (piMin piMax : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    thompsonLimitRV piMin piMax z =
      let p := thompsonClipProb piMin piMax z
      √((1 / 2) / (1 / 2 + p)) * z.ofLp 0 + √(p / (1 / 2 + p)) * z.ofLp 2 := by rfl

@[simp]
theorem thompsonLimitRV_apply (piMin piMax : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    thompsonLimitRV piMin piMax z =
      √((1 / 2) / (1 / 2 + thompsonClipProb piMin piMax z)) * z.ofLp 0 +
        √(thompsonClipProb piMin piMax z / (1 / 2 + thompsonClipProb piMin piMax z)) *
          z.ofLp 2 := by rfl

/-- Literal expression printed in `main.tex:1711` for batched Thompson sampling. -/
noncomputable def thompsonLiteralRV (piFun : EuclideanSpace ℝ (Fin 4) → ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let p := piFun z
  √((1 / 2 + 1 - p) / (1 + 2 * p)) * (√(1 / 2) * z.ofLp 0 + √p * z.ofLp 2) -
    √((1 / 2 + p) / (3 - 2 * p)) * (√(1 / 2) * z.ofLp 1 + √(1 - p) * z.ofLp 3)

theorem thompsonLiteralRV_def (piFun : EuclideanSpace ℝ (Fin 4) → ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) :
    thompsonLiteralRV piFun z =
      let p := piFun z
      √((1 / 2 + 1 - p) / (1 + 2 * p)) * (√(1 / 2) * z.ofLp 0 + √p * z.ofLp 2) -
        √((1 / 2 + p) / (3 - 2 * p)) * (√(1 / 2) * z.ofLp 1 + √(1 - p) * z.ofLp 3) := by rfl

@[simp]
theorem thompsonLiteralRV_apply (piFun : EuclideanSpace ℝ (Fin 4) → ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) :
    thompsonLiteralRV piFun z =
      √((1 / 2 + 1 - piFun z) / (1 + 2 * piFun z)) *
          (√(1 / 2) * z.ofLp 0 + √(piFun z) * z.ofLp 2) -
        √((1 / 2 + piFun z) / (3 - 2 * piFun z)) *
          (√(1 / 2) * z.ofLp 1 + √(1 - piFun z) * z.ofLp 3) := by rfl

/-- General random variable of the form `a(z₀ - z₁) z₀ + b(z₀ - z₁) z₂`. -/
noncomputable def linearDiffRV (a b : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  a (z.ofLp 0 - z.ofLp 1) * z.ofLp 0 + b (z.ofLp 0 - z.ofLp 1) * z.ofLp 2

theorem linearDiffRV_def (a b : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    linearDiffRV a b z =
      a (z.ofLp 0 - z.ofLp 1) * z.ofLp 0 + b (z.ofLp 0 - z.ofLp 1) * z.ofLp 2 := by rfl

@[simp]
theorem linearDiffRV_apply (a b : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    linearDiffRV a b z =
      a (z.ofLp 0 - z.ofLp 1) * z.ofLp 0 + b (z.ofLp 0 - z.ofLp 1) * z.ofLp 2 := by rfl

theorem measurable_linearDiffRV {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (linearDiffRV a b) := by
  have hc : ∀ i : Fin 4, Measurable fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp i :=
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
  exact ((ha.comp ((hc 0).sub (hc 1))).mul (hc 0)).add ((hb.comp ((hc 0).sub (hc 1))).mul (hc 2))

theorem measurable_etcLimitRV (eps : ℝ) : Measurable (etcLimitRV eps) := by
  have hc : ∀ i : Fin 4, Measurable fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp i :=
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
  exact Measurable.ite (measurableSet_lt (hc 1) (hc 0))
    (measurable_const.mul ((hc 0).sub (measurable_const.mul (hc 2))))
    (measurable_const.mul ((hc 0).sub (measurable_const.mul (hc 2))))

theorem measurable_ucbLimitRV (piMax : ℝ) : Measurable (ucbLimitRV piMax) := by
  have hc : ∀ i : Fin 4, Measurable fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp i :=
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
  exact Measurable.ite (measurableSet_lt (hc 1) (hc 0))
    ((measurable_const.mul (hc 0)).add (measurable_const.mul (hc 2)))
    ((measurable_const.mul (hc 0)).add (measurable_const.mul (hc 2)))

theorem measurable_thompsonClipProb (piMin piMax : ℝ) :
    Measurable (thompsonClipProb piMin piMax) := by
  have hc : ∀ i : Fin 4, Measurable fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp i :=
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
  have hcdf := (monotone_cdf (gaussianReal 0 1)).measurable.comp (((hc 0).sub (hc 1)).div_const √2)
  exact measurable_const.max (measurable_const.min hcdf)

theorem measurable_thompsonLimitRV (piMin piMax : ℝ) :
    Measurable (thompsonLimitRV piMin piMax) := by
  have hc : ∀ i : Fin 4, Measurable fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp i :=
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
  have hp := measurable_thompsonClipProb piMin piMax
  exact ((Real.continuous_sqrt.measurable.comp
      (measurable_const.div (measurable_const.add hp))).mul (hc 0)).add
    ((Real.continuous_sqrt.measurable.comp (hp.div (measurable_const.add hp))).mul (hc 2))

end LimitRandomVariables

section WeakConvergence

/-- Measurability of a local Epoch-1 policy probability `p2 T` measurable on `ep1Act` and `tape`. -/
theorem measurable_p2_of_local {Ω : Type*}
    {p2 : ℕ → Ω → ℝ} {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    (hp2_local : ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → p2 T ω = f ω) (T : ℕ) :
    Measurable[(⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
      (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)] (p2 T) := by
  let mEp1 : MeasurableSpace Ω := ⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance
  let mTape : MeasurableSpace Ω :=
    ⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance
  let mPast : MeasurableSpace Ω := mEp1 ⊔ mTape
  let _ : MeasurableSpace Ω := mPast
  have hpc0 : Measurable[mPast] (pullCount ep1Act 0 (T / 2)) :=
    (@measurable_pullCount 2 Ω mEp1 ep1Act (T / 2)
      (fun s _ ↦ (comap_measurable (ep1Act s)).mono
        (le_iSup (fun r ↦ MeasurableSpace.comap (ep1Act r) inferInstance) s) le_rfl) 0).mono
      le_sup_left le_rfl
  have heq : p2 T = fun ω ↦ ∑ k ∈ Finset.range (T / 2 + 1),
      if hk : k ≤ T / 2 then
        if pullCount ep1Act 0 (T / 2) ω = k then (hp2_local T k hk).choose ω else 0
      else 0 := by
    ext ω; rw [Finset.sum_eq_single (pullCount ep1Act 0 (T / 2) ω)]
    · rw [dite_eq_left (pullCount_le ep1Act 0 (T / 2) ω), ite_eq_left rfl]
      exact (hp2_local T _ (pullCount_le _ _ _ _)).choose_spec.2 ω rfl
    · intro k _ hk; split_ifs with h1 h2 <;> [exact absurd h2.symm hk; rfl; rfl]
    · exact fun hnot ↦ absurd
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le _ _ _ _))) hnot
  rw [heq]
  refine Finset.measurable_fun_sum (Finset.range (T / 2 + 1)) fun k _ ↦ ?_
  by_cases hk : k ≤ T / 2
  · rw [show (fun ω ↦ if hk' : k ≤ T / 2 then
        if pullCount ep1Act 0 (T / 2) ω = k then (hp2_local T k hk').choose ω else 0
      else 0) = fun ω ↦ if pullCount ep1Act 0 (T / 2) ω = k then
        (hp2_local T k hk).choose ω else 0 from funext fun ω ↦ dite_eq_left hk]
    have hm_le : (⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance)) ≤ mPast :=
      sup_le ((iSup₂_le fun s _ ↦ le_iSup (fun r ↦
        MeasurableSpace.comap (ep1Act r) inferInstance) s).trans le_sup_left)
        ((sup_le (iSup₂_le fun j _ ↦ le_iSup (fun p : Fin 2 × ℕ ↦
            MeasurableSpace.comap (tape p.1 p.2) inferInstance) (0, j))
          (iSup₂_le fun j _ ↦ le_iSup (fun p : Fin 2 × ℕ ↦
            MeasurableSpace.comap (tape p.1 p.2) inferInstance) (1, j))).trans le_sup_right)
    exact Measurable.ite ((measurableSet_singleton k).preimage hpc0)
      ((hp2_local T k hk).choose_spec.1.mono hm_le le_rfl) measurable_const
  · rw [show (fun ω ↦ if hk' : k ≤ T / 2 then
        if pullCount ep1Act 0 (T / 2) ω = k then (hp2_local T k hk').choose ω else 0
      else 0) = fun _ ↦ (0 : ℝ) from funext fun ω ↦ dite_eq_right hk]
    exact measurable_const

/-- Epoch-2 concentration of `n_{0,T} / T` around `1 / 4 + p₂(T) / 2` under local
measurability of `p2`. -/
theorem ep2_pull_div_sub_tendsto_of_local {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p2 : ℕ → Ω → ℝ} {ep1Act : ℕ → Ω → Fin 2}
    {tape : Fin 2 → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hp2_bounds : ∀ T ω, p2 T ω ∈ Set.Icc (0 : ℝ) 1)
    (hp2_local : ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → p2 T ω = f ω)
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤
        |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + p2 T ω / 2)|})
      atTop (𝓝 0) := by
  have hmEp1 : (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance) ≤ mΩ :=
    iSup_le fun s ↦ measurable_iff_comap_le.mp (hep1_meas s)
  have hmTape : (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ≤ mΩ :=
    iSup_le fun p ↦ measurable_iff_comap_le.mp (htape_meas p.1 p.2)
  have hmU : (⨆ j, MeasurableSpace.comap (U j) inferInstance) ≤ mΩ :=
    iSup_le fun j ↦ measurable_iff_comap_le.mp (hU_meas j)
  let mPast : MeasurableSpace Ω :=
    (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
      (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
  have hmPast : mPast ≤ mΩ := sup_le hmEp1 hmTape
  have hp2_meas : ∀ T, Measurable[mPast] (p2 T) :=
    fun T ↦ measurable_p2_of_local hp2_local T
  have hind := indep_sup_of_indep_right (mΩ := mΩ) hmEp1 hmTape hmU hind_ep1_tape_U hind_tape_U
  exact batchedAct_pull_div_sub_tendsto (mΩ := mΩ) hp2_bounds hep1_meas hep1_law hep1_indep
    hU_meas hU_law hU_indep hmPast hp2_meas hind hε

private theorem abs_inv_sqrt_sub_inv_sqrt_le {x y : ℝ} (hx : 1 / 8 ≤ x) (hy : 1 / 8 ≤ y) :
    |(√x)⁻¹ - (√y)⁻¹| ≤ 16 * |x - y| := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hsx_pos : 0 < √x := Real.sqrt_pos.mpr hx_pos
  have hsy_pos : 0 < √y := Real.sqrt_pos.mpr hy_pos
  have h_inv_diff : (√x)⁻¹ - (√y)⁻¹ = (y - x) / ((√x + √y) * (√x * √y)) := by
    have hmul : (√y - √x) * (√y + √x) = y - x := by
      rw [show (√y - √x) * (√y + √x) = √y ^ 2 - √x ^ 2 by ring,
        Real.sq_sqrt hy_pos.le, Real.sq_sqrt hx_pos.le]
    field_simp [hsx_pos.ne', hsy_pos.ne']
    linarith [hmul]
  have hxy_prod : 1 / 8 ≤ √x * √y := by
    rw [← Real.sqrt_mul hx_pos.le]
    calc 1 / 8 = √((1 / 8 : ℝ) * (1 / 8)) := by
          rw [← sq, Real.sqrt_sq (by norm_num)]
      _ ≤ √(x * y) := Real.sqrt_le_sqrt (mul_le_mul hx hy (by norm_num) hx_pos.le)
  have hxy_sum : 1 / 2 ≤ √x + √y := by
    have h1 : 1 / 4 ≤ √(1 / 8 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith [Real.sqrt_le_sqrt hx, Real.sqrt_le_sqrt hy]
  have hden : 1 / 16 ≤ (√x + √y) * (√x * √y) := by nlinarith
  have hden_pos : 0 < (√x + √y) * (√x * √y) := by linarith
  rw [h_inv_diff, abs_div, abs_of_pos hden_pos, abs_sub_comm, div_le_iff₀ hden_pos]
  calc |x - y| = (16 * |x - y|) * (1 / 16) := by ring
    _ ≤ (16 * |x - y|) * ((√x + √y) * (√x * √y)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

private theorem abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y) :
    |√x - √y| ≤ |x - y| := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hsum : 1 ≤ √x + √y := by
    have h1 : 1 / 2 ≤ √(1 / 4 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith [Real.sqrt_le_sqrt hx, Real.sqrt_le_sqrt hy]
  have hsum_pos : 0 < √x + √y := by linarith
  have hmul : (√x - √y) * (√x + √y) = x - y := by
    rw [show (√x - √y) * (√x + √y) = √x ^ 2 - √y ^ 2 by ring,
      Real.sq_sqrt hx_pos.le, Real.sq_sqrt hy_pos.le]
  rw [show √x - √y = (x - y) / (√x + √y) by
      rw [← hmul, mul_div_cancel_right₀ _ hsum_pos.ne'],
    abs_div, abs_of_pos hsum_pos]
  exact div_le_self (abs_nonneg (x - y)) hsum

private theorem batched_arm0_dist_lt {Ω : Type*} {ep1Act : ℕ → Ω → Fin 2}
    {tape : Fin 2 → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ} {p2 : ℕ → Ω → ℝ}
    {μ0 σ0 ε M δ : ℝ} (hσ0 : 0 < σ0) (hM_pos : 0 < M) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (hδM : δ * M ≤ ε / 40) (hε : 0 < ε) (hp2 : ∀ T ω, p2 T ω ∈ Set.Icc (0 : ℝ) 1)
    (T : ℕ) (hT4 : 4 ≤ T) (ω : Ω)
    (v : EuclideanSpace ℝ (Fin 5)) (hv_norm : ‖v‖ < M)
    (hv0 : v.ofLp 0 = √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ0) / σ0)
    (hv2 : v.ofLp 2 = p2 T ω)
    (hv3 : v.ofLp 3 = (√((T - T / 2 : ℕ) : ℝ))⁻¹ *
      ∑ i ∈ Finset.range (pullCount (batchedAct p2 ep1Act U T) 0 T ω -
        pullCount ep1Act 0 (T / 2) ω),
        (tape 0 (pullCount ep1Act 0 (T / 2) ω + i) ω - μ0) / σ0)
    (hr10 : |(pullCount ep1Act 0 (T / 2) ω : ℝ) / ((T : ℝ) / 4) - 1| < δ)
    (hr0 : |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
      (1 / 4 + p2 T ω / 2)| < δ)
    (hm2T : |((T - T / 2 : ℕ) : ℝ) / (T : ℝ) - 1 / 2| < δ) :
    dist (√(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) *
        (empMean tape (batchedAct p2 ep1Act U T) 0 T ω - μ0) / σ0)
      ((√(1 / 4 : ℝ) * v.ofLp 0 + √(1 / 2 : ℝ) * v.ofLp 3) /
        √(1 / 4 + max 0 (min 1 (v.ofLp 2)) / 2)) < ε := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT4_pos : (0 : ℝ) < (T : ℝ) / 4 := by positivity
  have hm2_pos : (0 : ℝ) < ((T - T / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let n₁₀ := pullCount ep1Act 0 (T / 2) ω
  let n₀ := pullCount (batchedAct p2 ep1Act U T) 0 T ω
  have hn10_pos : 0 < n₁₀ := by
    have hgt : 7 / 8 < (n₁₀ : ℝ) / ((T : ℝ) / 4) := by linarith [(abs_lt.mp hr10).1]
    exact (Nat.cast_pos (α := ℝ)).mp (lt_trans (mul_pos (by norm_num) hT4_pos)
      ((lt_div_iff₀ hT4_pos).mp hgt))
  have hn10_le : n₁₀ ≤ n₀ := by
    dsimp [n₁₀, n₀]; rw [pullCount_batchedAct_total]; exact Nat.le_add_right _ _
  have hn0_pos : 0 < n₀ := lt_of_lt_of_le hn10_pos hn10_le
  have hn0_posR : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn0_pos
  have hn10_posR : (0 : ℝ) < (n₁₀ : ℝ) := Nat.cast_pos.mpr hn10_pos
  let r₁₀ : ℝ := (n₁₀ : ℝ) / ((T : ℝ) / 4)
  let r₀ : ℝ := (n₀ : ℝ) / (T : ℝ)
  let q₀ : ℝ := 1 / 4 + p2 T ω / 2
  let m₂r : ℝ := ((T - T / 2 : ℕ) : ℝ) / (T : ℝ)
  have hr10_eq : |r₁₀ - 1| < δ := hr10
  have hr0_eq : |r₀ - q₀| < δ := hr0
  have hr10_bd : |r₁₀| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [(abs_lt.mp hr10_eq).1, (abs_lt.mp hr10_eq).2]
  have hq0_ge : 1 / 4 ≤ q₀ := by dsimp [q₀]; linarith [(hp2 T ω).1]
  have hr0_ge : 1 / 8 ≤ r₀ := by linarith [(abs_lt.mp hr0_eq).1, hq0_ge]
  have hq0_ge8 : 1 / 8 ≤ q₀ := by linarith
  have hm2r_ge : 1 / 4 ≤ m₂r := by linarith [(abs_lt.mp hm2T).1]
  have hm2r_le : m₂r ≤ 1 := by
    dsimp [m₂r]; rw [div_le_one hT_pos]; exact_mod_cast Nat.sub_le T (T / 2)
  have hq0_pos : 0 < q₀ := by linarith
  have hX_id : √(n₀ : ℝ) * (empMean tape (batchedAct p2 ep1Act U T) 0 T ω - μ0) / σ0 =
      (r₁₀ * (1 / 2) / √r₀) * v.ofLp 0 + (√m₂r / √r₀) * v.ofLp 3 := by
    have hsplit : ∑ j ∈ Finset.range n₀, (tape 0 j ω - μ0) / σ0 =
        (∑ j ∈ Finset.range n₁₀, (tape 0 j ω - μ0) / σ0) +
        (∑ i ∈ Finset.range (n₀ - n₁₀), (tape 0 (n₁₀ + i) ω - μ0) / σ0) := by
      have h := Finset.sum_range_add (fun j ↦ (tape 0 j ω - μ0) / σ0) n₁₀ (n₀ - n₁₀)
      rwa [Nat.add_sub_of_le hn10_le] at h
    have hX_eq : √(n₀ : ℝ) * (empMean tape (batchedAct p2 ep1Act U T) 0 T ω - μ0) / σ0 =
        (√(n₀ : ℝ))⁻¹ * ∑ j ∈ Finset.range n₀, (tape 0 j ω - μ0) / σ0 := by
      rw [empMean_def]
      change √(n₀ : ℝ) * (tapeMean tape 0 n₀ ω - μ0) / σ0 = _
      rw [tapeMean_of_pos tape 0 hn0_pos ω, tapeSum_def, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsn : √(n₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0_posR).ne'
      field_simp [hn0_posR.ne', hσ0.ne', hsn]
      rw [Real.sq_sqrt hn0_posR.le]
    have hV0_eq : v.ofLp 0 = (√((T : ℝ) / 4) / (n₁₀ : ℝ)) *
        ∑ j ∈ Finset.range n₁₀, (tape 0 j ω - μ0) / σ0 := by
      rw [hv0, empMean_def]
      change √((T : ℝ) / 4) * (tapeMean tape 0 n₁₀ ω - μ0) / σ0 = _
      rw [tapeMean_of_pos tape 0 hn10_pos ω, tapeSum_def, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hn10_posR.ne', hσ0.ne']
    have hS2_eq : ∑ i ∈ Finset.range (n₀ - n₁₀), (tape 0 (n₁₀ + i) ω - μ0) / σ0 =
        ∑ i ∈ Finset.range (pullCount (batchedAct p2 ep1Act U T) 0 T ω -
          pullCount ep1Act 0 (T / 2) ω),
          (tape 0 (pullCount ep1Act 0 (T / 2) ω + i) ω - μ0) / σ0 := rfl
    rw [hX_eq, hsplit, mul_add, hV0_eq, hv3, ← hS2_eq, ← mul_assoc, ← mul_assoc]
    congr 1
    · dsimp [r₁₀, r₀]
      rw [Real.sqrt_div (Nat.cast_nonneg _) (T : ℝ), Real.sqrt_div hT_pos.le (4 : ℝ),
        show √(4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      field_simp [hn0_posR.ne', hn10_posR.ne', hT_pos.ne',
        (Real.sqrt_pos.mpr hn0_posR).ne', (Real.sqrt_pos.mpr hT_pos).ne']
      rw [Real.sq_sqrt hT_pos.le]; ring
    · dsimp [m₂r, r₀]
      rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp [(Real.sqrt_pos.mpr hm2_pos).ne', (Real.sqrt_pos.mpr hn0_posR).ne',
        (Real.sqrt_pos.mpr hT_pos).ne']
  have hPsi_id : (√(1 / 4 : ℝ) * v.ofLp 0 + √(1 / 2 : ℝ) * v.ofLp 3) /
        √(1 / 4 + max 0 (min 1 (v.ofLp 2)) / 2) =
      ((1 / 2) / √q₀) * v.ofLp 0 + (√(1 / 2 : ℝ) / √q₀) * v.ofLp 3 := by
    have hcl : max 0 (min 1 (v.ofLp 2)) = p2 T ω := by
      rw [hv2, min_eq_right (hp2 T ω).2, max_eq_right (hp2 T ω).1]
    have hs14 : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hcl, hs14, add_div]; dsimp [q₀]; ring
  have hinvq : (√q₀)⁻¹ ≤ 2 := by
    have hq : 1 / 2 ≤ √q₀ := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    exact (inv_le_comm₀ (Real.sqrt_pos.mpr hq0_pos) (by norm_num)).mpr (by linarith)
  have hc1_bd : |r₁₀ * (1 / 2) / √r₀ - (1 / 2) / √q₀| ≤ 17 * δ := by
    have hid : r₁₀ * (1 / 2) / √r₀ - (1 / 2) / √q₀ =
        (1 / 2) * (r₁₀ * ((√r₀)⁻¹ - (√q₀)⁻¹) + (r₁₀ - 1) * (√q₀)⁻¹) := by ring
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2) * |r₁₀ * ((√r₀)⁻¹ - (√q₀)⁻¹) + (r₁₀ - 1) * (√q₀)⁻¹|
        ≤ (1 / 2) * (|r₁₀| * |(√r₀)⁻¹ - (√q₀)⁻¹| + |r₁₀ - 1| * (√q₀)⁻¹) := by
          gcongr; refine (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq0_pos))])
      _ ≤ (1 / 2) * (2 * (16 * δ) + δ * 2) := by
          have := abs_inv_sqrt_sub_inv_sqrt_le hr0_ge hq0_ge8
          gcongr; linarith
      _ = 17 * δ := by ring
  have hc2_bd : |√m₂r / √r₀ - √(1 / 2 : ℝ) / √q₀| ≤ 18 * δ := by
    have hid : √m₂r / √r₀ - √(1 / 2 : ℝ) / √q₀ =
        √m₂r * ((√r₀)⁻¹ - (√q₀)⁻¹) + (√m₂r - √(1 / 2 : ℝ)) * (√q₀)⁻¹ := by ring
    have hsm2_le : √m₂r ≤ 1 := Real.sqrt_le_one.mpr hm2r_le
    rw [hid]
    calc |√m₂r * ((√r₀)⁻¹ - (√q₀)⁻¹) + (√m₂r - √(1 / 2 : ℝ)) * (√q₀)⁻¹|
        ≤ √m₂r * |(√r₀)⁻¹ - (√q₀)⁻¹| + |√m₂r - √(1 / 2 : ℝ)| * (√q₀)⁻¹ :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq0_pos))])
      _ ≤ 1 * (16 * δ) + δ * 2 := by
          have h1 := abs_inv_sqrt_sub_inv_sqrt_le hr0_ge hq0_ge8
          have h2 := abs_sqrt_sub_sqrt_le hm2r_ge (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
          gcongr <;> linarith
      _ = 18 * δ := by ring
  have hV_coord (i : Fin 5) : |v.ofLp i| < M := by
    have hsq : |v.ofLp i| ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v.ofLp j)) (Finset.mem_univ i)
    nlinarith [abs_nonneg (v.ofLp i), norm_nonneg v]
  have hdiff_eq : √(n₀ : ℝ) * (empMean tape (batchedAct p2 ep1Act U T) 0 T ω - μ0) / σ0 -
      (√(1 / 4 : ℝ) * v.ofLp 0 + √(1 / 2 : ℝ) * v.ofLp 3) /
        √(1 / 4 + max 0 (min 1 (v.ofLp 2)) / 2) =
      (r₁₀ * (1 / 2) / √r₀ - (1 / 2) / √q₀) * v.ofLp 0 +
      (√m₂r / √r₀ - √(1 / 2 : ℝ) / √q₀) * v.ofLp 3 := by
    rw [hX_id, hPsi_id]; ring
  rw [Real.dist_eq, hdiff_eq]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  have h1 : |r₁₀ * (1 / 2) / √r₀ - (1 / 2) / √q₀| * |v.ofLp 0| ≤ 17 * δ * M :=
    mul_le_mul hc1_bd (hV_coord 0).le (abs_nonneg _) (by positivity)
  have h2 : |√m₂r / √r₀ - √(1 / 2 : ℝ) / √q₀| * |v.ofLp 3| ≤ 18 * δ * M :=
    mul_le_mul hc2_bd (hV_coord 3).le (abs_nonneg _) (by positivity)
  linarith

/-- **Master Batched Arm-0 Weak Convergence**: under the assumptions of
`tendstoInDistribution_batchedFiveTuple` plus Epoch-1 balance and independence, the standardized
arm-0 empirical mean converges in distribution to
`√((1/2)/(1/2 + pLim(Z₁, Z₂))) Z₁ + √(pLim(Z₁, Z₂)/(1/2 + pLim(Z₁, Z₂))) Z₃`. -/
theorem tendstoInDistribution_batched_arm0 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    {μ σ : Fin 2 → ℝ} (hσ : ∀ a, 0 < σ a) {ν : Fin 2 → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {p2 : ℕ → Ω → ℝ} (hp2_meas : ∀ T, Measurable (p2 T))
    (hp2_bounds : ∀ T ω, p2 T ω ∈ Set.Icc (0 : ℝ) 1)
    (hp2_local : ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → p2 T ω = f ω)
    {pLim : ℝ × ℝ → ℝ} (hpLim_meas : Measurable pLim)
    (hpLim_bounds : ∀ q, pLim q ∈ Set.Icc (0 : ℝ) 1)
    (hW : TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 ![
        √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / σ 0,
        √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / σ 1,
        p2 T ω])
      atTop
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, pLim (z.ofLp 0, z.ofLp 1)])
      (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 2)))) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦
        √(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) *
          (empMean tape (batchedAct p2 ep1Act U T) 0 T ω - μ 0) / σ 0)
      atTop
      (fun z : EuclideanSpace ℝ (Fin 4) ↦
        let p := pLim (z.ofLp 0, z.ofLp 1)
        √((1 / 2) / (1 / 2 + p)) * z.ofLp 0 + √(p / (1 / 2 + p)) * z.ofLp 2)
      (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
  have h5 := tendstoInDistribution_batchedFiveTuple hσ hep1_meas htape_meas htape_law htape_indep
    hmemLp hmean hvar hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U hp2_meas hp2_bounds
    hp2_local hpLim_meas hpLim_bounds hW
  let clamp01 : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  have hcl_pos : ∀ u, 0 < 1 / 4 + clamp01 u / 2 := fun u ↦ by
    have : 0 ≤ clamp01 u := le_max_left _ _; linarith
  let Ψ : EuclideanSpace ℝ (Fin 5) → ℝ := fun v ↦
    (√(1 / 4 : ℝ) * v.ofLp 0 + √(1 / 2 : ℝ) * v.ofLp 3) / √(1 / 4 + clamp01 (v.ofLp 2) / 2)
  have hΨ_cont : Continuous Ψ := by
    have hcl : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
    have hc0 : Continuous fun v : EuclideanSpace ℝ (Fin 5) ↦ v.ofLp 0 :=
      PiLp.continuous_apply 2 _ 0
    have hc2 : Continuous fun v : EuclideanSpace ℝ (Fin 5) ↦ v.ofLp 2 :=
      PiLp.continuous_apply 2 _ 2
    have hc3 : Continuous fun v : EuclideanSpace ℝ (Fin 5) ↦ v.ofLp 3 :=
      PiLp.continuous_apply 2 _ 3
    refine ((continuous_const.mul hc0).add (continuous_const.mul hc3)).div
      (Real.continuous_sqrt.comp (continuous_const.add ((hcl.comp hc2).div_const 2)))
      fun v ↦ (Real.sqrt_pos.mpr (hcl_pos (v.ofLp 2))).ne'
  have hΨ_lim : (fun z : EuclideanSpace ℝ (Fin 4) ↦
      Ψ (WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, pLim (z.ofLp 0, z.ofLp 1),
        √(pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 2,
        √(1 - pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 3])) =
      fun z : EuclideanSpace ℝ (Fin 4) ↦
        let p := pLim (z.ofLp 0, z.ofLp 1)
        √((1 / 2) / (1 / 2 + p)) * z.ofLp 0 + √(p / (1 / 2 + p)) * z.ofLp 2 := by
    ext z
    let p := pLim (z.ofLp 0, z.ofLp 1)
    have hp0 : 0 ≤ p := (hpLim_bounds (z.ofLp 0, z.ofLp 1)).1
    have hp1 : p ≤ 1 := (hpLim_bounds (z.ofLp 0, z.ofLp 1)).2
    have hcl_eq : clamp01 p = p := by
      dsimp [clamp01]; rw [min_eq_right hp1, max_eq_right hp0]
    have hden_pos : 0 < 1 / 4 + p / 2 := by linarith
    have h1 : √(1 / 4 : ℝ) / √(1 / 4 + p / 2) = √((1 / 2) / (1 / 2 + p)) := by
      rw [← Real.sqrt_div (by norm_num)]
      congr 1; field_simp [show (1 / 2 + p : ℝ) ≠ 0 by linarith]; ring
    have h2 : √(1 / 2 : ℝ) * √p / √(1 / 4 + p / 2) = √(p / (1 / 2 + p)) := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_div (by positivity)]
      congr 1; field_simp [show (1 / 2 + p : ℝ) ≠ 0 by linarith]; ring
    dsimp [Ψ]
    change (√(1 / 4 : ℝ) * z.ofLp 0 + √(1 / 2 : ℝ) * (√p * z.ofLp 2)) /
        √(1 / 4 + clamp01 p / 2) =
      √((1 / 2) / (1 / 2 + p)) * z.ofLp 0 + √(p / (1 / 2 + p)) * z.ofLp 2
    rw [hcl_eq, add_div, mul_div_right_comm, h1, ← mul_assoc (√(1 / 2 : ℝ)),
      mul_div_right_comm (√(1 / 2 : ℝ) * √p), h2]
  have hΨ := (h5.continuous_comp hΨ_cont).congr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun z ↦ congrFun hΨ_lim z)
  let X : ℕ → Ω → ℝ := fun T ω ↦
    √(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) *
      (empMean tape (batchedAct p2 ep1Act U T) 0 T ω - μ 0) / σ 0
  have hX_aem : ∀ T, AEMeasurable (X T) P := fun T ↦ by
    have hact := fun s ↦ measurable_batchedAct hp2_meas hep1_meas hU_meas T s
    exact (((Real.continuous_sqrt.measurable.comp
      (measurable_pullCount_cast hact 0 T)).mul
      ((measurable_empMean htape_meas hact 0 T).sub_const _)).div_const _).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hΨ hX_aem fun ε hε ↦ ?_
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 5) := fun T ω ↦ WithLp.toLp 2 ![
    √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / σ 0,
    √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / σ 1,
    p2 T ω,
    (√((T - T / 2 : ℕ) : ℝ))⁻¹ *
      ∑ i ∈ Finset.range (pullCount (batchedAct p2 ep1Act U T) 0 T ω -
        pullCount ep1Act 0 (T / 2) ω),
        (tape 0 (pullCount ep1Act 0 (T / 2) ω + i) ω - μ 0) / σ 0,
    (√((T - T / 2 : ℕ) : ℝ))⁻¹ *
      ∑ i ∈ Finset.range (pullCount (batchedAct p2 ep1Act U T) 1 T ω -
        pullCount ep1Act 1 (T / 2) ω),
        (tape 1 (pullCount ep1Act 1 (T / 2) ω + i) ω - μ 1) / σ 1]
  rw [Metric.tendsto_nhds]; intro η hη
  have htight : Tendsto (fun n : ℕ ↦
      ((stdGaussian (EuclideanSpace ℝ (Fin 4))).map
        (fun z : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 ![
          z.ofLp 0, z.ofLp 1, pLim (z.ofLp 0, z.ofLp 1),
          √(pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 2,
          √(1 - pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 3])
        {x | (n : ℝ) ≤ ‖x‖}).toReal) atTop (𝓝 0) := by
    let μV := (stdGaussian (EuclideanSpace ℝ (Fin 4))).map
      (fun z : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 ![
        z.ofLp 0, z.ofLp 1, pLim (z.ofLp 0, z.ofLp 1),
        √(pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 2,
        √(1 - pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 3])
    have h_ae : Tendsto (fun n : ℕ ↦ μV {x | (n : ℝ) ≤ ‖x‖}) atTop (𝓝 0) := by
      have h_inter : (⋂ n : ℕ, {x : EuclideanSpace ℝ (Fin 5) | (n : ℝ) ≤ ‖x‖}) = ∅ := by
        ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_forall, not_le]; exact exists_nat_gt ‖x‖
      rw [← measure_empty (μ := μV), ← h_inter]
      exact tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_le measurable_const continuous_norm.measurable).nullMeasurableSet)
        (fun m n hmn x hx ↦ (Nat.cast_le (α := ℝ).mpr hmn).trans hx) ⟨0, measure_ne_top _ _⟩
    simpa [Function.comp_def, μV] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_ae
  obtain ⟨N, hN_prob, hN_pos⟩ :=
    ((htight.eventually (gt_mem_nhds (by positivity : 0 < η / 3))).and
      (eventually_ge_atTop 1)).exists
  let M : ℝ := (N : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  let F : Set (EuclideanSpace ℝ (Fin 5)) := {x | M ≤ ‖x‖}
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
  have hlimsup_F := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h5.tendsto hF_closed
  have hF_lt : (stdGaussian (EuclideanSpace ℝ (Fin 4))).map
      (fun z : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 ![
        z.ofLp 0, z.ofLp 1, pLim (z.ofLp 0, z.ofLp 1),
        √(pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 2,
        √(1 - pLim (z.ofLp 0, z.ofLp 1)) * z.ofLp 3]) F < ENNReal.ofReal (η / 3) := by
    rw [← ofReal_measureReal (s := F)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < η / 3)).mpr hN_prob
  have hev_V : ∀ᶠ T in atTop, P.real (V T ⁻¹' F) < η / 3 := by
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun T ↦ (P.map (V T)) F) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun T ↦ by
        rw [Measure.map_apply_of_aemeasurable (h5.forall_aemeasurable T) hF_closed.measurableSet]
        exact prob_le_one)
    filter_upwards [Filter.eventually_lt_of_limsup_lt (hlimsup_F.trans_lt hF_lt) hbdd] with T hT
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable (h5.forall_aemeasurable T)
      hF_closed.measurableSet]
    exact ENNReal.toReal_lt_of_lt_ofReal hT
  let δ : ℝ := min (1 / 8) (ε / (40 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hm2_lim : Tendsto (fun T : ℕ ↦ ((T - T / 2 : ℕ) : ℝ) / (T : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun T : ℕ ↦ ((T / 2 : ℕ) : ℝ) / (T : ℝ)) atTop (𝓝 (1 / 2)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      have hle1 : ((T / 2 : ℕ) : ℝ) * 2 ≤ (T : ℝ) := by exact_mod_cast Nat.div_mul_le_self T 2
      have hgt1 : (T : ℝ) < 2 * (((T / 2 : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ T (by decide)
      rw [Real.norm_eq_abs, abs_le]; constructor
      · rw [le_sub_iff_add_le]; field_simp [hT_pos.ne']; linarith
      · rw [sub_le_iff_le_add]; field_simp [hT_pos.ne']; linarith
    have heq : (fun T : ℕ ↦ 1 - ((T / 2 : ℕ) : ℝ) / (T : ℝ)) =ᶠ[atTop]
        fun T : ℕ ↦ ((T - T / 2 : ℕ) : ℝ) / (T : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      rw [Nat.cast_sub (Nat.div_le_self T 2), sub_div, div_self hT_pos.ne']
    convert (tendsto_const_nhds.sub h1).congr' heq; norm_num
  have h_ep1 := ep1_pullCount_stable_quarter hep1_meas hep1_law hep1_indep 0 hδ_pos
  have h_ep2 := ep2_pull_div_sub_tendsto_of_local hp2_bounds hp2_local hep1_meas hep1_law
    hep1_indep htape_meas hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U hδ_pos
  filter_upwards [hev_V,
    h_ep1.eventually (gt_mem_nhds (by positivity : 0 < η / 3)),
    h_ep2.eventually (gt_mem_nhds (by positivity : 0 < η / 3)),
    hm2_lim.eventually (Metric.ball_mem_nhds (1 / 2) hδ_pos),
    eventually_ge_atTop 4] with T hVT hP1 hP2 hm2T hT4
  have hδM : δ * M ≤ ε / 40 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
    hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  have hsub : {ω | ε ≤ dist (X T ω) (Ψ (V T ω))} ⊆ (V T ⁻¹' F) ∪
      {ω | δ ≤ |(pullCount ep1Act 0 (T / 2) ω : ℝ) / ((T : ℝ) / 4) - 1|} ∪
      {ω | δ ≤ |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
        (1 / 4 + p2 T ω / 2)|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, F, not_or, not_le] at hnot hω
    rcases hnot with ⟨⟨hVM, hr10⟩, hr0⟩
    rw [Real.dist_eq] at hm2T
    have hlt := batched_arm0_dist_lt (hσ 0) hM_pos hδ_pos (min_le_left _ _) hδM hε hp2_bounds
      T hT4 ω (V T ω) hVM rfl rfl rfl hr10 hr0 hm2T
    exact not_le_of_gt hlt hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))).trans_lt (by linarith)

/-- **Limiting distribution of `ε`-greedy ETC (`main.tex:1707`)**: weak convergence of the
standardized arm-0 empirical mean to `etcLimitRV eps`. -/
theorem etc_arm0_tendstoInDistribution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} {μ σ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) (hσ : ∀ a, 0 < σ a)
    (hσ_eq : σ 0 = σ 1) {ν : Fin 2 → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps2 : eps ≤ 2) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦
        √(pullCount (batchedAct (etcProb2 eps tape ep1Act) ep1Act U T) 0 T ω : ℝ) *
          (empMean tape (batchedAct (etcProb2 eps tape ep1Act) ep1Act U T) 0 T ω - μ 0) / σ 0)
      atTop (etcLimitRV eps) (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
  let pLim : ℝ × ℝ → ℝ := fun q ↦ if q.2 < q.1 then 1 - eps / 2 else eps / 2
  have hpLim_meas : Measurable pLim :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const measurable_const
  have hpLim_bd : ∀ q, pLim q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦ by
    dsimp [pLim]; split_ifs <;> constructor <;> linarith
  have hbase := tendstoInDistribution_batched_arm0 hσ hep1_meas hep1_law hep1_indep htape_meas
    htape_law htape_indep hmemLp hmean hvar hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U
    (measurable_etcProb2 eps htape_meas hep1_meas)
    (fun T ω ↦ etcProb2_mem_Icc heps0 heps2 _ _ T ω) (etcProb2_local eps tape ep1Act)
    hpLim_meas hpLim_bd (etc_joint3_tendstoInDistribution hμ hσ hσ_eq hep1_meas hep1_law
      hep1_indep htape_meas htape_law htape_indep hmemLp hmean hvar eps)
  let neg2Lin : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, -z.ofLp 2, z.ofLp 3]
      invFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, -z.ofLp 2, z.ofLp 3]
      left_inv := fun z ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let neg2 : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.ofBounds neg2Lin
      (fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [neg2Lin])
      (fun y ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [neg2Lin])
  let Y_plus : EuclideanSpace ℝ (Fin 4) → ℝ := fun z ↦
    let p := pLim (z.ofLp 0, z.ofLp 1)
    √((1 / 2) / (1 / 2 + p)) * z.ofLp 0 + √(p / (1 / 2 + p)) * z.ofLp 2
  have hY_meas : Measurable Y_plus := by
    have hc : ∀ i : Fin 4, Measurable fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp i :=
      fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
    have hp : Measurable fun z : EuclideanSpace ℝ (Fin 4) ↦ pLim (z.ofLp 0, z.ofLp 1) :=
      hpLim_meas.comp ((hc 0).prodMk (hc 1))
    exact ((Real.continuous_sqrt.measurable.comp
        (measurable_const.div (measurable_const.add hp))).mul (hc 0)).add
      ((Real.continuous_sqrt.measurable.comp (hp.div (measurable_const.add hp))).mul (hc 2))
  have hcomp_eq : Y_plus ∘ neg2 = etcLimitRV eps := by
    ext z
    have h0 : (neg2 z).ofLp 0 = z.ofLp 0 := rfl
    have h1 : (neg2 z).ofLp 1 = z.ofLp 1 := rfl
    have h2 : (neg2 z).ofLp 2 = -z.ofLp 2 := rfl
    simp only [Function.comp_apply, Y_plus, pLim, etcLimitRV_apply, h0, h1, h2]
    by_cases h : z.ofLp 1 < z.ofLp 0
    · simp only [h, ↓reduceIte]
      have ha1 : √((1 / 2) / (1 / 2 + (1 - eps / 2))) = √(1 / (3 - eps)) := by
        congr 1; rw [show (1 / 2 : ℝ) + (1 - eps / 2) = (3 - eps) / 2 by ring,
          div_div_eq_mul_div]; ring
      have ha2 : √((1 - eps / 2) / (1 / 2 + (1 - eps / 2))) =
          √(1 / (3 - eps)) * √(2 - eps) := by
        rw [← Real.sqrt_mul (div_nonneg zero_le_one (by linarith)), one_div_mul_eq_div]
        congr 1; rw [show (1 / 2 : ℝ) + (1 - eps / 2) = (3 - eps) / 2 by ring,
          div_div_eq_mul_div]; ring
      rw [ha1, ha2]; ring
    · simp only [h, ↓reduceIte]
      have ha1 : √((1 / 2) / (1 / 2 + eps / 2)) = √(1 / (1 + eps)) := by
        congr 1; rw [show (1 / 2 : ℝ) + eps / 2 = (1 + eps) / 2 by ring,
          div_div_eq_mul_div]; ring
      have ha2 : √((eps / 2) / (1 / 2 + eps / 2)) = √(1 / (1 + eps)) * √eps := by
        rw [← Real.sqrt_mul (div_nonneg zero_le_one (by linarith)), one_div_mul_eq_div]
        congr 1; rw [show (1 / 2 : ℝ) + eps / 2 = (1 + eps) / 2 by ring,
          div_div_eq_mul_div]; ring
      rw [ha1, ha2]; ring
  have hmap_eq : (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (etcLimitRV eps) =
      (stdGaussian (EuclideanSpace ℝ (Fin 4))).map Y_plus := by
    rw [← hcomp_eq, ← Measure.map_map hY_meas neg2.continuous.measurable, stdGaussian_map neg2]
  refine ⟨hbase.forall_aemeasurable, (measurable_etcLimitRV eps).aemeasurable, ?_⟩
  have heq : (⟨(stdGaussian (EuclideanSpace ℝ (Fin 4))).map (etcLimitRV eps), inferInstance⟩ :
      ProbabilityMeasure ℝ) =
      ⟨(stdGaussian (EuclideanSpace ℝ (Fin 4))).map Y_plus, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap_eq
  exact heq ▸ hbase.tendsto

/-- **Limiting distribution of batched UCB (`main.tex:1710`)**: weak convergence of the
standardized arm-0 empirical mean to `ucbLimitRV piMax`. -/
theorem ucb_arm0_tendstoInDistribution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} {μ σ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) (hσ : ∀ a, 0 < σ a)
    (hσ_eq : σ 0 = σ 1) {ν : Fin 2 → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {piMax : ℝ} (hpiMax0 : 0 ≤ piMax) (hpiMax1 : piMax ≤ 1) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦
        √(pullCount (batchedAct (batchedUCBProb2 piMax tape ep1Act) ep1Act U T) 0 T ω : ℝ) *
          (empMean tape (batchedAct (batchedUCBProb2 piMax tape ep1Act) ep1Act U T) 0 T ω -
            μ 0) / σ 0)
      atTop (ucbLimitRV piMax) (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
  let pLim : ℝ × ℝ → ℝ := fun q ↦ if q.2 < q.1 then piMax else 1 - piMax
  have hpLim_meas : Measurable pLim :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const measurable_const
  have hpLim_bd : ∀ q, pLim q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦ by
    dsimp [pLim]; split_ifs <;> constructor <;> linarith
  have hbase := tendstoInDistribution_batched_arm0 hσ hep1_meas hep1_law hep1_indep htape_meas
    htape_law htape_indep hmemLp hmean hvar hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U
    (measurable_batchedUCBProb2 piMax htape_meas hep1_meas)
    (fun T ω ↦ batchedUCBProb2_mem_Icc hpiMax0 hpiMax1 _ _ T ω)
    (batchedUCBProb2_local piMax tape ep1Act) hpLim_meas hpLim_bd
    (ucb_joint3_tendstoInDistribution hμ hσ hσ_eq hep1_meas hep1_law hep1_indep
      htape_meas htape_law htape_indep hmemLp hmean hvar piMax)
  refine hbase.congr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun z ↦ ?_)
  dsimp [pLim, ucbLimitRV]; split_ifs <;> ring_nf

/-- **Corrected limiting distribution of clipped batched Thompson sampling**: weak convergence of
the standardized arm-0 empirical mean to `thompsonLimitRV piMin piMax`. -/
theorem thompson_arm0_tendstoInDistribution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} {μ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) {ν : Fin 2 → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = 1)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {piMin piMax : ℝ} (h0 : 0 ≤ piMin) (hle : piMin ≤ piMax) (h1 : piMax ≤ 1) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦
        √(pullCount (batchedAct (thompsonProb2 piMin piMax tape ep1Act) ep1Act U T) 0 T ω : ℝ) *
          (empMean tape (batchedAct (thompsonProb2 piMin piMax tape ep1Act) ep1Act U T) 0 T ω -
            μ 0))
      atTop (thompsonLimitRV piMin piMax) (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
  let pLim : ℝ × ℝ → ℝ := fun q ↦
    max piMin (min piMax (cdf (gaussianReal 0 1) ((q.1 - q.2) / √2)))
  have hpLim_meas : Measurable pLim := measurable_const.max (measurable_const.min
    ((monotone_cdf (gaussianReal 0 1)).measurable.comp
      ((measurable_fst.sub measurable_snd).div_const √2)))
  have hpLim_bd : ∀ q, pLim q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦ by
    dsimp [pLim]; constructor
    · exact le_max_of_le_left h0
    · exact max_le (hle.trans h1) ((min_le_left _ _).trans h1)
  have hbase := tendstoInDistribution_batched_arm0 (σ := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    hep1_meas hep1_law hep1_indep htape_meas htape_law htape_indep hmemLp hmean
    (fun a ↦ by simpa using hvar a) hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U
    (measurable_thompsonProb2 piMin piMax htape_meas hep1_meas)
    (fun T ω ↦ thompsonProb2_mem_Icc h0 hle h1 _ _ T ω)
    (thompsonProb2_local piMin piMax tape ep1Act) hpLim_meas hpLim_bd
    (thompson_joint3_tendstoInDistribution hμ hep1_meas hep1_law hep1_indep htape_meas htape_law
      htape_indep hmemLp hmean hvar hle)
  exact hbase.congr (fun _ ↦ Eventually.of_forall fun _ ↦ div_one _)
    (Eventually.of_forall fun _ ↦ rfl)

end WeakConvergence

end Papers.arxiv_2511_18750
