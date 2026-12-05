module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, C. Yalçın Kaya,
   "Probability Density Estimation via Optimal Control", arXiv:2510.00835 (v1),
   https://arxiv.org/abs/2510.00835. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00835.TwoPointBVP

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2510_00835.Existence
import TauCeti.MeasureTheory.Measure.Real

/-!
# Source Discrepancies and Genuine-Carrier Counterexamples

Compiling genuine-carrier counterexamples for the five mathematical discrepancies identified in
Markus Hegland and C. Yalçın Kaya, *Probability Density Estimation via Optimal Control*
(`arXiv:2510.00835v1`, `densities.tex`), paired with the
sharp repaired formulations established in `Defs`, `MaximumPrinciple`, `Discretization`,
and `TwoPointBVP`.

## Main declarations

- **Factor-of-2 scaling between Problem `(P)` and `(OCP)` / Theorem 1**:
  `exists_constrainedProblemPSolution_not_isTPBVPSolution`,
  `exists_problemPSolution_midpointOne_not_isTPBVPSolution`.
- **Stage Hamiltonian & stage adjoint ODE**:
  `stageHamiltonian_deriv_ne_unscaled_stage_ode`, `unscaled_stageAdjoint_not_generalAdjoint`.
- **Asymptotic multiplier error**:
  `exists_optimal_sequence_remark3_counterexample`.
- **Converse failure of order reduction**:
  `reduced_ode_converse_counterexample_zero`,
  `exists_reduced_ode_converse_counterexample_midpointOne`.
- **Final stage step size formula (line 487)**:
  `paperLiteralLastStageStep`, `paperLiteralLastStageStep_def`,
  `paperLiteralLastStageStep_counterexample_uniformZero`,
  `paperLiteralLastStageStep_counterexample_thirdsTwo`.

## Source correspondence

- `densities.tex` (`arXiv:2510.00835v1`):
  - Section 1.1 (Problem `(P)`, lines 156–161), Section 2 (Problem `(OCP)`, lines 204–206), and
    Section 4 (`\label{theo:tpbvp}`, lines 348–359).
  - Section 3 (stage Hamiltonian, lines 249–252, and `\label{adjoint2}`, lines 273–275).
  - Section 4 (`\label{rem:gamma}`, line 401; `\label{theo:reduction}`, lines 410–423).
  - Section 5.1 (stage step sizes, line 487).

## Formalization notes

Formalization notes and counterexamples on `densities.tex`
(`arXiv:2510.00835v1`):
1. **Factor-of-2 scaling in Problem `(P)` vs `(OCP)` and `\label{theo:tpbvp}` (lines 156–161,
   204–206, 348–359)**: Problem `(P)` uses smoothness weight `α / n`, whereas Problem `(OCP)`
   uses `1 / α` beside `1 / 2`, corresponding to `α / 2` in `(P)`. Consequently, global minimizers
   of Problem `(P)` satisfy the TPBVP with parameter `2 * α` (jump `-1 / (2 * α)`,
   `isTPBVPSolution_repaired_of_isConstrainedProblemPSolution`,
   `isTPBVPSolution_repaired_of_isProblemPSolution`) rather than `α` (jump `-1 / α`).
2. **Stage Hamiltonian and `\label{adjoint2}` (lines 249–252, 273–276)**: The stage Hamiltonian
   and stage adjoint ODE omit the stage-duration factor `τ_i = t_i - t_{i-1}` and write `w(s)` in
   place of `w(t_{i-1} + s τ_i)`. Without `τ_i`, stagewise adjoints on any multi-sample grid
   (`n ≥ 1`) fail to concatenate to a solution of `(9d)` (`\label{adjoint2b}`, lines 317–322).
3. **Asymptotic multiplier error in `\label{rem:gamma}` (line 401)**: Uniform boundedness of
   `|∫₀¹ (v_n - w_n)|` does not imply `|γ_n - n / α| ≤ ε` for large `n` when `β ≠ 0`, because
   `γ_n - n / α = -β² ∫₀¹ (v_n - w_n)` remains `O(1)`; rather, the relative ratio `α * γ_n / n`
   converges to `1` (`tendsto_relativeGammaError`).
4. **Converse of order reduction in `\label{theo:reduction}` (lines 410–423)**: The squared
   first-order equation `\label{reduced}` together with `v̇(1) = 0` and the `C_i` recurrence does
   not imply `\label{tpbvp2}` without interior `C²` regularity, dense non-vanishing of `v̇`, and
   the prescribed jump sign `v̇(t_j⁺) = v̇(t_j⁻) - 1 / α`
   (`isTPBVPSolution_iff_reduced_of_nondegenerate`).
5. **Final stage step size formula (line 487)**: Writing `t_i - h_{m_i - 1}^i` for `m_i > 1`
   evaluates to `t_i - h` instead of `t_i - (t_{i-1} + (m_i - 1) h) = τ_i - (m_i - 1) h`,
   violating both `h_j^i ≤ h` and `∑_j h_j^i = τ_i` whenever `m_i > 2` or `t_{i-1} > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00835

open MeasureTheory Set Filter TopologicalSpace
open scoped BigOperators ENNReal Topology

/-! ### 1. Factor-of-2 Scaling Between Problem `(P)` and `(OCP)` / `\label{theo:tpbvp}` -/

/-- **Counterexample to literal `\label{theo:tpbvp}` for constrained Problem `(P)`**: for any
`0 < n`, `g : SampleGrid n`, `0 < α`, `β : ℝ`, and `w` continuous on `[0, 1]`, there exists a
global constrained minimizer `v ∈ W^{1,∞}(0, 1)` of Problem `(P)` (`IsConstrainedProblemPSolution`)
that does not satisfy `IsTPBVPSolution` with parameter `α` (since its interior slope jump at every
sample point is `-1 / (2 * α)` rather than `-1 / α`). -/
theorem exists_constrainedProblemPSolution_not_isTPBVPSolution {n : ℕ} (hn : 0 < n)
    (g : SampleGrid n) {α : ℝ} (hα : 0 < α) (β : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) :
    ∃ v : DensityW1Inf,
      IsConstrainedProblemPSolution g α β w v ∧
        ∀ (z : ℝ → ℝ) (γ : ℝ), ¬ IsTPBVPSolution g α β w z (evalAt v) γ := by
  obtain ⟨v, hv⟩ := exists_isConstrainedProblemPSolution hn g hα β hw
  refine ⟨v, hv, fun z γ htp ↦ ?_⟩
  obtain ⟨γ', htp'⟩ := isTPBVPSolution_repaired_of_isConstrainedProblemPSolution hn hα hw hv
  let j₀ : Fin n := ⟨0, hn⟩
  have hj1 := (isTPBVPSolution_iff.1 htp).2.2.2.2.2.2.2.2.2 j₀
  have hj2 := (isTPBVPSolution_iff.1 htp').2.2.2.2.2.2.2.2.2 j₀
  have hinv : 1 / α = 1 / (2 * α) := by linarith
  have hpos : 0 < 1 / α := div_pos zero_lt_one hα
  have hhalf : 1 / (2 * α) = (1 / 2) * (1 / α) := by ring
  linarith

/-- **Concrete 1-sample counterexample to literal `\label{theo:tpbvp}` for both constrained and
unconstrained Problem `(P)`**: on `SampleGrid.midpointOne` (`n = 1`, `t₁ = 1/2`) with `α = 1`,
`β = 0`, and `w = 0`, there exists `v ∈ W^{1,∞}(0, 1)` that simultaneously minimizes constrained
Problem `(P)` and unconstrained Problem `(P)` (`IsProblemPSolution`), yet fails `IsTPBVPSolution`
with `α = 1` for every `(z, γ)`. -/
theorem exists_problemPSolution_midpointOne_not_isTPBVPSolution :
    ∃ v : DensityW1Inf,
      IsConstrainedProblemPSolution SampleGrid.midpointOne 1 0 0 v ∧
        IsProblemPSolution SampleGrid.midpointOne 1 0 0 v ∧
        ∀ (z : ℝ → ℝ) (γ : ℝ),
          ¬ IsTPBVPSolution SampleGrid.midpointOne 1 0 0 z (evalAt v) γ := by
  obtain ⟨v, hv_con, hv_not⟩ :=
    exists_constrainedProblemPSolution_not_isTPBVPSolution Nat.one_pos SampleGrid.midpointOne
      zero_lt_one 0 continuousOn_const
  refine ⟨v, hv_con, ?_, hv_not⟩
  rw [isProblemPSolution_def]
  intro u
  let c : ℝ := Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt u t))
  let u₀ : DensityW1Inf := u - TauCeti.W1p.const c
  have hu₀_eval : evalAt u₀ = fun t ↦ evalAt u t - c := by
    ext t
    simp only [u₀, evalAt_sub, evalAt_const]
  have hu₀_unit : HasUnitExpIntegral (evalAt u₀) := by
    rw [hu₀_eval]
    exact hasUnitExpIntegral_sub_log_integral (intervalIntegrable_exp_evalAt u)
  have hu_eq : u = u₀ + TauCeti.W1p.const c := (sub_add_cancel u (TauCeti.W1p.const c)).symm
  rw [hu_eq, problemPObjective_add_const_of_beta_zero (Nat.succ_ne_zero 0)
    SampleGrid.midpointOne 1 0 u₀ c]
  exact ((isConstrainedProblemPSolution_def _ _ _ _ _).mp hv_con).2 u₀ hu₀_unit

/-! ### 2. Stage Hamiltonian and Stage Adjoint ODE -/

/-- **Counterexample to the unscaled stage Hamiltonian derivative**: on `SampleGrid.midpointOne`
(`τ₀ = 1/2`) with `β = 1` and `w(t) = t`, the partial derivative `∂H^{[0]}/∂x₂^{[0]}` of the
properly rescaled stage Hamiltonian `stageHamiltonian` at `(x₁, x₂, u, λ₀, λ₁, λ₂, s) =
(0, 0, 0, 1, 0, 0, 1/2)` is `-1/8` (`-τ₀ (0 - w(1/4)) = 1/8` for `-∂H^{[0]}/∂x₂^{[0]}`),
whereas omitting `τ₀` and evaluating `w(s)` gives `1/2`. -/
theorem stageHamiltonian_deriv_ne_unscaled_stage_ode :
    HasDerivAt
      (fun z ↦ stageHamiltonian SampleGrid.midpointOne 0 1 (fun t ↦ t) 0 z 0 1 0 0 (1 / 2))
      (-(1 / 8)) 0 ∧
    -((1 : ℝ) * (1 : ℝ) ^ 2 * ((0 : ℝ) - (1 / 2)) + 0 * Real.exp 0) = 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  have hd := hasDerivAt_stageHamiltonian_x2 SampleGrid.midpointOne 0 1 (fun t ↦ t) 0 0 0 1 0 0
    (1 / 2)
  refine hd.congr_deriv ?_
  have hdur : SampleGrid.midpointOne.stageDuration 0 = 1 / 2 := by
    rw [SampleGrid.stageDuration_def, SampleGrid.midpointOne_pts, SampleGrid.midpointOne_pts]
    norm_num
  have htime : SampleGrid.midpointOne.stageTime 0 (1 / 2) = 1 / 4 := by
    rw [SampleGrid.stageTime_def, hdur, SampleGrid.midpointOne_pts]
    norm_num
  rw [hdur, htime]
  norm_num

/-- **Counterexample to the unscaled stage adjoint ODE `\label{adjoint2}`**: on
`SampleGrid.midpointOne` (`n = 1`, `τ₀ = τ₁ = 1/2 ≠ 1`) with `α = 1`, `β = 0`, `w = 0`, and any
admissible `(OCP)` trajectory `(x₁, x₂, u)`, no stagewise adjoint `lam₂ : Fin 2 → DensityW1Inf`
satisfying the unscaled stage ODE `gradient (lam₂ i) = -(β² (x₂^{[i]} - w) + γ exp(x₂^{[i]}))`
together with the boundary and jump conditions can concatenate via `concatStages` to a solution
of the general adjoint ODE `(9d)`. -/
theorem unscaled_stageAdjoint_not_generalAdjoint
    {x₁ x₂ : DensityW1Inf} {u : DensityLInf} (hadm : IsOCPAdmissible x₁ x₂ u)
    {γ : ℝ} {lam₂ : Fin 2 → DensityW1Inf}
    (hode : ∀ i : Fin 2, ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      TauCeti.W1p.gradient (lam₂ i) s =
        -((0 : ℝ) ^ 2 * (evalAt (stageRescaleW1Inf SampleGrid.midpointOne i x₂) s - 0) +
          γ * Real.exp (evalAt (stageRescaleW1Inf SampleGrid.midpointOne i x₂) s)))
    (hbc : evalAt (lam₂ 0) 0 = 0 ∧ evalAt (lam₂ 1) 1 = 0)
    (hjmp : evalAt (lam₂ 1) 0 = evalAt (lam₂ 0) 1 + 1 / 1) :
    ¬ ∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain,
      HasDerivAt (concatStages SampleGrid.midpointOne lam₂)
        (-(1 : ℝ) * (0 : ℝ) ^ 2 * (evalAt x₂ t - 0) - γ * Real.exp (evalAt x₂ t)) t := by
  intro hgen_ode
  have hdur0 : SampleGrid.midpointOne.stageDuration 0 = 1 / 2 := by
    rw [SampleGrid.stageDuration_def, SampleGrid.midpointOne_pts, SampleGrid.midpointOne_pts]
    norm_num
  have hdur1 : SampleGrid.midpointOne.stageDuration 1 = 1 / 2 := by
    rw [SampleGrid.stageDuration_def, SampleGrid.midpointOne_pts, SampleGrid.midpointOne_pts]
    norm_num
  have htime0 : SampleGrid.midpointOne.stageTime 0 = fun s ↦ (1 / 2) * s + 0 := by
    ext s
    rw [SampleGrid.stageTime_def, hdur0, SampleGrid.midpointOne_pts]
    norm_num
    ring
  have htime1 : SampleGrid.midpointOne.stageTime 1 = fun s ↦ (1 / 2) * s + 1 / 2 := by
    ext s
    rw [SampleGrid.stageTime_def, hdur1, SampleGrid.midpointOne_pts]
    norm_num
    ring
  have hint_stage : ∀ i : Fin 2, evalAt (lam₂ i) 1 - evalAt (lam₂ i) 0 =
      -γ * ∫ s in (0 : ℝ)..1, Real.exp (evalAt x₂ (SampleGrid.midpointOne.stageTime i s)) := by
    intro i
    rw [← integral_gradient_eq_evalAt_sub (lam₂ i) (Set.left_mem_Icc.2 zero_le_one)
      (Set.right_mem_Icc.2 zero_le_one), ← intervalIntegral.integral_const_mul (-γ)]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : TauCeti.W1p.gradient (lam₂ i) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
        fun s ↦ (-γ) * Real.exp (evalAt x₂ (SampleGrid.midpointOne.stageTime i s)) := by
      rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [hode i, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
      rw [hs, evalAt_stageRescaleW1Inf SampleGrid.midpointOne i x₂ (Set.Ioo_subset_Icc_self hs_mem)]
      ring
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
    filter_upwards [hae] with s hs hs_mem
    exact hs (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs_mem)
  have hint0 := hint_stage 0
  have hint1 := hint_stage 1
  rw [htime0, intervalIntegral.integral_comp_mul_add (fun t ↦ Real.exp (evalAt x₂ t))
    (by norm_num : (1 / 2 : ℝ) ≠ 0) 0] at hint0
  rw [htime1, intervalIntegral.integral_comp_mul_add (fun t ↦ Real.exp (evalAt x₂ t))
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)] at hint1
  norm_num [smul_eq_mul] at hint0 hint1
  have hexp_int := intervalIntegrable_exp_evalAt x₂
  have hsum_exp : (∫ t in (0 : ℝ)..(1 / 2), Real.exp (evalAt x₂ t)) +
      (∫ t in (1 / 2 : ℝ)..1, Real.exp (evalAt x₂ t)) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hexp_int.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right (by norm_num)))
      (hexp_int.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left (by norm_num)))]
    exact hasUnitExpIntegral_iff.mp ((isOCPAdmissible_iff_evalAt x₁ x₂ u).1 hadm).2.1
  have hγ : γ = 1 / 2 := by
    have hcomb : (evalAt (lam₂ 0) 1 - evalAt (lam₂ 0) 0) +
        (evalAt (lam₂ 1) 1 - evalAt (lam₂ 1) 0) =
          -2 * γ * ((∫ t in (0 : ℝ)..(1 / 2), Real.exp (evalAt x₂ t)) +
            (∫ t in (1 / 2 : ℝ)..1, Real.exp (evalAt x₂ t))) := by
      rw [hint0, hint1]
      ring
    rw [hsum_exp, hbc.1, hbc.2, hjmp] at hcomb
    linarith
  have hqmp : MeasureTheory.QuasiMeasurePreserving
      (SampleGrid.midpointOne.stageCoord 0) volume volume := by
    have hsc : SampleGrid.midpointOne.stageCoord 0 = fun t ↦ 2 * t + 0 := by
      ext t
      rw [SampleGrid.stageCoord_def, hdur0, SampleGrid.midpointOne_pts]
      norm_num
      ring
    refine ⟨?_, ?_⟩
    · rw [hsc]; fun_prop
    · rw [hsc, TauCeti.map_volume_mul_add two_ne_zero 0]
      exact MeasureTheory.Measure.AbsolutelyContinuous.rfl.smul_left _
  have hstage_mem_of_mem : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      t ∈ Set.Ioo (SampleGrid.midpointOne.pts (0 : Fin 2).castSucc)
        (SampleGrid.midpointOne.pts (0 : Fin 2).succ) := by
    intro t ht_mem
    rw [SampleGrid.midpointOne_pts, SampleGrid.midpointOne_pts]
    norm_num
    exact ht_mem
  have hae_der0 : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)),
      HasDerivAt (evalAt (lam₂ 0)) (TauCeti.W1p.gradient (lam₂ 0)
        (SampleGrid.midpointOne.stageCoord 0 t)) (SampleGrid.midpointOne.stageCoord 0 t) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have h0 := ae_restrict_hasDerivAt_evalAt (lam₂ 0)
    change ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _ at h0
    rw [ae_restrict_iff' measurableSet_Ioo] at h0
    filter_upwards [hqmp.ae h0] with t ht ht_mem
    exact ht ((SampleGrid.midpointOne.stageCoord_mem_Ioo_iff 0 t).2 (hstage_mem_of_mem ht_mem))
  have hae_ode0 : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)),
      TauCeti.W1p.gradient (lam₂ 0) (SampleGrid.midpointOne.stageCoord 0 t) =
        -γ * Real.exp (evalAt x₂ t) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have h0 := hode 0
    change ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _ at h0
    rw [ae_restrict_iff' measurableSet_Ioo] at h0
    filter_upwards [hqmp.ae h0] with t ht ht_mem
    have hs_mem := (SampleGrid.midpointOne.stageCoord_mem_Ioo_iff 0 t).2 (hstage_mem_of_mem ht_mem)
    have hval := ht hs_mem
    rw [evalAt_stageRescaleW1Inf SampleGrid.midpointOne 0 x₂ (Set.Ioo_subset_Icc_self hs_mem),
      SampleGrid.midpointOne.stageTime_stageCoord] at hval
    linarith
  have hae_gen0 : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)),
      HasDerivAt (concatStages SampleGrid.midpointOne lam₂) (-γ * Real.exp (evalAt x₂ t)) t := by
    have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆ (densityDomain : Set ℝ) :=
      Set.Ioo_subset_Ioo_right (by norm_num)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hgen_ode] with t ht
    refine ht.congr_deriv ?_
    ring
  have hne : (ae (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)))).NeBot :=
    ae_restrict_neBot.2 (by simp)
  obtain ⟨t, ht_der, ht_ode, ht_gen, ht_mem⟩ :=
    (hae_der0.and (hae_ode0.and (hae_gen0.and (ae_restrict_mem measurableSet_Ioo)))).exists
  have heq : (evalAt (lam₂ 0) ∘ SampleGrid.midpointOne.stageCoord 0) =ᶠ[𝓝 t]
      concatStages SampleGrid.midpointOne lam₂ := by
    filter_upwards [isOpen_Ioo.mem_nhds (hstage_mem_of_mem ht_mem)] with r hr
    exact (concatStages_eq_evalAt_of_mem_Ioo SampleGrid.midpointOne lam₂ hr).symm
  have hd_comp :=
    (ht_der.comp t (SampleGrid.midpointOne.hasDerivAt_stageCoord 0 t)).congr_of_eventuallyEq
      heq.symm
  have huniq := hd_comp.unique ht_gen
  rw [ht_ode, hdur0, hγ] at huniq
  have hexp_pos := Real.exp_pos (evalAt x₂ t)
  linarith

/-! ### 3. Asymptotic Multiplier Error -/

private lemma exists_optimal_w_one (n : ℕ) :
    ∃ (x₁ x₂ : DensityW1Inf) (u : DensityLInf) (γ : ℝ),
      IsOCPSolution (SampleGrid.uniform n) 1 1 (fun _ ↦ 1) x₁ x₂ u ∧
      IsTPBVPSolution (SampleGrid.uniform n) 1 1 (fun _ ↦ 1) (evalAt x₁) (evalAt x₂) γ ∧
      (1 ≤ n → |∫ τ in (0 : ℝ)..1, (evalAt x₂ τ - 1)| ≤ 2 ∧ 1 ≤ |γ - (n : ℝ) / 1|) := by
  obtain ⟨v, hv_unit, hv_min⟩ :=
    exists_isH1OCPMinimizer (SampleGrid.uniform n) zero_lt_one 1 continuousOn_const
  obtain ⟨x₁, x₂, u, γ, lam₂, hx2_eq, hγ_eq, hgen, -⟩ :=
    exists_normalAdjoint_of_isH1OCPMinimizer (SampleGrid.uniform n) zero_lt_one 1
      continuousOn_const hv_unit hv_min
  have hadm : IsOCPAdmissible x₁ x₂ u := (isGeneralAdjointSystem_iff.1 hgen).1
  have hu : TauCeti.W1p.gradient x₂ = u := (isOCPAdmissible_iff_evalAt x₁ x₂ u).1 hadm |>.2.2
  have hsol : IsOCPSolution (SampleGrid.uniform n) 1 1 (fun _ ↦ 1) x₁ x₂ u := by
    rw [isOCPSolution_def]
    refine ⟨hadm, fun y₁ y₂ q hy ↦ ?_⟩
    obtain ⟨-, hy_unit, hq⟩ := (isOCPAdmissible_iff_evalAt y₁ y₂ q).1 hy
    have hy2_unit : HasUnitExpIntegral (evalAt2 (toW12 y₂)) :=
      hasUnitExpIntegral_iff.2 (by
        simpa only [evalAt2_toW12] using hasUnitExpIntegral_iff.1 hy_unit)
    have hopt2 := hv_min (toW12 y₂) hy2_unit
    rw [← hx2_eq, ocpObjective2_toW12, ocpObjective2_toW12, hu, hq] at hopt2
    exact hopt2
  have heval_eq : (fun τ ↦ evalAt x₂ τ - 1) = fun τ ↦ evalAt2 v τ - 1 := by
    ext τ
    rw [← evalAt2_toW12 x₂ τ, hx2_eq]
  obtain ⟨γ', htp'⟩ := isTPBVPSolution_of_isOCPSolution zero_lt_one continuousOn_const hsol
  have hγ_eq' : γ' = γ := by
    rw [gamma_eq_of_isTPBVPSolution htp' continuousOn_const, hγ_eq, heval_eq]
  have htp : IsTPBVPSolution (SampleGrid.uniform n) 1 1 (fun _ ↦ 1) (evalAt x₁) (evalAt x₂) γ :=
    hγ_eq' ▸ htp'
  refine ⟨x₁, x₂, u, γ, hsol, htp, fun hn ↦ ?_⟩
  obtain ⟨-, -, hge1, hle2⟩ := uniform_minimizer_bounds_of_w_one hn hv_unit hv_min
  rw [heval_eq]
  refine ⟨hle2, ?_⟩
  have hdiff : γ - (n : ℝ) / 1 = -(∫ τ in (0 : ℝ)..1, (evalAt2 v τ - 1)) := by
    rw [hγ_eq]
    ring
  rw [hdiff, abs_neg]
  exact hge1

/-- **Counterexample to absolute asymptotic error in `\label{rem:gamma}`**: along the sequence of
global optimal `(OCP)` and TPBVP solutions on `SampleGrid.uniform n` with `α = 1`, `β = 1`, and
`w = 1`, the integral `|∫₀¹ (v_n - w)|` is uniformly bounded by `2` for all `n ≥ 1`, yet
`1 ≤ |γ_n - n / α|` for every `n ≥ 1` (refuting `|γ_n - n / α| ≤ ε` for small `ε > 0`), while
the relative ratio `α * γ_n / n` converges to `1`. -/
theorem exists_optimal_sequence_remark3_counterexample :
    ∃ (x₁ x₂ : ℕ → DensityW1Inf) (u : ℕ → DensityLInf) (γ : ℕ → ℝ),
      (∀ n : ℕ, IsOCPSolution (SampleGrid.uniform n) 1 1 (fun _ ↦ 1) (x₁ n) (x₂ n) (u n)) ∧
      (∀ n : ℕ, IsTPBVPSolution (SampleGrid.uniform n) 1 1 (fun _ ↦ 1)
        (evalAt (x₁ n)) (evalAt (x₂ n)) (γ n)) ∧
      (∀ n : ℕ, 1 ≤ n → |∫ τ in (0 : ℝ)..1, (evalAt (x₂ n) τ - 1)| ≤ 2) ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ |γ n - (n : ℝ) / 1|) ∧
      ¬ (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, |γ n - (n : ℝ) / 1| ≤ ε) ∧
      Filter.Tendsto (fun n : ℕ ↦ 1 * γ n / (n : ℝ)) Filter.atTop (𝓝 1) := by
  let x₁ : ℕ → DensityW1Inf := fun n ↦ (exists_optimal_w_one n).choose
  let x₂ : ℕ → DensityW1Inf := fun n ↦ (exists_optimal_w_one n).choose_spec.choose
  let u : ℕ → DensityLInf := fun n ↦ (exists_optimal_w_one n).choose_spec.choose_spec.choose
  let γ : ℕ → ℝ := fun n ↦ (exists_optimal_w_one n).choose_spec.choose_spec.choose_spec.choose
  have hspec : ∀ n : ℕ,
      IsOCPSolution (SampleGrid.uniform n) 1 1 (fun _ ↦ 1) (x₁ n) (x₂ n) (u n) ∧
      IsTPBVPSolution (SampleGrid.uniform n) 1 1 (fun _ ↦ 1)
        (evalAt (x₁ n)) (evalAt (x₂ n)) (γ n) ∧
      (1 ≤ n → |∫ τ in (0 : ℝ)..1, (evalAt (x₂ n) τ - 1)| ≤ 2 ∧
        1 ≤ |γ n - (n : ℝ) / 1|) :=
    fun n ↦ (exists_optimal_w_one n).choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨x₁, x₂, u, γ, fun n ↦ (hspec n).1, fun n ↦ (hspec n).2.1,
    fun n hn ↦ ((hspec n).2.2 hn).1, fun n hn ↦ ((hspec n).2.2 hn).2, ?_, ?_⟩
  · intro hall
    obtain ⟨N, hN⟩ := hall (1 / 2) (by norm_num)
    have hge1 := ((hspec (max N 1)).2.2 (le_max_right N 1)).2
    have hle := hN (max N 1) (le_max_left N 1)
    linarith
  · exact tendsto_relativeGammaError (g := SampleGrid.uniform) zero_lt_one
      (fun n ↦ (hspec n).2.1) (fun _ ↦ continuousOn_const)
      ⟨1, 2, fun n hn ↦ ((hspec n).2.2 hn).1⟩

/-! ### 4. Converse Failure of Order Reduction -/

/-- **Counterexample 4a to the converse of `\label{theo:reduction}` (`n = 0` stationary
solution)**: for `SampleGrid.uniform 0`, `α = 1`, `β = 0`, `w = 0`, `z = id`, `v = 0`, and `γ = 1`,
both `(tpbvp1)` and the reduced first-order equation `\label{reduced}` with `v̇(1) = 0` hold
identically, yet `(z, v, γ)` fails `IsTPBVPSolution` because `v̈(t) = 0 ≠ 1 = exp(0)`. -/
theorem reduced_ode_converse_counterexample_zero :
    ContinuousOn (id : ℝ → ℝ) (Set.Icc 0 1) ∧
    ContinuousOn (0 : ℝ → ℝ) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (id : ℝ → ℝ) (Real.exp ((0 : ℝ → ℝ) t)) (Set.Icc 0 1) t) ∧
    (id : ℝ → ℝ) 0 = 0 ∧ (id : ℝ → ℝ) 1 = 1 ∧
    (∀ i : Fin 1, ∀ t ∈ Set.Ico ((SampleGrid.uniform 0).pts i.castSucc)
      ((SampleGrid.uniform 0).pts i.succ),
      (rightDeriv (0 : ℝ → ℝ) t) ^ 2 =
        (0 : ℝ) ^ 2 * ((0 : ℝ → ℝ) t) ^ 2 + 2 * (1 : ℝ) * Real.exp ((0 : ℝ → ℝ) t) +
          orderReductionConst (SampleGrid.uniform 0) 1 0 1 0 i) ∧
    leftDeriv (0 : ℝ → ℝ) 1 = 0 ∧
    ¬ IsTPBVPSolution (SampleGrid.uniform 0) 1 0 0 id 0 1 := by
  have hr0 : ∀ t : ℝ, rightDeriv (0 : ℝ → ℝ) t = 0 := fun t ↦ by
    rw [rightDeriv_def]
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)
  have hl1 : leftDeriv (0 : ℝ → ℝ) 1 = 0 := by
    rw [leftDeriv_def]
    exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)
  refine ⟨continuousOn_id, continuousOn_const, fun t _ ↦ ?_, rfl, rfl, ?_, hl1, ?_⟩
  · simpa only [Pi.zero_apply, Real.exp_zero] using (hasDerivAt_id t).hasDerivWithinAt
  · intro i t _
    rw [Fin.eq_zero i, orderReductionConst_zero, hr0 t]
    simp only [Pi.zero_apply, Real.exp_zero]
    ring
  · intro htp
    have ht_mem : (1 / 2 : ℝ) ∈ Set.Ioo ((SampleGrid.uniform 0).pts (0 : Fin 1).castSucc)
        ((SampleGrid.uniform 0).pts (0 : Fin 1).succ) := by
      rw [Fin.castSucc_zero, SampleGrid.pts_zero_eq, show (0 : Fin 1).succ = Fin.last 1 from rfl,
        SampleGrid.pts_last_eq]
      norm_num
    have hd := (isTPBVPSolution_iff.1 htp).2.2.2.2.2.2.1 0 (1 / 2) ht_mem
    have hderiv0 : deriv (0 : ℝ → ℝ) = 0 := by
      ext s
      exact (hasDerivAt_const s (0 : ℝ)).deriv
    rw [hderiv0] at hd
    have huniq := hd.unique (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ))
    simp only [Pi.zero_apply, Real.exp_zero] at huniq
    norm_num at huniq

/-- **Counterexample 4b to the converse of `\label{theo:reduction}` (`n = 1` sign-flip solution)**:
on `SampleGrid.midpointOne` (`n = 1`, `t₁ = 1/2`) with `β = 0` and `w = 0`, there exist `α > 0`,
`γ : ℝ`, and continuous functions `z, v : ℝ → ℝ` satisfying `(tpbvp1)`, both boundary conditions
`v̇(0⁺) = 0` and `v̇(1⁻) = 0`, and the reduced-order equation `\label{reduced}` with the paper's
constants `orderReductionConst`, yet having the opposite interior derivative jump
`v̇(t₁⁺) = v̇(t₁⁻) + 1 / α` and failing `IsTPBVPSolution`. -/
theorem exists_reduced_ode_converse_counterexample_midpointOne :
    ∃ (α γ : ℝ) (z v : ℝ → ℝ),
      0 < α ∧
      ContinuousOn z (Set.Icc 0 1) ∧ ContinuousOn v (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt z (Real.exp (v t)) (Set.Icc 0 1) t) ∧
      z 0 = 0 ∧ z 1 = 1 ∧
      rightDeriv v 0 = 0 ∧ leftDeriv v 1 = 0 ∧
      (∀ i : Fin 2, ∀ t ∈ Set.Ico (SampleGrid.midpointOne.pts i.castSucc)
        (SampleGrid.midpointOne.pts i.succ),
        (rightDeriv v t) ^ 2 =
          (0 : ℝ) ^ 2 * (v t) ^ 2 + 2 * γ * Real.exp (v t) +
            orderReductionConst SampleGrid.midpointOne α 0 γ v i) ∧
      rightDeriv v (SampleGrid.midpointOne.samplePt 0) =
        leftDeriv v (SampleGrid.midpointOne.samplePt 0) + 1 / α ∧
      ¬ IsTPBVPSolution SampleGrid.midpointOne α 0 0 z v γ := by
  classical
  let c_half : ℝ := -2 * Real.log (Real.cosh (1 / 2))
  let g_rhs : ℝ → ℝ := fun t ↦ -2 * Real.log (Real.cosh (1 - t))
  let v₀ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then c_half else g_rhs t
  have hv₀_le : ∀ {t : ℝ}, t ≤ 1 / 2 → v₀ t = c_half :=
    fun ht ↦ ite_eq_left ht
  have hv₀_ge : ∀ {t : ℝ}, 1 / 2 ≤ t → v₀ t = g_rhs t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hgt
    · rw [hv₀_le le_rfl]
      dsimp [c_half, g_rhs]
      norm_num
    · exact ite_eq_right (not_le.2 hgt)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g_rhs (2 * Real.sinh (1 - t) / Real.cosh (1 - t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.cosh (1 - s)) (Real.sinh (1 - t) * (-1)) t :=
      (Real.hasDerivAt_cosh (1 - t)).comp t h1
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.cosh (1 - s)))
        ((Real.sinh (1 - t) * (-1)) / Real.cosh (1 - t)) t :=
      h2.log (Real.cosh_pos (1 - t)).ne'
    refine (h3.const_mul (-2)).congr_deriv ?_
    ring
  have hg_cont : Continuous g_rhs :=
    continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.sub continuous_id)).log
      fun t ↦ (Real.cosh_pos (1 - t)).ne')
  have hv₀_cont : Continuous v₀ :=
    continuous_if_le continuous_id continuous_const continuousOn_const hg_cont.continuousOn
      (by intro t ht; rw [ht]; dsimp [c_half, g_rhs]; norm_num)
  have hv₀_lhalf : leftDeriv v₀ (1 / 2) = 0 := by
    rw [leftDeriv_def]
    have heq : v₀ =ᶠ[𝓝[Set.Iic (1 / 2 : ℝ)] (1 / 2)] fun _ ↦ c_half := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hv₀_le hs
    rw [heq.derivWithin_eq (hv₀_le le_rfl)]
    exact (hasDerivAt_const (1 / 2 : ℝ) c_half).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Iic _)
  have hv₀_r0 : rightDeriv v₀ 0 = 0 := by
    rw [rightDeriv_def]
    have heq : v₀ =ᶠ[𝓝[Set.Ici (0 : ℝ)] 0] fun _ ↦ c_half := by
      filter_upwards [Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      exact hv₀_le hs.2
    rw [heq.derivWithin_eq (hv₀_le (by norm_num))]
    exact (hasDerivAt_const (0 : ℝ) c_half).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hv₀_rhalf : rightDeriv v₀ (1 / 2) = 2 * Real.sinh (1 / 2) / Real.cosh (1 / 2) := by
    rw [rightDeriv_def]
    have heq : v₀ =ᶠ[𝓝[Set.Ici (1 / 2 : ℝ)] (1 / 2)] g_rhs := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hv₀_ge hs
    rw [heq.derivWithin_eq (hv₀_ge le_rfl)]
    have hd := (hg_deriv (1 / 2)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (1 / 2))
    rw [hd]
    norm_num
  have hv₀_l1 : leftDeriv v₀ 1 = 0 := by
    rw [leftDeriv_def]
    have heq : v₀ =ᶠ[𝓝[Set.Iic (1 : ℝ)] 1] g_rhs := by
      filter_upwards [Icc_mem_nhdsLE (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
      exact hv₀_ge hs.1
    rw [heq.derivWithin_eq (hv₀_ge (by norm_num))]
    have hd := (hg_deriv 1).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)
    rw [hd]
    simp
  have hv₀_r_left : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), rightDeriv v₀ t = 0 := by
    intro t ht
    rw [rightDeriv_def]
    have heq : v₀ =ᶠ[𝓝[Set.Ici t] t] fun _ ↦ c_half := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with s hs
      exact hv₀_le hs.le
    rw [heq.derivWithin_eq (hv₀_le ht.2.le)]
    exact (hasDerivAt_const t c_half).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)
  have hv₀_r_right : ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1,
      rightDeriv v₀ t = 2 * Real.sinh (1 - t) / Real.cosh (1 - t) := by
    intro t ht
    rw [rightDeriv_def]
    have heq : v₀ =ᶠ[𝓝[Set.Ici t] t] g_rhs := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hv₀_ge (ht.1.trans hs)
    rw [heq.derivWithin_eq (hv₀_ge ht.1)]
    exact (hg_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)
  let Iexp : ℝ := ∫ τ in (0 : ℝ)..1, Real.exp (v₀ τ)
  have hexp_v₀_cont : Continuous (fun τ ↦ Real.exp (v₀ τ)) := Real.continuous_exp.comp hv₀_cont
  have hIexp_pos : 0 < Iexp := by
    dsimp only [Iexp]
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (MeasureTheory.integral_pos_iff_support_of_nonneg (fun τ ↦ (Real.exp_pos _).le)
      (hexp_v₀_cont.intervalIntegrable 0 1).1).mpr ?_
    have hsup : Function.support (fun τ ↦ Real.exp (v₀ τ)) = Set.univ := by
      ext τ
      simp [(Real.exp_pos _).ne']
    simp [hsup]
  let k : ℝ := -Real.log Iexp
  let v : ℝ → ℝ := fun t ↦ v₀ t + k
  let z : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, Real.exp (v τ)
  let α : ℝ := Real.cosh (1 / 2) / (2 * Real.sinh (1 / 2))
  let γ : ℝ := -2 * Real.exp (-k)
  have hsinh_pos : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.2 (by norm_num)
  have hα_pos : 0 < α := div_pos (Real.cosh_pos _) (mul_pos two_pos hsinh_pos)
  have hright_v : ∀ t : ℝ, rightDeriv v t = rightDeriv v₀ t := fun t ↦ by
    simp only [v, rightDeriv_def, derivWithin_add_const]
  have hleft_v : ∀ t : ℝ, leftDeriv v t = leftDeriv v₀ t := fun t ↦ by
    simp only [v, leftDeriv_def, derivWithin_add_const]
  have hexp_v_cont : Continuous (fun τ ↦ Real.exp (v τ)) :=
    Real.continuous_exp.comp (hv₀_cont.add continuous_const)
  have hunit : HasUnitExpIntegral v := by
    have hv_sub : v = fun t ↦ v₀ t - Real.log Iexp := by
      ext t
      dsimp [v, k]
      ring
    rw [hv_sub]
    exact hasUnitExpIntegral_sub_log_integral (hexp_v₀_cont.intervalIntegrable 0 1)
  have hexp_neg2log : ∀ x : ℝ,
      Real.exp (-2 * Real.log (Real.cosh x) + k) = (Real.cosh x ^ 2)⁻¹ * Real.exp k := by
    intro x
    have h1 : -2 * Real.log (Real.cosh x) + k = -((2 : ℕ) * Real.log (Real.cosh x)) + k := by
      push_cast
      ring
    rw [h1, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (Real.cosh_pos x)]
  have hC0 : orderReductionConst SampleGrid.midpointOne α 0 γ v 0 =
      4 / Real.cosh (1 / 2) ^ 2 := by
    rw [orderReductionConst_zero]
    have hv0_eq : v 0 = -2 * Real.log (Real.cosh (1 / 2)) + k := by
      dsimp [v]
      rw [hv₀_le (by norm_num)]
    rw [hv0_eq, hexp_neg2log]
    dsimp [γ]
    have hk_cancel : Real.exp (-k) * Real.exp k = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc -(0 : ℝ) ^ 2 * (-2 * Real.log (Real.cosh (1 / 2)) + k) ^ 2 -
          2 * (-2 * Real.exp (-k)) * ((Real.cosh (1 / 2) ^ 2)⁻¹ * Real.exp k)
        = 4 * (Real.exp (-k) * Real.exp k) / Real.cosh (1 / 2) ^ 2 := by ring
      _ = 4 / Real.cosh (1 / 2) ^ 2 := by rw [hk_cancel, mul_one]
  have hC1 : orderReductionConst SampleGrid.midpointOne α 0 γ v 1 = 4 := by
    change orderReductionConst SampleGrid.midpointOne α 0 γ v (0 : Fin 1).succ = 4
    rw [orderReductionConst_succ, Fin.castSucc_zero, hC0, SampleGrid.midpointOne_samplePt,
      hleft_v, hv₀_lhalf]
    have hinv_α : 1 / α = 2 * Real.sinh (1 / 2) / Real.cosh (1 / 2) := by
      dsimp [α]
      field_simp
    have hcosh_ne : Real.cosh (1 / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hid := Real.cosh_sq_sub_sinh_sq (1 / 2)
    rw [mul_zero, sub_zero, show (1 : ℝ) / α ^ 2 = (1 / α) ^ 2 by ring, hinv_α]
    field_simp [hcosh_ne]
    linarith
  refine ⟨α, γ, z, v, hα_pos, ?_, (hv₀_cont.add continuous_const).continuousOn, fun t _ ↦ ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (intervalIntegral.continuous_primitive
      (fun a b ↦ hexp_v_cont.intervalIntegrable a b) 0).continuousOn
  · exact (intervalIntegral.integral_hasDerivAt_right (hexp_v_cont.intervalIntegrable 0 t)
      (hexp_v_cont.stronglyMeasurableAtFilter volume (nhds t))
      hexp_v_cont.continuousAt).hasDerivWithinAt
  · dsimp [z]
    exact intervalIntegral.integral_same
  · dsimp [z]
    exact hasUnitExpIntegral_iff.mp hunit
  · rw [hright_v, hv₀_r0]
  · rw [hleft_v, hv₀_l1]
  · intro i t ht
    rcases i with ⟨_ | _ | i, hi⟩
    · change t ∈ Set.Ico (SampleGrid.midpointOne.pts (0 : Fin 2).castSucc)
          (SampleGrid.midpointOne.pts (0 : Fin 2).succ) at ht
      have ht' : t ∈ Set.Ico (0 : ℝ) (1 / 2) := by
        rw [SampleGrid.midpointOne_pts, SampleGrid.midpointOne_pts] at ht
        norm_num at ht
        exact ht
      change (rightDeriv v t) ^ 2 =
        (0 : ℝ) ^ 2 * (v t) ^ 2 + 2 * γ * Real.exp (v t) +
          orderReductionConst SampleGrid.midpointOne α 0 γ v 0
      have hvt : v t = v 0 := by
        dsimp [v]
        rw [hv₀_le ht'.2.le, hv₀_le (by norm_num)]
      rw [hright_v, hv₀_r_left t ht', hC0, hvt]
      have hv0_eq : v 0 = -2 * Real.log (Real.cosh (1 / 2)) + k := by
        dsimp [v]
        rw [hv₀_le (by norm_num)]
      rw [hv0_eq, hexp_neg2log]
      dsimp [γ]
      have hk_cancel : Real.exp (-k) * Real.exp k = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hcosh_ne : Real.cosh (1 / 2) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp [hcosh_ne]
      linear_combination 4 * hk_cancel
    · change t ∈ Set.Ico (SampleGrid.midpointOne.pts (1 : Fin 2).castSucc)
          (SampleGrid.midpointOne.pts (1 : Fin 2).succ) at ht
      have ht' : t ∈ Set.Ico (1 / 2 : ℝ) 1 := by
        rw [SampleGrid.midpointOne_pts, SampleGrid.midpointOne_pts] at ht
        norm_num at ht
        exact ht
      change (rightDeriv v t) ^ 2 =
        (0 : ℝ) ^ 2 * (v t) ^ 2 + 2 * γ * Real.exp (v t) +
          orderReductionConst SampleGrid.midpointOne α 0 γ v 1
      have hvt : v t = -2 * Real.log (Real.cosh (1 - t)) + k := by
        dsimp [v]
        rw [hv₀_ge ht'.1]
      rw [hright_v, hv₀_r_right t ht', hC1, hvt, hexp_neg2log]
      dsimp [γ]
      have hk_cancel : Real.exp (-k) * Real.exp k = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hcosh_ne : Real.cosh (1 - t) ≠ 0 := (Real.cosh_pos (1 - t)).ne'
      have hid := Real.cosh_sq_sub_sinh_sq (1 - t)
      field_simp [hcosh_ne]
      linear_combination -4 * hid + 4 * hk_cancel
    · omega
  · rw [SampleGrid.midpointOne_samplePt, hright_v, hleft_v, hv₀_rhalf, hv₀_lhalf, zero_add]
    dsimp [α]
    field_simp
  · intro htp
    have hjmp := (isTPBVPSolution_iff.1 htp).2.2.2.2.2.2.2.2.2 0
    rw [SampleGrid.midpointOne_samplePt, hright_v, hleft_v, hv₀_rhalf, hv₀_lhalf, zero_sub] at hjmp
    have hrh_pos : 0 < 2 * Real.sinh (1 / 2) / Real.cosh (1 / 2) :=
      div_pos (mul_pos two_pos hsinh_pos) (Real.cosh_pos _)
    have hinv_pos : 0 < 1 / α := div_pos zero_lt_one hα_pos
    linarith

/-! ### 5. Final Stage Step Size Formula (Line 487) -/

/-- Literal formula from line 487 of `densities.tex` (`t_i - h_{m_i - 1}^i` when `m_i > 1`, where
`h_{m_i - 1}^i = h`) for the final step size in stage `i`. -/
@[expose] def paperLiteralLastStageStep {n : ℕ} (g : SampleGrid n) (h : ℝ) (i : Fin (n + 1)) :
    ℝ :=
  g.pts i.succ - h

theorem paperLiteralLastStageStep_def {n : ℕ} (g : SampleGrid n) (h : ℝ) (i : Fin (n + 1)) :
    paperLiteralLastStageStep g h i = g.pts i.succ - h := rfl

/-- **Counterexample to the final stage step size formula (line 487) on `[0, 1]`**: for
`g = SampleGrid.uniform 0` (`t₀ = 0, t₁ = 1`) and `h = 2/5`, stage `0` has `m₁ = 3 > 1` steps,
and the literal formula `t₁ - h = 3/5` exceeds `h = 2/5` while making the stage step sizes sum
to `7/5 ≠ 1 = τ₁`, whereas the repaired `stageStepSize` gives `1/5 ≤ 2/5` summing to `1`. -/
theorem paperLiteralLastStageStep_counterexample_uniformZero :
    let g := SampleGrid.uniform 0
    let h : ℝ := 2 / 5
    stageSteps g h 0 = 3 ∧
    h < paperLiteralLastStageStep g h 0 ∧
    (2 * h + paperLiteralLastStageStep g h 0 ≠ g.stageDuration 0) ∧
    stageStepSize g h 0 ⟨2, by
      have hm : stageSteps g h 0 = 3 := by
        rw [stageSteps_def, SampleGrid.uniform_stageDuration]
        norm_num
        exact Nat.ceil_eq_iff (by norm_num) |>.2 ⟨by norm_num, by norm_num⟩
      omega⟩ = 1 / 5 ∧
    ∑ j : Fin (stageSteps g h 0), stageStepSize g h 0 j = g.stageDuration 0 := by
  intro g h
  have hdur : g.stageDuration 0 = 1 := by
    rw [SampleGrid.uniform_stageDuration]
    norm_num
  have hm : stageSteps g h 0 = 3 := by
    rw [stageSteps_def, hdur]
    dsimp [h]
    norm_num
    exact (Nat.ceil_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have hlit : paperLiteralLastStageStep g h 0 = 3 / 5 := by
    rw [paperLiteralLastStageStep_def]
    dsimp [g, h]
    norm_num
  refine ⟨hm, ?_, ?_, ?_, sum_stageStepSize_eq_stageDuration g (by norm_num) 0⟩
  · rw [hlit]; dsimp [h]; norm_num
  · rw [hlit, hdur]; dsimp [h]; norm_num
  · simp only [stageStepSize_def, hm]
    split_ifs with hlt
    · omega
    · rw [hdur]
      dsimp [h]
      norm_num

/-- **Multi-stage counterexample to the final stage step size formula (line 487)**: for
`g = SampleGrid.thirdsTwo` (`n = 2`, stage `1` on `[1/3, 2/3]` with `τ₂ = 1/3`) and `h = 1/5`,
stage `1` has `m₂ = 2 > 1` steps, and the literal formula `t₂ - h = 7/15` exceeds `h = 1/5` while
making the stage step sizes sum to `2/3 ≠ 1/3 = τ₂`, whereas `stageStepSize` gives `2/15 ≤ 1/5`
summing to `1/3`. -/
theorem paperLiteralLastStageStep_counterexample_thirdsTwo :
    let g := SampleGrid.thirdsTwo
    let h : ℝ := 1 / 5
    stageSteps g h 1 = 2 ∧
    h < paperLiteralLastStageStep g h 1 ∧
    (h + paperLiteralLastStageStep g h 1 ≠ g.stageDuration 1) ∧
    stageStepSize g h 1 ⟨1, by
      have hm : stageSteps g h 1 = 2 := by
        rw [stageSteps_def, SampleGrid.stageDuration_def, SampleGrid.thirdsTwo_pts,
          SampleGrid.thirdsTwo_pts]
        norm_num
        exact (Nat.ceil_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
      omega⟩ = 2 / 15 ∧
    ∑ j : Fin (stageSteps g h 1), stageStepSize g h 1 j = g.stageDuration 1 := by
  intro g h
  have hdur : g.stageDuration 1 = 1 / 3 := by
    dsimp [g]
    rw [SampleGrid.stageDuration_def, SampleGrid.thirdsTwo_pts, SampleGrid.thirdsTwo_pts]
    norm_num
  have hm : stageSteps g h 1 = 2 := by
    rw [stageSteps_def, hdur]
    dsimp [h]
    norm_num
    exact (Nat.ceil_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have hlit : paperLiteralLastStageStep g h 1 = 7 / 15 := by
    rw [paperLiteralLastStageStep_def]
    dsimp [g, h]
    rw [SampleGrid.thirdsTwo_pts]
    norm_num
  refine ⟨hm, ?_, ?_, ?_, sum_stageStepSize_eq_stageDuration g (by norm_num) 1⟩
  · rw [hlit]; dsimp [h]; norm_num
  · rw [hlit, hdur]; dsimp [h]; norm_num
  · simp only [stageStepSize_def, hm]
    split_ifs with hlt
    · omega
    · rw [hdur]
      dsimp [h]
      norm_num

end Papers.arxiv_2510_00835
