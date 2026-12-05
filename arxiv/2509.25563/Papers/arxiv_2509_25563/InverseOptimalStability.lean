module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Velimir Todorovski, Miroslav
   Krstić, "Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization",
   arXiv:2509.25563, https://arxiv.org/abs/2509.25563v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25563.InverseOptimal
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Strict Lyapunov Decay, Stability, Global Existence, and Cost Optimality (Theorem 1)

This module formalizes the stability, global trajectory existence, asymptotic convergence, and
horizon cost optimality results of Theorem 1 (`\label{thrm:IOC}`, Eqs. `(9)`–`(10)`) of Kim,
Todorovski, and Krstić (*Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization*,
`arXiv:2509.25563v1`) under standard Lean axioms:

- **Strict Lyapunov decay**: `theorem1_opt_lieDeriv_neg` for $(v^*, \omega^*)$ (Eq. `(9)`),
  exact dissipation identity `theorem1_stab_lieDeriv_eq` ($\dot{V}(\Xi) = -l(\Xi)$), and
  `theorem1_stab_lieDeriv_neg` for $(v, \omega)$ (Eq. `(10)`).
- **Lyapunov stability, Global Asymptotic Stability, and global existence on
  $\{\rho > 0\} \times \mathbb{R}^2$**: forward invariance of $\{\rho > 0\}$, monotone Lyapunov
  decay $V(\Xi(t)) \le V(\Xi(0))$, explicit Lyapunov stability, canonical
  `ODE.IsLyapunovStableOn` / `ODE.IsAsympStableOn` stability, global convergence
  $\Xi(t) \to 0$ as $t \to \infty$, and global forward trajectory existence
  (`desingularized_feedback_lyapunov_stable`, `desingularized_feedback_gas`,
  `desingularized_feedback_exists_global_solution`, `theorem1_opt_gas`, `theorem1_stab_gas`,
  `theorem1_opt_isLyapunovStableOn`, `theorem1_opt_isAsympStableOn`,
  `theorem1_stab_isLyapunovStableOn`, `theorem1_stab_isAsympStableOn`,
  `theorem1_opt_exists_global_solution`, `theorem1_stab_exists_global_solution`).
- **Finite- and infinite-horizon cost optimality**: `theorem1_finite_horizon_optimality`,
  `theorem1_opt_finite_horizon_cost`, `theorem1_infinite_horizon_optimality`, and
  `theorem1_opt_infinite_horizon_cost`.
-/

@[expose] public section

namespace Papers.arxiv_2509_25563

open MeasureTheory Set Filter Topology

private theorem mul_sign_self_stab (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private theorem hasDerivWithinAt_globalCLF_comp_polar {Ξ : ℝ → PolarState} {v ω : ℝ → ℝ}
    {S : Set ℝ} {t : ℝ} (hρ : rho (Ξ t) ≠ 0)
    (hΞ : HasDerivWithinAt Ξ (polarUnicycleRhs (Ξ t) (v t) (ω t)) S t) :
    HasDerivWithinAt (fun s ↦ globalCLF (Ξ s))
      (lieDerivBarG1 (Ξ t) * (v t / rho (Ξ t)) + lieDerivG2 (Ξ t) * ω t) S t := by
  have hΞ' : HasDerivWithinAt Ξ (desingularizedRhs (Ξ t) (v t / rho (Ξ t)) (ω t)) S t :=
    hΞ.congr_deriv (polarUnicycleRhs_eq_desingularizedRhs hρ (v t) (ω t))
  refine ((hasFDerivAt_globalCLF (Ξ t)).comp_hasDerivWithinAt t hΞ').congr_deriv ?_
  rw [desingularizedRhs_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    lieDerivBarG1_def, lieDerivG2_def]
  ring

/-! ### Strict Lyapunov Decay (Theorem 1, Eqs. `(9)`–`(10)`) -/

/-- **Theorem 1 (Strict Lyapunov decay for $(v^*, \omega^*)$)**: for every $\Xi \neq 0$ with
$\rho(\Xi) \ge 0$, $L_{\bar{g}_1}V(\Xi) u_1^*(\Xi) + L_{g_2}V(\Xi) \omega^*(\Xi) < 0$. -/
theorem theorem1_opt_lieDeriv_neg {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) (hΞ : Ξ ≠ 0) :
    lieDerivBarG1 Ξ * iocOptScaledVel a₁ η₁' ε₁ Ξ +
      lieDerivG2 Ξ * iocOptSteerRate a₂ η₂' ε₂ Ξ < 0 := by
  have hn1 : 0 ≤ ε₁ Ξ * |lieDerivBarG1 Ξ| * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) :=
    mul_nonneg (mul_nonneg (hε₁ Ξ hρ).le (abs_nonneg _)) (derivInv_nonneg h₁ _)
  have hn2 : 0 ≤ ε₂ Ξ * |lieDerivG2 Ξ| * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) :=
    mul_nonneg (mul_nonneg (hε₂ Ξ hρ).le (abs_nonneg _)) (derivInv_nonneg h₂ _)
  have hnot0 : ¬(lieDerivBarG1 Ξ = 0 ∧ lieDerivG2 Ξ = 0) :=
    mt (lieDeriv_eq_zero_iff Ξ).mp hΞ
  rw [lieDerivBarG1_mul_iocOptScaledVel, lieDerivG2_mul_iocOptSteerRate]
  by_cases hg1 : lieDerivBarG1 Ξ = 0
  · have hg2 : lieDerivG2 Ξ ≠ 0 := fun h ↦ hnot0 ⟨hg1, h⟩
    have hr2 : 0 < ε₂ Ξ * |lieDerivG2 Ξ| := mul_pos (hε₂ Ξ hρ) (abs_pos.mpr hg2)
    have hp2 : 0 < ε₂ Ξ * |lieDerivG2 Ξ| * derivInv a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) :=
      mul_pos hr2 ((derivInv_pos_iff h₂ _).mpr hr2)
    linarith
  · have hr1 : 0 < ε₁ Ξ * |lieDerivBarG1 Ξ| := mul_pos (hε₁ Ξ hρ) (abs_pos.mpr hg1)
    have hp1 : 0 < ε₁ Ξ * |lieDerivBarG1 Ξ| * derivInv a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) :=
      mul_pos hr1 ((derivInv_pos_iff h₁ _).mpr hr1)
    linarith

/-- Exact Lyapunov dissipation identity for the stabilizing controller `(v, ω)` (Eq. `(10)`):
$\dot{V}(\Xi) = -l(\Xi)$ for $\rho(\Xi) \ge 0$. -/
theorem theorem1_stab_lieDeriv_eq {a₁ a₂ : EReal} {η₁' η₂' : ℝ → ℝ}
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 ≤ ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 ≤ ε₂ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) :
    lieDerivBarG1 Ξ * iocStabScaledVel a₁ η₁' ε₁ Ξ +
      lieDerivG2 Ξ * iocStabSteerRate a₂ η₂' ε₂ Ξ =
      -iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ Ξ := by
  have heq1 : lieDerivBarG1 Ξ * iocStabScaledVel a₁ η₁' ε₁ Ξ =
      -legendreTransform a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|) := by
    rw [iocStabScaledVel_def,
      ← mul_legendreQuot_eq a₁ η₁' (mul_nonneg (hε₁ Ξ hρ) (abs_nonneg _))]
    have := mul_sign_self_stab (lieDerivBarG1 Ξ)
    linear_combination (-ε₁ Ξ * legendreQuot a₁ η₁' (ε₁ Ξ * |lieDerivBarG1 Ξ|)) * this
  have heq2 : lieDerivG2 Ξ * iocStabSteerRate a₂ η₂' ε₂ Ξ =
      -legendreTransform a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|) := by
    rw [iocStabSteerRate_def,
      ← mul_legendreQuot_eq a₂ η₂' (mul_nonneg (hε₂ Ξ hρ) (abs_nonneg _))]
    have := mul_sign_self_stab (lieDerivG2 Ξ)
    linear_combination (-ε₂ Ξ * legendreQuot a₂ η₂' (ε₂ Ξ * |lieDerivG2 Ξ|)) * this
  rw [heq1, heq2, iocStateCost_def]; ring

/-- **Theorem 1 (Strict Lyapunov decay for $(v, \omega)$)**: for every $\Xi \neq 0$ with
$\rho(\Xi) \ge 0$, $L_{\bar{g}_1}V(\Xi) u_1(\Xi) + L_{g_2}V(\Xi) \omega(\Xi) < 0$. -/
theorem theorem1_stab_lieDeriv_neg {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x) {Ξ : PolarState} (hρ : 0 ≤ rho Ξ) (hΞ : Ξ ≠ 0) :
    lieDerivBarG1 Ξ * iocStabScaledVel a₁ η₁' ε₁ Ξ +
      lieDerivG2 Ξ * iocStabSteerRate a₂ η₂' ε₂ Ξ < 0 := by
  rw [theorem1_stab_lieDeriv_eq (fun x hx ↦ (hε₁ x hx).le) (fun x hx ↦ (hε₂ x hx).le) hρ]
  have hpos : 0 < iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂ Ξ :=
    lt_of_le_of_ne (iocStateCost_nonneg h₁ h₂ ε₁ ε₂ Ξ)
      (Ne.symm (mt (iocStateCost_eq_zero_iff h₁ h₂ hε₁ hε₂ hρ).mp hΞ))
  linarith

/-! ### Lyapunov Stability and Global Asymptotic Stability on $\{\rho > 0\} \times \mathbb{R}^2$ -/

private theorem rho_pos_of_desingularized_within {u₁ u₂ : PolarState → ℝ}
    (hu₁ : ContinuousOn u₁ {x | 0 ≤ rho x})
    {Ξ : ℝ → PolarState} (hcΞ : ContinuousOn Ξ (Ici 0)) (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, 0 < rho (Ξ t) →
      HasDerivWithinAt Ξ (desingularizedRhs (Ξ t) (u₁ (Ξ t)) (u₂ (Ξ t))) (Ici 0) t) :
    ∀ t ≥ 0, 0 < rho (Ξ t) := by
  by_contra hnot; push Not at hnot
  obtain ⟨T₀, hT₀_ge, hT₀_le⟩ := hnot
  let S : Set ℝ := Ici (0 : ℝ) ∩ (fun t ↦ rho (Ξ t)) ⁻¹' Iic 0
  have hS_ne : S.Nonempty := ⟨T₀, hT₀_ge, hT₀_le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  set t₁ := sInf S
  have ht₁_nonneg : 0 ≤ t₁ := le_csInf hS_ne fun _ ht ↦ ht.1
  have hρ_cont : ContinuousOn (fun t ↦ rho (Ξ t)) (Ici 0) :=
    continuous_rho.continuousOn.comp hcΞ (mapsTo_univ _ _)
  have ht₁_le : rho (Ξ t₁) ≤ 0 := by
    have hcl : IsClosed S := hρ_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    exact (hcl.csInf_mem hS_ne hS_bdd).2
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁_nonneg with h0 | hpos
    · rw [← h0] at ht₁_le; linarith
    · exact hpos
  have hρ_on : ∀ t ∈ Ico 0 t₁, 0 < rho (Ξ t) := by
    intro t ht; by_contra hle; push Not at hle
    exact (not_lt_of_ge (csInf_le hS_bdd ⟨ht.1, hle⟩)) ht.2
  have ht₁_nonneg_rho : 0 ≤ rho (Ξ t₁) := by
    let seq : ℕ → ℝ := fun n ↦ t₁ - t₁ / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ico 0 t₁ := fun n ↦ by
      have hpos_div : 0 < t₁ / ((n : ℝ) + 2) := div_pos ht₁_pos (by positivity)
      have hlt_t1 : t₁ / ((n : ℝ) + 2) < t₁ :=
        div_lt_self ht₁_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith⟩
    have hseq_tendsto : Tendsto seq atTop (𝓝 t₁) := by
      have hdiv : Tendsto (fun n : ℕ ↦ t₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.sub hdiv
    have htend : Tendsto (fun n ↦ rho (Ξ (seq n))) atTop (𝓝 (rho (Ξ t₁))) :=
      (hρ_cont t₁ ht₁_nonneg).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
          (Filter.Eventually.of_forall fun n ↦ (hseq_mem n).1))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun n ↦ (hρ_on (seq n) (hseq_mem n)).le)
  have hmaps_Icc : MapsTo Ξ (Icc 0 t₁) {x | 0 ≤ rho x} := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact ht₁_nonneg_rho
    · exact (hρ_on t ⟨ht.1, hlt⟩).le
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₁)).exists_bound_of_continuousOn
    ((hu₁.mul (Real.continuous_cos.comp continuous_gamma).continuousOn).comp
      (hcΞ.mono Icc_subset_Ici_self) hmaps_Icc)
  set M := max 1 (M₀ + 1)
  let f : ℝ → ℝ := fun t ↦ rho (Ξ t) * Real.exp (M * t)
  have hf_mono : MonotoneOn f (Icc 0 t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
      ((hρ_cont.mono Icc_subset_Ici_self).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have hdΞ : HasDerivAt Ξ (desingularizedRhs (Ξ t) (u₁ (Ξ t)) (u₂ (Ξ t))) t :=
        (hΞ t ht.1.le (hρ_on t ⟨ht.1.le, ht.2⟩)).hasDerivAt (Ici_mem_nhds ht.1)
      have hdρ := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt).comp_hasDerivAt t
        hdΞ
      have hde : HasDerivAt (fun s ↦ Real.exp (M * s)) (Real.exp (M * t) * M) t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul M).exp
      exact (hdρ.mul hde).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have hdΞ : HasDerivAt Ξ (desingularizedRhs (Ξ t) (u₁ (Ξ t)) (u₂ (Ξ t))) t :=
        (hΞ t ht.1.le (hρ_on t ⟨ht.1.le, ht.2⟩)).hasDerivAt (Ici_mem_nhds ht.1)
      have hdρ : HasDerivAt (fun s ↦ rho (Ξ s))
          (-rho (Ξ t) * u₁ (Ξ t) * Real.cos (gamma (Ξ t))) t := by
        have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt).comp_hasDerivAt t
          hdΞ
        refine hd.congr_deriv ?_
        change rho (desingularizedRhs (Ξ t) (u₁ (Ξ t)) (u₂ (Ξ t))) = _
        rw [rho_desingularizedRhs]; ring
      have hde : HasDerivAt (fun s ↦ Real.exp (M * s)) (Real.exp (M * t) * M) t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul M).exp
      have hdf : HasDerivAt f
          ((-rho (Ξ t) * u₁ (Ξ t) * Real.cos (gamma (Ξ t))) * Real.exp (M * t) +
            rho (Ξ t) * (Real.exp (M * t) * M)) t := hdρ.mul hde
      rw [hdf.deriv]
      have hρt : 0 ≤ rho (Ξ t) := (hρ_on t ⟨ht.1.le, ht.2⟩).le
      have hbound : u₁ (Ξ t) * Real.cos (gamma (Ξ t)) ≤ M := by
        have hm := hM₀ t ⟨ht.1.le, ht.2.le⟩
        simp only [Function.comp_apply, Pi.mul_apply, Real.norm_eq_abs] at hm
        linarith [le_abs_self (u₁ (Ξ t) * Real.cos (gamma (Ξ t))),
          le_max_right (1 : ℝ) (M₀ + 1)]
      have hfac : 0 ≤ rho (Ξ t) * (M - u₁ (Ξ t) * Real.cos (gamma (Ξ t))) * Real.exp (M * t) :=
        mul_nonneg (mul_nonneg hρt (by linarith)) (Real.exp_pos _).le
      linarith
  have hf0_le : f 0 ≤ f t₁ := hf_mono ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
  have hf0_pos : 0 < f 0 := by simp [f, hρ0]
  have hft1_le : f t₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht₁_le (Real.exp_pos _).le
  linarith

private theorem desingularized_feedback_inv_and_decay {u₁ u₂ W : PolarState → ℝ}
    (hu₁ : ContinuousOn u₁ {x | 0 ≤ rho x})
    (hW_nonneg : ∀ x, 0 ≤ rho x → 0 ≤ W x)
    (hlyap : ∀ x, 0 ≤ rho x → lieDerivBarG1 x * u₁ x + lieDerivG2 x * u₂ x = -W x)
    {Ξ : ℝ → PolarState} (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (polarUnicycleRhs (Ξ t) (rho (Ξ t) * u₁ (Ξ t)) (u₂ (Ξ t))) (Ici 0) t) :
    (∀ t ≥ 0, 0 < rho (Ξ t)) ∧ (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF (Ξ 0)) := by
  have hcΞ : ContinuousOn Ξ (Ici 0) := fun t ht ↦ (hΞ t ht).continuousWithinAt
  have hρ_pos : ∀ t ≥ 0, 0 < rho (Ξ t) :=
    rho_pos_of_desingularized_within hu₁ hcΞ hρ0 fun t ht hρt ↦
      (hΞ t ht).congr_deriv
        (by rw [polarUnicycleRhs_eq_desingularizedRhs hρt.ne', mul_div_cancel_left₀ _ hρt.ne'])
  have hV_deriv : ∀ t > 0, HasDerivAt (fun s ↦ globalCLF (Ξ s)) (-W (Ξ t)) t := by
    intro t ht
    have hdΞ : HasDerivAt Ξ
        (polarUnicycleRhs (Ξ t) (rho (Ξ t) * u₁ (Ξ t)) (u₂ (Ξ t))) t :=
      (hΞ t ht.le).hasDerivAt (Ici_mem_nhds ht)
    refine (hasDerivAt_globalCLF_comp_polar
      (v := fun s ↦ rho (Ξ s) * u₁ (Ξ s)) (ω := fun s ↦ u₂ (Ξ s))
      (hρ_pos t ht.le).ne' hdΞ).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ (hρ_pos t ht.le).ne', hlyap (Ξ t) (hρ_pos t ht.le).le]
  have hV_anti : AntitoneOn (fun t ↦ globalCLF (Ξ t)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_globalCLF.continuousOn.comp hcΞ (mapsTo_univ _ _))
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hV_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hV_deriv t ht).deriv]
        linarith [hW_nonneg (Ξ t) (hρ_pos t ht.le).le])
  exact ⟨hρ_pos, fun t ht ↦ hV_anti self_mem_Ici ht ht⟩

/-- **Explicit Lyapunov stability on $\{\rho > 0\} \times \mathbb{R}^2$**: under any continuous
desingularized feedback $(v, \omega) = (\rho u_1(\Xi), u_2(\Xi))$ with nonnegative Lyapunov
dissipation $-W(\Xi) \le 0$ on $\{\rho \ge 0\}$, for every $\varepsilon > 0$ there exists
$\delta > 0$ such that any forward trajectory initialized in $\{\rho > 0\}$ with
$\|\Xi(0)\| < \delta$ satisfies $\|\Xi(t)\| < \varepsilon$ for all $t \ge 0$. -/
theorem desingularized_feedback_lyapunov_stable {u₁ u₂ W : PolarState → ℝ}
    (hu₁ : ContinuousOn u₁ {x | 0 ≤ rho x})
    (hW_nonneg : ∀ x, 0 ≤ rho x → 0 ≤ W x)
    (hlyap : ∀ x, 0 ≤ rho x → lieDerivBarG1 x * u₁ x + lieDerivG2 x * u₂ x = -W x) :
    ∀ ε > 0, ∃ δ > 0, ∀ {Ξ : ℝ → PolarState}, 0 < rho (Ξ 0) →
      (∀ t ≥ 0, HasDerivWithinAt Ξ
        (polarUnicycleRhs (Ξ t) (rho (Ξ t) * u₁ (Ξ t)) (u₂ (Ξ t))) (Ici 0) t) →
      ‖Ξ 0‖ < δ → ∀ t ≥ 0, ‖Ξ t‖ < ε := by
  intro ε hε
  refine ⟨ε / 3, by positivity, fun {Ξ} hρ0 hΞ hnorm0 t ht ↦ ?_⟩
  have hV_le := (desingularized_feedback_inv_and_decay hu₁ hW_nonneg hlyap hρ0 hΞ).2 t ht
  have h1 : (1 / 3 : ℝ) * ‖Ξ t‖ ^ 2 ≤ globalCLF (Ξ t) := one_third_norm_sq_le_globalCLF (Ξ t)
  have h2 : globalCLF (Ξ 0) ≤ 3 * ‖Ξ 0‖ ^ 2 := globalCLF_le_three_mul_norm_sq (Ξ 0)
  have h3 : ‖Ξ 0‖ ^ 2 < (ε / 3) ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (Ξ 0)]) hnorm0
  have hsq : ‖Ξ t‖ ^ 2 < ε ^ 2 := by linarith
  exact (abs_lt_of_sq_lt_sq' hsq hε.le).2

/-- **Global Asymptotic Stability engine on $\{\rho > 0\} \times \mathbb{R}^2$**: any continuous
desingularized feedback $(v, \omega) = (\rho u_1(\Xi), u_2(\Xi))$ with strict positive-definite
Lyapunov dissipation $-W(\Xi)$ on $\{\rho \ge 0\}$ preserves $\{\rho > 0\}$, decreases
$V(\Xi(t))$ monotonically, and drives $\Xi(t) \to 0$ as $t \to \infty$. -/
theorem desingularized_feedback_gas {u₁ u₂ W : PolarState → ℝ}
    (hu₁ : ContinuousOn u₁ {x | 0 ≤ rho x}) (hu₂ : ContinuousOn u₂ {x | 0 ≤ rho x})
    (hW_cont : ContinuousOn W {x | 0 ≤ rho x}) (hW_nonneg : ∀ x, 0 ≤ rho x → 0 ≤ W x)
    (hW_zero : ∀ x, 0 ≤ rho x → (W x = 0 ↔ x = 0))
    (hlyap : ∀ x, 0 ≤ rho x → lieDerivBarG1 x * u₁ x + lieDerivG2 x * u₂ x = -W x)
    {Ξ : ℝ → PolarState} (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (polarUnicycleRhs (Ξ t) (rho (Ξ t) * u₁ (Ξ t)) (u₂ (Ξ t))) (Ici 0) t) :
    (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
    (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF (Ξ 0)) ∧
    Tendsto Ξ atTop (𝓝 0) := by
  have hcΞ : ContinuousOn Ξ (Ici 0) := fun t ht ↦ (hΞ t ht).continuousWithinAt
  obtain ⟨hρ_pos, hV_le⟩ := desingularized_feedback_inv_and_decay hu₁ hW_nonneg hlyap hρ0 hΞ
  have hV_deriv : ∀ t > 0, HasDerivAt (fun s ↦ globalCLF (Ξ s)) (-W (Ξ t)) t := by
    intro t ht
    have hdΞ : HasDerivAt Ξ
        (polarUnicycleRhs (Ξ t) (rho (Ξ t) * u₁ (Ξ t)) (u₂ (Ξ t))) t :=
      (hΞ t ht.le).hasDerivAt (Ici_mem_nhds ht)
    refine (hasDerivAt_globalCLF_comp_polar
      (v := fun s ↦ rho (Ξ s) * u₁ (Ξ s)) (ω := fun s ↦ u₂ (Ξ s))
      (hρ_pos t ht.le).ne' hdΞ).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ (hρ_pos t ht.le).ne', hlyap (Ξ t) (hρ_pos t ht.le).le]
  have hV_anti : AntitoneOn (fun t ↦ globalCLF (Ξ t)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_globalCLF.continuousOn.comp hcΞ (mapsTo_univ _ _))
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hV_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hV_deriv t ht).deriv]
        linarith [hW_nonneg (Ξ t) (hρ_pos t ht.le).le])
  refine ⟨hρ_pos, hV_le, ?_⟩
  rw [Metric.tendsto_atTop]
  by_contra hnot_conv; push Not at hnot_conv
  obtain ⟨ε, hε, hfreq⟩ := hnot_conv
  choose next hnext_ge hnext_dist using hfreq
  have hnext_far : ∀ N : ℝ, ε ≤ ‖Ξ (next N)‖ := fun N ↦ by
    simpa [dist_zero_right] using hnext_dist N
  let t : ℕ → ℝ := Nat.rec (next 1) (fun _ prev ↦ next (prev + 1))
  have ht_one : ∀ k, 1 ≤ t k := by
    intro k; induction k with
    | zero => exact hnext_ge 1
    | succ k ih => exact le_trans (by linarith) (hnext_ge (t k + 1))
  have ht_nonneg : ∀ k, 0 ≤ t k := fun k ↦ le_trans zero_le_one (ht_one k)
  have ht_step : ∀ k, t k + 1 ≤ t (k + 1) := fun k ↦ hnext_ge (t k + 1)
  have ht_far : ∀ k, ε ≤ ‖Ξ (t k)‖ := by
    intro k; induction k with
    | zero => exact hnext_far 1
    | succ k _ => exact hnext_far (t k + 1)
  set R : ℝ := 3 * ‖Ξ 0‖ + 1
  have hΞ_ball : ∀ s ≥ 0, Ξ s ∈ Metric.closedBall (0 : PolarState) R := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := one_third_norm_sq_le_globalCLF (Ξ s)
    have h2 := hV_le s hs
    have h3 := globalCLF_le_three_mul_norm_sq (Ξ 0)
    nlinarith [norm_nonneg (Ξ s), norm_nonneg (Ξ 0)]
  have h_dv1_cont : Continuous desingularizedVecField1 := by
    have heq : desingularizedVecField1 = fun x ↦
        (-rho x * Real.cos (gamma x)) • mkPolarState 1 0 0 +
        Real.sin (gamma x) • mkPolarState 0 1 1 := by
      funext x
      rw [polarState_ext_iff, desingularizedVecField1_def]
      exact ⟨by simp [-neg_smul], by simp [-neg_smul], by simp [-neg_smul]⟩
    rw [heq]
    exact ((continuous_rho.neg.mul (Real.continuous_cos.comp continuous_gamma)).smul
      continuous_const).add ((Real.continuous_sin.comp continuous_gamma).smul continuous_const)
  have hD_closed : IsClosed {x : PolarState | 0 ≤ rho x} :=
    isClosed_le continuous_const continuous_rho
  have hB_comp : IsCompact (Metric.closedBall (0 : PolarState) R ∩ {x : PolarState | 0 ≤ rho x}) :=
    (isCompact_closedBall (0 : PolarState) R).inter_right hD_closed
  obtain ⟨L₀, hL₀⟩ := hB_comp.exists_bound_of_continuousOn
    (((hu₁.smul h_dv1_cont.continuousOn).add (hu₂.smul continuousOn_const)).mono inter_subset_right)
  set L : ℝ := max 1 L₀
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hΞ_lip : ∀ s₁ ≥ 0, ∀ s₂ ≥ 0, s₁ ≤ s₂ → ‖Ξ s₂ - Ξ s₁‖ ≤ L * (s₂ - s₁) := by
    intro s₁ hs₁ s₂ _ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hlip_ioo : ∀ u ∈ Ioo s₁ s₂, ∀ v ∈ Ioo s₁ s₂, u ≤ v → ‖Ξ v - Ξ u‖ ≤ L * (v - u) := by
        intro u hu v hv huv
        have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s (hs : s ∈ interior (Ioo s₁ s₂)) ↦ by
            rw [interior_Ioo] at hs
            exact (hΞ s (le_trans hs₁ hs.1.le)).mono
              (interior_subset.trans fun _ hz ↦ le_trans hs₁ hz.1.le))
          (fun s (hs : s ∈ interior (Ioo s₁ s₂)) ↦ by
            rw [interior_Ioo] at hs
            have hs0 : 0 ≤ s := le_trans hs₁ hs.1.le
            rw [polarUnicycleRhs_eq_desingularizedRhs (hρ_pos s hs0).ne',
              mul_div_cancel_left₀ _ (hρ_pos s hs0).ne', desingularizedRhs_def]
            exact le_trans (hL₀ (Ξ s) ⟨hΞ_ball s hs0, (hρ_pos s hs0).le⟩) (le_max_right 1 L₀))
          (convex_Ioo s₁ s₂).interior (by rw [interior_Ioo]; exact hu)
          (by rw [interior_Ioo]; exact hv)
        rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at h1
      let seq : ℕ → ℝ := fun n ↦ (s₂ - s₁) / ((n : ℝ) + 3)
      have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ div_pos (sub_pos.mpr hlt) (by positivity)
      have hseq_half : ∀ n : ℕ, seq n < (s₂ - s₁) / 2 := fun n ↦ by
        dsimp only [seq]
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [sub_pos.mpr hlt, (Nat.cast_nonneg (α := ℝ) n)]
      have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hbound_n : ∀ n : ℕ, ‖Ξ (s₂ - seq n) - Ξ (s₁ + seq n)‖ ≤
          L * ((s₂ - seq n) - (s₁ + seq n)) := fun n ↦
        hlip_ioo (s₁ + seq n) ⟨by linarith [hseq_pos n], by linarith [hseq_half n]⟩
          (s₂ - seq n) ⟨by linarith [hseq_half n], by linarith [hseq_pos n]⟩
          (by linarith [hseq_half n])
      have hlim_lhs : Tendsto (fun n ↦ ‖Ξ (s₂ - seq n) - Ξ (s₁ + seq n)‖) atTop
          (𝓝 ‖Ξ s₂ - Ξ s₁‖) := by
        have h1 : Tendsto (fun n ↦ s₂ - seq n) atTop (𝓝 s₂) := by
          simpa using tendsto_const_nhds.sub hseq_tendsto
        have h2 : Tendsto (fun n ↦ s₁ + seq n) atTop (𝓝 s₁) := by
          simpa using tendsto_const_nhds.add hseq_tendsto
        have hc1 : ContinuousWithinAt Ξ (Ici 0) s₂ := hcΞ s₂ (le_trans hs₁ hlt.le)
        have hc2 : ContinuousWithinAt Ξ (Ici 0) s₁ := hcΞ s₁ hs₁
        have ht1 : Tendsto (fun n ↦ Ξ (s₂ - seq n)) atTop (𝓝 (Ξ s₂)) :=
          hc1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
            (Filter.Eventually.of_forall fun n ↦ by
              change 0 ≤ s₂ - seq n; linarith [hs₁, hlt, hseq_half n]))
        have ht2 : Tendsto (fun n ↦ Ξ (s₁ + seq n)) atTop (𝓝 (Ξ s₁)) :=
          hc2.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2
            (Filter.Eventually.of_forall fun n ↦ by
              change 0 ≤ s₁ + seq n; linarith [hs₁, hseq_pos n]))
        exact (ht1.sub ht2).norm
      have hlim_rhs : Tendsto (fun n ↦ L * ((s₂ - seq n) - (s₁ + seq n))) atTop
          (𝓝 (L * (s₂ - s₁))) := by
        have h1 : Tendsto (fun n ↦ (s₂ - seq n) - (s₁ + seq n)) atTop (𝓝 (s₂ - s₁)) := by
          simpa using
            (tendsto_const_nhds.sub hseq_tendsto).sub (tendsto_const_nhds.add hseq_tendsto)
        exact tendsto_const_nhds.mul h1
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hbound_n)
  let K : Set PolarState := {x | 0 ≤ rho x ∧ ε / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hK_comp : IsCompact K := by
    have hK_eq : K =
        (Metric.closedBall (0 : PolarState) R ∩ {x : PolarState | 0 ≤ rho x}) ∩
          {x | ε / 2 ≤ ‖x‖} := by
      ext x; simp only [K, mem_inter_iff, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq]
      tauto
    rw [hK_eq]
    exact hB_comp.inter_right (isClosed_le continuous_const continuous_norm)
  have hK_ne : K.Nonempty :=
    ⟨Ξ (t 0), (hρ_pos (t 0) (ht_nonneg 0)).le, by linarith [ht_far 0], by
      have hm := hΞ_ball (t 0) (ht_nonneg 0)
      rwa [Metric.mem_closedBall, dist_zero_right] at hm⟩
  obtain ⟨xₘ, hxₘ_mem, hxₘ_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (hW_cont.mono fun _ hx ↦ hx.1)
  have hm_pos : 0 < W xₘ := by
    refine lt_of_le_of_ne (hW_nonneg xₘ hxₘ_mem.1) (Ne.symm fun hz ↦ ?_)
    have hx0 : xₘ = 0 := (hW_zero xₘ hxₘ_mem.1).mp hz
    rw [hx0] at hxₘ_mem
    simp only [K, mem_ofPred_eq, norm_zero] at hxₘ_mem
    linarith [hxₘ_mem.2.1]
  set δ : ℝ := min 1 (ε / (2 * L))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hdrop : ∀ k : ℕ, W xₘ * δ ≤ globalCLF (Ξ (t k)) - globalCLF (Ξ (t k + δ)) := by
    intro k
    have hseg : uIcc (t k) (t k + δ) ⊆ Ici 0 := fun s hs ↦ by
      rw [uIcc_of_le (by linarith)] at hs
      exact le_trans (ht_nonneg k) hs.1
    have hseg_pos : ∀ s ∈ uIcc (t k) (t k + δ), 0 < s := fun s hs ↦ by
      rw [uIcc_of_le (by linarith)] at hs
      linarith [ht_one k, hs.1]
    have hmaps_W : MapsTo Ξ (uIcc (t k) (t k + δ)) {x | 0 ≤ rho x} := fun s hs ↦
      (hρ_pos s (hseg hs)).le
    have hftc : ∫ s in (t k)..(t k + δ), (-W (Ξ s)) =
        globalCLF (Ξ (t k + δ)) - globalCLF (Ξ (t k)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hV_deriv s (hseg_pos s hs))
        (hW_cont.neg.comp (hcΞ.mono hseg) hmaps_W).intervalIntegrable
    have hlow : ∫ _ in (t k)..(t k + δ), W xₘ ≤ ∫ s in (t k)..(t k + δ), W (Ξ s) := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hW_cont.comp (hcΞ.mono hseg) hmaps_W).intervalIntegrable
        fun s hs ↦ hxₘ_min ?_
      have hs0 : 0 ≤ s := le_trans (ht_nonneg k) hs.1
      have hdist : ‖Ξ s - Ξ (t k)‖ ≤ ε / 2 := by
        calc ‖Ξ s - Ξ (t k)‖ ≤ L * (s - t k) := hΞ_lip (t k) (ht_nonneg k) s hs0 hs.1
          _ ≤ L * δ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hL_pos.le
          _ ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
          _ = ε / 2 := by field_simp [hL_pos.ne']
      refine ⟨(hρ_pos s hs0).le, ?_, ?_⟩
      · have htri : ‖Ξ (t k)‖ ≤ ‖Ξ s‖ + ‖Ξ s - Ξ (t k)‖ := by
          rw [norm_sub_rev]
          simpa [sub_eq_add_neg, add_comm] using norm_add_le (Ξ s) (Ξ (t k) - Ξ s)
        linarith [ht_far k]
      · have hm := hΞ_ball s hs0; rwa [Metric.mem_closedBall, dist_zero_right] at hm
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm] at hlow
    rw [intervalIntegral.integral_neg] at hftc; linarith
  have hsum : ∀ N : ℕ, ((N : ℝ) + 1) * (W xₘ * δ) ≤
      globalCLF (Ξ 0) - globalCLF (Ξ (t N + δ)) := by
    intro N; induction N with
    | zero =>
      have h0 : globalCLF (Ξ (t 0)) ≤ globalCLF (Ξ 0) := hV_le (t 0) (ht_nonneg 0)
      have hcast0 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
      rw [hcast0]; linarith [hdrop 0]
    | succ N ih =>
      have hstep : globalCLF (Ξ (t (N + 1))) ≤ globalCLF (Ξ (t N + δ)) :=
        hV_anti (mem_Ici.mpr (by linarith [ht_nonneg N, hδ_pos])) (ht_nonneg (N + 1))
          (by linarith [ht_step N])
      have hcast : ((N + 1 : ℕ) : ℝ) + 1 = ((N : ℝ) + 1) + 1 := by push_cast; ring
      rw [hcast, add_mul, one_mul]
      linarith [ih, hdrop (N + 1), hstep]
  obtain ⟨N, hN⟩ := exists_nat_gt (globalCLF (Ξ 0) / (W xₘ * δ))
  have hprod : globalCLF (Ξ 0) < ((N : ℝ) + 1) * (W xₘ * δ) := by
    have h1 : globalCLF (Ξ 0) < (N : ℝ) * (W xₘ * δ) :=
      (div_lt_iff₀ (mul_pos hm_pos hδ_pos)).mp hN
    linarith [mul_pos hm_pos hδ_pos]
  have hcontra := lt_of_lt_of_le hprod (hsum N)
  linarith [globalCLF_nonneg (Ξ (t N + δ))]

/-- **Theorem 1 (Global Asymptotic Stability of $(v^*, \omega^*)$)**: on
$\{\rho > 0\} \times \mathbb{R}^2$, the inverse optimal feedback law `(v^*, ω^*)` renders the
origin globally asymptotically stable. -/
theorem theorem1_opt_gas {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {Ξ : ℝ → PolarState} (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (polarUnicycleRhs (Ξ t) (iocOptForwardVel a₁ η₁' ε₁ (Ξ t))
        (iocOptSteerRate a₂ η₂' ε₂ (Ξ t))) (Ici 0) t) :
    (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
    (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF (Ξ 0)) ∧
    Tendsto Ξ atTop (𝓝 0) :=
  desingularized_feedback_gas
    (W := fun x ↦ -(lieDerivBarG1 x * iocOptScaledVel a₁ η₁' ε₁ x +
      lieDerivG2 x * iocOptSteerRate a₂ η₂' ε₂ x))
    (continuousOn_iocOptScaledVel h₁ hcε₁) (continuousOn_iocOptSteerRate h₂ hcε₂)
    ((continuous_lieDerivBarG1.continuousOn.mul (continuousOn_iocOptScaledVel h₁ hcε₁)).add
      (continuous_lieDerivG2.continuousOn.mul (continuousOn_iocOptSteerRate h₂ hcε₂))).neg
    (fun x hx ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · linarith [theorem1_opt_lieDeriv_neg h₁ h₂ hε₁ hε₂ hx hx0])
    (fun x hx ↦ ⟨fun h0 ↦ by
      by_contra hx0; linarith [theorem1_opt_lieDeriv_neg h₁ h₂ hε₁ hε₂ hx hx0],
      fun hx0 ↦ by simp [hx0]⟩)
    (fun _ _ ↦ by ring) hρ0 hΞ

/-- **Theorem 1 (Canonical asymptotic stability of $(v^*, \omega^*)$)**: `ODE.IsAsympStableOn`
on $\{\rho > 0\} \times \mathbb{R}^2$ at the origin. -/
theorem theorem1_opt_isAsympStableOn {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x}) :
    ODE.IsAsympStableOn
      (fun x ↦ polarUnicycleRhs x (iocOptForwardVel a₁ η₁' ε₁ x) (iocOptSteerRate a₂ η₂' ε₂ x))
      {x : PolarState | 0 < rho x} 0 := by
  refine ⟨fun ε hε ↦ ?_, 1, zero_lt_one, fun x₀ hx₀ _ Ξ hΞ ↦ ?_⟩
  · obtain ⟨δ, hδ, hstab⟩ := desingularized_feedback_lyapunov_stable
      (u₂ := iocOptSteerRate a₂ η₂' ε₂)
      (W := fun x ↦ -(lieDerivBarG1 x * iocOptScaledVel a₁ η₁' ε₁ x +
        lieDerivG2 x * iocOptSteerRate a₂ η₂' ε₂ x))
      (continuousOn_iocOptScaledVel h₁ hcε₁)
      (fun x hx ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        · linarith [theorem1_opt_lieDeriv_neg h₁ h₂ hε₁ hε₂ hx hx0])
      (fun _ _ ↦ by ring) ε hε
    refine ⟨δ, hδ, fun x₀ hx₀ hdist Ξ hΞ t ht ↦ ?_⟩
    rw [dist_zero_right] at hdist ⊢
    exact hstab (hΞ.apply_zero ▸ hx₀) (fun s hs ↦ by
      simpa only [← iocOptForwardVel_def] using hΞ.hasDerivWithinAt hs)
      (hΞ.apply_zero ▸ hdist) t ht
  · exact (theorem1_opt_gas h₁ h₂ hε₁ hε₂ hcε₁ hcε₂ (hΞ.apply_zero ▸ hx₀)
      (fun s hs ↦ hΞ.hasDerivWithinAt hs)).2.2

/-- **Theorem 1 (Canonical Lyapunov stability of $(v^*, \omega^*)$)**: `ODE.IsLyapunovStableOn`
on $\{\rho > 0\} \times \mathbb{R}^2$ at the origin. -/
theorem theorem1_opt_isLyapunovStableOn {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x}) :
    ODE.IsLyapunovStableOn
      (fun x ↦ polarUnicycleRhs x (iocOptForwardVel a₁ η₁' ε₁ x) (iocOptSteerRate a₂ η₂' ε₂ x))
      {x : PolarState | 0 < rho x} 0 :=
  (theorem1_opt_isAsympStableOn h₁ h₂ hε₁ hε₂ hcε₁ hcε₂).1

/-! ### Finite-Horizon and Infinite-Horizon Cost Optimality (Theorem 1) -/

/-- **Theorem 1 (Finite-horizon cost lower bound)**: along any admissible polar unicycle trajectory
$(\Xi, v, \omega)$ on $[0, T]$ with $\rho(\Xi(t)) > 0$,
$V(\Xi(0)) - V(\Xi(T)) \le \int_0^T L_{\mathrm{polar}}(\Xi(t), v(t), \omega(t))\,dt$. -/
theorem theorem1_finite_horizon_optimality {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    {Ξ : ℝ → PolarState} {v ω : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : ∀ t ∈ Icc 0 T, 0 < rho (Ξ t))
    (hΞ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Ξ (polarUnicycleRhs (Ξ t) (v t) (ω t)) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, inDomain a₁ (|v t| / (ε₁ (Ξ t) * rho (Ξ t))))
    (hω : ∀ t ∈ Icc 0 T, inDomain a₂ (|ω t| / ε₂ (Ξ t)))
    (hintL : IntervalIntegrable
      (fun t ↦ iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ (Ξ t) (v t) (ω t)) volume 0 T)
    (hintV : IntervalIntegrable
      (fun t ↦ lieDerivBarG1 (Ξ t) * (v t / rho (Ξ t)) + lieDerivG2 (Ξ t) * ω t) volume 0 T) :
    globalCLF (Ξ 0) - globalCLF (Ξ T) ≤
      ∫ t in (0 : ℝ)..T, iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ (Ξ t) (v t) (ω t) := by
  have hcΞ : ContinuousOn Ξ (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact fun t ht ↦ (hΞ t ht).continuousWithinAt
  have hftc : ∫ t in (0 : ℝ)..T,
      (lieDerivBarG1 (Ξ t) * (v t / rho (Ξ t)) + lieDerivG2 (Ξ t) * ω t) =
      globalCLF (Ξ T) - globalCLF (Ξ 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (continuous_globalCLF.continuousOn.comp hcΞ (mapsTo_univ _ _)) (fun t ht ↦ ?_) hintV
    rw [min_eq_left hT, max_eq_right hT] at ht
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hdΞ : HasDerivAt Ξ (polarUnicycleRhs (Ξ t) (v t) (ω t)) t :=
      (hΞ t ht_Icc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (hasDerivAt_globalCLF_comp_polar (hρ t ht_Icc).ne' hdΞ).hasDerivWithinAt
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T,
      (iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ (Ξ t) (v t) (ω t) +
        (lieDerivBarG1 (Ξ t) * (v t / rho (Ξ t)) + lieDerivG2 (Ξ t) * ω t)) :=
    intervalIntegral.integral_nonneg hT fun t ht ↦
      ioc_polar_hjb_ineq h₁ h₂ hε₁ hε₂ (hρ t ht) (hv t ht) (hω t ht)
  rw [intervalIntegral.integral_add hintL hintV, hftc] at hnonneg
  linarith

/-- **Theorem 1 (Finite-horizon optimal value)**: along a trajectory driven by $(v^*, \omega^*)$,
$\int_0^T L_{\mathrm{polar}}(\Xi(t), v^*(\Xi(t)), \omega^*(\Xi(t)))\,dt = V(\Xi(0)) - V(\Xi(T))$. -/
theorem theorem1_opt_finite_horizon_cost {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {Ξ : ℝ → PolarState} {T : ℝ} (hT : 0 ≤ T)
    (hρ : ∀ t ∈ Icc 0 T, 0 < rho (Ξ t))
    (hΞ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Ξ
      (polarUnicycleRhs (Ξ t) (iocOptForwardVel a₁ η₁' ε₁ (Ξ t))
        (iocOptSteerRate a₂ η₂' ε₂ (Ξ t))) (Icc 0 T) t) :
    ∫ t in (0 : ℝ)..T,
      iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ (Ξ t)
        (iocOptForwardVel a₁ η₁' ε₁ (Ξ t)) (iocOptSteerRate a₂ η₂' ε₂ (Ξ t)) =
      globalCLF (Ξ 0) - globalCLF (Ξ T) := by
  have hcΞ : ContinuousOn Ξ (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact fun t ht ↦ (hΞ t ht).continuousWithinAt
  have hmaps : MapsTo Ξ (uIcc 0 T) {x | 0 ≤ rho x} := by
    rw [uIcc_of_le hT]
    exact fun t ht ↦ (hρ t ht).le
  have hv_dom : ∀ t ∈ Icc 0 T,
      inDomain a₁ (|iocOptForwardVel a₁ η₁' ε₁ (Ξ t)| / (ε₁ (Ξ t) * rho (Ξ t))) := by
    intro t ht
    have hρt := hρ t ht
    have heq : |iocOptForwardVel a₁ η₁' ε₁ (Ξ t)| / (ε₁ (Ξ t) * rho (Ξ t)) =
        |iocOptScaledVel a₁ η₁' ε₁ (Ξ t)| / ε₁ (Ξ t) := by
      rw [iocOptForwardVel_def, abs_mul, abs_of_pos hρt, mul_comm (ε₁ (Ξ t)) _,
        mul_div_mul_left _ _ hρt.ne']
    rw [heq]; exact iocOpt_scaledVel_inDomain h₁ hε₁ hρt.le
  have hintV : IntervalIntegrable
      (fun t ↦ lieDerivBarG1 (Ξ t) * (iocOptForwardVel a₁ η₁' ε₁ (Ξ t) / rho (Ξ t)) +
        lieDerivG2 (Ξ t) * iocOptSteerRate a₂ η₂' ε₂ (Ξ t)) volume 0 T := by
    have hc_fn := (continuous_lieDerivBarG1.continuousOn.mul
      (continuousOn_iocOptScaledVel h₁ hcε₁)).add
      (continuous_lieDerivG2.continuousOn.mul (continuousOn_iocOptSteerRate h₂ hcε₂))
    refine (hc_fn.comp hcΞ hmaps).intervalIntegrable.congr ?_
    intro t ht
    have ht_Icc : t ∈ Icc 0 T := by rw [← uIcc_of_le hT]; exact uIoc_subset_uIcc ht
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply,
      iocOptForwardVel_div_rho a₁ η₁' ε₁ (hρ t ht_Icc).ne']
  have hftc : ∫ t in (0 : ℝ)..T,
      (lieDerivBarG1 (Ξ t) * (iocOptForwardVel a₁ η₁' ε₁ (Ξ t) / rho (Ξ t)) +
        lieDerivG2 (Ξ t) * iocOptSteerRate a₂ η₂' ε₂ (Ξ t)) =
      globalCLF (Ξ T) - globalCLF (Ξ 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (continuous_globalCLF.continuousOn.comp hcΞ (mapsTo_univ _ _)) (fun t ht ↦ ?_) hintV
    rw [min_eq_left hT, max_eq_right hT] at ht
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hdΞ : HasDerivAt Ξ
        (polarUnicycleRhs (Ξ t) (iocOptForwardVel a₁ η₁' ε₁ (Ξ t))
          (iocOptSteerRate a₂ η₂' ε₂ (Ξ t))) t :=
      (hΞ t ht_Icc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact (hasDerivAt_globalCLF_comp_polar
      (v := fun s ↦ iocOptForwardVel a₁ η₁' ε₁ (Ξ s))
      (ω := fun s ↦ iocOptSteerRate a₂ η₂' ε₂ (Ξ s)) (hρ t ht_Icc).ne' hdΞ).hasDerivWithinAt
  have heq_neg : EqOn
      (fun t ↦ iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ (Ξ t)
        (iocOptForwardVel a₁ η₁' ε₁ (Ξ t)) (iocOptSteerRate a₂ η₂' ε₂ (Ξ t)))
      (fun t ↦ -(lieDerivBarG1 (Ξ t) * (iocOptForwardVel a₁ η₁' ε₁ (Ξ t) / rho (Ξ t)) +
        lieDerivG2 (Ξ t) * iocOptSteerRate a₂ η₂' ε₂ (Ξ t))) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    intro t ht
    have hz := (ioc_polar_hjb_eq_iff h₁ h₂ hε₁ hε₂ (hρ t ht) (hv_dom t ht)
      (iocOpt_steerRate_inDomain h₂ hε₂ (hρ t ht).le)).mpr ⟨rfl, rfl⟩
    linarith
  rw [intervalIntegral.integral_congr heq_neg, intervalIntegral.integral_neg, hftc]; ring

/-- **Theorem 1 (Infinite-horizon cost optimality)**: along any stabilizing admissible trajectory
$(\Xi, v, \omega)$ with $\rho(\Xi(t)) > 0$ and $\Xi(t) \to 0$ as $t \to \infty$,
$V(\Xi(0)) \le J$ where $J = \lim_{T \to \infty} \int_0^T L_{\mathrm{polar}}\,dt$. -/
theorem theorem1_infinite_horizon_optimality {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    {Ξ : ℝ → PolarState} {v ω : ℝ → ℝ} {J : ℝ}
    (hρ : ∀ t ≥ 0, 0 < rho (Ξ t))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ (polarUnicycleRhs (Ξ t) (v t) (ω t)) (Ici 0) t)
    (hv : ∀ t ≥ 0, inDomain a₁ (|v t| / (ε₁ (Ξ t) * rho (Ξ t))))
    (hω : ∀ t ≥ 0, inDomain a₂ (|ω t| / ε₂ (Ξ t)))
    (hintL : ∀ T ≥ 0, IntervalIntegrable
      (fun t ↦ iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ (Ξ t) (v t) (ω t)) volume 0 T)
    (hintV : ∀ T ≥ 0, IntervalIntegrable
      (fun t ↦ lieDerivBarG1 (Ξ t) * (v t / rho (Ξ t)) + lieDerivG2 (Ξ t) * ω t) volume 0 T)
    (hconv : Tendsto Ξ atTop (𝓝 0))
    (hJ : Tendsto
      (fun T ↦ ∫ t in (0 : ℝ)..T, iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ (Ξ t) (v t) (ω t))
      atTop (𝓝 J)) :
    globalCLF (Ξ 0) ≤ J := by
  have hlimV : Tendsto (fun T ↦ globalCLF (Ξ 0) - globalCLF (Ξ T)) atTop
      (𝓝 (globalCLF (Ξ 0))) := by
    have hc : Tendsto (fun T ↦ globalCLF (Ξ T)) atTop (𝓝 (globalCLF 0)) :=
      (continuous_globalCLF.continuousAt).tendsto.comp hconv
    rw [globalCLF_zero] at hc
    simpa using tendsto_const_nhds.sub hc
  refine le_of_tendsto_of_tendsto hlimV hJ ?_
  refine Filter.eventually_atTop.mpr ⟨0, fun T hT0 ↦ ?_⟩
  exact theorem1_finite_horizon_optimality h₁ h₂ hε₁ hε₂ hT0
    (fun t ht ↦ hρ t ht.1)
    (fun t ht ↦ (hΞ t ht.1).mono Icc_subset_Ici_self)
    (fun t ht ↦ hv t ht.1)
    (fun t ht ↦ hω t ht.1)
    (hintL T hT0) (hintV T hT0)

/-- **Theorem 1 (Infinite-horizon cost value of $(v^*, \omega^*)$)**: for any closed-loop optimal
trajectory initialized in $\{\rho > 0\} \times \mathbb{R}^2$, the infinite-horizon cost attains the
exact optimal value $V(\Xi(0))$. -/
theorem theorem1_opt_infinite_horizon_cost {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {Ξ : ℝ → PolarState} (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (polarUnicycleRhs (Ξ t) (iocOptForwardVel a₁ η₁' ε₁ (Ξ t))
        (iocOptSteerRate a₂ η₂' ε₂ (Ξ t))) (Ici 0) t) :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T,
      iocPolarRunningCost a₁ a₂ η₁ η₁' η₂ η₂' ε₁ ε₂ (Ξ t)
        (iocOptForwardVel a₁ η₁' ε₁ (Ξ t)) (iocOptSteerRate a₂ η₂' ε₂ (Ξ t)))
      atTop (𝓝 (globalCLF (Ξ 0))) := by
  obtain ⟨hρ, _, hconv⟩ := theorem1_opt_gas h₁ h₂ hε₁ hε₂ hcε₁ hcε₂ hρ0 hΞ
  have hlimV : Tendsto (fun T ↦ globalCLF (Ξ 0) - globalCLF (Ξ T)) atTop
      (𝓝 (globalCLF (Ξ 0))) := by
    have hc : Tendsto (fun T ↦ globalCLF (Ξ T)) atTop (𝓝 (globalCLF 0)) :=
      (continuous_globalCLF.continuousAt).tendsto.comp hconv
    rw [globalCLF_zero] at hc
    simpa using tendsto_const_nhds.sub hc
  refine hlimV.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨0, fun T hT0 ↦ ?_⟩
  exact (theorem1_opt_finite_horizon_cost h₁ h₂ hε₁ hε₂ hcε₁ hcε₂ hT0
    (fun t ht ↦ hρ t ht.1)
    (fun t ht ↦ (hΞ t ht.1).mono Icc_subset_Ici_self)).symm

/-- **Theorem 1 (Global Asymptotic Stability of $(v, \omega)$ in Eq. `(10)`)**: on
$\{\rho > 0\} \times \mathbb{R}^2$, the stabilizing feedback law `(v, ω)` renders the origin
globally asymptotically stable. -/
theorem theorem1_stab_gas {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {Ξ : ℝ → PolarState} (hρ0 : 0 < rho (Ξ 0))
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (polarUnicycleRhs (Ξ t) (iocStabForwardVel a₁ η₁' ε₁ (Ξ t))
        (iocStabSteerRate a₂ η₂' ε₂ (Ξ t))) (Ici 0) t) :
    (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
    (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF (Ξ 0)) ∧
    Tendsto Ξ atTop (𝓝 0) :=
  desingularized_feedback_gas
    (W := iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂)
    (continuousOn_iocStabScaledVel h₁ hcε₁) (continuousOn_iocStabSteerRate h₂ hcε₂)
    (continuousOn_iocStateCost h₁ h₂ hcε₁ hcε₂)
    (fun x _ ↦ iocStateCost_nonneg h₁ h₂ ε₁ ε₂ x)
    (fun _ hx ↦ iocStateCost_eq_zero_iff h₁ h₂ hε₁ hε₂ hx)
    (fun _ hx ↦ theorem1_stab_lieDeriv_eq (fun x hx ↦ (hε₁ x hx).le)
      (fun x hx ↦ (hε₂ x hx).le) hx)
    hρ0 hΞ

/-- **Theorem 1 (Canonical asymptotic stability of $(v, \omega)$)**: `ODE.IsAsympStableOn`
on $\{\rho > 0\} \times \mathbb{R}^2$ at the origin. -/
theorem theorem1_stab_isAsympStableOn {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x}) :
    ODE.IsAsympStableOn
      (fun x ↦ polarUnicycleRhs x (iocStabForwardVel a₁ η₁' ε₁ x) (iocStabSteerRate a₂ η₂' ε₂ x))
      {x : PolarState | 0 < rho x} 0 := by
  refine ⟨fun ε hε ↦ ?_, 1, zero_lt_one, fun x₀ hx₀ _ Ξ hΞ ↦ ?_⟩
  · obtain ⟨δ, hδ, hstab⟩ := desingularized_feedback_lyapunov_stable
      (u₂ := iocStabSteerRate a₂ η₂' ε₂)
      (W := iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂)
      (continuousOn_iocStabScaledVel h₁ hcε₁)
      (fun x _ ↦ iocStateCost_nonneg h₁ h₂ ε₁ ε₂ x)
      (fun _ hx ↦ theorem1_stab_lieDeriv_eq (fun x hx ↦ (hε₁ x hx).le)
        (fun x hx ↦ (hε₂ x hx).le) hx) ε hε
    refine ⟨δ, hδ, fun x₀ hx₀ hdist Ξ hΞ t ht ↦ ?_⟩
    rw [dist_zero_right] at hdist ⊢
    exact hstab (hΞ.apply_zero ▸ hx₀) (fun s hs ↦ by
      simpa only [← iocStabForwardVel_def] using hΞ.hasDerivWithinAt hs)
      (hΞ.apply_zero ▸ hdist) t ht
  · exact (theorem1_stab_gas h₁ h₂ hε₁ hε₂ hcε₁ hcε₂ (hΞ.apply_zero ▸ hx₀)
      (fun s hs ↦ hΞ.hasDerivWithinAt hs)).2.2

/-- **Theorem 1 (Canonical Lyapunov stability of $(v, \omega)$)**: `ODE.IsLyapunovStableOn`
on $\{\rho > 0\} \times \mathbb{R}^2$ at the origin. -/
theorem theorem1_stab_isLyapunovStableOn {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x}) :
    ODE.IsLyapunovStableOn
      (fun x ↦ polarUnicycleRhs x (iocStabForwardVel a₁ η₁' ε₁ x) (iocStabSteerRate a₂ η₂' ε₂ x))
      {x : PolarState | 0 < rho x} 0 :=
  (theorem1_stab_isAsympStableOn h₁ h₂ hε₁ hε₂ hcε₁ hcε₂).1

/-! ### Global Trajectory Existence on $\{\rho > 0\} \times \mathbb{R}^2$ -/

/-- **Global forward trajectory existence on $\{\rho > 0\} \times \mathbb{R}^2$**: for any
continuous desingularized feedback $(v, \omega) = (\rho u_1(\Xi), u_2(\Xi))$ with strict
positive-definite Lyapunov dissipation $-W(\Xi)$ on $\{\rho \ge 0\}$ and any initial state
$\Xi_0$ with $\rho(\Xi_0) > 0$, there exists a global forward solution $\Xi$ on $[0, \infty)$
staying in $\{\rho > 0\}$, satisfying $V(\Xi(t)) \le V(\Xi_0)$, and converging to $0$. -/
theorem desingularized_feedback_exists_global_solution {u₁ u₂ W : PolarState → ℝ}
    (hu₁ : ContinuousOn u₁ {x | 0 ≤ rho x}) (hu₂ : ContinuousOn u₂ {x | 0 ≤ rho x})
    (hW_cont : ContinuousOn W {x | 0 ≤ rho x}) (hW_nonneg : ∀ x, 0 ≤ rho x → 0 ≤ W x)
    (hW_zero : ∀ x, 0 ≤ rho x → (W x = 0 ↔ x = 0))
    (hlyap : ∀ x, 0 ≤ rho x → lieDerivBarG1 x * u₁ x + lieDerivG2 x * u₂ x = -W x)
    {Ξ₀ : PolarState} (hρ0 : 0 < rho Ξ₀) :
    ∃ Ξ : ℝ → PolarState,
      Ξ 0 = Ξ₀ ∧
      (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
      ODE.IsGlobalForwardODESol
        (fun x ↦ polarUnicycleRhs x (rho x * u₁ x) (u₂ x)) {x | 0 < rho x} Ξ₀ Ξ ∧
      (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF Ξ₀) ∧
      Tendsto Ξ atTop (𝓝 0) := by
  let proj : PolarState → PolarState := fun x ↦
    mkPolarState (max 0 (rho x)) (delta x) (gamma x)
  have hproj_cont : Continuous proj := by
    have hpi : Continuous (fun x : PolarState ↦ ![max 0 (rho x), delta x, gamma x]) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_const.max continuous_rho
      · exact continuous_delta
      · exact continuous_gamma
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi
  have hproj_nonneg : ∀ x, 0 ≤ rho (proj x) := fun x ↦ le_max_left 0 (rho x)
  have hproj_eq : ∀ {x}, 0 ≤ rho x → proj x = x := fun {x} hx ↦ by
    simp only [proj, max_eq_right hx, mkPolarState_rho_delta_gamma]
  let v_ext : PolarState → PolarState := fun x ↦
    desingularizedRhs (proj x) (u₁ (proj x)) (u₂ (proj x))
  have hv_ext_cont : Continuous v_ext :=
    ((hu₁.comp_continuous hproj_cont hproj_nonneg).smul
      (continuous_desingularizedVecField1.comp hproj_cont)).add
      ((hu₂.comp_continuous hproj_cont hproj_nonneg).smul continuous_const)
  have hWv_nonpos : ∀ x, globalCLFFDeriv x (v_ext x) ≤ 0 := by
    intro x
    have hW_p : globalCLFFDeriv (proj x) (v_ext x) = -W (proj x) := by
      dsimp only [v_ext]
      rw [desingularizedRhs_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← lieDerivBarG1_def, ← lieDerivG2_def, mul_comm (u₁ (proj x)), mul_comm (u₂ (proj x))]
      exact hlyap (proj x) (hproj_nonneg x)
    have hW_le0 : -W (proj x) ≤ 0 := neg_nonpos.mpr (hW_nonneg (proj x) (hproj_nonneg x))
    by_cases hx : 0 ≤ rho x
    · rw [hproj_eq hx] at hW_p hW_le0
      linarith
    · push Not at hx
      have hρ_proj : rho (proj x) = 0 := by
        simp only [proj, rho_mkPolarState, max_eq_left hx.le]
      have hρ_v : rho (v_ext x) = 0 := by
        simp only [v_ext, rho_desingularizedRhs, hρ_proj, mul_zero, zero_mul]
      have hδ_p : delta (proj x) = delta x := rfl
      have hγ_p : gamma (proj x) = gamma x := rfl
      have heq_fderiv : globalCLFFDeriv x (v_ext x) = globalCLFFDeriv (proj x) (v_ext x) := by
        simp only [globalCLFFDeriv_apply, hρ_proj, hρ_v, hδ_p, hγ_p, mul_zero]
      linarith
  have hK_comp : IsCompact
      {x : PolarState | (0 : PolarState →L[ℝ] ℝ) x = (0 : PolarState →L[ℝ] ℝ) Ξ₀ ∧
        globalCLF x ≤ globalCLF Ξ₀} := by
    have hsub : {x : PolarState | (0 : PolarState →L[ℝ] ℝ) x = (0 : PolarState →L[ℝ] ℝ) Ξ₀ ∧
        globalCLF x ≤ globalCLF Ξ₀} = {x : PolarState | globalCLF x ≤ globalCLF Ξ₀} := by
      ext x; simp
    rw [hsub]
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le continuous_globalCLF continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : PolarState)]
    refine ⟨Real.sqrt (3 * globalCLF Ξ₀), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := one_third_norm_sq_le_globalCLF x
    have hsq : ‖x‖ ^ 2 ≤ 3 * globalCLF Ξ₀ := by linarith [mem_ofPred_eq.mp hx]
    exact Real.le_sqrt_of_sq_le hsq
  obtain ⟨Ξ, hΞ0, hΞ_sol⟩ := ODE.exists_globalForward_of_continuous_lyapunov
    hv_ext_cont hasFDerivAt_globalCLF hWv_nonpos (0 : PolarState →L[ℝ] ℝ) (fun _ ↦ rfl) hK_comp
  have hcΞ : ContinuousOn Ξ (Ici 0) := fun t ht ↦ (hΞ_sol t ht).2.2.1.continuousWithinAt
  have hρ_pos : ∀ t ≥ 0, 0 < rho (Ξ t) :=
    rho_pos_of_desingularized_within hu₁ hcΞ (hΞ0 ▸ hρ0) fun t ht hρt ↦
      (hΞ_sol t ht).2.2.1.congr_deriv (by dsimp only [v_ext]; rw [hproj_eq hρt.le])
  have hΞ_deriv : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (polarUnicycleRhs (Ξ t) (rho (Ξ t) * u₁ (Ξ t)) (u₂ (Ξ t))) (Ici 0) t := by
    intro t ht
    have hρt := hρ_pos t ht
    have hdv := (hΞ_sol t ht).2.2.1
    refine hdv.congr_deriv ?_
    dsimp only [v_ext]
    rw [hproj_eq hρt.le, polarUnicycleRhs_eq_desingularizedRhs hρt.ne',
      mul_div_cancel_left₀ _ hρt.ne']
  have hgas := desingularized_feedback_gas hu₁ hu₂ hW_cont hW_nonneg hW_zero hlyap
    (hΞ0 ▸ hρ0) hΞ_deriv
  exact ⟨Ξ, hΞ0, hρ_pos, ⟨hΞ0, fun t ht ↦ hρ_pos t ht, fun t ht ↦ hΞ_deriv t ht⟩,
    fun t ht ↦ (hΞ_sol t ht).2.1, hgas.2.2⟩

/-- **Theorem 1 (Global forward trajectory existence for $(v^*, \omega^*)$)**: for any
admissible cost penalties and continuous positive gains on $\{\rho \ge 0\}$, every initial state
$\Xi_0 \in \{\rho > 0\} \times \mathbb{R}^2$ admits a global forward closed-loop trajectory
staying in $\{\rho > 0\}$, satisfying $V(\Xi(t)) \le V(\Xi_0)$, and converging to $0$. -/
theorem theorem1_opt_exists_global_solution {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {Ξ₀ : PolarState} (hρ0 : 0 < rho Ξ₀) :
    ∃ Ξ : ℝ → PolarState,
      Ξ 0 = Ξ₀ ∧
      (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
      ODE.IsGlobalForwardODESol
        (fun x ↦ polarUnicycleRhs x (iocOptForwardVel a₁ η₁' ε₁ x) (iocOptSteerRate a₂ η₂' ε₂ x))
        {x | 0 < rho x} Ξ₀ Ξ ∧
      (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF Ξ₀) ∧
      Tendsto Ξ atTop (𝓝 0) := by
  have hsol := desingularized_feedback_exists_global_solution
    (W := fun x ↦ -(lieDerivBarG1 x * iocOptScaledVel a₁ η₁' ε₁ x +
      lieDerivG2 x * iocOptSteerRate a₂ η₂' ε₂ x))
    (continuousOn_iocOptScaledVel h₁ hcε₁) (continuousOn_iocOptSteerRate h₂ hcε₂)
    ((continuous_lieDerivBarG1.continuousOn.mul (continuousOn_iocOptScaledVel h₁ hcε₁)).add
      (continuous_lieDerivG2.continuousOn.mul (continuousOn_iocOptSteerRate h₂ hcε₂))).neg
    (fun x hx ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · linarith [theorem1_opt_lieDeriv_neg h₁ h₂ hε₁ hε₂ hx hx0])
    (fun x hx ↦ ⟨fun h0 ↦ by
      by_contra hx0; linarith [theorem1_opt_lieDeriv_neg h₁ h₂ hε₁ hε₂ hx hx0],
      fun hx0 ↦ by simp [hx0]⟩)
    (fun _ _ ↦ by ring) hρ0
  simpa only [← iocOptForwardVel_def] using hsol

/-- **Theorem 1 (Global forward trajectory existence for $(v, \omega)$ in Eq. `(10)`)**: for any
admissible cost penalties and continuous positive gains on $\{\rho \ge 0\}$, every initial state
$\Xi_0 \in \{\rho > 0\} \times \mathbb{R}^2$ admits a global forward closed-loop trajectory
staying in $\{\rho > 0\}$, satisfying $V(\Xi(t)) \le V(\Xi_0)$, and converging to $0$. -/
theorem theorem1_stab_exists_global_solution {a₁ a₂ : EReal} {η₁ η₁' η₂ η₂' : ℝ → ℝ}
    (h₁ : AdmissibleCostPenalty a₁ η₁ η₁') (h₂ : AdmissibleCostPenalty a₂ η₂ η₂')
    {ε₁ ε₂ : PolarState → ℝ} (hε₁ : ∀ x, 0 ≤ rho x → 0 < ε₁ x)
    (hε₂ : ∀ x, 0 ≤ rho x → 0 < ε₂ x)
    (hcε₁ : ContinuousOn ε₁ {x | 0 ≤ rho x}) (hcε₂ : ContinuousOn ε₂ {x | 0 ≤ rho x})
    {Ξ₀ : PolarState} (hρ0 : 0 < rho Ξ₀) :
    ∃ Ξ : ℝ → PolarState,
      Ξ 0 = Ξ₀ ∧
      (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
      ODE.IsGlobalForwardODESol
        (fun x ↦ polarUnicycleRhs x (iocStabForwardVel a₁ η₁' ε₁ x) (iocStabSteerRate a₂ η₂' ε₂ x))
        {x | 0 < rho x} Ξ₀ Ξ ∧
      (∀ t ≥ 0, globalCLF (Ξ t) ≤ globalCLF Ξ₀) ∧
      Tendsto Ξ atTop (𝓝 0) := by
  have hsol := desingularized_feedback_exists_global_solution
    (W := iocStateCost a₁ a₂ η₁' η₂' ε₁ ε₂)
    (continuousOn_iocStabScaledVel h₁ hcε₁) (continuousOn_iocStabSteerRate h₂ hcε₂)
    (continuousOn_iocStateCost h₁ h₂ hcε₁ hcε₂)
    (fun x _ ↦ iocStateCost_nonneg h₁ h₂ ε₁ ε₂ x)
    (fun _ hx ↦ iocStateCost_eq_zero_iff h₁ h₂ hε₁ hε₂ hx)
    (fun _ hx ↦ theorem1_stab_lieDeriv_eq (fun x hx ↦ (hε₁ x hx).le)
      (fun x hx ↦ (hε₂ x hx).le) hx)
    hρ0
  simpa only [← iocStabForwardVel_def] using hsol

end Papers.arxiv_2509_25563

end
