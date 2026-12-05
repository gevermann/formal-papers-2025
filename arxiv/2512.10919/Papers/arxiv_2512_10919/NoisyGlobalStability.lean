module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.StoppingRenewal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.GlobalStability
public import Papers.arxiv_2512_10919.InvariantSet
public import Papers.arxiv_2512_10919.Lyapunov
public import Papers.arxiv_2512_10919.StochasticLocal
public import Papers.arxiv_2512_10919.StochasticPreliminaries

import Mathlib.Tactic.FinCases

/-!
# Global Stabilization by Noise for the Controlled Planar Ricker System

Section 5.3 of Braverman and Rodkina, *Global stabilization of the
planar Ricker system with noisy PBC* (`arXiv:2512.10919v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_10919.RickerParams.StochGlobalCondition`: stochastic-global control
  condition `\label{cond:ael0}` permitting both the lower endpoint `α - l` and the mean control
  `α` to lie below the deterministic Lyapunov threshold `ρ₁` (and similarly for `β, lbar, ρ₂`).
* `RickerParams.firstHitBall`: first entry stopping time into an arbitrary-norm ball `B_e(K, δ)`
  adapted to `stochFiltration`.
* `RickerParams.thm_globstabst0_a`, `RickerParams.thm_globstabst0_b`,
  `RickerParams.thm_globstabst0`, `RickerParams.thm_globstabst0_indep`,
  `RickerParams.thm_globstabst0_eq`, `RickerParams.cor_globstabst0`: repaired Theorem 5.7 and
  its deterministic-attraction Corollary 5.8 (lines 1543–1545),
  using almost-surely finite stopping times (`lem_topor` + `thm_locKolm`).

## Source correspondence

* `\label{cond:ael0}`: `RickerParams.StochGlobalCondition`.
* `\label{thm:globstabst0}`, `\label{def:tau1}`: `RickerParams.firstHitBall`,
  `RickerParams.thm_globstabst0_a`, `RickerParams.thm_globstabst0_b`,
  `RickerParams.thm_globstabst0`, `RickerParams.thm_globstabst0_indep`,
  `RickerParams.thm_globstabst0_eq`.
* Corollary 5.8 (lines 1543–1545): `RickerParams.cor_globstabst0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_10919

section StochasticGlobalStabilityCondition

namespace RickerParams

variable (P : RickerParams)

/-- Noise-improved global stabilization parameter condition:
`α ∈ ((tildeAlpha + ρ₁)/2, ρ₁)`, `l ∈ (ρ₁ - α, min (α - tildeAlpha) (1 - α))`, and analogously
for `β, lbar, tildeBeta, ρ₂`. -/
def StochGlobalCondition (α β l lbar : ℝ) : Prop :=
  α ∈ Set.Ioo ((P.tildeAlpha + P.rho1) / 2) P.rho1 ∧
    l ∈ Set.Ioo (P.rho1 - α) (min (α - P.tildeAlpha) (1 - α)) ∧
    β ∈ Set.Ioo ((P.tildeBeta + P.rho2) / 2) P.rho2 ∧
    lbar ∈ Set.Ioo (P.rho2 - β) (min (β - P.tildeBeta) (1 - β))

/-- Definitional equation for `RickerParams.StochGlobalCondition`. -/
theorem stochGlobalCondition_def (α β l lbar : ℝ) :
    P.StochGlobalCondition α β l lbar =
      (α ∈ Set.Ioo ((P.tildeAlpha + P.rho1) / 2) P.rho1 ∧
        l ∈ Set.Ioo (P.rho1 - α) (min (α - P.tildeAlpha) (1 - α)) ∧
        β ∈ Set.Ioo ((P.tildeBeta + P.rho2) / 2) P.rho2 ∧
        lbar ∈ Set.Ioo (P.rho2 - β) (min (β - P.tildeBeta) (1 - β))) := by rfl

/-- Characterization of `RickerParams.StochGlobalCondition`. -/
@[simp] theorem stochGlobalCondition_iff {α β l lbar : ℝ} :
    P.StochGlobalCondition α β l lbar ↔
      α ∈ Set.Ioo ((P.tildeAlpha + P.rho1) / 2) P.rho1 ∧
        l ∈ Set.Ioo (P.rho1 - α) (min (α - P.tildeAlpha) (1 - α)) ∧
        β ∈ Set.Ioo ((P.tildeBeta + P.rho2) / 2) P.rho2 ∧
        lbar ∈ Set.Ioo (P.rho2 - β) (min (β - P.tildeBeta) (1 - β)) := by rfl

namespace StochGlobalCondition

variable {P} {α β l lbar : ℝ}

/-- Condition `tildeAlpha < ρ₁` implies `2 < r`. -/
theorem hr_gt_two (_h : P.StochGlobalCondition α β l lbar) (hα : P.tildeAlpha < P.rho1) :
    2 < P.r := by
  have hta : 0 ≤ P.tildeAlpha := by rw [tildeAlpha_def]; exact le_max_right _ _
  exact P.rho1_pos_iff.mp (hta.trans_lt hα)

/-- Condition `tildeBeta < ρ₂` implies `2 < s`. -/
theorem hs_gt_two (_h : P.StochGlobalCondition α β l lbar) (hβ : P.tildeBeta < P.rho2) :
    2 < P.s := by
  have htb : 0 ≤ P.tildeBeta := by rw [tildeBeta_def]; exact le_max_right _ _
  exact P.rho2_pos_iff.mp (htb.trans_lt hβ)

/-- Equality `η₁ = ρ₁` whenever `tildeAlpha < ρ₁`. -/
theorem eta1_eq (_h : P.StochGlobalCondition α β l lbar) (hα : P.tildeAlpha < P.rho1) :
    P.eta1 = P.rho1 := by rw [eta1_def, max_eq_right hα.le]

/-- Equality `η₂ = ρ₂` whenever `tildeBeta < ρ₂`. -/
theorem eta2_eq (_h : P.StochGlobalCondition α β l lbar) (hβ : P.tildeBeta < P.rho2) :
    P.eta2 = P.rho2 := by rw [eta2_def, max_eq_right hβ.le]

/-- Lower control endpoints satisfy `tildeAlpha < α - l` and `tildeBeta < β - lbar`. -/
theorem sub_gt_tilde (h : P.StochGlobalCondition α β l lbar) :
    P.tildeAlpha < α - l ∧ P.tildeBeta < β - lbar :=
  ⟨by linarith [lt_of_lt_of_le h.2.1.2 (min_le_left _ _)],
    by linarith [lt_of_lt_of_le h.2.2.2.2 (min_le_left _ _)]⟩

/-- Upper control endpoints satisfy `α + l ∈ (ρ₁, 1)` and `β + lbar ∈ (ρ₂, 1)`. -/
theorem add_mem_Ioo (h : P.StochGlobalCondition α β l lbar) :
    α + l ∈ Set.Ioo P.rho1 1 ∧ β + lbar ∈ Set.Ioo P.rho2 1 :=
  ⟨⟨by linarith [h.2.1.1], by linarith [lt_of_lt_of_le h.2.1.2 (min_le_right _ _)]⟩,
    ⟨by linarith [h.2.2.2.1], by linarith [lt_of_lt_of_le h.2.2.2.2 (min_le_right _ _)]⟩⟩

/-- Admissibility `StochControlAdmissible α β l lbar` derived from `StochGlobalCondition`. -/
theorem toStochControlAdmissible (h : P.StochGlobalCondition α β l lbar) :
    StochControlAdmissible α β l lbar := by
  have hta : 0 ≤ P.tildeAlpha := by rw [tildeAlpha_def]; exact le_max_right _ _
  have htb : 0 ≤ P.tildeBeta := by rw [tildeBeta_def]; exact le_max_right _ _
  have hl_pos : 0 < l := by linarith [h.1.2, h.2.1.1]
  have hlbar_pos : 0 < lbar := by linarith [h.2.2.1.2, h.2.2.2.1]
  have hα_pos : 0 < α := by linarith [h.sub_gt_tilde.1]
  have hβ_pos : 0 < β := by linarith [h.sub_gt_tilde.2]
  exact stochControlAdmissible_iff.mpr
    ⟨⟨hα_pos.le, h.1.2.trans P.rho1_lt_one⟩, ⟨hβ_pos.le, h.2.2.1.2.trans P.rho2_lt_one⟩,
      ⟨hl_pos.le, lt_min (by linarith [lt_of_lt_of_le h.2.1.2 (min_le_left _ _)])
        (lt_of_lt_of_le h.2.1.2 (min_le_right _ _))⟩,
      ⟨hlbar_pos.le, lt_min (by linarith [lt_of_lt_of_le h.2.2.2.2 (min_le_left _ _)])
        (lt_of_lt_of_le h.2.2.2.2 (min_le_right _ _))⟩⟩

end StochGlobalCondition

end RickerParams

end StochasticGlobalStabilityCondition

section StoppingTimeAndMainTheorem

namespace RickerParams

variable (P : RickerParams)

/-- First entry time `τ` of `P.stochTrajectory α β l lbar ξ χ u₀ ω` into the `e`-norm open ball
`{u | ‖e (u - P.equilibrium)‖ < δ}` (or `⊤` if never visited). -/
noncomputable def firstHitBall {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (α β l lbar : ℝ) (ξ χ : ℕ → Ω → ℝ) (u₀ : Fin 2 → ℝ)
    (δ : ℝ) (ω : Ω) : WithTop ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ n : ℕ, ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω n - P.equilibrium)‖ < δ then
    (Nat.find h : WithTop ℕ)
  else ⊤

/-- Definitional equation for `RickerParams.firstHitBall`. -/
theorem firstHitBall_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (α β l lbar : ℝ) (ξ χ : ℕ → Ω → ℝ) (u₀ : Fin 2 → ℝ)
    (δ : ℝ) (ω : Ω) :
    P.firstHitBall e α β l lbar ξ χ u₀ δ ω =
      let _ := Classical.propDecidable
      if h : ∃ n : ℕ, ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω n - P.equilibrium)‖ < δ then
        (Nat.find h : WithTop ℕ)
      else ⊤ := by rfl

/-- `firstHitBall` is a stopping time with respect to `stochFiltration ξ χ hξ hχ`. -/
theorem isStoppingTime_firstHitBall {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    (α β l lbar : ℝ) {ξ χ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hχ : ∀ n, Measurable (χ n))
    (u₀ : Fin 2 → ℝ) (δ : ℝ) :
    IsStoppingTime (stochFiltration ξ χ hξ hχ)
      (P.firstHitBall e α β l lbar ξ χ u₀ δ) := by
  intro n
  have hset : {ω | P.firstHitBall e α β l lbar ξ χ u₀ δ ω ≤ (n : WithTop ℕ)} =
      ⋃ k ≤ n, {ω | ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium)‖ < δ} := by
    ext ω; simp only [firstHitBall_def, mem_ofPred_eq, mem_iUnion]
    split_ifs with h
    · rw [Nat.cast_le]
      exact ⟨fun hle ↦ ⟨Nat.find h, hle, Nat.find_spec h⟩,
        fun ⟨_, hk, hspec⟩ ↦ (Nat.find_min' h hspec).trans hk⟩
    · simp only [top_le_iff]
      exact ⟨fun htop ↦ absurd htop (WithTop.natCast_ne_top n),
        fun ⟨k, _, hk⟩ ↦ absurd ⟨k, hk⟩ h⟩
  change MeasurableSet[stochFiltration ξ χ hξ hχ n]
    {ω | P.firstHitBall e α β l lbar ξ χ u₀ δ ω ≤ (n : WithTop ℕ)}
  rw [hset]
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let eL : (Fin 2 → ℝ) ≃L[ℝ] E := e.toContinuousLinearEquiv
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun hk ↦ ?_
  have hm : Measurable[stochFiltration ξ χ hξ hχ k]
      (fun ω ↦ ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium)‖) :=
    (continuous_norm.comp (eL.continuous.comp (continuous_id.sub continuous_const))).measurable.comp
      (P.stronglyAdapted_stochTrajectory α β l lbar ξ χ hξ hχ u₀ k).measurable
  exact (stochFiltration ξ χ hξ hχ).mono hk _ (hm measurableSet_Iio)

/-- Whenever `firstHitBall` equals a finite time `k`, the trajectory lies inside `B_e(K, δ)` at
time `k`. -/
theorem norm_sub_equilibrium_lt_of_firstHitBall_eq_coe {Ω E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) {α β l lbar : ℝ}
    {ξ χ : ℕ → Ω → ℝ} {u₀ : Fin 2 → ℝ} {δ : ℝ} {ω : Ω} {k : ℕ}
    (hk : P.firstHitBall e α β l lbar ξ χ u₀ δ ω = (k : WithTop ℕ)) :
    ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium)‖ < δ := by
  classical
  rw [firstHitBall_def] at hk
  split_ifs at hk with h
  · obtain rfl : Nat.find h = k := WithTop.coe_injective hk
    exact Nat.find_spec h
  · exact absurd hk WithTop.top_ne_coe

private lemma norm_le_norm_toLp_two' (w : Fin 2 → ℝ) : ‖w‖ ≤ ‖WithLp.toLp 2 w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 w))).2 fun i ↦ ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : ‖w i‖ ^ 2 ≤ ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  calc ‖w i‖ = Real.sqrt (‖w i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := Real.sqrt_le_sqrt hsq

/-- Under `StochGlobalCondition` and `NoiseAssumptions2Joint`, for every positive initial state
`u₀ > 0` and every `δ > 0`, the first hitting time `τ = P.firstHitBall e α β l lbar ξ χ u₀ δ`
is a `stochFiltration`-stopping time, satisfies `τ ≠ ⊤` almost surely, and places
`U_k ω ∈ B_e(K, δ)` whenever `τ ω = k`. -/
theorem thm_globstabst0_a {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    (hα_lt : P.tildeAlpha < P.rho1) (hβ_lt : P.tildeBeta < P.rho2)
    {α β l lbar : ℝ} (hcond : P.StochGlobalCondition α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions2Joint ξ χ ν μ)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) {δ : ℝ} (hδ : 0 < δ) :
    let τ := P.firstHitBall e α β l lbar ξ χ u₀ δ
    IsStoppingTime (stochFiltration ξ χ hnoise.toNoiseAssumptions1.measurable_ξ
        hnoise.toNoiseAssumptions1.measurable_χ) τ ∧
      (∀ᵐ ω ∂μ, τ ω ≠ ⊤) ∧
      (∀ ω (k : ℕ), τ ω = (k : WithTop ℕ) →
        ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium)‖ < δ) := by
  intro τ
  refine ⟨P.isStoppingTime_firstHitBall e α β l lbar hnoise.toNoiseAssumptions1.measurable_ξ
      hnoise.toNoiseAssumptions1.measurable_χ u₀ δ, ?_,
    fun ω k hk ↦ P.norm_sub_equilibrium_lt_of_firstHitBall_eq_coe e hk⟩
  have hr : 2 < P.r := hcond.hr_gt_two hα_lt
  have hs : 2 < P.s := hcond.hs_gt_two hβ_lt
  have hctrl := hcond.toStochControlAdmissible
  have hctrl' := stochControlAdmissible_iff.mp hctrl
  let α_lo := α - l; let β_lo := β - lbar
  let α_bar := α + l; let β_bar := β + lbar
  have hα_lo_u : α_lo ∈ Set.Ioo P.tildeAlpha 1 :=
    ⟨hcond.sub_gt_tilde.1, by linarith [hctrl.add_lt_one.1, hctrl'.2.2.1.1]⟩
  have hβ_lo_u : β_lo ∈ Set.Ioo P.tildeBeta 1 :=
    ⟨hcond.sub_gt_tilde.2, by linarith [hctrl.add_lt_one.2, hctrl'.2.2.2.1]⟩
  have hα_bar : α_bar ∈ Set.Ioo P.rho1 1 := hcond.add_mem_Ioo.1
  have hβ_bar : β_bar ∈ Set.Ioo P.rho2 1 := hcond.add_mem_Ioo.2
  have hα_lo_le : α_lo ≤ α_bar := by dsimp [α_lo, α_bar]; linarith [hctrl'.2.2.1.1]
  have hβ_lo_le : β_lo ≤ β_bar := by dsimp [β_lo, β_bar]; linarith [hctrl'.2.2.2.1]
  let m_lo := min (P.underlineC1 α_lo β_lo) (P.underlineC2 α_lo β_lo)
  have hm_pos : 0 < m_lo :=
    lt_min (P.underlineC1_pos hr hs hα_lo_u hβ_lo_u) (P.underlineC2_pos hr hs hα_lo_u hβ_lo_u)
  let h_lo := m_lo / 2
  have hh_lo : h_lo ∈ Set.Ioo 0 m_lo := ⟨half_pos hm_pos, half_lt_self hm_pos⟩
  obtain ⟨S_tilde, hS_tilde⟩ := P.lem_Tninvar_c_uniform hr hs hα_lo_u hβ_lo_u
    ⟨hα_lo_le, hα_bar.2⟩ ⟨hβ_lo_le, hβ_bar.2⟩ hh_lo hu₀
  have hsub_box := P.Dh_subset_expBox hr hs hα_lo_u hβ_lo_u hh_lo
  let ε := min (α_bar - P.rho1) (β_bar - P.rho2)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hα_bar.1) (sub_pos.mpr hβ_bar.1)
  have hl_pos : 0 < l := by linarith [hcond.1.2, hcond.2.1.1]
  have hlbar_pos : 0 < lbar := by linarith [hcond.2.2.1.2, hcond.2.2.2.1]
  let ε₁ := ε / (2 * l); let ε₂ := ε / (2 * lbar)
  have hε₁_pos : 0 < ε₁ := div_pos hε_pos (by positivity)
  have hε₂_pos : 0 < ε₂ := div_pos hε_pos (by positivity)
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let eL : (Fin 2 → ℝ) ≃L[ℝ] E := e.toContinuousLinearEquiv
  let δ₀ := δ / (‖eL.toContinuousLinearMap‖ + 1)
  have hδ₀_pos : 0 < δ₀ := div_pos hδ (by positivity)
  have hδ_e (z : Fin 2 → ℝ) (hz : ‖WithLp.toLp 2 z‖ < δ₀) : ‖e z‖ < δ := by
    have h1 : ‖eL.toContinuousLinearMap‖ * ‖z‖ ≤ (‖eL.toContinuousLinearMap‖ + 1) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg z)
    have h2 : (‖eL.toContinuousLinearMap‖ + 1) * ‖z‖ < (‖eL.toContinuousLinearMap‖ + 1) * δ₀ :=
      mul_lt_mul_of_pos_left ((norm_le_norm_toLp_two' z).trans_lt hz) (by positivity)
    have hnorm := (eL.toContinuousLinearMap.le_opNorm z).trans_lt (h1.trans_lt h2)
    have hmul : (‖eL.toContinuousLinearMap‖ + 1) * δ₀ = δ :=
      mul_div_cancel₀ _ (by positivity : ‖eL.toContinuousLinearMap‖ + 1 ≠ 0)
    change ‖eL.toContinuousLinearMap z‖ < δ
    exact hnorm.trans_eq hmul
  let c_lo := m_lo - h_lo
  have hc_pos : 0 < c_lo := sub_pos.mpr hh_lo.2
  let ψ₀ := P.underlinePsi α_bar β_bar (P.rho0 δ₀ / 2)
  have hψ₀_pos : 0 < ψ₀ := P.underlinePsi_pos hα_bar hβ_bar (half_pos (P.rho0_pos hδ₀_pos))
  let Δ := min P.b P.a * c_lo * ψ₀
  have hΔ_pos : 0 < Δ := mul_pos (mul_pos (lt_min P.b_pos P.a_pos) hc_pos) hψ₀_pos
  let S_good := Nat.floor (2 * P.barM / Δ) + 1
  have hmul_gt : 2 * P.barM < (S_good : ℝ) * Δ := by
    rw [← div_lt_iff₀ hΔ_pos]; dsimp [S_good]; push_cast; exact Nat.lt_floor_add_one _
  filter_upwards [lem_topor hnoise S_good hε₁_pos hε₂_pos (fun _ ↦ S_tilde)] with ω htop
  obtain ⟨N, hN_gt, hgood⟩ := htop
  have hDh (n : ℕ) (hn : S_tilde ≤ n) :
      P.stochTrajectory α β l lbar ξ χ u₀ ω n ∈ P.Dh α_lo β_lo h_lo := by
    rw [P.stochTrajectory_apply]
    refine hS_tilde _ _ (fun k ↦ ?_) (fun k ↦ ?_) n hn
    · have hξm := hnoise.toNoiseAssumptions1.ξ_mem_Icc (k + 1) ω
      have hl_nn : 0 ≤ l := hctrl'.2.2.1.1
      exact ⟨by dsimp [α_lo]; nlinarith [hξm.1], by dsimp [α_bar]; nlinarith [hξm.2]⟩
    · have hχm := hnoise.toNoiseAssumptions1.χ_mem_Icc (k + 1) ω
      have hlb_nn : 0 ≤ lbar := hctrl'.2.2.2.1
      exact ⟨by dsimp [β_lo]; nlinarith [hχm.1], by dsimp [β_bar]; nlinarith [hχm.2]⟩
  have hex_lt : ∃ m < S_good,
      ‖WithLp.toLp 2 (P.stochTrajectory α β l lbar ξ χ u₀ ω (N + m) - P.equilibrium)‖ < δ₀ := by
    by_contra hnone; push Not at hnone
    have hstep (i : ℕ) (hi : i < S_good) :
        P.lyapV (P.stochTrajectory α β l lbar ξ χ u₀ ω (N + i + 1)) -
          P.lyapV (P.stochTrajectory α β l lbar ξ χ u₀ ω (N + i)) ≤ -Δ := by
      have hmem := hDh (N + i) (by omega)
      have hc0 : c_lo ≤ P.stochTrajectory α β l lbar ξ χ u₀ ω (N + i) 0 := by
        rw [mem_Dh_iff] at hmem
        linarith [min_le_left (P.underlineC1 α_lo β_lo) (P.underlineC2 α_lo β_lo), hmem.1.1]
      have hc1 : c_lo ≤ P.stochTrajectory α β l lbar ξ χ u₀ ω (N + i) 1 := by
        rw [mem_Dh_iff] at hmem
        linarith [min_le_right (P.underlineC1 α_lo β_lo) (P.underlineC2 α_lo β_lo), hmem.2.1]
      have hu0_pos : 0 < P.stochTrajectory α β l lbar ξ χ u₀ ω (N + i) 0 := hc_pos.trans_le hc0
      have hu1_pos : 0 < P.stochTrajectory α β l lbar ξ χ u₀ ω (N + i) 1 := hc_pos.trans_le hc1
      have hg := hgood (i + 1) (by omega)
      rw [show N + (i + 1) = N + i + 1 by omega] at hg
      have hα_good : α + l * ξ (N + i + 1) ω ∈ Set.Icc P.rho1 α_bar := by
        have h1 : α + l * (1 - ε₁) = α_bar - ε / 2 := by
          dsimp [α_bar, ε₁]; field_simp [hl_pos.ne']; ring
        have h2 : ε ≤ α_bar - P.rho1 := min_le_left _ _
        exact ⟨by nlinarith [hg.1.1], by nlinarith [hg.1.2]⟩
      have hβ_good : β + lbar * χ (N + i + 1) ω ∈ Set.Icc P.rho2 β_bar := by
        have h1 : β + lbar * (1 - ε₂) = β_bar - ε / 2 := by
          dsimp [β_bar, ε₂]; field_simp [hlbar_pos.ne']; ring
        have h2 : ε ≤ β_bar - P.rho2 := min_le_right _ _
        exact ⟨by nlinarith [hg.2.1], by nlinarith [hg.2.2]⟩
      have hα_ico : α + l * ξ (N + i + 1) ω ∈ Set.Ico P.rho1 1 :=
        ⟨hα_good.1, hα_good.2.trans_lt hα_bar.2⟩
      have hβ_ico : β + lbar * χ (N + i + 1) ω ∈ Set.Ico P.rho2 1 :=
        ⟨hβ_good.1, hβ_good.2.trans_lt hβ_bar.2⟩
      have hdec := (P.deltaLyapV_le_of_mem_Ico hα_ico hβ_ico hu0_pos.le hu1_pos.le).1
      rw [P.stochTrajectory_succ, ← deltaLyapV_def]
      let u := P.stochTrajectory α β l lbar ξ χ u₀ ω (N + i)
      have hpsi_r_nn :
          0 ≤ P.b * u 0 * psiFunc (α + l * ξ (N + i + 1) ω) (P.X (u 0) (u 1)) P.r :=
        mul_nonneg (mul_nonneg P.b_pos.le hu0_pos.le)
          (psiFunc_nonneg (by simpa [rho1_def] using hα_ico.1) hα_ico.2 _)
      have hpsi_s_nn :
          0 ≤ P.a * u 1 * psiFunc (β + lbar * χ (N + i + 1) ω) (P.Y (u 0) (u 1)) P.s :=
        mul_nonneg (mul_nonneg P.a_pos.le hu1_pos.le)
          (psiFunc_nonneg (by simpa [rho2_def] using hβ_ico.1) hβ_ico.2 _)
      rcases le_max_iff.mp (P.lem_XYxy_a_euclidean hδ₀_pos (hnone i hi)).2 with hX | hY
      · have hψ := P.underlinePsi_le_psiFunc_r (ρ_bar2 := β_bar) hα_bar hα_good
          (half_pos (P.rho0_pos hδ₀_pos)) hX
        have hba : min P.b P.a * c_lo ≤ P.b * u 0 :=
          mul_le_mul (min_le_left _ _) hc0 hc_pos.le P.b_pos.le
        have hterm := mul_le_mul hba hψ hψ₀_pos.le (mul_nonneg P.b_pos.le hu0_pos.le)
        change P.deltaLyapV _ _ u ≤ -Δ; dsimp [Δ, ψ₀]; linarith
      · have hψ := P.underlinePsi_le_psiFunc_s (ρ_bar1 := α_bar) hβ_bar hβ_good
          (half_pos (P.rho0_pos hδ₀_pos)) hY
        have hba : min P.b P.a * c_lo ≤ P.a * u 1 :=
          mul_le_mul (min_le_right _ _) hc1 hc_pos.le P.a_pos.le
        have hterm := mul_le_mul hba hψ hψ₀_pos.le (mul_nonneg P.a_pos.le hu1_pos.le)
        change P.deltaLyapV _ _ u ≤ -Δ; dsimp [Δ, ψ₀]; linarith
    have htele : P.lyapV (P.stochTrajectory α β l lbar ξ χ u₀ ω (N + S_good)) -
        P.lyapV (P.stochTrajectory α β l lbar ξ χ u₀ ω N) =
        ∑ i ∈ Finset.range S_good,
          (P.lyapV (P.stochTrajectory α β l lbar ξ χ u₀ ω (N + i + 1)) -
            P.lyapV (P.stochTrajectory α β l lbar ξ χ u₀ ω (N + i))) := by
      clear hstep
      induction S_good with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hsum_le : P.lyapV (P.stochTrajectory α β l lbar ξ χ u₀ ω (N + S_good)) -
        P.lyapV (P.stochTrajectory α β l lbar ξ χ u₀ ω N) ≤ -(S_good : ℝ) * Δ := by
      rw [htele]
      calc ∑ i ∈ Finset.range S_good, _ ≤ ∑ _i ∈ Finset.range S_good, (-Δ) :=
            Finset.sum_le_sum fun i hi ↦ hstep i (Finset.mem_range.mp hi)
        _ = -(S_good : ℝ) * Δ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hMN := P.abs_lyapV_le_barM (hsub_box (hDh N (by omega)))
    have hMS := P.abs_lyapV_le_barM (hsub_box (hDh (N + S_good) (by omega)))
    linarith [(abs_le.mp hMN).2, (abs_le.mp hMS).1]
  obtain ⟨m, _, hm⟩ := hex_lt
  dsimp only [τ]
  rw [firstHitBall_def]
  split_ifs with h'
  · exact WithTop.coe_ne_top
  · exact absurd ⟨N + m, hδ_e _ hm⟩ h'

/-- Under `StochGlobalCondition`, `NoiseAssumptions2Joint`, and the negative expected log-norm
condition `∫ log ‖conjCLM e (J_{α + l ξ₀, β + lbar χ₀})‖ < 0`, for every strictly positive
initial state `u₀ > 0`, `P.stochTrajectory α β l lbar ξ χ u₀ ω` converges to `K` almost surely. -/
theorem thm_globstabst0_b {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    (hα_lt : P.tildeAlpha < P.rho1) (hβ_lt : P.tildeBeta < P.rho2)
    {α β l lbar : ℝ} (hcond : P.StochGlobalCondition α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions2Joint ξ χ ν μ)
    (hlog :
      ∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ < 0)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
      atTop (𝓝 P.equilibrium) := by
  have := hnoise.toNoiseAssumptions1.isProbabilityMeasure_left
  have hex (k : ℕ) : ∃ Ωγ : Set Ω, MeasurableSet Ωγ ∧
      ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) < μ Ωγ ∧
      ∀ ω ∈ Ωγ, Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
        atTop (𝓝 P.equilibrium) := by
    have hγ : (1 / ((k : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    obtain ⟨_, _, _, _, δ, hδ, hloc⟩ :=
      P.thm_locKolm e hcond.toStochControlAdmissible hnoise.toNoiseAssumptions1 hlog hγ
    obtain ⟨hτ, hfin, hball⟩ := P.thm_globstabst0_a e hα_lt hβ_lt hcond hnoise hu₀ hδ
    obtain ⟨Ωγ, hΩγ_meas, hΩγ_lt, hΩγ_prop⟩ :=
      (hloc u₀ _ hτ hfin (Eventually.of_forall hball)).1
    exact ⟨Ωγ, hΩγ_meas, hΩγ_lt, fun ω hω ↦ (hΩγ_prop ω hω).2⟩
  let convSet (k : ℕ) : Set Ω := Classical.choose (hex k)
  have hconv (k : ℕ) := Classical.choose_spec (hex k)
  let A : Set Ω := ⋃ k : ℕ, convSet k
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion fun k ↦ (hconv k).1
  have hμA : μ A = 1 := by
    refine le_antisymm prob_le_one ?_
    have hle : ∀ k : ℕ, ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) ≤ μ A := fun k ↦
      (hconv k).2.1.le.trans (measure_mono (subset_iUnion convSet k))
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have h2 := (ENNReal.continuous_ofReal.tendsto 1).comp h1
      rw [ENNReal.ofReal_one] at h2
      exact h2
    exact le_of_tendsto htend (Eventually.of_forall hle)
  have hae : ∀ᵐ ω ∂μ, ω ∈ A := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hA_meas).mpr hμA
  filter_upwards [hae] with ω hω
  obtain ⟨k, hk⟩ := mem_iUnion.mp hω
  exact (hconv k).2.2 ω hk

/-- Combined almost-sure finite hitting and global asymptotic stability theorem under
`StochGlobalCondition` and `NoiseAssumptions2Joint`. -/
theorem thm_globstabst0 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    (hα_lt : P.tildeAlpha < P.rho1) (hβ_lt : P.tildeBeta < P.rho2)
    {α β l lbar : ℝ} (hcond : P.StochGlobalCondition α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions2Joint ξ χ ν μ)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    (∀ δ > 0,
      let τ := P.firstHitBall e α β l lbar ξ χ u₀ δ
      IsStoppingTime (stochFiltration ξ χ hnoise.toNoiseAssumptions1.measurable_ξ
          hnoise.toNoiseAssumptions1.measurable_χ) τ ∧
        (∀ᵐ ω ∂μ, τ ω ≠ ⊤) ∧
        (∀ ω (k : ℕ), τ ω = (k : WithTop ℕ) →
          ‖e (P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium)‖ < δ)) ∧
      ((∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ < 0) →
        ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
          atTop (𝓝 P.equilibrium)) :=
  ⟨fun _ hδ ↦ P.thm_globstabst0_a e hα_lt hβ_lt hcond hnoise hu₀ hδ,
    fun hlog ↦ P.thm_globstabst0_b e hα_lt hβ_lt hcond hnoise hlog hu₀⟩

/-- Almost-sure global asymptotic stability specialization of `thm_globstabst0_b` under
`NoiseAssumptions2` together with `IndepFun (ξ 0) (χ 0) μ`. -/
theorem thm_globstabst0_indep {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    (hα_lt : P.tildeAlpha < P.rho1) (hβ_lt : P.tildeBeta < P.rho2)
    {α β l lbar : ℝ} (hcond : P.StochGlobalCondition α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions2 ξ χ ν μ) (hind : IndepFun (ξ 0) (χ 0) μ)
    (hlog :
      ∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ < 0)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
      atTop (𝓝 P.equilibrium) :=
  P.thm_globstabst0_b e hα_lt hβ_lt hcond (.of_indep_noise2 hnoise hind) hlog hu₀

/-- Almost-sure global asymptotic stability specialization to shared noise `χ = ξ`. -/
theorem thm_globstabst0_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    (hα_lt : P.tildeAlpha < P.rho1) (hβ_lt : P.tildeBeta < P.rho2)
    {α β l lbar : ℝ} (hcond : P.StochGlobalCondition α β l lbar)
    {ξ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions2 ξ ξ ν μ)
    (hlog :
      ∫ ω, Real.log ‖conjCLM e (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * ξ 0 ω))‖ ∂μ < 0)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ ξ u₀ ω n)
      atTop (𝓝 P.equilibrium) :=
  P.thm_globstabst0_b e hα_lt hβ_lt hcond (.of_noise2_eq hnoise) hlog hu₀

/-- Under `StochGlobalCondition` and `NoiseAssumptions2Joint`, if there exists `δ₀ > 0` such that
all deterministic variable-control trajectories starting in `B(K, δ₀)` with controls in
`[α - l, α + l] × [β - lbar, β + lbar]` converge to `K`, then the stochastic trajectory converges to
`K` almost surely for any positive `u₀ > 0`. -/
theorem cor_globstabst0 {Ω : Type*} [MeasurableSpace Ω]
    (hα_lt : P.tildeAlpha < P.rho1) (hβ_lt : P.tildeBeta < P.rho2)
    {α β l lbar : ℝ} (hcond : P.StochGlobalCondition α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions2Joint ξ χ ν μ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hdet : ∀ (α' β' : ℕ → ℝ),
      (∀ n, α' (n + 1) ∈ Set.Icc (α - l) (α + l)) →
      (∀ n, β' (n + 1) ∈ Set.Icc (β - lbar) (β + lbar)) →
      ∀ v₀ : Fin 2 → ℝ, ‖v₀ - P.equilibrium‖ < δ₀ →
        Tendsto (fun n : ℕ ↦ P.varTrajectory α' β' v₀ n) atTop (𝓝 P.equilibrium))
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
      atTop (𝓝 P.equilibrium) := by
  have hctrl := stochControlAdmissible_iff.mp hcond.toStochControlAdmissible
  obtain ⟨_, hfin, hball⟩ := P.thm_globstabst0_a (LinearEquiv.refl ℝ (Fin 2 → ℝ))
    hα_lt hβ_lt hcond hnoise hu₀ hδ₀
  filter_upwards [hfin] with ω hω
  cases hτ : P.firstHitBall (LinearEquiv.refl ℝ (Fin 2 → ℝ)) α β l lbar ξ χ u₀ δ₀ ω with
  | top => exact (hω hτ).elim
  | coe k =>
    have hk_ball : ‖P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium‖ < δ₀ :=
      hball ω k hτ
    have hshift := hdet (fun m ↦ α + l * ξ (k + m) ω) (fun m ↦ β + lbar * χ (k + m) ω)
      (fun n ↦ by
        have hξm := hnoise.toNoiseAssumptions1.ξ_mem_Icc (k + (n + 1)) ω
        have hl_nn : 0 ≤ l := hctrl.2.2.1.1
        exact ⟨by nlinarith [hξm.1], by nlinarith [hξm.2]⟩)
      (fun n ↦ by
        have hχm := hnoise.toNoiseAssumptions1.χ_mem_Icc (k + (n + 1)) ω
        have hlb_nn : 0 ≤ lbar := hctrl.2.2.2.1
        exact ⟨by nlinarith [hχm.1], by nlinarith [hχm.2]⟩)
      _ hk_ball
    refine (tendsto_add_atTop_iff_nat k).mp ?_
    simpa only [Nat.add_comm _ k, P.stochTrajectory_add,
      P.stochTrajectory_apply] using hshift

end RickerParams

end StoppingTimeAndMainTheorem

end Papers.arxiv_2512_10919
