module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.StochasticRates

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minibatch Variance Bounds and Non-Asymptotic Convergence Rates for S-IGAHD

Minibatch conditional second-moment bounds (`eq:sig1uboundNk`--`eq:sig2uboundNk`), minibatch
schedule variance summability conditions, polynomial minibatch schedule regimes (`rem:conv_sto`),
and fixed-batch expectation convergence rates for general and `O(1 / k)` step-size schedules
(Remark 3.1, `rem:conv_sto`) for S-IGAHD.

## Main declarations

* `Papers.«arxiv-2509.19561».integral_norm_sq_le_of_condSqNorm_le`
* `Papers.«arxiv-2509.19561».minibatch_stoch_condSqNorm_bounds`
* `Papers.«arxiv-2509.19561».stochL2VarSummable_of_minibatch_schedule`
* `Papers.«arxiv-2509.19561».stochVarSummable_of_minibatch_schedule`
* `Papers.«arxiv-2509.19561».stoch_obj_exp_rate_const_batch_general`
* `Papers.«arxiv-2509.19561».stoch_obj_exp_rate_const_batch`
* `Papers.«arxiv-2509.19561».stoch_obj_exp_rate_const_batch_inv_step`
* `Papers.«arxiv-2509.19561».stoch_obj_exp_rate_const_batch_accuracy`
* `Papers.«arxiv-2509.19561».stoch_minibatch_poly_regime_one`
* `Papers.«arxiv-2509.19561».stoch_minibatch_poly_regime_one_of_minibatch`
* `Papers.«arxiv-2509.19561».stoch_minibatch_poly_regime_two`
* `Papers.«arxiv-2509.19561».stoch_minibatch_poly_regime_two_of_minibatch`
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

/-! ### Minibatch Conditional Second-Moment Bounds -/

section MinibatchBounds
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}

/-- On a probability space, a constant conditional second-moment bound implies the same upper
bound on the unconditional second moment `∫ ‖Z‖² ∂μ`. -/
theorem integral_norm_sq_le_of_condSqNorm_le [NormedAddCommGroup H]
    {m : MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {Z : Ω → H} {C : ℝ} (hbound : condSqNorm m μ Z ≤ᵐ[μ] fun _ ↦ C) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂μ ≤ C := by
  rw [← integral_condSqNorm hm Z]
  exact (integral_mono_ae (integrable_condSqNorm m μ Z) (integrable_const C) hbound).trans_eq
    (by simp)

private lemma memLp_finset_sum_mb [NormedAddCommGroup H] {μ : Measure[mΩ] Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → H} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_gradf_comp_mb [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {Z : Ω → H} (hZ : MemLp Z 2 μ) :
    MemLp (fun ω ↦ gradf (Z ω)) 2 μ := by
  refine MemLp.mono' ((hZ.norm.const_smul L).add (memLp_const ‖gradf 0‖))
    (hsmooth.continuous_grad.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (ae_of_all μ fun ω ↦ ?_)
  calc ‖gradf (Z ω)‖ = ‖(gradf (Z ω) - gradf 0) + gradf 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradf (Z ω) - gradf 0‖ + ‖gradf 0‖ := norm_add_le _ _
    _ ≤ L * ‖Z ω‖ + ‖gradf 0‖ := by linarith [by simpa [sub_zero] using hsmooth.lipschitz (Z ω) 0]

private lemma condSqNorm_minibatch_div_le [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m₁ m₂ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) {N : ℕ} (hN : 0 < N) {g : Fin N → Ω → H}
    {μGrad M : Ω → H} {G : ℝ}
    (hM_eq : ∀ ω, M ω = miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω)
    (hg : ∀ i, MemLp (g i) 2 μ) (hμGrad_m : AEStronglyMeasurable[m₂] μGrad μ)
    (hμGrad : MemLp μGrad 2 μ)
    (horth : ∀ i j, i ≠ j → μ[fun ω ↦ ⟪g i ω - μGrad ω, g j ω - μGrad ω⟫_ℝ | m₂] =ᵐ[μ] 0)
    (hunb : μ[g ⟨0, hN⟩ | m₂] =ᵐ[μ] μGrad)
    (hident : ∀ i, μ[fun ω ↦ ‖g i ω - μGrad ω‖ ^ 2 | m₂] =ᵐ[μ]
      μ[fun ω ↦ ‖g ⟨0, hN⟩ ω - μGrad ω‖ ^ 2 | m₂])
    (hbound : μ[fun ω ↦ ‖g ⟨0, hN⟩ ω‖ ^ 2 | m₁] ≤ᵐ[μ] fun _ ↦ G ^ 2) :
    condSqNorm m₁ μ M ≤ᵐ[μ] fun _ ↦ G ^ 2 / (N : ℝ) := by
  have hmb := minibatch_condSqNorm_tower_le hm₁ hm₂ hN hg hμGrad_m hμGrad horth hunb hident
  rw [show (fun ω ↦ miniBatchAvg (fun i ↦ g i ω) Finset.univ - μGrad ω) = M from
    funext fun ω ↦ (hM_eq ω).symm] at hmb
  filter_upwards [hmb, condSqNorm_ae_eq_condExp m₁ μ (g ⟨0, hN⟩), hbound] with ω h1 hc h2
  rw [div_eq_inv_mul]; exact h1.trans (mul_le_mul_of_nonneg_left (hc ▸ h2) (by positivity))

/-- Minibatch S-IGAHD conditional second-moment bounds (`eq:sig1uboundNk`--`eq:sig2uboundNk`)
for i.i.d. `miniBatchAvg` estimators of sizes `Nx`, `NxPrev`, and `Ny`. -/
theorem minibatch_stoch_condSqNorm_bounds [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] {f : H → ℝ} {gradf : H → H}
    {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H} {s β : ℕ → ℝ} {α L : ℝ}
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {Nx NxPrev Ny : ℕ → ℕ} (hNx : ∀ k, 0 < Nx k) (hNxPrev : ∀ k, 0 < NxPrev k)
    (hNy : ∀ k, 0 < Ny k) {gx : ∀ k, Fin (Nx k) → Ω → H}
    {gxPrev : ∀ k, Fin (NxPrev k) → Ω → H} {gy : ∀ k, Fin (Ny k) → Ω → H}
    (hGx : ∀ k ω, Gx k ω = miniBatchAvg (fun i ↦ gx k i ω) Finset.univ)
    (hGxPrev : ∀ k ω, GxPrev k ω = miniBatchAvg (fun i ↦ gxPrev k i ω) Finset.univ)
    (hGy : ∀ k ω, Gy k ω = miniBatchAvg (fun i ↦ gy k i ω) Finset.univ)
    (hgx_lp : ∀ k i, MemLp (gx k i) 2 μ) (hgxPrev_lp : ∀ k i, MemLp (gxPrev k i) 2 μ)
    (hgy_lp : ∀ k i, MemLp (gy k i) 2 μ)
    (horth_x : ∀ k i j, i ≠ j →
      μ[fun ω ↦ ⟪gx k i ω - gradf (x k ω), gx k j ω - gradf (x k ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0)
    (horth_xPrev : ∀ k i j, i ≠ j →
      μ[fun ω ↦ ⟪gxPrev k i ω - gradf (x (k - 1) ω),
        gxPrev k j ω - gradf (x (k - 1) ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0)
    (horth_y : ∀ k i j, i ≠ j →
      μ[fun ω ↦ ⟪gy k i ω - gradf (y k ω), gy k j ω - gradf (y k ω)⟫_ℝ | 𝒢 k] =ᵐ[μ] 0)
    (hunb_x : ∀ k, μ[gx k ⟨0, hNx k⟩ | ℱ k] =ᵐ[μ] fun ω ↦ gradf (x k ω))
    (hunb_xPrev : ∀ k, μ[gxPrev k ⟨0, hNxPrev k⟩ | ℱ k] =ᵐ[μ] fun ω ↦ gradf (x (k - 1) ω))
    (hunb_y : ∀ k, μ[gy k ⟨0, hNy k⟩ | 𝒢 k] =ᵐ[μ] fun ω ↦ gradf (y k ω))
    (hident_x : ∀ k i, μ[fun ω ↦ ‖gx k i ω - gradf (x k ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
      μ[fun ω ↦ ‖gx k ⟨0, hNx k⟩ ω - gradf (x k ω)‖ ^ 2 | ℱ k])
    (hident_xPrev : ∀ k i, μ[fun ω ↦ ‖gxPrev k i ω - gradf (x (k - 1) ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
      μ[fun ω ↦ ‖gxPrev k ⟨0, hNxPrev k⟩ ω - gradf (x (k - 1) ω)‖ ^ 2 | ℱ k])
    (hident_y : ∀ k i, μ[fun ω ↦ ‖gy k i ω - gradf (y k ω)‖ ^ 2 | 𝒢 k] =ᵐ[μ]
      μ[fun ω ↦ ‖gy k ⟨0, hNy k⟩ ω - gradf (y k ω)‖ ^ 2 | 𝒢 k])
    {G : ℝ}
    (hbound_x : ∀ k, μ[fun ω ↦ ‖gx k ⟨0, hNx k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2)
    (hbound_xPrev : ∀ k, μ[fun ω ↦ ‖gxPrev k ⟨0, hNxPrev k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2)
    (hbound_y : ∀ k, μ[fun ω ↦ ‖gy k ⟨0, hNy k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2) :
    (∀ k, condSqNorm (ℱ k) μ (Mx k) ≤ᵐ[μ] fun _ ↦ G ^ 2 / (Nx k : ℝ)) ∧
      (∀ k, condSqNorm (ℱ k) μ (MxPrev k) ≤ᵐ[μ] fun _ ↦ G ^ 2 / (NxPrev k : ℝ)) ∧
      (∀ k, condSqNorm (ℱ k) μ (My k) ≤ᵐ[μ] fun _ ↦ G ^ 2 / (Ny k : ℝ)) := by
  have hlip := hprob.hasLipschitzGrad
  refine ⟨fun k ↦ condSqNorm_minibatch_div_le le_rfl (ℱ.le k) (hNx k)
      (fun ω ↦ by rw [← hGx k ω, h.mx_eq k ω]) (hgx_lp k)
      (hlip.continuous_grad.comp_stronglyMeasurable (h.stronglyMeasurable_x k)).aestronglyMeasurable
      (memLp_gradf_comp_mb hlip (h.memLp_x hlip k)) (horth_x k) (hunb_x k) (hident_x k)
      (hbound_x k),
    fun k ↦ condSqNorm_minibatch_div_le le_rfl (ℱ.le k) (hNxPrev k)
      (fun ω ↦ by rw [← hGxPrev k ω, h.mxPrev_eq k ω]) (hgxPrev_lp k)
      (hlip.continuous_grad.comp_stronglyMeasurable
        ((h.stronglyMeasurable_x (k - 1)).mono (ℱ.mono (Nat.sub_le k 1)))).aestronglyMeasurable
      (memLp_gradf_comp_mb hlip (h.memLp_x hlip (k - 1))) (horth_xPrev k) (hunb_xPrev k)
      (hident_xPrev k) (hbound_xPrev k),
    fun k ↦ ?_⟩
  have hGy_lp : MemLp (Gy k) 2 μ := by
    rw [show Gy k = (Ny k : ℝ)⁻¹ • ∑ i : Fin (Ny k), gy k i by
      ext ω; rw [hGy k ω, miniBatchAvg_def, Finset.card_univ, Fintype.card_fin,
        Pi.smul_apply, Finset.sum_apply]]
    exact (memLp_finset_sum_mb Finset.univ fun i _ ↦ hgy_lp k i).const_smul _
  exact condSqNorm_minibatch_div_le (h.filtration_le_mid k) (h.mid_le_ambient k) (hNy k)
    (fun ω ↦ by rw [← hGy k ω, h.my_eq k ω]) (hgy_lp k)
    (hlip.continuous_grad.comp_stronglyMeasurable (h.stronglyMeasurable_y k)).aestronglyMeasurable
    (by rw [show (fun ω ↦ gradf (y k ω)) = Gy k - My k by
      ext ω; rw [Pi.sub_apply, h.my_eq k ω]; abel]; exact hGy_lp.sub (h.memLp_my k))
    (horth_y k) (hunb_y k) (hident_y k) (hbound_y k)

end MinibatchBounds

/-! ### Minibatch Schedule Variance Summability (`rem:conv_sto`) -/

section MinibatchSummability
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]

private lemma summable_weighted_sq_of_batch_le {μ : Measure[mΩ] Ω} {M : ℕ → Ω → H}
    {s : ℕ → ℝ} {N Nmin : ℕ → ℕ} {G : ℝ} (hNmin : ∀ k, 1 ≤ Nmin k) (hle : ∀ k, Nmin k ≤ N k)
    (hM : ∀ k, ∫ ω, ‖M k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N k : ℝ))
    (hsum : Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 / (Nmin k : ℝ))) :
    Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖M k ω‖ ^ 2 ∂μ) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (fun k ↦ ?_) (hsum.mul_left (G ^ 2))
  have hdiv : G ^ 2 / (N k : ℝ) ≤ G ^ 2 / (Nmin k : ℝ) :=
    div_le_div_of_nonneg_left (sq_nonneg G) (Nat.cast_pos.2 (hNmin k)) (Nat.cast_le.2 (hle k))
  have hmul := mul_le_mul_of_nonneg_left ((hM k).trans hdiv) (sq_nonneg (s k * (k : ℝ)))
  linarith [show (s k * (k : ℝ)) ^ 2 * (G ^ 2 / (Nmin k : ℝ)) =
    G ^ 2 * (s k ^ 2 * (k : ℝ) ^ 2 / (Nmin k : ℝ)) by ring]

/-- Sufficient minibatch schedule condition for `StochL2VarSummable` (`rem:conv_sto`) when
`∑ s_k² k² / min(N^x_k, N^{x⁻}_k, N^y_k) < ∞`. -/
theorem stochL2VarSummable_of_minibatch_schedule {μ : Measure[mΩ] Ω}
    {Mx MxPrev My : ℕ → Ω → H} {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) {Nx NxPrev Ny : ℕ → ℕ}
    (hNx : ∀ k, 1 ≤ Nx k) (hNxPrev : ∀ k, 1 ≤ NxPrev k) (hNy : ∀ k, 1 ≤ Ny k) {G : ℝ}
    (hMx : ∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (Nx k : ℝ))
    (hMxPrev : ∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (NxPrev k : ℝ))
    (hMy : ∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (Ny k : ℝ))
    (hratio : ∃ C : ℝ, ∀ k ≥ 1, s (k - 1) ≤ C * s k)
    (hsum : Summable (fun k : ℕ ↦
      s k ^ 2 * (k : ℝ) ^ 2 / ((min (min (Nx k) (NxPrev k)) (Ny k) : ℕ) : ℝ))) :
    StochL2VarSummable μ Mx MxPrev My s := by
  let Nmin : ℕ → ℕ := fun k ↦ min (min (Nx k) (NxPrev k)) (Ny k)
  have hNmin : ∀ k, 1 ≤ Nmin k := fun k ↦ le_min (le_min (hNx k) (hNxPrev k)) (hNy k)
  exact StochL2VarSummable.of_step_ratio hs hratio
    (summable_weighted_sq_of_batch_le hNmin (fun k ↦ (min_le_left _ _).trans (min_le_left _ _))
      hMx hsum)
    (summable_weighted_sq_of_batch_le hNmin (fun k ↦ (min_le_left _ _).trans (min_le_right _ _))
      hMxPrev hsum)
    (summable_weighted_sq_of_batch_le hNmin (fun k ↦ min_le_right _ _) hMy hsum)

/-- Sufficient minibatch schedule condition for `StochVarSummable` on finite measure spaces
(`rem:conv_sto`). -/
theorem stochVarSummable_of_minibatch_schedule {ℱ : Filtration ℕ mΩ} {μ : Measure[mΩ] Ω}
    [IsFiniteMeasure μ] {Mx MxPrev My : ℕ → Ω → H} {s : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k)
    {Nx NxPrev Ny : ℕ → ℕ} (hNx : ∀ k, 1 ≤ Nx k) (hNxPrev : ∀ k, 1 ≤ NxPrev k)
    (hNy : ∀ k, 1 ≤ Ny k) {G : ℝ}
    (hMx : ∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (Nx k : ℝ))
    (hMxPrev : ∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (NxPrev k : ℝ))
    (hMy : ∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (Ny k : ℝ))
    (hratio : ∃ C : ℝ, ∀ k ≥ 1, s (k - 1) ≤ C * s k)
    (hsum : Summable (fun k : ℕ ↦
      s k ^ 2 * (k : ℝ) ^ 2 / ((min (min (Nx k) (NxPrev k)) (Ny k) : ℕ) : ℝ))) :
    StochVarSummable ℱ μ Mx MxPrev My s :=
  (stochL2VarSummable_of_minibatch_schedule hs hNx hNxPrev hNy hMx hMxPrev hMy hratio
    hsum).toStochVarSummable hs

end MinibatchSummability

/-! ### Fixed-Batch Non-Asymptotic Expectation Rates (`rem:conv_sto`) -/

section ConstantBatchRates
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
  {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
  {s β : ℕ → ℝ} {α L : ℝ}

private lemma stoch_obj_exp_rate_const_batch_weighted (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {N : ℕ} (hN : 1 ≤ N) {G : ℝ}
    (hMx : ∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hMxPrev : ∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hMy : ∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    {k : ℕ} (hk : lyapStartIndex α ≤ k) {w : ℕ → ℝ}
    (hw : ∀ i ∈ Finset.Ico (lyapStartIndex α) k, (1 / 4 : ℝ) * s (i - 1) ^ 2 + 5 * s i ^ 2 ≤ w i) :
    ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ((α - 1) ^ 2 * ∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ +
        (G ^ 2 / (N : ℝ)) * ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 * w i) /
      (s k * ((k : ℝ) - 1) ^ 2) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (two_le_lyapStartIndex α).trans hk
  have hden_pos : 0 < s k * ((k : ℝ) - 1) ^ 2 :=
    mul_pos (h.step_pos k) (sq_pos_of_pos (by linarith))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hG_nn : 0 ≤ G ^ 2 / (N : ℝ) := by positivity
  have hq : ∀ j : ℕ, β j ^ 2 * s j ≤ (1 / 4 : ℝ) * s j ^ 2 := fun j ↦ by
    have h1 := pow_le_pow_left₀ (h.beta_nonneg j) (h.beta_lt_half_sqrt j).le 2
    rw [div_pow, Real.sq_sqrt (h.step_nonneg j)] at h1
    linarith [mul_le_mul_of_nonneg_right h1 (h.step_nonneg j),
      show s j / 4 * s j = (1 / 4 : ℝ) * s j ^ 2 by ring]
  have hsum_le : ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 *
        ∫ ω, stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
          (fun n ↦ condStd (ℱ n) μ (MxPrev n)) (fun n ↦ condStd (ℱ n) μ (My n)) s β i ω ∂μ ≤
      (G ^ 2 / (N : ℝ)) * ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 * w i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have h1 := (integrable_condSqNorm (ℱ i) μ (Mx i)).const_mul (4 * β i ^ 2 * s i)
    have h2 := (integrable_condSqNorm (ℱ i) μ (MxPrev i)).const_mul (β (i - 1) ^ 2 * s (i - 1))
    have h3 := (integrable_condSqNorm (ℱ i) μ (My i)).const_mul (4 * s i ^ 2)
    have h12 : Integrable (fun ω ↦ (4 * β i ^ 2 * s i) * condSqNorm (ℱ i) μ (Mx i) ω +
        (β (i - 1) ^ 2 * s (i - 1)) * condSqNorm (ℱ i) μ (MxPrev i) ω) μ := h1.add h2
    have heq : (fun ω ↦ stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
        (fun n ↦ condStd (ℱ n) μ (MxPrev n)) (fun n ↦ condStd (ℱ n) μ (My n)) s β i ω) =
        fun ω ↦ ((4 * β i ^ 2 * s i) * condSqNorm (ℱ i) μ (Mx i) ω +
          (β (i - 1) ^ 2 * s (i - 1)) * condSqNorm (ℱ i) μ (MxPrev i) ω) +
          (4 * s i ^ 2) * condSqNorm (ℱ i) μ (My i) ω := by
      ext ω; simp only [stochErrorCoeff_apply, condStd_sq]
    have hint_eq : ∫ ω, stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
        (fun n ↦ condStd (ℱ n) μ (MxPrev n)) (fun n ↦ condStd (ℱ n) μ (My n)) s β i ω ∂μ =
        4 * β i ^ 2 * s i * (∫ ω, ‖Mx i ω‖ ^ 2 ∂μ) +
          β (i - 1) ^ 2 * s (i - 1) * (∫ ω, ‖MxPrev i ω‖ ^ 2 ∂μ) +
          4 * s i ^ 2 * (∫ ω, ‖My i ω‖ ^ 2 ∂μ) := by
      rw [heq, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_condSqNorm (ℱ.le i), integral_condSqNorm (ℱ.le i),
        integral_condSqNorm (ℱ.le i)]
    rw [hint_eq]
    have hm1 := mul_le_mul_of_nonneg_left (hMx i)
      (mul_nonneg (mul_nonneg zero_le_four (sq_nonneg (β i))) (h.step_nonneg i))
    have hm2 := mul_le_mul_of_nonneg_left (hMxPrev i)
      (mul_nonneg (sq_nonneg (β (i - 1))) (h.step_nonneg (i - 1)))
    have hm3 := mul_le_mul_of_nonneg_left (hMy i) (mul_nonneg zero_le_four (sq_nonneg (s i)))
    have herr : 4 * β i ^ 2 * s i * (∫ ω, ‖Mx i ω‖ ^ 2 ∂μ) +
        β (i - 1) ^ 2 * s (i - 1) * (∫ ω, ‖MxPrev i ω‖ ^ 2 ∂μ) +
        4 * s i ^ 2 * (∫ ω, ‖My i ω‖ ^ 2 ∂μ) ≤ (G ^ 2 / (N : ℝ)) * w i := by
      linarith [mul_le_mul_of_nonneg_right (show 4 * β i ^ 2 * s i ≤ s i ^ 2 by linarith [hq i])
        hG_nn, mul_le_mul_of_nonneg_right (hq (i - 1)) hG_nn,
        mul_le_mul_of_nonneg_left (hw i hi) hG_nn]
    linarith [mul_le_mul_of_nonneg_left herr (sq_nonneg (i : ℝ)),
      show (i : ℝ) ^ 2 * ((G ^ 2 / (N : ℝ)) * w i) =
        (G ^ 2 / (N : ℝ)) * ((i : ℝ) ^ 2 * w i) by ring]
  exact (stoch_obj_exp_rate hprob h hxStar hk).trans
    (div_le_div_of_nonneg_right (by linarith) hden_pos.le)

/-- Non-asymptotic expectation objective convergence bound for fixed minibatch size `N ≥ 1`
without step-ratio assumptions (`rem:conv_sto`). -/
theorem stoch_obj_exp_rate_const_batch_general (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {N : ℕ} (hN : 1 ≤ N) {G : ℝ}
    (hMx : ∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hMxPrev : ∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hMy : ∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    {k : ℕ} (hk : lyapStartIndex α ≤ k) :
    ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ((α - 1) ^ 2 * ∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ +
        (G ^ 2 / (N : ℝ)) * ∑ i ∈ Finset.Ico (lyapStartIndex α) k,
          (i : ℝ) ^ 2 * ((1 / 4 : ℝ) * s (i - 1) ^ 2 + 5 * s i ^ 2)) /
      (s k * ((k : ℝ) - 1) ^ 2) :=
  stoch_obj_exp_rate_const_batch_weighted hprob h hxStar hN hMx hMxPrev hMy hk fun _ _ ↦ le_rfl

/-- Non-asymptotic expectation objective convergence bound for fixed minibatch size `N ≥ 1`
under consecutive step-ratio control `s (i - 1) ≤ 2 * s i` (Remark 3.1, `rem:conv_sto`). -/
theorem stoch_obj_exp_rate_const_batch (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {N : ℕ} (hN : 1 ≤ N) {G : ℝ}
    (hMx : ∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hMxPrev : ∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hMy : ∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hstep_ratio : ∀ i ≥ 1, s (i - 1) ≤ 2 * s i) {k : ℕ} (hk : lyapStartIndex α ≤ k) :
    ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      ((α - 1) ^ 2 * ∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ +
        (6 * G ^ 2 / (N : ℝ)) * ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 * s i ^ 2) /
      (s k * ((k : ℝ) - 1) ^ 2) := by
  have hw := stoch_obj_exp_rate_const_batch_weighted hprob h hxStar hN hMx hMxPrev hMy hk
    (w := fun i ↦ 6 * s i ^ 2) fun i hi ↦ by
      have hi1 : 1 ≤ i := (one_le_lyapStartIndex α).trans (Finset.mem_Ico.1 hi).1
      linarith [pow_le_pow_left₀ (h.step_nonneg (i - 1)) (hstep_ratio i hi1) 2]
  rwa [show (G ^ 2 / (N : ℝ)) * ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 * (6 * s i ^ 2) =
      (6 * G ^ 2 / (N : ℝ)) * ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 * s i ^ 2 by
    rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext i; ring] at hw

/-- Explicit `O(1 / k + 1 / N)` expectation objective convergence bound for fixed minibatch size
`N ≥ 1` and `s k = s₀ / (k + 1)` (Remark 3.1, `rem:conv_sto`). -/
theorem stoch_obj_exp_rate_const_batch_inv_step (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {N : ℕ} (hN : 1 ≤ N) {G : ℝ}
    (hMx : ∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hMxPrev : ∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hMy : ∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hs_inv : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1))
    {k : ℕ} (hk : max (lyapStartIndex α) 3 ≤ k) :
    ∫ ω, (f (x k ω) - f xStar) ∂μ ≤
      (4 * (α - 1) ^ 2 * ∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ) /
        (s₀ * (k : ℝ)) + 24 * s₀ * G ^ 2 / (N : ℝ) := by
  have hstep_ratio : ∀ i ≥ 1, s (i - 1) ≤ 2 * s i := fun i hi ↦ by
    rw [hs_inv (i - 1), hs_inv i,
      show ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) by exact_mod_cast Nat.sub_add_cancel hi,
      show 2 * (s₀ / ((i : ℝ) + 1)) = (2 * s₀) / ((i : ℝ) + 1) by ring,
      div_le_div_iff₀ (Nat.cast_pos.2 hi) (by positivity)]
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    nlinarith
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right _ 3).trans hk
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsum_le :
      ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 * s i ^ 2 ≤ s₀ ^ 2 * (k : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ s₀ ^ 2) fun i _ ↦ ?_).trans ?_
    · rw [hs_inv i, div_pow]
      have hdiv := div_le_one_of_le₀
        (pow_le_pow_left₀ (Nat.cast_nonneg i) (by linarith : (i : ℝ) ≤ (i : ℝ) + 1) 2)
        (by positivity : (0 : ℝ) ≤ ((i : ℝ) + 1) ^ 2)
      linarith [mul_le_mul_of_nonneg_left hdiv (sq_nonneg s₀),
        show (i : ℝ) ^ 2 * (s₀ ^ 2 / ((i : ℝ) + 1) ^ 2) =
          s₀ ^ 2 * ((i : ℝ) ^ 2 / ((i : ℝ) + 1) ^ 2) by ring]
    · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le k (lyapStartIndex α) :
          ((k - lyapStartIndex α : ℕ) : ℝ) ≤ (k : ℝ)) (sq_nonneg s₀)).trans_eq (mul_comm _ _)
  have hden_low : s₀ * (k : ℝ) / 4 ≤ s k * ((k : ℝ) - 1) ^ 2 := by
    rw [hs_inv k]
    have h1 : (k : ℝ) / 4 ≤ ((k : ℝ) - 1) ^ 2 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    linarith [mul_le_mul_of_nonneg_left h1 hs₀.le,
      show s₀ * ((k : ℝ) / 4) = s₀ * (k : ℝ) / 4 by ring,
      show s₀ * (((k : ℝ) - 1) ^ 2 / ((k : ℝ) + 1)) =
        s₀ / ((k : ℝ) + 1) * ((k : ℝ) - 1) ^ 2 by ring]
  let V₀ : ℝ := ∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ
  let S : ℝ := ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 * s i ^ 2
  have hV_nn : 0 ≤ V₀ := integral_nonneg fun ω ↦ stochLyapV_nonneg hxStar (h.step_nonneg _) ω
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnum_le : (α - 1) ^ 2 * V₀ + (6 * G ^ 2 / (N : ℝ)) * S ≤
      (α - 1) ^ 2 * V₀ + (6 * G ^ 2 / (N : ℝ)) * (s₀ ^ 2 * (k : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 6 * G ^ 2 / (N : ℝ))]
  have hdiv1 := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ (α - 1) ^ 2 * V₀ + (6 * G ^ 2 / (N : ℝ)) * S)
    (by positivity : 0 < s₀ * (k : ℝ) / 4) hden_low
  have hdiv2 := div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ s₀ * (k : ℝ) / 4)
  have heq : ((α - 1) ^ 2 * V₀ + (6 * G ^ 2 / (N : ℝ)) * (s₀ ^ 2 * (k : ℝ))) /
      (s₀ * (k : ℝ) / 4) = (4 * (α - 1) ^ 2 * V₀) / (s₀ * (k : ℝ)) + 24 * s₀ * G ^ 2 / (N : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    field_simp [hs₀.ne', hk_ne, hN_pos.ne']; ring
  exact (stoch_obj_exp_rate_const_batch hprob h hxStar hN hMx hMxPrev hMy
    hstep_ratio ((le_max_left _ 3).trans hk)).trans (hdiv1.trans (hdiv2.trans (le_of_eq heq)))

end ConstantBatchRates

/-! ### Polynomial Step-Size and Minibatch Schedule Regimes (`rem:conv_sto`) -/

section PolynomialMinibatchSchedules
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
  {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
  {s β : ℕ → ℝ} {α L : ℝ}

private lemma poly_step_ratio {s₀ p : ℝ} (hs₀ : 0 < s₀) (hp : 0 ≤ p)
    (hs_poly : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1) ^ p) :
    ∃ C : ℝ, ∀ k ≥ 1, s (k - 1) ≤ C * s k := by
  refine ⟨(2 : ℝ) ^ p, fun k hk ↦ ?_⟩
  rw [hs_poly (k - 1), hs_poly k,
    show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel hk]
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiv_le : ((k : ℝ) + 1) / (k : ℝ) ≤ 2 := (div_le_iff₀ hk0).2 (by linarith)
  have hrpow : (((k : ℝ) + 1) / (k : ℝ)) ^ p ≤ (2 : ℝ) ^ p :=
    Real.rpow_le_rpow (by positivity) hdiv_le hp
  rw [Real.div_rpow (by positivity) hk0.le] at hrpow
  have hkp : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk0 p
  have hk1p : 0 < ((k : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
  rw [mul_div_assoc', div_le_div_iff₀ hkp hk1p]
  calc s₀ * ((k : ℝ) + 1) ^ p ≤ s₀ * ((2 : ℝ) ^ p * (k : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hkp).1 hrpow) hs₀.le
    _ = (2 : ℝ) ^ p * s₀ * (k : ℝ) ^ p := by ring

private lemma summable_poly_minibatch_ratio {s₀ p q : ℝ} (hp : 0 ≤ p) (hq : 1 < 2 * p + q - 2)
    (hs_poly : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1) ^ p)
    {Nx NxPrev Ny : ℕ → ℕ}
    (hbatch : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ q ≤ ((min (min (Nx k) (NxPrev k)) (Ny k) : ℕ) : ℝ)) :
    Summable (fun k : ℕ ↦
      s k ^ 2 * (k : ℝ) ^ 2 / ((min (min (Nx k) (NxPrev k)) (Ny k) : ℕ) : ℝ)) := by
  let Nmin : ℕ → ℕ := fun k ↦ min (min (Nx k) (NxPrev k)) (Ny k)
  let r : ℝ := 2 * p + q - 2
  have hbase : Summable (fun k : ℕ ↦ s₀ ^ 2 * ((k : ℝ) ^ r)⁻¹) :=
    (Real.summable_nat_rpow_inv.2 hq).mul_left (s₀ ^ 2)
  rw [← summable_nat_add_iff 1]
  rw [← summable_nat_add_iff 1] at hbase
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hbase
  let k : ℕ := j + 1
  have hk1 : 1 ≤ k := Nat.succ_pos j
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
  have hN_ge : (k : ℝ) ^ q ≤ (Nmin k : ℝ) := hbatch k hk1
  have hkq_pos : 0 < (k : ℝ) ^ q := Real.rpow_pos_of_pos hk0 q
  have hk2p_pos : 0 < (k : ℝ) ^ (2 * p) := Real.rpow_pos_of_pos hk0 (2 * p)
  have hs_le : s k ^ 2 ≤ s₀ ^ 2 / (k : ℝ) ^ (2 * p) := by
    rw [hs_poly k, div_pow, ← Real.rpow_two (((k : ℝ) + 1) ^ p),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), mul_comm p 2]
    exact div_le_div_of_nonneg_left (sq_nonneg s₀) hk2p_pos
      (Real.rpow_le_rpow hk0.le (by linarith) (by linarith))
  have hk2_eq : (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) := (Real.rpow_two (k : ℝ)).symm
  have hk2_pos : 0 < (k : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hk0 2
  have hkr_eq : (k : ℝ) ^ r = (k : ℝ) ^ (2 * p) * (k : ℝ) ^ q / (k : ℝ) ^ (2 : ℝ) := by
    have hmul : (k : ℝ) ^ (2 * p + q) = (k : ℝ) ^ (2 * p) * (k : ℝ) ^ q :=
      Real.rpow_add hk0 (2 * p) q
    dsimp only [r]
    rw [Real.rpow_sub hk0, hmul]
  have hpow_id : (k : ℝ) ^ (2 : ℝ) / ((k : ℝ) ^ (2 * p) * (k : ℝ) ^ q) = ((k : ℝ) ^ r)⁻¹ := by
    rw [hkr_eq, inv_div]
  calc s k ^ 2 * (k : ℝ) ^ 2 / (Nmin k : ℝ)
      ≤ (s₀ ^ 2 / (k : ℝ) ^ (2 * p)) * (k : ℝ) ^ 2 / (k : ℝ) ^ q := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hs_le (sq_nonneg (k : ℝ))) hkq_pos hN_ge
    _ = s₀ ^ 2 * ((k : ℝ) ^ (2 : ℝ) / ((k : ℝ) ^ (2 * p) * (k : ℝ) ^ q)) := by
        rw [hk2_eq]; ring
    _ = s₀ ^ 2 * ((k : ℝ) ^ r)⁻¹ := by rw [hpow_id]

private lemma inv_step_mul_k_sub_one_sq_ge {s₀ p : ℝ} (hs₀ : 0 < s₀) (hp : 0 ≤ p)
    (hs_poly : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1) ^ p) {k : ℕ} (hk2 : 2 ≤ k) :
    (s₀ / (4 * (2 : ℝ) ^ p)) * (k : ℝ) ^ (2 - p) ≤ s k * ((k : ℝ) - 1) ^ 2 := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk_sub_ge : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
  have hsq_ge : (k : ℝ) ^ 2 / 4 ≤ ((k : ℝ) - 1) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hk_sub_ge 2
    linarith [show ((k : ℝ) / 2) ^ 2 = (k : ℝ) ^ 2 / 4 by ring]
  have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
  have hp_le : ((k : ℝ) + 1) ^ p ≤ (2 : ℝ) ^ p * (k : ℝ) ^ p := by
    calc ((k : ℝ) + 1) ^ p ≤ (2 * (k : ℝ)) ^ p := Real.rpow_le_rpow hk1_pos.le hk1_le hp
      _ = (2 : ℝ) ^ p * (k : ℝ) ^ p := Real.mul_rpow zero_le_two hk0.le
  have hk1p_pos : 0 < ((k : ℝ) + 1) ^ p := Real.rpow_pos_of_pos hk1_pos p
  have hs_ge : s₀ / ((2 : ℝ) ^ p * (k : ℝ) ^ p) ≤ s k := by
    rw [hs_poly k]
    exact div_le_div_of_nonneg_left hs₀.le hk1p_pos hp_le
  have hsk_nn : 0 ≤ s k := by rw [hs_poly k]; positivity
  have hk2_sub : (k : ℝ) ^ (2 - p) = (k : ℝ) ^ 2 / (k : ℝ) ^ p := by
    rw [Real.rpow_sub hk0, Real.rpow_two]
  calc (s₀ / (4 * (2 : ℝ) ^ p)) * (k : ℝ) ^ (2 - p)
      = (s₀ / ((2 : ℝ) ^ p * (k : ℝ) ^ p)) * ((k : ℝ) ^ 2 / 4) := by
        rw [hk2_sub]; ring
    _ ≤ s k * ((k : ℝ) - 1) ^ 2 := mul_le_mul hs_ge hsq_ge (by positivity) hsk_nn

private lemma poly_step_mul_sq_isBigO_neg {s₀ p : ℝ} (hs₀ : 0 < s₀) (hp : 0 ≤ p)
    (hs_poly : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1) ^ p) :
    (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(2 - p))) := by
  refine isBigO_iff.2 ⟨(2 : ℝ) ^ p / s₀, eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩⟩
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hp_le : ((k : ℝ) + 1) ^ p ≤ (2 : ℝ) ^ p * (k : ℝ) ^ p := by
    calc ((k : ℝ) + 1) ^ p ≤ (2 * (k : ℝ)) ^ p :=
          Real.rpow_le_rpow hk1_pos.le (by linarith) hp
      _ = (2 : ℝ) ^ p * (k : ℝ) ^ p := Real.mul_rpow zero_le_two hk0.le
  have hsk_pos : 0 < s k := by rw [hs_poly k]; positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hk0.le _),
    Real.rpow_neg hk0.le, Real.rpow_sub hk0, Real.rpow_two, hs_poly k]
  have hkp_pos : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk0 p
  have hdiv_eq : 1 / (s₀ / ((k : ℝ) + 1) ^ p * (k : ℝ) ^ 2) =
      ((k : ℝ) + 1) ^ p / (s₀ * (k : ℝ) ^ 2) := by
    field_simp [hs₀.ne', hk0.ne', (Real.rpow_pos_of_pos hk1_pos p).ne']
  have hrhs_eq : (2 : ℝ) ^ p / s₀ * ((k : ℝ) ^ 2 / (k : ℝ) ^ p)⁻¹ =
      ((2 : ℝ) ^ p * (k : ℝ) ^ p) / (s₀ * (k : ℝ) ^ 2) := by
    rw [inv_div]
    field_simp [hs₀.ne', hk0.ne', hkp_pos.ne']
  rw [hdiv_eq, hrhs_eq]
  exact div_le_div_of_nonneg_right hp_le (by positivity)

private lemma poly_minibatch_sum_coeff_le [IsFiniteMeasure μ]
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    (hL2 : StochL2VarSummable μ Mx MxPrev My s) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ k : ℕ,
      ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 *
        ∫ ω, stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
          (fun n ↦ condStd (ℱ n) μ (MxPrev n))
          (fun n ↦ condStd (ℱ n) μ (My n)) s β i ω ∂μ ≤ E := by
  have hd : α - 1 ≠ 0 := (sub_pos.2 h.alpha_gt_one).ne'
  have he_sum : Summable (fun i : ℕ ↦ (i : ℝ) ^ 2 *
      ∫ ω, stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
        (fun n ↦ condStd (ℱ n) μ (MxPrev n))
        (fun n ↦ condStd (ℱ n) μ (My n)) s β i ω ∂μ) :=
    ((summable_integral_timeScale_sq_stochErrorCoeff h hL2).mul_left
      ((α - 1) ^ 2)).congr fun i ↦ by
      rw [timeScale_succ]; field_simp [hd]
  refine ⟨∑' i : ℕ, (i : ℝ) ^ 2 *
      ∫ ω, stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
        (fun n ↦ condStd (ℱ n) μ (MxPrev n))
        (fun n ↦ condStd (ℱ n) μ (My n)) s β i ω ∂μ,
    tsum_nonneg fun i ↦ mul_nonneg (sq_nonneg (i : ℝ))
      (integral_nonneg fun ω ↦ stochErrorCoeff_nonneg h.step_nonneg i ω),
    fun k ↦ he_sum.sum_le_tsum (Finset.Ico (lyapStartIndex α) k) fun i _ ↦
      mul_nonneg (sq_nonneg (i : ℝ))
        (integral_nonneg fun ω ↦ stochErrorCoeff_nonneg h.step_nonneg i ω)⟩

private lemma stoch_obj_exp_rate_poly_schedule [CompleteSpace H] [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {s₀ p q : ℝ} (hs₀ : 0 < s₀) (hp : 0 ≤ p)
    (hp_lt2 : 0 < 2 - p) (hq : 1 < 2 * p + q - 2)
    (hs_poly : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1) ^ p)
    {Nx NxPrev Ny : ℕ → ℕ} (hNx : ∀ k, 1 ≤ Nx k) (hNxPrev : ∀ k, 1 ≤ NxPrev k)
    (hNy : ∀ k, 1 ≤ Ny k)
    (hbatch : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ q ≤ ((min (min (Nx k) (NxPrev k)) (Ny k) : ℕ) : ℝ))
    {G : ℝ}
    (hMx : ∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (Nx k : ℝ))
    (hMxPrev : ∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (NxPrev k : ℝ))
    (hMy : ∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (Ny k : ℝ)) :
    StochL2VarSummable μ Mx MxPrev My s ∧
      StochVarSummable ℱ μ Mx MxPrev My s ∧
      (∃ C ≥ 0, ∀ k ≥ lyapStartIndex α,
        ∫ ω, (f (x k ω) - f xStar) ∂μ ≤ C / (k : ℝ) ^ (2 - p)) ∧
      ((fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-(2 - p)))) ∧
      Tendsto (fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-(2 - p)))) := by
  have hratio : ∃ C : ℝ, ∀ k ≥ 1, s (k - 1) ≤ C * s k := poly_step_ratio hs₀ hp hs_poly
  have hsum : Summable (fun k : ℕ ↦
      s k ^ 2 * (k : ℝ) ^ 2 / ((min (min (Nx k) (NxPrev k)) (Ny k) : ℕ) : ℝ)) :=
    summable_poly_minibatch_ratio hp hq hs_poly hbatch
  have hL2 : StochL2VarSummable μ Mx MxPrev My s :=
    stochL2VarSummable_of_minibatch_schedule h.step_nonneg hNx hNxPrev hNy hMx hMxPrev hMy
      hratio hsum
  have hvar : StochVarSummable ℱ μ Mx MxPrev My s := hL2.toStochVarSummable h.step_nonneg
  obtain ⟨E, hE_nn, hE_bound⟩ := poly_minibatch_sum_coeff_le h hL2
  let V₀ : ℝ := ∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ
  have hV₀_nn : 0 ≤ V₀ :=
    integral_nonneg fun ω ↦ stochLyapV_nonneg hxStar (h.step_nonneg _) ω
  let B : ℝ := (α - 1) ^ 2 * V₀ + E
  have hB_nn : 0 ≤ B := by positivity
  let C : ℝ := 4 * (2 : ℝ) ^ p / s₀ * B
  have hC_nn : 0 ≤ C := by positivity
  have hrate : ∀ k ≥ lyapStartIndex α, ∫ ω, (f (x k ω) - f xStar) ∂μ ≤ C / (k : ℝ) ^ (2 - p) := by
    intro k hk
    have hk2 : 2 ≤ k := (two_le_lyapStartIndex α).trans hk
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
    have hden_low : (s₀ / (4 * (2 : ℝ) ^ p)) * (k : ℝ) ^ (2 - p) ≤ s k * ((k : ℝ) - 1) ^ 2 :=
      inv_step_mul_k_sub_one_sq_ge hs₀ hp hs_poly hk2
    have hk2p_pos : 0 < (k : ℝ) ^ (2 - p) := Real.rpow_pos_of_pos hk0 (2 - p)
    have hden_pos : 0 < (s₀ / (4 * (2 : ℝ) ^ p)) * (k : ℝ) ^ (2 - p) := by positivity
    let S : ℝ := ∑ i ∈ Finset.Ico (lyapStartIndex α) k, (i : ℝ) ^ 2 *
      ∫ ω, stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (Mx n))
        (fun n ↦ condStd (ℱ n) μ (MxPrev n))
        (fun n ↦ condStd (ℱ n) μ (My n)) s β i ω ∂μ
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg (i : ℝ))
        (integral_nonneg fun ω ↦ stochErrorCoeff_nonneg h.step_nonneg i ω)
    have hnum_nn : 0 ≤ (α - 1) ^ 2 * V₀ + S :=
      add_nonneg (mul_nonneg (sq_nonneg (α - 1)) hV₀_nn) hS_nn
    have hnum_le : (α - 1) ^ 2 * V₀ + S ≤ B := by dsimp only [B, V₀, S]; linarith [hE_bound k]
    have hdiv1 := div_le_div_of_nonneg_left hnum_nn hden_pos hden_low
    have hdiv2 := div_le_div_of_nonneg_right hnum_le hden_pos.le
    have heq : B / ((s₀ / (4 * (2 : ℝ) ^ p)) * (k : ℝ) ^ (2 - p)) = C / (k : ℝ) ^ (2 - p) := by
      dsimp only [C]; field_simp [hs₀.ne', hk2p_pos.ne']
    exact (stoch_obj_exp_rate hprob h hxStar hk).trans (hdiv1.trans (hdiv2.trans (le_of_eq heq)))
  have hO_exp : (fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(2 - p))) := by
    refine isBigO_iff.2 ⟨C, eventually_atTop.2 ⟨lyapStartIndex α, fun k hk ↦ ?_⟩⟩
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 ((one_le_lyapStartIndex α).trans hk)
    have hnonneg : 0 ≤ ∫ ω, (f (x k ω) - f xStar) ∂μ :=
      integral_nonneg fun ω ↦ sub_nonneg_of_mem_argminSet hxStar (x k ω)
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.rpow_nonneg hk0.le _),
      Real.rpow_neg hk0.le, ← div_eq_mul_inv]
    exact hrate k hk
  have htend : Tendsto (fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) atTop (𝓝 0) :=
    hO_exp.trans_tendsto
      ((tendsto_rpow_neg_atTop hp_lt2).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hO_ae : ∀ᵐ ω ∂μ, (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(2 - p))) := by
    have hbaseO := poly_step_mul_sq_isBigO_neg hs₀ hp hs_poly
    filter_upwards [stoch_obj_ae_rate_O hprob h hvar hxStar] with ω hω
    exact hω.trans hbaseO
  exact ⟨hL2, hvar, ⟨C, hC_nn, hrate⟩, hO_exp, htend, hO_ae⟩

/-- Polynomial minibatch schedule Regime 1 (`rem:conv_sto`): for step-sizes
`s k = s₀ / (k + 1) ^ ε` (`0 < ε ≤ 1 / 2`, `0 < s₀`) and batch sizes growing at least as
`k ^ (3 - ε)` for `k ≥ 1`, under `L²`-bounded gradient noise (`∫ ‖M‖² ≤ G² / N`), both
`StochL2VarSummable` and `StochVarSummable` hold, and the objective suboptimality satisfies a
non-asymptotic `O(1 / k ^ (2 - ε))` bound in expectation as well as `O(1 / k ^ (2 - ε))`
asymptotically and convergence to `0` in expectation, together with `O(1 / k ^ (2 - ε))` almost
surely. -/
theorem stoch_minibatch_poly_regime_one [CompleteSpace H] [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 2) (hs_poly : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1) ^ ε)
    {Nx NxPrev Ny : ℕ → ℕ} (hNx : ∀ k, 1 ≤ Nx k) (hNxPrev : ∀ k, 1 ≤ NxPrev k)
    (hNy : ∀ k, 1 ≤ Ny k)
    (hbatch : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (3 - ε) ≤ ((min (min (Nx k) (NxPrev k)) (Ny k) : ℕ) : ℝ))
    {G : ℝ}
    (hMx : ∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (Nx k : ℝ))
    (hMxPrev : ∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (NxPrev k : ℝ))
    (hMy : ∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (Ny k : ℝ)) :
    StochL2VarSummable μ Mx MxPrev My s ∧
      StochVarSummable ℱ μ Mx MxPrev My s ∧
      (∃ C ≥ 0, ∀ k ≥ lyapStartIndex α,
        ∫ ω, (f (x k ω) - f xStar) ∂μ ≤ C / (k : ℝ) ^ (2 - ε)) ∧
      ((fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-(2 - ε)))) ∧
      Tendsto (fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-(2 - ε)))) :=
  stoch_obj_exp_rate_poly_schedule hprob h hxStar hs₀ hε_pos.le
    (lt_of_lt_of_le (by norm_num) (sub_le_sub_left hε_le 2)) (by linarith) hs_poly
    hNx hNxPrev hNy hbatch hMx hMxPrev hMy

/-- Minibatch-estimator version of Regime 1 (`rem:conv_sto`) for `miniBatchAvg`
gradient estimators on a probability space with uniformly bounded second moments of individual
stochastic gradient draws. -/
theorem stoch_minibatch_poly_regime_one_of_minibatch [CompleteSpace H] [IsProbabilityMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 2) (hs_poly : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1) ^ ε)
    {Nx NxPrev Ny : ℕ → ℕ} (hNx : ∀ k, 0 < Nx k) (hNxPrev : ∀ k, 0 < NxPrev k)
    (hNy : ∀ k, 0 < Ny k)
    (hbatch : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (3 - ε) ≤ ((min (min (Nx k) (NxPrev k)) (Ny k) : ℕ) : ℝ))
    {gx : ∀ k, Fin (Nx k) → Ω → H} {gxPrev : ∀ k, Fin (NxPrev k) → Ω → H}
    {gy : ∀ k, Fin (Ny k) → Ω → H}
    (hGx : ∀ k ω, Gx k ω = miniBatchAvg (fun i ↦ gx k i ω) Finset.univ)
    (hGxPrev : ∀ k ω, GxPrev k ω = miniBatchAvg (fun i ↦ gxPrev k i ω) Finset.univ)
    (hGy : ∀ k ω, Gy k ω = miniBatchAvg (fun i ↦ gy k i ω) Finset.univ)
    (hgx_lp : ∀ k i, MemLp (gx k i) 2 μ) (hgxPrev_lp : ∀ k i, MemLp (gxPrev k i) 2 μ)
    (hgy_lp : ∀ k i, MemLp (gy k i) 2 μ)
    (horth_x : ∀ k i j, i ≠ j →
      μ[fun ω ↦ ⟪gx k i ω - gradf (x k ω), gx k j ω - gradf (x k ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0)
    (horth_xPrev : ∀ k i j, i ≠ j →
      μ[fun ω ↦ ⟪gxPrev k i ω - gradf (x (k - 1) ω),
        gxPrev k j ω - gradf (x (k - 1) ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0)
    (horth_y : ∀ k i j, i ≠ j →
      μ[fun ω ↦ ⟪gy k i ω - gradf (y k ω), gy k j ω - gradf (y k ω)⟫_ℝ | 𝒢 k] =ᵐ[μ] 0)
    (hunb_x : ∀ k, μ[gx k ⟨0, hNx k⟩ | ℱ k] =ᵐ[μ] fun ω ↦ gradf (x k ω))
    (hunb_xPrev : ∀ k, μ[gxPrev k ⟨0, hNxPrev k⟩ | ℱ k] =ᵐ[μ] fun ω ↦ gradf (x (k - 1) ω))
    (hunb_y : ∀ k, μ[gy k ⟨0, hNy k⟩ | 𝒢 k] =ᵐ[μ] fun ω ↦ gradf (y k ω))
    (hident_x : ∀ k i, μ[fun ω ↦ ‖gx k i ω - gradf (x k ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
      μ[fun ω ↦ ‖gx k ⟨0, hNx k⟩ ω - gradf (x k ω)‖ ^ 2 | ℱ k])
    (hident_xPrev : ∀ k i, μ[fun ω ↦ ‖gxPrev k i ω - gradf (x (k - 1) ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
      μ[fun ω ↦ ‖gxPrev k ⟨0, hNxPrev k⟩ ω - gradf (x (k - 1) ω)‖ ^ 2 | ℱ k])
    (hident_y : ∀ k i, μ[fun ω ↦ ‖gy k i ω - gradf (y k ω)‖ ^ 2 | 𝒢 k] =ᵐ[μ]
      μ[fun ω ↦ ‖gy k ⟨0, hNy k⟩ ω - gradf (y k ω)‖ ^ 2 | 𝒢 k])
    {G : ℝ}
    (hbound_x : ∀ k, μ[fun ω ↦ ‖gx k ⟨0, hNx k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2)
    (hbound_xPrev : ∀ k, μ[fun ω ↦ ‖gxPrev k ⟨0, hNxPrev k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2)
    (hbound_y : ∀ k, μ[fun ω ↦ ‖gy k ⟨0, hNy k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2) :
    StochL2VarSummable μ Mx MxPrev My s ∧
      StochVarSummable ℱ μ Mx MxPrev My s ∧
      (∃ C ≥ 0, ∀ k ≥ lyapStartIndex α,
        ∫ ω, (f (x k ω) - f xStar) ∂μ ≤ C / (k : ℝ) ^ (2 - ε)) ∧
      ((fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-(2 - ε)))) ∧
      Tendsto (fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-(2 - ε)))) := by
  obtain ⟨hc1, hc2, hc3⟩ := minibatch_stoch_condSqNorm_bounds hprob h hNx hNxPrev hNy hGx hGxPrev
    hGy hgx_lp hgxPrev_lp hgy_lp horth_x horth_xPrev horth_y hunb_x hunb_xPrev hunb_y hident_x
    hident_xPrev hident_y hbound_x hbound_xPrev hbound_y
  exact stoch_minibatch_poly_regime_one hprob h hxStar hs₀ hε_pos hε_le hs_poly
    (fun k ↦ hNx k) (fun k ↦ hNxPrev k) (fun k ↦ hNy k) hbatch
    (fun k ↦ integral_norm_sq_le_of_condSqNorm_le (ℱ.le k) (hc1 k))
    (fun k ↦ integral_norm_sq_le_of_condSqNorm_le (ℱ.le k) (hc2 k))
    (fun k ↦ integral_norm_sq_le_of_condSqNorm_le (ℱ.le k) (hc3 k))

/-- Polynomial minibatch schedule Regime 2 (`rem:conv_sto`): for smaller batch sizes growing as
`k ^ (2 - δ)` (`0 ≤ δ ≤ 1 / 2`) and faster-decaying step-sizes `s k = s₀ / (k + 1) ^ ((1 + ε) / 2)`
with `δ < ε ≤ 1 / 2` and `0 < s₀`, both `StochL2VarSummable` and `StochVarSummable` hold, and
the objective suboptimality satisfies a non-asymptotic `O(1 / k ^ ((3 - ε) / 2))` bound in
expectation as well as `O(1 / k ^ ((3 - ε) / 2))` asymptotically and convergence to `0` in
expectation, together with `O(1 / k ^ ((3 - ε) / 2))` almost surely. -/
theorem stoch_minibatch_poly_regime_two [CompleteSpace H] [IsFiniteMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {s₀ δ ε : ℝ} (hs₀ : 0 < s₀) (hδ_nn : 0 ≤ δ)
    (hδε : δ < ε) (hε_le : ε ≤ 1 / 2)
    (hs_poly : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1) ^ ((1 + ε) / 2))
    {Nx NxPrev Ny : ℕ → ℕ} (hNx : ∀ k, 1 ≤ Nx k) (hNxPrev : ∀ k, 1 ≤ NxPrev k)
    (hNy : ∀ k, 1 ≤ Ny k)
    (hbatch : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (2 - δ) ≤ ((min (min (Nx k) (NxPrev k)) (Ny k) : ℕ) : ℝ))
    {G : ℝ}
    (hMx : ∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (Nx k : ℝ))
    (hMxPrev : ∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (NxPrev k : ℝ))
    (hMy : ∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (Ny k : ℝ)) :
    StochL2VarSummable μ Mx MxPrev My s ∧
      StochVarSummable ℱ μ Mx MxPrev My s ∧
      (∃ C ≥ 0, ∀ k ≥ lyapStartIndex α,
        ∫ ω, (f (x k ω) - f xStar) ∂μ ≤ C / (k : ℝ) ^ ((3 - ε) / 2)) ∧
      ((fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((3 - ε) / 2)))) ∧
      Tendsto (fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((3 - ε) / 2)))) := by
  have hε_pos : 0 ≤ (1 + ε) / 2 := by linarith [hδ_nn, hδε]
  have hp_lt2 : 0 < 2 - (1 + ε) / 2 := by linarith [hε_le]
  have hexp : 2 - (1 + ε) / 2 = (3 - ε) / 2 := by ring
  simpa only [hexp] using stoch_obj_exp_rate_poly_schedule hprob h hxStar hs₀
    hε_pos hp_lt2 (by linarith [hδε]) hs_poly hNx hNxPrev hNy hbatch hMx hMxPrev hMy

/-- Minibatch-estimator version of Regime 2 (`rem:conv_sto`) for `miniBatchAvg`
gradient estimators on a probability space with uniformly bounded second moments of individual
stochastic gradient draws. -/
theorem stoch_minibatch_poly_regime_two_of_minibatch [CompleteSpace H] [IsProbabilityMeasure μ]
    (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {s₀ δ ε : ℝ} (hs₀ : 0 < s₀) (hδ_nn : 0 ≤ δ)
    (hδε : δ < ε) (hε_le : ε ≤ 1 / 2)
    (hs_poly : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1) ^ ((1 + ε) / 2))
    {Nx NxPrev Ny : ℕ → ℕ} (hNx : ∀ k, 0 < Nx k) (hNxPrev : ∀ k, 0 < NxPrev k)
    (hNy : ∀ k, 0 < Ny k)
    (hbatch : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (2 - δ) ≤ ((min (min (Nx k) (NxPrev k)) (Ny k) : ℕ) : ℝ))
    {gx : ∀ k, Fin (Nx k) → Ω → H} {gxPrev : ∀ k, Fin (NxPrev k) → Ω → H}
    {gy : ∀ k, Fin (Ny k) → Ω → H}
    (hGx : ∀ k ω, Gx k ω = miniBatchAvg (fun i ↦ gx k i ω) Finset.univ)
    (hGxPrev : ∀ k ω, GxPrev k ω = miniBatchAvg (fun i ↦ gxPrev k i ω) Finset.univ)
    (hGy : ∀ k ω, Gy k ω = miniBatchAvg (fun i ↦ gy k i ω) Finset.univ)
    (hgx_lp : ∀ k i, MemLp (gx k i) 2 μ) (hgxPrev_lp : ∀ k i, MemLp (gxPrev k i) 2 μ)
    (hgy_lp : ∀ k i, MemLp (gy k i) 2 μ)
    (horth_x : ∀ k i j, i ≠ j →
      μ[fun ω ↦ ⟪gx k i ω - gradf (x k ω), gx k j ω - gradf (x k ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0)
    (horth_xPrev : ∀ k i j, i ≠ j →
      μ[fun ω ↦ ⟪gxPrev k i ω - gradf (x (k - 1) ω),
        gxPrev k j ω - gradf (x (k - 1) ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0)
    (horth_y : ∀ k i j, i ≠ j →
      μ[fun ω ↦ ⟪gy k i ω - gradf (y k ω), gy k j ω - gradf (y k ω)⟫_ℝ | 𝒢 k] =ᵐ[μ] 0)
    (hunb_x : ∀ k, μ[gx k ⟨0, hNx k⟩ | ℱ k] =ᵐ[μ] fun ω ↦ gradf (x k ω))
    (hunb_xPrev : ∀ k, μ[gxPrev k ⟨0, hNxPrev k⟩ | ℱ k] =ᵐ[μ] fun ω ↦ gradf (x (k - 1) ω))
    (hunb_y : ∀ k, μ[gy k ⟨0, hNy k⟩ | 𝒢 k] =ᵐ[μ] fun ω ↦ gradf (y k ω))
    (hident_x : ∀ k i, μ[fun ω ↦ ‖gx k i ω - gradf (x k ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
      μ[fun ω ↦ ‖gx k ⟨0, hNx k⟩ ω - gradf (x k ω)‖ ^ 2 | ℱ k])
    (hident_xPrev : ∀ k i, μ[fun ω ↦ ‖gxPrev k i ω - gradf (x (k - 1) ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
      μ[fun ω ↦ ‖gxPrev k ⟨0, hNxPrev k⟩ ω - gradf (x (k - 1) ω)‖ ^ 2 | ℱ k])
    (hident_y : ∀ k i, μ[fun ω ↦ ‖gy k i ω - gradf (y k ω)‖ ^ 2 | 𝒢 k] =ᵐ[μ]
      μ[fun ω ↦ ‖gy k ⟨0, hNy k⟩ ω - gradf (y k ω)‖ ^ 2 | 𝒢 k])
    {G : ℝ}
    (hbound_x : ∀ k, μ[fun ω ↦ ‖gx k ⟨0, hNx k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2)
    (hbound_xPrev : ∀ k, μ[fun ω ↦ ‖gxPrev k ⟨0, hNxPrev k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2)
    (hbound_y : ∀ k, μ[fun ω ↦ ‖gy k ⟨0, hNy k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2) :
    StochL2VarSummable μ Mx MxPrev My s ∧
      StochVarSummable ℱ μ Mx MxPrev My s ∧
      (∃ C ≥ 0, ∀ k ≥ lyapStartIndex α,
        ∫ ω, (f (x k ω) - f xStar) ∂μ ≤ C / (k : ℝ) ^ ((3 - ε) / 2)) ∧
      ((fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((3 - ε) / 2)))) ∧
      Tendsto (fun k : ℕ ↦ ∫ ω, (f (x k ω) - f xStar) ∂μ) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((3 - ε) / 2)))) := by
  obtain ⟨hc1, hc2, hc3⟩ := minibatch_stoch_condSqNorm_bounds hprob h hNx hNxPrev hNy hGx hGxPrev
    hGy hgx_lp hgxPrev_lp hgy_lp horth_x horth_xPrev horth_y hunb_x hunb_xPrev hunb_y hident_x
    hident_xPrev hident_y hbound_x hbound_xPrev hbound_y
  exact stoch_minibatch_poly_regime_two hprob h hxStar hs₀ hδ_nn hδε hε_le hs_poly
    (fun k ↦ hNx k) (fun k ↦ hNxPrev k) (fun k ↦ hNy k) hbatch
    (fun k ↦ integral_norm_sq_le_of_condSqNorm_le (ℱ.le k) (hc1 k))
    (fun k ↦ integral_norm_sq_le_of_condSqNorm_le (ℱ.le k) (hc2 k))
    (fun k ↦ integral_norm_sq_le_of_condSqNorm_le (ℱ.le k) (hc3 k))

end PolynomialMinibatchSchedules

/-! ### Iteration and Batch-Size Complexity (`rem:conv_sto`) -/

section ConstantBatchAccuracy
variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
  {f : H → ℝ} {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H}
  {s β : ℕ → ℝ} {α L : ℝ}

/-- Iteration and minibatch-size complexity bound for achieving `ε`-accuracy in expected
objective suboptimality under fixed minibatch size `N ≥ 1` and `s k = s₀ / (k + 1)`
(Remark 3.1, `rem:conv_sto`). -/
theorem stoch_obj_exp_rate_const_batch_accuracy (hprob : ConvexSmoothProblem f gradf L)
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L)
    {xStar : H} (hxStar : xStar ∈ argminSet f) {N : ℕ} (hN : 1 ≤ N) {G : ℝ}
    (hMx : ∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hMxPrev : ∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    (hMy : ∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (N : ℝ))
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hs_inv : ∀ k : ℕ, s k = s₀ / ((k : ℝ) + 1))
    {ε : ℝ} (hε : 0 < ε) (hN_eps : 48 * s₀ * G ^ 2 / ε ≤ (N : ℝ))
    {k : ℕ} (hk : max (lyapStartIndex α) 3 ≤ k)
    (hk_eps : 8 * (α - 1) ^ 2 *
      (∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ) / (s₀ * ε) ≤
      (k : ℝ)) :
    ∫ ω, (f (x k ω) - f xStar) ∂μ ≤ ε := by
  have hrate := stoch_obj_exp_rate_const_batch_inv_step hprob h hxStar hN hMx hMxPrev hMy
    hs₀ hs_inv hk
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hterm1 :
      (4 * (α - 1) ^ 2 * ∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ) /
        (s₀ * (k : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hs₀ hk_pos)]
    have hk_mul := (div_le_iff₀ (mul_pos hs₀ hε)).1 hk_eps
    linarith
  have hterm2 : 24 * s₀ * G ^ 2 / (N : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hN_pos]
    have hN_mul := (div_le_iff₀ hε).1 hN_eps
    linarith
  linarith

end ConstantBatchAccuracy

end Papers.arxiv_2509_19561

end
