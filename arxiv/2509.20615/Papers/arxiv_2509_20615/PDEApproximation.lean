module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias Chung, Deepanshu Verma, Max Collins, Amit N. Subrahmanya, Varuni Katti Sastry, and
Vishwas Rao, "Latent Twins", arXiv:2509.20615 (v1), https://arxiv.org/abs/2509.20615. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Papers.arxiv_2509_20615.Defs
public import Papers.arxiv_2509_20615.ODEApproximation
public import Papers.arxiv_2509_20615.ODEWellPosedness

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Latent Twins: PDE Approximation and Spatial Discretization Guarantees

This module formalizes Section 3.1.2 ("PDEs", `\label{ass:pde-wellposed}`–`\label{thm:pde}` and
Remarks 1–3) of Chung et al., *"Latent Twins"* (`arXiv:2509.20615v1`), under standard Lean axioms:

1. **Lifted continuous Latent Twin and spatial discretization consistency (`liftedLatentTwin`,
   `spatialDiscError`, `norm_recon_proj_sub_le_spatialDiscError`)**: given spatial discretization
   `P_N : 𝒳 → E_N`, reconstruction `R_N : E_N → 𝒳`, and a discrete dynamical Latent Twin `dltN` on
   `E_N`, `liftedLatentTwin P_N R_N dltN` has surrogate flow
   `Ψ̃_θ^{(t₁, u₁)}(t₂) = R_N(Ψ_{θ,N}^{(t₁, P_N(u₁))}(t₂))` and consistency error
   `spatialDiscError P_N R_N 𝒦 = sup_{u ∈ 𝒦} ‖R_N(P_N(u)) - u‖` (`\label{ass:spatial-disc}(i)`).
2. **Carathéodory PDE well-posedness on compact sets (`pdeFlow_wellposed_on_compact`,
   `ass_pde_wellposed_no_compact_invariant_counterexample`)**: for any Banach space `𝒳` and
   Carathéodory evolution operator `ℒ : 𝒳 → ℝ → 𝒳` (`AEStronglyMeasurable` in `t ∈ [0, T]`,
   uniformly locally Lipschitz on closed balls, `L¹([0, T])` linear growth), `odeFlow ℒ ...` is
   jointly continuous on `[0, T]² × 𝒦` and exponentially Lipschitz on `𝒦` with `L_𝒦 > 0`.
3. **Sharp repaired PDE approximation bounds and Remarks 1–3 (`norm_liftedLatentTwin_sub_flow_le`,
   `norm_liftedLatentTwin_sub_flow_le_of_forward_invariant`,
   `sSup_norm_liftedLatentTwin_sub_flow_le_of_invariant`,
   `sSup_norm_liftedLatentTwin_sub_flow_le_of_linear_clm`, `pdeLatentTwin_uniform_approx`,
   `tendsto_sSup_liftedLatentTwin_sub_flow`, `norm_liftedLatentTwin_idAutoencoder_sub_flow_le`,
   `sSup_norm_liftedLatentTwin_idAutoencoder_sub_flow_le`)**: separating spatial discretization
   error `C ε_disc` from the discrete Latent Twin error governed by `L_{Φ_N} > 0`, including
   forward-invariance relaxation, `n_z = N` identity-autoencoder bounds, and `N → ∞` convergence.
4. **Infinite-dimensional separable witness and sharpness counterexample
   (`pdeLatentTwin_nonvacuous_witness`, `thm_pde_lipschitz_exponent_counterexample`)**: witness on
   `C([0, 1], ℝ)` with `R_2 ∘ P_2 ≠ id`, `dlt2.autoencoder ≠ id` (`ε_AE = 1/10`), and
   `dlt2.latentMap ≠ dlt2.exactLatentFlow Φ_2` (`ε_map = 1/20`), plus a counterexample showing
   `L_𝒦` cannot replace `L_{Φ_N}`.

## Main declarations

- `Papers.arxiv_2509_20615.liftedLatentTwin`, `liftedLatentTwin_eval`,
  `Papers.arxiv_2509_20615.spatialDiscError`, `spatialDiscError_nonneg`,
  `spatialDiscError_le`, `norm_recon_proj_sub_le_spatialDiscError`.
- `Papers.arxiv_2509_20615.pdeFlow_wellposed_on_compact`,
  `Papers.arxiv_2509_20615.ass_pde_wellposed_no_compact_invariant_counterexample`.
- `Papers.arxiv_2509_20615.norm_liftedLatentTwin_sub_flow_le`,
  `norm_liftedLatentTwin_sub_flow_le_of_forward_invariant`,
  `sSup_norm_liftedLatentTwin_sub_flow_le_of_invariant`,
  `sSup_norm_liftedLatentTwin_sub_flow_le_of_linear_clm`, `pdeLatentTwin_uniform_approx`,
  `tendsto_sSup_liftedLatentTwin_sub_flow`, `norm_liftedLatentTwin_idAutoencoder_sub_flow_le`,
  `sSup_norm_liftedLatentTwin_idAutoencoder_sub_flow_le`.
- `Papers.arxiv_2509_20615.pdeLatentTwin_nonvacuous_witness`,
  `Papers.arxiv_2509_20615.thm_pde_lipschitz_exponent_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2509.20615v1`):
  - Section 3.1.2, `\label{ass:pde-wellposed}` (lines 632–651): `pdeFlow_wellposed_on_compact`,
    `ass_pde_wellposed_no_compact_invariant_counterexample`.
  - Section 3.1.2, `\label{ass:spatial-disc}` (lines 653–666) and lifted `\widetilde{\Psi}_θ`
    (lines 668–678): `liftedLatentTwin`, `spatialDiscError`,
    `norm_recon_proj_sub_le_spatialDiscError`.
  - Section 3.1.2, `\label{thm:pde}` (lines 679–712) and Remarks 1 & 3 (lines 716, 720):
    `norm_liftedLatentTwin_sub_flow_le`, `norm_liftedLatentTwin_sub_flow_le_of_forward_invariant`,
    `sSup_norm_liftedLatentTwin_sub_flow_le_of_invariant`, `pdeLatentTwin_uniform_approx`,
    `tendsto_sSup_liftedLatentTwin_sub_flow`, `norm_liftedLatentTwin_idAutoencoder_sub_flow_le`,
    `sSup_norm_liftedLatentTwin_idAutoencoder_sub_flow_le`, `pdeLatentTwin_nonvacuous_witness`,
    `thm_pde_lipschitz_exponent_counterexample`.

## Formalization Notes

- In Section 3.1.2, Assumption 5 (`\label{ass:pde-wellposed}`, lines 632–651) of
  `arXiv:2509.20615v1`, line 644 asks only measurability rather than `L¹([0, T])`-integrability of
  `a`, and lines 646–647 assert that a compact two-sided invariant subset `𝒦 ⊂ 𝒳` exists under
  those hypotheses alone. `ass_pde_wellposed_no_compact_invariant_counterexample` refutes existence
  even for the smooth constant operator `ℒ(u, t) = 1` on `ℝ`; `pdeFlow_wellposed_on_compact` proves
  joint continuity and exponential Lipschitz continuity (`L_𝒦 > 0`) on any given compact set `𝒦`
  under Carathéodory time measurability (`AEStronglyMeasurable`).
- In Section 3.1.2, Theorem 2 (`\label{thm:pde}`, lines 679–710), applying Theorem 1 to `Φ_N` on
  `X_N = P_N(𝒦)` yields the discrete flow exponent `L_{Φ_N}` rather than `L_𝒦`;
  `thm_pde_lipschitz_exponent_counterexample` refutes the `L_𝒦` bound (`exp 10 + 1 > 1 + exp 1`).
-/

public section

namespace Papers.arxiv_2509_20615

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped NNReal

/-! ### 1. Lifted Continuous Latent Twin and Spatial Discretization Consistency -/

/-- Lift a discrete dynamical Latent Twin `dltN = (e_N, d_N, m_N)` on `E_N` to `𝒳` via spatial
discretization `P_N : 𝒳 → E_N` and reconstruction `R_N : E_N → 𝒳`. -/
def liftedLatentTwin {𝒳 E_N Z_N 𝒯 : Type*} (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (dltN : DynamicalLatentTwin E_N Z_N 𝒯) : DynamicalLatentTwin 𝒳 Z_N 𝒯 where
  encode := dltN.encode ∘ P_N
  decode := R_N ∘ dltN.decode
  latentMap := dltN.latentMap

/-- Definitional unfolding of `liftedLatentTwin`. -/
theorem liftedLatentTwin_def {𝒳 E_N Z_N 𝒯 : Type*} (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (dltN : DynamicalLatentTwin E_N Z_N 𝒯) :
    liftedLatentTwin P_N R_N dltN =
      { encode := dltN.encode ∘ P_N
        decode := R_N ∘ dltN.decode
        latentMap := dltN.latentMap } := by
  rfl

/-- The encoder of `liftedLatentTwin P_N R_N dltN` is `dltN.encode ∘ P_N`. -/
@[simp, grind =]
theorem liftedLatentTwin_encode {𝒳 E_N Z_N 𝒯 : Type*} (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (dltN : DynamicalLatentTwin E_N Z_N 𝒯) (u : 𝒳) :
    (liftedLatentTwin P_N R_N dltN).encode u = dltN.encode (P_N u) := by rfl

/-- The decoder of `liftedLatentTwin P_N R_N dltN` is `R_N ∘ dltN.decode`. -/
@[simp, grind =]
theorem liftedLatentTwin_decode {𝒳 E_N Z_N 𝒯 : Type*} (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (dltN : DynamicalLatentTwin E_N Z_N 𝒯) (z : Z_N) :
    (liftedLatentTwin P_N R_N dltN).decode z = R_N (dltN.decode z) := by rfl

/-- The latent map of `liftedLatentTwin P_N R_N dltN` coincides with `dltN.latentMap`. -/
@[simp, grind =]
theorem liftedLatentTwin_latentMap {𝒳 E_N Z_N 𝒯 : Type*} (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (dltN : DynamicalLatentTwin E_N Z_N 𝒯) (z : Z_N) (t₁ t₂ : 𝒯) :
    (liftedLatentTwin P_N R_N dltN).latentMap z t₁ t₂ = dltN.latentMap z t₁ t₂ := by rfl

/-- Surrogate evaluation identity `Ψ̃_θ^{(t₁, u₁)}(t₂) = R_N(Ψ_{θ,N}^{(t₁, P_N(u₁))}(t₂))`. -/
theorem liftedLatentTwin_eval {𝒳 E_N Z_N 𝒯 : Type*} (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (dltN : DynamicalLatentTwin E_N Z_N 𝒯) (t₁ : 𝒯) (u₁ : 𝒳) (t₂ : 𝒯) :
    (liftedLatentTwin P_N R_N dltN).eval t₁ u₁ t₂ = R_N (dltN.eval t₁ (P_N u₁) t₂) := by
  rw [DynamicalLatentTwin.eval_apply, DynamicalLatentTwin.eval_apply]; rfl

/-- Spatial discretization consistency error `ε_disc := sup_{u ∈ 𝒦} ‖R_N(P_N(u)) - u‖_𝒳`. -/
noncomputable def spatialDiscError {𝒳 E_N : Type*} [NormedAddCommGroup 𝒳]
    (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳) (𝒦 : Set 𝒳) : ℝ :=
  sSup ((fun u ↦ ‖R_N (P_N u) - u‖) '' 𝒦)

/-- Definitional unfolding of `spatialDiscError`. -/
theorem spatialDiscError_def {𝒳 E_N : Type*} [NormedAddCommGroup 𝒳]
    (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳) (𝒦 : Set 𝒳) :
    spatialDiscError P_N R_N 𝒦 = sSup ((fun u ↦ ‖R_N (P_N u) - u‖) '' 𝒦) := by rfl

/-- Nonnegativity of `spatialDiscError` on a nonempty set `𝒦` with bounded reconstruction error. -/
theorem spatialDiscError_nonneg {𝒳 E_N : Type*} [NormedAddCommGroup 𝒳]
    (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳) {𝒦 : Set 𝒳} (h𝒦_ne : 𝒦.Nonempty)
    (hbdd : BddAbove ((fun u ↦ ‖R_N (P_N u) - u‖) '' 𝒦)) :
    0 ≤ spatialDiscError P_N R_N 𝒦 := by
  obtain ⟨u₀, hu₀⟩ := h𝒦_ne
  rw [spatialDiscError_def]
  exact (norm_nonneg _).trans (le_csSup hbdd ⟨u₀, hu₀, rfl⟩)

/-- Upper bound `spatialDiscError P_N R_N 𝒦 ≤ ε` from a pointwise bound on a nonempty set `𝒦`. -/
theorem spatialDiscError_le {𝒳 E_N : Type*} [NormedAddCommGroup 𝒳]
    (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳) {𝒦 : Set 𝒳} (h𝒦_ne : 𝒦.Nonempty) {ε : ℝ}
    (hε : ∀ u ∈ 𝒦, ‖R_N (P_N u) - u‖ ≤ ε) :
    spatialDiscError P_N R_N 𝒦 ≤ ε := by
  obtain ⟨u₀, hu₀⟩ := h𝒦_ne
  rw [spatialDiscError_def]
  refine csSup_le ⟨‖R_N (P_N u₀) - u₀‖, ⟨u₀, hu₀, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩; exact hε u hu

/-- On a nonempty compact subset `𝒦` on which `R_N ∘ P_N` is continuous, the reconstruction defect
`‖R_N(P_N(u)) - u‖` is bounded above by `spatialDiscError P_N R_N 𝒦 ≥ 0` for every `u ∈ 𝒦`. -/
theorem norm_recon_proj_sub_le_spatialDiscError {𝒳 E_N : Type*} [NormedAddCommGroup 𝒳]
    (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳) {𝒦 : Set 𝒳} (h𝒦 : IsCompact 𝒦) (h𝒦_ne : 𝒦.Nonempty)
    (hcont : ContinuousOn (fun u ↦ R_N (P_N u)) 𝒦) :
    (∀ u ∈ 𝒦, ‖R_N (P_N u) - u‖ ≤ spatialDiscError P_N R_N 𝒦) ∧
      0 ≤ spatialDiscError P_N R_N 𝒦 := by
  have hbdd : BddAbove ((fun u ↦ ‖R_N (P_N u) - u‖) '' 𝒦) :=
    (h𝒦.image_of_continuousOn (hcont.sub continuousOn_id).norm).bddAbove
  refine ⟨fun u hu ↦ ?_, spatialDiscError_nonneg P_N R_N h𝒦_ne hbdd⟩
  rw [spatialDiscError_def]; exact le_csSup hbdd ⟨u, hu, rfl⟩

/-! ### 2. Carathéodory PDE Well-Posedness on Compact Sets (`ass:pde-wellposed`) -/

/-- Carathéodory well-posedness of a Banach-space evolution operator `ℒ : 𝒳 → ℝ → 𝒳` on any
compact subset `𝒦 ⊂ 𝒳` (without assuming separability of `𝒳` or continuity in time): `odeFlow ℒ`
is jointly continuous on `[0, T]² × 𝒦` and exponentially Lipschitz on `𝒦` with `L_𝒦 > 0`. -/
theorem pdeFlow_wellposed_on_compact {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [CompleteSpace 𝒳] (ℒ : 𝒳 → ℝ → 𝒳) {T : ℝ} (hT : 0 ≤ T)
    (hmeas : ∀ u : 𝒳, AEStronglyMeasurable (fun t ↦ ℒ u t) (volume.restrict (Set.Icc 0 T)))
    (hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzOnWith K (fun u ↦ ℒ u t) (Metric.closedBall 0 R))
    (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
      ∀ u : 𝒳, ∀ t ∈ Set.Icc 0 T, ‖ℒ u t‖ ≤ a t + b * ‖u‖)
    {𝒦 : Set 𝒳} (h𝒦 : IsCompact 𝒦) :
    ContinuousOn (fun p : ℝ × ℝ × 𝒳 ↦ odeFlow ℒ hT hmeas hlocLip hgrowth p.2.1 p.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ 𝒦) ∧
    ∃ L_𝒦 : ℝ, 0 < L_𝒦 ∧
      ∀ u ∈ 𝒦, ∀ v ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
        ‖odeFlow ℒ hT hmeas hlocLip hgrowth t₂ t₁ u -
            odeFlow ℒ hT hmeas hlocLip hgrowth t₂ t₁ v‖ ≤
          Real.exp (L_𝒦 * |t₂ - t₁|) * ‖u - v‖ := by
  refine ⟨(continuousOn_odeFlow ℒ hT hmeas hlocLip hgrowth).mono
      (Set.prod_mono_right (Set.prod_mono_right (Set.subset_univ 𝒦))), ?_⟩
  obtain ⟨L, _, hLip⟩ := norm_odeFlow_sub_le_of_compact ℒ hT hmeas hlocLip hgrowth h𝒦
  refine ⟨max L 1, lt_of_lt_of_le zero_lt_one (le_max_right L 1), fun u hu v hv t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  refine (hLip ht₁ ht₂ u hu v hv).trans ?_
  have hexp : Real.exp (L * |t₂ - t₁|) ≤ Real.exp (max L 1 * |t₂ - t₁|) := by
    gcongr; exact le_max_left L 1
  exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)

/-- Counterexample showing that Carathéodory (and even smooth time-continuous) well-posedness
hypotheses do not imply existence of a nonempty compact two-sided invariant subset `𝒦`: for
`ℒ(u, t) = 1` on `ℝ` over `[0, 1]`, `Φ(1, 0, sSup 𝒦) = sSup 𝒦 + 1 ∉ 𝒦`. -/
theorem ass_pde_wellposed_no_compact_invariant_counterexample :
    let I : Set ℝ := Set.Icc 0 1
    let ℒ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    ∃ (hmeas : ∀ u : ℝ, AEStronglyMeasurable (fun t ↦ ℒ u t) (volume.restrict I))
      (hlocLip : ∀ R : ℝ, 0 ≤ R →
        ∃ K : ℝ≥0, ∀ t ∈ I, LipschitzOnWith K (fun u ↦ ℒ u t) (Metric.closedBall 0 R))
      (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a I ∧
        ∀ u : ℝ, ∀ t ∈ I, ‖ℒ u t‖ ≤ a t + b * ‖u‖),
      (∀ u : ℝ, ContinuousOn (fun t ↦ ℒ u t) I) ∧
      ¬ ∃ 𝒦 : Set ℝ, IsCompact 𝒦 ∧ 𝒦.Nonempty ∧
        ∀ u ∈ 𝒦, ∀ t₁ ∈ I, ∀ t₂ ∈ I,
          odeFlow ℒ zero_le_one hmeas hlocLip hgrowth t₂ t₁ u ∈ 𝒦 := by
  dsimp only
  have hcont : ∀ u : ℝ, ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) :=
    fun _ ↦ continuousOn_const
  have hmeas : ∀ u : ℝ,
      AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Icc 0 1)) :=
    fun _ ↦ aestronglyMeasurable_const
  have hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        LipschitzOnWith K (fun _ : ℝ ↦ (1 : ℝ)) (Metric.closedBall 0 R) :=
    fun _ _ ↦ ⟨0, fun _ _ ↦ LipschitzWith.lipschitzOnWith
      (LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp)⟩
  have hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 1) ∧
      ∀ u : ℝ, ∀ t ∈ Set.Icc 0 1, ‖(1 : ℝ)‖ ≤ a t + b * ‖u‖ :=
    ⟨fun _ ↦ 1, 0, le_rfl, continuousOn_const.integrableOn_Icc, fun _ _ _ ↦ by simp⟩
  refine ⟨hmeas, hlocLip, hgrowth, hcont, ?_⟩
  rintro ⟨𝒦, h𝒦_compact, h𝒦_ne, h𝒦_inv⟩
  have hm_mem : sSup 𝒦 ∈ 𝒦 := h𝒦_compact.isClosed.csSup_mem h𝒦_ne h𝒦_compact.bddAbove
  have hflow_10 : odeFlow (fun _ _ ↦ (1 : ℝ)) zero_le_one hmeas hlocLip hgrowth 1 0 (sSup 𝒦) =
      sSup 𝒦 + 1 := by
    let γ : ℝ → ℝ := fun s ↦ sSup 𝒦 + s
    have hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ 1 (Set.Icc 0 1) s := fun s _ ↦
      (by simpa [γ] using (hasDerivAt_id s).const_add (sSup 𝒦) : HasDerivAt γ 1 s).hasDerivWithinAt
    simpa [γ] using (eq_odeFlow_of_hasDerivWithinAt (fun _ _ ↦ (1 : ℝ)) zero_le_one hmeas hlocLip
      hgrowth hcont (by fun_prop) hγ_deriv
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).symm
  have hshifted : sSup 𝒦 + 1 ∈ 𝒦 := hflow_10 ▸ h𝒦_inv (sSup 𝒦) hm_mem 0
    (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
  linarith [le_csSup h𝒦_compact.bddAbove hshifted]

/-! ### 3. Sharp Repaired PDE Approximation Bounds (`thm:pde` and Remarks 1 & 3) -/

section PDEApproximation

variable {𝒳 E_N Z_N : Type*} [NormedAddCommGroup 𝒳] [NormedAddCommGroup E_N]
  [NormedAddCommGroup Z_N]

/-- Pointwise PDE Latent Twin approximation bound separating spatial discretization error `C ε_disc`
from discrete Latent Twin error governed by the discrete flow exponent `L_{Φ_N}`. -/
theorem norm_liftedLatentTwin_sub_flow_le (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (dltN : DynamicalLatentTwin E_N Z_N ℝ)
    (Φ : ℝ → ℝ → 𝒳 → 𝒳) (Φ_N : ℝ → ℝ → E_N → E_N)
    {𝒦 : Set 𝒳} {T C L_dN L_ΦN ε_disc ε_AE ε_map : ℝ}
    (hC : 0 ≤ C) (hLd : 0 ≤ L_dN) (hLΦ : 0 ≤ L_ΦN)
    (hRN_lip : ∀ x y : E_N, ‖R_N x - R_N y‖ ≤ C * ‖x - y‖)
    (hdisc : ∀ u₁ ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖R_N (Φ_N t₂ t₁ (P_N u₁)) - Φ t₂ t₁ u₁‖ ≤ C * ε_disc)
    (hd_lip : ∀ z₁ z₂ : Z_N, ‖dltN.decode z₁ - dltN.decode z₂‖ ≤ L_dN * ‖z₁ - z₂‖)
    (hmap : ∀ z₁ : Z_N, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖dltN.latentMap z₁ t₁ t₂ - dltN.exactLatentFlow Φ_N z₁ t₁ t₂‖ ≤ ε_map)
    (hAE_init : ∀ x ∈ P_N '' 𝒦, ‖dltN.autoencoder x - x‖ ≤ ε_AE)
    (hAE_flow : ∀ x ∈ P_N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖dltN.autoencoder (Φ_N t₂ t₁ (dltN.autoencoder x)) - Φ_N t₂ t₁ (dltN.autoencoder x)‖ ≤ ε_AE)
    (hΦN_lip : ∀ x ∈ P_N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖Φ_N t₂ t₁ (dltN.autoencoder x) - Φ_N t₂ t₁ x‖ ≤
        Real.exp (L_ΦN * |t₂ - t₁|) * ‖dltN.autoencoder x - x‖)
    {u₁ : 𝒳} (hu₁ : u₁ ∈ 𝒦) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    ‖(liftedLatentTwin P_N R_N dltN).eval t₁ u₁ t₂ - Φ t₂ t₁ u₁‖ ≤
      C * ε_disc + C * ((1 + Real.exp (L_ΦN * |t₂ - t₁|)) * ε_AE + L_dN * ε_map) ∧
    ‖(liftedLatentTwin P_N R_N dltN).eval t₁ u₁ t₂ - Φ t₂ t₁ u₁‖ ≤
      C * ε_disc + C * (1 + Real.exp (L_ΦN * T)) * ε_AE + C * L_dN * ε_map := by
  have hx₁ : P_N u₁ ∈ P_N '' 𝒦 := ⟨u₁, hu₁, rfl⟩
  have hode := norm_eval_sub_flow_le dltN Φ_N hLd hLΦ hd_lip hmap hAE_init hAE_flow hΦN_lip
    hx₁ ht₁ ht₂
  have h1 := (hRN_lip _ _).trans (mul_le_mul_of_nonneg_left hode.1 hC)
  have h1T := (hRN_lip _ _).trans (mul_le_mul_of_nonneg_left hode.2 hC)
  have h2 := hdisc u₁ hu₁ t₁ ht₁ t₂ ht₂
  have htri := norm_sub_le_norm_sub_add_norm_sub (R_N (dltN.eval t₁ (P_N u₁) t₂))
    (R_N (Φ_N t₂ t₁ (P_N u₁))) (Φ t₂ t₁ u₁)
  rw [liftedLatentTwin_eval]
  refine ⟨by linarith, ?_⟩
  exact (by linarith : ‖R_N (dltN.eval t₁ (P_N u₁) t₂) - Φ t₂ t₁ u₁‖ ≤
    C * ε_disc + C * ((1 + Real.exp (L_ΦN * T)) * ε_AE + L_dN * ε_map)).trans_eq (by ring)

/-- One-sided forward-invariance specialization for `0 ≤ t₁ ≤ t₂ ≤ T`: when `P_N '' 𝒦` is
invariant only under forward evolution `t₁ ≤ t₂` of `Φ_N`, the pointwise PDE error bound holds on
all forward time pairs without assuming backward invariance. -/
theorem norm_liftedLatentTwin_sub_flow_le_of_forward_invariant (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (dltN : DynamicalLatentTwin E_N Z_N ℝ)
    (Φ : ℝ → ℝ → 𝒳 → 𝒳) (Φ_N : ℝ → ℝ → E_N → E_N)
    {𝒦 : Set 𝒳} {T C L_dN L_ΦN ε_disc ε_AE ε_map : ℝ}
    (hC : 0 ≤ C) (hLd : 0 ≤ L_dN) (hLΦ : 0 ≤ L_ΦN)
    (hRN_lip : ∀ x y : E_N, ‖R_N x - R_N y‖ ≤ C * ‖x - y‖)
    (hdisc : ∀ u₁ ∈ 𝒦, ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc s₁ T,
      ‖R_N (Φ_N s₂ s₁ (P_N u₁)) - Φ s₂ s₁ u₁‖ ≤ C * ε_disc)
    (hd_lip : ∀ z₁ z₂ : Z_N, ‖dltN.decode z₁ - dltN.decode z₂‖ ≤ L_dN * ‖z₁ - z₂‖)
    (hmap : ∀ z₁ : Z_N, ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc s₁ T,
      ‖dltN.latentMap z₁ s₁ s₂ - dltN.exactLatentFlow Φ_N z₁ s₁ s₂‖ ≤ ε_map)
    (hAE : ∀ x ∈ P_N '' 𝒦, ‖dltN.autoencoder x - x‖ ≤ ε_AE)
    (hAE_mapsTo : Set.MapsTo dltN.autoencoder (P_N '' 𝒦) (P_N '' 𝒦))
    (hΦN_fwd_inv : ∀ x ∈ P_N '' 𝒦, ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc s₁ T,
      Φ_N s₂ s₁ x ∈ P_N '' 𝒦)
    (hΦN_lip : ∀ x ∈ P_N '' 𝒦, ∀ y ∈ P_N '' 𝒦, ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc s₁ T,
      ‖Φ_N s₂ s₁ x - Φ_N s₂ s₁ y‖ ≤ Real.exp (L_ΦN * (s₂ - s₁)) * ‖x - y‖)
    {u₁ : 𝒳} (hu₁ : u₁ ∈ 𝒦) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc t₁ T) :
    ‖(liftedLatentTwin P_N R_N dltN).eval t₁ u₁ t₂ - Φ t₂ t₁ u₁‖ ≤
      C * ε_disc + C * ((1 + Real.exp (L_ΦN * (t₂ - t₁))) * ε_AE + L_dN * ε_map) ∧
    ‖(liftedLatentTwin P_N R_N dltN).eval t₁ u₁ t₂ - Φ t₂ t₁ u₁‖ ≤
      C * ε_disc + C * (1 + Real.exp (L_ΦN * T)) * ε_AE + C * L_dN * ε_map := by
  let x₁ := P_N u₁
  have hx₁ : x₁ ∈ P_N '' 𝒦 := ⟨u₁, hu₁, rfl⟩
  have ha : ‖dltN.decode (dltN.latentMap (dltN.encode x₁) t₁ t₂) -
      dltN.decode (dltN.exactLatentFlow Φ_N (dltN.encode x₁) t₁ t₂)‖ ≤ L_dN * ε_map :=
    (hd_lip _ _).trans (mul_le_mul_of_nonneg_left (hmap (dltN.encode x₁) t₁ ht₁ t₂ ht₂) hLd)
  have hb1 : ‖dltN.decode (dltN.exactLatentFlow Φ_N (dltN.encode x₁) t₁ t₂) -
      Φ_N t₂ t₁ (dltN.autoencoder x₁)‖ ≤ ε_AE := by
    simpa only [DynamicalLatentTwin.exactLatentFlow_apply, DynamicalLatentTwin.autoencoder_apply]
      using hAE _ (hΦN_fwd_inv _ (hAE_mapsTo hx₁) t₁ ht₁ t₂ ht₂)
  have hb2 : ‖Φ_N t₂ t₁ (dltN.autoencoder x₁) - Φ_N t₂ t₁ x₁‖ ≤
      Real.exp (L_ΦN * (t₂ - t₁)) * ε_AE :=
    (hΦN_lip _ (hAE_mapsTo hx₁) x₁ hx₁ t₁ ht₁ t₂ ht₂).trans
      (mul_le_mul_of_nonneg_left (hAE x₁ hx₁) (Real.exp_pos _).le)
  have hode : ‖dltN.eval t₁ x₁ t₂ - Φ_N t₂ t₁ x₁‖ ≤
      (1 + Real.exp (L_ΦN * (t₂ - t₁))) * ε_AE + L_dN * ε_map := by
    rw [DynamicalLatentTwin.eval_apply]
    have ht1 := norm_sub_le_norm_sub_add_norm_sub
      (dltN.decode (dltN.latentMap (dltN.encode x₁) t₁ t₂))
      (dltN.decode (dltN.exactLatentFlow Φ_N (dltN.encode x₁) t₁ t₂)) (Φ_N t₂ t₁ x₁)
    have ht2 := norm_sub_le_norm_sub_add_norm_sub
      (dltN.decode (dltN.exactLatentFlow Φ_N (dltN.encode x₁) t₁ t₂))
      (Φ_N t₂ t₁ (dltN.autoencoder x₁)) (Φ_N t₂ t₁ x₁)
    linarith
  have h1 := (hRN_lip _ _).trans (mul_le_mul_of_nonneg_left hode hC)
  have h2 := hdisc u₁ hu₁ t₁ ht₁ t₂ ht₂
  have hpt : ‖(liftedLatentTwin P_N R_N dltN).eval t₁ u₁ t₂ - Φ t₂ t₁ u₁‖ ≤
      C * ε_disc + C * ((1 + Real.exp (L_ΦN * (t₂ - t₁))) * ε_AE + L_dN * ε_map) := by
    rw [liftedLatentTwin_eval]
    linarith [norm_sub_le_norm_sub_add_norm_sub (R_N (dltN.eval t₁ x₁ t₂))
      (R_N (Φ_N t₂ t₁ x₁)) (Φ t₂ t₁ u₁)]
  have hεAE : 0 ≤ ε_AE := (norm_nonneg _).trans (hAE x₁ hx₁)
  have hexp : Real.exp (L_ΦN * (t₂ - t₁)) ≤ Real.exp (L_ΦN * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht₁.1, ht₂.2]) hLΦ)
  have hT_bnd : C * ε_disc + C * ((1 + Real.exp (L_ΦN * (t₂ - t₁))) * ε_AE + L_dN * ε_map) ≤
      C * ε_disc + C * (1 + Real.exp (L_ΦN * T)) * ε_AE + C * L_dN * ε_map := by
    calc
      C * ε_disc + C * ((1 + Real.exp (L_ΦN * (t₂ - t₁))) * ε_AE + L_dN * ε_map) ≤
          C * ε_disc + C * ((1 + Real.exp (L_ΦN * T)) * ε_AE + L_dN * ε_map) := by gcongr
      _ = C * ε_disc + C * (1 + Real.exp (L_ΦN * T)) * ε_AE + C * L_dN * ε_map := by ring
  exact ⟨hpt, hpt.trans hT_bnd⟩

/-- Invariant-domain uniform `sSup` bound over `[0, T]² × 𝒦` when `d_N(e_N(X_N)) ⊆ X_N` and
`X_N = P_N(𝒦)` is `Φ_N`-invariant on `[0, T]`. -/
theorem sSup_norm_liftedLatentTwin_sub_flow_le_of_invariant (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (dltN : DynamicalLatentTwin E_N Z_N ℝ)
    (Φ : ℝ → ℝ → 𝒳 → 𝒳) (Φ_N : ℝ → ℝ → E_N → E_N)
    {𝒦 : Set 𝒳} (h𝒦_ne : 𝒦.Nonempty) {T C L_dN L_ΦN ε_disc ε_AE ε_map : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hLd : 0 ≤ L_dN) (hLΦ : 0 ≤ L_ΦN)
    (hRN_lip : ∀ x y : E_N, ‖R_N x - R_N y‖ ≤ C * ‖x - y‖)
    (hdisc : ∀ u₁ ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖R_N (Φ_N t₂ t₁ (P_N u₁)) - Φ t₂ t₁ u₁‖ ≤ C * ε_disc)
    (hd_lip : ∀ z₁ z₂ : Z_N, ‖dltN.decode z₁ - dltN.decode z₂‖ ≤ L_dN * ‖z₁ - z₂‖)
    (hmap : ∀ z₁ : Z_N, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖dltN.latentMap z₁ t₁ t₂ - dltN.exactLatentFlow Φ_N z₁ t₁ t₂‖ ≤ ε_map)
    (hAE : ∀ x ∈ P_N '' 𝒦, ‖dltN.autoencoder x - x‖ ≤ ε_AE)
    (hAE_mapsTo : Set.MapsTo dltN.autoencoder (P_N '' 𝒦) (P_N '' 𝒦))
    (hΦN_inv : ∀ x ∈ P_N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, Φ_N t₂ t₁ x ∈ P_N '' 𝒦)
    (hΦN_lip : ∀ x ∈ P_N '' 𝒦, ∀ y ∈ P_N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖Φ_N t₂ t₁ x - Φ_N t₂ t₁ y‖ ≤ Real.exp (L_ΦN * |t₂ - t₁|) * ‖x - y‖) :
    sSup ((fun p : ℝ × ℝ × 𝒳 ↦
        ‖(liftedLatentTwin P_N R_N dltN).eval p.1 p.2.2 p.2.1 - Φ p.2.1 p.1 p.2.2‖) ''
        (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ 𝒦)) ≤
      C * ε_disc + C * (1 + Real.exp (L_ΦN * T)) * ε_AE + C * L_dN * ε_map := by
  obtain ⟨u₀, hu₀⟩ := h𝒦_ne
  refine csSup_le ⟨_, ⟨(0, 0, u₀), ⟨left_mem_Icc.2 hT, left_mem_Icc.2 hT, hu₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨t₁, t₂, u₁⟩, ⟨ht₁, ht₂, hu₁⟩, rfl⟩
  exact (norm_liftedLatentTwin_sub_flow_le P_N R_N dltN Φ Φ_N hC hLd hLΦ hRN_lip hdisc hd_lip hmap
    hAE (fun _ hx₁ s₁ hs₁ s₂ hs₂ ↦ hAE _ (hΦN_inv _ (hAE_mapsTo hx₁) s₁ hs₁ s₂ hs₂))
    (fun _ hx₁ s₁ hs₁ s₂ hs₂ ↦ hΦN_lip _ (hAE_mapsTo hx₁) _ hx₁ s₁ hs₁ s₂ hs₂) hu₁ ht₁ ht₂).2

/-- Specialization of the lifted PDE Latent Twin error bound to continuous linear operators
`P_N : 𝒳 →L[ℝ] E_N` and `R_N : E_N →L[ℝ] 𝒳` with `‖R_N‖ ≤ C`. -/
theorem sSup_norm_liftedLatentTwin_sub_flow_le_of_linear_clm [NormedSpace ℝ 𝒳] [NormedSpace ℝ E_N]
    (P_N : 𝒳 →L[ℝ] E_N) (R_N : E_N →L[ℝ] 𝒳) (dltN : DynamicalLatentTwin E_N Z_N ℝ)
    (Φ : ℝ → ℝ → 𝒳 → 𝒳) (Φ_N : ℝ → ℝ → E_N → E_N)
    {𝒦 : Set 𝒳} (h𝒦_ne : 𝒦.Nonempty) {T C L_dN L_ΦN ε_disc ε_AE ε_map : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hLd : 0 ≤ L_dN) (hLΦ : 0 ≤ L_ΦN) (hRN_norm : ‖R_N‖ ≤ C)
    (hdisc : ∀ u₁ ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖R_N (Φ_N t₂ t₁ (P_N u₁)) - Φ t₂ t₁ u₁‖ ≤ C * ε_disc)
    (hd_lip : ∀ z₁ z₂ : Z_N, ‖dltN.decode z₁ - dltN.decode z₂‖ ≤ L_dN * ‖z₁ - z₂‖)
    (hmap : ∀ z₁ : Z_N, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖dltN.latentMap z₁ t₁ t₂ - dltN.exactLatentFlow Φ_N z₁ t₁ t₂‖ ≤ ε_map)
    (hAE : ∀ x ∈ P_N '' 𝒦, ‖dltN.autoencoder x - x‖ ≤ ε_AE)
    (hAE_mapsTo : Set.MapsTo dltN.autoencoder (P_N '' 𝒦) (P_N '' 𝒦))
    (hΦN_inv : ∀ x ∈ P_N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, Φ_N t₂ t₁ x ∈ P_N '' 𝒦)
    (hΦN_lip : ∀ x ∈ P_N '' 𝒦, ∀ y ∈ P_N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖Φ_N t₂ t₁ x - Φ_N t₂ t₁ y‖ ≤ Real.exp (L_ΦN * |t₂ - t₁|) * ‖x - y‖) :
    sSup ((fun p : ℝ × ℝ × 𝒳 ↦
        ‖(liftedLatentTwin P_N R_N dltN).eval p.1 p.2.2 p.2.1 - Φ p.2.1 p.1 p.2.2‖) ''
        (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ 𝒦)) ≤
      C * ε_disc + C * (1 + Real.exp (L_ΦN * T)) * ε_AE + C * L_dN * ε_map :=
  sSup_norm_liftedLatentTwin_sub_flow_le_of_invariant P_N R_N dltN Φ Φ_N h𝒦_ne hT hC hLd hLΦ
    (fun x y ↦ by
      rw [← map_sub]
      exact (R_N.le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right hRN_norm (norm_nonneg _)))
    hdisc hd_lip hmap hAE hAE_mapsTo hΦN_inv hΦN_lip

/-- End-to-end Carathéodory PDE Latent Twin approximation theorem combining two-sided Carathéodory
well-posedness of `odeFlow ℒ` on `𝒳` with continuous spatial discretization `(P_N, R_N)` and
discrete Carathéodory ODE flow `odeFlow G_N` on `E_N`: there exists `L_ΦN > 0` on `P_N '' 𝒦` such
that every invariant-domain discrete Latent Twin satisfies the uniform `sSup` bound on
`[0, T]² × 𝒦`. -/
theorem pdeLatentTwin_uniform_approx
    [NormedSpace ℝ 𝒳] [CompleteSpace 𝒳] [NormedSpace ℝ E_N] [CompleteSpace E_N]
    (ℒ : 𝒳 → ℝ → 𝒳) {T : ℝ} (hT : 0 ≤ T)
    (hmeas : ∀ u : 𝒳, AEStronglyMeasurable (fun t ↦ ℒ u t) (volume.restrict (Set.Icc 0 T)))
    (hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzOnWith K (fun u ↦ ℒ u t) (Metric.closedBall 0 R))
    (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
      ∀ u : 𝒳, ∀ t ∈ Set.Icc 0 T, ‖ℒ u t‖ ≤ a t + b * ‖u‖)
    {𝒦 : Set 𝒳} (h𝒦 : IsCompact 𝒦) (h𝒦_ne : 𝒦.Nonempty)
    (P_N : 𝒳 → E_N) (hPN_cont : Continuous P_N) (R_N : E_N → 𝒳) (G_N : E_N → ℝ → E_N)
    (hmeasN : ∀ x : E_N, AEStronglyMeasurable (fun t ↦ G_N x t) (volume.restrict (Set.Icc 0 T)))
    (hlocLipN : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzOnWith K (fun x ↦ G_N x t) (Metric.closedBall 0 R))
    (hgrowthN : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
      ∀ x : E_N, ∀ t ∈ Set.Icc 0 T, ‖G_N x t‖ ≤ a t + b * ‖x‖)
    (hΦN_inv : ∀ x ∈ P_N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      odeFlow G_N hT hmeasN hlocLipN hgrowthN t₂ t₁ x ∈ P_N '' 𝒦) :
    ∃ L_ΦN : ℝ, 0 < L_ΦN ∧
      (∀ x ∈ P_N '' 𝒦, ∀ y ∈ P_N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
        ‖odeFlow G_N hT hmeasN hlocLipN hgrowthN t₂ t₁ x -
            odeFlow G_N hT hmeasN hlocLipN hgrowthN t₂ t₁ y‖ ≤
          Real.exp (L_ΦN * |t₂ - t₁|) * ‖x - y‖) ∧
      ∀ {Z' : Type*} [NormedAddCommGroup Z'] (dltN : DynamicalLatentTwin E_N Z' ℝ)
        {C L_dN ε_disc ε_AE ε_map : ℝ},
        0 ≤ C → 0 ≤ L_dN →
        (∀ x y : E_N, ‖R_N x - R_N y‖ ≤ C * ‖x - y‖) →
        (∀ u₁ ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
          ‖R_N (odeFlow G_N hT hmeasN hlocLipN hgrowthN t₂ t₁ (P_N u₁)) -
            odeFlow ℒ hT hmeas hlocLip hgrowth t₂ t₁ u₁‖ ≤ C * ε_disc) →
        (∀ z₁ z₂ : Z', ‖dltN.decode z₁ - dltN.decode z₂‖ ≤ L_dN * ‖z₁ - z₂‖) →
        (∀ z₁ : Z', ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
          ‖dltN.latentMap z₁ t₁ t₂ -
            dltN.exactLatentFlow (odeFlow G_N hT hmeasN hlocLipN hgrowthN) z₁ t₁ t₂‖ ≤ ε_map) →
        (∀ x ∈ P_N '' 𝒦, ‖dltN.autoencoder x - x‖ ≤ ε_AE) →
        Set.MapsTo dltN.autoencoder (P_N '' 𝒦) (P_N '' 𝒦) →
        sSup ((fun p : ℝ × ℝ × 𝒳 ↦
            ‖(liftedLatentTwin P_N R_N dltN).eval p.1 p.2.2 p.2.1 -
              odeFlow ℒ hT hmeas hlocLip hgrowth p.2.1 p.1 p.2.2‖) ''
            (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ 𝒦)) ≤
          C * ε_disc + C * (1 + Real.exp (L_ΦN * T)) * ε_AE + C * L_dN * ε_map := by
  obtain ⟨L, _, hLipN⟩ :=
    norm_odeFlow_sub_le_of_compact G_N hT hmeasN hlocLipN hgrowthN (h𝒦.image hPN_cont)
  let L_ΦN : ℝ := max L 1
  have hLΦ_pos : 0 < L_ΦN := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hLipN' : ∀ x ∈ P_N '' 𝒦, ∀ y ∈ P_N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖odeFlow G_N hT hmeasN hlocLipN hgrowthN t₂ t₁ x -
          odeFlow G_N hT hmeasN hlocLipN hgrowthN t₂ t₁ y‖ ≤
        Real.exp (L_ΦN * |t₂ - t₁|) * ‖x - y‖ := fun x hx y hy t₁ ht₁ t₂ ht₂ ↦ by
    refine (hLipN ht₁ ht₂ x hx y hy).trans ?_
    have hexp : Real.exp (L * |t₂ - t₁|) ≤ Real.exp (L_ΦN * |t₂ - t₁|) := by
      gcongr; exact le_max_left L 1
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  refine ⟨L_ΦN, hLΦ_pos, hLipN', ?_⟩
  intro Z' _ dltN C L_dN ε_disc ε_AE ε_map hC hLd hRN_lip hdisc hd_lip hmap hAE hAE_mapsTo
  exact sSup_norm_liftedLatentTwin_sub_flow_le_of_invariant P_N R_N dltN
    (odeFlow ℒ hT hmeas hlocLip hgrowth) (odeFlow G_N hT hmeasN hlocLipN hgrowthN)
    h𝒦_ne hT hC hLd hLΦ_pos.le hRN_lip hdisc hd_lip hmap hAE hAE_mapsTo hΦN_inv hLipN'

/-- Asymptotic convergence as `N → ∞`: when `ε_disc(N) → 0`, `ε_AE(N) → 0`, and `ε_map(N) → 0`
with uniformly bounded `C`, `L_{d,N} ≤ L_{d,max}`, and `L_{Φ_N} ≤ L_max`, the uniform PDE Latent
Twin error on `[0, T]² × 𝒦` converges to `0`. -/
theorem tendsto_sSup_liftedLatentTwin_sub_flow
    {E_N Z_N : ℕ → Type*} [∀ N, NormedAddCommGroup (E_N N)] [∀ N, NormedAddCommGroup (Z_N N)]
    (P_N : ∀ N, 𝒳 → E_N N) (R_N : ∀ N, E_N N → 𝒳)
    (dltN : ∀ N, DynamicalLatentTwin (E_N N) (Z_N N) ℝ)
    (Φ : ℝ → ℝ → 𝒳 → 𝒳) (Φ_N : ∀ N, ℝ → ℝ → E_N N → E_N N)
    {𝒦 : Set 𝒳} (h𝒦_ne : 𝒦.Nonempty) {T C L_d_max L_max : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (ε_disc ε_AE ε_map L_dN L_ΦN : ℕ → ℝ)
    (hLd_bound : ∀ N, 0 ≤ L_dN N ∧ L_dN N ≤ L_d_max)
    (hLΦ_bound : ∀ N, 0 ≤ L_ΦN N ∧ L_ΦN N ≤ L_max)
    (hRN_lip : ∀ N, ∀ x y : E_N N, ‖R_N N x - R_N N y‖ ≤ C * ‖x - y‖)
    (hdisc : ∀ N, ∀ u₁ ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖R_N N (Φ_N N t₂ t₁ (P_N N u₁)) - Φ t₂ t₁ u₁‖ ≤ C * ε_disc N)
    (hd_lip : ∀ N, ∀ z₁ z₂ : Z_N N,
      ‖(dltN N).decode z₁ - (dltN N).decode z₂‖ ≤ L_dN N * ‖z₁ - z₂‖)
    (hmap : ∀ N, ∀ z₁ : Z_N N, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖(dltN N).latentMap z₁ t₁ t₂ - (dltN N).exactLatentFlow (Φ_N N) z₁ t₁ t₂‖ ≤ ε_map N)
    (hAE : ∀ N, ∀ x ∈ P_N N '' 𝒦, ‖(dltN N).autoencoder x - x‖ ≤ ε_AE N)
    (hAE_mapsTo : ∀ N, Set.MapsTo (dltN N).autoencoder (P_N N '' 𝒦) (P_N N '' 𝒦))
    (hΦN_inv : ∀ N, ∀ x ∈ P_N N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      Φ_N N t₂ t₁ x ∈ P_N N '' 𝒦)
    (hΦN_lip : ∀ N, ∀ x ∈ P_N N '' 𝒦, ∀ y ∈ P_N N '' 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖Φ_N N t₂ t₁ x - Φ_N N t₂ t₁ y‖ ≤ Real.exp (L_ΦN N * |t₂ - t₁|) * ‖x - y‖)
    (hε_disc : Tendsto ε_disc atTop (𝓝 0)) (hε_AE : Tendsto ε_AE atTop (𝓝 0))
    (hε_map : Tendsto ε_map atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ sSup ((fun p : ℝ × ℝ × 𝒳 ↦
        ‖(liftedLatentTwin (P_N N) (R_N N) (dltN N)).eval p.1 p.2.2 p.2.1 - Φ p.2.1 p.1 p.2.2‖) ''
        (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ 𝒦))) atTop (𝓝 0) := by
  obtain ⟨u₀, hu₀⟩ := h𝒦_ne
  let upper : ℕ → ℝ := fun N ↦
    C * ε_disc N + C * (1 + Real.exp (L_max * T)) * ε_AE N + C * L_d_max * ε_map N
  have hupper_tendsto : Tendsto upper atTop (𝓝 0) := by
    simpa [upper] using ((hε_disc.const_mul C).add
      (hε_AE.const_mul (C * (1 + Real.exp (L_max * T))))).add (hε_map.const_mul (C * L_d_max))
  refine squeeze_zero (fun N ↦ Real.sSup_nonneg ?_) (fun N ↦ ?_) hupper_tendsto
  · rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _
  · have hbound := sSup_norm_liftedLatentTwin_sub_flow_le_of_invariant (P_N N) (R_N N) (dltN N)
      Φ (Φ_N N) ⟨u₀, hu₀⟩ hT hC (hLd_bound N).1 (hLΦ_bound N).1 (hRN_lip N) (hdisc N) (hd_lip N)
      (hmap N) (hAE N) (hAE_mapsTo N) (hΦN_inv N) (hΦN_lip N)
    have hεAE_nn : 0 ≤ ε_AE N := (norm_nonneg _).trans (hAE N (P_N N u₀) ⟨u₀, hu₀, rfl⟩)
    have hεmap_nn : 0 ≤ ε_map N := (norm_nonneg _).trans
      (hmap N ((dltN N).encode (P_N N u₀)) 0 (left_mem_Icc.2 hT) 0 (left_mem_Icc.2 hT))
    have hexp_le : Real.exp (L_ΦN N * T) ≤ Real.exp (L_max * T) := by
      gcongr; exact (hLΦ_bound N).2
    have hLd_le : L_dN N ≤ L_d_max := (hLd_bound N).2
    refine hbound.trans ?_; dsimp only [upper]; gcongr

/-- Pointwise identity-autoencoder specialization (`Z_N = E_N`,
`dltN = DynamicalLatentTwin.idAutoencoder m_N`): the PDE error reduces to `C ε_disc + C ε_map`. -/
theorem norm_liftedLatentTwin_idAutoencoder_sub_flow_le (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (m_N : E_N → ℝ → ℝ → E_N) (Φ : ℝ → ℝ → 𝒳 → 𝒳) (Φ_N : ℝ → ℝ → E_N → E_N)
    {𝒦 : Set 𝒳} {T C ε_disc ε_map : ℝ} (hC : 0 ≤ C)
    (hRN_lip : ∀ x y : E_N, ‖R_N x - R_N y‖ ≤ C * ‖x - y‖)
    (hdisc : ∀ u₁ ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖R_N (Φ_N t₂ t₁ (P_N u₁)) - Φ t₂ t₁ u₁‖ ≤ C * ε_disc)
    (hmap : ∀ x₁ : E_N, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖m_N x₁ t₁ t₂ - Φ_N t₂ t₁ x₁‖ ≤ ε_map)
    {u₁ : 𝒳} (hu₁ : u₁ ∈ 𝒦) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    ‖(liftedLatentTwin P_N R_N (.idAutoencoder m_N)).eval t₁ u₁ t₂ - Φ t₂ t₁ u₁‖ ≤
      C * ε_disc + C * ε_map := by
  have h1 := (hRN_lip _ _).trans (mul_le_mul_of_nonneg_left (hmap (P_N u₁) t₁ ht₁ t₂ ht₂) hC)
  have h2 := hdisc u₁ hu₁ t₁ ht₁ t₂ ht₂
  rw [liftedLatentTwin_eval, DynamicalLatentTwin.eval_idAutoencoder]
  linarith [norm_sub_le_norm_sub_add_norm_sub (R_N (m_N (P_N u₁) t₁ t₂))
    (R_N (Φ_N t₂ t₁ (P_N u₁))) (Φ t₂ t₁ u₁)]

/-- Uniform supremum identity-autoencoder specialization over `[0, T]² × 𝒦`: when `Z_N = E_N` and
`dltN = DynamicalLatentTwin.idAutoencoder m_N`, the uniform PDE Latent Twin error is bounded by
`C ε_disc + C ε_map`. -/
theorem sSup_norm_liftedLatentTwin_idAutoencoder_sub_flow_le (P_N : 𝒳 → E_N) (R_N : E_N → 𝒳)
    (m_N : E_N → ℝ → ℝ → E_N) (Φ : ℝ → ℝ → 𝒳 → 𝒳) (Φ_N : ℝ → ℝ → E_N → E_N)
    {𝒦 : Set 𝒳} (h𝒦_ne : 𝒦.Nonempty) {T C ε_disc ε_map : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hRN_lip : ∀ x y : E_N, ‖R_N x - R_N y‖ ≤ C * ‖x - y‖)
    (hdisc : ∀ u₁ ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖R_N (Φ_N t₂ t₁ (P_N u₁)) - Φ t₂ t₁ u₁‖ ≤ C * ε_disc)
    (hmap : ∀ x₁ : E_N, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖m_N x₁ t₁ t₂ - Φ_N t₂ t₁ x₁‖ ≤ ε_map) :
    sSup ((fun p : ℝ × ℝ × 𝒳 ↦
        ‖(liftedLatentTwin P_N R_N (.idAutoencoder m_N)).eval p.1 p.2.2 p.2.1 -
          Φ p.2.1 p.1 p.2.2‖) ''
        (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ 𝒦)) ≤
      C * ε_disc + C * ε_map := by
  obtain ⟨u₀, hu₀⟩ := h𝒦_ne
  refine csSup_le ⟨_, ⟨(0, 0, u₀), ⟨left_mem_Icc.2 hT, left_mem_Icc.2 hT, hu₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨t₁, t₂, u₁⟩, ⟨ht₁, ht₂, hu₁⟩, rfl⟩
  exact norm_liftedLatentTwin_idAutoencoder_sub_flow_le P_N R_N m_N Φ Φ_N hC hRN_lip hdisc hmap
    hu₁ ht₁ ht₂

end PDEApproximation

/-! ### 4. Infinite-Dimensional Separable Witness and Sharpness Counterexample -/

/-- Joint intended-domain non-vacuity witness on the infinite-dimensional separable Banach space
`𝒳 = C(Set.Icc (0 : ℝ) 1, ℝ)`: a spatial-mode oscillator PDE `∂_t u = ℒ(u, t)` on `[0, 1]` over
the compact invariant circle `𝒦 = { cos θ · cos(π s) + sin θ · sin(π s) }`, discretized onto
`EuclideanSpace ℝ (Fin 2)` via `P_2(u) = (u(0), u(1/2))` and `R_2(y) = y₀ cos(π s) + y₁ sin(π s)`
(`R_2 ∘ P_2 ≠ id`, `C = 2`, `ε_disc = 0`), paired with a non-identity rational-rotation discrete
autoencoder (`dlt2.autoencoder ≠ id`, `ε_AE = 1/10`) and a genuinely perturbed latent map
`dlt2.latentMap ≠ dlt2.exactLatentFlow Φ_2` (`ε_map = 1/20`). -/
theorem pdeLatentTwin_nonvacuous_witness :
    let 𝒳 := C(Set.Icc (0 : ℝ) 1, ℝ)
    let I : Set ℝ := Set.Icc 0 1
    SeparableSpace 𝒳 ∧
    ∃ (ℒ : 𝒳 → ℝ → 𝒳)
      (hmeas : ∀ u : 𝒳, AEStronglyMeasurable (fun t ↦ ℒ u t) (volume.restrict I))
      (hlocLip : ∀ R : ℝ, 0 ≤ R →
        ∃ K : ℝ≥0, ∀ t ∈ I, LipschitzOnWith K (fun u ↦ ℒ u t) (Metric.closedBall 0 R))
      (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a I ∧
        ∀ u : 𝒳, ∀ t ∈ I, ‖ℒ u t‖ ≤ a t + b * ‖u‖)
      (𝒦 : Set 𝒳) (P_2 : 𝒳 → EuclideanSpace ℝ (Fin 2)) (R_2 : EuclideanSpace ℝ (Fin 2) → 𝒳)
      (G_2 : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (hmeas2 : ∀ x, AEStronglyMeasurable (fun t ↦ G_2 x t) (volume.restrict I))
      (hlocLip2 : ∀ R : ℝ, 0 ≤ R →
        ∃ K : ℝ≥0, ∀ t ∈ I, LipschitzOnWith K (fun x ↦ G_2 x t) (Metric.closedBall 0 R))
      (hgrowth2 : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a I ∧
        ∀ x, ∀ t ∈ I, ‖G_2 x t‖ ≤ a t + b * ‖x‖)
      (dlt2 : DynamicalLatentTwin (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ)
      (Φ : ℝ → ℝ → 𝒳 → 𝒳)
      (Φ_2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      Φ = odeFlow ℒ zero_le_one hmeas hlocLip hgrowth ∧
      Φ_2 = odeFlow G_2 zero_le_one hmeas2 hlocLip2 hgrowth2 ∧
      IsCompact 𝒦 ∧ 𝒦.Nonempty ∧
      (∀ u ∈ 𝒦, ∀ t₁ ∈ I, ∀ t₂ ∈ I, Φ t₂ t₁ u ∈ 𝒦) ∧
      Continuous P_2 ∧ R_2 ∘ P_2 ≠ id ∧ spatialDiscError P_2 R_2 𝒦 = 0 ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖R_2 x - R_2 y‖ ≤ 2 * ‖x - y‖) ∧
      (∀ u₁ ∈ 𝒦, ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖R_2 (Φ_2 t₂ t₁ (P_2 u₁)) - Φ t₂ t₁ u₁‖ ≤ 2 * 0) ∧
      dlt2.autoencoder ≠ id ∧ dlt2.latentMap ≠ dlt2.exactLatentFlow Φ_2 ∧
      (∀ z₁ z₂, ‖dlt2.decode z₁ - dlt2.decode z₂‖ ≤ 2 * ‖z₁ - z₂‖) ∧
      (∀ z₁, ∀ t₁ ∈ I, ∀ t₂ ∈ I,
        ‖dlt2.latentMap z₁ t₁ t₂ - dlt2.exactLatentFlow Φ_2 z₁ t₁ t₂‖ ≤ 1 / 20) ∧
      (∀ x ∈ P_2 '' 𝒦, ‖dlt2.autoencoder x - x‖ ≤ 1 / 10) ∧
      Set.MapsTo dlt2.autoencoder (P_2 '' 𝒦) (P_2 '' 𝒦) ∧
      (∀ x ∈ P_2 '' 𝒦, ∀ t₁ ∈ I, ∀ t₂ ∈ I, Φ_2 t₂ t₁ x ∈ P_2 '' 𝒦) ∧
      ∃ L_Φ2 : ℝ, 0 < L_Φ2 ∧
        (∀ x ∈ P_2 '' 𝒦, ∀ y ∈ P_2 '' 𝒦, ∀ t₁ ∈ I, ∀ t₂ ∈ I,
          ‖Φ_2 t₂ t₁ x - Φ_2 t₂ t₁ y‖ ≤ Real.exp (L_Φ2 * |t₂ - t₁|) * ‖x - y‖) ∧
        sSup ((fun p : ℝ × ℝ × 𝒳 ↦
            ‖(liftedLatentTwin P_2 R_2 dlt2).eval p.1 p.2.2 p.2.1 - Φ p.2.1 p.1 p.2.2‖) ''
            (I ×ˢ I ×ˢ 𝒦)) ≤
          2 * 0 + 2 * (1 + Real.exp (L_Φ2 * 1)) * (1 / 10) + 2 * 2 * (1 / 20) := by
  let 𝒳 := C(Set.Icc (0 : ℝ) 1, ℝ)
  refine ⟨inferInstance, ?_⟩
  let s₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  let s_half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let s₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  let f₀ : 𝒳 := ⟨fun s ↦ Real.cos (Real.pi * s.1), by fun_prop⟩
  let f₁ : 𝒳 := ⟨fun s ↦ Real.sin (Real.pi * s.1), by fun_prop⟩
  have hf₀_norm : ‖f₀‖ ≤ 1 :=
    (f₀.norm_le zero_le_one).2 fun s ↦ by simpa [f₀, Real.norm_eq_abs] using Real.abs_cos_le_one _
  have hf₁_norm : ‖f₁‖ ≤ 1 :=
    (f₁.norm_le zero_le_one).2 fun s ↦ by simpa [f₁, Real.norm_eq_abs] using Real.abs_sin_le_one _
  have hf₀_s₀ : f₀ s₀ = 1 := by change Real.cos (Real.pi * 0) = 1; simp
  have hf₀_half : f₀ s_half = 0 := by
    change Real.cos (Real.pi * (1 / 2)) = 0; rw [mul_one_div, Real.cos_pi_div_two]
  have hf₁_s₀ : f₁ s₀ = 0 := by change Real.sin (Real.pi * 0) = 0; simp
  have hf₁_half : f₁ s_half = 1 := by
    change Real.sin (Real.pi * (1 / 2)) = 1; rw [mul_one_div, Real.sin_pi_div_two]
  have hcomb_norm : ∀ c₀ c₁ : ℝ, ‖c₀ • f₀ + c₁ • f₁‖ ≤ |c₀| + |c₁| := fun c₀ c₁ ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hf₀_norm (abs_nonneg c₀),
      mul_le_mul_of_nonneg_left hf₁_norm (abs_nonneg c₁)]
  let ℒ : 𝒳 → ℝ → 𝒳 := fun u _ ↦ (-u s_half) • f₀ + (u s₀) • f₁
  have hℒ_norm : ∀ u : 𝒳, ‖ℒ u 0‖ ≤ 2 * ‖u‖ := fun u ↦ by
    refine (hcomb_norm (-u s_half) (u s₀)).trans ?_
    rw [abs_neg]
    linarith [show |u s_half| ≤ ‖u‖ by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm s_half,
      show |u s₀| ≤ ‖u‖ by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm s₀]
  have hℒ_sub : ∀ u v : 𝒳, ℒ u 0 - ℒ v 0 = ℒ (u - v) 0 := fun u v ↦ by
    ext s
    change (-u s_half) * f₀ s + (u s₀) * f₁ s - ((-v s_half) * f₀ s + (v s₀) * f₁ s) =
      (-(u s_half - v s_half)) * f₀ s + (u s₀ - v s₀) * f₁ s
    ring
  have hcont : ∀ u : 𝒳, ContinuousOn (fun t ↦ ℒ u t) (Set.Icc 0 1) := fun _ ↦ continuousOn_const
  have hmeas : ∀ u : 𝒳, AEStronglyMeasurable (fun t ↦ ℒ u t) (volume.restrict (Set.Icc 0 1)) :=
    fun _ ↦ aestronglyMeasurable_const
  have hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 1, LipschitzOnWith K (fun u ↦ ℒ u t) (Metric.closedBall 0 R) :=
    fun _ _ ↦ ⟨2, fun _ _ ↦ LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
      change ‖ℒ u 0 - ℒ v 0‖ ≤ 2 * ‖u - v‖; rw [hℒ_sub]; exact hℒ_norm (u - v))⟩
  have hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 1) ∧
      ∀ u : 𝒳, ∀ t ∈ Set.Icc 0 1, ‖ℒ u t‖ ≤ a t + b * ‖u‖ :=
    ⟨fun _ ↦ 0, 2, zero_le_two, integrableOn_zero, fun u _ _ ↦ by
      change ‖ℒ u 0‖ ≤ 0 + 2 * ‖u‖; rw [zero_add]; exact hℒ_norm u⟩
  let curve : ℝ → 𝒳 := fun θ ↦ Real.cos θ • f₀ + Real.sin θ • f₁
  have hcurve_cont : Continuous curve := by fun_prop
  let 𝒦 : Set 𝒳 := curve '' Set.Icc 0 (2 * Real.pi)
  have hcurve_mem : ∀ φ : ℝ, curve φ ∈ 𝒦 := fun φ ↦ by
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊φ / (2 * Real.pi)⌋
    let φ' : ℝ := φ - (k : ℝ) * (2 * Real.pi)
    have hfl_le : (k : ℝ) * (2 * Real.pi) ≤ φ :=
      (le_div_iff₀ h2pi).1 (Int.floor_le (φ / (2 * Real.pi)))
    have hlt_fl : φ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).1 (by simp [k])
    refine ⟨φ', ⟨by linarith, by linarith⟩, ?_⟩
    have hper : curve (φ' + (k : ℝ) * (2 * Real.pi)) = curve φ' := by
      simp [curve, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    rw [← hper, sub_add_cancel]
  let Φ := odeFlow ℒ zero_le_one hmeas hlocLip hgrowth
  have hΦ_curve : ∀ (θ : ℝ) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 1) {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc 0 1),
      Φ t₂ t₁ (curve θ) = curve (θ + (t₂ - t₁)) := fun θ t₁ ht₁ t₂ ht₂ ↦ by
    let γ : ℝ → 𝒳 := fun s ↦ curve (θ + (s - t₁))
    have hγ_deriv : ∀ s ∈ Set.Icc 0 1, HasDerivWithinAt γ (ℒ (γ s) s) (Set.Icc 0 1) s :=
      fun s _ ↦ by
        have harg : HasDerivAt (fun r : ℝ ↦ θ + (r - t₁)) 1 s := by
          simpa using ((hasDerivAt_id s).sub_const t₁).const_add θ
        have hd_cos : HasDerivAt (fun r : ℝ ↦ Real.cos (θ + (r - t₁)) • f₀)
            (-Real.sin (θ + (s - t₁)) • f₀) s := by
          simpa using ((Real.hasDerivAt_cos (θ + (s - t₁))).comp s harg).smul_const f₀
        have hd_sin : HasDerivAt (fun r : ℝ ↦ Real.sin (θ + (r - t₁)) • f₁)
            (Real.cos (θ + (s - t₁)) • f₁) s := by
          simpa using ((Real.hasDerivAt_sin (θ + (s - t₁))).comp s harg).smul_const f₁
        have hγ_s₀ : γ s s₀ = Real.cos (θ + (s - t₁)) := by
          change Real.cos (θ + (s - t₁)) * f₀ s₀ + Real.sin (θ + (s - t₁)) * f₁ s₀ = _
          rw [hf₀_s₀, hf₁_s₀]; ring
        have hγ_half : γ s s_half = Real.sin (θ + (s - t₁)) := by
          change Real.cos (θ + (s - t₁)) * f₀ s_half + Real.sin (θ + (s - t₁)) * f₁ s_half = _
          rw [hf₀_half, hf₁_half]; ring
        have hval : ℒ (γ s) s = -Real.sin (θ + (s - t₁)) • f₀ + Real.cos (θ + (s - t₁)) • f₁ := by
          simp [ℒ, hγ_s₀, hγ_half]
        rw [hval]; exact (hd_cos.add hd_sin).hasDerivWithinAt
    simpa [γ] using (eq_odeFlow_of_hasDerivWithinAt ℒ zero_le_one hmeas hlocLip hgrowth hcont
      (hcurve_cont.comp (by fun_prop)).continuousOn hγ_deriv ht₁ ht₂).symm
  have h𝒦_inv : ∀ u ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 1, ∀ t₂ ∈ Set.Icc 0 1, Φ t₂ t₁ u ∈ 𝒦 := by
    rintro _ ⟨θ, _, rfl⟩ t₁ ht₁ t₂ ht₂; rw [hΦ_curve θ ht₁ ht₂]; exact hcurve_mem _
  let P_2 : 𝒳 → EuclideanSpace ℝ (Fin 2) := fun u ↦ WithLp.toLp 2 ![u s₀, u s_half]
  let R_2 : EuclideanSpace ℝ (Fin 2) → 𝒳 := fun y ↦ (y.ofLp 0) • f₀ + (y.ofLp 1) • f₁
  have hP2_cont : Continuous P_2 := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_eval_const s₀
    · exact continuous_eval_const s_half)
  have hRP_ne : R_2 ∘ P_2 ≠ id := fun hid ↦ by
    have hc : (R_2 (P_2 (ContinuousMap.const _ 1))) s₁ = (ContinuousMap.const _ (1 : ℝ)) s₁ :=
      DFunLike.congr_fun (congrFun hid (ContinuousMap.const _ 1)) s₁
    change (1 : ℝ) * Real.cos (Real.pi * 1) + (1 : ℝ) * Real.sin (Real.pi * 1) = 1 at hc
    rw [mul_one, Real.cos_pi, Real.sin_pi] at hc; norm_num at hc
  have hR2_lip : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖R_2 x - R_2 y‖ ≤ 2 * ‖x - y‖ := fun x y ↦ by
    have hdiff : R_2 x - R_2 y = (x.ofLp 0 - y.ofLp 0) • f₀ + (x.ofLp 1 - y.ofLp 1) • f₁ := by
      ext s
      change x.ofLp 0 * f₀ s + x.ofLp 1 * f₁ s - (y.ofLp 0 * f₀ s + y.ofLp 1 * f₁ s) =
        (x.ofLp 0 - y.ofLp 0) * f₀ s + (x.ofLp 1 - y.ofLp 1) * f₁ s; ring
    have hc0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hc1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
    rw [hdiff]; linarith [hcomb_norm (x.ofLp 0 - y.ofLp 0) (x.ofLp 1 - y.ofLp 1)]
  let G_2 : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x _ ↦ WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0]
  have hG2_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖G_2 x 0‖ = ‖x‖ := fun x ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; simp [G_2, Fin.sum_univ_two, add_comm]
  have hG2_sub : ∀ x y : EuclideanSpace ℝ (Fin 2), G_2 x 0 - G_2 y 0 = G_2 (x - y) 0 :=
    fun x y ↦ by ext i; fin_cases i <;> simp [G_2]; ring
  have hcont2 : ∀ x, ContinuousOn (fun t ↦ G_2 x t) (Set.Icc 0 1) := fun _ ↦ continuousOn_const
  have hmeas2 : ∀ x, AEStronglyMeasurable (fun t ↦ G_2 x t) (volume.restrict (Set.Icc 0 1)) :=
    fun _ ↦ aestronglyMeasurable_const
  have hlocLip2 : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 1,
        LipschitzOnWith K (fun x ↦ G_2 x t) (Metric.closedBall 0 R) := fun _ _ ↦
    ⟨1, fun _ _ ↦ LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      change ‖G_2 x 0 - G_2 y 0‖ ≤ ‖x - y‖; rw [hG2_sub, hG2_norm])⟩
  have hgrowth2 : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 1) ∧
      ∀ x, ∀ t ∈ Set.Icc 0 1, ‖G_2 x t‖ ≤ a t + b * ‖x‖ :=
    ⟨fun _ ↦ 0, 1, zero_le_one, integrableOn_zero, fun x _ _ ↦ by
      change ‖G_2 x 0‖ ≤ 0 + 1 * ‖x‖; rw [hG2_norm, zero_add, one_mul]⟩
  let Φ_2 := odeFlow G_2 zero_le_one hmeas2 hlocLip2 hgrowth2
  have hP2_curve : ∀ φ : ℝ, P_2 (curve φ) = WithLp.toLp 2 ![Real.cos φ, Real.sin φ] := fun φ ↦ by
    have hc0 : curve φ s₀ = Real.cos φ := by
      change Real.cos φ * f₀ s₀ + Real.sin φ * f₁ s₀ = _; rw [hf₀_s₀, hf₁_s₀]; ring
    have hc1 : curve φ s_half = Real.sin φ := by
      change Real.cos φ * f₀ s_half + Real.sin φ * f₁ s_half = _; rw [hf₀_half, hf₁_half]; ring
    ext i; fin_cases i <;> simp [P_2, hc0, hc1]
  have hR2_pt : ∀ φ : ℝ, R_2 (WithLp.toLp 2 ![Real.cos φ, Real.sin φ]) = curve φ :=
    fun _ ↦ by ext s; rfl
  have hΦ2_pt : ∀ (θ : ℝ) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 1) {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Icc 0 1),
      Φ_2 t₂ t₁ (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) =
        WithLp.toLp 2 ![Real.cos (θ + (t₂ - t₁)), Real.sin (θ + (t₂ - t₁))] :=
    fun θ t₁ ht₁ t₂ ht₂ ↦ by
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun s ↦ WithLp.toLp 2 ![Real.cos (θ + (s - t₁)), Real.sin (θ + (s - t₁))]
      have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).continuousOn
      have hγ_deriv : ∀ s ∈ Set.Icc 0 1, HasDerivWithinAt γ (G_2 (γ s) s) (Set.Icc 0 1) s :=
        fun s _ ↦ by
          have harg : HasDerivAt (fun r : ℝ ↦ θ + (r - t₁)) 1 s := by
            simpa using ((hasDerivAt_id s).sub_const t₁).const_add θ
          have hd0 : HasDerivAt (fun r : ℝ ↦ Real.cos (θ + (r - t₁)))
              (-Real.sin (θ + (s - t₁))) s := by simpa using harg.cos
          have hd1 : HasDerivAt (fun r : ℝ ↦ Real.sin (θ + (r - t₁)))
              (Real.cos (θ + (s - t₁))) s := by simpa using harg.sin
          have hcomb := (hd0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
            (hd1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
          have hγ_eq :
              ((fun r : ℝ ↦ Real.cos (θ + (r - t₁)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
                fun r : ℝ ↦ Real.sin (θ + (r - t₁)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
                γ := by funext r; ext i; fin_cases i <;> simp [γ]
          rw [hγ_eq] at hcomb
          convert hcomb.hasDerivWithinAt using 1
          ext i; fin_cases i <;> simp [G_2, γ]
      simpa [γ] using (eq_odeFlow_of_hasDerivWithinAt G_2 zero_le_one hmeas2 hlocLip2 hgrowth2
        hcont2 hγ_cont hγ_deriv ht₁ ht₂).symm
  have h𝒦_compact : IsCompact 𝒦 := isCompact_Icc.image hcurve_cont
  have h𝒦_ne : 𝒦.Nonempty := ⟨curve 0, hcurve_mem 0⟩
  have hdisc_err : spatialDiscError P_2 R_2 𝒦 = 0 := by
    refine le_antisymm (spatialDiscError_le P_2 R_2 h𝒦_ne ?_) ?_
    · rintro _ ⟨θ, _, rfl⟩; rw [hP2_curve, hR2_pt, sub_self, norm_zero]
    · refine spatialDiscError_nonneg P_2 R_2 h𝒦_ne ⟨0, ?_⟩
      rintro _ ⟨_, ⟨θ, _, rfl⟩, rfl⟩
      change ‖R_2 (P_2 (curve θ)) - curve θ‖ ≤ 0
      rw [hP2_curve, hR2_pt, sub_self, norm_zero]
  have hdisc : ∀ u₁ ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 1, ∀ t₂ ∈ Set.Icc 0 1,
      ‖R_2 (Φ_2 t₂ t₁ (P_2 u₁)) - Φ t₂ t₁ u₁‖ ≤ 2 * 0 := by
    rintro _ ⟨θ, _, rfl⟩ t₁ ht₁ t₂ ht₂
    rw [hP2_curve, hΦ2_pt θ ht₁ ht₂, hR2_pt, hΦ_curve θ ht₁ ht₂, sub_self, norm_zero]; norm_num
  have hP2_img_eq : ∀ x ∈ P_2 '' 𝒦, ∃ φ : ℝ, x = WithLp.toLp 2 ![Real.cos φ, Real.sin φ] := by
    rintro _ ⟨_, ⟨θ, _, rfl⟩, rfl⟩; exact ⟨θ, hP2_curve θ⟩
  have hP2_img_mem : ∀ φ : ℝ, WithLp.toLp 2 ![Real.cos φ, Real.sin φ] ∈ P_2 '' 𝒦 :=
    fun φ ↦ ⟨curve φ, hcurve_mem φ, hP2_curve φ⟩
  let rot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2
    ![(220 / 221 : ℝ) * x.ofLp 0 - (21 / 221 : ℝ) * x.ofLp 1,
      (21 / 221 : ℝ) * x.ofLp 0 + (220 / 221 : ℝ) * x.ofLp 1]
  let δ_vec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 20, 0]
  have hδ_norm : ‖δ_vec‖ = 1 / 20 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [δ_vec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    rw [show (1 / 20 : ℝ) ^ 2 + 0 ^ 2 = (1 / 20 : ℝ) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  let dlt2 : DynamicalLatentTwin (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
    { encode := rot, decode := id, latentMap := fun z₁ t₁ t₂ ↦ rot (Φ_2 t₂ t₁ z₁) + δ_vec }
  have hdlt2_ne : dlt2.autoencoder ≠ id := fun hid ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0)
      (congrFun hid (WithLp.toLp 2 ![1, 0]))
    simp only [DynamicalLatentTwin.autoencoder_apply, dlt2, rot, id_eq] at hc; norm_num at hc
  have hdlt2_map_ne : dlt2.latentMap ≠ dlt2.exactLatentFlow Φ_2 := fun hmeq ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0)
      (congrFun (congrFun (congrFun hmeq 0) 0) 0)
    simp only [DynamicalLatentTwin.exactLatentFlow_apply, dlt2, id_eq, PiLp.add_apply,
      δ_vec, Fin.isValue, Matrix.cons_val_zero] at hc; linarith
  have hd_lip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
      ‖dlt2.decode z₁ - dlt2.decode z₂‖ ≤ 2 * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    change ‖z₁ - z₂‖ ≤ 2 * ‖z₁ - z₂‖; linarith [norm_nonneg (z₁ - z₂)]
  have hAE : ∀ x ∈ P_2 '' 𝒦, ‖dlt2.autoencoder x - x‖ ≤ 1 / 10 := fun x hx ↦ by
    obtain ⟨φ, rfl⟩ := hP2_img_eq x hx
    have hsq : ‖dlt2.autoencoder (WithLp.toLp 2 ![Real.cos φ, Real.sin φ]) -
        WithLp.toLp 2 ![Real.cos φ, Real.sin φ]‖ ^ 2 = 442 / 48841 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp only [DynamicalLatentTwin.autoencoder_apply, dlt2, rot, id_eq, WithLp.ofLp_sub,
        Pi.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      nlinarith [Real.cos_sq_add_sin_sq φ]
    have hsq_le : ‖dlt2.autoencoder (WithLp.toLp 2 ![Real.cos φ, Real.sin φ]) -
        WithLp.toLp 2 ![Real.cos φ, Real.sin φ]‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by rw [hsq]; norm_num
    nlinarith [norm_nonneg (dlt2.autoencoder (WithLp.toLp 2 ![Real.cos φ, Real.sin φ]) -
      WithLp.toLp 2 ![Real.cos φ, Real.sin φ])]
  have hAE_mapsTo : Set.MapsTo dlt2.autoencoder (P_2 '' 𝒦) (P_2 '' 𝒦) := fun x hx ↦ by
    obtain ⟨φ, rfl⟩ := hP2_img_eq x hx
    let θ₀ : ℝ := Real.arcsin (21 / 221)
    have hsin : Real.sin θ₀ = 21 / 221 := Real.sin_arcsin (by norm_num) (by norm_num)
    have hcos : Real.cos θ₀ = 220 / 221 := by
      rw [Real.cos_arcsin, show (1 : ℝ) - (21 / 221) ^ 2 = (220 / 221) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
    have hrot_eq : dlt2.autoencoder (WithLp.toLp 2 ![Real.cos φ, Real.sin φ]) =
        WithLp.toLp 2 ![Real.cos (φ + θ₀), Real.sin (φ + θ₀)] := by
      ext i; fin_cases i
      · simp [DynamicalLatentTwin.autoencoder_apply, dlt2, rot, Real.cos_add, hcos, hsin]; ring
      · simp [DynamicalLatentTwin.autoencoder_apply, dlt2, rot, Real.sin_add, hcos, hsin]; ring
    rw [hrot_eq]; exact hP2_img_mem (φ + θ₀)
  have hΦ2_inv : ∀ x ∈ P_2 '' 𝒦, ∀ t₁ ∈ Set.Icc 0 1, ∀ t₂ ∈ Set.Icc 0 1,
      Φ_2 t₂ t₁ x ∈ P_2 '' 𝒦 := fun x hx t₁ ht₁ t₂ ht₂ ↦ by
    obtain ⟨φ, rfl⟩ := hP2_img_eq x hx; rw [hΦ2_pt φ ht₁ ht₂]; exact hP2_img_mem _
  have hmap : ∀ z₁ : EuclideanSpace ℝ (Fin 2), ∀ t₁ ∈ Set.Icc 0 1, ∀ t₂ ∈ Set.Icc 0 1,
      ‖dlt2.latentMap z₁ t₁ t₂ - dlt2.exactLatentFlow Φ_2 z₁ t₁ t₂‖ ≤ 1 / 20 :=
    fun z₁ t₁ _ t₂ _ ↦ by
      have hsub : dlt2.latentMap z₁ t₁ t₂ - dlt2.exactLatentFlow Φ_2 z₁ t₁ t₂ = δ_vec := by
        rw [DynamicalLatentTwin.exactLatentFlow_apply]; exact add_sub_cancel_left _ _
      rw [hsub, hδ_norm]
  obtain ⟨L_Φ2, hLΦ2, hLip2, hbound⟩ := pdeLatentTwin_uniform_approx ℒ zero_le_one hmeas hlocLip
    hgrowth h𝒦_compact h𝒦_ne P_2 hP2_cont R_2 G_2 hmeas2 hlocLip2 hgrowth2 hΦ2_inv
  exact ⟨ℒ, hmeas, hlocLip, hgrowth, 𝒦, P_2, R_2, G_2, hmeas2, hlocLip2, hgrowth2, dlt2, Φ, Φ_2,
    rfl, rfl, h𝒦_compact, h𝒦_ne, h𝒦_inv, hP2_cont, hRP_ne, hdisc_err, hR2_lip, hdisc, hdlt2_ne,
    hdlt2_map_ne, hd_lip, hmap, hAE, hAE_mapsTo, hΦ2_inv, L_Φ2, hLΦ2, hLip2,
    hbound dlt2 zero_le_two zero_le_two hR2_lip hdisc hd_lip hmap hAE hAE_mapsTo⟩

/-- Sharpness counterexample showing that the continuous PDE flow Lipschitz exponent `L_𝒦` cannot
replace the discrete flow exponent `L_{Φ_N}` in the lifted approximation bound: on separable
`𝒳 = E_2 = Z_2 = EuclideanSpace ℝ (Fin 2)` over `T = 1`, with `ℒ = 0` (`Φ = id`, `L_𝒦 = 1` on
`𝒦 = [-1, 1] × {0}`), `P_2 = R_2 = id` (`C = 1`, `ε_disc = 0` or `1/4`), discrete ODE flow
`Φ_2 = odeFlow G_2` for `G_2((x₁, x₂), t) = (0, 10 x₂)` leaving `X_2 = P_2(𝒦)` invariant,
`e_2 = id`, `d_2(z₁, z₂) = (z₁, z₂ + 1)` (`ε_AE = 1`, `L_{d,2} = 1`), and `m_2 = m_2^*`
(`ε_map = 0` or `1/4`), we have
`‖Ψ̃(1, 0, 0) - Φ(1, 0, 0)‖ = exp 10 + 1 > 1 * (1/4) + 1 * (1 + exp 1) * 1 + 1 * 1 * (1/4)`. -/
theorem thm_pde_lipschitz_exponent_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let I : Set ℝ := Set.Icc 0 1
    ∃ (ℒ G_2 : E → ℝ → E)
      (hmeas : ∀ u, AEStronglyMeasurable (fun t ↦ ℒ u t) (volume.restrict I))
      (hlocLip : ∀ R : ℝ, 0 ≤ R →
        ∃ K : ℝ≥0, ∀ t ∈ I, LipschitzOnWith K (fun u ↦ ℒ u t) (Metric.closedBall 0 R))
      (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a I ∧
        ∀ u, ∀ t ∈ I, ‖ℒ u t‖ ≤ a t + b * ‖u‖)
      (hmeas2 : ∀ x, AEStronglyMeasurable (fun t ↦ G_2 x t) (volume.restrict I))
      (hlocLip2 : ∀ R : ℝ, 0 ≤ R →
        ∃ K : ℝ≥0, ∀ t ∈ I, LipschitzOnWith K (fun x ↦ G_2 x t) (Metric.closedBall 0 R))
      (hgrowth2 : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a I ∧
        ∀ x, ∀ t ∈ I, ‖G_2 x t‖ ≤ a t + b * ‖x‖)
      (𝒦 : Set E) (P_2 R_2 : E → E) (Φ Φ_2 : ℝ → ℝ → E → E) (dlt2 : DynamicalLatentTwin E E ℝ),
      Φ = odeFlow ℒ zero_le_one hmeas hlocLip hgrowth ∧
      Φ_2 = odeFlow G_2 zero_le_one hmeas2 hlocLip2 hgrowth2 ∧
      IsCompact 𝒦 ∧ 𝒦.Nonempty ∧
      (∀ u ∈ 𝒦, ∀ t₁ ∈ I, ∀ t₂ ∈ I, Φ t₂ t₁ u ∈ 𝒦) ∧
      (∀ u ∈ 𝒦, ∀ v ∈ 𝒦, ∀ t₁ ∈ I, ∀ t₂ ∈ I,
        ‖Φ t₂ t₁ u - Φ t₂ t₁ v‖ ≤ Real.exp ((1 : ℝ) * |t₂ - t₁|) * ‖u - v‖) ∧
      Continuous P_2 ∧
      (∀ x y : E, ‖R_2 x - R_2 y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ u ∈ 𝒦, ‖R_2 (P_2 u) - u‖ ≤ 0) ∧
      (∀ u₁ ∈ 𝒦, ∀ t₁ ∈ I, ∀ t₂ ∈ I, ‖R_2 (Φ_2 t₂ t₁ (P_2 u₁)) - Φ t₂ t₁ u₁‖ ≤ 1 * 0) ∧
      (∀ x y : E, ‖dlt2.encode x - dlt2.encode y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ z₁ z₂ : E, ‖dlt2.decode z₁ - dlt2.decode z₂‖ ≤ 1 * ‖z₁ - z₂‖) ∧
      (∀ x ∈ P_2 '' 𝒦, ‖dlt2.autoencoder x - x‖ ≤ 1) ∧
      (∀ x ∈ P_2 '' 𝒦, ∀ t₁ ∈ I, ∀ t₂ ∈ I, Φ_2 t₂ t₁ x ∈ P_2 '' 𝒦) ∧
      Continuous (fun p : E × ℝ × ℝ ↦ dlt2.latentMap p.1 p.2.1 p.2.2) ∧
      (∀ z₁ : E, ∀ t₁ ∈ I, ∀ t₂ ∈ I,
        ‖dlt2.latentMap z₁ t₁ t₂ - dlt2.exactLatentFlow Φ_2 z₁ t₁ t₂‖ ≤ 0) ∧
      (0 : E) ∈ 𝒦 ∧ (0 : ℝ) ∈ I ∧ (1 : ℝ) ∈ I ∧
      ‖(liftedLatentTwin P_2 R_2 dlt2).eval (0 : ℝ) (0 : E) (1 : ℝ) -
        Φ (1 : ℝ) (0 : ℝ) (0 : E)‖ = Real.exp 10 + 1 ∧
      1 * (1 / 4 : ℝ) + 1 * (1 + Real.exp ((1 : ℝ) * 1)) * 1 + 1 * 1 * (1 / 4 : ℝ) <
        ‖(liftedLatentTwin P_2 R_2 dlt2).eval (0 : ℝ) (0 : E) (1 : ℝ) -
          Φ (1 : ℝ) (0 : ℝ) (0 : E)‖ ∧
      1 * 0 + 1 * (1 + Real.exp ((1 : ℝ) * 1)) * 1 + 1 * 1 * 0 <
        ‖(liftedLatentTwin P_2 R_2 dlt2).eval (0 : ℝ) (0 : E) (1 : ℝ) -
          Φ (1 : ℝ) (0 : ℝ) (0 : E)‖ := by
  let ℒ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  have hcont : ∀ u : EuclideanSpace ℝ (Fin 2), ContinuousOn (fun t ↦ ℒ u t) (Set.Icc 0 1) :=
    fun _ ↦ continuousOn_const
  have hmeas : ∀ u : EuclideanSpace ℝ (Fin 2),
      AEStronglyMeasurable (fun t ↦ ℒ u t) (volume.restrict (Set.Icc 0 1)) :=
    fun _ ↦ aestronglyMeasurable_const
  have hlocLip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 1,
      LipschitzOnWith K (fun u ↦ ℒ u t) (Metric.closedBall 0 R) :=
    fun _ _ ↦ ⟨0, fun _ _ ↦ LipschitzWith.lipschitzOnWith
      (LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [ℒ])⟩
  have hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 1) ∧
      ∀ u : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Set.Icc 0 1, ‖ℒ u t‖ ≤ a t + b * ‖u‖ :=
    ⟨fun _ ↦ 0, 0, le_rfl, integrableOn_zero, fun _ _ _ ↦ by simp [ℒ]⟩
  let G_2 : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x _ ↦ WithLp.toLp 2 ![0, 10 * x.ofLp 1]
  have hcont2 : ∀ x : EuclideanSpace ℝ (Fin 2), ContinuousOn (fun t ↦ G_2 x t) (Set.Icc 0 1) :=
    fun _ ↦ continuousOn_const
  have hmeas2 : ∀ x : EuclideanSpace ℝ (Fin 2),
      AEStronglyMeasurable (fun t ↦ G_2 x t) (volume.restrict (Set.Icc 0 1)) :=
    fun _ ↦ aestronglyMeasurable_const
  have hG2_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, ‖G_2 x t‖ ≤ 10 * ‖x‖ := fun x t ↦ by
    have hsq : ‖G_2 x t‖ ^ 2 ≤ (10 * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), mul_pow,
        EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [G_2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0)]
    nlinarith [norm_nonneg (G_2 x t), norm_nonneg x]
  have hG2_lip : ∀ t : ℝ, LipschitzWith 10 (fun x : EuclideanSpace ℝ (Fin 2) ↦ G_2 x t) := fun t ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : G_2 x t - G_2 y t = G_2 (x - y) t := by ext i; fin_cases i <;> simp [G_2]; ring
      rw [hsub]; exact hG2_norm (x - y) t
  have hlocLip2 : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 1,
      LipschitzOnWith K (fun x ↦ G_2 x t) (Metric.closedBall 0 R) :=
    fun _ _ ↦ ⟨10, fun t _ ↦ (hG2_lip t).lipschitzOnWith⟩
  have hgrowth2 : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Set.Icc 0 1, ‖G_2 x t‖ ≤ a t + b * ‖x‖ :=
    ⟨fun _ ↦ 0, 10, by positivity, integrableOn_zero, fun x t _ ↦ by simpa using hG2_norm x t⟩
  let Φ := odeFlow ℒ zero_le_one hmeas hlocLip hgrowth
  let Φ_2 := odeFlow G_2 zero_le_one hmeas2 hlocLip2 hgrowth2
  have hΦ_eq : ∀ t₂ ∈ Set.Icc 0 1, ∀ t₁ ∈ Set.Icc 0 1, ∀ u : EuclideanSpace ℝ (Fin 2),
      Φ t₂ t₁ u = u :=
    fun t₂ ht₂ t₁ ht₁ u ↦ by
      have hγ_deriv : ∀ s ∈ Set.Icc 0 1,
          HasDerivWithinAt (fun _ : ℝ ↦ u) (ℒ u s) (Set.Icc 0 1) s :=
        fun s _ ↦ (hasDerivAt_const s u).hasDerivWithinAt
      simpa using (eq_odeFlow_of_hasDerivWithinAt ℒ zero_le_one hmeas hlocLip hgrowth hcont
        continuousOn_const hγ_deriv ht₁ ht₂).symm
  have hΦ2_eq : ∀ t₂ ∈ Set.Icc 0 1, ∀ t₁ ∈ Set.Icc 0 1, ∀ x : EuclideanSpace ℝ (Fin 2),
      Φ_2 t₂ t₁ x = WithLp.toLp 2 ![x.ofLp 0, Real.exp (10 * (t₂ - t₁)) * x.ofLp 1] :=
    fun t₂ ht₂ t₁ ht₁ x ↦ by
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun r ↦ WithLp.toLp 2 ![x.ofLp 0, Real.exp (10 * (r - t₁)) * x.ofLp 1]
      have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).continuousOn
      have hγ_deriv : ∀ s ∈ Set.Icc 0 1, HasDerivWithinAt γ (G_2 (γ s) s) (Set.Icc 0 1) s :=
        fun s _ ↦ by
          have hd0 : HasDerivAt (fun _ : ℝ ↦ x.ofLp 0) 0 s := hasDerivAt_const s _
          have hlin : HasDerivAt (fun r : ℝ ↦ 10 * (r - t₁)) 10 s := by
            simpa using ((hasDerivAt_id s).sub_const t₁).const_mul (10 : ℝ)
          have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (10 * (r - t₁)) * x.ofLp 1)
              (10 * Real.exp (10 * (s - t₁)) * x.ofLp 1) s := by
            convert (hlin.exp).mul_const (x.ofLp 1) using 1; ring
          have hcomb := (hd0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
            (hd1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
          have hγ_sum :
              ((fun _ : ℝ ↦ x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
                fun r : ℝ ↦ (Real.exp (10 * (r - t₁)) * x.ofLp 1) •
                  EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = γ := by
            funext r; ext i; fin_cases i <;> simp [γ]
          rw [hγ_sum] at hcomb
          convert hcomb.hasDerivWithinAt using 1
          ext i; fin_cases i <;> simp [G_2, γ]; ring
      have hγ_t1 : γ t₁ = x := by ext i; fin_cases i <;> simp [γ]
      have heq := (eq_odeFlow_of_hasDerivWithinAt G_2 zero_le_one hmeas2 hlocLip2 hgrowth2
        hcont2 hγ_cont hγ_deriv ht₁ ht₂).symm
      rwa [hγ_t1] at heq
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, 0]
  have hemb_cont : Continuous emb :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  let 𝒦 : Set (EuclideanSpace ℝ (Fin 2)) := emb '' Set.Icc (-1 : ℝ) 1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ 𝒦 :=
    ⟨0, ⟨by norm_num, by norm_num⟩, by ext i; fin_cases i <;> simp [emb]⟩
  have hΦ2_on_𝒦 : ∀ u ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 1, ∀ t₂ ∈ Set.Icc 0 1, Φ_2 t₂ t₁ u = u := by
    rintro _ ⟨s, _, rfl⟩ t₁ ht₁ t₂ ht₂
    rw [hΦ2_eq t₂ ht₂ t₁ ht₁]; ext i; fin_cases i <;> simp [emb]
  let shift : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hshift_norm : ‖shift‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [shift]
  let m2 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun z₁ t₁ t₂ ↦ WithLp.toLp 2 ![z₁.ofLp 0, Real.exp (10 * (t₂ - t₁)) * (z₁.ofLp 1 + 1)]
  let dlt2 : DynamicalLatentTwin (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
    { encode := id, decode := fun z ↦ z + shift, latentMap := m2 }
  have hm2_cont :
      Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ dlt2.latentMap p.1 p.2.1 p.2.2) := by
    have hm2_eq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ dlt2.latentMap p.1 p.2.1 p.2.2) =
        fun p ↦ (EuclideanSpace.proj (0 : Fin 2) p.1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (Real.exp (10 * (p.2.2 - p.2.1)) * (EuclideanSpace.proj (1 : Fin 2) p.1 + 1)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext p; ext i; fin_cases i <;> simp [dlt2, m2]
    rw [hm2_eq]; fun_prop
  have hm2_exact : ∀ z₁ : EuclideanSpace ℝ (Fin 2), ∀ t₁ ∈ Set.Icc 0 1, ∀ t₂ ∈ Set.Icc 0 1,
      dlt2.latentMap z₁ t₁ t₂ = dlt2.exactLatentFlow Φ_2 z₁ t₁ t₂ := fun z₁ t₁ ht₁ t₂ ht₂ ↦ by
    rw [DynamicalLatentTwin.exactLatentFlow_apply]
    change m2 z₁ t₁ t₂ = Φ_2 t₂ t₁ (z₁ + shift)
    rw [hΦ2_eq t₂ ht₂ t₁ ht₁]; ext i; fin_cases i <;> simp [m2, shift]
  have hd_lip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
      ‖dlt2.decode z₁ - dlt2.decode z₂‖ ≤ 1 * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    have heq : dlt2.decode z₁ - dlt2.decode z₂ = z₁ - z₂ := by ext i; fin_cases i <;> simp [dlt2]
    rw [heq, one_mul]
  have hAE : ∀ x ∈ id '' 𝒦, ‖dlt2.autoencoder x - x‖ ≤ 1 := fun x _ ↦ by
    have heq : dlt2.autoencoder x - x = shift := by
      ext i; fin_cases i <;> simp [DynamicalLatentTwin.autoencoder_apply, dlt2]
    rw [heq, hshift_norm]
  have heval :
      ‖(liftedLatentTwin id id dlt2).eval (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ) -
        Φ (1 : ℝ) (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))‖ = Real.exp 10 + 1 := by
    rw [hΦ_eq 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) 0]
    have hvec : (liftedLatentTwin id id dlt2).eval (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ) -
        (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, Real.exp 10 + 1] := by
      rw [liftedLatentTwin_eval, DynamicalLatentTwin.eval_apply, sub_zero]
      ext i; fin_cases i <;> simp [dlt2, m2, shift]
    rw [hvec, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hpos : 0 ≤ Real.exp 10 + 1 := by positivity
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.norm_of_nonneg hpos,
      zero_add]
    exact Real.sqrt_sq hpos
  have hexp10_gt : 1 * (1 / 4 : ℝ) + 1 * (1 + Real.exp ((1 : ℝ) * 1)) * 1 + 1 * 1 * (1 / 4 : ℝ) <
      Real.exp 10 + 1 := by
    have h10 : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp10 : Real.exp 10 = Real.exp 9 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hprod : 10 * Real.exp 1 ≤ Real.exp 10 := by
      rw [hexp10]; exact mul_le_mul_of_nonneg_right h10 (Real.exp_pos 1).le
    simp only [one_mul, mul_one]; linarith
  refine ⟨ℒ, G_2, hmeas, hlocLip, hgrowth, hmeas2, hlocLip2, hgrowth2, 𝒦, id, id, Φ, Φ_2, dlt2,
    rfl, rfl, isCompact_Icc.image hemb_cont, ⟨0, h0_mem⟩,
    fun u hu t₁ ht₁ t₂ ht₂ ↦ by rwa [hΦ_eq t₂ ht₂ t₁ ht₁ u],
    fun u _ v _ t₁ ht₁ t₂ ht₂ ↦ ?_,
    continuous_id, fun x y ↦ by simp, fun u _ ↦ by simp, fun u₁ hu₁ t₁ ht₁ t₂ ht₂ ↦ ?_,
    fun x y ↦ by simp [dlt2], hd_lip, hAE, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_, hm2_cont,
    fun z₁ t₁ ht₁ t₂ ht₂ ↦ by rw [hm2_exact z₁ t₁ ht₁ t₂ ht₂, sub_self, norm_zero],
    h0_mem, left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, heval, ?_, ?_⟩
  · rw [hΦ_eq t₂ ht₂ t₁ ht₁ u, hΦ_eq t₂ ht₂ t₁ ht₁ v]
    exact (one_mul ‖u - v‖).symm.le.trans
      (mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (norm_nonneg _))
  · simp only [id_eq]
    rw [hΦ2_on_𝒦 u₁ hu₁ t₁ ht₁ t₂ ht₂, hΦ_eq t₂ ht₂ t₁ ht₁ u₁, sub_self, norm_zero]; norm_num
  · rcases hx with ⟨u, hu, rfl⟩
    simp only [id_eq]; rw [hΦ2_on_𝒦 u hu t₁ ht₁ t₂ ht₂]; exact ⟨u, hu, rfl⟩
  · rw [heval]; exact hexp10_gt
  · rw [heval]; simp only [one_mul, mul_one, mul_zero, add_zero]; linarith

end Papers.arxiv_2509_20615
