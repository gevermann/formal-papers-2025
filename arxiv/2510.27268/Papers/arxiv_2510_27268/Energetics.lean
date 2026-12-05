module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27268.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energetics and Energy-Dissipation Principles for Gradient Flow Systems

This module formalizes the energetic relations, Lyapunov properties, and De Giorgi /
information-geometric energy-dissipation principles (EDP) of basic, unperturbed hypergraph, and
externally perturbed hypergraph gradient flow systems for `arXiv:2510.27268v2` under standard Lean
axioms:

- **Basic gradient flows (Section 2.1)**: instantaneous
  Young-Fenchel dissipation bounds, Lyapunov decay, and De Giorgi's EDP
  (`GradientFlowSystem.edp_inequality`, `GradientFlowSystem.edp_eq_iff`).
- **Unperturbed hypergraph flows (Section 2.2)**: edge-space dissipation bounds, Remark 2.1
  dissipation chain, and unperturbed hypergraph EDP (`HypergraphGradientFlowSystem.edp_inequality`,
  `HypergraphGradientFlowSystem.edp_eq_iff`).
- **Perturbed hypergraph flows and information-geometric EDP (Sections 2.3 and 3.1)**: external
  force dissipation bounds, exact continuity-equation balance characterization
  (`inner_totalForce_eq_iff`, `forall_energy_inner_totalForce_eq_iff_eq_neg_divH`,
  `exists_inner_totalForce_eq_of_ne_neg_divH`), perturbed EDP
  (`PerturbedHypergraphSystem.edp_inequality`, `PerturbedHypergraphSystem.edp_eq_iff`), and the
  information-geometric EDP (`PerturbedHypergraphSystem.mixedBregman_totalForce_along_continuity`,
  `PerturbedHypergraphSystem.info_geometric_edp`).

## Main declarations

- `Papers.«arxiv-2510.27268».GradientFlowSystem.edp_inequality`,
  `Papers.«arxiv-2510.27268».GradientFlowSystem.edp_eq_iff`
- `Papers.«arxiv-2510.27268».HypergraphGradientFlowSystem.edp_inequality`,
  `Papers.«arxiv-2510.27268».HypergraphGradientFlowSystem.edp_eq_iff`
- `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.inner_totalForce_eq_iff`,
  `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.exists_inner_totalForce_eq_of_ne_neg_divH`,
  `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.edp_inequality`,
  `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.edp_eq_iff`,
  `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.info_geometric_edp`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Sections 2.1--2.3 (Eqs. (2.13)--(2.17)) and Section 3.1
  (information-geometric EDP). See `README.md#formalization-notes` for the Section 2.3 Eq. (2.16)
  single-energy continuity-equation converse (`inner_totalForce_eq_iff`,
  `exists_inner_totalForce_eq_of_ne_neg_divH`, `forall_energy_inner_totalForce_eq_iff_eq_neg_divH`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 0. Internal Calculus and Integral Helpers -/

private theorem intervalIntegral_eq_zero_iff_of_continuousOn {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t) :
    (∫ t in (0 : ℝ)..T, f t) = 0 ↔ ∀ t ∈ Icc 0 T, f t = 0 := by
  refine ⟨fun hint t₀ ht₀ ↦ ?_, fun hzero ↦ ?_⟩
  · by_contra hne
    have hpos : 0 < f t₀ := lt_of_le_of_ne (hf_nonneg t₀ ht₀) (Ne.symm hne)
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hf_cont t₀ ht₀ (f t₀ / 2) (half_pos hpos)
    set a := max 0 (t₀ - δ / 2)
    set b := min T (t₀ + δ / 2)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hbT : b ≤ T := min_le_left _ _
    have hab : a < b := max_lt_iff.mpr
      ⟨lt_min hT (by linarith [ht₀.1]), lt_min (by linarith [ht₀.2]) (by linarith)⟩
    have hge : ∀ t ∈ Icc a b, f t₀ / 2 ≤ f t := fun t ht ↦ by
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (t₀ - δ / 2), ht.1],
          by linarith [min_le_right T (t₀ + δ / 2), ht.2]⟩
      have hft := hclose t ⟨le_trans ha0 ht.1, le_trans ht.2 hbT⟩ hdist
      rw [Real.dist_eq, abs_lt] at hft
      linarith [hft.1]
    have hi_0a : IntervalIntegrable f volume 0 a :=
      (hf_cont.mono (Icc_subset_Icc_right (le_trans hab.le hbT))).intervalIntegrable_of_Icc ha0
    have hi_ab : IntervalIntegrable f volume a b :=
      (hf_cont.mono (Icc_subset_Icc ha0 hbT)).intervalIntegrable_of_Icc hab.le
    have hi_bT : IntervalIntegrable f volume b T :=
      (hf_cont.mono (Icc_subset_Icc_left (le_trans ha0 hab.le))).intervalIntegrable_of_Icc hbT
    have hsplit : (∫ t in (0 : ℝ)..T, f t) =
        ((∫ t in (0 : ℝ)..a, f t) + ∫ t in a..b, f t) + ∫ t in b..T, f t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi_0a.trans hi_ab) hi_bT,
        ← intervalIntegral.integral_add_adjacent_intervals hi_0a hi_ab]
    have h0a_nn : 0 ≤ ∫ t in (0 : ℝ)..a, f t := intervalIntegral.integral_nonneg ha0 fun t ht ↦
      hf_nonneg t ⟨ht.1, le_trans ht.2 (le_trans hab.le hbT)⟩
    have hbT_nn : 0 ≤ ∫ t in b..T, f t := intervalIntegral.integral_nonneg hbT fun t ht ↦
      hf_nonneg t ⟨le_trans (le_trans ha0 hab.le) ht.1, ht.2⟩
    have hab_ge : (b - a) * (f t₀ / 2) ≤ ∫ t in a..b, f t := by
      have hconst : (∫ _ in a..b, f t₀ / 2) = (b - a) * (f t₀ / 2) := by
        simp [intervalIntegral.integral_const]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hi_ab hge
    have hab_pos : 0 < (b - a) * (f t₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
    linarith
  · rw [intervalIntegral.integral_congr (uIcc_of_le hT.le ▸ hzero : EqOn f (fun _ ↦ 0) (uIcc 0 T))]
    simp

private theorem continuous_clamp_stateSet {F : Type*} [TopologicalSpace F] {U : Set F}
    {x : ℝ → F} {T : ℝ} (hT : 0 ≤ T) (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ U) :
    ∃ γ : ℝ → U, Continuous γ ∧ ∀ t ∈ Icc 0 T, (γ t).1 = x t := by
  let c : ℝ → ℝ := fun t ↦ max 0 (min T t)
  have hc_mem : ∀ t, c t ∈ Icc 0 T := fun t ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hc_cont : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hxc : Continuous (fun t ↦ x (c t)) := continuousOn_univ.mp
    (hx_cont.comp hc_cont.continuousOn fun t _ ↦ hc_mem t)
  refine ⟨fun t ↦ ⟨x (c t), hx_mem (c t) (hc_mem t)⟩, Continuous.subtype_mk hxc _, fun t ht ↦ ?_⟩
  simp [c, min_eq_right ht.2, max_eq_right ht.1]

private theorem differentiableOn_and_continuousOn_gradient {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {U : Set F} (hU : IsOpen U) {E_fun : F → ℝ}
    (hE : ContDiffOn ℝ 1 E_fun U) :
    (∀ x ∈ U, DifferentiableAt ℝ E_fun x) ∧ ContinuousOn (gradient E_fun) U := by
  refine ⟨fun x hx ↦ (hE.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero, ?_⟩
  have hfd : ContinuousOn (fderiv ℝ E_fun) U :=
    (hE.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm
  have hgrad : gradient E_fun = fun x ↦ (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ E_fun x) := by
    ext x
    exact ((InnerProductSpace.toDual ℝ F).symm_apply_eq.mpr toDual_gradient.symm).symm
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ F).symm.continuous.comp_continuousOn hfd

private theorem hasDerivAt_comp_gradient {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {E_fun : F → ℝ} {x : ℝ → F} {v : F} {t : ℝ}
    (hE : DifferentiableAt ℝ E_fun (x t)) (hx : HasDerivAt x v t) :
    HasDerivAt (E_fun ∘ x) ⟪gradient E_fun (x t), v⟫_ℝ t := by
  have hc := hE.hasFDerivAt.comp_hasDerivAt t hx
  rwa [inner_gradient_left]

/-- Joint parametric continuity of `(y, j) ↦ legendreDual (Ψstar y) j` whenever `Ψstar` and
`(y, f) ↦ fluxMap (Ψstar y) f` are continuous on `Y × E`. -/
theorem IsDissipationPotential.continuous_legendreDual_uncurry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    {Ψstar : Y → E → ℝ} (hY : ∀ y : Y, IsDissipationPotential (Ψstar y))
    (hcontΨ : Continuous (Function.uncurry Ψstar))
    (hcontFlux : Continuous (fun p : Y × E ↦ fluxMap (Ψstar p.1) p.2)) :
    Continuous (fun p : Y × E ↦ legendreDual (Ψstar p.1) p.2) := by
  have hforce := IsDissipationPotential.continuous_forceMap_uncurry hY hcontΨ hcontFlux
  have heq : (fun p : Y × E ↦ legendreDual (Ψstar p.1) p.2) =
      fun p ↦ ⟪p.2, forceMap (Ψstar p.1) p.2⟫_ℝ -
        Function.uncurry Ψstar (p.1, forceMap (Ψstar p.1) p.2) :=
    funext fun p ↦ (hY p.1).legendreDual_eq_inner_sub p.2
  rw [heq]
  exact (continuous_snd.inner hforce).sub (hcontΨ.comp (continuous_fst.prodMk hforce))

/-! ### 1. Section 2.1: Basics of Gradient Flow Systems and Onsager Specialization -/

namespace GradientFlowSystem

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Instantaneous dissipation lower bound `⟪v, -∇E(x)⟫ ≤ σ(x, v)`. -/
theorem inner_thermoForce_le_dissipationRate (G : GradientFlowSystem E) {x : E}
    (hx : x ∈ G.stateSet) (v : E) :
    ⟪v, G.thermoForce x⟫_ℝ ≤ G.dissipationRate x v := by
  rw [G.dissipationRate_apply, G.primalPot_apply]
  exact (G.isDissipation x hx).young_fenchel v (G.thermoForce x)

/-- Equality `σ(x, v) = ⟪v, -∇E(x)⟫` holds iff `v` and `-∇E(x)` are Legendre dual. -/
theorem dissipationRate_eq_inner_thermoForce_iff (G : GradientFlowSystem E) {x : E}
    (hx : x ∈ G.stateSet) (v : E) :
    G.dissipationRate x v = ⟪v, G.thermoForce x⟫_ℝ ↔
      v = fluxMap (G.dualPot x) (G.thermoForce x) ∧
        G.thermoForce x = forceMap (G.dualPot x) v := by
  rw [G.dissipationRate_apply, G.primalPot_apply]
  exact (G.isDissipation x hx).young_fenchel_eq_iff v (G.thermoForce x)

/-- Equality `σ(x, v) = ⟪v, -∇E(x)⟫` characterized via `v = D_μ R*(x, -∇E(x))`. -/
theorem dissipationRate_eq_inner_thermoForce_iff_fluxMap (G : GradientFlowSystem E) {x : E}
    (hx : x ∈ G.stateSet) (v : E) :
    G.dissipationRate x v = ⟪v, G.thermoForce x⟫_ℝ ↔
      v = fluxMap (G.dualPot x) (G.thermoForce x) := by
  rw [G.dissipationRate_apply, G.primalPot_apply]
  exact (G.isDissipation x hx).young_fenchel_eq_iff_fluxMap v (G.thermoForce x)

/-- Global nonnegativity `0 ≤ σ(x, v)` of the dissipation rate on `stateSet`. -/
theorem dissipationRate_nonneg (G : GradientFlowSystem E) {x : E} (hx : x ∈ G.stateSet) (v : E) :
    0 ≤ G.dissipationRate x v := by
  rw [G.dissipationRate_apply, G.primalPot_apply]
  exact add_nonneg ((G.isDissipation x hx).legendreDual_nonneg v)
    ((G.isDissipation x hx).nonneg (G.thermoForce x))

/-- `σ(x, v) = 0` holds if and only if both `v = 0` and `-∇E(x) = 0`. -/
theorem dissipationRate_eq_zero_iff (G : GradientFlowSystem E) {x : E} (hx : x ∈ G.stateSet)
    (v : E) :
    G.dissipationRate x v = 0 ↔ v = 0 ∧ G.thermoForce x = 0 := by
  rw [G.dissipationRate_apply, G.primalPot_apply]
  have h1 := (G.isDissipation x hx).legendreDual_nonneg v
  have h2 := (G.isDissipation x hx).nonneg (G.thermoForce x)
  refine ⟨fun h0 ↦ ⟨((G.isDissipation x hx).legendreDual_eq_zero_iff v).mp (by linarith),
    ((G.isDissipation x hx).eq_zero_iff _).mp (by linarith)⟩, ?_⟩
  rintro ⟨rfl, hf0⟩
  rw [hf0, (G.isDissipation x hx).legendreDual_zero, (G.isDissipation x hx).map_zero, add_zero]

/-- Instantaneous energy derivative `(d/dt) E(x(t)) = -σ(x(t), x'(t))` along the gradient flow. -/
theorem hasDerivAt_energy_along_flow (G : GradientFlowSystem E) {x : ℝ → E} {t : ℝ}
    (hx_state : x t ∈ G.stateSet)
    (hode : HasDerivAt x (fluxMap (G.dualPot (x t)) (G.thermoForce (x t))) t)
    (hE : DifferentiableAt ℝ G.energy (x t)) :
    HasDerivAt (G.energy ∘ x) (-G.dissipationRate (x t) (deriv x t)) t := by
  have hderiv : deriv x t = fluxMap (G.dualPot (x t)) (G.thermoForce (x t)) := hode.deriv
  have hdiss := (G.dissipationRate_eq_inner_thermoForce_iff_fluxMap hx_state (deriv x t)).mpr hderiv
  have hc := hasDerivAt_comp_gradient hE hode
  rw [← hderiv] at hc
  have hinner : ⟪gradient G.energy (x t), deriv x t⟫_ℝ = -G.dissipationRate (x t) (deriv x t) := by
    rw [hdiss, G.thermoForce_apply, inner_neg_right, neg_neg, real_inner_comm]
  rwa [hinner] at hc

/-- Lyapunov decay `(d/dt) E(x(t)) ≤ 0` along any gradient flow trajectory. -/
theorem deriv_energy_along_flow_le_zero (G : GradientFlowSystem E) {x : ℝ → E} {t : ℝ}
    (hx_state : x t ∈ G.stateSet)
    (hode : HasDerivAt x (fluxMap (G.dualPot (x t)) (G.thermoForce (x t))) t)
    (hE : DifferentiableAt ℝ G.energy (x t)) :
    deriv (G.energy ∘ x) t ≤ 0 := by
  rw [(G.hasDerivAt_energy_along_flow hx_state hode hE).deriv]
  linarith [G.dissipationRate_nonneg hx_state (deriv x t)]

/-- Along a gradient flow trajectory, `(d/dt) E(x(t)) = 0` iff `x'(t) = 0` and `-∇E(x(t)) = 0`. -/
theorem deriv_energy_along_flow_eq_zero_iff (G : GradientFlowSystem E) {x : ℝ → E} {t : ℝ}
    (hx_state : x t ∈ G.stateSet)
    (hode : HasDerivAt x (fluxMap (G.dualPot (x t)) (G.thermoForce (x t))) t)
    (hE : DifferentiableAt ℝ G.energy (x t)) :
    deriv (G.energy ∘ x) t = 0 ↔ deriv x t = 0 ∧ G.thermoForce (x t) = 0 := by
  rw [(G.hasDerivAt_energy_along_flow hx_state hode hE).deriv, neg_eq_zero]
  exact G.dissipationRate_eq_zero_iff hx_state (deriv x t)

private theorem edp_gap_integral (G : GradientFlowSystem E) {x : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hx_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ x t)
    (hx_deriv : ContinuousOn (deriv x) (Icc 0 T))
    (hE : ContDiffOn ℝ 1 G.energy G.stateSet)
    (hcont_pot : Continuous (fun p : G.stateSet × E ↦ G.dualPot p.1.1 p.2))
    (hcont_flux : Continuous (fun p : G.stateSet × E ↦ fluxMap (G.dualPot p.1.1) p.2))
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ G.stateSet) :
    ContinuousOn (fun t ↦ G.dissipationRate (x t) (deriv x t) -
        ⟪deriv x t, G.thermoForce (x t)⟫_ℝ) (Icc 0 T) ∧
      G.energy (x T) + G.totalDissipation x T - G.energy (x 0) =
        ∫ t in (0 : ℝ)..T,
          (G.dissipationRate (x t) (deriv x t) - ⟪deriv x t, G.thermoForce (x t)⟫_ℝ) := by
  obtain ⟨hE_diff, hE_grad⟩ := differentiableOn_and_continuousOn_gradient G.isOpen_stateSet hE
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦
    (hx_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨γ, hγ_cont, hγ_eq⟩ := continuous_clamp_stateSet hT hx_cont hx_mem
  have hthermo_cont : ContinuousOn (fun t ↦ G.thermoForce (x t)) (Icc 0 T) :=
    ((hE_grad.comp hx_cont hx_mem).neg).congr fun t _ ↦ G.thermoForce_apply (x t)
  have hleg_cont := IsDissipationPotential.continuous_legendreDual_uncurry
    (Ψstar := fun y : G.stateSet ↦ G.dualPot y.1) (fun y ↦ G.isDissipation y.1 y.2)
    hcont_pot hcont_flux
  have hprimal_cont : ContinuousOn (fun t ↦ G.primalPot (x t) (deriv x t)) (Icc 0 T) :=
    (hleg_cont.comp_continuousOn (hγ_cont.continuousOn.prodMk hx_deriv)).congr fun t ht ↦ by
      dsimp only [Function.comp_def]
      rw [G.primalPot_apply, ← hγ_eq t ht]
  have hdual_cont : ContinuousOn (fun t ↦ G.dualPot (x t) (G.thermoForce (x t))) (Icc 0 T) :=
    (hcont_pot.comp_continuousOn (hγ_cont.continuousOn.prodMk hthermo_cont)).congr fun t ht ↦ by
      dsimp; rw [hγ_eq t ht]
  have hdiss_cont : ContinuousOn (fun t ↦ G.dissipationRate (x t) (deriv x t)) (Icc 0 T) :=
    (hprimal_cont.add hdual_cont).congr fun t _ ↦ G.dissipationRate_apply (x t) (deriv x t)
  have hinner_cont : ContinuousOn (fun t ↦ ⟪deriv x t, G.thermoForce (x t)⟫_ℝ) (Icc 0 T) :=
    hx_deriv.inner hthermo_cont
  refine ⟨hdiss_cont.sub hinner_cont, ?_⟩
  have hftc : (∫ t in (0 : ℝ)..T, -⟪deriv x t, G.thermoForce (x t)⟫_ℝ) =
      G.energy (x T) - G.energy (x 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G.energy ∘ x)
      (fun t ht ↦ ?_) (hinner_cont.neg.intervalIntegrable_of_Icc hT)
    rw [uIcc_of_le hT] at ht
    have hc := hasDerivAt_comp_gradient (hE_diff (x t) (hx_mem t ht)) (hx_diff t ht).hasDerivAt
    have heq : ⟪gradient G.energy (x t), deriv x t⟫_ℝ = -⟪deriv x t, G.thermoForce (x t)⟫_ℝ := by
      rw [G.thermoForce_apply, inner_neg_right, neg_neg, real_inner_comm]
    rwa [heq] at hc
  have hneg : -(∫ t in (0 : ℝ)..T, ⟪deriv x t, G.thermoForce (x t)⟫_ℝ) =
      G.energy (x T) - G.energy (x 0) := by rwa [intervalIntegral.integral_neg] at hftc
  have hsub : (∫ t in (0 : ℝ)..T,
      (G.dissipationRate (x t) (deriv x t) - ⟪deriv x t, G.thermoForce (x t)⟫_ℝ)) =
      (∫ t in (0 : ℝ)..T, G.dissipationRate (x t) (deriv x t)) -
        ∫ t in (0 : ℝ)..T, ⟪deriv x t, G.thermoForce (x t)⟫_ℝ :=
    intervalIntegral.integral_sub (hdiss_cont.intervalIntegrable_of_Icc hT)
      (hinner_cont.intervalIntegrable_of_Icc hT)
  linarith [G.totalDissipation_def x T, hsub, hneg]

/-- **De Giorgi's Energy-Dissipation Principle (inequality)**: `E(x(0)) ≤ E(x(T)) + Σ[x(·)]`. -/
theorem edp_inequality (G : GradientFlowSystem E) {x : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hx_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ x t)
    (hx_deriv : ContinuousOn (deriv x) (Icc 0 T))
    (hE : ContDiffOn ℝ 1 G.energy G.stateSet)
    (hcont_pot : Continuous (fun p : G.stateSet × E ↦ G.dualPot p.1.1 p.2))
    (hcont_flux : Continuous (fun p : G.stateSet × E ↦ fluxMap (G.dualPot p.1.1) p.2))
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ G.stateSet) :
    G.energy (x 0) ≤ G.energy (x T) + G.totalDissipation x T := by
  obtain ⟨_, hgap⟩ := G.edp_gap_integral hT hx_diff hx_deriv hE hcont_pot hcont_flux hx_mem
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T,
      (G.dissipationRate (x t) (deriv x t) - ⟪deriv x t, G.thermoForce (x t)⟫_ℝ) :=
    intervalIntegral.integral_nonneg hT fun t ht ↦
      sub_nonneg.mpr (G.inner_thermoForce_le_dissipationRate (hx_mem t ht) (deriv x t))
  linarith

/-- **De Giorgi's Energy-Dissipation Principle (characterization)**: for `0 < T`, equality
`E(x(T)) + Σ[x(·)] = E(x(0))` holds iff `x'(t) = D_μ R*(x(t), -∇E(x(t)))` for all `t ∈ [0, T]`. -/
theorem edp_eq_iff (G : GradientFlowSystem E) {x : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hx_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ x t)
    (hx_deriv : ContinuousOn (deriv x) (Icc 0 T))
    (hE : ContDiffOn ℝ 1 G.energy G.stateSet)
    (hcont_pot : Continuous (fun p : G.stateSet × E ↦ G.dualPot p.1.1 p.2))
    (hcont_flux : Continuous (fun p : G.stateSet × E ↦ fluxMap (G.dualPot p.1.1) p.2))
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ G.stateSet) :
    G.energy (x T) + G.totalDissipation x T = G.energy (x 0) ↔
      ∀ t ∈ Icc 0 T, deriv x t = fluxMap (G.dualPot (x t)) (G.thermoForce (x t)) := by
  obtain ⟨hcont_gap, hgap⟩ :=
    G.edp_gap_integral hT.le hx_diff hx_deriv hE hcont_pot hcont_flux hx_mem
  have hzero_iff := intervalIntegral_eq_zero_iff_of_continuousOn hT hcont_gap fun t ht ↦
    sub_nonneg.mpr (G.inner_thermoForce_le_dissipationRate (hx_mem t ht) (deriv x t))
  have hlhs : G.energy (x T) + G.totalDissipation x T = G.energy (x 0) ↔
      (∫ t in (0 : ℝ)..T,
        (G.dissipationRate (x t) (deriv x t) - ⟪deriv x t, G.thermoForce (x t)⟫_ℝ)) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlhs, hzero_iff]
  exact forall₂_congr fun t ht ↦ sub_eq_zero.trans
    (G.dissipationRate_eq_inner_thermoForce_iff_fluxMap (hx_mem t ht) (deriv x t))

end FiniteDim

end GradientFlowSystem

/-! ### 2. Section 2.2: Gradient Flow Systems on Hypergraphs -/

namespace HypergraphGradientFlowSystem

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Fiberwise Young-Fenchel inequality `⟪j, f⟫ ≤ Ψ(x, j) + Ψ*(x, f)`. -/
theorem inner_le_primalPot_add_dualPot (S : HypergraphGradientFlowSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ S.stateSet) (j f : EuclideanSpace ℝ E) :
    ⟪j, f⟫_ℝ ≤ S.primalPot x j + S.dualPot x f := by
  rw [S.primalPot_apply]
  exact (S.isDissipation x hx).young_fenchel j f

/-- Unperturbed hypergraph dissipation lower bound `⟪j, grad_H[-∇E(x)]⟫ ≤ σ(x, j)`. -/
theorem inner_drivingForce_le_dissipationRate (S : HypergraphGradientFlowSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ S.stateSet) (j : EuclideanSpace ℝ E) :
    ⟪j, S.drivingForce x⟫_ℝ ≤ S.dissipationRate x j := by
  rw [S.dissipationRate_apply]
  exact S.inner_le_primalPot_add_dualPot hx j (S.drivingForce x)

/-- `σ(x, j) = ⟪j, grad_H[-∇E(x)]⟫` holds iff `j = S.unperturbedFlux x`. -/
theorem dissipationRate_eq_inner_drivingForce_iff (S : HypergraphGradientFlowSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ S.stateSet) (j : EuclideanSpace ℝ E) :
    S.dissipationRate x j = ⟪j, S.drivingForce x⟫_ℝ ↔ j = S.unperturbedFlux x := by
  rw [S.dissipationRate_apply, S.primalPot_apply, S.unperturbedFlux_apply]
  exact (S.isDissipation x hx).young_fenchel_eq_iff_fluxMap j (S.drivingForce x)

/-- Nonnegativity `0 ≤ σ(x, j)` of the unperturbed hypergraph dissipation rate. -/
theorem dissipationRate_nonneg (S : HypergraphGradientFlowSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ S.stateSet) (j : EuclideanSpace ℝ E) :
    0 ≤ S.dissipationRate x j := by
  rw [S.dissipationRate_apply, S.primalPot_apply]
  exact add_nonneg ((S.isDissipation x hx).legendreDual_nonneg j)
    ((S.isDissipation x hx).nonneg (S.drivingForce x))

/-- Discrete integration-by-parts identity `⟪j, grad_H[-∇E(x)]⟫ = ⟪-div_H j, -∇E(x)⟫`. -/
theorem inner_drivingForce_eq_inner_neg_divH (S : HypergraphGradientFlowSystem V E)
    (x : EuclideanSpace ℝ V) (j : EuclideanSpace ℝ E) :
    ⟪j, S.drivingForce x⟫_ℝ = ⟪-S.hypergraph.divH j, -gradient S.energy x⟫_ℝ := by
  rw [S.drivingForce_apply, S.hypergraph.inner_gradH_right]

/-- Unperturbed hypergraph dissipation chain along solutions of the continuity and constitutive
equations. -/
theorem hasDerivAt_energy_along_flow (S : HypergraphGradientFlowSystem V E)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E} {t : ℝ}
    (hx_state : x t ∈ S.stateSet)
    (hcont_eq : HasDerivAt x (-S.hypergraph.divH (j t)) t)
    (hflux_eq : j t = S.unperturbedFlux (x t))
    (hE : DifferentiableAt ℝ S.energy (x t)) :
    S.dissipationRate (x t) (j t) = ⟪j t, S.drivingForce (x t)⟫_ℝ ∧
      ⟪j t, S.drivingForce (x t)⟫_ℝ = ⟪-S.hypergraph.divH (j t), -gradient S.energy (x t)⟫_ℝ ∧
      HasDerivAt (S.energy ∘ x) (-S.dissipationRate (x t) (j t)) t ∧
      deriv (S.energy ∘ x) t ≤ 0 := by
  have hdiss := (S.dissipationRate_eq_inner_drivingForce_iff hx_state (j t)).mpr hflux_eq
  have hibp := S.inner_drivingForce_eq_inner_neg_divH (x t) (j t)
  have hc := hasDerivAt_comp_gradient hE hcont_eq
  have hinner : ⟪gradient S.energy (x t), -S.hypergraph.divH (j t)⟫_ℝ =
      -S.dissipationRate (x t) (j t) := by
    rw [hdiss, hibp, inner_neg_left, inner_neg_right, inner_neg_right, neg_neg, real_inner_comm]
  rw [hinner] at hc
  refine ⟨hdiss, hibp, hc, ?_⟩
  rw [hc.deriv]
  linarith [S.dissipationRate_nonneg hx_state (j t)]

end HypergraphGradientFlowSystem

/-! ### 3. Section 2.3: Perturbed Gradient Flow Systems on Hypergraphs -/

namespace PerturbedHypergraphSystem

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Perturbed dissipation lower bound `⟪j, grad_H[-∇E(x)] + f^{ext}_x⟫ ≤ σ(x, j)`. -/
theorem inner_totalForce_le_dissipationRate (P : PerturbedHypergraphSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet) (j : EuclideanSpace ℝ E) :
    ⟪j, P.totalForce x⟫_ℝ ≤ P.dissipationRate x j := by
  rw [P.dissipationRate_apply, P.primalPot_apply]
  exact (P.isDissipation x hx).young_fenchel j (P.totalForce x)

/-- `σ(x, j) = ⟪j, grad_H[-∇E(x)] + f^{ext}_x⟫` holds iff `j = P.constitutiveFlux x`. -/
theorem dissipationRate_eq_inner_totalForce_iff (P : PerturbedHypergraphSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet) (j : EuclideanSpace ℝ E) :
    P.dissipationRate x j = ⟪j, P.totalForce x⟫_ℝ ↔ j = P.constitutiveFlux x := by
  rw [P.dissipationRate_apply, P.primalPot_apply, P.constitutiveFlux_apply]
  exact (P.isDissipation x hx).young_fenchel_eq_iff_fluxMap j (P.totalForce x)

/-- Nonnegativity `0 ≤ σ(x, j)` of the perturbed hypergraph dissipation rate. -/
theorem dissipationRate_nonneg (P : PerturbedHypergraphSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet) (j : EuclideanSpace ℝ E) :
    0 ≤ P.dissipationRate x j := by
  rw [P.dissipationRate_apply, P.primalPot_apply]
  exact add_nonneg ((P.isDissipation x hx).legendreDual_nonneg j)
    ((P.isDissipation x hx).nonneg (P.totalForce x))

/-- Exact necessary and sufficient condition for the instantaneous energetic balance
`⟪j, grad_H[-∇E(x)] + f^{ext}_x⟫ = -⟪v, ∇E(x)⟫ + σ^{ext}(x, j)` for a single fixed system `P`:
orthogonality `⟪v + div_H j, ∇E(x)⟫ = 0`. -/
theorem inner_totalForce_eq_iff (P : PerturbedHypergraphSystem V E)
    (x v : EuclideanSpace ℝ V) (j : EuclideanSpace ℝ E) :
    ⟪j, P.totalForce x⟫_ℝ = -⟪v, gradient P.energy x⟫_ℝ + P.extDissipationRate x j ↔
      ⟪v + P.hypergraph.divH j, gradient P.energy x⟫_ℝ = 0 := by
  rw [P.totalForce_apply, P.drivingForce_apply, P.extDissipationRate_apply, inner_add_right,
    P.hypergraph.inner_gradH_right, inner_neg_left, inner_neg_right, neg_neg, inner_add_left]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Whenever `v = -div_H j`, `⟪j, grad_H[-∇E(x)] + f^{ext}_x⟫ = -⟪v, ∇E(x)⟫ + σ^{ext}(x, j)`. -/
theorem inner_totalForce_eq_of_eq_neg_divH (P : PerturbedHypergraphSystem V E)
    (x : EuclideanSpace ℝ V) (j : EuclideanSpace ℝ E) :
    ⟪j, P.totalForce x⟫_ℝ =
      -⟪-P.hypergraph.divH j, gradient P.energy x⟫_ℝ + P.extDissipationRate x j :=
  (P.inner_totalForce_eq_iff x (-P.hypergraph.divH j) j).mpr (by simp)

/-- Universal characterization across all smooth driving functionals: the energetic balance holds
for every smooth `E` if and only if the continuity equation `v = -div_H j` holds. -/
theorem forall_energy_inner_totalForce_eq_iff_eq_neg_divH (H : OrientedHypergraph V E)
    (x v : EuclideanSpace ℝ V) (j f_ext : EuclideanSpace ℝ E) :
    (∀ E_fun : EuclideanSpace ℝ V → ℝ, ContDiff ℝ ∞ E_fun →
      ⟪j, H.gradH (-gradient E_fun x) + f_ext⟫_ℝ =
        -⟪v, gradient E_fun x⟫_ℝ + ⟪j, f_ext⟫_ℝ) ↔
      v = -H.divH j := by
  refine ⟨fun hall ↦ ?_, ?_⟩
  · set w := v + H.divH j
    have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ V ↦ ⟪w, y⟫_ℝ) w x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (innerSL ℝ w).hasFDerivAt
    have hspec := hall (fun y ↦ ⟪w, y⟫_ℝ) (innerSL ℝ w).contDiff
    rw [hgrad.gradient, inner_add_right, H.inner_gradH_right, inner_neg_left, inner_neg_right,
      neg_neg] at hspec
    have hw0 : ⟪w, w⟫_ℝ = 0 := by
      have : ⟪v, w⟫_ℝ + ⟪H.divH j, w⟫_ℝ = 0 := by linarith
      rwa [← inner_add_left] at this
    exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp hw0)
  · rintro rfl E_fun _
    rw [inner_add_right, H.inner_gradH_right, inner_neg_right]

/-- Genuine-carrier counterexample at a non-critical state (`∇E(x) ≠ 0`): for a single fixed
driving functional `E`, the scalar energetic balance can hold even when `v ≠ -div_H j`. -/
theorem exists_inner_totalForce_eq_of_ne_neg_divH :
    ∃ (P : PerturbedHypergraphSystem (Fin 2) (Fin 1)) (x v : EuclideanSpace ℝ (Fin 2))
      (j : EuclideanSpace ℝ (Fin 1)),
      x ∈ P.stateSet ∧ gradient P.energy x ≠ 0 ∧ v ≠ -P.hypergraph.divH j ∧
        ⟪j, P.totalForce x⟫_ℝ = -⟪v, gradient P.energy x⟫_ℝ + P.extDissipationRate x j := by
  have hquad_diss : IsDissipationPotential
      (onsagerPotential (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) :=
    isDissipationPotential_onsagerPotential (fun _ _ ↦ rfl) fun μ hμ ↦
      (inner_self_ne_zero.mpr hμ).lt_of_le' real_inner_self_nonneg
  let P : PerturbedHypergraphSystem (Fin 2) (Fin 1) :=
    { stateSet := Set.univ
      isOpen_stateSet := isOpen_univ
      hypergraph := { head := fun _ i ↦ if i = 0 then 1 else 0, tail := fun _ _ ↦ 0 }
      dualPot := fun _ ↦ onsagerPotential (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
      isDissipation := fun _ _ ↦ hquad_diss
      continuous_dualPot := hquad_diss.continuous.comp continuous_snd
      continuous_fluxMap := continuous_snd.congr fun p ↦
        (fluxMap_onsagerPotential (M := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
          (fun _ _ ↦ rfl) p.2).symm
      energy := onsagerPotential (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      extForce := fun _ ↦ 0 }
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let j : EuclideanSpace ℝ (Fin 1) := 0
  have hgx : gradient P.energy x = x :=
    (hasGradientAt_onsagerPotential (M := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun _ _ ↦ rfl) x).gradient
  refine ⟨P, x, v, j, mem_univ x, ?_, ?_, ?_⟩
  · rw [hgx]
    intro hx0
    have h0 := congr_fun (congr_arg WithLp.ofLp hx0) 0
    norm_num [x] at h0
  · simp only [j, map_zero, neg_zero]
    intro hv0
    have h1 := congr_fun (congr_arg WithLp.ofLp hv0) 1
    norm_num [v] at h1
  · rw [P.inner_totalForce_eq_iff, hgx]
    simp [j, v, x, PiLp.inner_apply, Fin.sum_univ_two]

private theorem perturbed_edp_gap_integral (P : PerturbedHypergraphSystem V E)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E} {T : ℝ} (hT : 0 ≤ T)
    (hx_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ x t)
    (hj : ContinuousOn j (Icc 0 T))
    (hE : ContDiffOn ℝ 1 P.energy P.stateSet)
    (hext : ContinuousOn P.extForce P.stateSet)
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ P.stateSet)
    (hcont_eq : ∀ t ∈ Icc 0 T, deriv x t = -P.hypergraph.divH (j t)) :
    ContinuousOn (fun t ↦ mixedBregman (P.dualPot (x t)) (j t) (P.totalForce (x t))) (Icc 0 T) ∧
      P.energy (x T) + P.totalDissipation x j T =
        P.energy (x 0) + P.extTotalDissipation x j T +
          ∫ t in (0 : ℝ)..T, mixedBregman (P.dualPot (x t)) (j t) (P.totalForce (x t)) := by
  obtain ⟨hE_diff, hE_grad⟩ := differentiableOn_and_continuousOn_gradient P.isOpen_stateSet hE
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦
    (hx_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨γ, hγ_cont, hγ_eq⟩ := continuous_clamp_stateSet hT hx_cont hx_mem
  have hgrad_cont : ContinuousOn (fun t ↦ gradient P.energy (x t)) (Icc 0 T) :=
    hE_grad.comp hx_cont hx_mem
  have hdriv_cont : ContinuousOn (fun t ↦ P.drivingForce (x t)) (Icc 0 T) :=
    (P.hypergraph.gradH.continuous_of_finiteDimensional.comp_continuousOn hgrad_cont.neg).congr
      fun t _ ↦ P.drivingForce_apply (x t)
  have hext_cont : ContinuousOn (fun t ↦ P.extForce (x t)) (Icc 0 T) := hext.comp hx_cont hx_mem
  have htot_cont : ContinuousOn (fun t ↦ P.totalForce (x t)) (Icc 0 T) :=
    (hdriv_cont.add hext_cont).congr fun t _ ↦ P.totalForce_apply (x t)
  have hleg_cont := IsDissipationPotential.continuous_legendreDual_uncurry
    (Ψstar := fun y : P.stateSet ↦ P.dualPot y.1) (fun y ↦ P.isDissipation y.1 y.2)
    P.continuous_dualPot P.continuous_fluxMap
  have hprimal_cont : ContinuousOn (fun t ↦ P.primalPot (x t) (j t)) (Icc 0 T) :=
    (hleg_cont.comp_continuousOn (hγ_cont.continuousOn.prodMk hj)).congr fun t ht ↦ by
      dsimp only [Function.comp_def]
      rw [P.primalPot_apply, ← hγ_eq t ht]
  have hdual_cont : ContinuousOn (fun t ↦ P.dualPot (x t) (P.totalForce (x t))) (Icc 0 T) :=
    (P.continuous_dualPot.comp_continuousOn (hγ_cont.continuousOn.prodMk htot_cont)).congr
      fun t ht ↦ by dsimp; rw [hγ_eq t ht]
  have hdiss_cont : ContinuousOn (fun t ↦ P.dissipationRate (x t) (j t)) (Icc 0 T) :=
    (hprimal_cont.add hdual_cont).congr fun t _ ↦ P.dissipationRate_apply (x t) (j t)
  have hext_rate_cont : ContinuousOn (fun t ↦ P.extDissipationRate (x t) (j t)) (Icc 0 T) :=
    (hj.inner hext_cont).congr fun t _ ↦ P.extDissipationRate_apply (x t) (j t)
  have hmb_eq : ∀ t, mixedBregman (P.dualPot (x t)) (j t) (P.totalForce (x t)) =
      P.dissipationRate (x t) (j t) - ⟪j t, P.totalForce (x t)⟫_ℝ := fun t ↦ by simp
  have hmb_cont : ContinuousOn
      (fun t ↦ mixedBregman (P.dualPot (x t)) (j t) (P.totalForce (x t))) (Icc 0 T) :=
    (hdiss_cont.sub (hj.inner htot_cont)).congr fun t _ ↦ hmb_eq t
  refine ⟨hmb_cont, ?_⟩
  have hed_cont : ContinuousOn (fun t ↦ ⟪gradient P.energy (x t), -P.hypergraph.divH (j t)⟫_ℝ)
      (Icc 0 T) :=
    hgrad_cont.inner (P.hypergraph.divH.continuous_of_finiteDimensional.comp_continuousOn hj).neg
  have hftc : (∫ t in (0 : ℝ)..T, ⟪gradient P.energy (x t), -P.hypergraph.divH (j t)⟫_ℝ) =
      P.energy (x T) - P.energy (x 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P.energy ∘ x)
      (fun t ht ↦ ?_) (hed_cont.intervalIntegrable_of_Icc hT)
    rw [uIcc_of_le hT] at ht
    exact hasDerivAt_comp_gradient (hE_diff (x t) (hx_mem t ht))
      (hcont_eq t ht ▸ (hx_diff t ht).hasDerivAt)
  have hpt : EqOn (fun t ↦ P.dissipationRate (x t) (j t) +
        ⟪gradient P.energy (x t), -P.hypergraph.divH (j t)⟫_ℝ)
      (fun t ↦ P.extDissipationRate (x t) (j t) +
        mixedBregman (P.dualPot (x t)) (j t) (P.totalForce (x t))) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    intro t _
    have hbal := P.inner_totalForce_eq_of_eq_neg_divH (x t) (j t)
    rw [real_inner_comm (gradient P.energy (x t)) (-P.hypergraph.divH (j t))] at hbal
    dsimp
    linarith [hmb_eq t]
  have hint_eq := intervalIntegral.integral_congr (μ := volume) hpt
  rw [intervalIntegral.integral_add (hdiss_cont.intervalIntegrable_of_Icc hT)
      (hed_cont.intervalIntegrable_of_Icc hT),
    intervalIntegral.integral_add (hext_rate_cont.intervalIntegrable_of_Icc hT)
      (hmb_cont.intervalIntegrable_of_Icc hT),
    hftc, ← P.totalDissipation_def, ← P.extTotalDissipation_def] at hint_eq
  linarith

/-- **Perturbed Energy-Dissipation Principle (inequality)**: along any continuity-equation curve,
`E(x(0)) + Σ^{ext}[(x, j)(·)] ≤ E(x(T)) + Σ[(x, j)(·)]`. -/
theorem edp_inequality (P : PerturbedHypergraphSystem V E)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E} {T : ℝ} (hT : 0 ≤ T)
    (hx_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ x t)
    (hj : ContinuousOn j (Icc 0 T))
    (hE : ContDiffOn ℝ 1 P.energy P.stateSet)
    (hext : ContinuousOn P.extForce P.stateSet)
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ P.stateSet)
    (hcont_eq : ∀ t ∈ Icc 0 T, deriv x t = -P.hypergraph.divH (j t)) :
    P.energy (x 0) + P.extTotalDissipation x j T ≤
      P.energy (x T) + P.totalDissipation x j T := by
  obtain ⟨_, hgap⟩ := P.perturbed_edp_gap_integral hT hx_diff hj hE hext hx_mem hcont_eq
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T,
      mixedBregman (P.dualPot (x t)) (j t) (P.totalForce (x t)) :=
    intervalIntegral.integral_nonneg hT fun t ht ↦ by
      rw [mixedBregman_apply]
      linarith [(P.isDissipation (x t) (hx_mem t ht)).young_fenchel (j t) (P.totalForce (x t))]
  linarith

/-- **Perturbed Energy-Dissipation Principle (characterization)**: for `0 < T`, equality holds iff
`j(t) = P.constitutiveFlux (x(t))` for all `t ∈ [0, T]`. -/
theorem edp_eq_iff (P : PerturbedHypergraphSystem V E)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E} {T : ℝ} (hT : 0 < T)
    (hx_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ x t)
    (hj : ContinuousOn j (Icc 0 T))
    (hE : ContDiffOn ℝ 1 P.energy P.stateSet)
    (hext : ContinuousOn P.extForce P.stateSet)
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ P.stateSet)
    (hcont_eq : ∀ t ∈ Icc 0 T, deriv x t = -P.hypergraph.divH (j t)) :
    P.energy (x T) + P.totalDissipation x j T =
        P.energy (x 0) + P.extTotalDissipation x j T ↔
      ∀ t ∈ Icc 0 T, j t = P.constitutiveFlux (x t) := by
  obtain ⟨hmb_cont, hgap⟩ :=
    P.perturbed_edp_gap_integral hT.le hx_diff hj hE hext hx_mem hcont_eq
  have hzero_iff := intervalIntegral_eq_zero_iff_of_continuousOn hT hmb_cont fun t ht ↦ by
    rw [mixedBregman_apply]
    linarith [(P.isDissipation (x t) (hx_mem t ht)).young_fenchel (j t) (P.totalForce (x t))]
  have hlhs : P.energy (x T) + P.totalDissipation x j T =
      P.energy (x 0) + P.extTotalDissipation x j T ↔
      (∫ t in (0 : ℝ)..T, mixedBregman (P.dualPot (x t)) (j t) (P.totalForce (x t))) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlhs, hzero_iff]
  refine forall₂_congr fun t ht ↦ ?_
  rw [mixedBregman_apply, sub_eq_zero, P.constitutiveFlux_apply]
  exact (P.isDissipation (x t) (hx_mem t ht)).young_fenchel_eq_iff_fluxMap
    (j t) (P.totalForce (x t))

end PerturbedHypergraphSystem

namespace HypergraphGradientFlowSystem

variable {V E : Type*} [Fintype V] [Fintype E]

/-- **Unperturbed Hypergraph Energy-Dissipation Principle (inequality)**. -/
theorem edp_inequality (S : HypergraphGradientFlowSystem V E)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E} {T : ℝ} (hT : 0 ≤ T)
    (hx_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ x t)
    (hj : ContinuousOn j (Icc 0 T))
    (hE : ContDiffOn ℝ 1 S.energy S.stateSet)
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ S.stateSet)
    (hcont_eq : ∀ t ∈ Icc 0 T, deriv x t = -S.hypergraph.divH (j t)) :
    S.energy (x 0) ≤ S.energy (x T) + S.totalDissipation x j T := by
  let P : PerturbedHypergraphSystem V E := { S with extForce := fun _ ↦ 0 }
  have hle := P.edp_inequality hT hx_diff hj hE continuousOn_const hx_mem hcont_eq
  have hext0 : P.extTotalDissipation x j T = 0 := by simp [P.extTotalDissipation_def, P]
  have htot : P.totalDissipation x j T = S.totalDissipation x j T := by
    simp [P.totalDissipation_def, S.totalDissipation_def, P]
  linarith

/-- **Unperturbed Hypergraph Energy-Dissipation Principle (characterization)**: for `0 < T`,
`E(x(T)) + Σ[(x, j)(·)] = E(x(0))` iff `j(t) = S.unperturbedFlux (x(t))` for all `t ∈ [0, T]`. -/
theorem edp_eq_iff (S : HypergraphGradientFlowSystem V E)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E} {T : ℝ} (hT : 0 < T)
    (hx_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ x t)
    (hj : ContinuousOn j (Icc 0 T))
    (hE : ContDiffOn ℝ 1 S.energy S.stateSet)
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ S.stateSet)
    (hcont_eq : ∀ t ∈ Icc 0 T, deriv x t = -S.hypergraph.divH (j t)) :
    S.energy (x T) + S.totalDissipation x j T = S.energy (x 0) ↔
      ∀ t ∈ Icc 0 T, j t = S.unperturbedFlux (x t) := by
  let P : PerturbedHypergraphSystem V E := { S with extForce := fun _ ↦ 0 }
  have heq := P.edp_eq_iff hT hx_diff hj hE continuousOn_const hx_mem hcont_eq
  have hext0 : P.extTotalDissipation x j T = 0 := by simp [P.extTotalDissipation_def, P]
  have htot : P.totalDissipation x j T = S.totalDissipation x j T := by
    simp [P.totalDissipation_def, S.totalDissipation_def, P]
  have hflux : ∀ t, P.constitutiveFlux (x t) = S.unperturbedFlux (x t) := fun _ ↦ by simp [P]
  rw [htot, hext0, add_zero] at heq
  simpa only [hflux] using heq

end HypergraphGradientFlowSystem

namespace PerturbedHypergraphSystem

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Instantaneous energetic Bregman identity along a continuity-equation trajectory:
`D_x[j ‖ grad_H[-∇E(x)] + f^{ext}_x] = σ(x, j) + (E ∘ x)'(t) - σ^{ext}(x, j)`. -/
theorem mixedBregman_totalForce_along_continuity (P : PerturbedHypergraphSystem V E)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E} {t : ℝ}
    (hx_deriv : HasDerivAt x (-P.hypergraph.divH (j t)) t)
    (hE : DifferentiableAt ℝ P.energy (x t)) :
    mixedBregman (P.dualPot (x t)) (j t) (P.totalForce (x t)) =
      P.dissipationRate (x t) (j t) + deriv (P.energy ∘ x) t -
        P.extDissipationRate (x t) (j t) := by
  have hc := (hasDerivAt_comp_gradient hE hx_deriv).deriv
  have hbal := P.inner_totalForce_eq_of_eq_neg_divH (x t) (j t)
  rw [real_inner_comm (gradient P.energy (x t)) (-P.hypergraph.divH (j t))] at hbal
  rw [mixedBregman_apply, P.dissipationRate_apply, P.primalPot_apply, hc]
  linarith

/-- **Information-Geometric Energy-Dissipation Principle**: along any continuity-equation curve,
the integrated Young-Fenchel gap equals the time integral of `mixedBregman`. -/
theorem info_geometric_edp (P : PerturbedHypergraphSystem V E)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E} {T : ℝ} (hT : 0 ≤ T)
    (hx_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ x t)
    (hj : ContinuousOn j (Icc 0 T))
    (hE : ContDiffOn ℝ 1 P.energy P.stateSet)
    (hext : ContinuousOn P.extForce P.stateSet)
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ P.stateSet)
    (hcont_eq : ∀ t ∈ Icc 0 T, deriv x t = -P.hypergraph.divH (j t)) :
    P.energy (x T) + P.totalDissipation x j T =
      P.energy (x 0) + P.extTotalDissipation x j T +
        ∫ t in (0 : ℝ)..T, mixedBregman (P.dualPot (x t)) (j t) (P.totalForce (x t)) :=
  (P.perturbed_edp_gap_integral hT hx_diff hj hE hext hx_mem hcont_eq).2

end PerturbedHypergraphSystem

end Papers.arxiv_2510_27268
