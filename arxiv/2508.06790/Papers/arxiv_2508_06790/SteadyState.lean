module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Wen-long Jin, Ravi
   Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen, "Risk Aware Reservoir Control for Safer
   Urban Traffic Networks", arXiv:2508.06790, https://arxiv.org/abs/2508.06790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.HawkesCluster.Moments
public import Papers.arxiv_2508_06790.BathtubNetwork
public import Papers.arxiv_2508_06790.HawkesSafety

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Steady-State Risk-Aware Gating, Marginal Balance, and Sensitivity Analysis

Formalizes the steady-state analysis of the two-reservoir bathtub and Hawkes safety model
(*Risk Aware Reservoir Control for Safer Urban Traffic Networks*, `arXiv:2508.06790`).

## Main declarations
- **Mass balance & gates**: `IsSteadyStateEquilibrium`, `steadyNetFlowOffset`, `steadyGateAB`,
  `steadyGateBA`, `steadyGateAB_mul_steadyGateBA`,
  `isAdmissible_and_isSteadyStateEquilibrium_steadyGate`.
- **Concave discharge**: `IsUncongestedDischarge`, `greenshieldsOutflowDeriv`,
  `isUncongestedDischarge_bathtubExpOutflow_greenshields`, `reservoirExpOutflow`,
  `isUncongestedDischarge_reservoirExpOutflow_greenshields`.
- **Weighted & risk-neutral balance**: `riskNeutralSteadyCost`, `weightedSteadyCost`,
  `SatisfiesWeightedME`, `satisfiesWeightedME_of_isMinOn`,
  `existsUnique_weightedME_of_highDemand`, `SatisfiesRiskNeutralME`,
  `exists_copenhagen_riskNeutralSteadyCost_min_ne_sum_min`.
- **Hawkes variance & $(\mathrm{ME}_\theta)$**: `hawkesExpKernel`, `hawkesVarCoeff`,
  `integral_clusterSize_hawkesExpKernel`, `integral_sq_clusterSize_hawkesExpKernel`,
  `riskAverseWeight`, `riskAverseSteadyCost`, `SatisfiesRiskAverseME`,
  `existsUnique_riskAverseME_of_highDemand`.
- **Biases, thresholds & $\theta$-sensitivity**: `uniform_bias_total_occupancy_lt`,
  `directional_shift_of_lt_sigma`, `exists_greenshields_riskier_region_more_vehicles`,
  `marginalThreshold`, `marginalThreshold_gt_iff_lt_and_offset_gt`,
  `exists_greenshields_threshold_sign_reversal`, `hasDerivAt_steadyNetFlowOffset_zero`,
  `exists_greenshields_steadyNetFlowOffset_deriv_ne_paper_formula`.
## Source correspondence & errata
`trb_template.tex` Section 4 (lines 417–548): lines 417–440 (cost
& Greenshields), 441–475 (mass balance & gates), 476–517 (Hawkes variance & $(\mathrm{ME}_\theta)$),
518–548 (biases, $\Phi_r$, $\theta$-expansion). Three discrepancies on regular Greenshields pairs:
1. **Line 423**: $\min \bar J$ equals $\min(N_A^\ast+N_B^\ast)$ iff $c_S=0$ or $\alpha_A=\alpha_B$.
2. **Lines 535–536**: Along $g_A+g_B=F_A+F_B$, $\Phi_A>\Phi_B$ iff $N_A<N_A^\theta$ and
   $\Delta u_{\mathrm{eq}}>\Delta u^\theta$.
3. **Lines 541–545**: $(\Delta u^\theta)'(0) = -(g_A')^2(\sigma_A-\sigma_B) /
   (c_T\gamma^2(g_A''+g_B'')) > 0$ for $\sigma_A>\sigma_B$, unlike line 541.
Sharpness note (lines 522–527): for $\sigma_A>\sigma_B,\theta>0$, $N_A^\theta<N_A^0$ always holds
(and $N_A^\theta<N_B^\theta$ for symmetric reservoirs), while asymmetric capacity allows
$N_B^\theta<N_A^\theta$ (`exists_greenshields_riskier_region_more_vehicles`).
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set Topology
namespace Papers.arxiv_2508_06790
/-! ### 1. Steady-State Mass Balance, Net Flow Offset, and Bang-Bang Gates -/

/-- Steady-state mass-balance equilibrium for both reservoirs. -/
def IsSteadyStateEquilibrium (gA gB : ℝ → ℝ) (FA FB NA NB uAB uBA : ℝ) : Prop :=
  occupancyDriftA FA (gA NA) uAB uBA = 0 ∧ occupancyDriftB FB (gB NB) uAB uBA = 0
/-- Definitional unfolding of `IsSteadyStateEquilibrium`. -/
theorem isSteadyStateEquilibrium_def (gA gB : ℝ → ℝ) (FA FB NA NB uAB uBA : ℝ) :
    IsSteadyStateEquilibrium gA gB FA FB NA NB uAB uBA ↔
      occupancyDriftA FA (gA NA) uAB uBA = 0 ∧
        occupancyDriftB FB (gB NB) uAB uBA = 0 := Iff.rfl
/-- Expanded scalar characterization of `IsSteadyStateEquilibrium`. -/
@[simp, grind =] theorem isSteadyStateEquilibrium_iff (gA gB : ℝ → ℝ) (FA FB NA NB uAB uBA : ℝ) :
    IsSteadyStateEquilibrium gA gB FA FB NA NB uAB uBA ↔
      FA - gA NA - uAB + uBA = 0 ∧ FB - gB NB + uAB - uBA = 0 := by
  rw [isSteadyStateEquilibrium_def, occupancyDriftA_apply, occupancyDriftB_apply]
/-- Aggregate conservation $g_A(N_A^\ast) + g_B(N_B^\ast) = F_A + F_B$ at steady state. -/
theorem isSteadyStateEquilibrium_sum_eq {gA gB : ℝ → ℝ} {FA FB NA NB uAB uBA : ℝ}
    (h : IsSteadyStateEquilibrium gA gB FA FB NA NB uAB uBA) : gA NA + gB NB = FA + FB := by
  have hadd := occupancyDriftA_add_B FA FB (gA NA) (gB NB) uAB uBA
  rw [h.1, h.2, add_zero] at hadd; linarith
/-- Discharge difference identity $g_A - g_B = F_A - F_B - 2(u_{AB} - u_{BA})$ at steady state. -/
theorem isSteadyStateEquilibrium_sub_eq {gA gB : ℝ → ℝ} {FA FB NA NB uAB uBA : ℝ}
    (h : IsSteadyStateEquilibrium gA gB FA FB NA NB uAB uBA) :
    gA NA - gB NB = FA - FB - 2 * (uAB - uBA) := by
  rw [isSteadyStateEquilibrium_iff] at h; linarith

/-- Steady-state net flow offset $(F_A - F_B - g_A(N_A^\ast) + g_B(N_B^\ast)) / 2$. -/
def steadyNetFlowOffset (FA FB gANA gBNB : ℝ) : ℝ := (FA - FB - gANA + gBNB) / 2
/-- Definitional unfolding of `steadyNetFlowOffset`. -/
theorem steadyNetFlowOffset_def (FA FB gANA gBNB : ℝ) :
    steadyNetFlowOffset FA FB gANA gBNB = (FA - FB - gANA + gBNB) / 2 := rfl
/-- Pointwise evaluation of `steadyNetFlowOffset`. -/
@[simp, grind =] theorem steadyNetFlowOffset_apply (FA FB gANA gBNB : ℝ) :
    steadyNetFlowOffset FA FB gANA gBNB = (FA - FB - gANA + gBNB) / 2 := rfl
/-- At steady state, $u_{AB} - u_{BA}$ equals `steadyNetFlowOffset`. -/
theorem steadyNetFlowOffset_eq_of_isSteadyStateEquilibrium {gA gB : ℝ → ℝ}
    {FA FB NA NB uAB uBA : ℝ} (h : IsSteadyStateEquilibrium gA gB FA FB NA NB uAB uBA) :
    uAB - uBA = steadyNetFlowOffset FA FB (gA NA) (gB NB) := by
  have hsub := isSteadyStateEquilibrium_sub_eq h; rw [steadyNetFlowOffset_apply]; linarith
/-- Characterization of `IsSteadyStateEquilibrium` via mass balance and net-flow offset. -/
theorem isSteadyStateEquilibrium_iff_sum_and_sub_eq (gA gB : ℝ → ℝ) (FA FB NA NB uAB uBA : ℝ) :
    IsSteadyStateEquilibrium gA gB FA FB NA NB uAB uBA ↔
      gA NA + gB NB = FA + FB ∧ uAB - uBA = steadyNetFlowOffset FA FB (gA NA) (gB NB) := by
  refine ⟨fun h => ⟨isSteadyStateEquilibrium_sum_eq h,
    steadyNetFlowOffset_eq_of_isSteadyStateEquilibrium h⟩, fun ⟨hsum, hsub⟩ => ?_⟩
  rw [isSteadyStateEquilibrium_iff]; rw [steadyNetFlowOffset_apply] at hsub
  exact ⟨by linarith, by linarith⟩
/-- Positive-part operator $[x]_+ = \max(0, x)$. -/
def posPart (x : ℝ) : ℝ := max 0 x
/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max 0 x := rfl
/-- Pointwise evaluation of `posPart`. -/
@[simp, grind =] theorem posPart_apply (x : ℝ) : posPart x = max 0 x := rfl
/-- Steady-state bang-bang gate $u_{AB}^\ast = [\Delta u]_+ = \max(0, \Delta u)$. -/
def steadyGateAB (Δu : ℝ) : ℝ := max 0 Δu
/-- Definitional unfolding of `steadyGateAB`. -/
theorem steadyGateAB_def (Δu : ℝ) : steadyGateAB Δu = max 0 Δu := rfl
/-- Pointwise evaluation of `steadyGateAB`. -/
@[simp, grind =] theorem steadyGateAB_apply (Δu : ℝ) : steadyGateAB Δu = max 0 Δu := rfl
/-- Steady-state bang-bang gate $u_{BA}^\ast = [-\Delta u]_+ = \max(0, -\Delta u)$. -/
def steadyGateBA (Δu : ℝ) : ℝ := max 0 (-Δu)
/-- Definitional unfolding of `steadyGateBA`. -/
theorem steadyGateBA_def (Δu : ℝ) : steadyGateBA Δu = max 0 (-Δu) := rfl
/-- Pointwise evaluation of `steadyGateBA`. -/
@[simp, grind =] theorem steadyGateBA_apply (Δu : ℝ) : steadyGateBA Δu = max 0 (-Δu) := rfl
/-- Nonnegativity of `steadyGateAB`. -/
theorem steadyGateAB_nonneg (Δu : ℝ) : 0 ≤ steadyGateAB Δu := le_max_left 0 Δu
/-- Nonnegativity of `steadyGateBA`. -/
theorem steadyGateBA_nonneg (Δu : ℝ) : 0 ≤ steadyGateBA Δu := le_max_left 0 (-Δu)
/-- Complementarity of the steady-state gates: $u_{AB}^\ast \cdot u_{BA}^\ast = 0$. -/
theorem steadyGateAB_mul_steadyGateBA (Δu : ℝ) : steadyGateAB Δu * steadyGateBA Δu = 0 := by
  rw [steadyGateAB_apply, steadyGateBA_apply]
  rcases le_or_gt Δu 0 with h | h
  · simp [max_eq_left h]
  · simp [max_eq_left (neg_nonpos.mpr h.le)]
/-- Reconstruction of the net flow offset: $[\Delta u]_+ - [-\Delta u]_+ = \Delta u$. -/
theorem steadyGateAB_sub_steadyGateBA (Δu : ℝ) : steadyGateAB Δu - steadyGateBA Δu = Δu := by
  rw [steadyGateAB_apply, steadyGateBA_apply]
  rcases le_or_gt 0 Δu with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
  · simp [max_eq_left h.le, max_eq_right (neg_nonneg.mpr h.le)]
/-- Total gated throughput of the bang-bang pair equals $|\Delta u|$. -/
theorem steadyGateAB_add_steadyGateBA (Δu : ℝ) : steadyGateAB Δu + steadyGateBA Δu = |Δu| := by
  rw [steadyGateAB_apply, steadyGateBA_apply]
  rcases le_or_gt 0 Δu with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  · rw [max_eq_left h.le, max_eq_right (neg_nonneg.mpr h.le), abs_of_neg h, zero_add]
/-- Among nonnegative pairs with `uAB - uBA = Δu`, `(steadyGateAB Δu, steadyGateBA Δu)` minimizes
both components and total gated flow `uAB + uBA`. -/
theorem steadyGateAB_add_steadyGateBA_le {uAB uBA Δu : ℝ} (hAB : 0 ≤ uAB) (hBA : 0 ≤ uBA)
    (hsub : uAB - uBA = Δu) : steadyGateAB Δu ≤ uAB ∧ steadyGateBA Δu ≤ uBA ∧
      steadyGateAB Δu + steadyGateBA Δu ≤ uAB + uBA := by
  have h1 : steadyGateAB Δu ≤ uAB := by rw [steadyGateAB_apply]; exact max_le hAB (by linarith)
  have h2 : steadyGateBA Δu ≤ uBA := by rw [steadyGateBA_apply]; exact max_le hBA (by linarith)
  exact ⟨h1, h2, add_le_add h1 h2⟩
/-- A nonnegative pair `(uAB, uBA)` with `uAB - uBA = Δu` equals `(steadyGateAB Δu,
steadyGateBA Δu)` iff `uAB * uBA = 0`. -/
theorem steadyGate_eq_iff_mul_eq_zero_of_sub_eq {uAB uBA Δu : ℝ}
    (hAB : 0 ≤ uAB) (hBA : 0 ≤ uBA) (hsub : uAB - uBA = Δu) :
    (uAB = steadyGateAB Δu ∧ uBA = steadyGateBA Δu) ↔ uAB * uBA = 0 := by
  refine ⟨fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ steadyGateAB_mul_steadyGateBA Δu, fun hmul => ?_⟩
  rcases mul_eq_zero.mp hmul with rfl | rfl
  · rw [steadyGateAB_apply, steadyGateBA_apply, max_eq_left (by linarith),
      max_eq_right (by linarith)]; exact ⟨rfl, by linarith⟩
  · rw [steadyGateAB_apply, steadyGateBA_apply, max_eq_right (by linarith),
      max_eq_left (by linarith)]; exact ⟨by linarith, rfl⟩
/-- Membership characterization for `admissibleControlPairSet`. -/
theorem mem_admissibleControlPairSet_iff (ubarA ubarB dAB dBA uAB uBA : ℝ) :
    (uAB, uBA) ∈ admissibleControlPairSet ubarA ubarB dAB dBA ↔
      0 ≤ uAB ∧ uAB ≤ min ubarA dAB ∧ 0 ≤ uBA ∧ uBA ≤ min ubarB dBA := by
  change (uAB ∈ Icc 0 (gateUpperBound ubarA dAB) ∧ uBA ∈ Icc 0 (gateUpperBound ubarB dBA)) ↔ _
  rw [mem_Icc, mem_Icc, gateUpperBound_apply, gateUpperBound_apply]; tauto
/-- If any admissible control pair implements steady state `(NA, NB)`, then `(steadyGateAB Δu,
steadyGateBA Δu)` is also admissible. -/
theorem steadyGate_mem_admissibleControlPairSet_of_exists {gA gB : ℝ → ℝ}
    {FA FB NA NB ubarAB ubarBA dAB dBA uAB uBA : ℝ}
    (hadm : (uAB, uBA) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA)
    (heq : IsSteadyStateEquilibrium gA gB FA FB NA NB uAB uBA) :
    (steadyGateAB (steadyNetFlowOffset FA FB (gA NA) (gB NB)),
      steadyGateBA (steadyNetFlowOffset FA FB (gA NA) (gB NB))) ∈
        admissibleControlPairSet ubarAB ubarBA dAB dBA := by
  rw [mem_admissibleControlPairSet_iff] at hadm ⊢
  have hle := steadyGateAB_add_steadyGateBA_le hadm.1 hadm.2.2.1
    (steadyNetFlowOffset_eq_of_isSteadyStateEquilibrium heq)
  exact ⟨steadyGateAB_nonneg _, hle.1.trans hadm.2.1, steadyGateBA_nonneg _,
    hle.2.1.trans hadm.2.2.2⟩
/-- Exact steady-state implementation theorem for the bang-bang gate pair. -/
theorem isAdmissible_and_isSteadyStateEquilibrium_steadyGate {gA gB : ℝ → ℝ}
    {FA FB NA NB ubarAB ubarBA dAB dBA : ℝ} (hsum : gA NA + gB NB = FA + FB)
    (hAB : steadyGateAB (steadyNetFlowOffset FA FB (gA NA) (gB NB)) ≤ min ubarAB dAB)
    (hBA : steadyGateBA (steadyNetFlowOffset FA FB (gA NA) (gB NB)) ≤ min ubarBA dBA) :
    let Δu := steadyNetFlowOffset FA FB (gA NA) (gB NB)
    (steadyGateAB Δu, steadyGateBA Δu) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA ∧
      IsSteadyStateEquilibrium gA gB FA FB NA NB (steadyGateAB Δu) (steadyGateBA Δu) ∧
      steadyGateAB Δu * steadyGateBA Δu = 0 := by
  intro Δu; refine ⟨(mem_admissibleControlPairSet_iff _ _ _ _ _ _).mpr ⟨steadyGateAB_nonneg Δu,
    hAB, steadyGateBA_nonneg Δu, hBA⟩, ?_, steadyGateAB_mul_steadyGateBA Δu⟩
  rw [isSteadyStateEquilibrium_iff_sum_and_sub_eq]; exact ⟨hsum, steadyGateAB_sub_steadyGateBA Δu⟩

/-! ### 2. Uncongested Concave Discharge Curves and Greenshields Instantiation -/

/-- Smooth, strictly increasing, strictly concave discharge curve `g` on `[0, Nc]` with
continuous derivative `g'`. -/
structure IsUncongestedDischarge (g g' : ℝ → ℝ) (Nc : ℝ) : Prop where
  /-- Positive critical occupancy `Nc > 0`. -/ nc_pos : 0 < Nc
  /-- Differentiability of `g` with derivative `g'` on `[0, Nc]`. -/
  hasDerivWithinAt : ∀ N ∈ Icc 0 Nc, HasDerivWithinAt g (g' N) (Icc 0 Nc) N
  /-- Continuity of the marginal discharge `g'` on `[0, Nc]`. -/
  deriv_continuousOn : ContinuousOn g' (Icc 0 Nc)
  /-- Strict decrease of marginal discharge `g'` on `[0, Nc]`. -/
  deriv_strictAntiOn : StrictAntiOn g' (Icc 0 Nc)
  /-- Nonnegativity of marginal discharge at critical occupancy `Nc`. -/
  deriv_nonneg_at_crit : 0 ≤ g' Nc
/-- Continuity of `g` on `[0, Nc]` for an uncongested discharge curve. -/
theorem IsUncongestedDischarge.continuousOn {g g' : ℝ → ℝ} {Nc : ℝ}
    (hg : IsUncongestedDischarge g g' Nc) : ContinuousOn g (Icc 0 Nc) :=
  fun N hN => (hg.hasDerivWithinAt N hN).continuousWithinAt
/-- Interior two-sided differentiability of `g` on `(0, Nc)`. -/
theorem IsUncongestedDischarge.hasDerivAt_of_mem_Ioo {g g' : ℝ → ℝ} {Nc N : ℝ}
    (hg : IsUncongestedDischarge g g' Nc) (hN : N ∈ Ioo 0 Nc) : HasDerivAt g (g' N) N :=
  (hg.hasDerivWithinAt N (Ioo_subset_Icc_self hN)).hasDerivAt (Icc_mem_nhds hN.1 hN.2)
/-- Strict positivity of marginal discharge `g' N` on `[0, Nc)`. -/
theorem IsUncongestedDischarge.deriv_pos_of_mem_Ico {g g' : ℝ → ℝ} {Nc N : ℝ}
    (hg : IsUncongestedDischarge g g' Nc) (hN : N ∈ Ico 0 Nc) : 0 < g' N :=
  lt_of_le_of_lt hg.deriv_nonneg_at_crit
    (hg.deriv_strictAntiOn ⟨hN.1, hN.2.le⟩ ⟨hg.nc_pos.le, le_rfl⟩ hN.2)
/-- Strict monotonicity of `g` on `[0, Nc]`. -/
theorem IsUncongestedDischarge.strictMonoOn {g g' : ℝ → ℝ} {Nc : ℝ}
    (hg : IsUncongestedDischarge g g' Nc) : StrictMonoOn g (Icc 0 Nc) := fun x hx y hy hxy => by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hxy
    (hg.continuousOn.mono (Icc_subset_Icc hx.1 hy.2))
    (fun z hz => hg.hasDerivAt_of_mem_Ioo ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩)
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp
    (hslope ▸ hg.deriv_pos_of_mem_Ico ⟨hx.1.trans hc.1.le, hc.2.trans_le hy.2⟩))
/-- Strict tangent inequality $g(y) - g(x) < g'(x) (y - x)$ for distinct $x, y \in [0, N_c]$. -/
theorem IsUncongestedDischarge.sub_lt_deriv_mul_sub {g g' : ℝ → ℝ} {Nc x y : ℝ}
    (hg : IsUncongestedDischarge g g' Nc) (hx : x ∈ Icc 0 Nc) (hy : y ∈ Icc 0 Nc)
    (hne : x ≠ y) : g y - g x < g' x * (y - x) := by
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hxy
      (hg.continuousOn.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz => hg.hasDerivAt_of_mem_Ioo ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩)
    have hlt := hg.deriv_strictAntiOn hx ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩ hc.1
    rw [hslope] at hlt; exact (div_lt_iff₀ (sub_pos.mpr hxy)).mp hlt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hyx
      (hg.continuousOn.mono (Icc_subset_Icc hy.1 hx.2))
      (fun z hz => hg.hasDerivAt_of_mem_Ioo ⟨hy.1.trans_lt hz.1, hz.2.trans_le hx.2⟩)
    have hlt := hg.deriv_strictAntiOn ⟨hy.1.trans hc.1.le, hc.2.le.trans hx.2⟩ hx hc.2
    rw [hslope] at hlt; linarith [(lt_div_iff₀ (sub_pos.mpr hyx)).mp hlt]
/-- Non-strict tangent upper bound $g(y) - g(x) \le g'(x)(y - x)$ on `[0, Nc]`. -/
theorem IsUncongestedDischarge.sub_le_deriv_mul_sub {g g' : ℝ → ℝ} {Nc x y : ℝ}
    (hg : IsUncongestedDischarge g g' Nc) (hx : x ∈ Icc 0 Nc) (hy : y ∈ Icc 0 Nc) :
    g y - g x ≤ g' x * (y - x) := by
  rcases eq_or_ne x y with rfl | hne <;> [simp; exact (hg.sub_lt_deriv_mul_sub hx hy hne).le]
/-- Strict concavity of `g` on `[0, Nc]`. -/
theorem IsUncongestedDischarge.strictConcaveOn {g g' : ℝ → ℝ} {Nc : ℝ}
    (hg : IsUncongestedDischarge g g' Nc) : StrictConcaveOn ℝ (Icc 0 Nc) g := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 Nc) hg.continuousOn ?_
  rw [interior_Icc]; intro x hx y hy hxy
  rw [(hg.hasDerivAt_of_mem_Ioo hx).deriv, (hg.hasDerivAt_of_mem_Ioo hy).deriv]
  exact hg.deriv_strictAntiOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
/-- Bridge from a `C¹`, strictly decreasing, concave speed-density curve `V` to an uncongested
discharge curve `bathtubExpOutflow B V`. -/
theorem isUncongestedDischarge_bathtubExpOutflow_of_concaveSpeed {V V' : ℝ → ℝ} {B Nc : ℝ}
    (hB : 0 < B) (hNc : 0 < Nc) (hV : ∀ N ∈ Icc 0 Nc, HasDerivWithinAt V (V' N) (Icc 0 Nc) N)
    (hV'_cont : ContinuousOn V' (Icc 0 Nc)) (hV_anti : StrictAntiOn V (Icc 0 Nc))
    (hV'_anti : AntitoneOn V' (Icc 0 Nc)) (hV'_nonpos : ∀ N ∈ Icc 0 Nc, V' N ≤ 0)
    (hcrit : 0 ≤ V Nc + Nc * V' Nc) :
    IsUncongestedDischarge (bathtubExpOutflow B V) (fun N => (1 / B) * (V N + N * V' N)) Nc := by
  have hV_cont : ContinuousOn V (Icc 0 Nc) := fun N hN => (hV N hN).continuousWithinAt
  exact
    { nc_pos := hNc
      hasDerivWithinAt := fun N hN => by
        have hmul := ((hasDerivWithinAt_id N (Icc 0 Nc)).const_mul (1 / B)).mul (hV N hN)
        change HasDerivWithinAt (fun z => (1 / B) * z * V z)
          (1 / B * 1 * V N + 1 / B * N * V' N) (Icc 0 Nc) N at hmul
        rw [show (fun z => (1 / B) * z * V z) = bathtubExpOutflow B V from
          funext fun z => (bathtubExpOutflow_apply B V z).symm] at hmul
        exact hmul.congr_deriv (by ring)
      deriv_continuousOn := continuousOn_const.mul (hV_cont.add (continuousOn_id.mul hV'_cont))
      deriv_strictAntiOn := fun x hx y hy hxy => by
        have hVy := hV_anti hx hy hxy
        have h1 := mul_le_mul_of_nonpos_right hxy.le (hV'_nonpos y hy)
        have h2 := mul_le_mul_of_nonneg_left (hV'_anti hx hy hxy.le) hx.1
        exact mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr hB)
      deriv_nonneg_at_crit := mul_nonneg (one_div_pos.mpr hB).le hcrit }
/-- Marginal discharge derivative $(v_f / B) (1 - 2 N / \rho_j)$ for Greenshields outflow. -/
noncomputable def greenshieldsOutflowDeriv (B vf ρj N : ℝ) : ℝ := (vf / B) * (1 - 2 * N / ρj)
/-- Definitional unfolding of `greenshieldsOutflowDeriv`. -/
theorem greenshieldsOutflowDeriv_def (B vf ρj N : ℝ) :
    greenshieldsOutflowDeriv B vf ρj N = (vf / B) * (1 - 2 * N / ρj) := rfl
/-- Pointwise evaluation of `greenshieldsOutflowDeriv`. -/
@[simp, grind =] theorem greenshieldsOutflowDeriv_apply (B vf ρj N : ℝ) :
    greenshieldsOutflowDeriv B vf ρj N = (vf / B) * (1 - 2 * N / ρj) := rfl
/-- Global derivative of the Greenshields bathtub outflow. -/
theorem hasDerivAt_bathtubExpOutflow_greenshields (B vf ρj N : ℝ) :
    HasDerivAt (bathtubExpOutflow B (greenshieldsSpeed vf ρj))
      (greenshieldsOutflowDeriv B vf ρj N) N := by
  rw [show bathtubExpOutflow B (greenshieldsSpeed vf ρj) =
      fun x => (vf / B) * x - (vf / (B * ρj)) * x ^ 2 from funext fun x => by
    rw [bathtubExpOutflow_apply, greenshieldsSpeed_apply]; ring, greenshieldsOutflowDeriv_apply]
  refine (((hasDerivAt_id N).const_mul (vf / B)).fun_sub
    (((hasDerivAt_id N).pow 2).const_mul (vf / (B * ρj)))).congr_deriv ?_
  simp only [id_eq]; rcases eq_or_ne ρj 0 with rfl | hρj <;> [simp [mul_zero]; (field_simp; ring)]
/-- Instantiation of `IsUncongestedDischarge` for Greenshields outflow on `[0, ρj / 2]`. -/
theorem isUncongestedDischarge_bathtubExpOutflow_greenshields {B vf ρj : ℝ}
    (hB : 0 < B) (hvf : 0 < vf) (hρj : 0 < ρj) :
    IsUncongestedDischarge (bathtubExpOutflow B (greenshieldsSpeed vf ρj))
      (greenshieldsOutflowDeriv B vf ρj) (ρj / 2) :=
  { nc_pos := by positivity
    hasDerivWithinAt := fun N _ =>
      (hasDerivAt_bathtubExpOutflow_greenshields B vf ρj N).hasDerivWithinAt
    deriv_continuousOn :=
      (by change Continuous (fun N => (vf / B) * (1 - 2 * N / ρj)); fun_prop :
        Continuous (greenshieldsOutflowDeriv B vf ρj)).continuousOn
    deriv_strictAntiOn := fun _ _ _ _ hxy => by
      rw [greenshieldsOutflowDeriv_apply, greenshieldsOutflowDeriv_apply]
      exact mul_lt_mul_of_pos_left (by gcongr) (div_pos hvf hB)
    deriv_nonneg_at_crit := by
      rw [greenshieldsOutflowDeriv_apply, show 2 * (ρj / 2) / ρj = 1 by field_simp [hρj.ne'],
        sub_self, mul_zero] }
/-- Lane-length-scaled exponential bathtub outflow $g(N) = \frac{1}{B} N V(N / L)$. -/
noncomputable def reservoirExpOutflow (B L : ℝ) (V : ℝ → ℝ) (N : ℝ) : ℝ := (1 / B) * N * V (N / L)
/-- Definitional unfolding of `reservoirExpOutflow`. -/
theorem reservoirExpOutflow_def (B L : ℝ) (V : ℝ → ℝ) (N : ℝ) :
    reservoirExpOutflow B L V N = (1 / B) * N * V (N / L) := rfl
/-- Pointwise evaluation of `reservoirExpOutflow`. -/
@[simp, grind =] theorem reservoirExpOutflow_apply (B L : ℝ) (V : ℝ → ℝ) (N : ℝ) :
    reservoirExpOutflow B L V N = (1 / B) * N * V (N / L) := rfl
/-- Marginal discharge derivative $(v_f / B) (1 - 2 N / (L \rho_j))$ for lane-scaled
Greenshields outflow. -/
noncomputable def reservoirGreenshieldsOutflowDeriv (B L vf ρj N : ℝ) : ℝ :=
  (vf / B) * (1 - 2 * N / (L * ρj))
/-- Definitional unfolding of `reservoirGreenshieldsOutflowDeriv`. -/
theorem reservoirGreenshieldsOutflowDeriv_def (B L vf ρj N : ℝ) :
    reservoirGreenshieldsOutflowDeriv B L vf ρj N = (vf / B) * (1 - 2 * N / (L * ρj)) := rfl
/-- Pointwise evaluation of `reservoirGreenshieldsOutflowDeriv`. -/
@[simp, grind =] theorem reservoirGreenshieldsOutflowDeriv_apply (B L vf ρj N : ℝ) :
    reservoirGreenshieldsOutflowDeriv B L vf ρj N = (vf / B) * (1 - 2 * N / (L * ρj)) := rfl
/-- Instantiation of `IsUncongestedDischarge` for lane-scaled Greenshields outflow on
`[0, L * ρj / 2]`. -/
theorem isUncongestedDischarge_reservoirExpOutflow_greenshields {B L vf ρj : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hvf : 0 < vf) (hρj : 0 < ρj) :
    IsUncongestedDischarge (reservoirExpOutflow B L (greenshieldsSpeed vf ρj))
      (reservoirGreenshieldsOutflowDeriv B L vf ρj) (L * ρj / 2) := by
  rw [show reservoirExpOutflow B L (greenshieldsSpeed vf ρj) =
      bathtubExpOutflow B (greenshieldsSpeed vf (L * ρj)) from funext fun x => by
    rw [reservoirExpOutflow_apply, bathtubExpOutflow_apply, greenshieldsSpeed_apply,
      greenshieldsSpeed_apply, div_div, mul_comm L ρj],
    show reservoirGreenshieldsOutflowDeriv B L vf ρj = greenshieldsOutflowDeriv B vf (L * ρj) from
      funext fun x => by
        rw [reservoirGreenshieldsOutflowDeriv_apply, greenshieldsOutflowDeriv_apply]]
  exact isUncongestedDischarge_bathtubExpOutflow_greenshields hB hvf (mul_pos hL hρj)
private lemma greenshields4_props : IsRegularSpeedDensity (greenshieldsSpeed 4 4) 4 0 4 ∧
    IsUncongestedDischarge (bathtubExpOutflow 1 (greenshieldsSpeed 4 4))
      (greenshieldsOutflowDeriv 1 4 4) 2 ∧
    (∀ N : ℝ, bathtubExpOutflow 1 (greenshieldsSpeed 4 4) N = 4 - (2 - N) ^ 2) ∧
    (∀ N : ℝ, greenshieldsOutflowDeriv 1 4 4 N = 2 * (2 - N)) := by
  refine ⟨isRegularSpeedDensity_greenshields (by norm_num) (by norm_num), ?_,
    fun N => by rw [bathtubExpOutflow_apply, greenshieldsSpeed_apply]; ring,
    fun N => by rw [greenshieldsOutflowDeriv_apply]; ring⟩
  simpa [show (4 : ℝ) / 2 = 2 by norm_num] using
    isUncongestedDischarge_bathtubExpOutflow_greenshields
      (B := 1) (vf := 4) (ρj := 4) (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Risk-Neutral Objective, Weighted Lagrangian, and Marginal Equality -/

/-- Risk-neutral steady-state objective
$\bar J = c_T (N_A + N_B) + c_S (\alpha_A N_A + \alpha_B N_B) / (\gamma_A + \gamma_B)$. -/
def riskNeutralSteadyCost (cT cS αA αB γA γB NA NB : ℝ) : ℝ :=
  cT * (NA + NB) + cS * ((αA * NA + αB * NB) / (γA + γB))
/-- Definitional unfolding of `riskNeutralSteadyCost`. -/
theorem riskNeutralSteadyCost_def (cT cS αA αB γA γB NA NB : ℝ) :
    riskNeutralSteadyCost cT cS αA αB γA γB NA NB =
      cT * (NA + NB) + cS * ((αA * NA + αB * NB) / (γA + γB)) := rfl
/-- Pointwise evaluation of `riskNeutralSteadyCost`. -/
@[simp, grind =] theorem riskNeutralSteadyCost_apply (cT cS αA αB γA γB NA NB : ℝ) :
    riskNeutralSteadyCost cT cS αA αB γA γB NA NB =
      cT * (NA + NB) + cS * ((αA * NA + αB * NB) / (γA + γB)) := rfl
/-- Linear decomposition of `riskNeutralSteadyCost` into occupancy weights. -/
theorem riskNeutralSteadyCost_eq_linear (cT cS αA αB γA γB NA NB : ℝ) :
    riskNeutralSteadyCost cT cS αA αB γA γB NA NB =
      (cT + cS * αA / (γA + γB)) * NA + (cT + cS * αB / (γA + γB)) * NB := by
  rw [riskNeutralSteadyCost_apply]; ring
/-- Minimization of `riskNeutralSteadyCost` is equivalent to minimizing `NA + NB` when
`cS = 0` or `αA = αB`. -/
theorem isMinOn_riskNeutralSteadyCost_iff_sum_of_eq_alpha
    {cT cS αA αB γA γB : ℝ} (hcT : 0 < cT) (hcS : 0 ≤ cS) (hαA : 0 ≤ αA) (hγ : 0 < γA + γB)
    (heq : cS = 0 ∨ αA = αB) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    IsMinOn (fun q => riskNeutralSteadyCost cT cS αA αB γA γB q.1 q.2) S p ↔
      IsMinOn (fun q => q.1 + q.2) S p := by
  have hwt_pos : 0 < cT + cS * αA / (γA + γB) := by positivity
  rw [show (fun q : ℝ × ℝ => riskNeutralSteadyCost cT cS αA αB γA γB q.1 q.2) =
    fun q => (cT + cS * αA / (γA + γB)) * (q.1 + q.2) from funext fun q => by
      rw [riskNeutralSteadyCost_eq_linear]; rcases heq with rfl | rfl <;> ring]
  exact ⟨fun h q hq => le_of_mul_le_mul_left (h hq) hwt_pos,
    fun h q hq => mul_le_mul_of_nonneg_left (h hq) hwt_pos.le⟩
/-- Generic weighted linear occupancy cost `wA * NA + wB * NB`. -/
def weightedSteadyCost (wA wB NA NB : ℝ) : ℝ := wA * NA + wB * NB
/-- Definitional unfolding of `weightedSteadyCost`. -/
theorem weightedSteadyCost_def (wA wB NA NB : ℝ) :
    weightedSteadyCost wA wB NA NB = wA * NA + wB * NB := rfl
/-- Pointwise evaluation of `weightedSteadyCost`. -/
@[simp, grind =] theorem weightedSteadyCost_apply (wA wB NA NB : ℝ) :
    weightedSteadyCost wA wB NA NB = wA * NA + wB * NB := rfl
/-- Weighted marginal-equality condition `wA / gA'(NA) = wB / gB'(NB)`. -/
def SatisfiesWeightedME (gA' gB' : ℝ → ℝ) (wA wB NA NB : ℝ) : Prop := wA / gA' NA = wB / gB' NB
/-- Definitional unfolding of `SatisfiesWeightedME`. -/
theorem satisfiesWeightedME_def (gA' gB' : ℝ → ℝ) (wA wB NA NB : ℝ) :
    SatisfiesWeightedME gA' gB' wA wB NA NB ↔ wA / gA' NA = wB / gB' NB := Iff.rfl
/-- Cross-multiplied equivalence for `SatisfiesWeightedME` when derivatives are nonzero. -/
theorem satisfiesWeightedME_iff_cross_mul {gA' gB' : ℝ → ℝ} {wA wB NA NB : ℝ}
    (hA : gA' NA ≠ 0) (hB : gB' NB ≠ 0) :
    SatisfiesWeightedME gA' gB' wA wB NA NB ↔ wA * gB' NB = wB * gA' NA := by
  rw [satisfiesWeightedME_def, div_eq_div_iff hA hB]
/-- Feasible uncongested occupancy pairs `(NA, NB)` satisfying mass balance `gA NA + gB NB = F`. -/
def feasibleOccupancySet (gA gB : ℝ → ℝ) (NcA NcB F : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ Icc 0 NcA ×ˢ Icc 0 NcB | gA p.1 + gB p.2 = F}
/-- Membership characterization of `feasibleOccupancySet`. -/
theorem mem_feasibleOccupancySet_iff (gA gB : ℝ → ℝ) (NcA NcB F NA NB : ℝ) :
    (NA, NB) ∈ feasibleOccupancySet gA gB NcA NcB F ↔
      NA ∈ Icc 0 NcA ∧ NB ∈ Icc 0 NcB ∧ gA NA + gB NB = F := by
  simp only [feasibleOccupancySet, mem_ofPred_eq, mem_prod, and_assoc]

private lemma exists_implicit_bal_continuousOn {gA gA' gB gB' : ℝ → ℝ}
    {NcA NcB a b NBa NBb F : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (ha : a ∈ Icc 0 NcA) (hb : b ∈ Icc 0 NcA) (hab : a ≤ b)
    (hNBa : NBa ∈ Icc 0 NcB) (hNBb : NBb ∈ Icc 0 NcB) (hNB : NBb ≤ NBa)
    (hbal_a : gA a + gB NBa = F) (hbal_b : gA b + gB NBb = F) :
    ∃ y : ℝ → ℝ, (∀ x ∈ Icc a b, y x ∈ Icc NBb NBa ∧ gA x + gB (y x) = F) ∧
      y a = NBa ∧ y b = NBb ∧ ContinuousOn y (Icc a b) := by
  let A := Icc NBb NBa; let B := Icc (gB NBb) (gB NBa)
  let f : A → B := fun u => ⟨gB u.1,
    hgB.strictMonoOn.monotoneOn hNBb ⟨hNBb.1.trans u.2.1, u.2.2.trans hNBa.2⟩ u.2.1,
    hgB.strictMonoOn.monotoneOn ⟨hNBb.1.trans u.2.1, u.2.2.trans hNBa.2⟩ hNBa u.2.2⟩
  have hf_inj : Function.Injective f := fun u v huv => Subtype.ext <| hgB.strictMonoOn.injOn
    ⟨hNBb.1.trans u.2.1, u.2.2.trans hNBa.2⟩ ⟨hNBb.1.trans v.2.1, v.2.2.trans hNBa.2⟩
    (congrArg Subtype.val huv)
  have hf_surj : Function.Surjective f := fun v => by
    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hNB
      (hgB.continuousOn.mono (Icc_subset_Icc hNBb.1 hNBa.2)) v.2
    exact ⟨⟨u, hu⟩, Subtype.ext hu_eq⟩
  have hf_cont : Continuous f := Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp
    (hgB.continuousOn.mono (Icc_subset_Icc hNBb.1 hNBa.2))) _
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let clamp : ℝ → B := fun x => ⟨max (gB NBb) (min (gB NBa) (F - gA x)),
    le_max_left _ _, max_le (hgB.strictMonoOn.monotoneOn hNBb hNBa hNB) (min_le_left _ _)⟩
  let y : ℝ → ℝ := fun x => (e.symm (clamp x)).1
  have hy_spec : ∀ x ∈ Icc a b, y x ∈ Icc NBb NBa ∧ gA x + gB (y x) = F := fun x hx => by
    have hx_icc : x ∈ Icc 0 NcA := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    have hcl : (clamp x).1 = F - gA x := by
      dsimp [clamp]; rw [min_eq_right (by linarith [hgA.strictMonoOn.monotoneOn ha hx_icc hx.1]),
        max_eq_right (by linarith [hgA.strictMonoOn.monotoneOn hx_icc hb hx.2])]
    have heq := congrArg Subtype.val (e.apply_symm_apply (clamp x))
    change gB (y x) = (clamp x).1 at heq; exact ⟨(e.symm (clamp x)).2, by linarith [hcl, heq]⟩
  have hclamp_cont : Continuous (fun x : Icc a b => clamp x.1) := Continuous.subtype_mk
    (continuous_const.max (continuous_const.min (continuous_const.sub
      (continuousOn_iff_continuous_domRestrict.mp
        (hgA.continuousOn.mono (Icc_subset_Icc ha.1 hb.2)))))) _
  exact ⟨y, hy_spec, hgB.strictMonoOn.injOn ⟨hNBb.1.trans
      (hy_spec a (left_mem_Icc.mpr hab)).1.1, (hy_spec a (left_mem_Icc.mpr hab)).1.2.trans hNBa.2⟩
      hNBa (by linarith [(hy_spec a (left_mem_Icc.mpr hab)).2]),
    hgB.strictMonoOn.injOn ⟨hNBb.1.trans (hy_spec b (right_mem_Icc.mpr hab)).1.1,
      (hy_spec b (right_mem_Icc.mpr hab)).1.2.trans hNBa.2⟩ hNBb
      (by linarith [(hy_spec b (right_mem_Icc.mpr hab)).2]),
    continuousOn_iff_continuous_domRestrict.mpr <|
      continuous_subtype_val.comp (hf_cont.continuous_symm_of_equiv_compact_to_t2.comp hclamp_cont)⟩

/-- First-order necessity: any interior minimizer of `weightedSteadyCost wA wB` over
`feasibleOccupancySet gA gB NcA NcB F` satisfies `SatisfiesWeightedME`. -/
theorem satisfiesWeightedME_of_isMinOn {gA gA' gB gB' : ℝ → ℝ} {NcA NcB F wA wB NA NB : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hNA : NA ∈ Ioo 0 NcA) (hNB : NB ∈ Ioo 0 NcB) (hbal : gA NA + gB NB = F)
    (hmin : IsMinOn (fun p => weightedSteadyCost wA wB p.1 p.2)
      (feasibleOccupancySet gA gB NcA NcB F) (NA, NB)) :
    SatisfiesWeightedME gA' gB' wA wB NA NB := by
  have h2_nhds : ∀ᶠ x in 𝓝 NA, F - gA x ∈ Ioo (gB 0) (gB NcB) :=
    (continuousAt_const.sub (hgA.hasDerivAt_of_mem_Ioo hNA).continuousAt).eventually
      (isOpen_Ioo.mem_nhds (by
        change F - gA NA ∈ Ioo (gB 0) (gB NcB); rw [show F - gA NA = gB NB by linarith]
        exact ⟨hgB.strictMonoOn ⟨le_rfl, hgB.nc_pos.le⟩ (Ioo_subset_Icc_self hNB) hNB.1,
          hgB.strictMonoOn (Ioo_subset_Icc_self hNB) ⟨hgB.nc_pos.le, le_rfl⟩ hNB.2⟩))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and (isOpen_Ioo.mem_nhds hNA) h2_nhds)
  let a := NA - δ / 2; let b := NA + δ / 2
  have ha_m := hball (by rw [Real.dist_eq, show a - NA = -(δ / 2) by ring, abs_neg,
    abs_of_pos (half_pos hδ)]; linarith : dist a NA < δ)
  have hb_m := hball (by rw [Real.dist_eq, show b - NA = δ / 2 by ring,
    abs_of_pos (half_pos hδ)]; linarith : dist b NA < δ)
  obtain ⟨NBa, hNBa_icc, hNBa_eq⟩ := intermediate_value_Icc hgB.nc_pos.le hgB.continuousOn
    ⟨ha_m.2.1.le, ha_m.2.2.le⟩
  obtain ⟨NBb, hNBb_icc, hNBb_eq⟩ := intermediate_value_Icc hgB.nc_pos.le hgB.continuousOn
    ⟨hb_m.2.1.le, hb_m.2.2.le⟩
  have hhab : a < b := by dsimp [a, b]; linarith
  obtain ⟨y, hy_spec, _, _, hy_cont⟩ := exists_implicit_bal_continuousOn (F := F) hgA hgB
    (Ioo_subset_Icc_self ha_m.1) (Ioo_subset_Icc_self hb_m.1) hhab.le hNBa_icc hNBb_icc
    ((hgB.strictMonoOn.le_iff_le hNBb_icc hNBa_icc).mp (by
      linarith [hgA.strictMonoOn (Ioo_subset_Icc_self ha_m.1) (Ioo_subset_Icc_self hb_m.1) hhab]))
    (by linarith [hNBa_eq]) (by linarith [hNBb_eq])
  have hNA_ab : NA ∈ Ioo a b := by dsimp [a, b]; constructor <;> linarith
  have hy_spec_nhds : ∀ᶠ x in 𝓝 NA, x ∈ Ioo 0 NcA ∧ y x ∈ Icc 0 NcB ∧ gA x + gB (y x) = F := by
    filter_upwards [isOpen_Ioo.mem_nhds hNA_ab] with x hx
    have hsp := hy_spec x (Ioo_subset_Icc_self hx)
    exact ⟨⟨ha_m.1.1.trans hx.1, hx.2.trans hb_m.1.2⟩,
      ⟨hNBb_icc.1.trans hsp.1.1, hsp.1.2.trans hNBa_icc.2⟩, hsp.2⟩
  have hyNA : y NA = NB := hgB.strictMonoOn.injOn
    ⟨hNBb_icc.1.trans (hy_spec NA (Ioo_subset_Icc_self hNA_ab)).1.1,
      (hy_spec NA (Ioo_subset_Icc_self hNA_ab)).1.2.trans hNBa_icc.2⟩
    (Ioo_subset_Icc_self hNB) (by linarith [(hy_spec NA (Ioo_subset_Icc_self hNA_ab)).2])
  have hgA'_pos := hgA.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNA)
  have hgB'_pos := hgB.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNB)
  have hy_ne : ∀ᶠ x in 𝓝[≠] NA, y x ≠ NB := by
    filter_upwards [nhdsWithin_le_nhds hy_spec_nhds, self_mem_nhdsWithin] with x hx hne hy_eq
    rw [hy_eq] at hx; exact hne (hgA.strictMonoOn.injOn (Ioo_subset_Icc_self hx.1)
      (Ioo_subset_Icc_self hNA) (by linarith [hx.2.2]))
  have hy_deriv : HasDerivAt y (-gA' NA / gB' NB) NA := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hA_slope : Tendsto (fun x => (gA x - gA NA) / (x - NA)) (𝓝[≠] NA) (𝓝 (gA' NA)) := by
      simpa [slope_fun_def_field] using (hgA.hasDerivAt_of_mem_Ioo hNA).tendsto_slope
    have hy_tend : Tendsto y (𝓝[≠] NA) (𝓝[≠] NB) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [hyNA] using ((hy_cont.continuousWithinAt (Ioo_subset_Icc_self hNA_ab)).continuousAt
        (Icc_mem_nhds hNA_ab.1 hNA_ab.2)).tendsto.mono_left nhdsWithin_le_nhds, hy_ne⟩
    have hB_slope : Tendsto (fun x => (gB (y x) - gB NB) / (y x - NB)) (𝓝[≠] NA) (𝓝 (gB' NB)) :=
      (by simpa [slope_fun_def_field] using (hgB.hasDerivAt_of_mem_Ioo hNB).tendsto_slope :
        Tendsto (fun u => (gB u - gB NB) / (u - NB)) (𝓝[≠] NB) (𝓝 (gB' NB))).comp hy_tend
    refine (hA_slope.neg.div hB_slope hgB'_pos.ne').congr' ?_
    filter_upwards [nhdsWithin_le_nhds hy_spec_nhds, hy_ne, self_mem_nhdsWithin]
      with x hx hy_x_ne hne
    have hB_ne : gB (y x) - gB NB ≠ 0 := sub_ne_zero.mpr fun h =>
      hy_x_ne (hgB.strictMonoOn.injOn hx.2.1 (Ioo_subset_Icc_self hNB) h)
    rw [slope_fun_def_field, hyNA]
    change -((gA x - gA NA) / (x - NA)) / ((gB (y x) - gB NB) / (y x - NB)) = (y x - NB) / (x - NA)
    field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hy_x_ne, hB_ne]; linarith [hx.2.2, hbal]
  have hf_min : IsLocalMin (fun x => weightedSteadyCost wA wB x (y x)) NA := by
    change ∀ᶠ x in 𝓝 NA, weightedSteadyCost wA wB NA (y NA) ≤ weightedSteadyCost wA wB x (y x)
    filter_upwards [hy_spec_nhds] with x hx
    simpa [hyNA] using hmin ((mem_feasibleOccupancySet_iff gA gB NcA NcB F x (y x)).mpr
      ⟨Ioo_subset_Icc_self hx.1, hx.2.1, hx.2.2⟩)
  have hf_deriv : HasDerivAt (fun x => weightedSteadyCost wA wB x (y x))
      (wA + wB * (-gA' NA / gB' NB)) NA := by
    simpa [weightedSteadyCost_apply] using (by simpa using (hasDerivAt_id NA).const_mul wA :
      HasDerivAt (fun x : ℝ => wA * x) wA NA).fun_add (hy_deriv.const_mul wB)
  have hmul := congrArg (· * gB' NB) (hf_min.hasDerivAt_eq_zero hf_deriv)
  simp only [zero_mul] at hmul; rw [satisfiesWeightedME_iff_cross_mul hgA'_pos.ne' hgB'_pos.ne']
  field_simp [hgB'_pos.ne'] at hmul; linarith
/-- Global strict optimality and uniqueness for `SatisfiesWeightedME`. -/
theorem strictMin_weightedSteadyCost_of_satisfiesWeightedME
    {gA gA' gB gB' : ℝ → ℝ} {NcA NcB F wA wB NA_opt NB_opt : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hwA : 0 < wA) (hwB : 0 < wB) (hNA : NA_opt ∈ Ico 0 NcA) (hNB : NB_opt ∈ Ico 0 NcB)
    (hbal : gA NA_opt + gB NB_opt = F) (hme : SatisfiesWeightedME gA' gB' wA wB NA_opt NB_opt) :
    IsMinOn (fun p => weightedSteadyCost wA wB p.1 p.2)
      (feasibleOccupancySet gA gB NcA NcB F) (NA_opt, NB_opt) ∧
      ∀ p ∈ feasibleOccupancySet gA gB NcA NcB F, p ≠ (NA_opt, NB_opt) →
        weightedSteadyCost wA wB NA_opt NB_opt < weightedSteadyCost wA wB p.1 p.2 := by
  have hstrict : ∀ p ∈ feasibleOccupancySet gA gB NcA NcB F, p ≠ (NA_opt, NB_opt) →
      weightedSteadyCost wA wB NA_opt NB_opt < weightedSteadyCost wA wB p.1 p.2 := by
    intro p hp hne
    rw [mem_feasibleOccupancySet_iff] at hp; rw [weightedSteadyCost_apply, weightedSteadyCost_apply]
    have hA'_pos := hgA.deriv_pos_of_mem_Ico hNA; have hB'_pos := hgB.deriv_pos_of_mem_Ico hNB
    change wA / gA' NA_opt = wB / gB' NB_opt at hme
    set lam : ℝ := (wA / gA' NA_opt + wB / gB' NB_opt) / 2
    have hlam_pos : 0 < lam := half_pos (add_pos (div_pos hwA hA'_pos) (div_pos hwB hB'_pos))
    have hsum_lt : (gA p.1 - gA NA_opt) + (gB p.2 - gB NB_opt) <
        gA' NA_opt * (p.1 - NA_opt) + gB' NB_opt * (p.2 - NB_opt) := by
      by_cases h1 : p.1 = NA_opt
      · exact add_lt_add_of_le_of_lt (hgA.sub_le_deriv_mul_sub (Ico_subset_Icc_self hNA) hp.1)
          (hgB.sub_lt_deriv_mul_sub (Ico_subset_Icc_self hNB) hp.2.1
            (fun h2 => hne (Prod.ext h1 h2.symm)))
      · exact add_lt_add_of_lt_of_le (hgA.sub_lt_deriv_mul_sub (Ico_subset_Icc_self hNA) hp.1
          (Ne.symm h1)) (hgB.sub_le_deriv_mul_sub (Ico_subset_Icc_self hNB) hp.2.1)
    rw [show (gA p.1 - gA NA_opt) + (gB p.2 - gB NB_opt) = 0 by linarith [hp.2.2]] at hsum_lt
    have hmul := mul_lt_mul_of_pos_left hsum_lt hlam_pos; rw [mul_zero] at hmul
    have hwA_eq : lam * gA' NA_opt = wA := by
      rw [show lam = wA / gA' NA_opt by dsimp [lam]; linarith [hme]]
      exact div_mul_cancel₀ wA hA'_pos.ne'
    have hwB_eq : lam * gB' NB_opt = wB := by
      rw [show lam = wB / gB' NB_opt by dsimp [lam]; linarith [hme]]
      exact div_mul_cancel₀ wB hB'_pos.ne'
    have hlin : lam * (gA' NA_opt * (p.1 - NA_opt) + gB' NB_opt * (p.2 - NB_opt)) =
        (wA * p.1 + wB * p.2) - (wA * NA_opt + wB * NB_opt) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, hwA_eq, hwB_eq]; ring
    linarith
  exact ⟨fun p hp => by rcases eq_or_ne p (NA_opt, NB_opt) with rfl | hne <;>
    [exact le_rfl; exact (hstrict p hp hne).le], hstrict⟩
/-- Uniqueness of solutions to mass balance plus `SatisfiesWeightedME` on `[0, NcA) × [0, NcB)`. -/
theorem eq_of_satisfiesWeightedME {gA gA' gB gB' : ℝ → ℝ} {NcA NcB F wA wB NA₁ NB₁ NA₂ NB₂ : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hwA : 0 < wA) (hwB : 0 < wB) (hNA₁ : NA₁ ∈ Ico 0 NcA) (hNB₁ : NB₁ ∈ Ico 0 NcB)
    (hbal₁ : gA NA₁ + gB NB₁ = F) (hme₁ : SatisfiesWeightedME gA' gB' wA wB NA₁ NB₁)
    (hNA₂ : NA₂ ∈ Ico 0 NcA) (hNB₂ : NB₂ ∈ Ico 0 NcB)
    (hbal₂ : gA NA₂ + gB NB₂ = F) (hme₂ : SatisfiesWeightedME gA' gB' wA wB NA₂ NB₂) :
    NA₁ = NA₂ ∧ NB₁ = NB₂ := by
  by_contra hne
  have hne_pair : (NA₂, NB₂) ≠ (NA₁, NB₁) := fun h =>
    hne ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have h1 := (strictMin_weightedSteadyCost_of_satisfiesWeightedME hgA hgB hwA hwB hNA₁ hNB₁
    hbal₁ hme₁).2 (NA₂, NB₂) ((mem_feasibleOccupancySet_iff gA gB NcA NcB F NA₂ NB₂).mpr
      ⟨Ico_subset_Icc_self hNA₂, Ico_subset_Icc_self hNB₂, hbal₂⟩) hne_pair
  have h2 := (strictMin_weightedSteadyCost_of_satisfiesWeightedME hgA hgB hwA hwB hNA₂ hNB₂
    hbal₂ hme₂).2 (NA₁, NB₁) ((mem_feasibleOccupancySet_iff gA gB NcA NcB F NA₁ NB₁).mpr
      ⟨Ico_subset_Icc_self hNA₁, Ico_subset_Icc_self hNB₁, hbal₁⟩) hne_pair.symm
  linarith
/-- General IVT existence and uniqueness of an interior weighted marginal-equality solution. -/
theorem existsUnique_weightedME_of_sign_change {gA gA' gB gB' : ℝ → ℝ}
    {NcA NcB a b NBa NBb F wA wB : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (ha : a ∈ Icc 0 NcA) (hb : b ∈ Icc 0 NcA) (hab : a < b)
    (hNBa : NBa ∈ Icc 0 NcB) (hNBb : NBb ∈ Icc 0 NcB)
    (hbal_a : gA a + gB NBa = F) (hbal_b : gA b + gB NBb = F) (hwA : 0 < wA) (hwB : 0 < wB)
    (hsign_a : wA * gB' NBa < wB * gA' a) (hsign_b : wB * gA' b < wA * gB' NBb) :
    ∃ NA NB, NA ∈ Ioo a b ∧ NB ∈ Ioo NBb NBa ∧
      gA NA + gB NB = F ∧ SatisfiesWeightedME gA' gB' wA wB NA NB ∧
      (∀ NA' NB', NA' ∈ Ico 0 NcA → NB' ∈ Ico 0 NcB →
        gA NA' + gB NB' = F → SatisfiesWeightedME gA' gB' wA wB NA' NB' →
        NA' = NA ∧ NB' = NB) := by
  have hgA_ab := hgA.strictMonoOn ha hb hab
  obtain ⟨y, hy_spec, hy_a, hy_b, hy_cont⟩ := exists_implicit_bal_continuousOn hgA hgB
    ha hb hab.le hNBa hNBb
    ((hgB.strictMonoOn.lt_iff_lt hNBb hNBa).mp (by linarith)).le hbal_a hbal_b
  let H : ℝ → ℝ := fun x => wB * gA' x - wA * gB' (y x)
  obtain ⟨NA, hNA_mem, hNA_eq⟩ := intermediate_value_Icc' hab.le
    ((continuousOn_const.mul (hgA.deriv_continuousOn.mono (Icc_subset_Icc ha.1 hb.2))).sub
      (continuousOn_const.mul (hgB.deriv_continuousOn.comp hy_cont fun x hx =>
        ⟨hNBb.1.trans (hy_spec x hx).1.1, (hy_spec x hx).1.2.trans hNBa.2⟩)))
    (show (0 : ℝ) ∈ Icc (H b) (H a) from ⟨by simp [H, hy_b]; linarith, by simp [H, hy_a]; linarith⟩)
  have hNA_ne_a : NA ≠ a := by rintro rfl; simp [hy_a] at hNA_eq; linarith
  have hNA_ne_b : NA ≠ b := by rintro rfl; simp [hy_b] at hNA_eq; linarith
  have hNA_Ioo : NA ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hNA_mem.1 hNA_ne_a.symm, lt_of_le_of_ne hNA_mem.2 hNA_ne_b⟩
  have hsp := hy_spec NA hNA_mem
  have hNA_icc : NA ∈ Icc 0 NcA := ⟨ha.1.trans hNA_mem.1, hNA_mem.2.trans hb.2⟩
  have hNB_Ioo : y NA ∈ Ioo NBb NBa :=
    ⟨lt_of_le_of_ne hsp.1.1 (fun h => hNA_ne_b (hgA.strictMonoOn.injOn hNA_icc hb
      (by rw [← h] at hsp; linarith [hsp.2]))),
     lt_of_le_of_ne hsp.1.2 (fun h => hNA_ne_a (hgA.strictMonoOn.injOn hNA_icc ha
      (by rw [h] at hsp; linarith [hsp.2])))⟩
  have hNA_Ico : NA ∈ Ico 0 NcA := ⟨ha.1.trans hNA_Ioo.1.le, hNA_Ioo.2.trans_le hb.2⟩
  have hNB_Ico : y NA ∈ Ico 0 NcB := ⟨hNBb.1.trans hNB_Ioo.1.le, hNB_Ioo.2.trans_le hNBa.2⟩
  have hme : SatisfiesWeightedME gA' gB' wA wB NA (y NA) := by
    rw [satisfiesWeightedME_iff_cross_mul (hgA.deriv_pos_of_mem_Ico hNA_Ico).ne'
      (hgB.deriv_pos_of_mem_Ico hNB_Ico).ne']
    change wB * gA' NA - wA * gB' (y NA) = 0 at hNA_eq; linarith
  exact ⟨NA, y NA, hNA_Ioo, hNB_Ioo, hsp.2, hme, fun NA' NB' hNA' hNB' hbal' hme' =>
    eq_of_satisfiesWeightedME hgA hgB hwA hwB hNA' hNB' hbal' hme' hNA_Ico hNB_Ico hsp.2 hme⟩
/-- High-demand existence and uniqueness of an interior weighted marginal-equality solution. -/
theorem existsUnique_weightedME_of_highDemand {gA gA' gB gB' : ℝ → ℝ} {NcA NcB F wA wB : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hcritA : gA' NcA = 0) (hcritB : gB' NcB = 0) (hwA : 0 < wA) (hwB : 0 < wB)
    (hF_A : gA 0 + gB NcB < F) (hF_B : gA NcA + gB 0 < F) (hF_hi : F < gA NcA + gB NcB) :
    ∃ NA NB, NA ∈ Ioo 0 NcA ∧ NB ∈ Ioo 0 NcB ∧
      gA NA + gB NB = F ∧ SatisfiesWeightedME gA' gB' wA wB NA NB ∧
      (∀ NA' NB', NA' ∈ Ico 0 NcA → NB' ∈ Ico 0 NcB →
        gA NA' + gB NB' = F → SatisfiesWeightedME gA' gB' wA wB NA' NB' →
        NA' = NA ∧ NB' = NB) := by
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc hgA.nc_pos.le hgA.continuousOn
    (show F - gB NcB ∈ Icc (gA 0) (gA NcA) by constructor <;> linarith)
  have ha_Ioo : a ∈ Ioo 0 NcA := ⟨lt_of_le_of_ne ha_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne ha_mem.2 (by rintro rfl; linarith)⟩
  obtain ⟨NBb, hNBb_mem, hNBb_eq⟩ := intermediate_value_Icc hgB.nc_pos.le hgB.continuousOn
    (show F - gA NcA ∈ Icc (gB 0) (gB NcB) by constructor <;> linarith)
  have hNBb_Ioo : NBb ∈ Ioo 0 NcB := ⟨lt_of_le_of_ne hNBb_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hNBb_mem.2 (by rintro rfl; linarith)⟩
  obtain ⟨NA, NB, hNA_ab, hNB_ab, hbal, hme, huniq⟩ := existsUnique_weightedME_of_sign_change
    (F := F) hgA hgB ha_mem ⟨hgA.nc_pos.le, le_rfl⟩ ha_Ioo.2 ⟨hgB.nc_pos.le, le_rfl⟩ hNBb_mem
    (by linarith) (by linarith) hwA hwB
    (by rw [hcritB, mul_zero]
        exact mul_pos hwB (hgA.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self ha_Ioo)))
    (by rw [hcritA, mul_zero]
        exact mul_pos hwA (hgB.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNBb_Ioo)))
  exact ⟨NA, NB, ⟨ha_Ioo.1.trans hNA_ab.1, hNA_ab.2⟩,
    ⟨hNBb_Ioo.1.trans hNB_ab.1, hNB_ab.2⟩, hbal, hme, huniq⟩
/-- Risk-neutral marginal-equality rule $g_A'(N_A^\ast) = g_B'(N_B^\ast)$. -/
def SatisfiesRiskNeutralME (gA' gB' : ℝ → ℝ) (NA NB : ℝ) : Prop := gA' NA = gB' NB
/-- Definitional unfolding of `SatisfiesRiskNeutralME`. -/
theorem satisfiesRiskNeutralME_def (gA' gB' : ℝ → ℝ) (NA NB : ℝ) :
    SatisfiesRiskNeutralME gA' gB' NA NB ↔ gA' NA = gB' NB := Iff.rfl
/-- Equivalence between `SatisfiesRiskNeutralME` and equal-weight `SatisfiesWeightedME`. -/
theorem satisfiesRiskNeutralME_iff_weightedME {gA' gB' : ℝ → ℝ} {NA NB : ℝ}
    (hA : gA' NA ≠ 0) (hB : gB' NB ≠ 0) :
    SatisfiesRiskNeutralME gA' gB' NA NB ↔ SatisfiesWeightedME gA' gB' 1 1 NA NB := by
  rw [satisfiesRiskNeutralME_def, satisfiesWeightedME_iff_cross_mul hA hB]; simp [eq_comm]
/-- First-order necessity for the risk-neutral total-occupancy problem. -/
theorem satisfiesRiskNeutralME_of_isMinOn_sum {gA gA' gB gB' : ℝ → ℝ} {NcA NcB F NA NB : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hNA : NA ∈ Ioo 0 NcA) (hNB : NB ∈ Ioo 0 NcB) (hbal : gA NA + gB NB = F)
    (hmin : IsMinOn (fun p => p.1 + p.2) (feasibleOccupancySet gA gB NcA NcB F) (NA, NB)) :
    SatisfiesRiskNeutralME gA' gB' NA NB :=
  (satisfiesRiskNeutralME_iff_weightedME (hgA.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNA)).ne'
    (hgB.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNB)).ne').mpr
    (satisfiesWeightedME_of_isMinOn hgA hgB hNA hNB hbal fun p hp => by
      simpa [weightedSteadyCost_apply] using hmin hp)
/-- Global strict optimality and uniqueness for `SatisfiesRiskNeutralME`. -/
theorem strictMin_sum_of_satisfiesRiskNeutralME {gA gA' gB gB' : ℝ → ℝ}
    {NcA NcB F NA_opt NB_opt : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hNA : NA_opt ∈ Ico 0 NcA) (hNB : NB_opt ∈ Ico 0 NcB)
    (hbal : gA NA_opt + gB NB_opt = F) (hme : SatisfiesRiskNeutralME gA' gB' NA_opt NB_opt) :
    IsMinOn (fun p => p.1 + p.2) (feasibleOccupancySet gA gB NcA NcB F) (NA_opt, NB_opt) ∧
      ∀ p ∈ feasibleOccupancySet gA gB NcA NcB F, p ≠ (NA_opt, NB_opt) →
        NA_opt + NB_opt < p.1 + p.2 := by
  have hmin := strictMin_weightedSteadyCost_of_satisfiesWeightedME hgA hgB zero_lt_one zero_lt_one
    hNA hNB hbal ((satisfiesRiskNeutralME_iff_weightedME (hgA.deriv_pos_of_mem_Ico hNA).ne'
      (hgB.deriv_pos_of_mem_Ico hNB).ne').mp hme)
  exact ⟨fun p hp => by simpa [weightedSteadyCost_apply] using hmin.1 hp,
    fun p hp hne => by simpa [weightedSteadyCost_apply] using hmin.2 p hp hne⟩
/-- Uniqueness of solutions to `gA NA + gB NB = F` and `gA' NA = gB' NB` on
`[0, NcA) × [0, NcB)`. -/
theorem eq_of_satisfiesRiskNeutralME {gA gA' gB gB' : ℝ → ℝ}
    {NcA NcB F NA₁ NB₁ NA₂ NB₂ : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hNA₁ : NA₁ ∈ Ico 0 NcA) (hNB₁ : NB₁ ∈ Ico 0 NcB)
    (hbal₁ : gA NA₁ + gB NB₁ = F) (hme₁ : SatisfiesRiskNeutralME gA' gB' NA₁ NB₁)
    (hNA₂ : NA₂ ∈ Ico 0 NcA) (hNB₂ : NB₂ ∈ Ico 0 NcB)
    (hbal₂ : gA NA₂ + gB NB₂ = F) (hme₂ : SatisfiesRiskNeutralME gA' gB' NA₂ NB₂) :
    NA₁ = NA₂ ∧ NB₁ = NB₂ :=
  eq_of_satisfiesWeightedME hgA hgB zero_lt_one zero_lt_one hNA₁ hNB₁ hbal₁
    ((satisfiesRiskNeutralME_iff_weightedME (hgA.deriv_pos_of_mem_Ico hNA₁).ne'
      (hgB.deriv_pos_of_mem_Ico hNB₁).ne').mp hme₁)
    hNA₂ hNB₂ hbal₂ ((satisfiesRiskNeutralME_iff_weightedME (hgA.deriv_pos_of_mem_Ico hNA₂).ne'
      (hgB.deriv_pos_of_mem_Ico hNB₂).ne').mp hme₂)
/-- Existence and uniqueness of an interior risk-neutral marginal-equality equilibrium under
high demand. -/
theorem existsUnique_riskNeutralME_of_highDemand {gA gA' gB gB' : ℝ → ℝ} {NcA NcB F : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hcritA : gA' NcA = 0) (hcritB : gB' NcB = 0)
    (hF_A : gA 0 + gB NcB < F) (hF_B : gA NcA + gB 0 < F) (hF_hi : F < gA NcA + gB NcB) :
    ∃ NA NB, NA ∈ Ioo 0 NcA ∧ NB ∈ Ioo 0 NcB ∧
      gA NA + gB NB = F ∧ SatisfiesRiskNeutralME gA' gB' NA NB ∧
      (∀ NA' NB', NA' ∈ Ico 0 NcA → NB' ∈ Ico 0 NcB →
        gA NA' + gB NB' = F → SatisfiesRiskNeutralME gA' gB' NA' NB' →
        NA' = NA ∧ NB' = NB) := by
  obtain ⟨NA, NB, hNA, hNB, hbal, hme, huniq⟩ := existsUnique_weightedME_of_highDemand hgA hgB
    hcritA hcritB zero_lt_one zero_lt_one hF_A hF_B hF_hi
  refine ⟨NA, NB, hNA, hNB, hbal, (satisfiesRiskNeutralME_iff_weightedME
    (hgA.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNA)).ne'
    (hgB.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNB)).ne').mpr hme,
    fun NA' NB' hNA' hNB' hbal' hme' => huniq NA' NB' hNA' hNB' hbal'
      ((satisfiesRiskNeutralME_iff_weightedME (hgA.deriv_pos_of_mem_Ico hNA').ne'
        (hgB.deriv_pos_of_mem_Ico hNB').ne').mp hme')⟩
private lemma greenshields4_weighted_sol {wA wB : ℝ} (hwA : 0 < wA) (hwB : 0 < wB) :
    let g := bathtubExpOutflow 1 (greenshieldsSpeed 4 4)
    let g' := greenshieldsOutflowDeriv 1 4 4
    let r := wA / wB; let NB := 2 - Real.sqrt (2 / (1 + r ^ 2))
    let NA := 2 - r * Real.sqrt (2 / (1 + r ^ 2))
    NA ∈ Ioo 0 2 ∧ NB ∈ Ioo 0 2 ∧ g NA + g NB = 6 ∧ SatisfiesWeightedME g' g' wA wB NA NB := by
  intro g g' r NB NA
  obtain ⟨_, hg, hg_eval, hg'_eval⟩ := greenshields4_props
  have hr_pos := div_pos hwA hwB; have hden_pos : 0 < 1 + r ^ 2 := by positivity
  set y := Real.sqrt (2 / (1 + r ^ 2)); set x := r * y
  have hy_sq : y ^ 2 = 2 / (1 + r ^ 2) := Real.sq_sqrt (div_pos two_pos hden_pos).le
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos two_pos hden_pos)
  have hx_pos := mul_pos hr_pos hy_pos
  have hx_sq : x ^ 2 = 2 * r ^ 2 / (1 + r ^ 2) := by dsimp [x]; rw [mul_pow, hy_sq]; ring
  have hy_lt2 : y < 2 := by
    have : y ^ 2 < 2 := by rw [hy_sq, div_lt_iff₀ hden_pos]; nlinarith [sq_pos_of_pos hr_pos]
    nlinarith [sq_nonneg y]
  have hx_lt2 : x < 2 := by
    nlinarith [show x ^ 2 < 2 by rw [hx_sq, div_lt_iff₀ hden_pos]; linarith, sq_nonneg x]
  have hNA_mem : NA ∈ Ioo (0 : ℝ) 2 := ⟨by dsimp [NA]; linarith, by dsimp [NA]; linarith⟩
  have hNB_mem : NB ∈ Ioo (0 : ℝ) 2 :=
    ⟨by dsimp [NB]; linarith, by dsimp [NB]; linarith [hy_pos]⟩
  refine ⟨hNA_mem, hNB_mem, ?_, ?_⟩
  · dsimp only [g]; rw [hg_eval, hg_eval, show 2 - NA = x by dsimp [NA]; ring,
      show 2 - NB = y by dsimp [NB]; ring]
    linarith [show x ^ 2 + y ^ 2 = 2 by rw [hx_sq, hy_sq]; field_simp [hden_pos.ne']; ring]
  · rw [satisfiesWeightedME_iff_cross_mul
      (hg.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNA_mem)).ne'
      (hg.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNB_mem)).ne', hg'_eval NA, hg'_eval NB,
      show 2 - NA = x by dsimp [NA]; ring, show 2 - NB = y by dsimp [NB]; ring]
    dsimp only [x, r]; field_simp [hwB.ne']
/-- Parametric counterexample refuting unconditional equivalence between minimizing
`riskNeutralSteadyCost` and minimizing `NA + NB`. -/
theorem exists_greenshields_riskNeutralSteadyCost_min_ne_sum_min
    {cT cS αA αB γA γB : ℝ} (hcT : 0 < cT) (hcS : 0 < cS) (hαB : 0 ≤ αB) (hα : αB < αA)
    (hγA : 0 < γA) (hγB : 0 < γB) :
    let V := greenshieldsSpeed 4 4; let g := bathtubExpOutflow 1 V
    let S := feasibleOccupancySet g g 2 2 6
    ∃ NA0 NB0 NA_opt NB_opt : ℝ,
      IsRegularSpeedDensity V 4 0 4 ∧ (NA0, NB0) ∈ S ∧ (NA_opt, NB_opt) ∈ S ∧
      (IsMinOn (fun p => p.1 + p.2) S (NA0, NB0) ∧
        ∀ p ∈ S, p ≠ (NA0, NB0) → NA0 + NB0 < p.1 + p.2) ∧
      (IsMinOn (fun p => riskNeutralSteadyCost cT cS αA αB γA γB p.1 p.2) S (NA_opt, NB_opt) ∧
        ∀ p ∈ S, p ≠ (NA_opt, NB_opt) →
          riskNeutralSteadyCost cT cS αA αB γA γB NA_opt NB_opt <
            riskNeutralSteadyCost cT cS αA αB γA γB p.1 p.2) ∧
      (NA_opt, NB_opt) ≠ (NA0, NB0) ∧
      riskNeutralSteadyCost cT cS αA αB γA γB NA_opt NB_opt <
        riskNeutralSteadyCost cT cS αA αB γA γB NA0 NB0 ∧ NA0 + NB0 < NA_opt + NB_opt := by
  intro V g S
  obtain ⟨hreg, hg, hg_eval, _⟩ := greenshields4_props
  have hγ := add_pos hγA hγB
  let wA : ℝ := cT + cS * αA / (γA + γB); let wB : ℝ := cT + cS * αB / (γA + γB)
  have hwB : 0 < wB := by positivity
  have hw_lt : wB < wA := by
    dsimp [wA, wB]; linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hα hcS) hγ]
  obtain ⟨hNA_mem, hNB_mem, hbal_opt, hme_opt⟩ := greenshields4_weighted_sol (hwB.trans hw_lt) hwB
  set r := wA / wB; set NA_opt := 2 - r * Real.sqrt (2 / (1 + r ^ 2))
  set NB_opt := 2 - Real.sqrt (2 / (1 + r ^ 2))
  have hbal0 : g 1 + g 1 = 6 := by dsimp only [g, V]; rw [hg_eval 1]; norm_num
  have hmin0 := strictMin_sum_of_satisfiesRiskNeutralME hg hg ⟨zero_le_one, by norm_num⟩
    ⟨zero_le_one, by norm_num⟩ hbal0 rfl
  have hmin_w := strictMin_weightedSteadyCost_of_satisfiesWeightedME hg hg (hwB.trans hw_lt) hwB
    (Ioo_subset_Ico_self hNA_mem) (Ioo_subset_Ico_self hNB_mem) hbal_opt hme_opt
  have hS0 : (1, 1) ∈ S := (mem_feasibleOccupancySet_iff g g 2 2 6 1 1).mpr
    ⟨⟨zero_le_one, by norm_num⟩, ⟨zero_le_one, by norm_num⟩, hbal0⟩
  have hS_opt : (NA_opt, NB_opt) ∈ S := (mem_feasibleOccupancySet_iff g g 2 2 6 NA_opt NB_opt).mpr
    ⟨Ioo_subset_Icc_self hNA_mem, Ioo_subset_Icc_self hNB_mem, hbal_opt⟩
  have hne : (NA_opt, NB_opt) ≠ (1, 1) := fun h => ((one_lt_div hwB).mpr hw_lt).ne'
    (mul_right_cancel₀ (Real.sqrt_pos.mpr (div_pos two_pos (by positivity : 0 < 1 + r ^ 2))).ne'
      (by have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp [NA_opt, NB_opt] at *
          linarith))
  have hmin_opt : IsMinOn (fun p => riskNeutralSteadyCost cT cS αA αB γA γB p.1 p.2)
      S (NA_opt, NB_opt) ∧ ∀ p ∈ S, p ≠ (NA_opt, NB_opt) →
        riskNeutralSteadyCost cT cS αA αB γA γB NA_opt NB_opt <
          riskNeutralSteadyCost cT cS αA αB γA γB p.1 p.2 :=
    ⟨fun p hp => by simp_rw [Set.mem_ofPred_eq, riskNeutralSteadyCost_eq_linear]; exact hmin_w.1 hp,
      fun p hp hne => by simp_rw [riskNeutralSteadyCost_eq_linear]; exact hmin_w.2 p hp hne⟩
  exact ⟨1, 1, NA_opt, NB_opt, hreg, hS0, hS_opt, hmin0, hmin_opt, hne,
    hmin_opt.2 (1, 1) hS0 hne.symm, hmin0.2 (NA_opt, NB_opt) hS_opt hne⟩
/-- Copenhagen Table 2 parameter-ratio specialization (`αA = 1.5e-4`, `αB = 0.5e-4`,
`γA = 1.2`, `γB = 1.0`, `cT = 1`, `cS = 4000`) refuting equivalence with `NA + NB`. -/
theorem exists_copenhagen_riskNeutralSteadyCost_min_ne_sum_min :
    let V := greenshieldsSpeed 4 4; let g := bathtubExpOutflow 1 V
    let S := feasibleOccupancySet g g 2 2 6
    let cT : ℝ := 1; let cS : ℝ := 4000
    let αA : ℝ := 15 / 100000; let αB : ℝ := 5 / 100000; let γA : ℝ := 12 / 10; let γB : ℝ := 1
    ∃ NA0 NB0 NA_opt NB_opt : ℝ,
      IsRegularSpeedDensity V 4 0 4 ∧ (NA0, NB0) ∈ S ∧ (NA_opt, NB_opt) ∈ S ∧
      IsMinOn (fun p => p.1 + p.2) S (NA0, NB0) ∧
      IsMinOn (fun p => riskNeutralSteadyCost cT cS αA αB γA γB p.1 p.2) S (NA_opt, NB_opt) ∧
      (NA_opt, NB_opt) ≠ (NA0, NB0) ∧
      riskNeutralSteadyCost cT cS αA αB γA γB NA_opt NB_opt <
        riskNeutralSteadyCost cT cS αA αB γA γB NA0 NB0 ∧ NA0 + NB0 < NA_opt + NB_opt := by
  intro V g S cT cS αA αB γA γB
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_greenshields_riskNeutralSteadyCost_min_ne_sum_min (cT := cT) (cS := cS) (αA := αA)
      (αB := αB) (γA := γA) (γB := γB) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ⟨a, b, c, d, h1, h2, h3, h4.1, h5.1, h6, h7, h8⟩

/-! ### 4. Linear Hawkes Variance Surcharge, Exact Cluster Moments, and `(ME_θ)` -/

/-- Exponential Hawkes reproduction kernel $\varphi(t) = \beta e^{-\gamma t}$ on $[0, \infty)$. -/
def hawkesExpKernel (β γ t : ℝ) : ℝ := if 0 ≤ t then β * Real.exp (-γ * t) else 0
/-- Definitional unfolding of `hawkesExpKernel`. -/
theorem hawkesExpKernel_def (β γ t : ℝ) :
    hawkesExpKernel β γ t = if 0 ≤ t then β * Real.exp (-γ * t) else 0 := rfl
/-- Evaluation of `hawkesExpKernel` on `[0, ∞)`. -/
theorem hawkesExpKernel_of_nonneg (β γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hawkesExpKernel β γ t = β * Real.exp (-γ * t) := by simp [hawkesExpKernel_def, ht]
/-- Exact $L^1$ branching ratio $\int_0^\infty \beta e^{-\gamma t}\,dt = \beta / \gamma$. -/
theorem integral_hawkesExpKernel {β γ : ℝ} (hγ : 0 < γ) :
    ∫ t in Ici (0 : ℝ), hawkesExpKernel β γ t = β / γ := by
  have hcongr : ∫ t in Ici (0 : ℝ), hawkesExpKernel β γ t =
      ∫ t in Ioi (0 : ℝ), β * Real.exp (-γ * t) := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      hawkesExpKernel_of_nonneg β γ (mem_Ioi.mp ht).le
  rw [hcongr, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0]
  simp only [mul_zero, Real.exp_zero]; ring
private lemma hawkesExpKernel_setup {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) :
    Measurable (hawkesExpKernel β γ) ∧ (∀ t ≥ 0, 0 ≤ hawkesExpKernel β γ t) ∧
      IntegrableOn (hawkesExpKernel β γ) (Ici 0) ∧
      ∫ t in Ici (0 : ℝ), hawkesExpKernel β γ t < 1 := by
  have hγ := hβ.trans_lt hβγ
  have hm : Measurable (hawkesExpKernel β γ) := by
    change Measurable (fun t => if 0 ≤ t then β * Real.exp (-γ * t) else 0)
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hint_oi : IntegrableOn (fun t => β * Real.exp (-γ * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).const_mul β
  exact ⟨hm, fun t ht => by
      rw [hawkesExpKernel_of_nonneg β γ ht]; exact mul_nonneg hβ (Real.exp_pos _).le,
    (hint_oi.congr_set_ae Ioi_ae_eq_Ici.symm).congr_fun
      (fun t ht => (hawkesExpKernel_of_nonneg β γ (mem_Ici.mp ht)).symm) measurableSet_Ici,
    by rw [integral_hawkesExpKernel hγ]; exact (div_lt_one hγ).mpr hβγ⟩
/-- Exact subcritical Hawkes cluster-size mean $\mathbb{E}[S] = \gamma / (\gamma - \beta)$. -/
theorem integral_clusterSize_hawkesExpKernel {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) :
    ∫ ω, clusterSize ω ∂hawkesClusterLaw (hawkesExpKernel β γ) = γ / (γ - β) := by
  have hγ := hβ.trans_lt hβγ; obtain ⟨hm, hnn, hint, hlt⟩ := hawkesExpKernel_setup hβ hβγ
  rw [integral_clusterSize hm hnn hint hlt, integral_hawkesExpKernel hγ]
  field_simp [hγ.ne', (sub_pos.mpr hβγ).ne']
/-- Exact subcritical Hawkes cluster-size second moment $(\gamma / (\gamma - \beta))^3$. -/
theorem integral_sq_clusterSize_hawkesExpKernel {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) :
    ∫ ω, clusterSize ω ^ 2 ∂hawkesClusterLaw (hawkesExpKernel β γ) = (γ / (γ - β)) ^ 3 := by
  have hγ := hβ.trans_lt hβγ; obtain ⟨hm, hnn, hint, hlt⟩ := hawkesExpKernel_setup hβ hβγ
  rw [integral_sq_clusterSize hm hnn hint hlt, integral_hawkesExpKernel hγ]
  field_simp [hγ.ne', (sub_pos.mpr hβγ).ne']
/-- Stationary mean intensity $\gamma (\alpha N + \eta |v_A - v_B|) / (\gamma - \beta)$. -/
def stationaryHawkesMeanRate (α β γ η N vA vB : ℝ) : ℝ :=
  γ * (α * N + η * |vA - vB|) / (γ - β)
/-- Definitional unfolding of `stationaryHawkesMeanRate`. -/
theorem stationaryHawkesMeanRate_def (α β γ η N vA vB : ℝ) :
    stationaryHawkesMeanRate α β γ η N vA vB = γ * (α * N + η * |vA - vB|) / (γ - β) := rfl
/-- Pointwise evaluation of `stationaryHawkesMeanRate`. -/
@[simp, grind =] theorem stationaryHawkesMeanRate_apply (α β γ η N vA vB : ℝ) :
    stationaryHawkesMeanRate α β γ η N vA vB = γ * (α * N + η * |vA - vB|) / (γ - β) := rfl
/-- Fixed-point balance for `stationaryHawkesMeanRate`. -/
theorem stationaryHawkesMeanRate_eq_balance {α β γ η N vA vB : ℝ} (hβγ : β < γ) :
    -γ * (stationaryHawkesMeanRate α β γ η N vA vB - α * N - η * |vA - vB|) +
      β * stationaryHawkesMeanRate α β γ η N vA vB = 0 := by
  rw [stationaryHawkesMeanRate_apply]; field_simp [(sub_pos.mpr hβγ).ne']; ring
/-- Hawkes steady-state variance surcharge coefficient $\sigma_r = \alpha_r (\gamma + \beta_r)$. -/
def hawkesVarCoeff (α γ β : ℝ) : ℝ := α * (γ + β)
/-- Definitional unfolding of `hawkesVarCoeff`. -/
theorem hawkesVarCoeff_def (α γ β : ℝ) : hawkesVarCoeff α γ β = α * (γ + β) := rfl
/-- Pointwise evaluation of `hawkesVarCoeff`. -/
@[simp, grind =] theorem hawkesVarCoeff_apply (α γ β : ℝ) :
    hawkesVarCoeff α γ β = α * (γ + β) := rfl
/-- Nonnegativity of `hawkesVarCoeff`. -/
theorem hawkesVarCoeff_nonneg {α γ β : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) :
    0 ≤ hawkesVarCoeff α γ β := mul_nonneg hα (add_nonneg hγ hβ)
/-- Risk-averse marginal occupancy weight $w_r(\theta) = c_T + \theta \sigma_r / \gamma^2$. -/
def riskAverseWeight (cT θ σ γ : ℝ) : ℝ := cT + θ * σ / γ ^ 2
/-- Definitional unfolding of `riskAverseWeight`. -/
theorem riskAverseWeight_def (cT θ σ γ : ℝ) :
    riskAverseWeight cT θ σ γ = cT + θ * σ / γ ^ 2 := rfl
/-- Pointwise evaluation of `riskAverseWeight`. -/
@[simp, grind =] theorem riskAverseWeight_apply (cT θ σ γ : ℝ) :
    riskAverseWeight cT θ σ γ = cT + θ * σ / γ ^ 2 := rfl
/-- At `θ = 0`, `riskAverseWeight` reduces to `cT`. -/
theorem riskAverseWeight_zero_theta (cT σ γ : ℝ) : riskAverseWeight cT 0 σ γ = cT := by
  simp [riskAverseWeight_apply]
/-- Positivity of `riskAverseWeight` for `0 < cT`, `0 ≤ θ`, and `0 ≤ σ`. -/
theorem riskAverseWeight_pos {cT θ σ γ : ℝ} (hcT : 0 < cT) (hθ : 0 ≤ θ) (hσ : 0 ≤ σ) :
    0 < riskAverseWeight cT θ σ γ := by
  rw [riskAverseWeight_apply]; linarith [div_nonneg (mul_nonneg hθ hσ) (sq_nonneg γ)]
/-- Risk-averse steady-state objective $\bar J(\theta)$. -/
def riskAverseSteadyCost (cT θ γ σA σB NA NB : ℝ) : ℝ :=
  riskAverseWeight cT θ σA γ * NA + riskAverseWeight cT θ σB γ * NB
/-- Definitional unfolding of `riskAverseSteadyCost`. -/
theorem riskAverseSteadyCost_def (cT θ γ σA σB NA NB : ℝ) :
    riskAverseSteadyCost cT θ γ σA σB NA NB =
      riskAverseWeight cT θ σA γ * NA + riskAverseWeight cT θ σB γ * NB := rfl
/-- Pointwise evaluation of `riskAverseSteadyCost`. -/
@[simp, grind =] theorem riskAverseSteadyCost_apply (cT θ γ σA σB NA NB : ℝ) :
    riskAverseSteadyCost cT θ γ σA σB NA NB =
      (cT + θ * σA / γ ^ 2) * NA + (cT + θ * σB / γ ^ 2) * NB := rfl
/-- Modified risk-averse marginal-equality condition. -/
def SatisfiesRiskAverseME (gA' gB' : ℝ → ℝ) (cT θ γ σA σB NA NB : ℝ) : Prop :=
  riskAverseWeight cT θ σA γ / gA' NA = riskAverseWeight cT θ σB γ / gB' NB
/-- Definitional unfolding of `SatisfiesRiskAverseME`. -/
theorem satisfiesRiskAverseME_def (gA' gB' : ℝ → ℝ) (cT θ γ σA σB NA NB : ℝ) :
    SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NA NB ↔
      riskAverseWeight cT θ σA γ / gA' NA = riskAverseWeight cT θ σB γ / gB' NB := Iff.rfl
/-- Cross-multiplied equivalence for `SatisfiesRiskAverseME` when marginal discharges
are nonzero. -/
theorem satisfiesRiskAverseME_iff_cross_mul {gA' gB' : ℝ → ℝ} {cT θ γ σA σB NA NB : ℝ}
    (hA : gA' NA ≠ 0) (hB : gB' NB ≠ 0) : SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NA NB ↔
      riskAverseWeight cT θ σA γ * gB' NB = riskAverseWeight cT θ σB γ * gA' NA :=
  satisfiesWeightedME_iff_cross_mul hA hB
/-- At `θ = 0` (`cT ≠ 0`), `SatisfiesRiskAverseME` reduces to `SatisfiesRiskNeutralME`. -/
theorem satisfiesRiskAverseME_zero_theta {gA' gB' : ℝ → ℝ} {cT γ σA σB NA NB : ℝ}
    (hcT : cT ≠ 0) (hA : gA' NA ≠ 0) (hB : gB' NB ≠ 0) :
    SatisfiesRiskAverseME gA' gB' cT 0 γ σA σB NA NB ↔ SatisfiesRiskNeutralME gA' gB' NA NB := by
  rw [satisfiesRiskAverseME_iff_cross_mul hA hB, riskAverseWeight_zero_theta,
    riskAverseWeight_zero_theta, satisfiesRiskNeutralME_def]
  exact ⟨fun h => (mul_left_cancel₀ hcT h).symm, fun h => by rw [h]⟩
/-- First-order necessity for minimizing `riskAverseSteadyCost` on an interior feasible point. -/
theorem satisfiesRiskAverseME_of_isMinOn {gA gA' gB gB' : ℝ → ℝ} {NcA NcB F cT θ γ σA σB NA NB : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hNA : NA ∈ Ioo 0 NcA) (hNB : NB ∈ Ioo 0 NcB) (hbal : gA NA + gB NB = F)
    (hmin : IsMinOn (fun p => riskAverseSteadyCost cT θ γ σA σB p.1 p.2)
      (feasibleOccupancySet gA gB NcA NcB F) (NA, NB)) :
    SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NA NB :=
  satisfiesWeightedME_of_isMinOn hgA hgB hNA hNB hbal hmin
/-- Global strict optimality and uniqueness for `SatisfiesRiskAverseME`. -/
theorem strictMin_riskAverseSteadyCost_of_satisfiesRiskAverseME
    {gA gA' gB gB' : ℝ → ℝ} {NcA NcB F cT θ γ σA σB NA_opt NB_opt : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hcT : 0 < cT) (hθ : 0 ≤ θ) (hσA : 0 ≤ σA) (hσB : 0 ≤ σB) (hNA : NA_opt ∈ Ico 0 NcA)
    (hNB : NB_opt ∈ Ico 0 NcB) (hbal : gA NA_opt + gB NB_opt = F)
    (hme : SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NA_opt NB_opt) :
    IsMinOn (fun p => riskAverseSteadyCost cT θ γ σA σB p.1 p.2)
      (feasibleOccupancySet gA gB NcA NcB F) (NA_opt, NB_opt) ∧
      ∀ p ∈ feasibleOccupancySet gA gB NcA NcB F, p ≠ (NA_opt, NB_opt) →
        riskAverseSteadyCost cT θ γ σA σB NA_opt NB_opt <
          riskAverseSteadyCost cT θ γ σA σB p.1 p.2 :=
  strictMin_weightedSteadyCost_of_satisfiesWeightedME hgA hgB
    (riskAverseWeight_pos hcT hθ hσA) (riskAverseWeight_pos hcT hθ hσB) hNA hNB hbal hme
/-- Uniqueness of solutions to mass balance and `SatisfiesRiskAverseME` on
`[0, NcA) × [0, NcB)`. -/
theorem eq_of_satisfiesRiskAverseME {gA gA' gB gB' : ℝ → ℝ}
    {NcA NcB F cT θ γ σA σB NA₁ NB₁ NA₂ NB₂ : ℝ} (hgA : IsUncongestedDischarge gA gA' NcA)
    (hgB : IsUncongestedDischarge gB gB' NcB) (hcT : 0 < cT) (hθ : 0 ≤ θ) (hσA : 0 ≤ σA)
    (hσB : 0 ≤ σB) (hNA₁ : NA₁ ∈ Ico 0 NcA) (hNB₁ : NB₁ ∈ Ico 0 NcB) (hbal₁ : gA NA₁ + gB NB₁ = F)
    (hme₁ : SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NA₁ NB₁) (hNA₂ : NA₂ ∈ Ico 0 NcA)
    (hNB₂ : NB₂ ∈ Ico 0 NcB) (hbal₂ : gA NA₂ + gB NB₂ = F)
    (hme₂ : SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NA₂ NB₂) : NA₁ = NA₂ ∧ NB₁ = NB₂ :=
  eq_of_satisfiesWeightedME hgA hgB (riskAverseWeight_pos hcT hθ hσA)
    (riskAverseWeight_pos hcT hθ hσB) hNA₁ hNB₁ hbal₁ hme₁ hNA₂ hNB₂ hbal₂ hme₂
/-- Existence and uniqueness of an interior risk-averse marginal-equality equilibrium under
high demand. -/
theorem existsUnique_riskAverseME_of_highDemand {gA gA' gB gB' : ℝ → ℝ} {NcA NcB F cT θ γ σA σB : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hcritA : gA' NcA = 0) (hcritB : gB' NcB = 0) (hcT : 0 < cT) (hθ : 0 ≤ θ) (hσA : 0 ≤ σA)
    (hσB : 0 ≤ σB) (hF_A : gA 0 + gB NcB < F) (hF_B : gA NcA + gB 0 < F)
    (hF_hi : F < gA NcA + gB NcB) : ∃ NA NB, NA ∈ Ioo 0 NcA ∧ NB ∈ Ioo 0 NcB ∧
      gA NA + gB NB = F ∧ SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NA NB ∧
      (∀ NA' NB', NA' ∈ Ico 0 NcA → NB' ∈ Ico 0 NcB →
        gA NA' + gB NB' = F → SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NA' NB' →
        NA' = NA ∧ NB' = NB) :=
  existsUnique_weightedME_of_highDemand hgA hgB hcritA hcritB
    (riskAverseWeight_pos hcT hθ hσA) (riskAverseWeight_pos hcT hθ hσB) hF_A hF_B hF_hi
/-! ### 5. Uniform Bias, Directional Bias, Threshold Switching, and First-Order Expansion -/
/-- Uniform bias (weak inequality): every feasible steady-state pair has total occupancy at least
`NA0 + NB0`. -/
theorem uniform_bias_total_occupancy_le {gA gA' gB gB' : ℝ → ℝ} {NcA NcB F NA0 NB0 NAθ NBθ : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hNA0 : NA0 ∈ Ico 0 NcA) (hNB0 : NB0 ∈ Ico 0 NcB)
    (hbal0 : gA NA0 + gB NB0 = F) (hme0 : SatisfiesRiskNeutralME gA' gB' NA0 NB0)
    (hNAθ : NAθ ∈ Icc 0 NcA) (hNBθ : NBθ ∈ Icc 0 NcB) (hbalθ : gA NAθ + gB NBθ = F) :
    NA0 + NB0 ≤ NAθ + NBθ :=
  (strictMin_sum_of_satisfiesRiskNeutralME hgA hgB hNA0 hNB0 hbal0 hme0).1
    ((mem_feasibleOccupancySet_iff gA gB NcA NcB F NAθ NBθ).mpr ⟨hNAθ, hNBθ, hbalθ⟩)
/-- Uniform bias (strict inequality): when `0 < θ` and `σA ≠ σB`, the risk-averse equilibrium has
strictly larger total occupancy than the risk-neutral equilibrium. -/
theorem uniform_bias_total_occupancy_lt {gA gA' gB gB' : ℝ → ℝ}
    {NcA NcB F cT θ γ σA σB NA0 NB0 NAθ NBθ : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hθ : 0 < θ) (hγ : 0 < γ) (hσ : σA ≠ σB)
    (hNA0 : NA0 ∈ Ico 0 NcA) (hNB0 : NB0 ∈ Ico 0 NcB)
    (hbal0 : gA NA0 + gB NB0 = F) (hme0 : SatisfiesRiskNeutralME gA' gB' NA0 NB0)
    (hNAθ : NAθ ∈ Ico 0 NcA) (hNBθ : NBθ ∈ Ico 0 NcB)
    (hbalθ : gA NAθ + gB NBθ = F) (hmeθ : SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NAθ NBθ) :
    NA0 + NB0 < NAθ + NBθ := by
  refine (strictMin_sum_of_satisfiesRiskNeutralME hgA hgB hNA0 hNB0 hbal0 hme0).2 (NAθ, NBθ)
    ((mem_feasibleOccupancySet_iff gA gB NcA NcB F NAθ NBθ).mpr
      ⟨Ico_subset_Icc_self hNAθ, Ico_subset_Icc_self hNBθ, hbalθ⟩) fun heq => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hA' := (hgA.deriv_pos_of_mem_Ico hNA0).ne'; have hB' := (hgB.deriv_pos_of_mem_Ico hNB0).ne'
  rw [satisfiesRiskAverseME_iff_cross_mul hA' hB', show gB' NBθ = gA' NAθ from hme0.symm] at hmeθ
  have hw := mul_right_cancel₀ hA' hmeθ; rw [riskAverseWeight_apply, riskAverseWeight_apply] at hw
  have hγ2 := pow_ne_zero 2 hγ.ne'
  have hmul := congrArg (· * γ ^ 2) (show θ * σA / γ ^ 2 = θ * σB / γ ^ 2 by linarith)
  rw [div_mul_cancel₀ _ hγ2, div_mul_cancel₀ _ hγ2] at hmul; exact hσ (mul_left_cancel₀ hθ.ne' hmul)
/-- Equality edge case for uniform bias: when `σA = σB` or `θ = 0`, the risk-averse equilibrium
coincides with the risk-neutral equilibrium. -/
theorem eq_riskNeutral_of_eq_sigma {gA gA' gB gB' : ℝ → ℝ}
    {NcA NcB F cT θ γ σA σB NA0 NB0 NAθ NBθ : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hcT : 0 < cT) (hθ : 0 ≤ θ) (hσA : 0 ≤ σA) (hσB : 0 ≤ σB) (heq : θ = 0 ∨ σA = σB)
    (hNA0 : NA0 ∈ Ico 0 NcA) (hNB0 : NB0 ∈ Ico 0 NcB)
    (hbal0 : gA NA0 + gB NB0 = F) (hme0 : SatisfiesRiskNeutralME gA' gB' NA0 NB0)
    (hNAθ : NAθ ∈ Ico 0 NcA) (hNBθ : NBθ ∈ Ico 0 NcB)
    (hbalθ : gA NAθ + gB NBθ = F) (hmeθ : SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NAθ NBθ) :
    NAθ = NA0 ∧ NBθ = NB0 ∧ NAθ + NBθ = NA0 + NB0 := by
  obtain ⟨h1, h2⟩ := eq_of_satisfiesRiskAverseME hgA hgB hcT hθ hσA hσB hNAθ hNBθ hbalθ hmeθ
    hNA0 hNB0 hbal0 (by
      rw [satisfiesRiskAverseME_iff_cross_mul (hgA.deriv_pos_of_mem_Ico hNA0).ne'
        (hgB.deriv_pos_of_mem_Ico hNB0).ne', riskAverseWeight_apply, riskAverseWeight_apply,
        show gA' NA0 = gB' NB0 from hme0]; rcases heq with rfl | rfl <;> ring)
  exact ⟨h1, h2, by linarith⟩
/-- Directional shift: when `0 < θ` and `0 ≤ σB < σA`, `NAθ < NA0`, `NB0 < NBθ`,
`NA0 - NAθ < NBθ - NB0`, and the net flow offset from `A` to `B` strictly increases. -/
theorem directional_shift_of_lt_sigma {gA gA' gB gB' : ℝ → ℝ}
    {NcA NcB FA FB F cT θ γ σA σB NA0 NB0 NAθ NBθ : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hcT : 0 < cT) (hθ : 0 < θ) (hγ : 0 < γ) (hσB : 0 ≤ σB) (hσ : σB < σA)
    (hNA0 : NA0 ∈ Ico 0 NcA) (hNB0 : NB0 ∈ Ico 0 NcB)
    (hbal0 : gA NA0 + gB NB0 = F) (hme0 : SatisfiesRiskNeutralME gA' gB' NA0 NB0)
    (hNAθ : NAθ ∈ Ico 0 NcA) (hNBθ : NBθ ∈ Ico 0 NcB)
    (hbalθ : gA NAθ + gB NBθ = F) (hmeθ : SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NAθ NBθ) :
    NAθ < NA0 ∧ NB0 < NBθ ∧ (NA0 - NAθ < NBθ - NB0) ∧
      steadyNetFlowOffset FA FB (gA NA0) (gB NB0) <
        steadyNetFlowOffset FA FB (gA NAθ) (gB NBθ) := by
  have hBθ := hgB.deriv_pos_of_mem_Ico hNBθ
  have hwB := riskAverseWeight_pos (γ := γ) hcT hθ.le hσB
  have hw_lt : riskAverseWeight cT θ σB γ < riskAverseWeight cT θ σA γ := by
    rw [riskAverseWeight_apply, riskAverseWeight_apply]
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hσ hθ) (sq_pos_of_pos hγ)]
  have hg'_gt : gB' NBθ < gA' NAθ := by
    have := (satisfiesRiskAverseME_iff_cross_mul
      (hgA.deriv_pos_of_mem_Ico hNAθ).ne' hBθ.ne').mp hmeθ
    nlinarith [hwB, hw_lt, hBθ]
  have hNA_lt : NAθ < NA0 := by
    by_contra hge; have hle := not_lt.mp hge
    have := hgA.strictMonoOn.monotoneOn (Ico_subset_Icc_self hNA0) (Ico_subset_Icc_self hNAθ) hle
    have hNB_le := (hgB.strictMonoOn.le_iff_le (Ico_subset_Icc_self hNBθ)
      (Ico_subset_Icc_self hNB0)).mp (by linarith)
    have := hgA.deriv_strictAntiOn.antitoneOn (Ico_subset_Icc_self hNA0)
      (Ico_subset_Icc_self hNAθ) hle
    have := hgB.deriv_strictAntiOn.antitoneOn (Ico_subset_Icc_self hNBθ)
      (Ico_subset_Icc_self hNB0) hNB_le
    linarith [show gA' NA0 = gB' NB0 from hme0]
  have := hgA.strictMonoOn (Ico_subset_Icc_self hNAθ) (Ico_subset_Icc_self hNA0) hNA_lt
  have hNB_lt := (hgB.strictMonoOn.lt_iff_lt (Ico_subset_Icc_self hNB0)
    (Ico_subset_Icc_self hNBθ)).mp (by linarith)
  have hsum_lt := uniform_bias_total_occupancy_lt hgA hgB hθ hγ hσ.ne'
    hNA0 hNB0 hbal0 hme0 hNAθ hNBθ hbalθ hmeθ
  refine ⟨hNA_lt, hNB_lt, by linarith, ?_⟩
  rw [steadyNetFlowOffset_apply, steadyNetFlowOffset_apply]; linarith
/-- Absolute directional bias for symmetric reservoirs: when `0 < θ` and `0 ≤ σB < σA`,
`NAθ < NBθ`. -/
theorem directional_bias_of_eq_discharge {g g' : ℝ → ℝ}
    {Nc F cT θ γ σA σB NA0 NB0 NAθ NBθ : ℝ} (hg : IsUncongestedDischarge g g' Nc)
    (hcT : 0 < cT) (hθ : 0 < θ) (hγ : 0 < γ) (hσB : 0 ≤ σB) (hσ : σB < σA)
    (hNA0 : NA0 ∈ Ico 0 Nc) (hNB0 : NB0 ∈ Ico 0 Nc)
    (hbal0 : g NA0 + g NB0 = F) (hme0 : SatisfiesRiskNeutralME g' g' NA0 NB0)
    (hNAθ : NAθ ∈ Ico 0 Nc) (hNBθ : NBθ ∈ Ico 0 Nc)
    (hbalθ : g NAθ + g NBθ = F) (hmeθ : SatisfiesRiskAverseME g' g' cT θ γ σA σB NAθ NBθ) :
    NA0 = NB0 ∧ NAθ < NBθ := by
  have hshift := directional_shift_of_lt_sigma (FA := F) (FB := 0) hg hg hcT hθ hγ hσB hσ
    hNA0 hNB0 hbal0 hme0 hNAθ hNBθ hbalθ hmeθ
  have h0 : NA0 = NB0 := hg.deriv_strictAntiOn.injOn (Ico_subset_Icc_self hNA0)
    (Ico_subset_Icc_self hNB0) hme0
  exact ⟨h0, by linarith [h0, hshift.1, hshift.2.1]⟩
/-- Asymmetric-capacity counterexample: on Greenshields reservoirs with `LA = 4`, `LB = 1`,
`σA = 2 > 0 = σB`, `θ = 1`, `cT = 1`, `γ = 1`, and `F = 15`, `NAθ < NA0` holds yet `NBθ < NAθ`. -/
theorem exists_greenshields_riskier_region_more_vehicles :
    let VA := greenshieldsSpeed 4 4; let VB := greenshieldsSpeed 4 4
    let gA := reservoirExpOutflow 1 4 VA; let gB := reservoirExpOutflow 1 1 VB
    let gA' := reservoirGreenshieldsOutflowDeriv 1 4 4 4
    let gB' := reservoirGreenshieldsOutflowDeriv 1 1 4 4
    let NA0 : ℝ := 4; let NB0 : ℝ := 1
    let NAθ : ℝ := 8 - 12 * Real.sqrt (5 / 37); let NBθ : ℝ := 2 - Real.sqrt (5 / 37)
    IsRegularSpeedDensity VA 4 0 4 ∧ IsRegularSpeedDensity VB 4 0 4 ∧
      IsUncongestedDischarge gA gA' 8 ∧ IsUncongestedDischarge gB gB' 2 ∧
      NA0 ∈ Ioo 0 8 ∧ NB0 ∈ Ioo 0 2 ∧ gA NA0 + gB NB0 = 15 ∧
      SatisfiesRiskNeutralME gA' gB' NA0 NB0 ∧
      NAθ ∈ Ioo 0 8 ∧ NBθ ∈ Ioo 0 2 ∧ gA NAθ + gB NBθ = 15 ∧
      SatisfiesRiskAverseME gA' gB' 1 1 1 2 0 NAθ NBθ ∧
      IsMinOn (fun p => riskAverseSteadyCost 1 1 1 2 0 p.1 p.2)
        (feasibleOccupancySet gA gB 8 2 15) (NAθ, NBθ) ∧
      NAθ < NA0 ∧ NB0 < NBθ ∧ NBθ < NAθ := by
  intro VA VB gA gB gA' gB' NA0 NB0 NAθ NBθ
  have hreg := isRegularSpeedDensity_greenshields (vf := 4) (ρj := 4) (by norm_num) (by norm_num)
  have hgA : IsUncongestedDischarge gA gA' 8 := by
    simpa [gA, gA', VA, show (4 : ℝ) * 4 / 2 = 8 by norm_num] using
      isUncongestedDischarge_reservoirExpOutflow_greenshields (B := 1) (L := 4) (vf := 4)
        (ρj := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgB : IsUncongestedDischarge gB gB' 2 := by
    simpa [gB, gB', VB, show (4 : ℝ) / 2 = 2 by norm_num] using
      isUncongestedDischarge_reservoirExpOutflow_greenshields (B := 1) (L := 1) (vf := 4)
        (ρj := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set s := Real.sqrt (5 / 37)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 5 / 37 := Real.sq_sqrt (by norm_num)
  have hs_lt_half : s < 1 / 2 := by nlinarith [hs_sq, hs_pos]
  have hNAθ_mem : NAθ ∈ Ioo (0 : ℝ) 8 :=
    ⟨by dsimp [NAθ]; linarith, by dsimp [NAθ]; linarith [hs_pos]⟩
  have hNBθ_mem : NBθ ∈ Ioo (0 : ℝ) 2 :=
    ⟨by dsimp [NBθ]; linarith, by dsimp [NBθ]; linarith [hs_pos]⟩
  have hbal0 : gA NA0 + gB NB0 = 15 := by dsimp [gA, gB, VA, VB, NA0, NB0]; norm_num
  have hme0 : SatisfiesRiskNeutralME gA' gB' NA0 NB0 := by
    rw [satisfiesRiskNeutralME_def]; dsimp [gA', gB', NA0, NB0]; norm_num
  have hbalθ : gA NAθ + gB NBθ = 15 := by
    have : 16 - (8 - NAθ) ^ 2 / 4 + (4 - (2 - NBθ) ^ 2) = 15 := by
      rw [show 8 - NAθ = 12 * s by dsimp [NAθ]; ring,
        show 2 - NBθ = s by dsimp [NBθ]; ring]; nlinarith [hs_sq]
    linarith [show gA NAθ = 16 - (8 - NAθ) ^ 2 / 4 by dsimp [gA, VA]; ring,
      show gB NBθ = 4 - (2 - NBθ) ^ 2 by dsimp [gB, VB]; ring]
  have hmeθ : SatisfiesRiskAverseME gA' gB' 1 1 1 2 0 NAθ NBθ := by
    rw [satisfiesRiskAverseME_iff_cross_mul
      (hgA.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNAθ_mem)).ne'
      (hgB.deriv_pos_of_mem_Ico (Ioo_subset_Ico_self hNBθ_mem)).ne',
      riskAverseWeight_apply, riskAverseWeight_apply,
      show gA' NAθ = (8 - NAθ) / 2 by dsimp [gA']; ring,
      show gB' NBθ = 2 * (2 - NBθ) by dsimp [gB']; ring,
      show 8 - NAθ = 12 * s by dsimp [NAθ]; ring,
      show 2 - NBθ = s by dsimp [NBθ]; ring]; ring_nf
  have hshift := directional_shift_of_lt_sigma (FA := 15) (FB := 0) hgA hgB zero_lt_one zero_lt_one
    zero_lt_one le_rfl (by norm_num : (0 : ℝ) < 2) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hbal0 hme0 (Ioo_subset_Ico_self hNAθ_mem)
    (Ioo_subset_Ico_self hNBθ_mem) hbalθ hmeθ
  exact ⟨hreg, hreg, hgA, hgB, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hbal0, hme0,
    hNAθ_mem, hNBθ_mem, hbalθ, hmeθ, (strictMin_riskAverseSteadyCost_of_satisfiesRiskAverseME
      hgA hgB zero_lt_one zero_le_one (by norm_num) le_rfl (Ioo_subset_Ico_self hNAθ_mem)
      (Ioo_subset_Ico_self hNBθ_mem) hbalθ hmeθ).1, hshift.1, hshift.2.1,
    by dsimp [NAθ, NBθ]; linarith [hs_lt_half]⟩
/-- Monotone threshold function $\Phi_r(N_r) = g_r'(N_r) / (c_T + \theta \sigma_r / \gamma^2)$. -/
def marginalThreshold (g' : ℝ → ℝ) (cT θ σ γ N : ℝ) : ℝ := g' N / riskAverseWeight cT θ σ γ
/-- Definitional unfolding of `marginalThreshold`. -/
theorem marginalThreshold_def (g' : ℝ → ℝ) (cT θ σ γ N : ℝ) :
    marginalThreshold g' cT θ σ γ N = g' N / riskAverseWeight cT θ σ γ := rfl
/-- Pointwise evaluation of `marginalThreshold`. -/
@[simp, grind =] theorem marginalThreshold_apply (g' : ℝ → ℝ) (cT θ σ γ N : ℝ) :
    marginalThreshold g' cT θ σ γ N = g' N / riskAverseWeight cT θ σ γ := rfl
/-- Strict decrease of `marginalThreshold` on `[0, Nc]`. -/
theorem strictAntiOn_marginalThreshold {g g' : ℝ → ℝ} {Nc cT θ σ γ : ℝ}
    (hg : IsUncongestedDischarge g g' Nc) (hw : 0 < riskAverseWeight cT θ σ γ) :
    StrictAntiOn (marginalThreshold g' cT θ σ γ) (Icc 0 Nc) := fun _ hx _ hy hxy => by
  rw [marginalThreshold_apply, marginalThreshold_apply]
  exact div_lt_div_of_pos_right (hg.deriv_strictAntiOn hx hy hxy) hw
/-- Equivalence between `SatisfiesRiskAverseME` and `Φ_A(NA) = Φ_B(NB)`. -/
theorem satisfiesRiskAverseME_iff_marginalThreshold_eq {gA' gB' : ℝ → ℝ}
    {cT θ γ σA σB NA NB : ℝ}
    (hwA : 0 < riskAverseWeight cT θ σA γ) (hwB : 0 < riskAverseWeight cT θ σB γ)
    (hA' : 0 < gA' NA) (hB' : 0 < gB' NB) :
    SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NA NB ↔
      marginalThreshold gA' cT θ σA γ NA = marginalThreshold gB' cT θ σB γ NB := by
  rw [satisfiesRiskAverseME_iff_cross_mul hA'.ne' hB'.ne', marginalThreshold_apply,
    marginalThreshold_apply, div_eq_div_iff hwA.ne' hwB.ne']
  exact ⟨fun h => by linarith, fun h => by linarith⟩
/-- Two-threshold switching equivalences along `gA NA + gB NB = FA + FB`:
`Φ_A(NA) > Φ_B(NB) ↔ NA < NAθ ↔ NBθ < NB ↔ Δu_eq(NA, NB) > Δu^θ`. -/
theorem marginalThreshold_gt_iff_lt_and_offset_gt {gA gA' gB gB' : ℝ → ℝ}
    {NcA NcB FA FB cT θ γ σA σB NA NB NAθ NBθ : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hcT : 0 < cT) (hθ : 0 ≤ θ) (hσA : 0 ≤ σA) (hσB : 0 ≤ σB)
    (hNA : NA ∈ Ico 0 NcA) (hNB : NB ∈ Ico 0 NcB) (hbal : gA NA + gB NB = FA + FB)
    (hNAθ : NAθ ∈ Ico 0 NcA) (hNBθ : NBθ ∈ Ico 0 NcB) (hbalθ : gA NAθ + gB NBθ = FA + FB)
    (hmeθ : SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NAθ NBθ) :
    (marginalThreshold gB' cT θ σB γ NB < marginalThreshold gA' cT θ σA γ NA ↔ NA < NAθ) ∧
      (NA < NAθ ↔ NBθ < NB) ∧
      (NA < NAθ ↔ steadyNetFlowOffset FA FB (gA NAθ) (gB NBθ) <
        steadyNetFlowOffset FA FB (gA NA) (gB NB)) := by
  have hwA := riskAverseWeight_pos (γ := γ) hcT hθ hσA
  have hwB := riskAverseWeight_pos (γ := γ) hcT hθ hσB
  have hPhi_eq := (satisfiesRiskAverseME_iff_marginalThreshold_eq hwA hwB
    (hgA.deriv_pos_of_mem_Ico hNAθ) (hgB.deriv_pos_of_mem_Ico hNBθ)).mp hmeθ
  have hgA_iff : NA < NAθ ↔ gA NA < gA NAθ :=
    (hgA.strictMonoOn.lt_iff_lt (Ico_subset_Icc_self hNA) (Ico_subset_Icc_self hNAθ)).symm
  have hNA_iff_NB : NA < NAθ ↔ NBθ < NB := by
    rw [hgA_iff, (hgB.strictMonoOn.lt_iff_lt (Ico_subset_Icc_self hNBθ)
      (Ico_subset_Icc_self hNB)).symm]; exact ⟨fun h => by linarith, fun h => by linarith⟩
  refine ⟨?_, hNA_iff_NB, ?_⟩
  · have hantiA := strictAntiOn_marginalThreshold hgA hwA
    have hantiB := strictAntiOn_marginalThreshold hgB hwB
    refine ⟨fun hgt => ?_, fun hNA_lt => by
      linarith [hantiA (Ico_subset_Icc_self hNA) (Ico_subset_Icc_self hNAθ) hNA_lt,
        hantiB (Ico_subset_Icc_self hNBθ) (Ico_subset_Icc_self hNB) (hNA_iff_NB.mp hNA_lt)]⟩
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hNA_gt
    · rw [hgB.strictMonoOn.injOn (Ico_subset_Icc_self hNB) (Ico_subset_Icc_self hNBθ)
        (by linarith), hPhi_eq] at hgt; exact lt_irrefl _ hgt
    · have hNB_lt := (hgB.strictMonoOn.lt_iff_lt (Ico_subset_Icc_self hNB)
        (Ico_subset_Icc_self hNBθ)).mp (by
          linarith [hgA.strictMonoOn (Ico_subset_Icc_self hNAθ) (Ico_subset_Icc_self hNA) hNA_gt])
      linarith [hantiA (Ico_subset_Icc_self hNAθ) (Ico_subset_Icc_self hNA) hNA_gt,
        hantiB (Ico_subset_Icc_self hNB) (Ico_subset_Icc_self hNBθ) hNB_lt]
  · rw [hgA_iff, steadyNetFlowOffset_apply, steadyNetFlowOffset_apply]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
/-- Reversed two-threshold switching equivalences along `gA NA + gB NB = FA + FB`. -/
theorem marginalThreshold_lt_iff_gt_and_offset_lt {gA gA' gB gB' : ℝ → ℝ}
    {NcA NcB FA FB cT θ γ σA σB NA NB NAθ NBθ : ℝ}
    (hgA : IsUncongestedDischarge gA gA' NcA) (hgB : IsUncongestedDischarge gB gB' NcB)
    (hcT : 0 < cT) (hθ : 0 ≤ θ) (hσA : 0 ≤ σA) (hσB : 0 ≤ σB)
    (hNA : NA ∈ Ico 0 NcA) (hNB : NB ∈ Ico 0 NcB) (hbal : gA NA + gB NB = FA + FB)
    (hNAθ : NAθ ∈ Ico 0 NcA) (hNBθ : NBθ ∈ Ico 0 NcB) (hbalθ : gA NAθ + gB NBθ = FA + FB)
    (hmeθ : SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NAθ NBθ) :
    (marginalThreshold gA' cT θ σA γ NA < marginalThreshold gB' cT θ σB γ NB ↔ NAθ < NA) ∧
      (NAθ < NA ↔ NB < NBθ) ∧
      (NAθ < NA ↔ steadyNetFlowOffset FA FB (gA NA) (gB NB) <
        steadyNetFlowOffset FA FB (gA NAθ) (gB NBθ)) := by
  have hswap := marginalThreshold_gt_iff_lt_and_offset_gt (FA := FB) (FB := FA) hgB hgA hcT hθ
    hσB hσA hNB hNA (by linarith) hNBθ hNAθ (by linarith) hmeθ.symm
  refine ⟨hswap.1.trans hswap.2.1, hswap.2.1.symm, ?_⟩
  have h4 := hswap.2.1.symm.trans hswap.2.2
  rw [steadyNetFlowOffset_apply, steadyNetFlowOffset_apply] at h4 ⊢
  exact ⟨fun h => by linarith [h4.mp h], fun h => h4.mpr (by linarith)⟩
/-- Concrete Greenshields witness for the threshold-rule sign reversal. -/
theorem exists_greenshields_threshold_sign_reversal :
    let V := greenshieldsSpeed 4 4; let g := bathtubExpOutflow 1 V
    let g' := greenshieldsOutflowDeriv 1 4 4
    let FA : ℝ := 3; let FB : ℝ := 3; let NAθ : ℝ := 1; let NBθ : ℝ := 1
    let NA : ℝ := 2 - Real.sqrt (3 / 2); let NB : ℝ := 2 - Real.sqrt (1 / 2)
    IsRegularSpeedDensity V 4 0 4 ∧ IsUncongestedDischarge g g' 2 ∧
      NA ∈ Ioo 0 2 ∧ NB ∈ Ioo 0 2 ∧ g NA + g NB = FA + FB ∧
      NAθ ∈ Ioo 0 2 ∧ NBθ ∈ Ioo 0 2 ∧ g NAθ + g NBθ = FA + FB ∧
      SatisfiesRiskAverseME g' g' 1 0 1 1 1 NAθ NBθ ∧
      marginalThreshold g' 1 0 1 1 NB < marginalThreshold g' 1 0 1 1 NA ∧ NA < NAθ ∧
      steadyNetFlowOffset FA FB (g NAθ) (g NBθ) < steadyNetFlowOffset FA FB (g NA) (g NB) ∧
      occupancyDriftA FA (g NA) (steadyNetFlowOffset FA FB (g NA) (g NB)) 0 = 0 ∧
      ∀ Δu, Δu < steadyNetFlowOffset FA FB (g NA) (g NB) →
        0 < occupancyDriftA FA (g NA) Δu 0 := by
  intro V g g' FA FB NAθ NBθ NA NB
  obtain ⟨hreg, hg, hg_eval, _⟩ := greenshields4_props
  set a := Real.sqrt (3 / 2); set b := Real.sqrt (1 / 2)
  have ha_sq : a ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hb_sq : b ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have ha_gt1 : 1 < a := by nlinarith [ha_sq, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)]
  have ha_lt2 : a < 2 := by nlinarith [ha_sq, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)]
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by norm_num)
  have hb_lt2 : b < 2 := by nlinarith [hb_sq, hb_pos]
  have hNA_mem : NA ∈ Ioo (0 : ℝ) 2 := ⟨by dsimp [NA]; linarith, by dsimp [NA]; linarith⟩
  have hNB_mem : NB ∈ Ioo (0 : ℝ) 2 :=
    ⟨by dsimp [NB]; linarith, by dsimp [NB]; linarith [hb_pos]⟩
  have hbal : g NA + g NB = FA + FB := by
    dsimp only [g, V]; rw [hg_eval NA, hg_eval NB, show 2 - NA = a by dsimp [NA]; ring,
      show 2 - NB = b by dsimp [NB]; ring]; dsimp [FA, FB]; linarith [ha_sq, hb_sq]
  have hbalθ : g NAθ + g NBθ = FA + FB := by
    dsimp only [g, V]; rw [hg_eval 1]; dsimp [NAθ, NBθ, FA, FB]; norm_num
  have hNA_lt : NA < NAθ := by dsimp [NA, NAθ]; linarith [ha_gt1]
  have hsw := marginalThreshold_gt_iff_lt_and_offset_gt (γ := 1) hg hg zero_lt_one le_rfl
    zero_le_one zero_le_one (Ioo_subset_Ico_self hNA_mem) (Ioo_subset_Ico_self hNB_mem) hbal
    ⟨zero_le_one, by norm_num⟩ ⟨zero_le_one, by norm_num⟩ hbalθ rfl
  have hdrift0 : occupancyDriftA FA (g NA) (steadyNetFlowOffset FA FB (g NA) (g NB)) 0 = 0 := by
    rw [occupancyDriftA_apply, steadyNetFlowOffset_apply]; linarith [hbal]
  exact ⟨hreg, hg, hNA_mem, hNB_mem, hbal, ⟨zero_lt_one, by norm_num⟩,
    ⟨zero_lt_one, by norm_num⟩, hbalθ, rfl, hsw.1.mpr hNA_lt, hNA_lt, hsw.2.2.mp hNA_lt,
    hdrift0, fun Δu hlt => by rw [occupancyDriftA_apply] at hdrift0 ⊢; linarith⟩
/-- Exact first-order sensitivity coefficient of $\Delta u^\theta$ at $\theta = 0$:
$-(g_A'(N_A^0))^2 (\sigma_A - \sigma_B) / (c_T \gamma^2 (g_A''(N_A^0) + g_B''(N_B^0)))$. -/
def netFlowThetaDerivZero (cT γ σA σB gA'0 gA''0 gB''0 : ℝ) : ℝ :=
  -((gA'0) ^ 2 * (σA - σB)) / (cT * γ ^ 2 * (gA''0 + gB''0))
/-- Definitional unfolding of `netFlowThetaDerivZero`. -/
theorem netFlowThetaDerivZero_def (cT γ σA σB gA'0 gA''0 gB''0 : ℝ) :
    netFlowThetaDerivZero cT γ σA σB gA'0 gA''0 gB''0 =
      -((gA'0) ^ 2 * (σA - σB)) / (cT * γ ^ 2 * (gA''0 + gB''0)) := rfl
/-- Pointwise evaluation of `netFlowThetaDerivZero`. -/
@[simp, grind =] theorem netFlowThetaDerivZero_apply (cT γ σA σB gA'0 gA''0 gB''0 : ℝ) :
    netFlowThetaDerivZero cT γ σA σB gA'0 gA''0 gB''0 =
      -((gA'0) ^ 2 * (σA - σB)) / (cT * γ ^ 2 * (gA''0 + gB''0)) := rfl
/-- Positivity of `netFlowThetaDerivZero` when `σB < σA`, `gA'0 ≠ 0`, and `gA''0 + gB''0 < 0`. -/
theorem netFlowThetaDerivZero_pos {cT γ σA σB gA'0 gA''0 gB''0 : ℝ}
    (hcT : 0 < cT) (hγ : 0 < γ) (hg' : gA'0 ≠ 0) (hg'' : gA''0 + gB''0 < 0) (hσ : σB < σA) :
    0 < netFlowThetaDerivZero cT γ σA σB gA'0 gA''0 gB''0 := by
  rw [netFlowThetaDerivZero_apply]
  exact div_pos_of_neg_of_neg (by linarith [mul_pos (sq_pos_of_ne_zero hg') (sub_pos.mpr hσ)])
    (mul_neg_of_pos_of_neg (mul_pos hcT (sq_pos_of_pos hγ)) hg'')
/-- Paper-stated first-order sensitivity coefficient
$-(\sigma_A - \sigma_B) / (2 \gamma^2 g_A'(N_A^0) + 2 \gamma^2 g_B'(N_B^0))$. -/
def paperNetFlowThetaCoeff (γ σA σB gA'0 gB'0 : ℝ) : ℝ :=
  -((σA - σB) / (2 * γ ^ 2 * gA'0 + 2 * γ ^ 2 * gB'0))
/-- Definitional unfolding of `paperNetFlowThetaCoeff`. -/
theorem paperNetFlowThetaCoeff_def (γ σA σB gA'0 gB'0 : ℝ) :
    paperNetFlowThetaCoeff γ σA σB gA'0 gB'0 =
      -((σA - σB) / (2 * γ ^ 2 * gA'0 + 2 * γ ^ 2 * gB'0)) := rfl
/-- Pointwise evaluation of `paperNetFlowThetaCoeff`. -/
@[simp, grind =] theorem paperNetFlowThetaCoeff_apply (γ σA σB gA'0 gB'0 : ℝ) :
    paperNetFlowThetaCoeff γ σA σB gA'0 gB'0 =
      -((σA - σB) / (2 * γ ^ 2 * gA'0 + 2 * γ ^ 2 * gB'0)) := rfl
/-- Exact implicit-differentiation theorem for $\Delta u^\theta$ at $\theta = 0$. -/
theorem hasDerivAt_steadyNetFlowOffset_zero {NA NB gA gB gA' gB' : ℝ → ℝ}
    {FA FB cT γ σA σB dNA dNB gA''0 gB''0 : ℝ} (hcT : 0 < cT) (hγ : 0 < γ)
    (hNA : HasDerivAt NA dNA 0) (hNB : HasDerivAt NB dNB 0)
    (hgA : HasDerivAt gA (gA' (NA 0)) (NA 0)) (hgB : HasDerivAt gB (gB' (NB 0)) (NB 0))
    (hgA' : HasDerivAt gA' gA''0 (NA 0)) (hgB' : HasDerivAt gB' gB''0 (NB 0))
    (hg'_pos : 0 < gA' (NA 0)) (hg'_eq : gA' (NA 0) = gB' (NB 0)) (hg''_ne : gA''0 + gB''0 ≠ 0)
    (hbal : ∀ᶠ θ in 𝓝 (0 : ℝ), gA (NA θ) + gB (NB θ) = FA + FB)
    (hme : ∀ᶠ θ in 𝓝 (0 : ℝ),
      riskAverseWeight cT θ σA γ * gB' (NB θ) = riskAverseWeight cT θ σB γ * gA' (NA θ)) :
    HasDerivAt (fun θ => steadyNetFlowOffset FA FB (gA (NA θ)) (gB (NB θ)))
      (netFlowThetaDerivZero cT γ σA σB (gA' (NA 0)) gA''0 gB''0) 0 := by
  have hgA_c := hgA.comp 0 hNA; have hgB_c := hgB.comp 0 hNB
  have hd_sum := (hgA_c.fun_add hgB_c).unique
    ((hasDerivAt_const (0 : ℝ) (FA + FB)).congr_of_eventuallyEq hbal)
  have hdNB_eq : dNB = -dNA := by
    rw [← hg'_eq] at hd_sum
    linarith [(mul_eq_zero.mp (show gA' (NA 0) * (dNA + dNB) = 0 by linarith)).resolve_left
      hg'_pos.ne']
  have hw_deriv : ∀ σ, HasDerivAt (fun θ => riskAverseWeight cT θ σ γ) (σ / γ ^ 2) 0 := fun σ => by
    rw [show (fun θ => riskAverseWeight cT θ σ γ) = fun θ => cT + (σ / γ ^ 2) * θ by
      ext θ; rw [riskAverseWeight_apply]; ring]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (σ / γ ^ 2)).const_add cT
  have hd_me := ((hw_deriv σA).fun_mul (hgB'.comp 0 hNB)).unique
    (((hw_deriv σB).fun_mul (hgA'.comp 0 hNA)).congr_of_eventuallyEq hme)
  dsimp only [Function.comp_def] at hd_me
  rw [riskAverseWeight_zero_theta, riskAverseWeight_zero_theta, ← hg'_eq, hdNB_eq] at hd_me
  have hγ2 := pow_ne_zero 2 hγ.ne'
  have hden : cT * γ ^ 2 * (gA''0 + gB''0) ≠ 0 := mul_ne_zero (mul_ne_zero hcT.ne' hγ2) hg''_ne
  have hdNA_eq : dNA = (gA' (NA 0) * (σA - σB)) / (cT * γ ^ 2 * (gA''0 + gB''0)) := by
    have hlin : (σA / γ ^ 2 - σB / γ ^ 2) * gA' (NA 0) = cT * (gA''0 + gB''0) * dNA := by linarith
    rw [← sub_div] at hlin; have hlin2 := congrArg (· * γ ^ 2) hlin
    field_simp [hγ2] at hlin2; field_simp [hden]; linarith
  have hΔu_deriv : HasDerivAt (fun θ => steadyNetFlowOffset FA FB (gA (NA θ)) (gB (NB θ)))
      ((0 - 0 - gA' (NA 0) * dNA + gB' (NB 0) * dNB) / 2) 0 := by
    rw [show (fun θ => steadyNetFlowOffset FA FB (gA (NA θ)) (gB (NB θ))) =
      fun θ => (FA - FB - gA (NA θ) + gB (NB θ)) / 2 by ext θ; rw [steadyNetFlowOffset_apply]]
    exact ((((hasDerivAt_const (0 : ℝ) FA).fun_sub (hasDerivAt_const (0 : ℝ) FB)).fun_sub
      hgA_c).fun_add hgB_c).div_const 2
  refine hΔu_deriv.congr_deriv ?_
  rw [← hg'_eq, hdNB_eq, hdNA_eq, netFlowThetaDerivZero_apply]; field_simp [hden]; ring
/-- First-order `o(θ)` Taylor expansion of `steadyNetFlowOffset` around `θ = 0`. -/
theorem isLittleO_steadyNetFlowOffset_sub_linear {NA NB gA gB gA' gB' : ℝ → ℝ}
    {FA FB cT γ σA σB dNA dNB gA''0 gB''0 : ℝ} (hcT : 0 < cT) (hγ : 0 < γ)
    (hNA : HasDerivAt NA dNA 0) (hNB : HasDerivAt NB dNB 0)
    (hgA : HasDerivAt gA (gA' (NA 0)) (NA 0)) (hgB : HasDerivAt gB (gB' (NB 0)) (NB 0))
    (hgA' : HasDerivAt gA' gA''0 (NA 0)) (hgB' : HasDerivAt gB' gB''0 (NB 0))
    (hg'_pos : 0 < gA' (NA 0)) (hg'_eq : gA' (NA 0) = gB' (NB 0)) (hg''_ne : gA''0 + gB''0 ≠ 0)
    (hbal : ∀ᶠ θ in 𝓝 (0 : ℝ), gA (NA θ) + gB (NB θ) = FA + FB)
    (hme : ∀ᶠ θ in 𝓝 (0 : ℝ),
      riskAverseWeight cT θ σA γ * gB' (NB θ) = riskAverseWeight cT θ σB γ * gA' (NA θ)) :
    (fun θ => steadyNetFlowOffset FA FB (gA (NA θ)) (gB (NB θ)) -
      (steadyNetFlowOffset FA FB (gA (NA 0)) (gB (NB 0)) +
        θ * netFlowThetaDerivZero cT γ σA σB (gA' (NA 0)) gA''0 gB''0)) =o[𝓝 (0 : ℝ)] id := by
  convert (hasDerivAt_steadyNetFlowOffset_zero hcT hγ hNA hNB hgA hgB hgA' hgB' hg'_pos hg'_eq
    hg''_ne hbal hme).isLittleO using 1 <;> ext θ <;> simp [sub_zero, smul_eq_mul, sub_sub]
/-- Closed-form Greenshields counterexample refuting the paper's first-order expansion of
$\Delta u^\theta$ (both sign and denominator). -/
theorem exists_greenshields_steadyNetFlowOffset_deriv_ne_paper_formula :
    let V := greenshieldsSpeed 4 4; let g := bathtubExpOutflow 1 V
    let g' := greenshieldsOutflowDeriv 1 4 4
    let FA : ℝ := 3; let FB : ℝ := 3; let cT : ℝ := 1; let γ : ℝ := 1
    let αA : ℝ := 2; let βA : ℝ := 1 / 2; let αB : ℝ := 2 / 3; let βB : ℝ := 1 / 2
    let σA := hawkesVarCoeff αA γ βA; let σB := hawkesVarCoeff αB γ βB
    let r : ℝ → ℝ := fun θ => riskAverseWeight cT θ σA γ / riskAverseWeight cT θ σB γ
    let NB : ℝ → ℝ := fun θ => 2 - Real.sqrt (2 / (1 + (r θ) ^ 2))
    let NA : ℝ → ℝ := fun θ => 2 - r θ * Real.sqrt (2 / (1 + (r θ) ^ 2))
    let Δu : ℝ → ℝ := fun θ => steadyNetFlowOffset FA FB (g (NA θ)) (g (NB θ))
    0 < βA ∧ βA < γ ∧ 0 < βB ∧ βB < γ ∧ σB < σA ∧
      IsRegularSpeedDensity V 4 0 4 ∧ IsUncongestedDischarge g g' 2 ∧
      (∀ θ : ℝ, 0 ≤ θ → NA θ ∈ Ioo 0 2 ∧ NB θ ∈ Ioo 0 2 ∧
        g (NA θ) + g (NB θ) = FA + FB ∧
        SatisfiesRiskAverseME g' g' cT θ γ σA σB (NA θ) (NB θ) ∧
        IsMinOn (fun p => riskAverseSteadyCost cT θ γ σA σB p.1 p.2)
          (feasibleOccupancySet g g 2 2 (FA + FB)) (NA θ, NB θ) ∧
        IsSteadyStateEquilibrium g g FA FB (NA θ) (NB θ)
          (steadyGateAB (Δu θ)) (steadyGateBA (Δu θ))) ∧
      HasDerivAt Δu (netFlowThetaDerivZero cT γ σA σB (g' (NA 0)) (-2) (-2)) 0 ∧
      netFlowThetaDerivZero cT γ σA σB (g' (NA 0)) (-2) (-2) = 2 ∧
      paperNetFlowThetaCoeff γ σA σB (g' (NA 0)) (g' (NB 0)) = -(1 / 4) ∧
      deriv Δu 0 ≠ paperNetFlowThetaCoeff γ σA σB (g' (NA 0)) (g' (NB 0)) ∧
      (∀ θ : ℝ, 0 < θ → 0 < Δu θ) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, |Δu θ - 2 * θ| ≤ 14 * θ ^ 2) ∧ Δu 1 = 3 / 5 := by
  intro V g g' FA FB cT γ αA βA αB βB σA σB r NB NA Δu
  have hσA_val : σA = 3 := by dsimp [σA, αA, γ, βA]; norm_num
  have hσB_val : σB = 1 := by dsimp [σB, αB, γ, βB]; norm_num
  obtain ⟨hreg, hg, hg_eval, hg'_eval⟩ := greenshields4_props
  have hr_eval : ∀ θ : ℝ, r θ = (1 + 3 * θ) / (1 + θ) := fun θ => by
    dsimp only [r, cT, γ]; rw [riskAverseWeight_apply, riskAverseWeight_apply, hσA_val, hσB_val]
    norm_num; ring
  have hΔu_eq : ∀ θ : ℝ, -(1 / 3 : ℝ) < θ →
      Δu θ = (4 * θ + 8 * θ ^ 2) / (2 + 8 * θ + 10 * θ ^ 2) := fun θ hθ => by
    have hwB_pos : 0 < 1 + θ := by linarith
    have hy_sq := Real.sq_sqrt (div_pos two_pos (by positivity : 0 < 1 + (r θ) ^ 2)).le
    dsimp only [Δu, g, V]; rw [steadyNetFlowOffset_apply, hg_eval, hg_eval,
      show 2 - NA θ = r θ * Real.sqrt (2 / (1 + (r θ) ^ 2)) by dsimp [NA]; ring,
      show 2 - NB θ = Real.sqrt (2 / (1 + (r θ) ^ 2)) by dsimp [NB]; ring, mul_pow, hy_sq, hr_eval]
    dsimp [FA, FB]
    have hden2 : 2 + 8 * θ + 10 * θ ^ 2 ≠ 0 := by nlinarith [sq_nonneg θ]
    have hsq : (1 + θ) ^ 2 + (1 + 3 * θ) ^ 2 = 2 + 8 * θ + 10 * θ ^ 2 := by ring
    rw [show 4 - ((1 + 3 * θ) / (1 + θ)) ^ 2 * (2 / (1 + ((1 + 3 * θ) / (1 + θ)) ^ 2)) =
        4 - 2 * (1 + 3 * θ) ^ 2 / (2 + 8 * θ + 10 * θ ^ 2) by
      rw [← hsq]; field_simp [hwB_pos.ne', hden2],
      show 4 - 2 / (1 + ((1 + 3 * θ) / (1 + θ)) ^ 2) =
        4 - 2 * (1 + θ) ^ 2 / (2 + 8 * θ + 10 * θ ^ 2) by
      rw [← hsq]; field_simp [hwB_pos.ne', hden2]]
    field_simp [hden2]; ring
  have hΔu_deriv : HasDerivAt Δu 2 0 := (((((hasDerivAt_id (0 : ℝ)).const_mul 4).fun_add
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 8)).fun_div
    ((((hasDerivAt_id (0 : ℝ)).const_mul 8).const_add 2).fun_add
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 10)) (by norm_num)).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : -(1 / 3 : ℝ) < 0)] with θ hθ
        exact hΔu_eq θ (mem_Ioi.mp hθ))).congr_deriv (by norm_num)
  have hgA'0 : g' (NA 0) = 2 := by
    rw [show NA 0 = 1 by dsimp [NA]; rw [hr_eval 0]; norm_num]; dsimp [g']; norm_num
  have hgB'0 : g' (NB 0) = 2 := by
    rw [show NB 0 = 1 by dsimp [NB]; rw [hr_eval 0]; norm_num]; dsimp [g']; norm_num
  have hnet_val : netFlowThetaDerivZero cT γ σA σB (g' (NA 0)) (-2) (-2) = 2 := by
    rw [netFlowThetaDerivZero_apply, hgA'0, hσA_val, hσB_val]; dsimp [cT, γ]; norm_num
  have hpaper_val : paperNetFlowThetaCoeff γ σA σB (g' (NA 0)) (g' (NB 0)) = -(1 / 4) := by
    rw [paperNetFlowThetaCoeff_apply, hgA'0, hgB'0, hσA_val, hσB_val]; dsimp [γ]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by rw [hσA_val, hσB_val]; norm_num,
    hreg, hg, fun θ hθ => ?_, ?_, hnet_val, hpaper_val, ?_, ?_, ?_, ?_⟩
  · have hA_nn : 0 ≤ σA := by rw [hσA_val]; norm_num
    have hB_nn : 0 ≤ σB := by rw [hσB_val]; norm_num
    obtain ⟨hNA_m, hNB_m, hbal, hme⟩ := greenshields4_weighted_sol
      (riskAverseWeight_pos (cT := cT) (γ := γ) (by norm_num) hθ hA_nn)
      (riskAverseWeight_pos (cT := cT) (γ := γ) (by norm_num) hθ hB_nn)
    have hmin := (strictMin_riskAverseSteadyCost_of_satisfiesRiskAverseME hg hg
      (by norm_num : (0 : ℝ) < cT) hθ hA_nn hB_nn
      (Ioo_subset_Ico_self hNA_m) (Ioo_subset_Ico_self hNB_m) hbal hme).1
    refine ⟨hNA_m, hNB_m, by dsimp [FA, FB]; linarith, hme, fun p hp =>
      hmin (by simpa [FA, FB, g, V, show (3 : ℝ) + 3 = 6 by norm_num] using hp), ?_⟩
    rw [isSteadyStateEquilibrium_iff_sum_and_sub_eq]
    exact ⟨by dsimp [FA, FB]; linarith, steadyGateAB_sub_steadyGateBA (Δu θ)⟩
  · rwa [hnet_val]
  · rw [hΔu_deriv.deriv, hpaper_val]; norm_num
  · intro θ hθ; rw [hΔu_eq θ (by linarith)]; positivity
  · intro θ hθ; rw [hΔu_eq θ (by linarith [hθ.1])]
    have hden_pos : 0 < 2 + 8 * θ + 10 * θ ^ 2 := by nlinarith [hθ.1]
    rw [show (4 * θ + 8 * θ ^ 2) / (2 + 8 * θ + 10 * θ ^ 2) - 2 * θ =
        -(8 * θ ^ 2 + 20 * θ ^ 3) / (2 + 8 * θ + 10 * θ ^ 2) by
      rw [eq_div_iff hden_pos.ne', sub_mul, div_mul_cancel₀ _ hden_pos.ne']; ring,
      neg_div, abs_neg, abs_of_nonneg (div_nonneg (by nlinarith [hθ.1]) hden_pos.le),
      div_le_iff₀ hden_pos]
    nlinarith [show θ ^ 3 ≤ θ ^ 2 by nlinarith [hθ.1, hθ.2, sq_nonneg θ], hθ.1, hθ.2, sq_nonneg θ]
  · rw [hΔu_eq 1 (by norm_num)]; norm_num
end Papers.arxiv_2508_06790
