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

public import Papers.arxiv_2508_06790.BathtubNetwork
public import Papers.arxiv_2508_06790.HawkesSafety
public import Papers.arxiv_2508_06790.SteadyState
public import Papers.arxiv_2508_06790.BangBangMPC

/-!
# Risk Aware Reservoir Control for Safer Urban Traffic Networks (`arXiv:2508.06790`)

Formalizes the mathematical model and analytical results of *Risk Aware Reservoir Control for Safer
Urban Traffic Networks* by Alexander Hammerl, Wen-long Jin, Ravi Seshadri, Thomas Kjær Rasmussen,
and Otto Anker Nielsen (`arXiv:2508.06790`, `trb_template.tex`),
proved in Lean 4 with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- **Formalized**:
  - `BathtubNetwork`: two-reservoir Generalized Bathtub PDE/ODE reduction, triangular/trapezoidal/
    regular/Greenshields MFDs, Copenhagen Zone A/B speed-density laws, logistic detour shares,
    admissible gating control sets, and integral mass conservation.
  - `HawkesSafety`: live-accident load, capacity degradation `(1 + κ_r a_r(t))⁻¹`, self-exciting
    Hawkes intensity bounds and between-jump ODEs, Kolmogorov forward ODE existence/uniqueness,
    moments and covariance identity, and deterministic mean-variance MPC equivalence.
  - `SteadyState`: steady-state mass balance and bang-bang gates, uncongested discharge curves,
    weighted/risk-neutral/risk-averse marginal equality `(ME_θ)` via Hawkes cluster moments,
    uniform and directional risk biases, monotone threshold rules, and `θ`-sensitivity.
  - `BangBangMPC`: closed-loop Carathéodory/PDMP well-posedness, Pontryagin Hamiltonian
    minimization, bang-bang optimality, exact adjoint invariants, sharp switching zero-crossing
    bounds, event-triggered MPC optimality, and calibrated Copenhagen non-vacuity checks.
  - `proposition_one_complete` (below): unified four-part synthesis uniting closed-loop
    well-posedness, steady-state risk-neutral/risk-averse equilibria, bang-bang switching
    bounds, and event-triggered MPC restriction optimality.
- **Outside formalization scope**: empirical OpenStreetMap/WorldPop/census extraction, unbundled
  figure images (`map_cph.png`, `flow_comparison.png`), log-normal Monte Carlo trip-length fitting,
  300-run simulation tables, and numerical NLP/QP/neural-network solver approximations.

## Formalization Notes

Nine statement/derivation discrepancies in `trb_template.tex` (lines 344–351, 403, 411, 419–423,
534–536, 541–545, 570–589, 589–598 & 606, and 629) are paired with formal counterexamples and
repaired theorems across the submodules and summarized in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_06790

/-- **Unified four-part Proposition 1 synthesis** (`trb_template.tex`, lines 604–608):
1. Closed-loop piecewise-deterministic well-posedness (existence, uniqueness, integral equation,
   accident-load jumps/bounds, and trajectory bounds) under bounded demand and admissible gating.
2. Steady-state risk-neutral explicit balance/gates and risk-averse weighted marginal balance
   `(ME_θ)` with uniform and directional risk shifts (and exact equality at `θ = 0` or `σA = σB`).
3. Finite-horizon Pontryagin bang-bang optimality with sharp switching zero-crossing bounds
   (`k + 1` for equal intensity decay rates, `2(k + 1)` in general).
4. Event-triggered MPC Bellman restriction optimality and linear accident-triggered call bound. -/
theorem proposition_one_complete {T : ℝ} (hT : 0 ≤ T)
    (eventsA eventsB : Finset ℝ) {γA γB κA κB BA LA vfA wA ρcA ρjA BB LB vfB wB ρcB ρjB : ℝ}
    (hγA : 0 ≤ γA) (hγB : 0 ≤ γB) (hκA : 0 ≤ κA) (hκB : 0 ≤ κB) (hBA : 0 < BA) (hLA : 0 < LA)
    (hρcA : 0 < ρcA) (hρjA : ρcA < ρjA) (hvfA : 0 ≤ vfA) (hwA : 0 ≤ wA)
    (hmatchA : vfA * ρcA = wA * (ρjA - ρcA)) (hBB : 0 < BB) (hLB : 0 < LB) (hρcB : 0 < ρcB)
    (hρjB : ρcB < ρjB) (hvfB : 0 ≤ vfB) (hwB : 0 ≤ wB) (hmatchB : vfB * ρcB = wB * (ρjB - ρcB))
    {ubar Dbar : Reservoir → ℝ} {D d u : Reservoir → ℝ → ℝ} (F_ctrl : Finset ℝ)
    (hD_intA : IntegrableOn (D .A) (Icc 0 T)) (hD_intB : IntegrableOn (D .B) (Icc 0 T))
    (hu_intA : IntegrableOn (u .A) (Icc 0 T)) (hu_intB : IntegrableOn (u .B) (Icc 0 T))
    (hD_cont : ∀ r, ∀ t ∈ Ioo 0 T, t ∉ F_ctrl → ContinuousAt (D r) t)
    (hu_cont : ∀ r, ∀ t ∈ Ioo 0 T, t ∉ F_ctrl → ContinuousAt (u r) t)
    (hD_bd : ∀ r, ∀ t ∈ Icc 0 T, 0 ≤ D r t ∧ D r t ≤ Dbar r)
    (hd_le : ∀ r, ∀ t ∈ Icc 0 T, d r t ≤ D r t)
    (hu_adm : ∀ t ∈ Icc 0 T, IsAdmissibleGate ubar d t u) {z₀ : ℝ × ℝ} (hz₀ : 0 ≤ z₀.1 ∧ 0 ≤ z₀.2) :
    (let V0A := triangularNonnegSpeed vfA wA ρcA ρjA
     let V0B := triangularNonnegSpeed vfB wB ρcB ρjB
     let aA := liveAccidentLoad γA eventsA; let aB := liveAccidentLoad γB eventsB
     let gA : ℝ → ℝ → ℝ := fun t ↦ reservoirExpOutflow BA LA (accidentAdjustedSpeed κA (aA t) V0A)
     let gB : ℝ → ℝ → ℝ := fun t ↦ reservoirExpOutflow BB LB (accidentAdjustedSpeed κB (aB t) V0B)
     ∃ z : ℝ → ℝ × ℝ, z 0 = z₀ ∧ ContinuousOn z (Icc 0 T) ∧
       (∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t,
         occupancyPairDrift (D .A) (D .B) gA gB (u .A) (u .B) s (z s)) ∧
       (∀ t ∈ Ioo 0 T, t ∉ (eventsA ∪ eventsB ∪ F_ctrl) →
         HasDerivAt z (occupancyPairDrift (D .A) (D .B) gA gB (u .A) (u .B) t (z t)) t) ∧
       (∀ w : ℝ → ℝ × ℝ, ContinuousOn w (Icc 0 T) → (∀ t ∈ Icc 0 T, w t = z₀ +
         ∫ s in (0 : ℝ)..t, occupancyPairDrift (D .A) (D .B) gA gB (u .A) (u .B) s (w s)) →
         EqOn w z (Icc 0 T)) ∧
       (∀ τ, Tendsto aA (𝓝[>] τ) (𝓝 (aA τ + if τ ∈ eventsA then 1 else 0)) ∧
         Tendsto aB (𝓝[>] τ) (𝓝 (aB τ + if τ ∈ eventsB then 1 else 0)) ∧
         aA τ ≤ eventsA.card ∧ aB τ ≤ eventsB.card) ∧
       (∀ t ∈ Icc 0 T, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2 ∧
         (z t).1 + (z t).2 ≤ z₀.1 + z₀.2 + (Dbar .A + Dbar .B) * t)) ∧
    (∀ (gA gA' gB gB' : ℝ → ℝ) (NcA NcB FA FB cT θ γ σA σB ubarAB ubarBA dAB dBA : ℝ),
      IsUncongestedDischarge gA gA' NcA → IsUncongestedDischarge gB gB' NcB →
      gA' NcA = 0 → gB' NcB = 0 → 0 < cT → 0 ≤ θ → 0 < γ → 0 ≤ σA → 0 ≤ σB →
      gA 0 + gB NcB < FA + FB → gA NcA + gB 0 < FA + FB → FA + FB < gA NcA + gB NcB →
      ∃ NA0 NB0 NAθ NBθ : ℝ,
        NA0 ∈ Ioo 0 NcA ∧ NB0 ∈ Ioo 0 NcB ∧ gA NA0 + gB NB0 = FA + FB ∧
        SatisfiesRiskNeutralME gA' gB' NA0 NB0 ∧
        IsMinOn (fun p ↦ p.1 + p.2) (feasibleOccupancySet gA gB NcA NcB (FA + FB)) (NA0, NB0) ∧
        NAθ ∈ Ioo 0 NcA ∧ NBθ ∈ Ioo 0 NcB ∧ gA NAθ + gB NBθ = FA + FB ∧
        SatisfiesRiskAverseME gA' gB' cT θ γ σA σB NAθ NBθ ∧
        IsMinOn (fun p ↦ riskAverseSteadyCost cT θ γ σA σB p.1 p.2)
          (feasibleOccupancySet gA gB NcA NcB (FA + FB)) (NAθ, NBθ) ∧
        NA0 + NB0 ≤ NAθ + NBθ ∧
        ((θ = 0 ∨ σA = σB) → NAθ = NA0 ∧ NBθ = NB0) ∧
        (0 < θ → σB < σA → NA0 + NB0 < NAθ + NBθ ∧ NAθ < NA0 ∧ NB0 < NBθ ∧
          steadyNetFlowOffset FA FB (gA NA0) (gB NB0) <
            steadyNetFlowOffset FA FB (gA NAθ) (gB NBθ)) ∧
        (steadyGateAB (steadyNetFlowOffset FA FB (gA NAθ) (gB NBθ)) ≤ min ubarAB dAB →
         steadyGateBA (steadyNetFlowOffset FA FB (gA NAθ) (gB NBθ)) ≤ min ubarBA dBA →
         let Δu := steadyNetFlowOffset FA FB (gA NAθ) (gB NBθ)
         (steadyGateAB Δu, steadyGateBA Δu) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA ∧
         IsSteadyStateEquilibrium gA gB FA FB NAθ NBθ (steadyGateAB Δu) (steadyGateBA Δu) ∧
         steadyGateAB Δu * steadyGateBA Δu = 0)) ∧
    ((∀ cT DA DB gAv gBv dlamA dlamB ubarAB ubarBA dAB dBA : ℝ,
       0 ≤ ubarAB → 0 ≤ dAB → 0 ≤ ubarBA → 0 ≤ dBA →
       ∀ (x p : AugmentedMPCState) (w : GatedControl),
         (w.uAB, w.uBA) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA →
         let uOpt := bangBangOptimalControl ubarAB ubarBA dAB dBA (switchingFunctionAB p)
         (uOpt.uAB, uOpt.uBA) ∈ admissibleControlPairSet ubarAB ubarBA dAB dBA ∧
         mpcPontryaginHamiltonian cT DA DB gAv gBv dlamA dlamB x p uOpt ≤
           mpcPontryaginHamiltonian cT DA DB gAv gBv dlamA dlamB x p w) ∧
     (∀ (jumps : List ℝ) (S : ℝ → ℝ) (sameRate : Bool) (pts : List ℝ),
       ContinuousOn S (Icc 0 T) → IsPiecewiseSwitchingODE 0 T jumps S sameRate →
       pts.Pairwise (· < ·) → (∀ t ∈ pts, t ∈ Icc 0 T ∧ S t ≠ 0) →
       (∀ i (hi : i + 1 < pts.length), S (pts[i]) * S (pts[i + 1]) < 0) →
       pts.length - 1 ≤ if sameRate then jumps.length + 1 else 2 * (jumps.length + 1))) ∧
     ((∀ (cT cS θ t₀ tk T_mpc : ℝ), t₀ ≤ tk → tk ≤ T_mpc →
       ∀ {NA_s NB_s lamA_s lamB_s NA_v NB_v lamA_v lamB_v : ℝ → ℝ},
         ContinuousOn NA_s (Icc t₀ T_mpc) → ContinuousOn NB_s (Icc t₀ T_mpc) →
         ContinuousOn lamA_s (Icc t₀ T_mpc) → ContinuousOn lamB_s (Icc t₀ T_mpc) →
         ContinuousOn NA_v (Icc tk T_mpc) → ContinuousOn NB_v (Icc tk T_mpc) →
         ContinuousOn lamA_v (Icc tk T_mpc) → ContinuousOn lamB_v (Icc tk T_mpc) →
         (NA_v tk = NA_s tk ∧ NB_v tk = NB_s tk ∧
           lamA_v tk = lamA_s tk ∧ lamB_v tk = lamB_s tk) →
         (∀ NA_sp NB_sp lamA_sp lamB_sp : ℝ → ℝ,
           ContinuousOn NA_sp (Icc t₀ T_mpc) → ContinuousOn NB_sp (Icc t₀ T_mpc) →
           ContinuousOn lamA_sp (Icc t₀ T_mpc) → ContinuousOn lamB_sp (Icc t₀ T_mpc) →
           EqOn NA_sp NA_s (Icc t₀ tk) → EqOn NB_sp NB_s (Icc t₀ tk) →
           EqOn lamA_sp lamA_s (Icc t₀ tk) → EqOn lamB_sp lamB_s (Icc t₀ tk) →
           EqOn NA_sp NA_v (Icc tk T_mpc) → EqOn NB_sp NB_v (Icc tk T_mpc) →
           EqOn lamA_sp lamA_v (Icc tk T_mpc) → EqOn lamB_sp lamB_v (Icc tk T_mpc) →
           deterministicMPCCost cT cS θ t₀ (T_mpc - t₀) NA_s NB_s
               (meanMomentSol lamA_s lamB_s t₀) (secondMomentSol lamA_s lamB_s t₀) ≤
             deterministicMPCCost cT cS θ t₀ (T_mpc - t₀) NA_sp NB_sp
               (meanMomentSol lamA_sp lamB_sp t₀) (secondMomentSol lamA_sp lamB_sp t₀)) →
         deterministicMPCCost cT cS θ tk (T_mpc - tk) NA_s NB_s
             (meanMomentSol lamA_s lamB_s tk) (secondMomentSol lamA_s lamB_s tk) ≤
           deterministicMPCCost cT cS θ tk (T_mpc - tk) NA_v NB_v
             (meanMomentSol lamA_v lamB_v tk) (secondMomentSol lamA_v lamB_v tk)) ∧
     (∀ (events : Finset ℝ) (N : ℕ),
       (events.filter (fun τ ↦ 0 < τ ∧ τ ≤ T)).card ≤ N →
       eventTriggeredCallCount events T ≤ 1 + N)) := by
  have h1 := proposition_one_risk_aware_reservoir_control hT eventsA eventsB hγA hγB hκA hκB hBA hLA
    hρcA hρjA hvfA hwA hmatchA hBB hLB hρcB hρjB hvfB hwB hmatchB F_ctrl hD_intA hD_intB hu_intA
    hu_intB hD_cont hu_cont hD_bd hd_le hu_adm hz₀
  refine ⟨h1.1, fun gA gA' gB gB' NcA NcB FA FB cT θ γ σA σB ubarAB ubarBA dAB dBA
      hgA hgB hcritA hcritB hcT hθ hγ hσA hσB hFA hFB hFhi ↦ ?_, ⟨h1.2.1, h1.2.2⟩,
      ⟨by
        intro _ _ _ _ _ _ ht₀k htkT _ _ _ _ _ _ _ _ hA hB hlA hlB hAv hBv hlAv hlBv hmat hopt
        exact eventTriggered_optimality_restriction ht₀k htkT hA hB hlA hlB hAv hBv hlAv hlBv
          hmat hopt,
      fun _ _ hN ↦ eventTriggeredCallCount_le hN⟩⟩
  obtain ⟨NA0, NB0, hNA0, hNB0, hbal0, hme0, _⟩ :=
    existsUnique_riskNeutralME_of_highDemand hgA hgB hcritA hcritB hFA hFB hFhi
  obtain ⟨NAθ, NBθ, hNAθ, hNBθ, hbalθ, hmeθ, _⟩ :=
    existsUnique_riskAverseME_of_highDemand hgA hgB hcritA hcritB hcT hθ hσA hσB hFA hFB hFhi
  have hNA0' := Ioo_subset_Ico_self hNA0
  have hNB0' := Ioo_subset_Ico_self hNB0
  have hNAθ' := Ioo_subset_Ico_self hNAθ
  have hNBθ' := Ioo_subset_Ico_self hNBθ
  refine ⟨NA0, NB0, NAθ, NBθ, hNA0, hNB0, hbal0, hme0,
    (strictMin_sum_of_satisfiesRiskNeutralME hgA hgB hNA0' hNB0' hbal0 hme0).1,
    hNAθ, hNBθ, hbalθ, hmeθ,
    (strictMin_riskAverseSteadyCost_of_satisfiesRiskAverseME hgA hgB hcT hθ hσA hσB
      hNAθ' hNBθ' hbalθ hmeθ).1,
    uniform_bias_total_occupancy_le hgA hgB hNA0' hNB0' hbal0 hme0
      (Ioo_subset_Icc_self hNAθ) (Ioo_subset_Icc_self hNBθ) hbalθ,
    fun heq ↦ (fun h ↦ ⟨h.1, h.2.1⟩) (eq_riskNeutral_of_eq_sigma hgA hgB hcT hθ hσA hσB heq
      hNA0' hNB0' hbal0 hme0 hNAθ' hNBθ' hbalθ hmeθ),
    fun hθ_pos hσ_lt ↦ ?_,
    fun hAB hBA ↦ isAdmissible_and_isSteadyStateEquilibrium_steadyGate hbalθ hAB hBA⟩
  have hshift := directional_shift_of_lt_sigma (FA := FA) (FB := FB) hgA hgB hcT hθ_pos hγ
    hσB hσ_lt hNA0' hNB0' hbal0 hme0 hNAθ' hNBθ' hbalθ hmeθ
  exact ⟨uniform_bias_total_occupancy_lt hgA hgB hθ_pos hγ hσ_lt.ne' hNA0' hNB0' hbal0 hme0
    hNAθ' hNBθ' hbalθ hmeθ, hshift.1, hshift.2.1, hshift.2.2.2⟩

end Papers.arxiv_2508_06790
