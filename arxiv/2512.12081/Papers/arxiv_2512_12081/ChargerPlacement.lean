module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Semih Kara, Yasin Sonmez, Can Kizilkale, Alex Kurzhanskiy, Nuno C. Martins, and Murat Arcak,
"Congestion Reduction in EV Charger Placement Using Traffic Equilibrium Models",
arXiv:2512.12081 (v1), https://arxiv.org/abs/2512.12081. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_12081.FlowDecomposition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal EV Charger Placement, Equilibrium Uniqueness, and Greedy Algorithm

This module formalizes the outer EV charging station placement problem (`\eqref{eq:Outeropt}`),
proves uniqueness of equilibrium link flows, charger flows, and total user delay under strictly
monotone delay functions, and models the greedy placement heuristic (`Algorithm \ref{alg:greedyEV}`)
with single-swap local refinement.

## Main declarations

- **Wardrop variational inequality and uniqueness of equilibrium flows**:
  `Papers.arxiv_2512_12081.variational_ineq_of_isWardropEquilibrium`,
  `Papers.arxiv_2512_12081.linkFlowOfRoute_eq_of_isWardropEquilibrium`,
  `Papers.arxiv_2512_12081.chargerFlowOfRoute_eq_of_isWardropEquilibrium`,
  `Papers.arxiv_2512_12081.totalDelay_eq_of_isWardropEquilibrium`.
- **Outer EV charger placement problem and greedy algorithm with single-swap refinement**:
  `Papers.arxiv_2512_12081.placementFinsets`, `Papers.arxiv_2512_12081.IsOptimalPlacement`,
  `Papers.arxiv_2512_12081.exists_optimalPlacement`, `Papers.arxiv_2512_12081.IsGreedyStep`,
  `Papers.arxiv_2512_12081.IsGreedyOutcome`,
  `Papers.arxiv_2512_12081.isGreedyOutcome_subset_and_card`,
  `Papers.arxiv_2512_12081.greedyStep`, `Papers.arxiv_2512_12081.greedyPlacement`,
  `Papers.arxiv_2512_12081.greedyPlacement_isGreedyOutcome`,
  `Papers.arxiv_2512_12081.swapCandidates`, `Papers.arxiv_2512_12081.singleSwapStep`,
  `Papers.arxiv_2512_12081.singleSwapRefine`,
  `Papers.arxiv_2512_12081.singleSwapRefine_le_self`.

## Source correspondence

Formalizes Section IV (`\section{Optimal EV charger placement}`, lines 578–616) of
`2025_version.tex` (`arXiv:2512.12081v1`):
- Well-definedness of $c_d(x^*(S))$ via equilibrium link/charger flow uniqueness:
  `Papers.arxiv_2512_12081.linkFlowOfRoute_eq_of_isWardropEquilibrium`,
  `Papers.arxiv_2512_12081.chargerFlowOfRoute_eq_of_isWardropEquilibrium`,
  `Papers.arxiv_2512_12081.totalDelay_eq_of_isWardropEquilibrium`.
- Outer optimization problem `\eqref{eq:Outeropt}` (lines 581–587):
  `Papers.arxiv_2512_12081.placementFinsets`, `Papers.arxiv_2512_12081.IsOptimalPlacement`,
  `Papers.arxiv_2512_12081.exists_optimalPlacement`.
- Greedy EV Station Placement `Algorithm \ref{alg:greedyEV}` and single-swap refinement
  (lines 593–615): `Papers.arxiv_2512_12081.IsGreedyOutcome`,
  `Papers.arxiv_2512_12081.greedyPlacement`, `Papers.arxiv_2512_12081.singleSwapStep`,
  `Papers.arxiv_2512_12081.singleSwapRefine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12081

open Finset

/-! ### Wardrop variational inequality and uniqueness of equilibrium flows -/

section Uniqueness

private lemma sum_links_eq_sigma {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (g : LinkId Q → ℝ) :
    (∑ u, ∑ v, ∑ e : Q u v, g ⟨u, v, e⟩) = ∑ l : LinkId Q, g l := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun u _ ↦
    (Fintype.sum_sigma (fun y : Σ v, Q u v ↦ g ⟨u, y⟩)).symm

private lemma routeCost_diff_inner {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (f₁ f₂ : RouteFlow Q S O D) :
    (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
      (f₂ i t r - f₁ i t r) *
        (routeCost dLink dCharger benefit f₂ i t r -
          routeCost dLink dCharger benefit f₁ i t r)) =
      (∑ u, ∑ v, ∑ e : Q u v,
        (linkFlowOfRoute f₂ e - linkFlowOfRoute f₁ e) *
          (dLink e (linkFlowOfRoute f₂ e) - dLink e (linkFlowOfRoute f₁ e))) +
      (∑ c : ↥S,
        (chargerFlowOfRoute f₂ c - chargerFlowOfRoute f₁ c) *
          (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) := by
  have hdiff_cost : ∀ (i : Fin N) (t : AgentCategory) (r : Route Q S (O i) (D i)),
      routeCost dLink dCharger benefit f₂ i t r - routeCost dLink dCharger benefit f₁ i t r =
        (∑ l : LinkId Q, r.linkWeight l.2.2 *
          (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))) +
        (∑ c : ↥S, r.chargerWeight c *
          (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) := by
    intro i t r
    have hbase : ∀ (a₁ b₁ a₂ b₂ : ℝ), (a₂ + b₂) - (a₁ + b₁) = (a₂ - a₁) + (b₂ - b₁) :=
      fun _ _ _ _ ↦ by ring
    have hsum :
        ((∑ u, ∑ v, ∑ e : Q u v, r.linkWeight e * dLink e (linkFlowOfRoute f₂ e)) +
          ∑ c : ↥S, r.chargerWeight c * dCharger c.1 (chargerFlowOfRoute f₂ c)) -
        ((∑ u, ∑ v, ∑ e : Q u v, r.linkWeight e * dLink e (linkFlowOfRoute f₁ e)) +
          ∑ c : ↥S, r.chargerWeight c * dCharger c.1 (chargerFlowOfRoute f₁ c)) =
        (∑ l : LinkId Q, r.linkWeight l.2.2 *
          (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))) +
        (∑ c : ↥S, r.chargerWeight c *
          (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) := by
      rw [hbase,
        sum_links_eq_sigma (fun l ↦ r.linkWeight l.2.2 * dLink l.2.2 (linkFlowOfRoute f₂ l.2.2)),
        sum_links_eq_sigma (fun l ↦ r.linkWeight l.2.2 * dLink l.2.2 (linkFlowOfRoute f₁ l.2.2)),
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    cases t
    · rw [routeCost_F1, routeCost_F1]; exact hsum
    · rw [routeCost_F2, routeCost_F2]; exact hsum
    · rw [routeCost_F3, routeCost_F3, sub_sub_sub_cancel_right]; exact hsum
  have h1 : (∑ l : LinkId Q,
        (linkFlowOfRoute f₂ l.2.2 - linkFlowOfRoute f₁ l.2.2) *
          (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))) =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
        (f₂ i t r - f₁ i t r) * (∑ l : LinkId Q, r.linkWeight l.2.2 *
          (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))) := by
    simp only [linkFlowOfRoute_apply, ← Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ c : ↥S,
        (chargerFlowOfRoute f₂ c - chargerFlowOfRoute f₁ c) *
          (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) =
      ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
        (f₂ i t r - f₁ i t r) * (∑ c : ↥S, r.chargerWeight c *
          (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) := by
    simp only [chargerFlowOfRoute_def, chargerFlowOfRouteByCat_def, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sum_links_eq_sigma (fun l ↦ (linkFlowOfRoute f₂ l.2.2 - linkFlowOfRoute f₁ l.2.2) *
      (dLink l.2.2 (linkFlowOfRoute f₂ l.2.2) - dLink l.2.2 (linkFlowOfRoute f₁ l.2.2))),
    h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hdiff_cost i t r, mul_add]

/-- **Wardrop variational inequality**: at any Wardrop equilibrium `f`, every feasible route flow
`g` satisfies `∑_{i,t,r} (g_{i,t,r} - f_{i,t,r}) u^{(i,t)}_r(f) ≥ 0`. -/
theorem variational_ineq_of_isWardropEquilibrium {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {f g : RouteFlow Q S O D}
    (hf : IsFeasibleRouteFlow q f) (hg : IsFeasibleRouteFlow q g)
    (heq : IsWardropEquilibrium dLink dCharger benefit f) :
    0 ≤ ∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
      (g i t r - f i t r) * routeCost dLink dCharger benefit f i t r := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
  by_cases hpos : ∃ r₁ ∈ feasibleRoutes Q S (O i) (D i) t, 0 < f i t r₁
  · obtain ⟨r₁, hr₁, hpos₁⟩ := hpos
    let c₀ := routeCost dLink dCharger benefit f i t r₁
    have hterm : ∀ r ∈ feasibleRoutes Q S (O i) (D i) t,
        (g i t r - f i t r) * c₀ ≤
          (g i t r - f i t r) * routeCost dLink dCharger benefit f i t r := by
      intro r hr
      have hle : c₀ ≤ routeCost dLink dCharger benefit f i t r := heq i t r₁ hr₁ r hr hpos₁
      rcases eq_or_lt_of_le (hf.nonneg i t r) with hf0 | hfpos
      · have hdiff : 0 ≤ g i t r - f i t r := by linarith [hg.nonneg i t r]
        exact mul_le_mul_of_nonneg_left hle hdiff
      · have hge : routeCost dLink dCharger benefit f i t r ≤ c₀ := heq i t r hr r₁ hr₁ hfpos
        rw [le_antisymm hge hle]
    have hsum_c0 : (∑ r ∈ feasibleRoutes Q S (O i) (D i) t, (g i t r - f i t r) * c₀) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hg.sum_eq i t, hf.sum_eq i t, sub_self,
        zero_mul]
    exact hsum_c0 ▸ Finset.sum_le_sum hterm
  · push Not at hpos
    have hf0 : ∀ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r = 0 :=
      fun r hr ↦ le_antisymm (hpos r hr) (hf.nonneg i t r)
    have hq0 : q i t = 0 := by
      rw [← hf.sum_eq i t]
      exact Finset.sum_eq_zero hf0
    have hg0 : ∀ r ∈ feasibleRoutes Q S (O i) (D i) t, g i t r = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hg.nonneg i t r).mp (hq0 ▸ hg.sum_eq i t)
    refine le_of_eq (Finset.sum_eq_zero fun r hr ↦ ?_).symm
    rw [hg0 r hr, hf0 r hr, sub_self, zero_mul]

/-- **Uniqueness of Wardrop equilibrium link flows**: under strictly monotone increasing link
delays and monotone non-decreasing charger delays on `[0, ∞)`, all Wardrop equilibria induce the
exact same aggregate link flows. -/
theorem linkFlowOfRoute_eq_of_isWardropEquilibrium {V : Type*} [DecidableEq V]
    {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {f₁ f₂ : RouteFlow Q S O D}
    (hdLink_smono : ∀ ⦃u v : V⦄ (e : Q u v), StrictMonoOn (dLink e) (Set.Ici 0))
    (hdCharger_mono : ∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0))
    (hf₁ : IsFeasibleRouteFlow q f₁) (hf₂ : IsFeasibleRouteFlow q f₂)
    (heq₁ : IsWardropEquilibrium dLink dCharger benefit f₁)
    (heq₂ : IsWardropEquilibrium dLink dCharger benefit f₂) :
    linkFlowOfRoute f₁ = linkFlowOfRoute f₂ := by
  have hvi₁ := variational_ineq_of_isWardropEquilibrium hf₁ hf₂ heq₁
  have hvi₂ := variational_ineq_of_isWardropEquilibrium hf₂ hf₁ heq₂
  have hinner_nonpos : (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
      (f₂ i t r - f₁ i t r) *
        (routeCost dLink dCharger benefit f₂ i t r -
          routeCost dLink dCharger benefit f₁ i t r)) ≤ 0 := by
    have hsum : (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (f₂ i t r - f₁ i t r) * routeCost dLink dCharger benefit f₁ i t r) +
        (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (f₁ i t r - f₂ i t r) * routeCost dLink dCharger benefit f₂ i t r) =
        -(∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (f₂ i t r - f₁ i t r) *
            (routeCost dLink dCharger benefit f₂ i t r -
              routeCost dLink dCharger benefit f₁ i t r)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    linarith
  rw [routeCost_diff_inner] at hinner_nonpos
  have hlink_nn : ∀ u v (e : Q u v),
      0 ≤ (linkFlowOfRoute f₂ e - linkFlowOfRoute f₁ e) *
        (dLink e (linkFlowOfRoute f₂ e) - dLink e (linkFlowOfRoute f₁ e)) := by
    intro u v e
    have hx₁ := linkFlowOfRoute_nonneg hf₁.1 u v e
    have hx₂ := linkFlowOfRoute_nonneg hf₂.1 u v e
    rcases le_total (linkFlowOfRoute f₁ e) (linkFlowOfRoute f₂ e) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ((hdLink_smono e).monotoneOn hx₁ hx₂ h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr ((hdLink_smono e).monotoneOn hx₂ hx₁ h))
  have hchg_nn : ∀ c : ↥S,
      0 ≤ (chargerFlowOfRoute f₂ c - chargerFlowOfRoute f₁ c) *
        (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c)) := by
    intro c
    have hc₁ := chargerFlowOfRoute_nonneg hf₁.1 c
    have hc₂ := chargerFlowOfRoute_nonneg hf₂.1 c
    rcases le_total (chargerFlowOfRoute f₁ c) (chargerFlowOfRoute f₂ c) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hdCharger_mono c hc₁ hc₂ h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (hdCharger_mono c hc₂ hc₁ h))
  have hsum_chg_nn : 0 ≤ ∑ c : ↥S,
      (chargerFlowOfRoute f₂ c - chargerFlowOfRoute f₁ c) *
        (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c)) :=
    Finset.sum_nonneg fun c _ ↦ hchg_nn c
  have hsum_link_zero : (∑ u, ∑ v, ∑ e : Q u v,
      (linkFlowOfRoute f₂ e - linkFlowOfRoute f₁ e) *
        (dLink e (linkFlowOfRoute f₂ e) - dLink e (linkFlowOfRoute f₁ e))) = 0 :=
    le_antisymm (by linarith)
      (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
        hlink_nn u v e)
  funext u v e
  have hu := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
    Finset.sum_nonneg fun v' _ ↦ Finset.sum_nonneg fun e' _ ↦ hlink_nn u' v' e').mp
    hsum_link_zero u (Finset.mem_univ u)
  have hv := (Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦
    Finset.sum_nonneg fun e' _ ↦ hlink_nn u v' e').mp hu v (Finset.mem_univ v)
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hlink_nn u v e').mp
    hv e (Finset.mem_univ e)
  rcases mul_eq_zero.mp he with hsub | hdsub
  · linarith
  · exact ((hdLink_smono e).injOn (linkFlowOfRoute_nonneg hf₂.1 u v e)
      (linkFlowOfRoute_nonneg hf₁.1 u v e) (sub_eq_zero.mp hdsub)).symm

/-- **Uniqueness of Wardrop equilibrium charger flows**: under monotone non-decreasing link delays
and strictly monotone increasing charger delays on `[0, ∞)`, all Wardrop equilibria induce the
exact same aggregate charger flows. -/
theorem chargerFlowOfRoute_eq_of_isWardropEquilibrium {V : Type*} [DecidableEq V]
    {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {f₁ f₂ : RouteFlow Q S O D}
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hdCharger_smono : ∀ c : ↥S, StrictMonoOn (dCharger c.1) (Set.Ici 0))
    (hf₁ : IsFeasibleRouteFlow q f₁) (hf₂ : IsFeasibleRouteFlow q f₂)
    (heq₁ : IsWardropEquilibrium dLink dCharger benefit f₁)
    (heq₂ : IsWardropEquilibrium dLink dCharger benefit f₂) :
    chargerFlowOfRoute f₁ = chargerFlowOfRoute f₂ := by
  have hvi₁ := variational_ineq_of_isWardropEquilibrium hf₁ hf₂ heq₁
  have hvi₂ := variational_ineq_of_isWardropEquilibrium hf₂ hf₁ heq₂
  have hinner_nonpos : (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
      (f₂ i t r - f₁ i t r) *
        (routeCost dLink dCharger benefit f₂ i t r -
          routeCost dLink dCharger benefit f₁ i t r)) ≤ 0 := by
    have hsum : (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (f₂ i t r - f₁ i t r) * routeCost dLink dCharger benefit f₁ i t r) +
        (∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (f₁ i t r - f₂ i t r) * routeCost dLink dCharger benefit f₂ i t r) =
        -(∑ i, ∑ t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t,
          (f₂ i t r - f₁ i t r) *
            (routeCost dLink dCharger benefit f₂ i t r -
              routeCost dLink dCharger benefit f₁ i t r)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    linarith
  rw [routeCost_diff_inner] at hinner_nonpos
  have hlink_nn : ∀ u v (e : Q u v),
      0 ≤ (linkFlowOfRoute f₂ e - linkFlowOfRoute f₁ e) *
        (dLink e (linkFlowOfRoute f₂ e) - dLink e (linkFlowOfRoute f₁ e)) := by
    intro u v e
    have hx₁ := linkFlowOfRoute_nonneg hf₁.1 u v e
    have hx₂ := linkFlowOfRoute_nonneg hf₂.1 u v e
    rcases le_total (linkFlowOfRoute f₁ e) (linkFlowOfRoute f₂ e) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hdLink_mono e hx₁ hx₂ h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (hdLink_mono e hx₂ hx₁ h))
  have hchg_nn : ∀ c : ↥S,
      0 ≤ (chargerFlowOfRoute f₂ c - chargerFlowOfRoute f₁ c) *
        (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c)) := by
    intro c
    have hc₁ := chargerFlowOfRoute_nonneg hf₁.1 c
    have hc₂ := chargerFlowOfRoute_nonneg hf₂.1 c
    rcases le_total (chargerFlowOfRoute f₁ c) (chargerFlowOfRoute f₂ c) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr ((hdCharger_smono c).monotoneOn hc₁ hc₂ h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr ((hdCharger_smono c).monotoneOn hc₂ hc₁ h))
  have hsum_link_nn : 0 ≤ ∑ u, ∑ v, ∑ e : Q u v,
      (linkFlowOfRoute f₂ e - linkFlowOfRoute f₁ e) *
        (dLink e (linkFlowOfRoute f₂ e) - dLink e (linkFlowOfRoute f₁ e)) :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      hlink_nn u v e
  have hsum_chg_zero : (∑ c : ↥S,
      (chargerFlowOfRoute f₂ c - chargerFlowOfRoute f₁ c) *
        (dCharger c.1 (chargerFlowOfRoute f₂ c) - dCharger c.1 (chargerFlowOfRoute f₁ c))) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun c _ ↦ hchg_nn c)
  funext c
  have hc := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ hchg_nn c').mp
    hsum_chg_zero c (Finset.mem_univ c)
  rcases mul_eq_zero.mp hc with hsub | hdsub
  · linarith
  · exact ((hdCharger_smono c).injOn (chargerFlowOfRoute_nonneg hf₂.1 c)
      (chargerFlowOfRoute_nonneg hf₁.1 c) (sub_eq_zero.mp hdsub)).symm

/-- **Uniqueness of equilibrium total user delay**: under strictly monotone increasing link and
charger delays on `[0, ∞)`, `totalDelay dLink dCharger f` is invariant across all Wardrop
equilibria `f` for a given charger placement `S`, making `c_d(x^*(S))` well-defined. -/
theorem totalDelay_eq_of_isWardropEquilibrium {V : Type*} [DecidableEq V]
    {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {f₁ f₂ : RouteFlow Q S O D}
    (hdLink_smono : ∀ ⦃u v : V⦄ (e : Q u v), StrictMonoOn (dLink e) (Set.Ici 0))
    (hdCharger_smono : ∀ c : ↥S, StrictMonoOn (dCharger c.1) (Set.Ici 0))
    (hf₁ : IsFeasibleRouteFlow q f₁) (hf₂ : IsFeasibleRouteFlow q f₂)
    (heq₁ : IsWardropEquilibrium dLink dCharger benefit f₁)
    (heq₂ : IsWardropEquilibrium dLink dCharger benefit f₂) :
    totalDelay dLink dCharger f₁ = totalDelay dLink dCharger f₂ := by
  have hlink := linkFlowOfRoute_eq_of_isWardropEquilibrium
    hdLink_smono (fun c ↦ (hdCharger_smono c).monotoneOn) hf₁ hf₂ heq₁ heq₂
  have hchg := chargerFlowOfRoute_eq_of_isWardropEquilibrium
    (fun {_ _} e ↦ (hdLink_smono e).monotoneOn) hdCharger_smono hf₁ hf₂ heq₁ heq₂
  rw [totalDelay_def, totalDelay_def, hlink, hchg]

end Uniqueness

/-! ### Outer EV charger placement problem and greedy algorithm -/

section OuterOptimization

variable {V : Type*}

/-- Candidate subsets `S ⊆ Vc` of cardinality `ns` for the outer EV charger placement problem. -/
def placementFinsets (Vc : Finset V) (ns : ℕ) : Finset (Finset V) :=
  Vc.powersetCard ns

theorem placementFinsets_def (Vc : Finset V) (ns : ℕ) :
    placementFinsets Vc ns = Vc.powersetCard ns := rfl

@[simp, grind =] theorem mem_placementFinsets {Vc S : Finset V} {ns : ℕ} :
    S ∈ placementFinsets Vc ns ↔ S ⊆ Vc ∧ S.card = ns :=
  Finset.mem_powersetCard

/-- Optimality predicate for the outer EV charger placement problem `\eqref{eq:Outeropt}`:
`S ⊆ Vc` has cardinality `ns` and minimizes `evalDelay` over all subsets of `Vc` of size `ns`. -/
def IsOptimalPlacement (evalDelay : Finset V → ℝ) (Vc : Finset V) (ns : ℕ)
    (S : Finset V) : Prop :=
  S ∈ placementFinsets Vc ns ∧ ∀ T ∈ placementFinsets Vc ns, evalDelay S ≤ evalDelay T

theorem isOptimalPlacement_def (evalDelay : Finset V → ℝ) (Vc : Finset V) (ns : ℕ)
    (S : Finset V) :
    IsOptimalPlacement evalDelay Vc ns S ↔
      S ∈ placementFinsets Vc ns ∧ ∀ T ∈ placementFinsets Vc ns, evalDelay S ≤ evalDelay T :=
  Iff.rfl

/-- **Existence of an optimal EV charger placement**: whenever `ns ≤ Vc.card`, the finite outer
placement problem `\eqref{eq:Outeropt}` attains a global minimum. -/
theorem exists_optimalPlacement (evalDelay : Finset V → ℝ) (Vc : Finset V) {ns : ℕ}
    (hns : ns ≤ Vc.card) :
    ∃ S : Finset V, IsOptimalPlacement evalDelay Vc ns S := by
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (placementFinsets Vc ns) evalDelay
    (Finset.powersetCard_nonempty.mpr hns)
  exact ⟨S, hS, hmin⟩

section Greedy

variable [DecidableEq V]

/-- Single greedy augmentation step of `Algorithm 1`: `S'` is obtained from `S` by inserting a
candidate location `e ∈ Vc \ S` minimizing `evalDelay (insert e S)`. -/
def IsGreedyStep (evalDelay : Finset V → ℝ) (Vc : Finset V) (S S' : Finset V) : Prop :=
  ∃ e ∈ Vc \ S, S' = insert e S ∧ ∀ e' ∈ Vc \ S, evalDelay (insert e S) ≤ evalDelay (insert e' S)

theorem isGreedyStep_def (evalDelay : Finset V → ℝ) (Vc : Finset V) (S S' : Finset V) :
    IsGreedyStep evalDelay Vc S S' ↔
      ∃ e ∈ Vc \ S, S' = insert e S ∧
        ∀ e' ∈ Vc \ S, evalDelay (insert e S) ≤ evalDelay (insert e' S) := Iff.rfl

/-- Relational specification of `Algorithm 1` (`Greedy EV Station Placement`) capturing all valid
tie-breaking trajectories from `∅` to a `k`-station placement. -/
inductive IsGreedyOutcome (evalDelay : Finset V → ℝ) (Vc : Finset V) : ℕ → Finset V → Prop
  | zero : IsGreedyOutcome evalDelay Vc 0 ∅
  | step {k : ℕ} {S S' : Finset V} :
      IsGreedyOutcome evalDelay Vc k S → IsGreedyStep evalDelay Vc S S' →
      IsGreedyOutcome evalDelay Vc (k + 1) S'

/-- Every `k`-step outcome of `Algorithm 1` is a subset of `Vc` of cardinality `k`. -/
theorem isGreedyOutcome_subset_and_card {evalDelay : Finset V → ℝ} {Vc : Finset V} {k : ℕ}
    {S : Finset V} (h : IsGreedyOutcome evalDelay Vc k S) :
    S ⊆ Vc ∧ S.card = k := by
  induction h with
  | zero => exact ⟨Finset.empty_subset Vc, Finset.card_empty⟩
  | step _ hstep ih =>
      obtain ⟨e, he, rfl, _⟩ := hstep
      rw [Finset.mem_sdiff] at he
      exact ⟨Finset.insert_subset he.1 ih.1, by rw [Finset.card_insert_of_notMem he.2, ih.2]⟩

/-- Deterministic greedy augmentation step selecting a minimizer `e* ∈ Vc \ S` of
`evalDelay (insert e S)` when `Vc \ S` is nonempty. -/
noncomputable def greedyStep (evalDelay : Finset V → ℝ) (Vc S : Finset V) : Finset V :=
  if h : (Vc \ S).Nonempty then
    insert
      (Classical.choose (Finset.exists_min_image (Vc \ S) (fun e ↦ evalDelay (insert e S)) h))
      S
  else S

theorem greedyStep_def (evalDelay : Finset V → ℝ) (Vc S : Finset V) :
    greedyStep evalDelay Vc S =
      if h : (Vc \ S).Nonempty then
        insert
          (Classical.choose (Finset.exists_min_image (Vc \ S) (fun e ↦ evalDelay (insert e S)) h))
          S
      else S := rfl

/-- When `Vc \ S` is nonempty, `greedyStep` satisfies `IsGreedyStep`. -/
theorem greedyStep_isGreedyStep (evalDelay : Finset V → ℝ) (Vc S : Finset V)
    (hne : (Vc \ S).Nonempty) :
    IsGreedyStep evalDelay Vc S (greedyStep evalDelay Vc S) := by
  rw [greedyStep_def, dite_eq_left_of_eq_true (eq_true hne)]
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (Vc \ S) (fun e ↦ evalDelay (insert e S)) hne)
  exact ⟨_, hspec.1, rfl, hspec.2⟩

/-- Deterministic greedy EV station placement (`Algorithm 1`) starting from `∅` and adding `ns`
stations incrementally. -/
noncomputable def greedyPlacement (evalDelay : Finset V → ℝ) (Vc : Finset V) : ℕ → Finset V
  | 0 => ∅
  | k + 1 => greedyStep evalDelay Vc (greedyPlacement evalDelay Vc k)

@[simp] theorem greedyPlacement_zero (evalDelay : Finset V → ℝ) (Vc : Finset V) :
    greedyPlacement evalDelay Vc 0 = ∅ := rfl

@[simp] theorem greedyPlacement_succ (evalDelay : Finset V → ℝ) (Vc : Finset V) (k : ℕ) :
    greedyPlacement evalDelay Vc (k + 1) =
      greedyStep evalDelay Vc (greedyPlacement evalDelay Vc k) := rfl

/-- Whenever `ns ≤ Vc.card`, `greedyPlacement evalDelay Vc ns` is a valid `IsGreedyOutcome`. -/
theorem greedyPlacement_isGreedyOutcome (evalDelay : Finset V → ℝ) (Vc : Finset V) :
    ∀ {ns : ℕ}, ns ≤ Vc.card → IsGreedyOutcome evalDelay Vc ns (greedyPlacement evalDelay Vc ns)
  | 0, _ => IsGreedyOutcome.zero
  | k + 1, hk => by
      have ih := greedyPlacement_isGreedyOutcome evalDelay Vc (Nat.le_of_succ_le hk)
      obtain ⟨hsub, hcard⟩ := isGreedyOutcome_subset_and_card ih
      have hne : (Vc \ greedyPlacement evalDelay Vc k).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hVc
        have := Finset.card_le_card hVc
        omega
      exact IsGreedyOutcome.step ih (greedyStep_isGreedyStep evalDelay Vc _ hne)

theorem greedyPlacement_subset (evalDelay : Finset V → ℝ) (Vc : Finset V) {ns : ℕ}
    (hns : ns ≤ Vc.card) :
    greedyPlacement evalDelay Vc ns ⊆ Vc :=
  (isGreedyOutcome_subset_and_card (greedyPlacement_isGreedyOutcome evalDelay Vc hns)).1

theorem greedyPlacement_card (evalDelay : Finset V → ℝ) (Vc : Finset V) {ns : ℕ}
    (hns : ns ≤ Vc.card) :
    (greedyPlacement evalDelay Vc ns).card = ns :=
  (isGreedyOutcome_subset_and_card (greedyPlacement_isGreedyOutcome evalDelay Vc hns)).2

/-- Candidate placements reachable from `S` in at most one single-swap exchange (`S` itself or
`insert v (S.erase u)` for `u ∈ S` and `v ∈ Vc \ S`). -/
def swapCandidates (Vc S : Finset V) : Finset (Finset V) :=
  insert S ((S ×ˢ (Vc \ S)).image fun p ↦ insert p.2 (S.erase p.1))

theorem swapCandidates_def (Vc S : Finset V) :
    swapCandidates Vc S = insert S ((S ×ˢ (Vc \ S)).image fun p ↦ insert p.2 (S.erase p.1)) := rfl

/-- Single-swap local refinement step (`Algorithm 1` optional refinement) selecting a placement in
`swapCandidates Vc S` that minimizes `evalDelay`. -/
noncomputable def singleSwapStep (evalDelay : Finset V → ℝ) (Vc S : Finset V) : Finset V :=
  Classical.choose
    (Finset.exists_min_image (swapCandidates Vc S) evalDelay ⟨S, Finset.mem_insert_self S _⟩)

theorem singleSwapStep_subset (evalDelay : Finset V → ℝ) {Vc S : Finset V} (hS : S ⊆ Vc) :
    singleSwapStep evalDelay Vc S ⊆ Vc := by
  have hmem : singleSwapStep evalDelay Vc S ∈ swapCandidates Vc S :=
    (Classical.choose_spec (Finset.exists_min_image (swapCandidates Vc S) evalDelay
      ⟨S, Finset.mem_insert_self S _⟩)).1
  rw [swapCandidates_def, Finset.mem_insert, Finset.mem_image] at hmem
  rcases hmem with heq | ⟨⟨u, v⟩, hp, heq⟩
  · rw [heq]; exact hS
  · rw [← heq]
    rw [Finset.mem_product, Finset.mem_sdiff] at hp
    exact Finset.insert_subset hp.2.1 ((Finset.erase_subset u S).trans hS)

theorem singleSwapStep_card (evalDelay : Finset V → ℝ) (Vc S : Finset V) :
    (singleSwapStep evalDelay Vc S).card = S.card := by
  have hmem : singleSwapStep evalDelay Vc S ∈ swapCandidates Vc S :=
    (Classical.choose_spec (Finset.exists_min_image (swapCandidates Vc S) evalDelay
      ⟨S, Finset.mem_insert_self S _⟩)).1
  rw [swapCandidates_def, Finset.mem_insert, Finset.mem_image] at hmem
  rcases hmem with heq | ⟨⟨u, v⟩, hp, heq⟩
  · rw [heq]
  · rw [← heq]
    rw [Finset.mem_product, Finset.mem_sdiff] at hp
    have hv : v ∉ S.erase u := fun h ↦ hp.2.2 (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hv, Finset.card_erase_of_mem hp.1]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hp.1⟩
    omega

theorem singleSwapStep_le_self (evalDelay : Finset V → ℝ) (Vc S : Finset V) :
    evalDelay (singleSwapStep evalDelay Vc S) ≤ evalDelay S :=
  (Classical.choose_spec (Finset.exists_min_image (swapCandidates Vc S) evalDelay
    ⟨S, Finset.mem_insert_self S _⟩)).2 S (Finset.mem_insert_self S _)

theorem singleSwapStep_le_swap (evalDelay : Finset V → ℝ) (Vc S : Finset V)
    {u v : V} (hu : u ∈ S) (hv : v ∈ Vc \ S) :
    evalDelay (singleSwapStep evalDelay Vc S) ≤ evalDelay (insert v (S.erase u)) := by
  refine (Classical.choose_spec (Finset.exists_min_image (swapCandidates Vc S) evalDelay
    ⟨S, Finset.mem_insert_self S _⟩)).2 _ ?_
  rw [swapCandidates_def]
  exact Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)

/-- Iterated single-swap local refinement (`k` rounds of `singleSwapStep`). -/
noncomputable def singleSwapRefine (evalDelay : Finset V → ℝ) (Vc : Finset V) (k : ℕ)
    (S : Finset V) : Finset V :=
  (singleSwapStep evalDelay Vc)^[k] S

theorem singleSwapRefine_subset (evalDelay : Finset V → ℝ) (Vc : Finset V) :
    ∀ (k : ℕ) {S : Finset V}, S ⊆ Vc → singleSwapRefine evalDelay Vc k S ⊆ Vc
  | 0, _, hS => hS
  | k + 1, S, hS => by
      rw [singleSwapRefine, Function.iterate_succ_apply']
      exact singleSwapStep_subset evalDelay (singleSwapRefine_subset evalDelay Vc k hS)

theorem singleSwapRefine_card (evalDelay : Finset V → ℝ) (Vc : Finset V) :
    ∀ (k : ℕ) (S : Finset V), (singleSwapRefine evalDelay Vc k S).card = S.card
  | 0, _ => rfl
  | k + 1, S => by
      rw [singleSwapRefine, Function.iterate_succ_apply']
      exact (singleSwapStep_card evalDelay Vc _).trans (singleSwapRefine_card evalDelay Vc k S)

theorem singleSwapRefine_le_self (evalDelay : Finset V → ℝ) (Vc : Finset V) :
    ∀ (k : ℕ) (S : Finset V), evalDelay (singleSwapRefine evalDelay Vc k S) ≤ evalDelay S
  | 0, _ => le_rfl
  | k + 1, S => by
      rw [singleSwapRefine, Function.iterate_succ_apply']
      exact (singleSwapStep_le_self evalDelay Vc _).trans
        (singleSwapRefine_le_self evalDelay Vc k S)

end Greedy

end OuterOptimization

end Papers.arxiv_2512_12081
