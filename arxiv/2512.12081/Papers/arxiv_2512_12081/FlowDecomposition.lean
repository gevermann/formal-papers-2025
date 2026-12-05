module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Semih Kara, Yasin Sonmez, Can Kizilkale, Alex Kurzhanskiy, Nuno C. Martins, and Murat Arcak,
"Congestion Reduction in EV Charger Placement Using Traffic Equilibrium Models",
arXiv:2512.12081 (v1), https://arxiv.org/abs/2512.12081. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_12081.LinkFormulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Commodity Flow Decomposition and Route–Link Equivalence

This module establishes the two-way equivalence between the route-flow congestion game and the
link-space optimization problem `(CP)` via multi-commodity flow decomposition, proves existence
of global minimizers for `(CP)`, and exhibits a concrete three-vertex non-vacuity witness.

## Main declarations

- **Route-to-link projection and preservation of feasibility and objective**:
  `Papers.arxiv_2512_12081.routeFlowToLinkFlow`,
  `Papers.arxiv_2512_12081.totalLinkFlow_routeFlowToLinkFlow`,
  `Papers.arxiv_2512_12081.totalChargerFlow_routeFlowToLinkFlow`,
  `Papers.arxiv_2512_12081.isFeasibleLinkFlow_routeFlowToLinkFlow`,
  `Papers.arxiv_2512_12081.cpObjective_routeFlowToLinkFlow`,
  `Papers.arxiv_2512_12081.cpTotalDelay_routeFlowToLinkFlow`.
- **Multi-commodity flow decomposition and two-way minimizer equivalence**:
  `Papers.arxiv_2512_12081.exists_routeFlow_of_isFeasibleLinkFlow`,
  `Papers.arxiv_2512_12081.isMinOn_routeFlowToLinkFlow_of_isMinOn`,
  `Papers.arxiv_2512_12081.exists_routeFlow_isMinOn_of_isMinOn_linkFlow`,
  `Papers.arxiv_2512_12081.linkFlowOfRoute_eq_of_isMinOn_pos`,
  `Papers.arxiv_2512_12081.exists_linkFlow_minimizer`,
  `Papers.arxiv_2512_12081.exists_nontrivial_linkFlow_minimizer_fin3`.

## Source correspondence

Formalizes the route–link equivalence of Section II-B (`\subsection{Nash Equilibrium over link
flows}`, lines 254–411, and Section V-C, lines 724–731) of
`2025_version.tex` (`arXiv:2512.12081v1`):
- Forward projection from feasible route flows `f` to feasible link flows `(x, \hat{x})`:
  `Papers.arxiv_2512_12081.routeFlowToLinkFlow`,
  `Papers.arxiv_2512_12081.isFeasibleLinkFlow_routeFlowToLinkFlow`,
  `Papers.arxiv_2512_12081.cpObjective_routeFlowToLinkFlow`.
- Multi-commodity flow decomposition of feasible link flows into route flows:
  `Papers.arxiv_2512_12081.exists_routeFlow_of_isFeasibleLinkFlow`.
- Two-way equivalence of global minimizers between `\eqref{eq:EPOPT}` and `\eqref{prob:CP}`:
  `Papers.arxiv_2512_12081.isMinOn_routeFlowToLinkFlow_of_isMinOn`,
  `Papers.arxiv_2512_12081.exists_routeFlow_isMinOn_of_isMinOn_linkFlow`,
  `Papers.arxiv_2512_12081.linkFlowOfRoute_eq_of_isMinOn_pos`,
  `Papers.arxiv_2512_12081.exists_linkFlow_minimizer`.

## Formalization Notes

Theorem 1 and Lemma 1 in `arXiv:2512.12081v1` omit continuity of link
and charger delays on `[0, ∞)`; see `DiscontinuityErratum.lean` and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2512_12081

open Finset

/-! ### Route–link formulation equivalence -/

section RouteLinkEquivalence

private lemma sum_assignment_apply {α V : Type*} {Q : V → V → Type*} (s : Finset α)
    (g : α → TauCeti.Assignment Q ℝ) {u v : V} (e : Q u v) :
    (∑ a ∈ s, g a) e = ∑ a ∈ s, g a e := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (g a e + ·) ih

private lemma sum_route_univ {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (S : Finset V) (o d : V) (g : Route Q S o d → ℝ) :
    (∑ r : Route Q S o d, g r) =
      (∑ p ∈ TauCeti.simplePathFinset Q o d, g (.nonCharging p)) +
      (∑ c : ↥S, ∑ p₁ ∈ TauCeti.simplePathFinset Q o c.1,
        ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 d, g (.charging c p₁ p₂)) := by
  let _ : ∀ a b : V, Fintype (TauCeti.SimplePath Q a b) := fun a b ↦ Fintype.ofFinite _
  have hsp : ∀ a b : V, TauCeti.simplePathFinset Q a b = Finset.univ :=
    fun a b ↦ Finset.ext fun p ↦ by simp [TauCeti.mem_simplePathFinset]
  rw [← Equiv.sum_comp (routeEquivSum Q S o d).symm, Fintype.sum_sum_type]
  simp only [hsp, Fintype.sum_sigma, Fintype.sum_prod_type]
  rfl

/-- Maps a route-flow assignment `f` to its induced link-flow decomposition `LinkFlow` by summing
path incidences across non-charging and charging routes. -/
noncomputable def routeFlowToLinkFlow {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (f : RouteFlow Q S O D) : LinkFlow Q S N where
  pre i t c :=
    ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
      TauCeti.walkAssignment p₁.1
        (∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), f i t (.charging c p₁ p₂))
  post i t c :=
    ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i),
      TauCeti.walkAssignment p₂.1
        (∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1, f i t (.charging c p₁ p₂))
  nonCharging i t :=
    ∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i),
      TauCeti.walkAssignment p.1 (f i t (.nonCharging p))
  chargerDemand i t c :=
    ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
      ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), f i t (.charging c p₁ p₂)

theorem routeFlowToLinkFlow_def {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (f : RouteFlow Q S O D) :
    routeFlowToLinkFlow f =
      { pre := fun i t c ↦
          ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
            TauCeti.walkAssignment p₁.1
              (∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), f i t (.charging c p₁ p₂))
        post := fun i t c ↦
          ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i),
            TauCeti.walkAssignment p₂.1
              (∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1, f i t (.charging c p₁ p₂))
        nonCharging := fun i t ↦
          ∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i),
            TauCeti.walkAssignment p.1 (f i t (.nonCharging p))
        chargerDemand := fun i t c ↦
          ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
            ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), f i t (.charging c p₁ p₂) } := rfl

private lemma walkAssignment_mul_one {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) (w : ℝ) {u v : V} (e : Q u v) :
    TauCeti.walkAssignment p w e = w * TauCeti.walkAssignment p (1 : ℝ) e := by
  classical
  simp [TauCeti.walkAssignment_apply, mul_comm]

/-- For any feasible route flow `f`, `routeFlowToLinkFlow f` has the same aggregate link flow as
`f`. -/
theorem totalLinkFlow_routeFlowToLinkFlow {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hf : IsFeasibleRouteFlow q f) :
    (routeFlowToLinkFlow f).totalLinkFlow = linkFlowOfRoute f := by
  funext u v e
  rw [LinkFlow.totalLinkFlow_apply, linkFlowOfRoute_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  have hnc : (routeFlowToLinkFlow f).nonCharging i t e =
      ∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i),
        f i t (.nonCharging p) * (Route.nonCharging (S := S) p).linkWeight e := by
    rw [routeFlowToLinkFlow_def]; dsimp only; rw [sum_assignment_apply]
    simp only [Route.linkWeight_nonCharging]
    exact Finset.sum_congr rfl fun p _ ↦ walkAssignment_mul_one p.1 _ e
  have hchg : ∀ c : ↥S, (routeFlowToLinkFlow f).chargingLinkFlow i t c e =
      ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
        ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i),
          f i t (.charging c p₁ p₂) * (Route.charging c p₁ p₂).linkWeight e := by
    intro c
    have hpre : (routeFlowToLinkFlow f).pre i t c e =
        ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
          ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i),
            f i t (.charging c p₁ p₂) * TauCeti.walkAssignment p₁.1 (1 : ℝ) e := by
      rw [routeFlowToLinkFlow_def]; dsimp only; rw [sum_assignment_apply]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [walkAssignment_mul_one p₁.1 _ e, Finset.sum_mul]
    have hpost : (routeFlowToLinkFlow f).post i t c e =
        ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
          ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i),
            f i t (.charging c p₁ p₂) * TauCeti.walkAssignment p₂.1 (1 : ℝ) e := by
      rw [routeFlowToLinkFlow_def]; dsimp only; rw [sum_assignment_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [walkAssignment_mul_one p₁.1 _ e, Finset.sum_mul]
    change (routeFlowToLinkFlow f).pre i t c e + (routeFlowToLinkFlow f).post i t c e = _
    rw [hpre, hpost, ← Finset.sum_add_distrib]
    simp only [Route.linkWeight_charging]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p₂ _ ↦ by ring
  rw [hnc]
  simp only [hchg]
  have huniv :
      (∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r * r.linkWeight e) =
      ∑ r : Route Q S (O i) (D i), f i t r * r.linkWeight e := by
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    rw [hf.eq_zero_of_notMem i t hr, zero_mul]
  rw [huniv, sum_route_univ]

/-- For any feasible route flow `f`, `routeFlowToLinkFlow f` has the same charger demand and total
charger flow as `f`. -/
theorem totalChargerFlow_routeFlowToLinkFlow {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hf : IsFeasibleRouteFlow q f) :
    (∀ i t c, (routeFlowToLinkFlow f).chargerDemand i t c = chargerFlowOfRouteByCat f i t c) ∧
    (routeFlowToLinkFlow f).totalChargerFlow = chargerFlowOfRoute f := by
  have hcat : ∀ i t c,
      (routeFlowToLinkFlow f).chargerDemand i t c = chargerFlowOfRouteByCat f i t c := by
    intro i t c
    rw [routeFlowToLinkFlow_def, chargerFlowOfRouteByCat_def]
    have huniv :
        (∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r * r.chargerWeight c) =
        ∑ r : Route Q S (O i) (D i), f i t r * r.chargerWeight c := by
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      rw [hf.eq_zero_of_notMem i t hr, zero_mul]
    rw [huniv, sum_route_univ]
    simp only [Route.chargerWeight_nonCharging, mul_zero, Finset.sum_const_zero, zero_add,
      Route.chargerWeight_charging]
    rw [Finset.sum_eq_single c (fun w _ hw ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ c)))]
    · simp
    · refine Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
      simp [hw]
  refine ⟨hcat, ?_⟩
  funext c
  rw [LinkFlow.totalChargerFlow_def, chargerFlowOfRoute_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ hcat i t c

/-- Every feasible route flow `f` maps under `routeFlowToLinkFlow` to a feasible link flow for
Problem `(CP)`. -/
theorem isFeasibleLinkFlow_routeFlowToLinkFlow {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hf : IsFeasibleRouteFlow q f) :
    IsFeasibleLinkFlow O D q (routeFlowToLinkFlow f) := by
  have hsum_all : ∀ i t,
      (∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i), f i t (.nonCharging p)) +
      (∑ c : ↥S, (routeFlowToLinkFlow f).chargerDemand i t c) = q i t := by
    intro i t
    have huniv :
        (∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r) =
        ∑ r : Route Q S (O i) (D i), f i t r :=
      Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ hf.eq_zero_of_notMem i t hr
    rw [← hf.sum_eq i t, huniv, sum_route_univ]; rfl
  refine ⟨fun i t c u v e ↦ ?_, fun i t c u v e ↦ ?_, fun i t u v e ↦ ?_, fun i t c ↦ ?_,
    fun i t c ↦ (incidenceMul_eq_nodeDemandPre_iff _ _ _ _ _ _).mpr fun w ↦ ?_,
    fun i t c ↦ (incidenceMul_eq_nodeDemandPost_iff _ _ _ _ _ _).mpr fun w ↦ ?_,
    fun i t ↦ (incidenceMul_eq_nodeDemandNonCharging_iff _ _ _ _ _ _ _).mpr fun w ↦ ?_,
    fun i t ↦ ?_, fun i c ↦ ?_, fun i ↦ ?_⟩
  · change 0 ≤ (routeFlowToLinkFlow f).pre i t c e
    rw [routeFlowToLinkFlow_def]; dsimp only; rw [sum_assignment_apply]
    refine Finset.sum_nonneg fun p₁ _ ↦ TauCeti.walkAssignment_nonneg p₁.1
      (Finset.sum_nonneg fun p₂ _ ↦ hf.nonneg i t (.charging c p₁ p₂)) u v e
  · change 0 ≤ (routeFlowToLinkFlow f).post i t c e
    rw [routeFlowToLinkFlow_def]; dsimp only; rw [sum_assignment_apply]
    refine Finset.sum_nonneg fun p₂ _ ↦ TauCeti.walkAssignment_nonneg p₂.1
      (Finset.sum_nonneg fun p₁ _ ↦ hf.nonneg i t (.charging c p₁ p₂)) u v e
  · change 0 ≤ (routeFlowToLinkFlow f).nonCharging i t e
    rw [routeFlowToLinkFlow_def]; dsimp only; rw [sum_assignment_apply]
    exact Finset.sum_nonneg fun p _ ↦
      TauCeti.walkAssignment_nonneg p.1 (hf.nonneg i t (.nonCharging p)) u v e
  · rw [routeFlowToLinkFlow_def]
    exact Finset.sum_nonneg fun p₁ _ ↦ Finset.sum_nonneg fun p₂ _ ↦
      hf.nonneg i t (.charging c p₁ p₂)
  · let x₁ : Unit → TauCeti.SimplePath Q (O i) c.1 → ℝ :=
      fun _ p₁ ↦ ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), f i t (.charging c p₁ p₂)
    have hpath : (routeFlowToLinkFlow f).pre i t c = TauCeti.pathFlowToArc x₁ () := rfl
    rw [hpath, TauCeti.excessAt_pathFlowToArc]
    rfl
  · let x₂ : Unit → TauCeti.SimplePath Q c.1 (D i) → ℝ :=
      fun _ p₂ ↦ ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1, f i t (.charging c p₁ p₂)
    have hpath : (routeFlowToLinkFlow f).post i t c = TauCeti.pathFlowToArc x₂ () := rfl
    rw [hpath, TauCeti.excessAt_pathFlowToArc]
    have hcomm : (∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), x₂ () p₂) =
        (routeFlowToLinkFlow f).chargerDemand i t c := Finset.sum_comm
    rw [hcomm]
  · let x₀ : Unit → TauCeti.SimplePath Q (O i) (D i) → ℝ :=
      fun _ p ↦ f i t (.nonCharging p)
    have hpath : (routeFlowToLinkFlow f).nonCharging i t = TauCeti.pathFlowToArc x₀ () := rfl
    rw [hpath, TauCeti.excessAt_pathFlowToArc]
    have hnc_eq : (∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i), f i t (.nonCharging p)) =
        q i t - ∑ c : ↥S, (routeFlowToLinkFlow f).chargerDemand i t c :=
      eq_sub_of_add_eq (hsum_all i t)
    simp only [x₀, hnc_eq]
  · have hnc_nn : 0 ≤ ∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i), f i t (.nonCharging p) :=
      Finset.sum_nonneg fun p _ ↦ hf.nonneg i t (.nonCharging p)
    linarith [hsum_all i t]
  · rw [routeFlowToLinkFlow_def]
    refine Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
    exact hf.eq_zero_of_notMem i .F1 (by simp)
  · have hzero : (∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i), f i .F2 (.nonCharging p)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ hf.eq_zero_of_notMem i .F2 (by simp)
    linarith [hsum_all i .F2]

/-- `routeFlowToLinkFlow` preserves the Beckmann objective (`cpObjective = extendedPotential`)
on feasible route flows. -/
theorem cpObjective_routeFlowToLinkFlow {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hf : IsFeasibleRouteFlow q f) :
    cpObjective dLink dCharger benefit (routeFlowToLinkFlow f) =
      extendedPotential dLink dCharger benefit f := by
  have hlink := totalLinkFlow_routeFlowToLinkFlow hf
  obtain ⟨hcat, hchg⟩ := totalChargerFlow_routeFlowToLinkFlow hf
  rw [cpObjective_def, beckmannPotential_def, extendedPotential_def, hlink, hchg]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hcat i .F3 c]

/-- `routeFlowToLinkFlow` preserves total user delay (`cpTotalDelay = totalDelay`) on feasible
route flows. -/
theorem cpTotalDelay_routeFlowToLinkFlow {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hf : IsFeasibleRouteFlow q f) :
    cpTotalDelay dLink dCharger (routeFlowToLinkFlow f).totalLinkFlow
      (routeFlowToLinkFlow f).totalChargerFlow = totalDelay dLink dCharger f := by
  rw [cpTotalDelay_def, totalDelay_def, totalLinkFlow_routeFlowToLinkFlow hf,
    (totalChargerFlow_routeFlowToLinkFlow hf).2]

private lemma coupled_marginal_right {α : Type*} (s : Finset α) {f : α → ℝ}
    {d : ℝ} (hd0 : 0 ≤ d) (hsum : ∑ a ∈ s, f a = d) (w : ℝ) :
    (∑ a ∈ s, if 0 < d then w * f a / d else 0) = w ∨ d = 0 := by
  by_cases hd : 0 < d
  · left
    simp only [hd, ↓reduceIte]
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum, mul_div_cancel_right₀ _ hd.ne']
  · right
    exact le_antisymm (not_lt.mp hd) hd0

private lemma coupled_marginal_left {α : Type*} (s : Finset α) {f : α → ℝ}
    {d : ℝ} (hd0 : 0 ≤ d) (hsum : ∑ a ∈ s, f a = d) (w : ℝ) :
    (∑ a ∈ s, if 0 < d then f a * w / d else 0) = w ∨ d = 0 := by
  by_cases hd : 0 < d
  · left
    simp only [hd, ↓reduceIte]
    rw [← Finset.sum_div, ← Finset.sum_mul, hsum, mul_comm, mul_div_cancel_right₀ _ hd.ne']
  · right
    exact le_antisymm (not_lt.mp hd) hd0

private lemma extendedPotential_le_cpObjective_of_le {V : Type*} [DecidableEq V]
    {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ}
    {O D : Fin N → V} {q : Fin N → AgentCategory → ℝ} {lf : LinkFlow Q S N}
    {f : RouteFlow Q S O D} (hf : IsFeasibleRouteFlow q f)
    (hchg_cat : ∀ i t c, chargerFlowOfRouteByCat f i t c = lf.chargerDemand i t c)
    (hchg_tot : chargerFlowOfRoute f = lf.totalChargerFlow)
    (hlink_le : linkFlowOfRoute f ≤ lf.totalLinkFlow)
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (hdLink_nn : ∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 ≤ dLink e x)
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0)) :
    extendedPotential dLink dCharger benefit f ≤ cpObjective dLink dCharger benefit lf := by
  have hdLink_int : ∀ ⦃u v : V⦄ (e : Q u v) (b : ℝ),
      0 ≤ b → IntervalIntegrable (dLink e) MeasureTheory.volume 0 b :=
    fun _ _ e b hb ↦ ((hdLink_mono e).mono
      (by rw [Set.uIcc_of_le hb]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  rw [extendedPotential_def, cpObjective_def, beckmannPotential_def, hchg_tot]
  have hben_eq : (∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat f i .F3 c) =
      ∑ i : Fin N, benefit i * ∑ c : ↥S, lf.chargerDemand i .F3 c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hchg_cat i .F3 c]
  have hlink_int_le :
      (∑ u, ∑ v, ∑ e : Q u v, ∫ ξ in (0 : ℝ)..(linkFlowOfRoute f e), dLink e ξ) ≤
      ∑ u, ∑ v, ∑ e : Q u v, ∫ ξ in (0 : ℝ)..(lf.totalLinkFlow e), dLink e ξ := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
    have ha : 0 ≤ linkFlowOfRoute f e := linkFlowOfRoute_nonneg hf.1 u v e
    have hab : linkFlowOfRoute f e ≤ lf.totalLinkFlow e := hlink_le u v e
    have hb : 0 ≤ lf.totalLinkFlow e := ha.trans hab
    have hab_int : IntervalIntegrable (dLink e) MeasureTheory.volume (linkFlowOfRoute f e)
        (lf.totalLinkFlow e) := by
      refine (hdLink_int e _ hb).mono_set ?_
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb]
      exact Set.Icc_subset_Icc_left ha
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hdLink_int e _ ha) hab_int
    have hnonneg : 0 ≤ ∫ ξ in (linkFlowOfRoute f e)..(lf.totalLinkFlow e), dLink e ξ := by
      have h0 := intervalIntegral.integral_mono_on hab intervalIntegrable_const hab_int
        fun x hx ↦ hdLink_nn e (ha.trans hx.1)
      simpa using h0
    linarith
  linarith

/-- **Multi-commodity flow decomposition for Problem `(CP)`**: every feasible link flow `lf` admits
a feasible route flow `f` realizing the exact same per-category and total charger flows, dominated
arrowwise on road links by `lf.totalLinkFlow`, and achieving at most `cpObjective` when road link
delays are nonnegative and monotone non-decreasing on `[0, ∞)`. -/
theorem exists_routeFlow_of_isFeasibleLinkFlow {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {q : Fin N → AgentCategory → ℝ} {lf : LinkFlow Q S N}
    (hlf : IsFeasibleLinkFlow O D q lf) :
    ∃ f : RouteFlow Q S O D,
      IsFeasibleRouteFlow q f ∧
      (∀ i t c, chargerFlowOfRouteByCat f i t c = lf.chargerDemand i t c) ∧
      chargerFlowOfRoute f = lf.totalChargerFlow ∧
      linkFlowOfRoute f ≤ lf.totalLinkFlow ∧
      (∀ (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ),
        (∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 ≤ dLink e x) →
        (∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0)) →
        extendedPotential dLink dCharger benefit f ≤ cpObjective dLink dCharger benefit lf) := by
  classical
  have hnc_ex : ∀ (i : Fin N) (t : AgentCategory),
      ∃ xnc : TauCeti.SimplePath Q (O i) (D i) → ℝ,
        (∀ p, 0 ≤ xnc p) ∧
        (∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i), xnc p =
          q i t - ∑ c : ↥S, lf.chargerDemand i t c) ∧
        (∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i), TauCeti.walkAssignment p.1 (xnc p) ≤
          lf.nonCharging i t) := by
    intro i t
    obtain ⟨x, hx_nn, hx_sum, hx_le, _⟩ :=
      TauCeti.exists_pathFlow_of_arcFlow (s := fun _ : Unit ↦ O i) (t := fun _ : Unit ↦ D i)
        (d := fun _ : Unit ↦ q i t - ∑ c : ↥S, lf.chargerDemand i t c)
        (f := fun _ : Unit ↦ lf.nonCharging i t)
        (fun _ ↦ hlf.nonCharging_nonneg i t)
        (fun _ ↦ sub_nonneg.mpr (hlf.2.2.2.2.2.2.2.1 i t))
        (fun _ v ↦ (incidenceMul_eq_nodeDemandNonCharging_iff O D q lf.chargerDemand i t _).mp
          (hlf.2.2.2.2.2.2.1 i t) v)
    exact ⟨x (), hx_nn (), hx_sum (), hx_le ()⟩
  have hpre_ex : ∀ (i : Fin N) (t : AgentCategory) (c : ↥S),
      ∃ xpre : TauCeti.SimplePath Q (O i) c.1 → ℝ,
        (∀ p₁, 0 ≤ xpre p₁) ∧
        (∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1, xpre p₁ = lf.chargerDemand i t c) ∧
        (∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1, TauCeti.walkAssignment p₁.1 (xpre p₁) ≤
          lf.pre i t c) := by
    intro i t c
    obtain ⟨x, hx_nn, hx_sum, hx_le, _⟩ :=
      TauCeti.exists_pathFlow_of_arcFlow (s := fun _ : Unit ↦ O i) (t := fun _ : Unit ↦ c.1)
        (d := fun _ : Unit ↦ lf.chargerDemand i t c)
        (f := fun _ : Unit ↦ lf.pre i t c)
        (fun _ ↦ hlf.pre_nonneg i t c)
        (fun _ ↦ hlf.chargerDemand_nonneg i t c)
        (fun _ v ↦ (incidenceMul_eq_nodeDemandPre_iff O lf.chargerDemand i t c _).mp
          (hlf.2.2.2.2.1 i t c) v)
    exact ⟨x (), hx_nn (), hx_sum (), hx_le ()⟩
  have hpost_ex : ∀ (i : Fin N) (t : AgentCategory) (c : ↥S),
      ∃ xpost : TauCeti.SimplePath Q c.1 (D i) → ℝ,
        (∀ p₂, 0 ≤ xpost p₂) ∧
        (∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), xpost p₂ = lf.chargerDemand i t c) ∧
        (∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), TauCeti.walkAssignment p₂.1 (xpost p₂) ≤
          lf.post i t c) := by
    intro i t c
    obtain ⟨x, hx_nn, hx_sum, hx_le, _⟩ :=
      TauCeti.exists_pathFlow_of_arcFlow (s := fun _ : Unit ↦ c.1) (t := fun _ : Unit ↦ D i)
        (d := fun _ : Unit ↦ lf.chargerDemand i t c)
        (f := fun _ : Unit ↦ lf.post i t c)
        (fun _ ↦ hlf.post_nonneg i t c)
        (fun _ ↦ hlf.chargerDemand_nonneg i t c)
        (fun _ v ↦ (incidenceMul_eq_nodeDemandPost_iff D lf.chargerDemand i t c _).mp
          (hlf.2.2.2.2.2.1 i t c) v)
    exact ⟨x (), hx_nn (), hx_sum (), hx_le ()⟩
  choose xnc hxnc_nn hxnc_sum hxnc_le using hnc_ex
  choose xpre hxpre_nn hxpre_sum hxpre_le using hpre_ex
  choose xpost hxpost_nn hxpost_sum hxpost_le using hpost_ex
  let wChg : ∀ (i : Fin N) (t : AgentCategory) (c : ↥S),
      TauCeti.SimplePath Q (O i) c.1 → TauCeti.SimplePath Q c.1 (D i) → ℝ :=
    fun i t c p₁ p₂ ↦ if 0 < lf.chargerDemand i t c then
      xpre i t c p₁ * xpost i t c p₂ / lf.chargerDemand i t c else 0
  let f : RouteFlow Q S O D := fun i t r ↦
    if r.isAllowedFor t then
      match r with
      | .nonCharging p => xnc i t p
      | .charging c p₁ p₂ => wChg i t c p₁ p₂
    else 0
  have hf_nn : ∀ i t r, 0 ≤ f i t r := by
    intro i t r; dsimp only [f]; split_ifs
    · cases r with
      | nonCharging p => exact hxnc_nn i t p
      | charging c p₁ p₂ =>
          dsimp only [wChg]; split_ifs with hd
          · exact div_nonneg (mul_nonneg (hxpre_nn i t c p₁) (hxpost_nn i t c p₂)) hd.le
          · exact le_rfl
    · exact le_rfl
  have hf_notMem : ∀ i t r, r ∉ feasibleRoutes Q S (O i) (D i) t → f i t r = 0 := by
    intro i t r hr; rw [mem_feasibleRoutes, Bool.not_eq_true] at hr; dsimp only [f]; simp [hr]
  have hmarg_pre : ∀ i t c p₁,
      (∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), wChg i t c p₁ p₂) = xpre i t c p₁ := by
    intro i t c p₁
    rcases coupled_marginal_right (TauCeti.simplePathFinset Q c.1 (D i))
      (hlf.chargerDemand_nonneg i t c) (hxpost_sum i t c) (xpre i t c p₁) with h | hd0
    · exact h
    · have hsum0 := hxpre_sum i t c; rw [hd0] at hsum0
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hxpre_nn i t c p).mp hsum0 p₁
        (TauCeti.mem_simplePathFinset p₁)
      simp [wChg, hd0, hx0]
  have hmarg_post : ∀ i t c p₂,
      (∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1, wChg i t c p₁ p₂) = xpost i t c p₂ := by
    intro i t c p₂
    rcases coupled_marginal_left (TauCeti.simplePathFinset Q (O i) c.1)
      (hlf.chargerDemand_nonneg i t c) (hxpre_sum i t c) (xpost i t c p₂) with h | hd0
    · exact h
    · have hsum0 := hxpost_sum i t c; rw [hd0] at hsum0
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hxpost_nn i t c p).mp hsum0 p₂
        (TauCeti.mem_simplePathFinset p₂)
      simp [wChg, hd0, hx0]
  have hchg_cat : ∀ i t c, chargerFlowOfRouteByCat f i t c = lf.chargerDemand i t c := by
    intro i t c
    rw [chargerFlowOfRouteByCat_def]
    have huniv :
        (∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r * r.chargerWeight c) =
        ∑ r : Route Q S (O i) (D i), f i t r * r.chargerWeight c :=
      Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by rw [hf_notMem i t r hr, zero_mul]
    rw [huniv, sum_route_univ]
    simp only [Route.chargerWeight_nonCharging, mul_zero, Finset.sum_const_zero, zero_add,
      Route.chargerWeight_charging]
    rw [Finset.sum_eq_single c
      (fun w _ hw ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hw])
      (fun h ↦ False.elim (h (Finset.mem_univ c)))]
    simp only [↓reduceIte, mul_one]
    cases t with
    | F1 =>
        rw [hlf.2.2.2.2.2.2.2.2.1 i c]
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [f]
    | F2 =>
        have heq : ∀ p₁ p₂, f i .F2 (.charging c p₁ p₂) = wChg i .F2 c p₁ p₂ :=
          fun p₁ p₂ ↦ by simp [f]
        simp only [heq, hmarg_pre, hxpre_sum]
    | F3 =>
        have heq : ∀ p₁ p₂, f i .F3 (.charging c p₁ p₂) = wChg i .F3 c p₁ p₂ :=
          fun p₁ p₂ ↦ by simp [f]
        simp only [heq, hmarg_pre, hxpre_sum]
  have hf_sum : ∀ i t, ∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r = q i t := by
    intro i t
    have huniv :
        (∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r) =
        ∑ r : Route Q S (O i) (D i), f i t r :=
      Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ hf_notMem i t r hr
    rw [huniv, sum_route_univ]
    cases t with
    | F1 =>
        have hnc : (∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i), f i .F1 (.nonCharging p)) =
            q i .F1 - ∑ c : ↥S, lf.chargerDemand i .F1 c := by simpa [f] using hxnc_sum i .F1
        have hcd0 : (∑ c : ↥S, lf.chargerDemand i .F1 c) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ hlf.2.2.2.2.2.2.2.2.1 i c
        have hchg0 : (∑ c : ↥S, ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
            ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), f i .F1 (.charging c p₁ p₂)) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [f]
        linarith
    | F2 =>
        have hnc0 : (∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i), f i .F2 (.nonCharging p)) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by simp [f]
        have hchg_sum : (∑ c : ↥S, ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
            ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), f i .F2 (.charging c p₁ p₂)) =
            ∑ c : ↥S, lf.chargerDemand i .F2 c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have heq : ∀ p₁ p₂, f i .F2 (.charging c p₁ p₂) = wChg i .F2 c p₁ p₂ :=
            fun p₁ p₂ ↦ by simp [f]
          simp only [heq, hmarg_pre, hxpre_sum]
        rw [hnc0, zero_add, hchg_sum, hlf.2.2.2.2.2.2.2.2.2 i]
    | F3 =>
        have hnc : (∑ p ∈ TauCeti.simplePathFinset Q (O i) (D i), f i .F3 (.nonCharging p)) =
            q i .F3 - ∑ c : ↥S, lf.chargerDemand i .F3 c := by simpa [f] using hxnc_sum i .F3
        have hchg_sum : (∑ c : ↥S, ∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
            ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i), f i .F3 (.charging c p₁ p₂)) =
            ∑ c : ↥S, lf.chargerDemand i .F3 c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have heq : ∀ p₁ p₂, f i .F3 (.charging c p₁ p₂) = wChg i .F3 c p₁ p₂ :=
            fun p₁ p₂ ↦ by simp [f]
          simp only [heq, hmarg_pre, hxpre_sum]
        linarith
  have hf_feas : IsFeasibleRouteFlow q f :=
    (isFeasibleRouteFlow_iff q f).mpr ⟨hf_nn, hf_notMem, hf_sum⟩
  have hchg_tot : chargerFlowOfRoute f = lf.totalChargerFlow := by
    funext c; rw [chargerFlowOfRoute_def, LinkFlow.totalChargerFlow_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ hchg_cat i t c
  have hlink_le : linkFlowOfRoute f ≤ lf.totalLinkFlow := by
    intro u v e
    rw [linkFlowOfRoute_apply, LinkFlow.totalLinkFlow_apply]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    have huniv :
        (∑ r ∈ feasibleRoutes Q S (O i) (D i) t, f i t r * r.linkWeight e) =
        ∑ r : Route Q S (O i) (D i), f i t r * r.linkWeight e :=
      Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by rw [hf_notMem i t r hr, zero_mul]
    rw [huniv, sum_route_univ]
    refine add_le_add ?_ (Finset.sum_le_sum fun c _ ↦ ?_)
    · have hle := hxnc_le i t u v e
      rw [sum_assignment_apply] at hle
      refine (Finset.sum_le_sum fun p _ ↦ ?_).trans hle
      dsimp only [f]; split_ifs
      · rw [Route.linkWeight_nonCharging, ← walkAssignment_mul_one p.1 _ e]
      · rw [zero_mul]; exact TauCeti.walkAssignment_nonneg p.1 (hxnc_nn i t p) u v e
    · have hadd_eval : (lf.chargingLinkFlow i t c) e = lf.pre i t c e + lf.post i t c e := rfl
      rw [hadd_eval]
      have hchg_t : ∀ s : AgentCategory, s ≠ .F1 →
          (∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
            ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i),
              f i s (.charging c p₁ p₂) * (Route.charging c p₁ p₂).linkWeight e) ≤
            lf.pre i s c e + lf.post i s c e := by
        intro s hs
        have h1 := hxpre_le i s c u v e
        have h2 := hxpost_le i s c u v e
        rw [sum_assignment_apply] at h1 h2
        have hall : ∀ (p₁ : TauCeti.SimplePath Q (O i) c.1) (p₂ : TauCeti.SimplePath Q c.1 (D i)),
            (Route.charging c p₁ p₂).isAllowedFor s = true := by
          intro p₁ p₂; cases s with | F1 => exact False.elim (hs rfl) | F2 | F3 => simp
        have heq : ∀ (p₁ : TauCeti.SimplePath Q (O i) c.1) (p₂ : TauCeti.SimplePath Q c.1 (D i)),
            f i s (.charging c p₁ p₂) = wChg i s c p₁ p₂ :=
          fun p₁ p₂ ↦ by simp [f, hall p₁ p₂]
        simp only [heq, Route.linkWeight_charging, mul_add, Finset.sum_add_distrib]
        refine add_le_add ((Finset.sum_le_sum fun p₁ _ ↦ ?_).trans h1)
          ((le_of_eq Finset.sum_comm |>.trans (Finset.sum_le_sum fun p₂ _ ↦ ?_)).trans h2)
        · rw [← Finset.sum_mul, hmarg_pre i s c p₁, ← walkAssignment_mul_one p₁.1 _ e]
        · rw [← Finset.sum_mul, hmarg_post i s c p₂, ← walkAssignment_mul_one p₂.1 _ e]
      cases t with
      | F1 =>
          have h0 : (∑ p₁ ∈ TauCeti.simplePathFinset Q (O i) c.1,
              ∑ p₂ ∈ TauCeti.simplePathFinset Q c.1 (D i),
                f i .F1 (.charging c p₁ p₂) * (Route.charging c p₁ p₂).linkWeight e) = 0 :=
            Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [f]
          rw [h0]
          exact add_nonneg (hlf.pre_nonneg i .F1 c u v e) (hlf.post_nonneg i .F1 c u v e)
      | F2 => exact hchg_t .F2 (by decide)
      | F3 => exact hchg_t .F3 (by decide)
  exact ⟨f, hf_feas, hchg_cat, hchg_tot, hlink_le,
    extendedPotential_le_cpObjective_of_le hf_feas hchg_cat hchg_tot hlink_le⟩

/-- Any route-flow global minimizer `f` of `extendedPotential` induces a link-flow global minimizer
`routeFlowToLinkFlow f` of Problem `(CP)` when link delays are nonnegative and monotone
non-decreasing on `[0, ∞)`. -/
theorem isMinOn_routeFlowToLinkFlow_of_isMinOn {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {f : RouteFlow Q S O D}
    (hdLink_nn : ∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 ≤ dLink e x)
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hf : IsFeasibleRouteFlow q f)
    (hmin : IsMinOn (extendedPotential dLink dCharger benefit) {g | IsFeasibleRouteFlow q g} f) :
    IsMinOn (cpObjective dLink dCharger benefit)
      {lf | IsFeasibleLinkFlow O D q lf} (routeFlowToLinkFlow f) := by
  intro lf hlf
  obtain ⟨g, hg_feas, _, _, _, hle⟩ := exists_routeFlow_of_isFeasibleLinkFlow hlf
  change cpObjective dLink dCharger benefit (routeFlowToLinkFlow f) ≤
    cpObjective dLink dCharger benefit lf
  rw [cpObjective_routeFlowToLinkFlow dLink dCharger benefit hf]
  exact (hmin hg_feas).trans (hle dLink dCharger benefit hdLink_nn hdLink_mono)

/-- Conversely, every link-flow global minimizer `lf` of Problem `(CP)` decomposes into a feasible
route-flow global minimizer `f` of `extendedPotential` (and hence a Wardrop equilibrium when link
and charger delays are continuous). -/
theorem exists_routeFlow_isMinOn_of_isMinOn_linkFlow {V : Type*} [DecidableEq V]
    {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ}
    {O D : Fin N → V} {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {lf : LinkFlow Q S N}
    (hdLink_nn : ∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 ≤ dLink e x)
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hlf : IsFeasibleLinkFlow O D q lf)
    (hmin : IsMinOn (cpObjective dLink dCharger benefit) {lf' | IsFeasibleLinkFlow O D q lf'} lf) :
    ∃ f : RouteFlow Q S O D,
      IsFeasibleRouteFlow q f ∧
      IsMinOn (extendedPotential dLink dCharger benefit) {g | IsFeasibleRouteFlow q g} f ∧
      chargerFlowOfRoute f = lf.totalChargerFlow ∧
      linkFlowOfRoute f ≤ lf.totalLinkFlow := by
  obtain ⟨f, hf_feas, _, hchg, hlink, hle⟩ := exists_routeFlow_of_isFeasibleLinkFlow hlf
  refine ⟨f, hf_feas, fun g hg ↦ ?_, hchg, hlink⟩
  change extendedPotential dLink dCharger benefit f ≤ extendedPotential dLink dCharger benefit g
  have h1 := hle dLink dCharger benefit hdLink_nn hdLink_mono
  have h2 : cpObjective dLink dCharger benefit lf ≤
      cpObjective dLink dCharger benefit (routeFlowToLinkFlow g) :=
    hmin (isFeasibleLinkFlow_routeFlowToLinkFlow hg)
  rw [cpObjective_routeFlowToLinkFlow dLink dCharger benefit hg] at h2
  exact h1.trans h2

/-- Under strictly positive, monotone non-decreasing, continuous road-link delays, any route flow
`f` decomposing a Problem `(CP)` minimizer `lf` has zero circulation slack (`linkFlowOfRoute f =
lf.totalLinkFlow`) and achieves identical total delay (`totalDelay = cpTotalDelay`). -/
theorem linkFlowOfRoute_eq_of_isMinOn_pos {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} {benefit : Fin N → ℝ}
    {q : Fin N → AgentCategory → ℝ} {lf : LinkFlow Q S N} {f : RouteFlow Q S O D}
    (hdLink_pos : ∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 < dLink e x)
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hdLink_cont : ∀ ⦃u v : V⦄ (e : Q u v), ContinuousOn (dLink e) (Set.Ici 0))
    (hmin : IsMinOn (cpObjective dLink dCharger benefit) {lf' | IsFeasibleLinkFlow O D q lf'} lf)
    (hf : IsFeasibleRouteFlow q f)
    (hchg : ∀ i t c, chargerFlowOfRouteByCat f i t c = lf.chargerDemand i t c)
    (hlink : linkFlowOfRoute f ≤ lf.totalLinkFlow) :
    linkFlowOfRoute f = lf.totalLinkFlow ∧
      totalDelay dLink dCharger f =
        cpTotalDelay dLink dCharger lf.totalLinkFlow lf.totalChargerFlow := by
  have hdLink_int : ∀ ⦃u v : V⦄ (e : Q u v) (b : ℝ),
      0 ≤ b → IntervalIntegrable (dLink e) MeasureTheory.volume 0 b :=
    fun _ _ e b hb ↦ (hdLink_cont e).mono Set.Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hb
  have hchg_tot : chargerFlowOfRoute f = lf.totalChargerFlow := by
    funext c; rw [chargerFlowOfRoute_def, LinkFlow.totalChargerFlow_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ hchg i t c
  have h_le : cpObjective dLink dCharger benefit lf ≤
      cpObjective dLink dCharger benefit (routeFlowToLinkFlow f) :=
    hmin (isFeasibleLinkFlow_routeFlowToLinkFlow hf)
  rw [cpObjective_routeFlowToLinkFlow dLink dCharger benefit hf, cpObjective_def,
    beckmannPotential_def, extendedPotential_def, hchg_tot] at h_le
  have hben_eq : (∑ c : ↥S, ∑ i : Fin N, benefit i * chargerFlowOfRouteByCat f i .F3 c) =
      ∑ i : Fin N, benefit i * ∑ c : ↥S, lf.chargerDemand i .F3 c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by rw [hchg i .F3 c]
  rw [hben_eq] at h_le
  have hsum_le : (∑ u, ∑ v, ∑ e : Q u v, ∫ ξ in (0 : ℝ)..(lf.totalLinkFlow e), dLink e ξ) ≤
      ∑ u, ∑ v, ∑ e : Q u v, ∫ ξ in (0 : ℝ)..(linkFlowOfRoute f e), dLink e ξ := by linarith
  have hterm_le : ∀ u v (e : Q u v),
      (∫ ξ in (0 : ℝ)..(linkFlowOfRoute f e), dLink e ξ) ≤
        ∫ ξ in (0 : ℝ)..(lf.totalLinkFlow e), dLink e ξ := by
    intro u v e
    have ha : 0 ≤ linkFlowOfRoute f e := linkFlowOfRoute_nonneg hf.1 u v e
    have hab : linkFlowOfRoute f e ≤ lf.totalLinkFlow e := hlink u v e
    have hb : 0 ≤ lf.totalLinkFlow e := ha.trans hab
    have hab_int : IntervalIntegrable (dLink e) MeasureTheory.volume (linkFlowOfRoute f e)
        (lf.totalLinkFlow e) := by
      refine (hdLink_int e _ hb).mono_set ?_
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb]; exact Set.Icc_subset_Icc_left ha
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hdLink_int e _ ha) hab_int
    have hnonneg : 0 ≤ ∫ ξ in (linkFlowOfRoute f e)..(lf.totalLinkFlow e), dLink e ξ := by
      have h0 := intervalIntegral.integral_mono_on hab intervalIntegrable_const hab_int
        fun x hx ↦ (hdLink_pos e (ha.trans hx.1)).le
      simpa using h0
    linarith
  have heq_link : linkFlowOfRoute f = lf.totalLinkFlow := by
    funext u v e
    by_contra hne
    have hlt : linkFlowOfRoute f e < lf.totalLinkFlow e := lt_of_le_of_ne (hlink u v e) hne
    have ha : 0 ≤ linkFlowOfRoute f e := linkFlowOfRoute_nonneg hf.1 u v e
    have hb : 0 ≤ lf.totalLinkFlow e := ha.trans hlt.le
    have hab_int : IntervalIntegrable (dLink e) MeasureTheory.volume (linkFlowOfRoute f e)
        (lf.totalLinkFlow e) := by
      refine (hdLink_int e _ hb).mono_set ?_
      rw [Set.uIcc_of_le hlt.le, Set.uIcc_of_le hb]; exact Set.Icc_subset_Icc_left ha
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hdLink_int e _ ha) hab_int
    have hmono := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const hab_int
      fun x hx ↦ hdLink_mono e ha (ha.trans hx.1) hx.1
    have hpos_int : 0 < ∫ ξ in (linkFlowOfRoute f e)..(lf.totalLinkFlow e), dLink e ξ := by
      have hc : (∫ _ in (linkFlowOfRoute f e)..(lf.totalLinkFlow e),
          dLink e (linkFlowOfRoute f e)) =
          (lf.totalLinkFlow e - linkFlowOfRoute f e) * dLink e (linkFlowOfRoute f e) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [hc] at hmono
      exact (mul_pos (sub_pos.mpr hlt) (hdLink_pos e ha)).trans_le hmono
    have hstrict_e : (∫ ξ in (0 : ℝ)..(linkFlowOfRoute f e), dLink e ξ) <
        ∫ ξ in (0 : ℝ)..(lf.totalLinkFlow e), dLink e ξ := by linarith
    have hstrict_v : (∑ e' : Q u v, ∫ ξ in (0 : ℝ)..(linkFlowOfRoute f e'), dLink e' ξ) <
        ∑ e' : Q u v, ∫ ξ in (0 : ℝ)..(lf.totalLinkFlow e'), dLink e' ξ :=
      Finset.sum_lt_sum (fun e' _ ↦ hterm_le u v e') ⟨e, Finset.mem_univ e, hstrict_e⟩
    have hstrict_uv :
        (∑ v' : V, ∑ e' : Q u v', ∫ ξ in (0 : ℝ)..(linkFlowOfRoute f e'), dLink e' ξ) <
        ∑ v' : V, ∑ e' : Q u v', ∫ ξ in (0 : ℝ)..(lf.totalLinkFlow e'), dLink e' ξ :=
      Finset.sum_lt_sum (fun v' _ ↦ Finset.sum_le_sum fun e' _ ↦ hterm_le u v' e')
        ⟨v, Finset.mem_univ v, hstrict_v⟩
    have hstrict_all :
        (∑ u' : V, ∑ v' : V, ∑ e' : Q u' v', ∫ ξ in (0 : ℝ)..(linkFlowOfRoute f e'), dLink e' ξ) <
        ∑ u' : V, ∑ v' : V, ∑ e' : Q u' v', ∫ ξ in (0 : ℝ)..(lf.totalLinkFlow e'), dLink e' ξ :=
      Finset.sum_lt_sum
        (fun u' _ ↦ Finset.sum_le_sum fun v' _ ↦ Finset.sum_le_sum fun e' _ ↦ hterm_le u' v' e')
        ⟨u, Finset.mem_univ u, hstrict_uv⟩
    linarith
  exact ⟨heq_link, by rw [totalDelay_def, cpTotalDelay_def, heq_link, hchg_tot]⟩

/-- **Existence of a global minimizer for Problem `(CP)`**: under monotone non-decreasing,
continuous, nonnegative link and charger delays on `[0, ∞)` and nonnegative demands `q` with
nonempty feasible route sets whenever demand is positive, Problem `(CP)` admits a feasible
global minimizer `lf`. -/
theorem exists_linkFlow_minimizer {V : Type*} [DecidableEq V] {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} {O D : Fin N → V}
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} (benefit : Fin N → ℝ)
    {q : Fin N → AgentCategory → ℝ}
    (hdLink_nn : ∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 ≤ dLink e x)
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hdLink_cont : ∀ ⦃u v : V⦄ (e : Q u v), ContinuousOn (dLink e) (Set.Ici 0))
    (hdCharger_mono : ∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0))
    (hdCharger_cont : ∀ c : ↥S, ContinuousOn (dCharger c.1) (Set.Ici 0))
    (hq_nonneg : ∀ i t, 0 ≤ q i t)
    (hq_nonempty : ∀ i t, 0 < q i t → (feasibleRoutes Q S (O i) (D i) t).Nonempty) :
    ∃ lf : LinkFlow Q S N,
      IsFeasibleLinkFlow O D q lf ∧
      IsMinOn (cpObjective dLink dCharger benefit) {lf' | IsFeasibleLinkFlow O D q lf'} lf := by
  obtain ⟨f, hf_feas, hf_eq⟩ := exists_wardropEquilibrium benefit
    hdLink_mono hdLink_cont hdCharger_mono hdCharger_cont hq_nonneg hq_nonempty
  have hf_min := isMinOn_of_isWardropEquilibrium
    hdLink_mono hdCharger_mono hf_feas hf_eq
  exact ⟨routeFlowToLinkFlow f, isFeasibleLinkFlow_routeFlowToLinkFlow hf_feas,
    isMinOn_routeFlowToLinkFlow_of_isMinOn hdLink_nn hdLink_mono hf_feas hf_min⟩

end RouteLinkEquivalence

/-! ### Non-vacuity witness on a three-vertex network -/

section Witness

private abbrev TriLinkPred (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

private def TriLinkHom (u v : Fin 3) : Type := PLift (TriLinkPred u v)

private instance instDecidableEqTriLinkHom (u v : Fin 3) : DecidableEq (TriLinkHom u v) := by
  unfold TriLinkHom; infer_instance

private instance instFintypeTriLinkHom (u v : Fin 3) : Fintype (TriLinkHom u v) := by
  unfold TriLinkHom; infer_instance

private def triLinkDelayCP : LinkDelay TriLinkHom :=
  fun u v _ x ↦ if u = 0 ∧ v = 2 then 3 + 2 * x else 1 + x

private def triChargerDelayCP : Fin 3 → ℝ → ℝ := fun _ x ↦ 1 + x

private def triDemandCP : Fin 1 → AgentCategory → ℝ :=
  fun _ t ↦ match t with | .F1 => 1 | .F2 => 1 | .F3 => 2

/-- **Non-vacuity witness for Problem `(CP)` on a three-vertex network**: exhibits a feasible
link-flow global minimizer `lf` of `cpObjective` with strictly positive total delay, together with
a decomposed Wardrop equilibrium route flow `f` realizing `linkFlowOfRoute f = lf.totalLinkFlow` and
`chargerFlowOfRoute f = lf.totalChargerFlow`. -/
theorem exists_nontrivial_linkFlow_minimizer_fin3 :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v)) (_ : ∀ u v, DecidableEq (Q u v))
      (S : Finset (Fin 3)) (O D : Fin 1 → Fin 3) (dLink : LinkDelay Q)
      (dCharger : Fin 3 → ℝ → ℝ) (benefit : Fin 1 → ℝ) (q : Fin 1 → AgentCategory → ℝ)
      (lf : LinkFlow Q S 1) (f : RouteFlow Q S O D),
      IsFeasibleLinkFlow O D q lf ∧
      IsMinOn (cpObjective dLink dCharger benefit) {lf' | IsFeasibleLinkFlow O D q lf'} lf ∧
      IsFeasibleRouteFlow q f ∧
      IsWardropEquilibrium dLink dCharger benefit f ∧
      linkFlowOfRoute f = lf.totalLinkFlow ∧
      chargerFlowOfRoute f = lf.totalChargerFlow ∧
      0 < cpTotalDelay dLink dCharger lf.totalLinkFlow lf.totalChargerFlow := by
  let S : Finset (Fin 3) := {1}
  let O : Fin 1 → Fin 3 := fun _ ↦ 0
  let D : Fin 1 → Fin 3 := fun _ ↦ 2
  let benefit : Fin 1 → ℝ := fun _ ↦ 2
  have hdLink_pos : ∀ ⦃u v : Fin 3⦄ (e : TriLinkHom u v) {x : ℝ}, 0 ≤ x → 0 < triLinkDelayCP e x :=
    fun u v _ x hx ↦ by
      change 0 < if u = 0 ∧ v = 2 then 3 + 2 * x else 1 + x; split_ifs <;> linarith
  have hdLink_mono :
      ∀ ⦃u v : Fin 3⦄ (e : TriLinkHom u v), MonotoneOn (triLinkDelayCP e) (Set.Ici 0) :=
    fun u v _ x _ y _ hxy ↦ by dsimp only [triLinkDelayCP]; split_ifs <;> linarith
  have hdLink_cont : ∀ ⦃u v : Fin 3⦄ (e : TriLinkHom u v),
      ContinuousOn (triLinkDelayCP e) (Set.Ici 0) :=
    fun u v _ ↦ by
      change ContinuousOn (fun x : ℝ ↦ if u = 0 ∧ v = 2 then 3 + 2 * x else 1 + x) (Set.Ici 0)
      split_ifs <;> fun_prop
  have hdCharger_mono : ∀ c : ↥S, MonotoneOn (triChargerDelayCP c.1) (Set.Ici 0) :=
    fun _ x _ y _ hxy ↦ by change 1 + x ≤ 1 + y; linarith
  have hdCharger_cont : ∀ c : ↥S, ContinuousOn (triChargerDelayCP c.1) (Set.Ici 0) :=
    fun _ ↦ by change ContinuousOn (fun x : ℝ ↦ 1 + x) (Set.Ici 0); fun_prop
  have hdCharger_nn : ∀ (c : ↥S) {x : ℝ}, 0 ≤ x → 0 ≤ triChargerDelayCP c.1 x :=
    fun _ x hx ↦ by change 0 ≤ 1 + x; linarith
  have hq_pos : ∀ i t, 0 < triDemandCP i t := fun _ t ↦ by cases t <;> simp [triDemandCP]
  have e01 : TriLinkHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have e12 : TriLinkHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e02 : TriLinkHom 0 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  let v₁ : ↥S := ⟨1, Finset.mem_singleton_self 1⟩
  let rDirect : Route TriLinkHom S 0 2 := .nonCharging (TauCeti.SimplePath.single e02 (by decide))
  let rCharge : Route TriLinkHom S 0 2 :=
    .charging v₁ (TauCeti.SimplePath.single e01 (by decide))
      (TauCeti.SimplePath.single e12 (by decide))
  have hne : ∀ i t, 0 < triDemandCP i t → (feasibleRoutes TriLinkHom S (O i) (D i) t).Nonempty := by
    intro i t _; fin_cases i; cases t
    · exact ⟨rDirect, by simp [rDirect]⟩
    · exact ⟨rCharge, by simp [rCharge]⟩
    · exact ⟨rDirect, by simp [rDirect]⟩
  obtain ⟨lf, hlf_feas, hlf_min⟩ := exists_linkFlow_minimizer benefit
    (fun _ _ e x hx ↦ (hdLink_pos e hx).le) hdLink_mono hdLink_cont hdCharger_mono hdCharger_cont
    (fun i t ↦ (hq_pos i t).le) hne
  obtain ⟨f, hf_feas, hchg_cat, hchg_tot, hlink_le, hpot_le⟩ :=
    exists_routeFlow_of_isFeasibleLinkFlow hlf_feas
  have hf_min : IsMinOn (extendedPotential triLinkDelayCP triChargerDelayCP benefit)
      {g | IsFeasibleRouteFlow triDemandCP g} f := by
    intro g hg
    change extendedPotential triLinkDelayCP triChargerDelayCP benefit f ≤
      extendedPotential triLinkDelayCP triChargerDelayCP benefit g
    have h1 := hpot_le triLinkDelayCP triChargerDelayCP benefit
      (fun _ _ e x hx ↦ (hdLink_pos e hx).le) hdLink_mono
    have h2 : cpObjective triLinkDelayCP triChargerDelayCP benefit lf ≤
        cpObjective triLinkDelayCP triChargerDelayCP benefit (routeFlowToLinkFlow g) :=
      hlf_min (isFeasibleLinkFlow_routeFlowToLinkFlow hg)
    rw [cpObjective_routeFlowToLinkFlow triLinkDelayCP triChargerDelayCP benefit hg] at h2
    exact h1.trans h2
  have hf_eq := isWardropEquilibrium_of_isMinOn hdLink_cont hdCharger_cont hf_feas hf_min
  obtain ⟨hlink_eq, hdelay_eq⟩ := linkFlowOfRoute_eq_of_isMinOn_pos
    hdLink_pos hdLink_mono hdLink_cont hlf_min hf_feas hchg_cat hlink_le
  have hdelay_pos : 0 < totalDelay triLinkDelayCP triChargerDelayCP f := by
    have hcharger_v1 : 1 ≤ chargerFlowOfRoute f v₁ := by
      have hcw : ∀ r ∈ feasibleRoutes TriLinkHom S 0 2 .F2,
          f 0 .F2 r ≤ f 0 .F2 r * r.chargerWeight v₁ := by
        intro r hr; rw [mem_feasibleRoutes, Route.isAllowedFor_F2] at hr
        cases r with
        | nonCharging _ => simp at hr
        | charging w _ _ =>
            have hw : w = v₁ := Subtype.ext (Finset.mem_singleton.mp w.2); subst hw; simp
      have hsum_F2 : (∑ r ∈ feasibleRoutes TriLinkHom S 0 2 .F2, f 0 .F2 r) = 1 :=
        hf_feas.sum_eq 0 .F2
      have hcat : 1 ≤ chargerFlowOfRouteByCat f 0 .F2 v₁ := by
        rw [chargerFlowOfRouteByCat_def, ← hsum_F2]; exact Finset.sum_le_sum hcw
      have h1 : chargerFlowOfRouteByCat f 0 .F2 v₁ ≤ ∑ t : AgentCategory,
          chargerFlowOfRouteByCat f 0 t v₁ :=
        Finset.single_le_sum (fun t _ ↦ chargerFlowOfRouteByCat_nonneg hf_feas.1 0 t v₁)
          (Finset.mem_univ AgentCategory.F2)
      have h2 : (∑ t : AgentCategory, chargerFlowOfRouteByCat f 0 t v₁) ≤
          chargerFlowOfRoute f v₁ := by
        rw [chargerFlowOfRoute_def]
        exact Finset.single_le_sum
          (fun i _ ↦ Finset.sum_nonneg fun t _ ↦ chargerFlowOfRouteByCat_nonneg hf_feas.1 i t v₁)
          (Finset.mem_univ 0)
      linarith
    have hge1 : 1 ≤ triChargerDelayCP v₁.1 (chargerFlowOfRoute f v₁) := by
      change 1 ≤ 1 + chargerFlowOfRoute f v₁; linarith [chargerFlowOfRoute_nonneg hf_feas.1 v₁]
    have hc_term :
        1 ≤ chargerFlowOfRoute f v₁ * triChargerDelayCP v₁.1 (chargerFlowOfRoute f v₁) := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ chargerFlowOfRoute f v₁ * triChargerDelayCP v₁.1 (chargerFlowOfRoute f v₁) :=
          mul_le_mul hcharger_v1 hge1 zero_le_one (zero_le_one.trans hcharger_v1)
    have hsum_c :
        1 ≤ ∑ c : ↥S, chargerFlowOfRoute f c * triChargerDelayCP c.1 (chargerFlowOfRoute f c) :=
      hc_term.trans (Finset.single_le_sum
        (fun c _ ↦ mul_nonneg (chargerFlowOfRoute_nonneg hf_feas.1 c)
          (hdCharger_nn c (chargerFlowOfRoute_nonneg hf_feas.1 c))) (Finset.mem_univ v₁))
    have hsum_e : 0 ≤ ∑ u, ∑ v, ∑ e : TriLinkHom u v,
        linkFlowOfRoute f e * triLinkDelayCP e (linkFlowOfRoute f e) :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
        mul_nonneg (linkFlowOfRoute_nonneg hf_feas.1 u v e)
          (hdLink_pos e (linkFlowOfRoute_nonneg hf_feas.1 u v e)).le
    rw [totalDelay_def]; linarith
  exact ⟨TriLinkHom, instFintypeTriLinkHom, instDecidableEqTriLinkHom, S, O, D, triLinkDelayCP,
    triChargerDelayCP, benefit, triDemandCP, lf, f, hlf_feas, hlf_min, hf_feas, hf_eq, hlink_eq,
    hchg_tot, hdelay_eq ▸ hdelay_pos⟩

end Witness

end Papers.arxiv_2512_12081
