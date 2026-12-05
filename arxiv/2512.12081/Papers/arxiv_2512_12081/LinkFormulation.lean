module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Semih Kara, Yasin Sonmez, Can Kizilkale, Alex Kurzhanskiy, Nuno C. Martins, and Murat Arcak,
"Congestion Reduction in EV Charger Placement Using Traffic Equilibrium Models",
arXiv:2512.12081 (v1), https://arxiv.org/abs/2512.12081. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_12081.CongestionGame

import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Link-Space Congestion Game Formulation and Convexity of Problem `(CP)`

This module formalizes the link-space optimization problem `(CP)` for electric vehicle (EV)
routing and charger demand allocation, together with the routing matrix `R`, the node-link
incidence matrix `A`, node demand vectors, and convexity of the link-space feasible set and
Beckmann objective.

## Main declarations

- **Incidence matrix `A`, node demand vectors, and routing matrix `R`**:
  `Papers.arxiv_2512_12081.incidenceMatrix`, `Papers.arxiv_2512_12081.incidenceMul`,
  `Papers.arxiv_2512_12081.incidenceMul_incidenceMatrix_eq_outflow_sub_inflow`,
  `Papers.arxiv_2512_12081.incidenceMul_incidenceMatrix_eq_neg_excessAt`,
  `Papers.arxiv_2512_12081.nodeDemandPre`, `Papers.arxiv_2512_12081.nodeDemandPost`,
  `Papers.arxiv_2512_12081.nodeDemandNonCharging`,
  `Papers.arxiv_2512_12081.Route.linkList`, `Papers.arxiv_2512_12081.Route.usesLink`,
  `Papers.arxiv_2512_12081.routeBinaryMatrix`, `Papers.arxiv_2512_12081.routeLinkMatrix`,
  `Papers.arxiv_2512_12081.routeLinkMatrix_eq_routeBinaryMatrix`,
  `Papers.arxiv_2512_12081.linkFlowOfRoute_eq_routeLinkMul`.
- **Link-flow decomposition variables, Beckmann potential, and Problem `(CP)`**:
  `Papers.arxiv_2512_12081.LinkFlow`, `Papers.arxiv_2512_12081.LinkFlow.chargingLinkFlow`,
  `Papers.arxiv_2512_12081.LinkFlow.totalLinkFlow`,
  `Papers.arxiv_2512_12081.LinkFlow.totalChargerFlow`,
  `Papers.arxiv_2512_12081.beckmannPotential`, `Papers.arxiv_2512_12081.cpObjective`,
  `Papers.arxiv_2512_12081.cpTotalDelay`, `Papers.arxiv_2512_12081.IsFeasibleLinkFlow`,
  `Papers.arxiv_2512_12081.convex_isFeasibleLinkFlow`,
  `Papers.arxiv_2512_12081.convexOn_cpObjective`.

## Source correspondence

Formalizes Section II-B (`\subsection{Nash Equilibrium over link flows}`, lines 254–411) of
`2025_version.tex` (`arXiv:2512.12081v1`):
- Node demand vectors $y_v^{(i,t,c_+)}$, $y_v^{(i,t,c_-)}$, and $y_v^{(i,t,nc)}$ (Eqs. 3–5):
  `Papers.arxiv_2512_12081.nodeDemandPre`, `Papers.arxiv_2512_12081.nodeDemandPost`,
  `Papers.arxiv_2512_12081.nodeDemandNonCharging`.
- Routing matrix $\mathbf{R}$ and route–link mapping $\mathbf{x} = \mathbf{R}\mathbf{f}$ (Eq. 6):
  `Papers.arxiv_2512_12081.routeBinaryMatrix`, `Papers.arxiv_2512_12081.routeLinkMatrix`,
  `Papers.arxiv_2512_12081.linkFlowOfRoute_eq_routeLinkMul`.
- Split charging flows, aggregate link flows, and aggregate charger flows (Eqs. 7–9):
  `Papers.arxiv_2512_12081.LinkFlow.chargingLinkFlow`,
  `Papers.arxiv_2512_12081.LinkFlow.totalLinkFlow`,
  `Papers.arxiv_2512_12081.LinkFlow.totalChargerFlow`.
- Reduced node-link incidence matrix $A$ (Eq. 10):
  `Papers.arxiv_2512_12081.incidenceMatrix`,
  `Papers.arxiv_2512_12081.incidenceMul_incidenceMatrix_eq_neg_excessAt`.
- Beckmann potential $\Phi(\mathbf{x}, \hat{\mathbf{x}})$, link-space convex program
  `\eqref{prob:CP}` (Eqs. 11–12), and total delay $c_d(\mathbf{x}^*, \hat{\mathbf{x}}^*)$ (Eq. 13):
  `Papers.arxiv_2512_12081.beckmannPotential`, `Papers.arxiv_2512_12081.cpObjective`,
  `Papers.arxiv_2512_12081.IsFeasibleLinkFlow`, `Papers.arxiv_2512_12081.cpTotalDelay`,
  `Papers.arxiv_2512_12081.convex_isFeasibleLinkFlow`,
  `Papers.arxiv_2512_12081.convexOn_cpObjective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12081

open Finset

/-! ### Node-link incidence matrix and node demand vectors -/

section IncidenceAndDemands

variable {V : Type*}

/-- Reduced node-link incidence matrix `A ∈ ℝ^{|V| × |E|}`: `+1` at the tail of link `l`, `-1` at
the head of link `l`, and `0` otherwise (canceling to `0` on self-loops). -/
def incidenceMatrix [DecidableEq V] (Q : V → V → Type*) (v : V) (l : LinkId Q) : ℝ :=
  (if l.1 = v then 1 else 0) - (if l.2.1 = v then 1 else 0)

theorem incidenceMatrix_def [DecidableEq V] (Q : V → V → Type*) (v : V) (l : LinkId Q) :
    incidenceMatrix Q v l = (if l.1 = v then 1 else 0) - (if l.2.1 = v then 1 else 0) := rfl

/-- On any non-self-loop link `l` (`l.1 ≠ l.2.1`), `incidenceMatrix Q v l` evaluates to `1` if `l`
starts at `v`, `-1` if `l` ends at `v`, and `0` otherwise. -/
theorem incidenceMatrix_of_ne [DecidableEq V] {Q : V → V → Type*} {l : LinkId Q}
    (hne : l.1 ≠ l.2.1) (v : V) :
    incidenceMatrix Q v l =
      if v = l.1 then 1 else if v = l.2.1 then -1 else 0 := by
  rw [incidenceMatrix_def]
  by_cases h1 : v = l.1
  · simp [h1, hne.symm]
  · by_cases h2 : v = l.2.1
    · simp [h2, hne, hne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- On a self-loop link (`l.1 = l.2.1`), `incidenceMatrix Q v l = 0`. -/
@[simp, grind =] theorem incidenceMatrix_self [DecidableEq V] {Q : V → V → Type*} {l : LinkId Q}
    (hself : l.1 = l.2.1) (v : V) : incidenceMatrix Q v l = 0 := by
  simp [incidenceMatrix_def, hself]

/-- Matrix–vector product `(A x)_v = ∑_l A_{v,l} x_l` of a node-link matrix `A` with an arrow
assignment `x`. -/
def incidenceMul [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (A : V → LinkId Q → ℝ) (x : TauCeti.Assignment Q ℝ) (v : V) : ℝ :=
  ∑ l : LinkId Q, A v l * x l.2.2

theorem incidenceMul_def [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (A : V → LinkId Q → ℝ) (x : TauCeti.Assignment Q ℝ) (v : V) :
    incidenceMul A x v = ∑ l : LinkId Q, A v l * x l.2.2 := rfl

private lemma sum_linkId [Fintype V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
    (g : LinkId Q → ℝ) :
    (∑ l : LinkId Q, g l) = ∑ u, ∑ w, ∑ e : Q u w, g ⟨u, w, e⟩ := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun u _ ↦ Fintype.sum_sigma _

/-- Applying the incidence matrix `A` to `x` yields `outflowAt x v - inflowAt x v` at `v`. -/
theorem incidenceMul_incidenceMatrix_eq_outflow_sub_inflow [DecidableEq V] [Fintype V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (x : TauCeti.Assignment Q ℝ) (v : V) :
    incidenceMul (incidenceMatrix Q) x v = TauCeti.outflowAt x v - TauCeti.inflowAt x v := by
  rw [incidenceMul_def, sum_linkId]
  simp only [incidenceMatrix_def, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [TauCeti.outflowAt_eq_sum]
    rw [Finset.sum_eq_single v
      (fun u _ hu ↦ Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ by
        simp [hu])
      (fun h ↦ False.elim (h (Finset.mem_univ v)))]
    simp
  · rw [TauCeti.inflowAt_eq_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single v
      (fun w _ hw ↦ Finset.sum_eq_zero fun e _ ↦ by simp [hw])
      (fun h ↦ False.elim (h (Finset.mem_univ v)))]
    simp

/-- Applying the incidence matrix `A` to `x` equals `-TauCeti.excessAt x v` at every vertex `v`. -/
theorem incidenceMul_incidenceMatrix_eq_neg_excessAt [DecidableEq V] [Fintype V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (x : TauCeti.Assignment Q ℝ) (v : V) :
    incidenceMul (incidenceMatrix Q) x v = -TauCeti.excessAt x v := by
  rw [incidenceMul_incidenceMatrix_eq_outflow_sub_inflow,
    TauCeti.excessAt_eq_inflowAt_sub_outflowAt, neg_sub]

section Demands

variable [DecidableEq V]

/-- Node demand vector `y^{(i,t,c_+)}` for the pre-charging segment from `O i` to station `c`. -/
def nodeDemandPre {S : Finset V} {N : ℕ} (O : Fin N → V)
    (qCharger : Fin N → AgentCategory → ↥S → ℝ) (i : Fin N) (t : AgentCategory)
    (c : ↥S) (v : V) : ℝ :=
  (if v = O i then qCharger i t c else 0) - (if v = c.1 then qCharger i t c else 0)

theorem nodeDemandPre_def {S : Finset V} {N : ℕ} (O : Fin N → V)
    (qCharger : Fin N → AgentCategory → ↥S → ℝ) (i : Fin N) (t : AgentCategory)
    (c : ↥S) (v : V) :
    nodeDemandPre O qCharger i t c v =
      (if v = O i then qCharger i t c else 0) - (if v = c.1 then qCharger i t c else 0) := rfl

/-- Piecewise evaluation of `nodeDemandPre` when origin `O i` and station `c.1` are distinct. -/
theorem nodeDemandPre_of_ne {S : Finset V} {N : ℕ} {O : Fin N → V}
    (qCharger : Fin N → AgentCategory → ↥S → ℝ) {i : Fin N} {c : ↥S} (hne : O i ≠ c.1)
    (t : AgentCategory) (v : V) :
    nodeDemandPre O qCharger i t c v =
      if v = O i then qCharger i t c else if v = c.1 then -qCharger i t c else 0 := by
  rw [nodeDemandPre_def]
  by_cases h1 : v = O i
  · subst h1; simp [hne]
  · by_cases h2 : v = c.1
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Node demand vector `y^{(i,t,c_-)}` for the post-charging segment from station `c` to `D i`. -/
def nodeDemandPost {S : Finset V} {N : ℕ} (D : Fin N → V)
    (qCharger : Fin N → AgentCategory → ↥S → ℝ) (i : Fin N) (t : AgentCategory)
    (c : ↥S) (v : V) : ℝ :=
  (if v = c.1 then qCharger i t c else 0) - (if v = D i then qCharger i t c else 0)

theorem nodeDemandPost_def {S : Finset V} {N : ℕ} (D : Fin N → V)
    (qCharger : Fin N → AgentCategory → ↥S → ℝ) (i : Fin N) (t : AgentCategory)
    (c : ↥S) (v : V) :
    nodeDemandPost D qCharger i t c v =
      (if v = c.1 then qCharger i t c else 0) - (if v = D i then qCharger i t c else 0) := rfl

/-- Piecewise evaluation of `nodeDemandPost` when station `c.1` and destination `D i` are distinct.
-/
theorem nodeDemandPost_of_ne {S : Finset V} {N : ℕ} {D : Fin N → V}
    (qCharger : Fin N → AgentCategory → ↥S → ℝ) {i : Fin N} {c : ↥S} (hne : c.1 ≠ D i)
    (t : AgentCategory) (v : V) :
    nodeDemandPost D qCharger i t c v =
      if v = c.1 then qCharger i t c else if v = D i then -qCharger i t c else 0 := by
  rw [nodeDemandPost_def]
  by_cases h1 : v = c.1
  · subst h1; simp [hne]
  · by_cases h2 : v = D i
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Node demand vector `y^{(i,t,nc)}` for non-charging vehicles traveling directly from `O i` to
`D i`. -/
def nodeDemandNonCharging {S : Finset V} {N : ℕ} (O D : Fin N → V)
    (q : Fin N → AgentCategory → ℝ) (qCharger : Fin N → AgentCategory → ↥S → ℝ)
    (i : Fin N) (t : AgentCategory) (v : V) : ℝ :=
  (if v = O i then q i t - ∑ c : ↥S, qCharger i t c else 0) -
    (if v = D i then q i t - ∑ c : ↥S, qCharger i t c else 0)

theorem nodeDemandNonCharging_def {S : Finset V} {N : ℕ} (O D : Fin N → V)
    (q : Fin N → AgentCategory → ℝ) (qCharger : Fin N → AgentCategory → ↥S → ℝ)
    (i : Fin N) (t : AgentCategory) (v : V) :
    nodeDemandNonCharging O D q qCharger i t v =
      (if v = O i then q i t - ∑ c : ↥S, qCharger i t c else 0) -
        (if v = D i then q i t - ∑ c : ↥S, qCharger i t c else 0) := rfl

/-- Piecewise evaluation of `nodeDemandNonCharging` when `O i` and `D i` are distinct. -/
theorem nodeDemandNonCharging_of_ne {S : Finset V} {N : ℕ} {O D : Fin N → V}
    (q : Fin N → AgentCategory → ℝ) (qCharger : Fin N → AgentCategory → ↥S → ℝ)
    {i : Fin N} (hne : O i ≠ D i) (t : AgentCategory) (v : V) :
    nodeDemandNonCharging O D q qCharger i t v =
      if v = O i then q i t - ∑ c : ↥S, qCharger i t c
      else if v = D i then -(q i t - ∑ c : ↥S, qCharger i t c) else 0 := by
  rw [nodeDemandNonCharging_def]
  by_cases h1 : v = O i
  · subst h1; simp [hne]
  · by_cases h2 : v = D i
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Equivalence between `A x = y^{(i,t,c_+)}` and excess conservation for `O i → c.1`. -/
theorem incidenceMul_eq_nodeDemandPre_iff [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} (O : Fin N → V)
    (qCharger : Fin N → AgentCategory → ↥S → ℝ) (i : Fin N) (t : AgentCategory)
    (c : ↥S) (x : TauCeti.Assignment Q ℝ) :
    (∀ v, incidenceMul (incidenceMatrix Q) x v = nodeDemandPre O qCharger i t c v) ↔
      (∀ v, TauCeti.excessAt x v =
        (if v = c.1 then qCharger i t c else 0) - (if v = O i then qCharger i t c else 0)) := by
  refine forall_congr' fun v ↦ ?_
  rw [incidenceMul_incidenceMatrix_eq_neg_excessAt, nodeDemandPre_def]
  constructor <;> intro h <;> linarith

/-- Equivalence between `A x = y^{(i,t,c_-)}` and excess conservation for `c.1 → D i`. -/
theorem incidenceMul_eq_nodeDemandPost_iff [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} (D : Fin N → V)
    (qCharger : Fin N → AgentCategory → ↥S → ℝ) (i : Fin N) (t : AgentCategory)
    (c : ↥S) (x : TauCeti.Assignment Q ℝ) :
    (∀ v, incidenceMul (incidenceMatrix Q) x v = nodeDemandPost D qCharger i t c v) ↔
      (∀ v, TauCeti.excessAt x v =
        (if v = D i then qCharger i t c else 0) - (if v = c.1 then qCharger i t c else 0)) := by
  refine forall_congr' fun v ↦ ?_
  rw [incidenceMul_incidenceMatrix_eq_neg_excessAt, nodeDemandPost_def]
  constructor <;> intro h <;> linarith

/-- Equivalence between `A x = y^{(i,t,nc)}` and excess conservation for `O i → D i`. -/
theorem incidenceMul_eq_nodeDemandNonCharging_iff [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {S : Finset V} {N : ℕ} (O D : Fin N → V)
    (q : Fin N → AgentCategory → ℝ) (qCharger : Fin N → AgentCategory → ↥S → ℝ)
    (i : Fin N) (t : AgentCategory) (x : TauCeti.Assignment Q ℝ) :
    (∀ v, incidenceMul (incidenceMatrix Q) x v = nodeDemandNonCharging O D q qCharger i t v) ↔
      (∀ v, TauCeti.excessAt x v =
        (if v = D i then q i t - ∑ c : ↥S, qCharger i t c else 0) -
          (if v = O i then q i t - ∑ c : ↥S, qCharger i t c else 0)) := by
  refine forall_congr' fun v ↦ ?_
  rw [incidenceMul_incidenceMatrix_eq_neg_excessAt, nodeDemandNonCharging_def]
  constructor <;> intro h <;> linarith

end Demands

end IncidenceAndDemands

/-! ### Routing matrix and route–link linear mapping -/

section RoutingMatrix

variable {V : Type*} {Q : V → V → Type*} {S : Finset V} {o d : V}

/-- Ordered list of directed road links traversed by a route `r`. -/
def Route.linkList : Route Q S o d → List (LinkId Q)
  | .nonCharging p => p.1.arrows
  | .charging _ p₁ p₂ => p₁.1.arrows ++ p₂.1.arrows

theorem Route.linkList_def (r : Route Q S o d) :
    r.linkList = match r with
      | .nonCharging p => p.1.arrows
      | .charging _ p₁ p₂ => p₁.1.arrows ++ p₂.1.arrows := rfl

@[simp, grind =] theorem Route.linkList_nonCharging (p : TauCeti.SimplePath Q o d) :
    (Route.nonCharging (S := S) p).linkList = p.1.arrows := rfl

@[simp, grind =] theorem Route.linkList_charging (v : ↥S) (p₁ : TauCeti.SimplePath Q o v.1)
    (p₂ : TauCeti.SimplePath Q v.1 d) :
    (Route.charging v p₁ p₂).linkList = p₁.1.arrows ++ p₂.1.arrows := rfl

/-- Boolean indicator of whether route `r` uses directed link `l`. -/
def Route.usesLink [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (r : Route Q S o d) (l : LinkId Q) : Bool :=
  decide (l ∈ r.linkList)

theorem Route.usesLink_def [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (r : Route Q S o d) (l : LinkId Q) :
    r.usesLink l = decide (l ∈ r.linkList) := rfl

/-- On any non-charging simple path, `linkWeight` agrees with the `{0, 1}` indicator `usesLink`. -/
theorem Route.linkWeight_nonCharging_eq_ite [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (p : TauCeti.SimplePath Q o d) {u v : V} (e : Q u v) :
    (Route.nonCharging (S := S) p).linkWeight e =
      if (Route.nonCharging (S := S) p).usesLink ⟨u, v, e⟩ then 1 else 0 := by
  rw [Route.linkWeight_nonCharging, Route.usesLink_def, Route.linkList_nonCharging]
  by_cases he : (⟨u, v, e⟩ : LinkId Q) ∈ p.1.arrows
  · simp [he, TauCeti.walkAssignment_eq_of_mem p.2.nodup_arrows (1 : ℝ) he]
  · simp [he, TauCeti.walkAssignment_eq_zero_of_notMem p.1 (1 : ℝ) he]

/-- On any charging route whose pre- and post-charging simple paths share no directed links,
`linkWeight` agrees with the `{0, 1}` indicator `usesLink`. -/
theorem Route.linkWeight_charging_eq_ite_of_disjoint [DecidableEq V]
    [∀ u v, DecidableEq (Q u v)] (w : ↥S) (p₁ : TauCeti.SimplePath Q o w.1)
    (p₂ : TauCeti.SimplePath Q w.1 d) (hdisj : List.Disjoint p₁.1.arrows p₂.1.arrows)
    {u v : V} (e : Q u v) :
    (Route.charging w p₁ p₂).linkWeight e =
      if (Route.charging w p₁ p₂).usesLink ⟨u, v, e⟩ then 1 else 0 := by
  rw [Route.linkWeight_charging, Route.usesLink_def, Route.linkList_charging]
  by_cases h1 : (⟨u, v, e⟩ : LinkId Q) ∈ p₁.1.arrows
  · have h2 : (⟨u, v, e⟩ : LinkId Q) ∉ p₂.1.arrows := hdisj h1
    simp [h1, h2, TauCeti.walkAssignment_eq_of_mem p₁.2.nodup_arrows (1 : ℝ) h1,
      TauCeti.walkAssignment_eq_zero_of_notMem p₂.1 (1 : ℝ) h2]
  · by_cases h2 : (⟨u, v, e⟩ : LinkId Q) ∈ p₂.1.arrows
    · simp [h1, h2, TauCeti.walkAssignment_eq_zero_of_notMem p₁.1 (1 : ℝ) h1,
        TauCeti.walkAssignment_eq_of_mem p₂.2.nodup_arrows (1 : ℝ) h2]
    · simp [h1, h2, TauCeti.walkAssignment_eq_zero_of_notMem p₁.1 (1 : ℝ) h1,
        TauCeti.walkAssignment_eq_zero_of_notMem p₂.1 (1 : ℝ) h2]

/-- Binary `{0, 1}` routing matrix `R_{l, r} ∈ {0, 1}` for an indexed candidate route library `lib`,
taking value `1` if route `lib r` uses link `l` and `0` otherwise. -/
def routeBinaryMatrix [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (l : LinkId Q) (r : Fin M) : ℝ :=
  if (lib r).2.2.usesLink l then 1 else 0

theorem routeBinaryMatrix_def [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (l : LinkId Q) (r : Fin M) :
    routeBinaryMatrix lib l r = if (lib r).2.2.usesLink l then 1 else 0 := rfl

/-- Every entry of `routeBinaryMatrix` lies in `{0, 1}`. -/
theorem routeBinaryMatrix_mem_zero_one [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (l : LinkId Q) (r : Fin M) :
    routeBinaryMatrix lib l r = 0 ∨ routeBinaryMatrix lib l r = 1 := by
  rw [routeBinaryMatrix_def]; split_ifs <;> simp

/-- Link-weight routing matrix `R_{l, r}` recording the exact link weight `(lib r).2.2.linkWeight`
of route `lib r` on link `l`. -/
noncomputable def routeLinkMatrix {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (l : LinkId Q) (r : Fin M) : ℝ :=
  (lib r).2.2.linkWeight l.2.2

theorem routeLinkMatrix_def {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (l : LinkId Q) (r : Fin M) :
    routeLinkMatrix lib l r = (lib r).2.2.linkWeight l.2.2 := rfl

/-- When every charging route in `lib` has arrow-disjoint pre- and post-charging segments,
`routeLinkMatrix lib` coincides identically with the binary `{0, 1}` matrix `routeBinaryMatrix lib`.
-/
theorem routeLinkMatrix_eq_routeBinaryMatrix [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M → Σ i : Fin N, AgentCategory × Route Q S (O i) (D i))
    (hdisj : ∀ r : Fin M, match (lib r).2.2 with
      | .nonCharging _ => True
      | .charging _ p₁ p₂ => List.Disjoint p₁.1.arrows p₂.1.arrows) :
    routeLinkMatrix lib = routeBinaryMatrix lib := by
  funext l r
  rcases l with ⟨u, v, e⟩
  rw [routeLinkMatrix_def, routeBinaryMatrix_def]
  have hd := hdisj r
  cases hr : (lib r).2.2 with
  | nonCharging p => exact Route.linkWeight_nonCharging_eq_ite p e
  | charging w p₁ p₂ =>
      rw [hr] at hd
      exact Route.linkWeight_charging_eq_ite_of_disjoint w p₁ p₂ hd e

/-- Route-to-link matrix–vector product `(R f)_l = ∑ r, R l r * f r`. -/
def routeLinkMul {M : ℕ} (R : LinkId Q → Fin M → ℝ) (fVec : Fin M → ℝ) (l : LinkId Q) : ℝ :=
  ∑ r : Fin M, R l r * fVec r

theorem routeLinkMul_def {M : ℕ} (R : LinkId Q → Fin M → ℝ) (fVec : Fin M → ℝ) (l : LinkId Q) :
    routeLinkMul R fVec l = ∑ r : Fin M, R l r * fVec r := rfl

/-- When `lib` bijectively enumerates all feasible `(i, t, r)` triples, the aggregate link flow
`linkFlowOfRoute f` satisfies `x = R f` (`linkFlowOfRoute f l.2.2 = routeLinkMul ... l`). -/
theorem linkFlowOfRoute_eq_routeLinkMul [Fintype V] [∀ u v, Fintype (Q u v)]
    {N M : ℕ} {O D : Fin N → V}
    (lib : Fin M ≃ Σ i : Fin N, Σ t : AgentCategory, ↥(feasibleRoutes Q S (O i) (D i) t))
    (f : RouteFlow Q S O D) (l : LinkId Q) :
    linkFlowOfRoute f l.2.2 =
      routeLinkMul (routeLinkMatrix (fun m ↦ ⟨(lib m).1, (lib m).2.1, (lib m).2.2.1⟩))
        (fun m ↦ f (lib m).1 (lib m).2.1 (lib m).2.2.1) l := by
  rcases l with ⟨u, v, e⟩
  rw [linkFlowOfRoute_apply]
  simp only [routeLinkMul_def, routeLinkMatrix_def]
  rw [Equiv.sum_comp lib (fun x ↦ x.2.2.1.linkWeight e * f x.1 x.2.1 x.2.2.1)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_coe_sort (feasibleRoutes Q S (O i) (D i) t)]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm (f i t r.1) (r.1.linkWeight e)

end RoutingMatrix

/-! ### Link-flow variables, Beckmann potential, and Problem `(CP)` -/

/-- Decomposed link-flow and charger-demand vector for Problem `(CP)`, tracking pre-charging link
flows `x^{(i,t,c_+)}`, post-charging link flows `x^{(i,t,c_-)}`, non-charging link flows
`x^{(i,t,nc)}`, and station demands `q^{(i,t,c)}`. -/
@[ext]
structure LinkFlow {V : Type*} (Q : V → V → Type*) (S : Finset V) (N : ℕ) where
  /-- Pre-charging link flow `x^{(i,t,c_+)}` from origin `O i` to station `c`. -/
  pre : Fin N → AgentCategory → ↥S → TauCeti.Assignment Q ℝ
  /-- Post-charging link flow `x^{(i,t,c_-)}` from station `c` to destination `D i`. -/
  post : Fin N → AgentCategory → ↥S → TauCeti.Assignment Q ℝ
  /-- Non-charging link flow `x^{(i,t,nc)}` from origin `O i` to destination `D i`. -/
  nonCharging : Fin N → AgentCategory → TauCeti.Assignment Q ℝ
  /-- Charger demand `q^{(i,t,c)}` assigned to station `c`. -/
  chargerDemand : Fin N → AgentCategory → ↥S → ℝ

section LinkFlowAlgebra

variable {V : Type*} {Q : V → V → Type*} {S : Finset V} {N : ℕ}

instance : Zero (LinkFlow Q S N) :=
  ⟨⟨0, 0, 0, 0⟩⟩

instance : Add (LinkFlow Q S N) :=
  ⟨fun a b ↦ ⟨a.pre + b.pre, a.post + b.post, a.nonCharging + b.nonCharging,
    a.chargerDemand + b.chargerDemand⟩⟩

instance : Neg (LinkFlow Q S N) :=
  ⟨fun a ↦ ⟨-a.pre, -a.post, -a.nonCharging, -a.chargerDemand⟩⟩

instance : Sub (LinkFlow Q S N) :=
  ⟨fun a b ↦ ⟨a.pre - b.pre, a.post - b.post, a.nonCharging - b.nonCharging,
    a.chargerDemand - b.chargerDemand⟩⟩

instance : SMul ℕ (LinkFlow Q S N) :=
  ⟨fun n a ↦ ⟨n • a.pre, n • a.post, n • a.nonCharging, n • a.chargerDemand⟩⟩

instance : SMul ℤ (LinkFlow Q S N) :=
  ⟨fun z a ↦ ⟨z • a.pre, z • a.post, z • a.nonCharging, z • a.chargerDemand⟩⟩

instance : SMul ℝ (LinkFlow Q S N) :=
  ⟨fun r a ↦ ⟨r • a.pre, r • a.post, r • a.nonCharging, r • a.chargerDemand⟩⟩

@[simp] theorem LinkFlow.zero_pre : (0 : LinkFlow Q S N).pre = 0 := rfl
@[simp] theorem LinkFlow.zero_post : (0 : LinkFlow Q S N).post = 0 := rfl
@[simp] theorem LinkFlow.zero_nonCharging : (0 : LinkFlow Q S N).nonCharging = 0 := rfl
@[simp] theorem LinkFlow.zero_chargerDemand : (0 : LinkFlow Q S N).chargerDemand = 0 := rfl

@[simp] theorem LinkFlow.add_pre (a b : LinkFlow Q S N) : (a + b).pre = a.pre + b.pre := rfl
@[simp] theorem LinkFlow.add_post (a b : LinkFlow Q S N) : (a + b).post = a.post + b.post := rfl
@[simp] theorem LinkFlow.add_nonCharging (a b : LinkFlow Q S N) :
    (a + b).nonCharging = a.nonCharging + b.nonCharging := rfl
@[simp] theorem LinkFlow.add_chargerDemand (a b : LinkFlow Q S N) :
    (a + b).chargerDemand = a.chargerDemand + b.chargerDemand := rfl

@[simp] theorem LinkFlow.smul_pre (r : ℝ) (a : LinkFlow Q S N) :
    (r • a).pre = r • a.pre := rfl
@[simp] theorem LinkFlow.smul_post (r : ℝ) (a : LinkFlow Q S N) :
    (r • a).post = r • a.post := rfl
@[simp] theorem LinkFlow.smul_nonCharging (r : ℝ) (a : LinkFlow Q S N) :
    (r • a).nonCharging = r • a.nonCharging := rfl
@[simp] theorem LinkFlow.smul_chargerDemand (r : ℝ) (a : LinkFlow Q S N) :
    (r • a).chargerDemand = r • a.chargerDemand := rfl

instance : AddCommGroup (LinkFlow Q S N) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

instance : Module ℝ (LinkFlow Q S N) where
  one_smul a := by ext <;> exact one_smul (ℝ) _
  mul_smul r s a := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r a b := by ext <;> exact smul_add r _ _
  add_smul r s a := by ext <;> exact add_smul r s _
  zero_smul a := by ext <;> exact zero_smul (ℝ) _

/-- Combined link flow `x^{(i,t,c)} = x^{(i,t,c_+)} + x^{(i,t,c_-)}` for vehicles of OD `i` and
category `t` charging at station `c`. -/
def LinkFlow.chargingLinkFlow (lf : LinkFlow Q S N) (i : Fin N) (t : AgentCategory) (c : ↥S) :
    TauCeti.Assignment Q ℝ :=
  lf.pre i t c + lf.post i t c

theorem LinkFlow.chargingLinkFlow_def (lf : LinkFlow Q S N) (i : Fin N) (t : AgentCategory)
    (c : ↥S) :
    lf.chargingLinkFlow i t c = lf.pre i t c + lf.post i t c := rfl

/-- Aggregate road-link flow `x_l = ∑_{i,t} (x_l^{(i,t,nc)} + ∑_c x_l^{(i,t,c)})` induced by `lf`.
-/
def LinkFlow.totalLinkFlow (lf : LinkFlow Q S N) : TauCeti.Assignment Q ℝ :=
  fun _ _ e ↦ ∑ i, ∑ t, (lf.nonCharging i t e + ∑ c : ↥S, lf.chargingLinkFlow i t c e)

theorem LinkFlow.totalLinkFlow_def (lf : LinkFlow Q S N) :
    lf.totalLinkFlow =
      fun _ _ e ↦ ∑ i, ∑ t, (lf.nonCharging i t e + ∑ c : ↥S, lf.chargingLinkFlow i t c e) := rfl

@[simp, grind =] theorem LinkFlow.totalLinkFlow_apply (lf : LinkFlow Q S N) {u v : V} (e : Q u v) :
    lf.totalLinkFlow e =
      ∑ i, ∑ t, (lf.nonCharging i t e + ∑ c : ↥S, lf.chargingLinkFlow i t c e) := rfl

@[simp] theorem LinkFlow.totalLinkFlow_add (a b : LinkFlow Q S N) :
    (a + b).totalLinkFlow = a.totalLinkFlow + b.totalLinkFlow := by
  funext u v e
  change ∑ i, ∑ t, ((a.nonCharging i t e + b.nonCharging i t e) +
      ∑ c : ↥S, ((a.pre i t c e + b.pre i t c e) + (a.post i t c e + b.post i t c e))) =
    (∑ i, ∑ t, (a.nonCharging i t e + ∑ c : ↥S, (a.pre i t c e + a.post i t c e))) +
      ∑ i, ∑ t, (b.nonCharging i t e + ∑ c : ↥S, (b.pre i t c e + b.post i t c e))
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ by ring)

@[simp] theorem LinkFlow.totalLinkFlow_smul (r : ℝ) (a : LinkFlow Q S N) :
    (r • a).totalLinkFlow = r • a.totalLinkFlow := by
  funext u v e
  change ∑ i, ∑ t, (r * a.nonCharging i t e +
      ∑ c : ↥S, (r * a.pre i t c e + r * a.post i t c e)) =
    r * ∑ i, ∑ t, (a.nonCharging i t e + ∑ c : ↥S, (a.pre i t c e + a.post i t c e))
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Aggregate charger flow `\hat{x}_c = ∑_{i,t} q^{(i,t,c)}` at station `c` induced by `lf`. -/
def LinkFlow.totalChargerFlow (lf : LinkFlow Q S N) (c : ↥S) : ℝ :=
  ∑ i, ∑ t, lf.chargerDemand i t c

theorem LinkFlow.totalChargerFlow_def (lf : LinkFlow Q S N) (c : ↥S) :
    lf.totalChargerFlow c = ∑ i, ∑ t, lf.chargerDemand i t c := rfl

@[simp] theorem LinkFlow.totalChargerFlow_add (a b : LinkFlow Q S N) (c : ↥S) :
    (a + b).totalChargerFlow c = a.totalChargerFlow c + b.totalChargerFlow c := by
  simp [totalChargerFlow_def, Finset.sum_add_distrib]

@[simp] theorem LinkFlow.totalChargerFlow_smul (r : ℝ) (a : LinkFlow Q S N) (c : ↥S) :
    (r • a).totalChargerFlow c = r * a.totalChargerFlow c := by
  simp [totalChargerFlow_def, Finset.mul_sum]

/-- Beckmann link-and-charger potential $\Phi(\mathbf{x}, \hat{\mathbf{x}})$ (Eq. 11). -/
noncomputable def beckmannPotential [Fintype V] [∀ u v, Fintype (Q u v)]
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (x : TauCeti.Assignment Q ℝ) (xHat : ↥S → ℝ) : ℝ :=
  (∑ u, ∑ v, ∑ e : Q u v, ∫ ξ in (0 : ℝ)..(x e), dLink e ξ) +
    (∑ c : ↥S, ∫ ξ in (0 : ℝ)..(xHat c), dCharger c.1 ξ)

theorem beckmannPotential_def [Fintype V] [∀ u v, Fintype (Q u v)]
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (x : TauCeti.Assignment Q ℝ) (xHat : ↥S → ℝ) :
    beckmannPotential dLink dCharger x xHat =
      (∑ u, ∑ v, ∑ e : Q u v, ∫ ξ in (0 : ℝ)..(x e), dLink e ξ) +
        (∑ c : ↥S, ∫ ξ in (0 : ℝ)..(xHat c), dCharger c.1 ξ) := rfl

/-- Objective function of the link-space optimization problem `(CP)` (Eq. 12):
$\Phi(\mathbf{x}, \hat{\mathbf{x}}) - \sum_{i=1}^N c_i \mathbf{1}^T \hat{\mathbf{x}}^{(i, 3)}$. -/
noncomputable def cpObjective [Fintype V] [∀ u v, Fintype (Q u v)]
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (lf : LinkFlow Q S N) : ℝ :=
  beckmannPotential dLink dCharger lf.totalLinkFlow lf.totalChargerFlow -
    ∑ i : Fin N, benefit i * ∑ c : ↥S, lf.chargerDemand i .F3 c

theorem cpObjective_def [Fintype V] [∀ u v, Fintype (Q u v)]
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ) (benefit : Fin N → ℝ)
    (lf : LinkFlow Q S N) :
    cpObjective dLink dCharger benefit lf =
      beckmannPotential dLink dCharger lf.totalLinkFlow lf.totalChargerFlow -
        ∑ i : Fin N, benefit i * ∑ c : ↥S, lf.chargerDemand i .F3 c := rfl

/-- Total user delay $c_d(\mathbf{x}, \hat{\mathbf{x}})$ in link-space (Eq. 13). -/
def cpTotalDelay [Fintype V] [∀ u v, Fintype (Q u v)]
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (x : TauCeti.Assignment Q ℝ) (xHat : ↥S → ℝ) : ℝ :=
  (∑ u, ∑ v, ∑ e : Q u v, x e * dLink e (x e)) +
    (∑ c : ↥S, xHat c * dCharger c.1 (xHat c))

theorem cpTotalDelay_def [Fintype V] [∀ u v, Fintype (Q u v)]
    (dLink : LinkDelay Q) (dCharger : V → ℝ → ℝ)
    (x : TauCeti.Assignment Q ℝ) (xHat : ↥S → ℝ) :
    cpTotalDelay dLink dCharger x xHat =
      (∑ u, ∑ v, ∑ e : Q u v, x e * dLink e (x e)) +
        (∑ c : ↥S, xHat c * dCharger c.1 (xHat c)) := rfl

/-- Nonnegative link and charger flows under nonnegative delay functions yield nonnegative
`cpTotalDelay`. -/
theorem cpTotalDelay_nonneg [Fintype V] [∀ u v, Fintype (Q u v)]
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ}
    (hdLink : ∀ ⦃u v : V⦄ (e : Q u v) {x : ℝ}, 0 ≤ x → 0 ≤ dLink e x)
    (hdCharger : ∀ (c : ↥S) {x : ℝ}, 0 ≤ x → 0 ≤ dCharger c.1 x)
    {x : TauCeti.Assignment Q ℝ} (hx : 0 ≤ x) {xHat : ↥S → ℝ} (hxHat : ∀ c, 0 ≤ xHat c) :
    0 ≤ cpTotalDelay dLink dCharger x xHat := by
  rw [cpTotalDelay_def]
  exact add_nonneg
    (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      mul_nonneg (hx u v e) (hdLink e (hx u v e)))
    (Finset.sum_nonneg fun c _ ↦ mul_nonneg (hxHat c) (hdCharger c (hxHat c)))

/-- Feasibility predicate for Problem `(CP)` (Eq. 12): nonnegativity of subflows and station
demands, nodal flow conservation `A x = y` on pre-charging, post-charging, and non-charging
segments, and demand partitioning across categories `F1`, `F2`, and `F3`. -/
def IsFeasibleLinkFlow [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (O D : Fin N → V) (q : Fin N → AgentCategory → ℝ) (lf : LinkFlow Q S N) : Prop :=
  (∀ i t c, 0 ≤ lf.pre i t c) ∧
    (∀ i t c, 0 ≤ lf.post i t c) ∧
    (∀ i t, 0 ≤ lf.nonCharging i t) ∧
    (∀ i t c, 0 ≤ lf.chargerDemand i t c) ∧
    (∀ i t c v,
      incidenceMul (incidenceMatrix Q) (lf.pre i t c) v =
        nodeDemandPre O lf.chargerDemand i t c v) ∧
    (∀ i t c v,
      incidenceMul (incidenceMatrix Q) (lf.post i t c) v =
        nodeDemandPost D lf.chargerDemand i t c v) ∧
    (∀ i t v,
      incidenceMul (incidenceMatrix Q) (lf.nonCharging i t) v =
        nodeDemandNonCharging O D q lf.chargerDemand i t v) ∧
    (∀ i t, ∑ c : ↥S, lf.chargerDemand i t c ≤ q i t) ∧
    (∀ i c, lf.chargerDemand i .F1 c = 0) ∧
    (∀ i, ∑ c : ↥S, lf.chargerDemand i .F2 c = q i .F2)

theorem isFeasibleLinkFlow_def [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (O D : Fin N → V) (q : Fin N → AgentCategory → ℝ) (lf : LinkFlow Q S N) :
    IsFeasibleLinkFlow O D q lf ↔
      (∀ i t c, 0 ≤ lf.pre i t c) ∧
        (∀ i t c, 0 ≤ lf.post i t c) ∧
        (∀ i t, 0 ≤ lf.nonCharging i t) ∧
        (∀ i t c, 0 ≤ lf.chargerDemand i t c) ∧
        (∀ i t c v,
          incidenceMul (incidenceMatrix Q) (lf.pre i t c) v =
            nodeDemandPre O lf.chargerDemand i t c v) ∧
        (∀ i t c v,
          incidenceMul (incidenceMatrix Q) (lf.post i t c) v =
            nodeDemandPost D lf.chargerDemand i t c v) ∧
        (∀ i t v,
          incidenceMul (incidenceMatrix Q) (lf.nonCharging i t) v =
            nodeDemandNonCharging O D q lf.chargerDemand i t v) ∧
        (∀ i t, ∑ c : ↥S, lf.chargerDemand i t c ≤ q i t) ∧
        (∀ i c, lf.chargerDemand i .F1 c = 0) ∧
        (∀ i, ∑ c : ↥S, lf.chargerDemand i .F2 c = q i .F2) := Iff.rfl

section FeasibleAccessors

variable [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)] {O D : Fin N → V}
  {q : Fin N → AgentCategory → ℝ} {lf : LinkFlow Q S N}

theorem IsFeasibleLinkFlow.pre_nonneg (h : IsFeasibleLinkFlow O D q lf)
    (i : Fin N) (t : AgentCategory) (c : ↥S) : 0 ≤ lf.pre i t c := h.1 i t c

theorem IsFeasibleLinkFlow.post_nonneg (h : IsFeasibleLinkFlow O D q lf)
    (i : Fin N) (t : AgentCategory) (c : ↥S) : 0 ≤ lf.post i t c := h.2.1 i t c

theorem IsFeasibleLinkFlow.nonCharging_nonneg (h : IsFeasibleLinkFlow O D q lf)
    (i : Fin N) (t : AgentCategory) : 0 ≤ lf.nonCharging i t := h.2.2.1 i t

theorem IsFeasibleLinkFlow.chargerDemand_nonneg (h : IsFeasibleLinkFlow O D q lf)
    (i : Fin N) (t : AgentCategory) (c : ↥S) : 0 ≤ lf.chargerDemand i t c := h.2.2.2.1 i t c

theorem IsFeasibleLinkFlow.totalLinkFlow_nonneg (h : IsFeasibleLinkFlow O D q lf) :
    0 ≤ lf.totalLinkFlow := by
  intro u v e
  rw [LinkFlow.totalLinkFlow_apply]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ add_nonneg
    (h.nonCharging_nonneg i t u v e)
    (Finset.sum_nonneg fun c _ ↦ add_nonneg (h.pre_nonneg i t c u v e) (h.post_nonneg i t c u v e))

theorem IsFeasibleLinkFlow.totalChargerFlow_nonneg (h : IsFeasibleLinkFlow O D q lf) (c : ↥S) :
    0 ≤ lf.totalChargerFlow c := by
  rw [LinkFlow.totalChargerFlow_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ h.chargerDemand_nonneg i t c

end FeasibleAccessors

/-! ### Convexity of Problem `(CP)` -/

private lemma incidenceMul_linear [Fintype V] [∀ u v, Fintype (Q u v)]
    (A : V → LinkId Q → ℝ) (a b : ℝ) (x y : TauCeti.Assignment Q ℝ) (v : V) :
    incidenceMul A (a • x + b • y) v = a * incidenceMul A x v + b * incidenceMul A y v := by
  simp only [incidenceMul_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have heval : (a • x + b • y) l.2.2 = a * x l.2.2 + b * y l.2.2 := rfl
  rw [heval]
  ring

private lemma nodeDemandPre_affine [DecidableEq V] (O : Fin N → V)
    (q₁ q₂ : Fin N → AgentCategory → ↥S → ℝ) (a b : ℝ)
    (i : Fin N) (t : AgentCategory) (c : ↥S) (v : V) :
    nodeDemandPre O (a • q₁ + b • q₂) i t c v =
      a * nodeDemandPre O q₁ i t c v + b * nodeDemandPre O q₂ i t c v := by
  simp only [nodeDemandPre_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma nodeDemandPost_affine [DecidableEq V] (D : Fin N → V)
    (q₁ q₂ : Fin N → AgentCategory → ↥S → ℝ) (a b : ℝ)
    (i : Fin N) (t : AgentCategory) (c : ↥S) (v : V) :
    nodeDemandPost D (a • q₁ + b • q₂) i t c v =
      a * nodeDemandPost D q₁ i t c v + b * nodeDemandPost D q₂ i t c v := by
  simp only [nodeDemandPost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma nodeDemandNonCharging_affine [DecidableEq V] (O D : Fin N → V)
    (q : Fin N → AgentCategory → ℝ) (q₁ q₂ : Fin N → AgentCategory → ↥S → ℝ)
    {a b : ℝ} (hab : a + b = 1) (i : Fin N) (t : AgentCategory) (v : V) :
    nodeDemandNonCharging O D q (a • q₁ + b • q₂) i t v =
      a * nodeDemandNonCharging O D q q₁ i t v + b * nodeDemandNonCharging O D q q₂ i t v := by
  have hsum : (∑ c : ↥S, (a • q₁ + b • q₂) i t c) =
      a * (∑ c : ↥S, q₁ i t c) + b * (∑ c : ↥S, q₂ i t c) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hq : q i t - (∑ c : ↥S, (a • q₁ + b • q₂) i t c) =
      a * (q i t - ∑ c : ↥S, q₁ i t c) + b * (q i t - ∑ c : ↥S, q₂ i t c) := by
    rw [hsum]
    calc
      q i t - (a * ∑ c : ↥S, q₁ i t c + b * ∑ c : ↥S, q₂ i t c)
        = (a + b) * q i t - (a * ∑ c : ↥S, q₁ i t c + b * ∑ c : ↥S, q₂ i t c) := by
            rw [hab, one_mul]
      _ = a * (q i t - ∑ c : ↥S, q₁ i t c) + b * (q i t - ∑ c : ↥S, q₂ i t c) := by ring
  simp only [nodeDemandNonCharging_def]
  split_ifs <;> linarith

/-- The feasible set of Problem `(CP)` is convex. -/
theorem convex_isFeasibleLinkFlow [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (O D : Fin N → V) (q : Fin N → AgentCategory → ℝ) :
    Convex ℝ {lf : LinkFlow Q S N | IsFeasibleLinkFlow O D q lf} := by
  intro lf₁ h₁ lf₂ h₂ a b ha hb hab
  refine ⟨fun i t c u v e ↦ add_nonneg (mul_nonneg ha (h₁.1 i t c u v e))
      (mul_nonneg hb (h₂.1 i t c u v e)),
    fun i t c u v e ↦ add_nonneg (mul_nonneg ha (h₁.2.1 i t c u v e))
      (mul_nonneg hb (h₂.2.1 i t c u v e)),
    fun i t u v e ↦ add_nonneg (mul_nonneg ha (h₁.2.2.1 i t u v e))
      (mul_nonneg hb (h₂.2.2.1 i t u v e)),
    fun i t c ↦ add_nonneg (mul_nonneg ha (h₁.2.2.2.1 i t c))
      (mul_nonneg hb (h₂.2.2.2.1 i t c)),
    fun i t c v ↦ ?_, fun i t c v ↦ ?_, fun i t v ↦ ?_, fun i t ↦ ?_, fun i c ↦ ?_, fun i ↦ ?_⟩
  · change incidenceMul (incidenceMatrix Q) (a • lf₁.pre i t c + b • lf₂.pre i t c) v =
      nodeDemandPre O (a • lf₁.chargerDemand + b • lf₂.chargerDemand) i t c v
    rw [incidenceMul_linear, nodeDemandPre_affine, h₁.2.2.2.2.1 i t c v,
      h₂.2.2.2.2.1 i t c v]
  · change incidenceMul (incidenceMatrix Q) (a • lf₁.post i t c + b • lf₂.post i t c) v =
      nodeDemandPost D (a • lf₁.chargerDemand + b • lf₂.chargerDemand) i t c v
    rw [incidenceMul_linear, nodeDemandPost_affine, h₁.2.2.2.2.2.1 i t c v,
      h₂.2.2.2.2.2.1 i t c v]
  · change incidenceMul (incidenceMatrix Q)
        (a • lf₁.nonCharging i t + b • lf₂.nonCharging i t) v =
      nodeDemandNonCharging O D q (a • lf₁.chargerDemand + b • lf₂.chargerDemand) i t v
    rw [incidenceMul_linear, nodeDemandNonCharging_affine O D q _ _ hab,
      h₁.2.2.2.2.2.2.1 i t v, h₂.2.2.2.2.2.2.1 i t v]
  · simp only [LinkFlow.add_chargerDemand, LinkFlow.smul_chargerDemand, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      a * (∑ c : ↥S, lf₁.chargerDemand i t c) + b * (∑ c : ↥S, lf₂.chargerDemand i t c)
        ≤ a * q i t + b * q i t :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2.2.2.2.2.2.1 i t) ha)
            (mul_le_mul_of_nonneg_left (h₂.2.2.2.2.2.2.2.1 i t) hb)
      _ = (a + b) * q i t := by ring
      _ = q i t := by rw [hab, one_mul]
  · simp [h₁.2.2.2.2.2.2.2.2.1 i c, h₂.2.2.2.2.2.2.2.2.1 i c]
  · simp only [LinkFlow.add_chargerDemand, LinkFlow.smul_chargerDemand, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      h₁.2.2.2.2.2.2.2.2.2 i, h₂.2.2.2.2.2.2.2.2.2 i]
    calc
      a * q i .F2 + b * q i .F2 = (a + b) * q i .F2 := by ring
      _ = q i .F2 := by rw [hab, one_mul]

private lemma mul_sub_le_integral_sub_cp {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_int : ∀ u : ℝ, 0 ≤ u → IntervalIntegrable g MeasureTheory.volume 0 u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    g a * (b - a) ≤ (∫ x in (0 : ℝ)..b, g x) - (∫ x in (0 : ℝ)..a, g x) := by
  rcases le_total a b with hab | hba
  · have hab_int : IntervalIntegrable g MeasureTheory.volume a b := by
      refine (hg_int b hb).mono_set ?_
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb]
      exact Set.Icc_subset_Icc_left ha
    have hsub : (∫ x in (0 : ℝ)..b, g x) - (∫ x in (0 : ℝ)..a, g x) = ∫ x in a..b, g x :=
      sub_eq_of_eq_add'
        (intervalIntegral.integral_add_adjacent_intervals (hg_int a ha) hab_int).symm
    rw [hsub]
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hab_int
      fun x hx ↦ hg_mono ha (ha.trans hx.1) hx.1
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  · have hba_int : IntervalIntegrable g MeasureTheory.volume b a := by
      refine (hg_int a ha).mono_set ?_
      rw [Set.uIcc_of_le hba, Set.uIcc_of_le ha]
      exact Set.Icc_subset_Icc_left hb
    have hadj : (∫ x in (0 : ℝ)..b, g x) + (∫ x in b..a, g x) = ∫ x in (0 : ℝ)..a, g x :=
      intervalIntegral.integral_add_adjacent_intervals (hg_int b hb) hba_int
    have hsym : (∫ x in a..b, g x) = -(∫ x in b..a, g x) := intervalIntegral.integral_symm b a
    have hmono := intervalIntegral.integral_mono_on hba hba_int intervalIntegrable_const
      fun x hx ↦ hg_mono (hb.trans hx.1) ha hx.2
    have hconst : ∫ x in b..a, g x ≤ g a * (a - b) := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
    linarith

private lemma convexOn_integral_nonneg {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_int : ∀ u : ℝ, 0 ≤ u → IntervalIntegrable g MeasureTheory.volume 0 u) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ ∫ x in (0 : ℝ)..t, g x) := by
  refine convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {x y z} hx hz hxy hyz ↦ ?_
  have hy : (0 : ℝ) ≤ y := hx.trans hxy.le
  have h1 := mul_sub_le_integral_sub_cp hg_mono hg_int hy hx
  have h2 := mul_sub_le_integral_sub_cp hg_mono hg_int hy hz
  rw [div_le_iff₀ (sub_pos.mpr hxy), div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hyz)]
  calc
    ((∫ s in (0 : ℝ)..y, g s) - ∫ s in (0 : ℝ)..x, g s) * (z - y) ≤
        (g y * (y - x)) * (z - y) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hyz.le)
    _ = (g y * (z - y)) * (y - x) := by ring
    _ ≤ ((∫ s in (0 : ℝ)..z, g s) - ∫ s in (0 : ℝ)..y, g s) * (y - x) :=
      mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hxy.le)

/-- Convexity of the link-space objective `cpObjective` on the cone of nonnegative `LinkFlow`
vectors whenever all link and charger delay functions are monotone non-decreasing on `[0, ∞)`. -/
theorem convexOn_cpObjective [Fintype V] [∀ u v, Fintype (Q u v)]
    {dLink : LinkDelay Q} {dCharger : V → ℝ → ℝ} (benefit : Fin N → ℝ)
    (hdLink_mono : ∀ ⦃u v : V⦄ (e : Q u v), MonotoneOn (dLink e) (Set.Ici 0))
    (hdCharger_mono : ∀ c : ↥S, MonotoneOn (dCharger c.1) (Set.Ici 0)) :
    ConvexOn ℝ {lf : LinkFlow Q S N |
        (∀ i t c, 0 ≤ lf.pre i t c) ∧ (∀ i t c, 0 ≤ lf.post i t c) ∧
        (∀ i t, 0 ≤ lf.nonCharging i t) ∧ (∀ i t c, 0 ≤ lf.chargerDemand i t c)}
      (cpObjective dLink dCharger benefit) := by
  have hdLink_int : ∀ ⦃u v : V⦄ (e : Q u v) (b : ℝ),
      0 ≤ b → IntervalIntegrable (dLink e) MeasureTheory.volume 0 b :=
    fun _ _ e b hb ↦ ((hdLink_mono e).mono
      (by rw [Set.uIcc_of_le hb]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hdCharger_int : ∀ (c : ↥S) (b : ℝ),
      0 ≤ b → IntervalIntegrable (dCharger c.1) MeasureTheory.volume 0 b :=
    fun c b hb ↦ ((hdCharger_mono c).mono
      (by rw [Set.uIcc_of_le hb]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  let K := {lf : LinkFlow Q S N |
    (∀ i t c, 0 ≤ lf.pre i t c) ∧ (∀ i t c, 0 ≤ lf.post i t c) ∧
    (∀ i t, 0 ≤ lf.nonCharging i t) ∧ (∀ i t c, 0 ≤ lf.chargerDemand i t c)}
  have hK : Convex ℝ K := by
    intro x hx y hy a b ha hb _
    exact ⟨fun i t c u v e ↦ add_nonneg (mul_nonneg ha (hx.1 i t c u v e))
        (mul_nonneg hb (hy.1 i t c u v e)),
      fun i t c u v e ↦ add_nonneg (mul_nonneg ha (hx.2.1 i t c u v e))
        (mul_nonneg hb (hy.2.1 i t c u v e)),
      fun i t u v e ↦ add_nonneg (mul_nonneg ha (hx.2.2.1 i t u v e))
        (mul_nonneg hb (hy.2.2.1 i t u v e)),
      fun i t c ↦ add_nonneg (mul_nonneg ha (hx.2.2.2 i t c))
        (mul_nonneg hb (hy.2.2.2 i t c))⟩
  refine ⟨hK, fun lf₁ h₁ lf₂ h₂ a b ha hb hab ↦ ?_⟩
  have hx₁ : ∀ u v (e : Q u v), 0 ≤ lf₁.totalLinkFlow e := fun u v e ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ add_nonneg
      (h₁.2.2.1 i t u v e)
      (Finset.sum_nonneg fun c _ ↦ add_nonneg (h₁.1 i t c u v e) (h₁.2.1 i t c u v e))
  have hx₂ : ∀ u v (e : Q u v), 0 ≤ lf₂.totalLinkFlow e := fun u v e ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ add_nonneg
      (h₂.2.2.1 i t u v e)
      (Finset.sum_nonneg fun c _ ↦ add_nonneg (h₂.1 i t c u v e) (h₂.2.1 i t c u v e))
  have hc₁ : ∀ c : ↥S, 0 ≤ lf₁.totalChargerFlow c := fun c ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ h₁.2.2.2 i t c
  have hc₂ : ∀ c : ↥S, 0 ≤ lf₂.totalChargerFlow c := fun c ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ h₂.2.2.2 i t c
  have hlink : (∑ u, ∑ v, ∑ e : Q u v, ∫ ξ in (0 : ℝ)..((a • lf₁ + b • lf₂).totalLinkFlow e),
        dLink e ξ) ≤
      a * (∑ u, ∑ v, ∑ e : Q u v, ∫ ξ in (0 : ℝ)..(lf₁.totalLinkFlow e), dLink e ξ) +
        b * (∑ u, ∑ v, ∑ e : Q u v, ∫ ξ in (0 : ℝ)..(lf₂.totalLinkFlow e), dLink e ξ) := by
    simp only [LinkFlow.totalLinkFlow_add, LinkFlow.totalLinkFlow_smul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
    exact (convexOn_integral_nonneg (hdLink_mono e) (hdLink_int e)).2
      (hx₁ u v e) (hx₂ u v e) ha hb hab
  have hchg : (∑ c : ↥S, ∫ ξ in (0 : ℝ)..((a • lf₁ + b • lf₂).totalChargerFlow c),
        dCharger c.1 ξ) ≤
      a * (∑ c : ↥S, ∫ ξ in (0 : ℝ)..(lf₁.totalChargerFlow c), dCharger c.1 ξ) +
        b * (∑ c : ↥S, ∫ ξ in (0 : ℝ)..(lf₂.totalChargerFlow c), dCharger c.1 ξ) := by
    simp only [LinkFlow.totalChargerFlow_add, LinkFlow.totalChargerFlow_smul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    exact (convexOn_integral_nonneg (hdCharger_mono c) (hdCharger_int c)).2
      (hc₁ c) (hc₂ c) ha hb hab
  have hben : (∑ i : Fin N, benefit i * ∑ c : ↥S, (a • lf₁ + b • lf₂).chargerDemand i .F3 c) =
      a * (∑ i : Fin N, benefit i * ∑ c : ↥S, lf₁.chargerDemand i .F3 c) +
        b * (∑ i : Fin N, benefit i * ∑ c : ↥S, lf₂.chargerDemand i .F3 c) := by
    simp only [LinkFlow.add_chargerDemand, LinkFlow.smul_chargerDemand, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  simp only [cpObjective_def, beckmannPotential_def, smul_eq_mul]
  linarith

end LinkFlowAlgebra

end Papers.arxiv_2512_12081
