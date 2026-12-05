module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj, A. Senthil Thilak, "Efficient
   $k$-limited Dominating Broadcasts in Product Graphs", arXiv:2502.04087,
   https://arxiv.org/abs/2502.04087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.04087/README.md.
-/

public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.Domination.PerfectCode
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Tactic.Linarith

/-!
# Foundations of Efficient $k$-Limited Dominating Broadcasts

Core definitions, APIs, structural properties, perfect-code and $2$-packing bridges, and
monotonicity theorems for efficient $k$-limited dominating broadcasts ($k$-ELDB), the minimum
covering radius $\mathrm{mcr}(G)$, the $k$-efficient broadcast domination number $\gamma_{ebk}(G)$,
the $k$-efficient covering number $F_k(G)$, $[k]-\{1\}$-efficiently dominatable ($1$-free) graphs,
and perfect $r$-codes on canonical `SimpleGraph` carriers.

## Main declarations

- **Broadcast primitives**: `broadcastingVertices`, `silentVertices`, `DominatesVertex`,
  `hearerSet`, `IsOverdominated`, `closedBroadcastNeighborhood`, `broadcastCost`.
- **Two-packings and efficient domination number**: `twoPackingInfluence`,
  `efficientDominationNumber` (reusing `SimpleGraph.IsTwoPacking` and `setClosedNeighborSet`).
- **Efficient $k$-limited broadcasts and invariants**: `IsKLimitedDominatingBroadcast`,
  `IsEfficientKLimitedBroadcast`, `IsKEfficientlyDominatable`, `mcr`, `gammaEB`,
  `IsEfficientKLimited`, `dominatedVertexSet`, `efficientCoveringNumber`,
  `IsKOneFreeEfficientlyDominatable`, `IsOneFree`, `IsPerfectRCode`.
- **Structural characterizations and monotonicity**:
  `isEfficientKLimitedBroadcast_one_iff_isPerfectCode`,
  `isKEfficientlyDominatable_one_iff_exists_isPerfectCode`, `mcr_eq_one_iff_exists_isPerfectCode`,
  `isPerfectRCode_one_iff_isPerfectCode`, `IsPerfectRCode.isEfficientKLimitedBroadcast`,
  `exists_isEfficientKLimitedBroadcast_radius`, `one_le_mcr`, `mcr_le_radius`,
  `not_isKEfficientlyDominatable_of_lt_mcr`, `gammaEB_anti`,
  `efficientDominationNumber_eq_efficientCoveringNumber_one`, `efficientCoveringNumber_mono`,
  `efficientCoveringNumber_le_card`, `efficientCoveringNumber_radius_eq_card`.

## Source correspondence

Corresponds to `m.tex` Section 1 and Section 2.2.1 (`1`-free
definition):
- Section 1 (`m.tex:161-175`): `SimpleGraph.IsTwoPacking`, `twoPackingInfluence`,
  `efficientDominationNumber`, `broadcastingVertices`, `silentVertices`, `DominatesVertex`,
  `hearerSet`, `IsOverdominated`, `closedBroadcastNeighborhood`, `broadcastCost`,
  `IsKLimitedDominatingBroadcast`.
- Section 1 (`Definition 1.1`–`Definition 1.4`, `Observation 1.1`–`Observation 1.2`):
  `IsEfficientKLimitedBroadcast`, `IsKEfficientlyDominatable`, `mcr`, `gammaEB`, `gammaEB_anti`,
  `IsEfficientKLimited`, `dominatedVertexSet`, `efficientCoveringNumber`,
  `efficientDominationNumber_eq_efficientCoveringNumber_one`, `efficientCoveringNumber_mono`,
  `efficientCoveringNumber_radius_eq_card`.
- Section 2.2.1 (`m.tex:352`): `IsKOneFreeEfficientlyDominatable`, `IsOneFree`.
- Section 2.2.2 (`m.tex:444, 465`): `IsPerfectRCode`.

## Formalization notes

- `Observation 1.1`: The source states $\gamma_{eb1}(G) \le \gamma_{eb2}(G) \le \dots \le
  \gamma_{ebk}(G)$ for $k = \mathrm{mcr}(G)$; for $j < \mathrm{mcr}(G)$ no $j$-ELDB exists
  (`not_isKEfficientlyDominatable_of_lt_mcr`), and for $\mathrm{mcr}(G) \le k_1 \le k_2$ the
  feasible set enlarges so $\gamma_{eb k_2}(G) \le \gamma_{eb k_1}(G)$ (`gammaEB_anti`), with a
  strict-inequality counterexample provided in `DegreeBounds.lean`.
-/

public section

namespace Papers.arxiv_2502_04087

open SimpleGraph

/-! ### 1. Broadcast Primitives -/

section BroadcastPrimitives

variable {V : Type*}

/-- The set $V_f^+(G) = \{v \in V \mid f(v) \ge 1\}$ of broadcasting vertices of `f : V → ℕ`. -/
def broadcastingVertices (f : V → ℕ) : Set V :=
  {v : V | 1 ≤ f v}

lemma broadcastingVertices_def (f : V → ℕ) :
    broadcastingVertices f = {v : V | 1 ≤ f v} := by rfl

@[simp, grind =]
lemma mem_broadcastingVertices {f : V → ℕ} {v : V} :
    v ∈ broadcastingVertices f ↔ 1 ≤ f v := Iff.rfl

/-- The set $V_f^0(G) = \{v \in V \mid f(v) = 0\}$ of non-broadcasting vertices of `f : V → ℕ`. -/
def silentVertices (f : V → ℕ) : Set V :=
  {v : V | f v = 0}

lemma silentVertices_def (f : V → ℕ) :
    silentVertices f = {v : V | f v = 0} := by rfl

@[simp, grind =]
lemma mem_silentVertices {f : V → ℕ} {v : V} :
    v ∈ silentVertices f ↔ f v = 0 := Iff.rfl

/-- Vertex `v` **$f$-dominates** vertex `u` in `G` if `1 ≤ f v` and `G.edist u v ≤ f v`. -/
def DominatesVertex (G : SimpleGraph V) (f : V → ℕ) (v u : V) : Prop :=
  1 ≤ f v ∧ G.edist u v ≤ f v

lemma dominatesVertex_def (G : SimpleGraph V) (f : V → ℕ) (v u : V) :
    DominatesVertex G f v u = (1 ≤ f v ∧ G.edist u v ≤ f v) := by rfl

@[simp, grind =]
lemma dominatesVertex_iff {G : SimpleGraph V} {f : V → ℕ} {v u : V} :
    DominatesVertex G f v u ↔ 1 ≤ f v ∧ G.edist u v ≤ f v := Iff.rfl

/-- Every broadcasting vertex $f$-dominates itself. -/
lemma dominatesVertex_self {G : SimpleGraph V} {f : V → ℕ} {v : V} (hv : 1 ≤ f v) :
    DominatesVertex G f v v :=
  ⟨hv, by simp⟩

/-- The hearer-origin set $H_f(u) = \{v \in V_f^+ \mid d(u, v) \le f(v)\}$ of broadcasting
vertices that $f$-dominate `u`. -/
def hearerSet (G : SimpleGraph V) (f : V → ℕ) (u : V) : Set V :=
  {v : V | DominatesVertex G f v u}

lemma hearerSet_def (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    hearerSet G f u = {v : V | DominatesVertex G f v u} := by rfl

@[simp, grind =]
lemma mem_hearerSet {G : SimpleGraph V} {f : V → ℕ} {u v : V} :
    v ∈ hearerSet G f u ↔ DominatesVertex G f v u := Iff.rfl

/-- Vertex `u` is **$f$-overdominated** if some broadcasting vertex `v` satisfies
`G.edist u v < f v`. -/
def IsOverdominated (G : SimpleGraph V) (f : V → ℕ) (u : V) : Prop :=
  ∃ v : V, 1 ≤ f v ∧ G.edist u v < f v

lemma isOverdominated_def (G : SimpleGraph V) (f : V → ℕ) (u : V) :
    IsOverdominated G f u = (∃ v : V, 1 ≤ f v ∧ G.edist u v < f v) := by rfl

@[simp, grind =]
lemma isOverdominated_iff {G : SimpleGraph V} {f : V → ℕ} {u : V} :
    IsOverdominated G f u ↔ ∃ v : V, 1 ≤ f v ∧ G.edist u v < f v := Iff.rfl

/-- The closed $f$-neighborhood $N_f[v] = \{u \in V \mid d(u, v) \le f(v)\}$ of `v`. -/
def closedBroadcastNeighborhood (G : SimpleGraph V) (f : V → ℕ) (v : V) : Set V :=
  G.metricBall v (f v)

lemma closedBroadcastNeighborhood_def (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    closedBroadcastNeighborhood G f v = G.metricBall v (f v) := by rfl

@[simp, grind =]
lemma mem_closedBroadcastNeighborhood {G : SimpleGraph V} {f : V → ℕ} {v u : V} :
    u ∈ closedBroadcastNeighborhood G f v ↔ G.edist v u ≤ f v := Iff.rfl

lemma mem_closedBroadcastNeighborhood_iff_dominates {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (hv : 1 ≤ f v) :
    u ∈ closedBroadcastNeighborhood G f v ↔ DominatesVertex G f v u := by
  simp [hv, edist_comm]

/-- Total broadcast cost $\omega(f) = \sum_{v \in V} f(v)$ on a finite vertex type. -/
def broadcastCost [Fintype V] (f : V → ℕ) : ℕ :=
  ∑ v : V, f v

lemma broadcastCost_def [Fintype V] (f : V → ℕ) :
    broadcastCost f = ∑ v : V, f v := by rfl

lemma broadcastCost_eq_sum_broadcastingVertices [Fintype V] (f : V → ℕ) :
    broadcastCost f =
      ∑ v ∈ Finset.univ.filter (fun v ↦ decide (1 ≤ f v)), f v := by
  classical
  rw [broadcastCost_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ decide (1 ≤ f v))]
  have hzero : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ decide (1 ≤ f v)), f v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hlt : f v < 1 := Nat.not_le.mp (of_decide_eq_false (by
      simpa using (Finset.mem_filter.mp hv).2))
    omega
  omega

end BroadcastPrimitives

/-! ### 2. Two-Packings, $k$-ELDB, $\mathrm{mcr}$, $\gamma_{ebk}$, $F_k$, and Perfect $r$-Codes -/

section EfficientBroadcastDefs

variable {V W : Type*}

/-- The influence $I(S) = |\bigcup_{v \in S} N[v]|$ of a vertex subset `S`. -/
noncomputable def twoPackingInfluence (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.setClosedNeighborSet S)

lemma twoPackingInfluence_def (G : SimpleGraph V) (S : Set V) :
    twoPackingInfluence G S = Nat.card (G.setClosedNeighborSet S) := by rfl

/-- The **efficient domination number** $F(G)$ of a simple graph `G`: the maximum
influence $I(S)$ over all $2$-packings `S` of `G`. -/
noncomputable def efficientDominationNumber (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ S : Set V, G.IsTwoPacking S ∧ twoPackingInfluence G S = m}

lemma efficientDominationNumber_def (G : SimpleGraph V) :
    efficientDominationNumber G =
      sSup {m : ℕ | ∃ S : Set V, G.IsTwoPacking S ∧ twoPackingInfluence G S = m} := by rfl

/-- `f : V → ℕ` is a **$k$-limited dominating broadcast** on `G` if `f v ≤ k` for all `v` and
every `u : V` is $f$-dominated by at least one broadcasting vertex. -/
def IsKLimitedDominatingBroadcast (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ v : V, f v ≤ k) ∧ ∀ u : V, ∃ v : V, DominatesVertex G f v u

lemma isKLimitedDominatingBroadcast_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    IsKLimitedDominatingBroadcast G k f =
      ((∀ v : V, f v ≤ k) ∧ ∀ u : V, ∃ v : V, DominatesVertex G f v u) := by rfl

@[simp, grind =]
lemma isKLimitedDominatingBroadcast_iff {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    IsKLimitedDominatingBroadcast G k f ↔
      (∀ v : V, f v ≤ k) ∧ ∀ u : V, ∃ v : V, DominatesVertex G f v u := Iff.rfl

/-- `f : V → ℕ` is an **efficient $k$-limited dominating broadcast ($k$-ELDB)** on `G` if
`f v ≤ k` for all `v` and every `u : V` is $f$-dominated by a **unique** broadcasting vertex. -/
def IsEfficientKLimitedBroadcast (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ v : V, f v ≤ k) ∧ ∀ u : V, ∃! v : V, DominatesVertex G f v u

lemma isEfficientKLimitedBroadcast_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    IsEfficientKLimitedBroadcast G k f =
      ((∀ v : V, f v ≤ k) ∧ ∀ u : V, ∃! v : V, DominatesVertex G f v u) := by rfl

@[simp, grind =]
lemma isEfficientKLimitedBroadcast_iff {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    IsEfficientKLimitedBroadcast G k f ↔
      (∀ v : V, f v ≤ k) ∧ ∀ u : V, ∃! v : V, DominatesVertex G f v u := Iff.rfl

/-- Every $k$-ELDB is a $k$-limited dominating broadcast. -/
lemma IsEfficientKLimitedBroadcast.isKLimitedDominatingBroadcast
    {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} (hf : IsEfficientKLimitedBroadcast G k f) :
    IsKLimitedDominatingBroadcast G k f :=
  ⟨hf.1, fun u ↦ (hf.2 u).exists⟩

/-- Upward monotonicity of `IsEfficientKLimitedBroadcast` in the power limit `k`. -/
lemma IsEfficientKLimitedBroadcast.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} {f : V → ℕ}
    (hf : IsEfficientKLimitedBroadcast G k₁ f) (hk : k₁ ≤ k₂) :
    IsEfficientKLimitedBroadcast G k₂ f :=
  ⟨fun v ↦ (hf.1 v).trans hk, hf.2⟩

/-- Graph isomorphisms preserve and reflect $k$-ELDBs by precomposition. -/
theorem isEfficientKLimitedBroadcast_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (f : W → ℕ) :
    IsEfficientKLimitedBroadcast G k (fun v ↦ f (e v)) ↔ IsEfficientKLimitedBroadcast H k f := by
  simp only [isEfficientKLimitedBroadcast_iff, dominatesVertex_iff]
  refine ⟨fun ⟨hb, hu⟩ ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩,
    fun ⟨hb, hu⟩ ↦ ⟨fun v ↦ hb (e v), fun v ↦ ?_⟩⟩
  · simpa using hb (e.symm w)
  · obtain ⟨v, ⟨hfv, hd⟩, huniq⟩ := hu (e.symm w)
    refine ⟨e v, ⟨hfv, ?_⟩, fun w' ⟨hfw', hd'⟩ ↦ ?_⟩
    · rw [← e.edist_eq (e.symm w) v, e.apply_symm_apply] at hd
      exact hd
    · have hdw' : G.edist (e.symm w) (e.symm w') ≤ f (e (e.symm w')) := by
        rw [← e.edist_eq (e.symm w) (e.symm w'), e.apply_symm_apply, e.apply_symm_apply]
        simpa using hd'
      have hfw'' : 1 ≤ f (e (e.symm w')) := by simpa using hfw'
      have h1 := huniq (e.symm w') ⟨hfw'', hdw'⟩
      simpa using congrArg e h1
  · obtain ⟨w, ⟨hfw, hd⟩, huniq⟩ := hu (e v)
    refine ⟨e.symm w, ⟨by simpa using hfw, ?_⟩, fun v' ⟨hfv', hd'⟩ ↦ ?_⟩
    · rw [← e.edist_eq v (e.symm w), e.apply_symm_apply]
      simpa using hd
    · have hd'' : H.edist (e v) (e v') ≤ f (e v') := by rwa [e.edist_eq]
      simpa using congrArg e.symm (huniq (e v') ⟨hfv', hd''⟩)

/-- A simple graph `G` is **$k$-efficiently dominatable** if it admits a $k$-ELDB. -/
def IsKEfficientlyDominatable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f

lemma isKEfficientlyDominatable_def (G : SimpleGraph V) (k : ℕ) :
    IsKEfficientlyDominatable G k = ∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f := by rfl

@[simp, grind =]
lemma isKEfficientlyDominatable_iff {G : SimpleGraph V} {k : ℕ} :
    IsKEfficientlyDominatable G k ↔ ∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f := Iff.rfl

lemma IsKEfficientlyDominatable.mono {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : IsKEfficientlyDominatable G k₁) (hk : k₁ ≤ k₂) :
    IsKEfficientlyDominatable G k₂ :=
  let ⟨f, hf⟩ := h; ⟨f, hf.mono hk⟩

theorem isKEfficientlyDominatable_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    IsKEfficientlyDominatable G k ↔ IsKEfficientlyDominatable H k := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨fun w ↦ f (e.symm w), ?_⟩, fun ⟨f, hf⟩ ↦ ⟨fun v ↦ f (e v), ?_⟩⟩
  · exact (isEfficientKLimitedBroadcast_comp_iff e k (fun w ↦ f (e.symm w))).mp (by simpa using hf)
  · exact (isEfficientKLimitedBroadcast_comp_iff e k f).mpr hf

/-- The **minimum covering radius** $\mathrm{mcr}(G)$ of `G`: the least `k : ℕ` for which `G` is
$k$-efficiently dominatable (`0` if none exists). -/
noncomputable def mcr (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKEfficientlyDominatable G k}

lemma mcr_def (G : SimpleGraph V) :
    mcr G = sInf {k : ℕ | IsKEfficientlyDominatable G k} := by rfl

lemma mcr_le_of_isKEfficientlyDominatable {G : SimpleGraph V} {k : ℕ}
    (hk : IsKEfficientlyDominatable G k) : mcr G ≤ k :=
  Nat.sInf_le hk

lemma isKEfficientlyDominatable_mcr {G : SimpleGraph V}
    (hex : ∃ k : ℕ, IsKEfficientlyDominatable G k) :
    IsKEfficientlyDominatable G (mcr G) := by
  obtain ⟨k₀, hk₀⟩ := hex
  exact Nat.sInf_mem (s := {k : ℕ | IsKEfficientlyDominatable G k}) ⟨k₀, hk₀⟩

/-- For any `j < mcr G`, `G` admits no `j`-ELDB. -/
theorem not_isKEfficientlyDominatable_of_lt_mcr {G : SimpleGraph V} {j : ℕ}
    (hj : j < mcr G) : ¬ IsKEfficientlyDominatable G j :=
  fun h ↦ absurd (mcr_le_of_isKEfficientlyDominatable h) (not_le.mpr hj)

theorem mcr_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    mcr G = mcr H := by
  simp only [mcr_def, isKEfficientlyDominatable_iso_iff e]

/-- The **$k$-efficient broadcast domination number** $\gamma_{ebk}(G)$ of a finite graph `G`:
the minimum total broadcast cost among all $k$-ELDBs on `G` (`0` if none exists). -/
noncomputable def gammaEB [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f ∧ broadcastCost f = c}

lemma gammaEB_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    gammaEB G k =
      sInf {c : ℕ | ∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f ∧ broadcastCost f = c} := by
  rfl

lemma gammaEB_le_broadcastCost [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsEfficientKLimitedBroadcast G k f) :
    gammaEB G k ≤ broadcastCost f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

lemma exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : IsKEfficientlyDominatable G k) :
    ∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f ∧ broadcastCost f = gammaEB G k := by
  obtain ⟨f₀, hf₀⟩ := hk
  exact Nat.sInf_mem
    (s := {c : ℕ | ∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f ∧ broadcastCost f = c})
    ⟨broadcastCost f₀, f₀, hf₀, rfl⟩

theorem gammaEB_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : gammaEB G k = gammaEB H k := by
  have heq :
      {c : ℕ | ∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f ∧ broadcastCost f = c} =
      {c : ℕ | ∃ g : W → ℕ, IsEfficientKLimitedBroadcast H k g ∧ broadcastCost g = c} := by
    ext c
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun w ↦ f (e.symm w),
        (isEfficientKLimitedBroadcast_comp_iff e k (fun w ↦ f (e.symm w))).mp (by simpa using hf),
        ?_⟩
      simpa [broadcastCost_def] using
        Fintype.sum_equiv e.symm.toEquiv (fun w ↦ f (e.symm w)) f fun _ ↦ rfl
    · rintro ⟨g, hg, rfl⟩
      refine ⟨fun v ↦ g (e v), (isEfficientKLimitedBroadcast_comp_iff e k g).mpr hg, ?_⟩
      exact Fintype.sum_equiv e.toEquiv (fun v ↦ g (e v)) g fun _ ↦ rfl
  simp only [gammaEB_def, heq]

/-- **Repaired Observation 1.1**: for $k_1 \le k_2$ with $k_1$-ELDBs existing (in particular
$\mathrm{mcr}(G) \le k_1 \le k_2$), $\gamma_{eb k_2}(G) \le \gamma_{eb k_1}(G)$ because every
$k_1$-ELDB is also a $k_2$-ELDB. -/
theorem gammaEB_anti [Fintype V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk₁ : IsKEfficientlyDominatable G k₁) (hle : k₁ ≤ k₂) :
    gammaEB G k₂ ≤ gammaEB G k₁ := by
  obtain ⟨f, hf, hcost⟩ := exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB hk₁
  rw [← hcost]
  exact gammaEB_le_broadcastCost (hf.mono hle)

/-- `f : V → ℕ` is an **efficient $k$-limited broadcast ($k$-ELB)** (not necessarily dominating)
if `f v ≤ k` for all `v` and every vertex hears from at most one broadcasting vertex. -/
def IsEfficientKLimited (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ v : V, f v ≤ k) ∧ ∀ u v₁ v₂ : V,
    DominatesVertex G f v₁ u → DominatesVertex G f v₂ u → v₁ = v₂

lemma isEfficientKLimited_def (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    IsEfficientKLimited G k f =
      ((∀ v : V, f v ≤ k) ∧ ∀ u v₁ v₂ : V,
        DominatesVertex G f v₁ u → DominatesVertex G f v₂ u → v₁ = v₂) := by rfl

@[simp, grind =]
lemma isEfficientKLimited_iff {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    IsEfficientKLimited G k f ↔
      (∀ v : V, f v ≤ k) ∧ ∀ u v₁ v₂ : V,
        DominatesVertex G f v₁ u → DominatesVertex G f v₂ u → v₁ = v₂ := Iff.rfl

lemma IsEfficientKLimited.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} {f : V → ℕ}
    (hf : IsEfficientKLimited G k₁ f) (hk : k₁ ≤ k₂) :
    IsEfficientKLimited G k₂ f :=
  ⟨fun v ↦ (hf.1 v).trans hk, hf.2⟩

lemma IsEfficientKLimitedBroadcast.isEfficientKLimited {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsEfficientKLimitedBroadcast G k f) :
    IsEfficientKLimited G k f :=
  ⟨hf.1, fun u _ _ h1 h2 ↦ (hf.2 u).unique h1 h2⟩

/-- The set of vertices dominated by at least one broadcasting vertex of `f`. -/
def dominatedVertexSet (G : SimpleGraph V) (f : V → ℕ) : Set V :=
  ⋃ v ∈ broadcastingVertices f, closedBroadcastNeighborhood G f v

lemma dominatedVertexSet_def (G : SimpleGraph V) (f : V → ℕ) :
    dominatedVertexSet G f = ⋃ v ∈ broadcastingVertices f, closedBroadcastNeighborhood G f v := by
  rfl

@[simp, grind =]
lemma mem_dominatedVertexSet {G : SimpleGraph V} {f : V → ℕ} {u : V} :
    u ∈ dominatedVertexSet G f ↔ ∃ v : V, DominatesVertex G f v u := by
  simp only [dominatedVertexSet, Set.mem_iUnion, mem_broadcastingVertices,
    mem_closedBroadcastNeighborhood, exists_prop, dominatesVertex_iff, edist_comm]

/-- The **$k$-efficient covering number** $F_k(G)$ of a simple graph `G`. -/
noncomputable def efficientCoveringNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ f : V → ℕ, IsEfficientKLimited G k f ∧
    Nat.card (dominatedVertexSet G f) = m}

lemma efficientCoveringNumber_def (G : SimpleGraph V) (k : ℕ) :
    efficientCoveringNumber G k = sSup {m : ℕ | ∃ f : V → ℕ, IsEfficientKLimited G k f ∧
      Nat.card (dominatedVertexSet G f) = m} := by rfl

private lemma natCard_set_le_card [Fintype V] (s : Set V) :
    Nat.card s ≤ Fintype.card V := by
  classical
  exact Nat.card_eq_fintype_card.trans_le
    (Fintype.card_le_of_injective Subtype.val Subtype.coe_injective)

/-- **Observation 1.2 (monotonicity)**: $F_{k_1}(G) \le F_{k_2}(G)$ whenever $k_1 \le k_2$. -/
theorem efficientCoveringNumber_mono [Finite V] (G : SimpleGraph V) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    efficientCoveringNumber G k₁ ≤ efficientCoveringNumber G k₂ := by
  let _ : Fintype V := Fintype.ofFinite V
  simp only [efficientCoveringNumber_def]
  refine csSup_le_csSup ⟨Fintype.card V, ?_⟩ ⟨0, 0, ⟨fun _ ↦ Nat.zero_le _,
    fun _ _ _ h1 _ ↦ by simp at h1⟩, ?_⟩ ?_
  · rintro _ ⟨f, _, rfl⟩
    exact natCard_set_le_card _
  · have hempty : dominatedVertexSet G 0 = ∅ := by ext u; simp [dominatedVertexSet]
    rw [hempty, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
  · rintro m ⟨f, hf, rfl⟩
    exact ⟨f, hf.mono hle, rfl⟩

/-- `F_k(G) ≤ |V(G)|` for every `k : ℕ`. -/
theorem efficientCoveringNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    efficientCoveringNumber G k ≤ Fintype.card V := by
  simp only [efficientCoveringNumber_def]
  refine csSup_le ⟨0, 0, ⟨fun _ ↦ Nat.zero_le _, fun _ _ _ h1 _ ↦ by simp at h1⟩, ?_⟩ ?_
  · have hempty : dominatedVertexSet G 0 = ∅ := by ext u; simp [dominatedVertexSet]
    rw [hempty, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
  · rintro _ ⟨f, _, rfl⟩
    exact natCard_set_le_card _

/-- Equivalence between $F(G)$ (`efficientDominationNumber G`) and $F_1(G)$
(`efficientCoveringNumber G 1`). -/
theorem efficientDominationNumber_eq_efficientCoveringNumber_one (G : SimpleGraph V) :
    efficientDominationNumber G = efficientCoveringNumber G 1 := by
  classical
  rw [efficientDominationNumber_def, efficientCoveringNumber_def]
  congr 1
  ext m
  constructor
  · rintro ⟨S, hS, rfl⟩
    let f : V → ℕ := fun v ↦ if v ∈ S then 1 else 0
    refine ⟨f, ⟨fun v ↦ by dsimp [f]; split_ifs <;> omega, ?_⟩, ?_⟩
    · rintro u v₁ v₂ ⟨hv₁, hd₁⟩ ⟨hv₂, hd₂⟩
      have h1 : v₁ ∈ S := by dsimp [f] at hv₁; split_ifs at hv₁ with hs <;> [exact hs; omega]
      have h2 : v₂ ∈ S := by dsimp [f] at hv₂; split_ifs at hv₂ with hs <;> [exact hs; omega]
      have hf1 : f v₁ = 1 := by simp [f, h1]
      have hf2 : f v₂ = 1 := by simp [f, h2]
      rw [hf1, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hd₁
      rw [hf2, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hd₂
      by_contra hne
      have hdisj := (G.isTwoPacking_iff S).mp hS h1 h2 hne
      exact Set.disjoint_left.mp hdisj
        ((G.mem_closedNeighborSet v₁ u).mpr (hd₁.elim (fun h ↦ Or.inr h.symm) Or.inl))
        ((G.mem_closedNeighborSet v₂ u).mpr (hd₂.elim (fun h ↦ Or.inr h.symm) Or.inl))
    · rw [twoPackingInfluence_def, G.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
      refine congrArg (fun S : Set V ↦ Nat.card S) ?_
      ext u
      simp only [mem_dominatedVertexSet, dominatesVertex_iff, Set.mem_iUnion,
        mem_closedNeighborSet, exists_prop]
      constructor
      · rintro ⟨v, hv, hduv⟩
        have hvs : v ∈ S := by dsimp [f] at hv; split_ifs at hv with hs <;> [exact hs; omega]
        have hfv : f v = 1 := by simp [f, hvs]
        rw [hfv, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hduv
        exact ⟨v, hvs, hduv.elim (fun h ↦ Or.inr h.symm) Or.inl⟩
      · rintro ⟨v, hvs, huv⟩
        refine ⟨v, by simp [f, hvs], ?_⟩
        have hfv : f v = 1 := by simp [f, hvs]
        rw [hfv, Nat.cast_one, edist_le_one_iff_adj_or_eq]
        exact huv.elim Or.inr (fun h ↦ Or.inl h.symm)
  · rintro ⟨f, ⟨hb, hu⟩, rfl⟩
    let S : Set V := {v : V | f v = 1}
    refine ⟨S, ?_, ?_⟩
    · rw [G.isTwoPacking_iff]
      intro v₁ hv₁ v₂ hv₂ hne
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (hu x v₁ v₂ ?_ ?_)
      · have h1 : f v₁ = 1 := hv₁
        refine ⟨by omega, ?_⟩
        rw [h1, Nat.cast_one, edist_le_one_iff_adj_or_eq]
        exact ((G.mem_closedNeighborSet v₁ x).mp hx₁).elim Or.inr (fun h ↦ Or.inl h.symm)
      · have h2 : f v₂ = 1 := hv₂
        refine ⟨by omega, ?_⟩
        rw [h2, Nat.cast_one, edist_le_one_iff_adj_or_eq]
        exact ((G.mem_closedNeighborSet v₂ x).mp hx₂).elim Or.inr (fun h ↦ Or.inl h.symm)
    · rw [twoPackingInfluence_def, G.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
      refine congrArg (fun S : Set V ↦ Nat.card S) ?_
      ext u
      simp only [Set.mem_iUnion, mem_closedNeighborSet, exists_prop,
        mem_dominatedVertexSet, dominatesVertex_iff]
      constructor
      · rintro ⟨v, hv, huv⟩
        have hv1 : f v = 1 := hv
        refine ⟨v, by omega, ?_⟩
        rw [hv1, Nat.cast_one, edist_le_one_iff_adj_or_eq]
        exact huv.elim Or.inr (fun h ↦ Or.inl h.symm)
      · rintro ⟨v, hfv, hduv⟩
        have hv1 : f v = 1 := Nat.le_antisymm (hb v) hfv
        refine ⟨v, hv1, ?_⟩
        rw [hv1, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hduv
        exact hduv.elim (fun h ↦ Or.inr h.symm) Or.inl

/-- A graph `G` is **$[k]-\{1\}$-efficiently dominatable** if it admits a $k$-ELDB `f` with
`f v ≠ 1` for every `v : V`. -/
def IsKOneFreeEfficientlyDominatable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f ∧ ∀ v : V, f v ≠ 1

lemma isKOneFreeEfficientlyDominatable_def (G : SimpleGraph V) (k : ℕ) :
    IsKOneFreeEfficientlyDominatable G k =
      (∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f ∧ ∀ v : V, f v ≠ 1) := by rfl

@[simp, grind =]
lemma isKOneFreeEfficientlyDominatable_iff {G : SimpleGraph V} {k : ℕ} :
    IsKOneFreeEfficientlyDominatable G k ↔
      ∃ f : V → ℕ, IsEfficientKLimitedBroadcast G k f ∧ ∀ v : V, f v ≠ 1 := Iff.rfl

/-- A graph `G` is **$1$-free** if it is $[k]-\{1\}$-efficiently dominatable for some `k : ℕ`. -/
def IsOneFree (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, IsKOneFreeEfficientlyDominatable G k

lemma isOneFree_def (G : SimpleGraph V) :
    IsOneFree G = (∃ k : ℕ, IsKOneFreeEfficientlyDominatable G k) := by rfl

@[simp, grind =]
lemma isOneFree_iff {G : SimpleGraph V} :
    IsOneFree G ↔ ∃ k : ℕ, IsKOneFreeEfficientlyDominatable G k := Iff.rfl

/-- A subset `S ⊆ V` is a **perfect $r$-code** of `G` if every vertex `u : V` lies in
`G.metricBall c r` for a unique codeword `c ∈ S`. -/
def IsPerfectRCode (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop :=
  ∀ u : V, ∃! c : V, c ∈ S ∧ G.edist u c ≤ r

lemma isPerfectRCode_def (G : SimpleGraph V) (r : ℕ) (S : Set V) :
    IsPerfectRCode G r S = (∀ u : V, ∃! c : V, c ∈ S ∧ G.edist u c ≤ r) := by rfl

@[simp, grind =]
lemma isPerfectRCode_iff {G : SimpleGraph V} {r : ℕ} {S : Set V} :
    IsPerfectRCode G r S ↔ ∀ u : V, ∃! c : V, c ∈ S ∧ G.edist u c ≤ r := Iff.rfl

/-- A perfect `1`-code is precisely a perfect code (`SimpleGraph.IsPerfectCode`). -/
theorem isPerfectRCode_one_iff_isPerfectCode {G : SimpleGraph V} {S : Set V} :
    IsPerfectRCode G 1 S ↔ G.IsPerfectCode S := by
  rw [isPerfectRCode_iff, G.isPerfectCode_iff_existsUnique_closedNeighborSet]
  refine forall_congr' fun u ↦ existsUnique_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [Nat.cast_one, edist_le_one_iff_adj_or_eq, G.mem_closedNeighborSet]
  exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inr h'.symm) Or.inl,
    fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl h'.symm)⟩

/-- Any perfect `r`-code (`1 ≤ r`) induces an `r`-ELDB assigning weight `r` to `S` and `0` off
`S`. -/
theorem IsPerfectRCode.isEfficientKLimitedBroadcast {G : SimpleGraph V} {r : ℕ} {S : Set V}
    (hS : IsPerfectRCode G r S) (hr : 1 ≤ r) :
    let _ := Classical.propDecidable
    IsEfficientKLimitedBroadcast G r (fun v ↦ if v ∈ S then r else 0) := by
  classical
  refine ⟨fun v ↦ by dsimp only; split_ifs <;> omega, fun u ↦ ?_⟩
  obtain ⟨c, ⟨hcS, hdc⟩, huniq⟩ := hS u
  refine ⟨c, ⟨by simp [hcS, hr], by simp [hcS, hdc]⟩, fun c' ⟨hf', hd'⟩ ↦ ?_⟩
  have hc'S : c' ∈ S := by by_contra hnot; simp [hnot] at hf'
  have hdc' : G.edist u c' ≤ r := by simpa [hc'S] using hd'
  exact huniq c' ⟨hc'S, hdc'⟩

end EfficientBroadcastDefs

/-! ### 3. Connection to Perfect Codes and Basic Bounds on $\mathrm{mcr}(G)$ -/

section BasicProperties

variable {V : Type*}

/-- A `0-1` assignment `f : V → ℕ` is a $1$-ELDB if and only if its support `{v | f v = 1}` is a
perfect code (efficient dominating set) of `G`. -/
theorem isEfficientKLimitedBroadcast_one_iff_isPerfectCode (G : SimpleGraph V) (f : V → ℕ) :
    IsEfficientKLimitedBroadcast G 1 f ↔
      (∀ v : V, f v ≤ 1) ∧ G.IsPerfectCode {v : V | f v = 1} := by
  rw [isEfficientKLimitedBroadcast_iff, G.isPerfectCode_iff_existsUnique_closedNeighborSet]
  refine ⟨fun ⟨hb, hu⟩ ↦ ⟨hb, fun u ↦ ?_⟩, fun ⟨hb, hp⟩ ↦ ⟨hb, fun u ↦ ?_⟩⟩
  · obtain ⟨v, ⟨hfv, hd⟩, huniq⟩ := hu u
    have hfv1 : f v = 1 := Nat.le_antisymm (hb v) hfv
    refine ⟨v, ⟨hfv1, ?_⟩, fun v' ⟨hfv', hmem'⟩ ↦ huniq v' ⟨?_, ?_⟩⟩
    · rw [hfv1, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hd
      rw [G.mem_closedNeighborSet]
      exact hd.elim (fun h ↦ Or.inr h.symm) Or.inl
    · have : f v' = 1 := hfv'; omega
    · have hfv'1 : f v' = 1 := hfv'
      rw [hfv'1, Nat.cast_one, edist_le_one_iff_adj_or_eq]
      rw [G.mem_closedNeighborSet] at hmem'
      exact hmem'.elim Or.inr (fun h ↦ Or.inl h.symm)
  · obtain ⟨v, ⟨hfv1, hmem⟩, huniq⟩ := hp u
    have hv1 : f v = 1 := hfv1
    refine ⟨v, ⟨by omega, ?_⟩, fun v' ⟨hfv', hd'⟩ ↦ huniq v' ⟨Nat.le_antisymm (hb v') hfv', ?_⟩⟩
    · rw [hv1, Nat.cast_one, edist_le_one_iff_adj_or_eq]
      rw [G.mem_closedNeighborSet] at hmem
      exact hmem.elim Or.inr (fun h ↦ Or.inl h.symm)
    · have hfv'1 : f v' = 1 := Nat.le_antisymm (hb v') hfv'
      rw [hfv'1, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hd'
      rw [G.mem_closedNeighborSet]
      exact hd'.elim (fun h ↦ Or.inr h.symm) Or.inl

/-- `G` is $1$-efficiently dominatable if and only if `G` possesses an efficient dominating set
(perfect code). -/
theorem isKEfficientlyDominatable_one_iff_exists_isPerfectCode (G : SimpleGraph V) :
    IsKEfficientlyDominatable G 1 ↔ ∃ S : Set V, G.IsPerfectCode S := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨{v | f v = 1},
      ((isEfficientKLimitedBroadcast_one_iff_isPerfectCode G f).mp hf).2⟩,
    fun ⟨S, hS⟩ ↦ ⟨fun v ↦ if v ∈ S then 1 else 0, ?_⟩⟩
  rw [isEfficientKLimitedBroadcast_one_iff_isPerfectCode]
  refine ⟨fun v ↦ by split_ifs <;> omega, ?_⟩
  have hset : {v : V | (if v ∈ S then (1 : ℕ) else 0) = 1} = S := by
    ext v; simp
  rwa [hset]

/-- When `V` is nonempty, `G` admits no $0$-ELDB. -/
theorem not_isKEfficientlyDominatable_zero [Nonempty V] (G : SimpleGraph V) :
    ¬ IsKEfficientlyDominatable G 0 := by
  rintro ⟨f, hb, hu⟩
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v, ⟨hfv, _⟩, _⟩ := hu u
  have := hb v
  omega

/-- Whenever `V` is nonempty and `G` is $k$-efficiently dominatable for some `k`,
`1 ≤ mcr G`. -/
theorem one_le_mcr [Nonempty V] {G : SimpleGraph V}
    (hex : ∃ k : ℕ, IsKEfficientlyDominatable G k) : 1 ≤ mcr G := by
  by_contra hlt
  have h0 : mcr G = 0 := by omega
  have hdom0 := isKEfficientlyDominatable_mcr hex
  rw [h0] at hdom0
  exact not_isKEfficientlyDominatable_zero G hdom0

/-- A single central vertex `c` with eccentricity at most `r` yields an efficient
`max 1 r`-limited dominating broadcast dominating all of `G`. -/
theorem exists_isEfficientKLimitedBroadcast_of_eccent_le {G : SimpleGraph V}
    {c : V} {r : ℕ} (hecc : G.eccent c ≤ r) :
    let _ := Classical.propDecidable
    IsEfficientKLimitedBroadcast G (max 1 r) (fun v ↦ if v = c then max 1 r else 0) := by
  classical
  refine ⟨fun v ↦ by dsimp only; split_ifs <;> omega, fun u ↦ ?_⟩
  refine ⟨c, ⟨by simp, ?_⟩, fun v ⟨hfv, _⟩ ↦ ?_⟩
  · simp only [↓reduceIte]
    calc G.edist u c = G.edist c u := G.edist_comm
      _ ≤ G.eccent c := G.edist_le_eccent
      _ ≤ r := hecc
      _ ≤ ((max 1 r : ℕ) : ℕ∞) := Nat.cast_le.mpr (le_max_right 1 r)
  · by_contra hvc
    simp [hvc] at hfv

/-- Every connected finite nonempty graph `G` is `max 1 G.radius.toNat`-efficiently dominatable,
so `mcr G ≤ max 1 G.radius.toNat` (and `mcr G ≤ G.radius.toNat` when `Nontrivial V`). -/
theorem isKEfficientlyDominatable_radius [Nonempty V] [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    IsKEfficientlyDominatable G (max 1 G.radius.toNat) := by
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  have hfin : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr hconn
  have hecc : G.eccent c ≤ G.radius.toNat := by
    rw [hc, ENat.natCast_toNat hfin]
  exact ⟨_, exists_isEfficientKLimitedBroadcast_of_eccent_le hecc⟩

theorem mcr_le_radius [Nontrivial V] [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    mcr G ≤ G.radius.toNat := by
  have hrad_ne0 : G.radius ≠ 0 := G.radius_ne_zero_of_nontrivial
  have hfin : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr hconn
  have h1 : 1 ≤ G.radius.toNat := ENat.toNat_pos hrad_ne0 hfin
  calc mcr G ≤ max 1 G.radius.toNat :=
        mcr_le_of_isKEfficientlyDominatable (isKEfficientlyDominatable_radius hconn)
    _ = G.radius.toNat := max_eq_right h1

/-- `mcr G = 1` if and only if `G` admits an efficient dominating set (perfect code). -/
theorem mcr_eq_one_iff_exists_isPerfectCode [Nonempty V] {G : SimpleGraph V} :
    mcr G = 1 ↔ ∃ S : Set V, G.IsPerfectCode S := by
  rw [← isKEfficientlyDominatable_one_iff_exists_isPerfectCode]
  refine ⟨fun h ↦ ?_, fun h1 ↦ ?_⟩
  · have hex : ∃ k, IsKEfficientlyDominatable G k := by
      by_contra hnot
      push Not at hnot
      have hempty : {k : ℕ | IsKEfficientlyDominatable G k} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact hnot k
      rw [mcr_def, hempty, Nat.sInf_empty] at h
      omega
    have hm := isKEfficientlyDominatable_mcr hex
    rwa [h] at hm
  · exact le_antisymm (mcr_le_of_isKEfficientlyDominatable h1) (one_le_mcr ⟨1, h1⟩)

/-- **Observation 1.2 (top value)**: for a connected finite nonempty graph `G` with
`r = max 1 G.radius.toNat`, $F_r(G) = |V(G)|$. -/
theorem efficientCoveringNumber_radius_eq_card [Nonempty V] [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    efficientCoveringNumber G (max 1 G.radius.toNat) = Fintype.card V := by
  obtain ⟨f, hf⟩ := isKEfficientlyDominatable_radius hconn
  have hcov : dominatedVertexSet G f = Set.univ := by
    ext u
    simp only [mem_dominatedVertexSet, Set.mem_univ, iff_true]
    obtain ⟨v, hd, _⟩ := hf.2 u
    exact ⟨v, hd⟩
  refine le_antisymm (efficientCoveringNumber_le_card G _) ?_
  rw [efficientCoveringNumber_def]
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨f, hf.isEfficientKLimited, ?_⟩
  · rintro _ ⟨g, _, rfl⟩
    exact natCard_set_le_card _
  · rw [hcov, Nat.card_eq_fintype_card, Fintype.card_setUniv]

end BasicProperties

end Papers.arxiv_2502_04087
