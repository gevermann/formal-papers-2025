module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Dijkstra.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.Algebra.Tropical
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Core Definitions for Improved Additive Approximation Algorithms for APSP

Core graph, distance, $(\min,+)$-matrix product, rectangular matrix multiplication complexity,
and operational query/cost definitions for `arXiv:2511.04775` ("Improved Additive Approximation
Algorithms for APSP" by Ce Jin, Yael Kirkpatrick, Michał Stawarz, and Virginia Vassilevska
Williams).

## Main definitions

* `Papers.arxiv_2511_04775.weakDiam`: weak diameter $\mathrm{diam}_G(U)$ of a vertex subset
  (`main.tex:302`).
* `Papers.arxiv_2511_04775.walkMaxDeg`, `distDegRange`, `distAtLeastDeg`, `distMaxDegLe`:
  maximum vertex degree along a walk and degree-restricted shortest-walk distances $d_D(u,v)$
  (`main.tex:406, 625, 715`).
* `Papers.arxiv_2511_04775.IsAdditiveApprox`, `IsBoundedDegApprox`, `IsHittingSet`:
  $+C$-approximate APSP (`main.tex:307`), $d_D$-bounded $+C$-approximation, and degree-$d$
  hitting sets (`main.tex:328`).
* `Papers.arxiv_2511_04775.lowDegIncidentSubgraph`: subgraph $E_{\le M}$ of edges incident to
  at least one vertex of degree at most $M$.
* `Papers.arxiv_2511_04775.minPlusMulTop`, `minPlusMulInt`: $(\min,+)$-matrix products
  (`main.tex:336-338`), bridged to `MinTropical`.
* `Papers.arxiv_2511_04775.ComputesRectMatMul`, `rectMatMulSize`, `AdmissibleRectExponent`,
  `rectOmega`: rectangular matrix multiplication arithmetic circuit size $\mathrm{MM}(n_1,n_2,n_3)$
  and exponent $\omega(\gamma_1,\gamma_2,\gamma_3)$ (`main.tex:332`), extending
  `Cslib.Circuits.Arithmetic.MatrixMultiplication`.
* `Papers.arxiv_2511_04775.GraphOp`, `MatrixOp`, `graphOracle`, `graphWeight`, `matrixOracle`,
  `matrixWeight`: operational query/cost models built on `Cslib.FreeM` and
  `Cslib.Algorithms.Dijkstra.Instance`.
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Circuits Cslib.Algorithms.Dijkstra Finset

/-! ### Graph distances, weak diameter, and degree-restricted walks -/

section GraphDefs

variable {V : Type*}

/-- The weak diameter $\mathrm{diam}_G(U) = \max_{u,v \in U} d_G(u,v)$ of a vertex subset `U` in
an unweighted undirected graph `G` (`main.tex:302`). Returns `0` when `U` is empty. -/
@[expose] noncomputable def weakDiam (G : SimpleGraph V) (U : Finset V) : ℕ∞ :=
  ⨆ u ∈ U, ⨆ v ∈ U, G.edist u v

/-- A vertex subset `U` has weak diameter at most `r` iff all pairs in `U` are at distance at most
`r` in `G`. -/
theorem weakDiam_le_iff {G : SimpleGraph V} {U : Finset V} {r : ℕ∞} :
    weakDiam G U ≤ r ↔ ∀ u ∈ U, ∀ v ∈ U, G.edist u v ≤ r := by
  simp only [weakDiam, iSup_le_iff]

/-- Distance between two vertices in a subset is bounded by its weak diameter. -/
theorem edist_le_weakDiam {G : SimpleGraph V} {U : Finset V} {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) : G.edist u v ≤ weakDiam G U :=
  weakDiam_le_iff.mp le_rfl u hu v hv

/-- Weak diameter is monotone with respect to subset inclusion. -/
theorem weakDiam_mono {G : SimpleGraph V} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    weakDiam G U₁ ≤ weakDiam G U₂ :=
  weakDiam_le_iff.mpr fun _ hu _ hv => edist_le_weakDiam (h hu) (h hv)

/-- An additive $+C$-approximation to all-pairs shortest paths in `G` (`main.tex:307`):
`d_G(u,v) ≤ d̃(u,v) ≤ d_G(u,v) + C` for all pairs `(u, v)`. -/
@[expose] def IsAdditiveApprox (G : SimpleGraph V) (C : ℕ) (dtilde : V → V → ℕ∞) : Prop :=
  ∀ u v : V, G.edist u v ≤ dtilde u v ∧ dtilde u v ≤ G.edist u v + C

/-- Maximum degree along a list of vertices. -/
private def listMaxDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    List V → ℕ
  | [] => 0
  | x :: xs => max (G.degree x) (listMaxDeg G xs)

private theorem le_listMaxDeg_of_mem {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {l : List V} {x : V} (hx : x ∈ l) : G.degree x ≤ listMaxDeg G l := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [listMaxDeg, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

private theorem listMaxDeg_le_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {l : List V} {M : ℕ} : listMaxDeg G l ≤ M ↔ ∀ x ∈ l, G.degree x ≤ M := by
  induction l with
  | nil => simp [listMaxDeg]
  | cons y ys ih =>
    simp only [listMaxDeg, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

private theorem exists_mem_listMaxDeg {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {l : List V} (hl : l ≠ []) : ∃ x ∈ l, G.degree x = listMaxDeg G l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons y ys ih =>
    cases ys with
    | nil => exact ⟨y, List.mem_cons_self, by simp [listMaxDeg]⟩
    | cons z zs =>
      obtain ⟨x, hx, hxe⟩ := ih (List.cons_ne_nil z zs)
      have heq : listMaxDeg G (y :: z :: zs) = max (G.degree y) (listMaxDeg G (z :: zs)) := rfl
      rw [heq]
      rcases le_total (G.degree y) (listMaxDeg G (z :: zs)) with h | h
      · exact ⟨x, List.mem_cons_of_mem y hx, by rw [max_eq_right h, hxe]⟩
      · exact ⟨y, List.mem_cons_self, by rw [max_eq_left h]⟩

private theorem listMaxDeg_reverse {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (l : List V) : listMaxDeg G l.reverse = listMaxDeg G l := by
  apply le_antisymm
  · rw [listMaxDeg_le_iff]
    intro x hx
    exact le_listMaxDeg_of_mem (List.mem_reverse.mp hx)
  · rw [listMaxDeg_le_iff]
    intro x hx
    exact le_listMaxDeg_of_mem (List.mem_reverse.mpr hx)

/-- Maximum vertex degree along a walk `p` in `G` (including both endpoints, `main.tex:301`). -/
def walkMaxDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) : ℕ :=
  listMaxDeg G p.support

/-- `walkMaxDeg` of the empty walk at `u` is `G.degree u`. -/
@[simp] theorem walkMaxDeg_nil (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u : V) :
    walkMaxDeg G (SimpleGraph.Walk.nil (u := u)) = G.degree u := by
  simp [walkMaxDeg, listMaxDeg]

/-- `walkMaxDeg` of a cons walk `u → v ⇝ w`. -/
@[simp] theorem walkMaxDeg_cons (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkMaxDeg G (SimpleGraph.Walk.cons h p) = max (G.degree u) (walkMaxDeg G p) := by
  simp [walkMaxDeg, listMaxDeg]

/-- Every vertex in `p.support` has degree at most `walkMaxDeg G p`. -/
theorem degree_le_walkMaxDeg {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) {x : V} (hx : x ∈ p.support) :
    G.degree x ≤ walkMaxDeg G p :=
  le_listMaxDeg_of_mem hx

/-- `walkMaxDeg G p ≤ M` iff every vertex on `p` has degree at most `M`. -/
theorem walkMaxDeg_le_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) {M : ℕ} :
    walkMaxDeg G p ≤ M ↔ ∀ x ∈ p.support, G.degree x ≤ M :=
  listMaxDeg_le_iff

/-- Some vertex on `p` achieves `walkMaxDeg G p`. -/
theorem exists_mem_walkMaxDeg {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) :
    ∃ x ∈ p.support, G.degree x = walkMaxDeg G p :=
  exists_mem_listMaxDeg p.support_ne_nil

/-- `D ≤ walkMaxDeg G p` iff some vertex on `p` has degree at least `D`. -/
theorem le_walkMaxDeg_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) {D : ℕ} :
    D ≤ walkMaxDeg G p ↔ ∃ x ∈ p.support, D ≤ G.degree x := by
  constructor
  · intro h
    obtain ⟨x, hx, hxe⟩ := exists_mem_walkMaxDeg p
    exact ⟨x, hx, hxe ▸ h⟩
  · rintro ⟨x, hx, hdx⟩
    exact hdx.trans (degree_le_walkMaxDeg p hx)

/-- `walkMaxDeg` of a concatenated walk is the maximum of the two halves. -/
theorem walkMaxDeg_append {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkMaxDeg G (p.append q) = max (walkMaxDeg G p) (walkMaxDeg G q) := by
  apply le_antisymm
  · rw [walkMaxDeg_le_iff]
    intro x hx
    rw [SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with hp | hq
    · exact (degree_le_walkMaxDeg p hp).trans (le_max_left _ _)
    · exact (degree_le_walkMaxDeg q hq).trans (le_max_right _ _)
  · rw [max_le_iff, walkMaxDeg_le_iff, walkMaxDeg_le_iff]
    constructor
    · intro x hx
      refine degree_le_walkMaxDeg (p.append q) ?_
      rw [SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl hx
    · intro x hx
      refine degree_le_walkMaxDeg (p.append q) ?_
      rw [SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr hx

/-- Reversing a walk preserves `walkMaxDeg`. -/
theorem walkMaxDeg_reverse {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) :
    walkMaxDeg G p.reverse = walkMaxDeg G p := by
  simp only [walkMaxDeg, SimpleGraph.Walk.support_reverse, listMaxDeg_reverse]

/-- Minimum length of a walk from `u` to `v` containing at least one vertex of degree at least
`D`. -/
@[expose] noncomputable def distAtLeastDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : ℕ) (u v : V) : ℕ∞ :=
  ⨅ (p : G.Walk u v) (_ : D ≤ walkMaxDeg G p), (p.length : ℕ∞)

/-- Minimum length of a (not necessarily simple) walk from `u` to `v` whose maximum vertex degree
lies in `[D, 2D]`, denoted $d_D(u,v)$ in `main.tex:406, 625, 715`. -/
@[expose] noncomputable def distDegRange (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : ℕ) (u v : V) : ℕ∞ :=
  ⨅ (p : G.Walk u v) (_ : D ≤ walkMaxDeg G p ∧ walkMaxDeg G p ≤ 2 * D), (p.length : ℕ∞)

/-- Minimum length of a walk from `u` to `v` using only vertices of degree at most `d`
(`main.tex:321`). -/
@[expose] noncomputable def distMaxDegLe (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (u v : V) : ℕ∞ :=
  ⨅ (p : G.Walk u v) (_ : walkMaxDeg G p ≤ d), (p.length : ℕ∞)

/-- Two degree bounds with identical vertex-degree predicates induce equal `distMaxDegLe`. -/
theorem distMaxDegLe_eq_of_deg_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {d₁ d₂ : ℕ} (hdeg : ∀ x : V, G.degree x ≤ d₁ ↔ G.degree x ≤ d₂) (u v : V) :
    distMaxDegLe G d₁ u v = distMaxDegLe G d₂ u v := by
  simp only [distMaxDegLe]
  refine iInf_congr fun p => ?_
  exact iInf_congr_Prop (by simp only [walkMaxDeg_le_iff, hdeg]) fun _ => rfl

/-- Distance estimates satisfying $d_G(u,v) \le \tilde{d}(u,v) \le d_D(u,v) + C$ for all pairs
(`main.tex:407, 626`). -/
@[expose] def IsBoundedDegApprox (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D C : ℕ) (dtilde : V → V → ℕ∞) : Prop :=
  ∀ u v : V, G.edist u v ≤ dtilde u v ∧ dtilde u v ≤ distDegRange G D u v + C

/-- A vertex subset `S` is a degree-`d` hitting set if every vertex of degree at least `d` has a
neighbor in `S` (`main.tex:328`). -/
@[expose] def IsHittingSet (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (S : Finset V) : Prop :=
  ∀ u : V, d ≤ G.degree u → ∃ s ∈ S, G.Adj u s

section WalkDistLemmas

variable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- `G.edist` is at most `distAtLeastDeg`. -/
theorem edist_le_distAtLeastDeg (D : ℕ) (u v : V) :
    G.edist u v ≤ distAtLeastDeg G D u v :=
  le_iInf fun p => le_iInf fun _ => G.edist_le p

/-- `distAtLeastDeg` is at most `distDegRange`. -/
theorem distAtLeastDeg_le_distDegRange (D : ℕ) (u v : V) :
    distAtLeastDeg G D u v ≤ distDegRange G D u v :=
  le_iInf fun p => le_iInf fun hp => iInf₂_le p hp.1

/-- `G.edist` is at most `distDegRange`. -/
theorem edist_le_distDegRange (D : ℕ) (u v : V) :
    G.edist u v ≤ distDegRange G D u v :=
  (edist_le_distAtLeastDeg D u v).trans (distAtLeastDeg_le_distDegRange D u v)

/-- `G.edist` is at most `distMaxDegLe`. -/
theorem edist_le_distMaxDegLe (d : ℕ) (u v : V) :
    G.edist u v ≤ distMaxDegLe G d u v :=
  le_iInf fun p => le_iInf fun _ => G.edist_le p

/-- When the graph has maximum degree at most `2 * D`, `distAtLeastDeg` and `distDegRange`
coincide. -/
theorem distAtLeastDeg_eq_distDegRange_of_maxDeg_le {D : ℕ}
    (hmax : ∀ x : V, G.degree x ≤ 2 * D) (u v : V) :
    distAtLeastDeg G D u v = distDegRange G D u v := by
  refine le_antisymm (distAtLeastDeg_le_distDegRange D u v) ?_
  exact le_iInf fun p => le_iInf fun hp =>
    iInf₂_le p ⟨hp, (walkMaxDeg_le_iff p).mpr fun x _ => hmax x⟩

/-- Upper bound on `distAtLeastDeg` from a witnessing walk. -/
theorem distAtLeastDeg_le_of_walk {D : ℕ} {u v : V} (p : G.Walk u v)
    (hp : D ≤ walkMaxDeg G p) : distAtLeastDeg G D u v ≤ p.length :=
  iInf₂_le p hp

/-- Upper bound on `distDegRange` from a witnessing walk. -/
theorem distDegRange_le_of_walk {D : ℕ} {u v : V} (p : G.Walk u v)
    (hlo : D ≤ walkMaxDeg G p) (hhi : walkMaxDeg G p ≤ 2 * D) :
    distDegRange G D u v ≤ p.length :=
  iInf₂_le p ⟨hlo, hhi⟩

/-- Upper bound on `distMaxDegLe` from a witnessing walk. -/
theorem distMaxDegLe_le_of_walk {d : ℕ} {u v : V} (p : G.Walk u v)
    (hp : walkMaxDeg G p ≤ d) : distMaxDegLe G d u v ≤ p.length :=
  iInf₂_le p hp

/-- Symmetry of `distAtLeastDeg`. -/
theorem distAtLeastDeg_comm (D : ℕ) (u v : V) :
    distAtLeastDeg G D u v = distAtLeastDeg G D v u := by
  apply le_antisymm <;>
  · refine le_iInf fun p => le_iInf fun hp => ?_
    refine (distAtLeastDeg_le_of_walk p.reverse (by rwa [walkMaxDeg_reverse])).trans_eq ?_
    simp

/-- Symmetry of `distDegRange`. -/
theorem distDegRange_comm (D : ℕ) (u v : V) :
    distDegRange G D u v = distDegRange G D v u := by
  apply le_antisymm <;>
  · refine le_iInf fun p => le_iInf fun hp => ?_
    refine (distDegRange_le_of_walk p.reverse
      (by rw [walkMaxDeg_reverse]; exact hp.1)
      (by rw [walkMaxDeg_reverse]; exact hp.2)).trans_eq ?_
    simp

/-- If `distAtLeastDeg G D u v` is finite, it is attained by an actual walk. -/
theorem exists_walk_of_distAtLeastDeg_ne_top {D : ℕ} {u v : V}
    (h : distAtLeastDeg G D u v ≠ ⊤) :
    ∃ p : G.Walk u v, D ≤ walkMaxDeg G p ∧ distAtLeastDeg G D u v = p.length := by
  have hS :
      (Set.range fun q : { p : G.Walk u v // D ≤ walkMaxDeg G p } => q.1.length).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hnone : ∀ p : G.Walk u v, ¬ D ≤ walkMaxDeg G p := fun p hp =>
      Set.eq_empty_iff_forall_notMem.mp hempty p.length ⟨⟨p, hp⟩, rfl⟩
    have htop : distAtLeastDeg G D u v = ⊤ := by
      simp [distAtLeastDeg, hnone]
    exact h htop
  obtain ⟨⟨p, hp⟩, hmin⟩ := Nat.sInf_mem hS
  dsimp only at hmin
  refine ⟨p, hp, ?_⟩
  apply le_antisymm (distAtLeastDeg_le_of_walk p hp)
  refine le_iInf fun q => le_iInf fun hq => ?_
  have hle : p.length ≤ q.length := by
    rw [hmin]
    exact Nat.sInf_le ⟨⟨q, hq⟩, rfl⟩
  exact_mod_cast hle

/-- If `distDegRange G D u v` is finite, it is attained by an actual walk. -/
theorem exists_walk_of_distDegRange_ne_top {D : ℕ} {u v : V}
    (h : distDegRange G D u v ≠ ⊤) :
    ∃ p : G.Walk u v, D ≤ walkMaxDeg G p ∧ walkMaxDeg G p ≤ 2 * D ∧
      distDegRange G D u v = p.length := by
  have hS : (Set.range fun q : { p : G.Walk u v // D ≤ walkMaxDeg G p ∧ walkMaxDeg G p ≤ 2 * D } =>
      q.1.length).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hnone : ∀ p : G.Walk u v, ¬ (D ≤ walkMaxDeg G p ∧ walkMaxDeg G p ≤ 2 * D) :=
      fun p hp => Set.eq_empty_iff_forall_notMem.mp hempty p.length ⟨⟨p, hp⟩, rfl⟩
    have htop : distDegRange G D u v = ⊤ := by
      simp [distDegRange, hnone]
    exact h htop
  obtain ⟨⟨p, hp⟩, hmin⟩ := Nat.sInf_mem hS
  dsimp only at hmin
  refine ⟨p, hp.1, hp.2, ?_⟩
  apply le_antisymm (distDegRange_le_of_walk p hp.1 hp.2)
  refine le_iInf fun q => le_iInf fun hq => ?_
  have hle : p.length ≤ q.length := by
    rw [hmin]
    exact Nat.sInf_le ⟨⟨q, hq⟩, rfl⟩
  exact_mod_cast hle

end WalkDistLemmas

section LowDegSubgraph

variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- Subgraph $H = (V, E_{\le M})$ keeping all edges incident to at least one vertex of degree at
most `M` in `G`. -/
def lowDegIncidentSubgraph (M : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (G.degree u ≤ M ∨ G.degree v ≤ M)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance instDecidableRelLowDegIncidentSubgraph (M : ℕ) :
    DecidableRel (lowDegIncidentSubgraph G M).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ (G.degree u ≤ M ∨ G.degree v ≤ M)))

/-- `lowDegIncidentSubgraph G M` is a subgraph of `G`. -/
theorem lowDegIncidentSubgraph_le (M : ℕ) :
    lowDegIncidentSubgraph G M ≤ G :=
  fun _ _ h => h.1

/-- Distances in `G` are at most distances in `lowDegIncidentSubgraph G M`. -/
theorem edist_le_lowDegIncidentSubgraph_edist (M : ℕ) (u v : V) :
    G.edist u v ≤ (lowDegIncidentSubgraph G M).edist u v :=
  SimpleGraph.edist_anti (lowDegIncidentSubgraph_le G M)

/-- Every vertex of degree at most `M` retains its exact degree in `lowDegIncidentSubgraph G M`. -/
theorem lowDegIncidentSubgraph_degree_eq {M : ℕ} {u : V} (hu : G.degree u ≤ M) :
    (lowDegIncidentSubgraph G M).degree u = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hu⟩⟩

/-- The number of edges of `lowDegIncidentSubgraph G M` is at most `|V| * M`. -/
theorem lowDegIncidentSubgraph_edgeCard_le (M : ℕ) :
    (lowDegIncidentSubgraph G M).edgeFinset.card ≤ Fintype.card V * M := by
  classical
  set H := lowDegIncidentSubgraph G M
  set S : Finset (V × V) := Finset.univ.filter fun p => G.degree p.1 ≤ M ∧ G.Adj p.1 p.2
  have hcardS : S.card ≤ Fintype.card V * M := by
    have hpart : S.card = ∑ u : V, (S.filter fun p => p.1 = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun p ha hb =>
          hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    rw [hpart]
    calc ∑ u : V, (S.filter fun p => p.1 = u).card
        ≤ ∑ _u : V, M := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hu : G.degree u ≤ M
          · have hsub : (S.filter fun p => p.1 = u).card ≤ (G.neighborFinset u).card := by
              refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
              · intro p hp
                have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
                have hpS := Finset.mem_filter.mp hp'.1
                exact Finset.mem_coe.mpr ((G.mem_neighborFinset u p.2).mpr (hp'.2 ▸ hpS.2.2))
              · intro p hp q hq hpq
                have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
                have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
                exact Prod.ext (hp'.trans hq'.symm) hpq
            rw [SimpleGraph.card_neighborFinset_eq_degree] at hsub
            exact hsub.trans hu
          · have hempty : S.filter (fun p => p.1 = u) = ∅ := by
              ext p
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro h1 h2
              rw [h2] at h1
              exact hu h1.1
            simp [hempty]
      _ = Fintype.card V * M := by simp
  have hsurj : H.edgeFinset ⊆ S.image (fun p => s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have hadj : H.Adj u v := he
      rcases hadj.2 with hu | hv
      · exact Finset.mem_image.mpr ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hadj.1⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(v, u),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hadj.1.symm⟩, Sym2.eq_swap⟩
  exact (Finset.card_le_card hsurj).trans (Finset.card_image_le.trans hcardS)

/-- Lifting a walk whose vertices all have degree at most `M` into `lowDegIncidentSubgraph G M`. -/
def walkToLowDegIncident (M : ℕ) :
    ∀ {u v : V} (p : G.Walk u v), walkMaxDeg G p ≤ M → (lowDegIncidentSubgraph G M).Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons h q, hp =>
    have hdeg : G.degree _ ≤ M :=
      (walkMaxDeg_le_iff _).mp hp _ (SimpleGraph.Walk.start_mem_support _)
    have hq : walkMaxDeg G q ≤ M := by
      rw [walkMaxDeg_cons, max_le_iff] at hp
      exact hp.2
    .cons ⟨h, Or.inl hdeg⟩ (walkToLowDegIncident M q hq)

/-- Lifting a walk into `lowDegIncidentSubgraph` preserves length. -/
theorem walkToLowDegIncident_length (M : ℕ) :
    ∀ {u v : V} (p : G.Walk u v) (hp : walkMaxDeg G p ≤ M),
      (walkToLowDegIncident G M p hp).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    have hq : walkMaxDeg G q ≤ M := by
      rw [walkMaxDeg_cons, max_le_iff] at hp
      exact hp.2
    change (walkToLowDegIncident G M q hq).length + 1 = q.length + 1
    rw [walkToLowDegIncident_length M q hq]

/-- Lifting a walk into `lowDegIncidentSubgraph` preserves its vertex support. -/
theorem walkToLowDegIncident_support (M : ℕ) :
    ∀ {u v : V} (p : G.Walk u v) (hp : walkMaxDeg G p ≤ M),
      (walkToLowDegIncident G M p hp).support = p.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    have hq : walkMaxDeg G q ≤ M := by
      rw [walkMaxDeg_cons, max_le_iff] at hp
      exact hp.2
    change _ :: (walkToLowDegIncident G M q hq).support = _ :: q.support
    rw [walkToLowDegIncident_support M q hq]

/-- In `lowDegIncidentSubgraph G (2 * D)`, `distAtLeastDeg` is at most `distDegRange G D`. -/
theorem lowDegIncidentSubgraph_distAtLeastDeg_le_distDegRange (D : ℕ) (u v : V) :
    distAtLeastDeg (lowDegIncidentSubgraph G (2 * D)) D u v ≤ distDegRange G D u v := by
  refine le_iInf fun p => le_iInf fun ⟨hlo, hhi⟩ => ?_
  let q := walkToLowDegIncident G (2 * D) p hhi
  have hqlo : D ≤ walkMaxDeg (lowDegIncidentSubgraph G (2 * D)) q := by
    rw [le_walkMaxDeg_iff] at hlo ⊢
    obtain ⟨x, hx, hdx⟩ := hlo
    refine ⟨x, ?_, ?_⟩
    · rwa [walkToLowDegIncident_support]
    · rw [lowDegIncidentSubgraph_degree_eq G ((walkMaxDeg_le_iff p).mp hhi x hx)]
      exact hdx
  exact (distAtLeastDeg_le_of_walk q hqlo).trans_eq
    (by rw [walkToLowDegIncident_length])

/-- In `lowDegIncidentSubgraph G d`, `edist` is at most `distMaxDegLe G d`. -/
theorem lowDegIncidentSubgraph_edist_le_distMaxDegLe (d : ℕ) (u v : V) :
    (lowDegIncidentSubgraph G d).edist u v ≤ distMaxDegLe G d u v := by
  refine le_iInf fun p => le_iInf fun hp => ?_
  let q := walkToLowDegIncident G d p hp
  exact ((lowDegIncidentSubgraph G d).edist_le q).trans_eq (by rw [walkToLowDegIncident_length])

end LowDegSubgraph

end GraphDefs

/-! ### $(\min,+)$-matrix products (Definition 2.4, `main.tex:336-338`) -/

section MinPlusDefs

/-- The $(\min,+)$-matrix product $C = A \star B$ over `WithTop ℤ` (`main.tex:336-338`), where
$C[i,j] = \min_k (A[i,k] + B[k,j])$. -/
@[expose] def minPlusMulTop {m k n : Type*} [Fintype k]
    (A : Matrix m k (WithTop ℤ)) (B : Matrix k n (WithTop ℤ)) : Matrix m n (WithTop ℤ) :=
  Matrix.of fun i j => Finset.univ.inf fun r : k => A i r + B r j

/-- Entrywise characterization of `minPlusMulTop`. -/
theorem minPlusMulTop_apply {m k n : Type*} [Fintype k]
    (A : Matrix m k (WithTop ℤ)) (B : Matrix k n (WithTop ℤ)) (i : m) (j : n) :
    minPlusMulTop A B i j = Finset.univ.inf fun r : k => A i r + B r j := rfl

/-- Bridge between `minPlusMulTop` and matrix multiplication over `MinTropical (WithTop ℤ)`. -/
theorem minPlusMulTop_eq_tropical_mul {m k n : Type*} [Fintype k]
    (A : Matrix m k (WithTop ℤ)) (B : Matrix k n (WithTop ℤ)) (i : m) (j : n) :
    minPlusMulTop A B i j =
      MinTropical.untrop ((A.map MinTropical.trop * B.map MinTropical.trop) i j) := by
  simp only [minPlusMulTop, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  symm
  have hsum : ∀ s : Finset k,
      MinTropical.untrop (∑ r ∈ s, MinTropical.trop (A i r) * MinTropical.trop (B r j)) =
        s.inf fun r => A i r + B r j := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.inf_empty]
      rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.inf_insert]
      change min (A i a + B a j)
        (MinTropical.untrop (∑ r ∈ s, MinTropical.trop (A i r) * MinTropical.trop (B r j))) = _
      rw [ih]
  exact hsum Finset.univ

/-- Every intermediate index `r` gives an upper bound on `minPlusMulTop A B i j`. -/
theorem minPlusMulTop_le {m k n : Type*} [Fintype k]
    (A : Matrix m k (WithTop ℤ)) (B : Matrix k n (WithTop ℤ)) (i : m) (r : k) (j : n) :
    minPlusMulTop A B i j ≤ A i r + B r j :=
  Finset.inf_le (f := fun r => A i r + B r j) (Finset.mem_univ r)

/-- The $(\min,+)$-matrix product of integer matrices (`main.tex:336-338`, `377`, `517`). -/
@[expose] def minPlusMulInt {m k n : Type*} [Fintype k] [Nonempty k]
    (A : Matrix m k ℤ) (B : Matrix k n ℤ) : Matrix m n ℤ :=
  Matrix.of fun i j => Finset.univ.inf' Finset.univ_nonempty (fun r => A i r + B r j)

/-- Entrywise characterization of `minPlusMulInt`. -/
theorem minPlusMulInt_apply {m k n : Type*} [Fintype k] [Nonempty k]
    (A : Matrix m k ℤ) (B : Matrix k n ℤ) (i : m) (j : n) :
    minPlusMulInt A B i j = Finset.univ.inf' Finset.univ_nonempty (fun r => A i r + B r j) := rfl

/-- Every intermediate index `r` gives an upper bound on `minPlusMulInt A B i j`. -/
theorem minPlusMulInt_le {m k n : Type*} [Fintype k] [Nonempty k]
    (A : Matrix m k ℤ) (B : Matrix k n ℤ) (i : m) (r : k) (j : n) :
    minPlusMulInt A B i j ≤ A i r + B r j :=
  Finset.inf'_le (f := fun r => A i r + B r j) (Finset.mem_univ r)

/-- For every entry `(i, j)`, some witness `r` attains `minPlusMulInt A B i j`. -/
theorem exists_minPlusMulInt_eq {m k n : Type*} [Fintype k] [Nonempty k]
    (A : Matrix m k ℤ) (B : Matrix k n ℤ) (i : m) (j : n) :
    ∃ r : k, minPlusMulInt A B i j = A i r + B r j := by
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r => A i r + B r j)
  exact ⟨r, hr⟩

/-- `minPlusMulInt` agrees with `minPlusMulTop` after embedding `ℤ ↪ WithTop ℤ`. -/
theorem coe_minPlusMulInt {m k n : Type*} [Fintype k] [Nonempty k]
    (A : Matrix m k ℤ) (B : Matrix k n ℤ) (i : m) (j : n) :
    ((minPlusMulInt A B i j : ℤ) : WithTop ℤ) =
      minPlusMulTop (A.map WithTop.some) (B.map WithTop.some) i j := by
  apply le_antisymm
  · rw [minPlusMulTop, Matrix.of_apply, Finset.le_inf_iff]
    intro r _
    simp only [Matrix.map_apply]
    exact_mod_cast minPlusMulInt_le A B i r j
  · obtain ⟨r, hr⟩ := exists_minPlusMulInt_eq A B i j
    rw [hr]
    exact minPlusMulTop_le (A.map WithTop.some) (B.map WithTop.some) i r j

end MinPlusDefs

/-! ### Rectangular matrix multiplication complexity & exponent (`main.tex:332`) -/

section RectMatMulDefs

variable (K : Type*)

/-- Entry `t` of an `n₁ × n₂` matrix in row-major order. -/
@[expose] def rectEntry {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) K) (t : Fin (n₁ * n₂)) : K :=
  A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

/-- Entrywise formula for `rectEntry`. -/
theorem rectEntry_apply {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) K) (t : Fin (n₁ * n₂)) :
    rectEntry K A t = A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := rfl

/-- Input vector of a rectangular matrix multiplication circuit: row-major entries of `A` followed
by those of `B`. -/
@[expose] def rectMatrixInputs {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) K) (B : Matrix (Fin n₂) (Fin n₃) K) :
    Fin (n₁ * n₂ + n₂ * n₃) → K :=
  Fin.append (rectEntry K A) (rectEntry K B)

/-- Left/right append characterization of `rectMatrixInputs`. -/
theorem rectMatrixInputs_eq_append {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) K) (B : Matrix (Fin n₂) (Fin n₃) K) :
    rectMatrixInputs K A B = Fin.append (rectEntry K A) (rectEntry K B) := rfl

variable [CommSemiring K]

/-- Arithmetic circuit `C` computes rectangular `n₁ × n₂ × n₃` matrix multiplication over `K`. -/
@[expose] def ComputesRectMatMul {n₁ n₂ n₃ : ℕ}
    (C : Circuit (arithSignature K) (n₁ * n₂ + n₂ * n₃) (n₁ * n₃)) : Prop :=
  ∀ (A : Matrix (Fin n₁) (Fin n₂) K) (B : Matrix (Fin n₂) (Fin n₃) K),
    C.eval (arithInterpretation K) (rectMatrixInputs K A B) = rectEntry K (A * B)

/-- Exact minimum arithmetic circuit size $\mathrm{MM}_K(n_1, n_2, n_3)$ for multiplying an
`n₁ × n₂` matrix by an `n₂ × n₃` matrix over `K` (`main.tex:332`). -/
@[expose] noncomputable def rectMatMulSize (n₁ n₂ n₃ : ℕ) : ℕ :=
  sInf { s : ℕ | ∃ C : Circuit (arithSignature K) (n₁ * n₂ + n₂ * n₃) (n₁ * n₃),
    ComputesRectMatMul K C ∧ C.size ≤ s }

/-- `τ` is an admissible exponent for rectangular matrix multiplication of dimensions
`(n^{γ₁}, n^{γ₂}, n^{γ₃})`: for every `ε > 0`, circuits of size `O(n^{τ + ε})` compute
`⌈n^{γ₁}⌉ × ⌈n^{γ₂}⌉ × ⌈n^{γ₃}⌉` matrix products (`main.tex:332`). -/
@[expose] def AdmissibleRectExponent (γ₁ γ₂ γ₃ τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    (rectMatMulSize K ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) ≤
      c * (n : ℝ) ^ (τ + ε)

/-- The rectangular matrix multiplication exponent $\omega(\gamma_1, \gamma_2, \gamma_3)$ over
`K` (`main.tex:332`): the infimum of admissible exponents. -/
@[expose] noncomputable def rectOmega (γ₁ γ₂ γ₃ : ℝ) : ℝ :=
  sInf { τ : ℝ | AdmissibleRectExponent K γ₁ γ₂ γ₃ τ }

end RectMatMulDefs

/-! ### Operational algorithm & cost model (`FreeM` + `Dijkstra.Instance` + `rectMatMulSize`) -/

section OperationalModel

/-- Weighted directed graph (`Cslib.Algorithms.Dijkstra.Instance`) constructed directly from an
explicit edge list `(u, v, w)`, keeping the minimum weight among parallel edges. This couples
the cost of Dijkstra directly to the length of the edge list passed to it. -/
@[expose] def dijkstraInstanceOfEdges (V_n : ℕ) (src : Fin V_n)
    (edges : List (Fin V_n × Fin V_n × ℕ)) : Instance where
  n := V_n
  source := src
  weight u v :=
    edges.foldl
      (fun acc e =>
        if e.1 = u ∧ e.2.1 = v then
          match acc with
          | none => some e.2.2
          | some cur => some (min cur e.2.2)
        else acc)
      none

/-- Primitive operations for graph algorithms on an `n`-vertex input graph (the graph is accessed
solely via charged queries). -/
inductive GraphOp (n : ℕ) : Type → Type where
  /-- Read the degree of vertex `u` (cost `1`). -/
  | deg (u : Fin n) : GraphOp n ℕ
  /-- Read the adjacency list of vertex `u` (cost `deg(u) + 1`). -/
  | adjList (u : Fin n) : GraphOp n (List (Fin n))
  /-- Run Dijkstra's algorithm on the weighted directed graph given explicitly by `edges`
  (cost `(V_n + edges.length + 1) * (Nat.log 2 (V_n + 2) + 1)`, matching
  `Cslib.Algorithms.WordRAM.Dijkstra.logLinearStatement`). -/
  | dijkstra (V_n : ℕ) (src : Fin V_n) (edges : List (Fin V_n × Fin V_n × ℕ)) :
      GraphOp n (Fin V_n → ℕ∞)
  /-- Compute a complex rectangular matrix product via an arithmetic circuit of size
  `rectMatMulSize ℂ n₁ n₂ n₃`. -/
  | rectMatMul (n₁ n₂ n₃ : ℕ) (A : Matrix (Fin n₁) (Fin n₂) ℂ)
      (B : Matrix (Fin n₂) (Fin n₃) ℂ) : GraphOp n (Matrix (Fin n₁) (Fin n₃) ℂ)
  /-- Charge `k` elementary arithmetic / comparison / array-update steps. -/
  | step (k : ℕ) : GraphOp n Unit

/-- Honest oracle answering `GraphOp n` queries for a graph `G : SimpleGraph (Fin n)`. -/
@[expose] noncomputable def graphOracle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    {ι : Type} → GraphOp n ι → ι
  | _, .deg u => G.degree u
  | _, .adjList u => (G.neighborFinset u).toList
  | _, .dijkstra V_n src edges => (dijkstraInstanceOfEdges V_n src edges).dist src
  | _, .rectMatMul _ _ _ A B => A * B
  | _, .step _ => ()

/-- Operation cost weight for `GraphOp n` on graph `G`. -/
@[expose] noncomputable def graphWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    {ι : Type} → GraphOp n ι → ℕ
  | _, .deg _ => 1
  | _, .adjList u => G.degree u + 1
  | _, .dijkstra V_n _ edges => (V_n + edges.length + 1) * (Nat.log 2 (V_n + 2) + 1)
  | _, .rectMatMul n₁ n₂ n₃ _ _ => rectMatMulSize ℂ n₁ n₂ n₃
  | _, .step k => k

/-- A deterministic graph algorithm on `n`-vertex graphs. -/
abbrev GraphProg (n : ℕ) (α : Type) := FreeM (GraphOp n) α

/-- A randomized graph algorithm represented as a `PMF` over deterministic `GraphProg n α`
programs. -/
abbrev RandGraphProg (n : ℕ) (α : Type) := PMF (GraphProg n α)

/-- Primitive operations for matrix algorithms on `n₁ × n₂` and `n₂ × n₃` matrices over `WithTop ℤ`
(matrices are accessed solely via charged entry reads and matrix multiplications). -/
inductive MatrixOp (n₁ n₂ n₃ : ℕ) : Type → Type where
  /-- Read entry `(i, k)` of the left matrix `A` (cost `1`). -/
  | readA (i : Fin n₁) (k : Fin n₂) : MatrixOp n₁ n₂ n₃ (WithTop ℤ)
  /-- Read entry `(k, j)` of the right matrix `B` (cost `1`). -/
  | readB (k : Fin n₂) (j : Fin n₃) : MatrixOp n₁ n₂ n₃ (WithTop ℤ)
  /-- Compute a complex rectangular matrix product via an arithmetic circuit of size
  `rectMatMulSize ℂ m₁ m₂ m₃`. -/
  | rectMatMul (m₁ m₂ m₃ : ℕ) (A : Matrix (Fin m₁) (Fin m₂) ℂ)
      (B : Matrix (Fin m₂) (Fin m₃) ℂ) : MatrixOp n₁ n₂ n₃ (Matrix (Fin m₁) (Fin m₃) ℂ)
  /-- Charge `k` elementary arithmetic / comparison / array-update steps. -/
  | step (k : ℕ) : MatrixOp n₁ n₂ n₃ Unit

/-- Honest oracle answering `MatrixOp` queries for matrices `A` and `B`. -/
@[expose] def matrixOracle {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)) :
    {ι : Type} → MatrixOp n₁ n₂ n₃ ι → ι
  | _, .readA i k => A i k
  | _, .readB k j => B k j
  | _, .rectMatMul _ _ _ X Y => X * Y
  | _, .step _ => ()

/-- Operation cost weight for `MatrixOp`. -/
@[expose] noncomputable def matrixWeight {n₁ n₂ n₃ : ℕ} : {ι : Type} → MatrixOp n₁ n₂ n₃ ι → ℕ
  | _, .readA _ _ => 1
  | _, .readB _ _ => 1
  | _, .rectMatMul m₁ m₂ m₃ _ _ => rectMatMulSize ℂ m₁ m₂ m₃
  | _, .step k => k

/-- A deterministic matrix algorithm for `(n₁, n₂, n₃)` dimensions. -/
abbrev MatrixProg (n₁ n₂ n₃ : ℕ) (α : Type) := FreeM (MatrixOp n₁ n₂ n₃) α

/-- A randomized matrix algorithm as a `PMF` over deterministic `MatrixProg` programs. -/
abbrev RandMatrixProg (n₁ n₂ n₃ : ℕ) (α : Type) := PMF (MatrixProg n₁ n₂ n₃ α)

/-- Charge `k` elementary steps in any `GraphProg`. -/
@[expose] def GraphProg.charge {n : ℕ} (k : ℕ) : GraphProg n Unit :=
  FreeM.lift (.step k)

/-- Charge `k` elementary steps in any `MatrixProg`. -/
@[expose] def MatrixProg.charge {n₁ n₂ n₃ : ℕ} (k : ℕ) : MatrixProg n₁ n₂ n₃ Unit :=
  FreeM.lift (.step k)

theorem graphOracle_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    graphOracle G (.deg u) = G.degree u := rfl

theorem graphOracle_adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    graphOracle G (.adjList u) = (G.neighborFinset u).toList := rfl

theorem graphOracle_dijkstra {n V_n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (src : Fin V_n) (edges : List (Fin V_n × Fin V_n × ℕ)) :
    graphOracle G (.dijkstra V_n src edges) = (dijkstraInstanceOfEdges V_n src edges).dist src :=
  rfl

theorem graphOracle_rectMatMul {n n₁ n₂ n₃ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (B : Matrix (Fin n₂) (Fin n₃) ℂ) :
    graphOracle G (.rectMatMul n₁ n₂ n₃ A B) = A * B := rfl

theorem graphOracle_step {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    graphOracle G (.step k) = () := rfl

theorem graphWeight_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    graphWeight G (.deg u) = 1 := rfl

theorem graphWeight_adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    graphWeight G (.adjList u) = G.degree u + 1 := rfl

theorem graphWeight_dijkstra {n V_n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (src : Fin V_n) (edges : List (Fin V_n × Fin V_n × ℕ)) :
    graphWeight G (.dijkstra V_n src edges) =
      (V_n + edges.length + 1) * (Nat.log 2 (V_n + 2) + 1) := rfl

theorem graphWeight_rectMatMul {n n₁ n₂ n₃ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin n₁) (Fin n₂) ℂ) (B : Matrix (Fin n₂) (Fin n₃) ℂ) :
    graphWeight G (.rectMatMul n₁ n₂ n₃ A B) = rectMatMulSize ℂ n₁ n₂ n₃ := rfl

theorem graphWeight_step {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    graphWeight G (.step k) = k := rfl

theorem eval_graphCharge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    (GraphProg.charge (n := n) k).eval (graphOracle G) = () := rfl

theorem cost_graphCharge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    (GraphProg.charge (n := n) k).cost (graphOracle G) (graphWeight G) = k := rfl

theorem matrixOracle_readA {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    (i : Fin n₁) (k : Fin n₂) :
    matrixOracle A B (.readA i k) = A i k := rfl

theorem matrixOracle_readB {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    (k : Fin n₂) (j : Fin n₃) :
    matrixOracle A B (.readB k j) = B k j := rfl

theorem matrixOracle_rectMatMul {n₁ n₂ n₃ m₁ m₂ m₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    (X : Matrix (Fin m₁) (Fin m₂) ℂ) (Y : Matrix (Fin m₂) (Fin m₃) ℂ) :
    matrixOracle A B (.rectMatMul m₁ m₂ m₃ X Y) = X * Y := rfl

theorem matrixOracle_step {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)) (k : ℕ) :
    matrixOracle A B (.step k) = () := rfl

theorem matrixWeight_readA {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (k : Fin n₂) :
    matrixWeight (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (.readA i k) = 1 := rfl

theorem matrixWeight_readB {n₁ n₂ n₃ : ℕ} (k : Fin n₂) (j : Fin n₃) :
    matrixWeight (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (.readB k j) = 1 := rfl

theorem matrixWeight_rectMatMul {n₁ n₂ n₃ m₁ m₂ m₃ : ℕ}
    (X : Matrix (Fin m₁) (Fin m₂) ℂ) (Y : Matrix (Fin m₂) (Fin m₃) ℂ) :
    matrixWeight (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (.rectMatMul m₁ m₂ m₃ X Y) =
      rectMatMulSize ℂ m₁ m₂ m₃ := rfl

theorem matrixWeight_step {n₁ n₂ n₃ : ℕ} (k : ℕ) :
    matrixWeight (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (.step k) = k := rfl

theorem eval_matrixCharge {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)) (k : ℕ) :
    (MatrixProg.charge (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) k).eval (matrixOracle A B) = () := rfl

theorem cost_matrixCharge {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)) (k : ℕ) :
    (MatrixProg.charge (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) k).cost
      (matrixOracle A B) matrixWeight = k := rfl

/-- Lift a single `MatrixOp` into `GraphProg n`, charging `1` per entry access. -/
@[expose] def liftMatrixOp {n n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ)) :
    {ι : Type} → MatrixOp n₁ n₂ n₃ ι → GraphProg n ι
  | _, .readA i k => FreeM.lift (.step 1) >>= fun _ => pure (A i k)
  | _, .readB k j => FreeM.lift (.step 1) >>= fun _ => pure (B k j)
  | _, .rectMatMul m₁ m₂ m₃ X Y => FreeM.lift (.rectMatMul m₁ m₂ m₃ X Y)
  | _, .step k => FreeM.lift (.step k)

/-- Lift a `MatrixProg` into `GraphProg n` once matrices `A` and `B` are computed. -/
@[expose] def liftMatrixProg {n n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    {α : Type} (p : MatrixProg n₁ n₂ n₃ α) : GraphProg n α :=
  FreeM.liftM (liftMatrixOp A B) p

/-- `liftMatrixProg` preserves evaluation semantics identically. -/
theorem eval_liftMatrixProg {n n₁ n₂ n₃ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    {α : Type} (p : MatrixProg n₁ n₂ n₃ α) :
    (liftMatrixProg A B p).eval (graphOracle G) = p.eval (matrixOracle A B) := by
  induction p with
  | pure _ => rfl
  | liftBind op f ih =>
    have hstep :
        (liftMatrixProg A B (.liftBind op f)).eval (graphOracle G) =
          (liftMatrixProg A B (f ((liftMatrixOp A B op).eval (graphOracle G)))).eval
            (graphOracle G) := by
      change ((liftMatrixOp A B op) >>= fun x => liftMatrixProg A B (f x)).eval (graphOracle G) = _
      rw [FreeM.eval_bind]
    have htop : (liftMatrixOp A B op).eval (graphOracle G) = matrixOracle A B op := by
      cases op <;> rfl
    rw [hstep, htop, ih (matrixOracle A B op)]
    rfl

/-- `liftMatrixProg` preserves exact operation cost. -/
theorem cost_liftMatrixProg {n n₁ n₂ n₃ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (B : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    {α : Type} (p : MatrixProg n₁ n₂ n₃ α) :
    (liftMatrixProg A B p).cost (graphOracle G) (graphWeight G) =
      p.cost (matrixOracle A B) matrixWeight := by
  induction p with
  | pure _ => rfl
  | liftBind op f ih =>
    have hstep :
        (liftMatrixProg A B (.liftBind op f)).cost (graphOracle G) (graphWeight G) =
          (liftMatrixOp A B op).cost (graphOracle G) (graphWeight G) +
            (liftMatrixProg A B (f ((liftMatrixOp A B op).eval (graphOracle G)))).cost
              (graphOracle G) (graphWeight G) := by
      change ((liftMatrixOp A B op) >>= fun x => liftMatrixProg A B (f x)).cost
        (graphOracle G) (graphWeight G) = _
      rw [FreeM.cost_bind]
    have hval : (liftMatrixOp A B op).eval (graphOracle G) = matrixOracle A B op := by
      cases op <;> rfl
    have hw : (liftMatrixOp A B op).cost (graphOracle G) (graphWeight G) = matrixWeight op := by
      cases op with
      | readA i k =>
        simp only [liftMatrixOp, FreeM.cost_liftBind, FreeM.cost_pure, graphWeight, matrixWeight,
          add_zero]
      | readB k j =>
        simp only [liftMatrixOp, FreeM.cost_liftBind, FreeM.cost_pure, graphWeight, matrixWeight,
          add_zero]
      | rectMatMul m₁ m₂ m₃ X Y =>
        simp only [liftMatrixOp, FreeM.cost_lift, graphWeight, matrixWeight]
      | step k =>
        simp only [liftMatrixOp, FreeM.cost_lift, graphWeight, matrixWeight]
    rw [hstep, hval, hw, ih (matrixOracle A B op)]
    rfl

/-! ### Edge-list Dijkstra weight API -/

private theorem foldl_min_le {V_n : ℕ} (u v : Fin V_n) :
    ∀ (edges : List (Fin V_n × Fin V_n × ℕ)) (acc : Option ℕ) (w : ℕ),
      (acc = some w ∨ (u, v, w) ∈ edges) →
      ∃ w', edges.foldl (fun acc e =>
        if e.1 = u ∧ e.2.1 = v then
          match acc with | none => some e.2.2 | some cur => some (min cur e.2.2)
        else acc) acc = some w' ∧ w' ≤ w
  | [], acc, w, h => by
    rcases h with rfl | h
    · exact ⟨w, rfl, le_rfl⟩
    · simp at h
  | e :: es, acc, w, h => by
    simp only [List.foldl_cons]
    by_cases he : e.1 = u ∧ e.2.1 = v
    · simp only [he, and_self, ite_true]
      cases acc with
      | none =>
        rcases h with h | h
        · simp at h
        · rw [List.mem_cons] at h
          rcases h with hEq | h
          · have hw : e.2.2 = w := by rw [← hEq]
            rw [hw]
            exact foldl_min_le u v es (some w) w (Or.inl rfl)
          · exact foldl_min_le u v es (some e.2.2) w (Or.inr h)
      | some cur =>
        rcases h with h | h
        · have hcw : cur = w := Option.some.inj h
          obtain ⟨w', hw', hle⟩ := foldl_min_le u v es (some (min cur e.2.2)) (min cur e.2.2)
            (Or.inl rfl)
          exact ⟨w', hw', hle.trans (hcw ▸ min_le_left _ _)⟩
        · rw [List.mem_cons] at h
          rcases h with hEq | h
          · have hw : e.2.2 = w := by rw [← hEq]
            obtain ⟨w', hw', hle⟩ := foldl_min_le u v es (some (min cur e.2.2)) (min cur e.2.2)
              (Or.inl rfl)
            exact ⟨w', hw', hle.trans (hw ▸ min_le_right _ _)⟩
          · exact foldl_min_le u v es (some (min cur e.2.2)) w (Or.inr h)
    · simp only [he, ite_false]
      rcases h with h | h
      · exact foldl_min_le u v es acc w (Or.inl h)
      · rw [List.mem_cons] at h
        rcases h with hEq | h
        · exact absurd (by rw [← hEq]; exact ⟨rfl, rfl⟩) he
        · exact foldl_min_le u v es acc w (Or.inr h)

private theorem foldl_min_mem {V_n : ℕ} (u v : Fin V_n) :
    ∀ (edges : List (Fin V_n × Fin V_n × ℕ)) (acc : Option ℕ) (w : ℕ),
      edges.foldl (fun acc e =>
        if e.1 = u ∧ e.2.1 = v then
          match acc with | none => some e.2.2 | some cur => some (min cur e.2.2)
        else acc) acc = some w →
      acc = some w ∨ (u, v, w) ∈ edges
  | [], acc, w, h => Or.inl h
  | e :: es, acc, w, h => by
    simp only [List.foldl_cons] at h
    by_cases he : e.1 = u ∧ e.2.1 = v
    · simp only [he, and_self, ite_true] at h
      cases acc with
      | none =>
        rcases foldl_min_mem u v es (some e.2.2) w h with h' | h'
        · have hw : e.2.2 = w := Option.some.inj h'
          exact Or.inr (by
            rcases e with ⟨e1, e2, e3⟩
            simp only at he hw
            rw [he.1, he.2, hw]
            exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem e h')
      | some cur =>
        rcases foldl_min_mem u v es (some (min cur e.2.2)) w h with h' | h'
        · have hw : min cur e.2.2 = w := Option.some.inj h'
          rcases min_cases cur e.2.2 with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · exact Or.inl (by rw [← hw, hmin])
          · exact Or.inr (by
              rcases e with ⟨e1, e2, e3⟩
              simp only at he hmin hw
              rw [he.1, he.2, ← hw, hmin]
              exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem e h')
    · simp only [he, ite_false] at h
      rcases foldl_min_mem u v es acc w h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem e h')

/-- If `(u, v, w) ∈ edges`, then the Dijkstra instance built from `edges` has an arrow `u ⟶ v`
of weight at most `w`. -/
theorem dijkstraInstanceOfEdges_weight_le {V_n : ℕ} (src : Fin V_n)
    (edges : List (Fin V_n × Fin V_n × ℕ)) {u v : Fin V_n} {w : ℕ}
    (hmem : (u, v, w) ∈ edges) :
    ∃ w', (dijkstraInstanceOfEdges V_n src edges).weight u v = some w' ∧ w' ≤ w :=
  foldl_min_le u v edges none w (Or.inr hmem)

/-- Every arrow weight in `dijkstraInstanceOfEdges` originates from an actual edge in `edges`. -/
theorem dijkstraInstanceOfEdges_mem_of_weight {V_n : ℕ} (src : Fin V_n)
    (edges : List (Fin V_n × Fin V_n × ℕ)) {u v : Fin V_n} {w : ℕ}
    (hw : (dijkstraInstanceOfEdges V_n src edges).weight u v = some w) :
    (u, v, w) ∈ edges := by
  rcases foldl_min_mem u v edges none w hw with h | h
  · simp at h
  · exact h

/-- Triangle inequality for `Cslib.Algorithms.Dijkstra.Instance.dist`. -/
theorem dijkstra_dist_trans (I : Instance) (u v w : Fin I.n) :
    I.dist u w ≤ I.dist u v + I.dist v w := by
  let u' : I.Vertex := u
  let v' : I.Vertex := v
  let w' : I.Vertex := w
  change (⨅ p : Quiver.Path (V := I.Vertex) u' w', p.addWeight I.arrowWeight) ≤
    (⨅ p : Quiver.Path (V := I.Vertex) u' v', p.addWeight I.arrowWeight) +
      (⨅ q : Quiver.Path (V := I.Vertex) v' w', q.addWeight I.arrowWeight)
  rw [ENat.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun q => ?_
  exact iInf_le_of_le (p.comp q) (by rw [Quiver.Path.addWeight_comp])

/-- Single-edge upper bound for `Cslib.Algorithms.Dijkstra.Instance.dist`. -/
theorem dijkstra_dist_le_of_weight (I : Instance) {u v : Fin I.n} {w : ℕ}
    (h : I.weight u v = some w) : I.dist u v ≤ w := by
  let u' : I.Vertex := u
  let v' : I.Vertex := v
  let e : u' ⟶ v' := ⟨w, h⟩
  change (⨅ p : Quiver.Path (V := I.Vertex) u' v', p.addWeight I.arrowWeight) ≤ w
  refine iInf_le_of_le (Quiver.Path.nil.cons e) ?_
  rw [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add]
  rfl

/-- Lower bound on `Instance.dist` when every arrow weight dominates `G.edist`. -/
theorem edist_le_dijkstra_dist {n : ℕ} (G : SimpleGraph (Fin n)) (I : Instance)
    (hIn : I.n = n)
    (hedge : ∀ (u v : Fin I.n) (w : ℕ), I.weight u v = some w →
      G.edist (u.cast hIn) (v.cast hIn) ≤ w)
    (u v : Fin I.n) :
    G.edist (u.cast hIn) (v.cast hIn) ≤ I.dist u v := by
  have hpath : ∀ {a b : I.Vertex} (p : Quiver.Path a b),
      G.edist ((a : Fin I.n).cast hIn) ((b : Fin I.n).cast hIn) ≤ p.addWeight I.arrowWeight := by
    intro a b p
    induction p with
    | nil =>
      rw [Quiver.Path.addWeight_nil]
      simp
    | @cons c d q e ih =>
      rw [Quiver.Path.addWeight_cons]
      calc G.edist ((a : Fin I.n).cast hIn) ((d : Fin I.n).cast hIn)
          ≤ G.edist ((a : Fin I.n).cast hIn) ((c : Fin I.n).cast hIn) +
              G.edist ((c : Fin I.n).cast hIn) ((d : Fin I.n).cast hIn) :=
            G.edist_triangle
        _ ≤ q.addWeight I.arrowWeight + I.arrowWeight e :=
            add_le_add ih (hedge c d e.1 e.2)
  exact le_iInf fun p => hpath p

end OperationalModel

end Papers.arxiv_2511_04775
