module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Bhanja, Asaf Petruschka,
   "Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity", arXiv:2506.23215,
   https://arxiv.org/abs/2506.23215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Fault-Tolerant Steiner Connectivity Labeling

This module defines the fundamental graph-theoretic predicates, self-delimiting binary bitstring
codecs, and labeling scheme interfaces used across the Lean 4 formalization of Bhanja and
Petruschka, *Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity*
(`arXiv:2506.23215`, `main.tex:375-465`).

## Main definitions

- `ReachableAvoid`: reachability in `G - F` via walks avoiding a fault set `F`.
- `Separates`, `IsCut`, `IsSteinerCut`: separation of vertex sets and Steiner cuts (`main.tex:379`).
- `IsSteinerForest`, `IsSteinerForestAvoid`: Steiner forests in `G` and `G - B` (`main.tex:460`).
- `deleteVertsGraph`: vertex-deleted graph on the ambient vertex type `V`.
- `encodeNatFixed`, `encodeNatSelf`, `frameBits`, `encodePair`, `encodeBitList`: self-delimiting
  binary codecs with exact decoding inverses and bit-length bounds (using `log_two_le_self`).
- `STConnLabelingScheme`, `TerminalReachLabelingScheme`, `SteinerConnLabelingScheme`,
  `MixedFaultSteinerLabelingScheme`: genuine bitstring labeling schemes on `SimpleGraph`.
- `trivialSTConnScheme`: unconditional inhabitant of `STConnLabelingScheme` on every finite graph.
-/

public section

namespace Papers.arxiv_2506_23215

open SimpleGraph

/-! ### Fault-Tolerant Reachability, Cuts, and Steiner Forests -/

section GraphPrimitives

variable {V : Type*}

/-- Two vertices `u` and `v` are reachable in `G - F` if there exists a walk in `G` from `u` to
`v` whose vertex support is disjoint from `F` (`main.tex:379`). -/
def ReachableAvoid (G : SimpleGraph V) (F : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ F

/-- A vertex set `K` separates `W` in `G` if there exist two vertices `w₁, w₂ ∈ W` outside `K`
that are disconnected in `G - K` (`main.tex:379`). -/
def Separates (G : SimpleGraph V) (K W : Finset V) : Prop :=
  ∃ w₁ ∈ W, w₁ ∉ K ∧ ∃ w₂ ∈ W, w₂ ∉ K ∧ ¬ ReachableAvoid G K w₁ w₂

/-- A vertex set `F` is a cut in `G` if it separates the entire vertex set `V` (`main.tex:380`). -/
def IsCut [Fintype V] (G : SimpleGraph V) (F : Finset V) : Prop :=
  Separates G F Finset.univ

/-- A vertex set `F` is a `U`-Steiner cut in `G` if it separates the terminal set `U`
(`main.tex:381`). -/
def IsSteinerCut (G : SimpleGraph V) (U F : Finset V) : Prop :=
  Separates G F U

/-- A subgraph `T ≤ G` is a Steiner forest for `U` in `G` if `T` is acyclic and every pair of
terminals in `U` that are connected in `G` are also connected in `T` (`main.tex:460`). -/
def IsSteinerForest (G : SimpleGraph V) (U : Finset V) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsAcyclic ∧ ∀ u₁ ∈ U, ∀ u₂ ∈ U, G.Reachable u₁ u₂ → T.Reachable u₁ u₂

/-- Vertex deletion on the ambient vertex type `V`: `deleteVertsGraph G B` retains precisely the
edges of `G` with both endpoints outside `B`. -/
def deleteVertsGraph (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj u v := u ∉ B ∧ v ∉ B ∧ G.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.ne_of_adj h.2.2 rfl⟩

/-- A subgraph `T` induces a Steiner forest `T - B` for `U - B` in `G - B` (`main.tex:467`). -/
def IsSteinerForestAvoid (G : SimpleGraph V) (U B : Finset V) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsAcyclic ∧
    ∀ u₁ ∈ U, u₁ ∉ B → ∀ u₂ ∈ U, u₂ ∉ B →
      ReachableAvoid G B u₁ u₂ → ReachableAvoid T B u₁ u₂

/-- Mixed vertex- and edge-fault reachability: there is a walk from `u` to `v` in `G` avoiding all
vertices in `F_V` and all edges in `F_E` (`main.tex:271`). -/
def ReachableAvoidMixed (G : SimpleGraph V) (F_V : Finset V) (F_E : Finset (Sym2 V))
    (u v : V) : Prop :=
  ∃ p : G.Walk u v, (∀ x ∈ p.support, x ∉ F_V) ∧ (∀ e ∈ p.edges, e ∉ F_E)

/-- A mixed vertex- and edge-fault set `(F_V, F_E)` is a `U`-Steiner cut if there exist two
terminals in `U` outside `F_V` not reachable from each other avoiding `F_V` and `F_E`
(`main.tex:251`). -/
def IsMixedSteinerCut (G : SimpleGraph V) (U F_V : Finset V) (F_E : Finset (Sym2 V)) : Prop :=
  ∃ u₁ ∈ U, u₁ ∉ F_V ∧ ∃ u₂ ∈ U, u₂ ∉ F_V ∧ ¬ ReachableAvoidMixed G F_V F_E u₁ u₂

/-- Characterization of `ReachableAvoid`. -/
theorem reachableAvoid_iff {G : SimpleGraph V} {F : Finset V} {u v : V} :
    ReachableAvoid G F u v ↔ ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ F :=
  Iff.rfl

/-- Characterization of `Separates`. -/
theorem separates_iff {G : SimpleGraph V} {K W : Finset V} :
    Separates G K W ↔
      ∃ w₁ ∈ W, w₁ ∉ K ∧ ∃ w₂ ∈ W, w₂ ∉ K ∧ ¬ ReachableAvoid G K w₁ w₂ :=
  Iff.rfl

/-- Characterization of `IsSteinerCut`. -/
theorem isSteinerCut_iff {G : SimpleGraph V} {U F : Finset V} :
    IsSteinerCut G U F ↔ Separates G F U :=
  Iff.rfl

/-- Characterization of `IsSteinerForest`. -/
theorem isSteinerForest_iff {G T : SimpleGraph V} {U : Finset V} :
    IsSteinerForest G U T ↔
      T ≤ G ∧ T.IsAcyclic ∧ ∀ u₁ ∈ U, ∀ u₂ ∈ U, G.Reachable u₁ u₂ → T.Reachable u₁ u₂ :=
  Iff.rfl

/-- Characterization of `IsSteinerForestAvoid`. -/
theorem isSteinerForestAvoid_iff {G T : SimpleGraph V} {U B : Finset V} :
    IsSteinerForestAvoid G U B T ↔
      T ≤ G ∧ T.IsAcyclic ∧
        ∀ u₁ ∈ U, u₁ ∉ B → ∀ u₂ ∈ U, u₂ ∉ B →
          ReachableAvoid G B u₁ u₂ → ReachableAvoid T B u₁ u₂ :=
  Iff.rfl

/-- Characterization of `ReachableAvoidMixed`. -/
theorem reachableAvoidMixed_iff {G : SimpleGraph V} {F_V : Finset V}
    {F_E : Finset (Sym2 V)} {u v : V} :
    ReachableAvoidMixed G F_V F_E u v ↔
      ∃ p : G.Walk u v, (∀ x ∈ p.support, x ∉ F_V) ∧ (∀ e ∈ p.edges, e ∉ F_E) :=
  Iff.rfl

/-- Characterization of `IsMixedSteinerCut`. -/
theorem isMixedSteinerCut_iff {G : SimpleGraph V} {U F_V : Finset V}
    {F_E : Finset (Sym2 V)} :
    IsMixedSteinerCut G U F_V F_E ↔
      ∃ u₁ ∈ U, u₁ ∉ F_V ∧ ∃ u₂ ∈ U, u₂ ∉ F_V ∧ ¬ ReachableAvoidMixed G F_V F_E u₁ u₂ :=
  Iff.rfl

/-- Adjacency characterization for `deleteVertsGraph`. -/
@[simp]
theorem deleteVertsGraph_adj (G : SimpleGraph V) (B : Finset V) (u v : V) :
    (deleteVertsGraph G B).Adj u v ↔ u ∉ B ∧ v ∉ B ∧ G.Adj u v :=
  Iff.rfl

/-- `deleteVertsGraph G B` is a subgraph of `G`. -/
theorem deleteVertsGraph_le (G : SimpleGraph V) (B : Finset V) :
    deleteVertsGraph G B ≤ G :=
  fun _ _ h ↦ h.2.2

/-- Monotonicity of `deleteVertsGraph` in the underlying graph. -/
theorem deleteVertsGraph_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (B : Finset V) :
    deleteVertsGraph G₁ B ≤ deleteVertsGraph G₂ B :=
  fun _ _ hadj ↦ ⟨hadj.1, hadj.2.1, h hadj.2.2⟩

/-- Deleting vertices from an acyclic graph preserves acyclicity. -/
theorem isAcyclic_deleteVertsGraph {T : SimpleGraph V} (hT : T.IsAcyclic) (B : Finset V) :
    (deleteVertsGraph T B).IsAcyclic :=
  hT.anti (deleteVertsGraph_le T B)

/-- Decidable adjacency for `deleteVertsGraph`. -/
instance instDecidableRelDeleteVertsGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) : DecidableRel (deleteVertsGraph G B).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ∉ B ∧ v ∉ B ∧ G.Adj u v))

/-- If `ReachableAvoid G F u v`, then `u ∉ F`. -/
theorem ReachableAvoid.not_mem_left {G : SimpleGraph V} {F : Finset V} {u v : V}
    (h : ReachableAvoid G F u v) : u ∉ F := by
  obtain ⟨p, hp⟩ := h
  exact hp u p.start_mem_support

/-- If `ReachableAvoid G F u v`, then `v ∉ F`. -/
theorem ReachableAvoid.not_mem_right {G : SimpleGraph V} {F : Finset V} {u v : V}
    (h : ReachableAvoid G F u v) : v ∉ F := by
  obtain ⟨p, hp⟩ := h
  exact hp v p.end_mem_support

/-- Reflexivity of `ReachableAvoid` off the fault set `F`. -/
theorem ReachableAvoid.refl {G : SimpleGraph V} {F : Finset V} {u : V} (hu : u ∉ F) :
    ReachableAvoid G F u u :=
  ⟨Walk.nil, by simpa using hu⟩

/-- Symmetry of `ReachableAvoid`. -/
theorem ReachableAvoid.symm {G : SimpleGraph V} {F : Finset V} {u v : V}
    (h : ReachableAvoid G F u v) : ReachableAvoid G F v u := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, fun x hx ↦ hp x ?_⟩
  simpa using hx

/-- Transitivity of `ReachableAvoid`. -/
theorem ReachableAvoid.trans {G : SimpleGraph V} {F : Finset V} {u v w : V}
    (h₁ : ReachableAvoid G F u v) (h₂ : ReachableAvoid G F v w) :
    ReachableAvoid G F u w := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p.append q, fun x hx ↦ ?_⟩
  rw [Walk.support_append, List.mem_append] at hx
  rcases hx with hxp | hxq
  · exact hp x hxp
  · exact hq x (List.mem_of_mem_tail hxq)

/-- A single edge outside `F` witnesses `ReachableAvoid`. -/
theorem ReachableAvoid.of_adj {G : SimpleGraph V} {F : Finset V} {u v : V}
    (hadj : G.Adj u v) (hu : u ∉ F) (hv : v ∉ F) : ReachableAvoid G F u v := by
  refine ⟨Walk.cons hadj Walk.nil, fun x hx ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact hu
  · exact hv

/-- `ReachableAvoid` is monotone in the graph. -/
theorem ReachableAvoid.mono_graph {G₁ G₂ : SimpleGraph V} {F : Finset V} {u v : V}
    (hle : G₁ ≤ G₂) (h : ReachableAvoid G₁ F u v) : ReachableAvoid G₂ F u v := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.map (Hom.ofLE hle), fun x hx ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact hp y hy

/-- `ReachableAvoid` is antitone in the fault set. -/
theorem ReachableAvoid.anti_faults {G : SimpleGraph V} {F₁ F₂ : Finset V} {u v : V}
    (hsub : F₁ ⊆ F₂) (h : ReachableAvoid G F₂ u v) : ReachableAvoid G F₁ u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun x hx hmem ↦ hp x hx (hsub hmem)⟩

/-- `ReachableAvoid G F u v` implies `G.Reachable u v`. -/
theorem ReachableAvoid.reachable {G : SimpleGraph V} {F : Finset V} {u v : V}
    (h : ReachableAvoid G F u v) : G.Reachable u v :=
  let ⟨p, _⟩ := h; ⟨p⟩

/-- Avoiding the empty fault set is equivalent to ordinary reachability in `G`. -/
theorem reachableAvoid_empty_iff {G : SimpleGraph V} {u v : V} :
    ReachableAvoid G ∅ u v ↔ G.Reachable u v := by
  constructor
  · exact ReachableAvoid.reachable
  · rintro ⟨p⟩
    exact ⟨p, fun _ _ ↦ Finset.notMem_empty _⟩

/-- Every `ReachableAvoid` witness can be refined to a simple path avoiding `F`. -/
theorem ReachableAvoid.exists_isPath {G : SimpleGraph V} {F : Finset V} {u v : V}
    (h : ReachableAvoid G F u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∉ F := by
  classical
  obtain ⟨p, hp⟩ := h
  refine ⟨p.toPath.1, p.toPath.2, fun x hx ↦ hp x (Walk.support_toPath_subset_support p hx)⟩

/-- Equivalence between `ReachableAvoid G F u v` and reachability in the induced subgraph
`G.induce (F : Set V)ᶜ`. -/
theorem reachableAvoid_iff_induce {G : SimpleGraph V} {F : Finset V} {u v : V}
    (hu : u ∉ F) (hv : v ∉ F) :
    ReachableAvoid G F u v ↔
      (G.induce (F : Set V)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.induce (F : Set V)ᶜ (fun x hx ↦ hp x hx)⟩
  · rintro ⟨q⟩
    refine ⟨q.map (Embedding.induce (F : Set V)ᶜ).toHom, ?_⟩
    have hq : ∀ {a b : ((F : Set V)ᶜ : Set V)} (r : (G.induce (F : Set V)ᶜ).Walk a b)
        (x : V), x ∈ (r.map (Embedding.induce (F : Set V)ᶜ).toHom).support → x ∉ F := by
      intro a b r
      induction r with
      | @nil a =>
        intro x hx
        simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hx
        subst hx
        exact a.2
      | @cons a b c _ r ih =>
        intro x hx
        simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact a.2
        · exact ih x hx
    exact hq q

/-- Equivalence between `ReachableAvoid G F u v` and reachability in `deleteVertsGraph G F` for
`u ∉ F`. -/
theorem reachableAvoid_iff_deleteVertsGraph {G : SimpleGraph V} {F : Finset V} {u v : V}
    (hu : u ∉ F) :
    ReachableAvoid G F u v ↔ (deleteVertsGraph G F).Reachable u v := by
  constructor
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hadj p ih =>
      have ha : a ∉ F := hp a (Walk.start_mem_support _)
      have hb : b ∉ F := hp b (by simp)
      have hp' : ∀ x ∈ p.support, x ∉ F := fun x hx ↦ hp x (by simp [hx])
      have hstep : (deleteVertsGraph G F).Adj a b := ⟨ha, hb, hadj⟩
      exact hstep.reachable.trans (ih hb hp')
  · rintro ⟨q⟩
    induction q with
    | nil => exact ReachableAvoid.refl hu
    | @cons a b c hadj q ih =>
      exact (ReachableAvoid.of_adj hadj.2.2 hadj.1 hadj.2.1).trans (ih hadj.2.1)

/-- Decidability of `ReachableAvoid` on finite graphs. -/
instance instDecidableReachableAvoid [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : Finset V) (u v : V) : Decidable (ReachableAvoid G F u v) := by
  by_cases hu : u ∈ F
  · exact isFalse fun h ↦ h.not_mem_left hu
  · have hdec : Decidable ((deleteVertsGraph G F).Reachable u v) :=
      decidable_of_iff' _
        (reachable_iff_exists_finsetWalkLength_nonempty (deleteVertsGraph G F) u v)
    exact decidable_of_iff ((deleteVertsGraph G F).Reachable u v)
      (reachableAvoid_iff_deleteVertsGraph hu).symm

/-- `Separates G K` is monotone in the target vertex set `W`. -/
theorem Separates.mono_set {G : SimpleGraph V} {K W₁ W₂ : Finset V} (hsub : W₁ ⊆ W₂)
    (h : Separates G K W₁) : Separates G K W₂ := by
  obtain ⟨w₁, hw₁, hw₁K, w₂, hw₂, hw₂K, hnr⟩ := h
  exact ⟨w₁, hsub hw₁, hw₁K, w₂, hsub hw₂, hw₂K, hnr⟩

/-- If `K ⊆ F` and `K` separates `U \ F` in `G`, then `F` is a `U`-Steiner cut (`main.tex:588`). -/
theorem IsSteinerCut.of_subset_separates [DecidableEq V] {G : SimpleGraph V} {U F K : Finset V}
    (hKF : K ⊆ F) (hsep : Separates G K (U \ F)) : IsSteinerCut G U F := by
  obtain ⟨w₁, hw₁, _, w₂, hw₂, _, hnr⟩ := hsep
  rw [Finset.mem_sdiff] at hw₁ hw₂
  refine ⟨w₁, hw₁.1, hw₁.2, w₂, hw₂.1, hw₂.2, fun hr ↦ ?_⟩
  exact hnr (hr.anti_faults hKF)

/-- If two vertices `w₁, w₂` disconnected in `G - F` each reach some terminal in `U` within
`G - F`, then `F` is a `U`-Steiner cut (`main.tex:592`). -/
theorem IsSteinerCut.of_terminal_reach {G : SimpleGraph V} {U F : Finset V}
    {w₁ w₂ u₁ u₂ : V} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U)
    (hr₁ : ReachableAvoid G F w₁ u₁) (hr₂ : ReachableAvoid G F w₂ u₂)
    (hdis : ¬ ReachableAvoid G F w₁ w₂) : IsSteinerCut G U F := by
  refine ⟨u₁, hu₁, hr₁.not_mem_right, u₂, hu₂, hr₂.not_mem_right, fun hr ↦ ?_⟩
  exact hdis ((hr₁.trans hr).trans hr₂.symm)

/-- When `|U| ≤ 1`, no vertex set `F` can be a `U`-Steiner cut. -/
theorem not_isSteinerCut_of_card_le_one {G : SimpleGraph V} {U F : Finset V}
    (hU : U.card ≤ 1) : ¬ IsSteinerCut G U F := by
  rintro ⟨w₁, hw₁, hw₁F, w₂, hw₂, _, hnr⟩
  have heq : w₁ = w₂ := Finset.card_le_one.mp hU w₁ hw₁ w₂ hw₂
  subst heq
  exact hnr (ReachableAvoid.refl hw₁F)

/-- `IsSteinerForestAvoid G U B T` is equivalent to `deleteVertsGraph T B` being a Steiner forest
for `U \ B` in `deleteVertsGraph G B`. -/
theorem isSteinerForestAvoid_iff_deleteVertsGraph [DecidableEq V] {G T : SimpleGraph V}
    {U B : Finset V} :
    IsSteinerForestAvoid G U B T ↔
      T ≤ G ∧ T.IsAcyclic ∧
        IsSteinerForest (deleteVertsGraph G B) (U \ B) (deleteVertsGraph T B) := by
  constructor
  · rintro ⟨hTG, hTacyc, hreach⟩
    refine ⟨hTG, hTacyc, deleteVertsGraph_mono hTG B, isAcyclic_deleteVertsGraph hTacyc B,
      fun u₁ hu₁ u₂ hu₂ hr ↦ ?_⟩
    rw [Finset.mem_sdiff] at hu₁ hu₂
    rw [← reachableAvoid_iff_deleteVertsGraph hu₁.2] at hr ⊢
    exact hreach u₁ hu₁.1 hu₁.2 u₂ hu₂.1 hu₂.2 hr
  · rintro ⟨hTG, hTacyc, _, _, hreach⟩
    refine ⟨hTG, hTacyc, fun u₁ hu₁ hu₁B u₂ hu₂ hu₂B hr ↦ ?_⟩
    rw [reachableAvoid_iff_deleteVertsGraph hu₁B] at hr ⊢
    exact hreach u₁ (Finset.mem_sdiff.mpr ⟨hu₁, hu₁B⟩) u₂ (Finset.mem_sdiff.mpr ⟨hu₂, hu₂B⟩) hr

end GraphPrimitives

/-! ### Self-Delimiting Binary Bitstring Codecs -/

section BitstringCodecs

/-- Bit width needed to represent `n` in binary (`Nat.log 2 n + 1`). -/
def bitWidth (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Explicit formula for `bitWidth n`. -/
theorem bitWidth_eq (n : ℕ) : bitWidth n = Nat.log 2 n + 1 := by
  rfl

/-- Every natural number `n` satisfies `n < 2 ^ bitWidth n`. -/
theorem lt_two_pow_bitWidth (n : ℕ) : n < 2 ^ bitWidth n := by
  unfold bitWidth
  exact Nat.lt_pow_succ_log_self (by norm_num) n

/-- Little-endian fixed-width binary encoding of `n` using exactly `w` bits. -/
def encodeNatFixed : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, n => (n % 2 == 1) :: encodeNatFixed w (n / 2)

/-- Little-endian fixed-width binary decoder matching `encodeNatFixed`. -/
def decodeNatFixed : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatFixed bs

/-- `encodeNatFixed w n` always has length exactly `w`. -/
@[simp]
theorem length_encodeNatFixed (w n : ℕ) : (encodeNatFixed w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encodeNatFixed, ih]

/-- `decodeNatFixed` is a left inverse to `encodeNatFixed w` on `{n | n < 2 ^ w}`. -/
theorem decodeNatFixed_encodeNatFixed {w n : ℕ} (hn : n < 2 ^ w) :
    decodeNatFixed (encodeNatFixed w n) = n := by
  induction w generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn
    rfl
  | succ w ih =>
    have hdiv : n / 2 < 2 ^ w := by
      rw [pow_succ] at hn
      omega
    simp only [encodeNatFixed, decodeNatFixed, ih hdiv]
    by_cases hmod : n % 2 = 1
    · simp [hmod]; omega
    · have hmod0 : n % 2 = 0 := by omega
      simp [hmod0]; omega

/-- Self-delimiting binary encoding of a natural number `n`: unary `bitWidth n` ones, a zero
delimiter, and `bitWidth n` fixed-width binary bits. -/
def encodeNatSelf (n : ℕ) : List Bool :=
  List.replicate (bitWidth n) true ++ false :: encodeNatFixed (bitWidth n) n

/-- Helper for `decodeNatSelf`: counts leading `true` bits before the `false` delimiter. -/
private def decodeNatSelfAux : ℕ → List Bool → Option (ℕ × List Bool)
  | k, true :: bs => decodeNatSelfAux (k + 1) bs
  | k, false :: bs =>
    if k ≤ bs.length then some (decodeNatFixed (bs.take k), bs.drop k) else none
  | _, [] => none

/-- Prefix decoder for `encodeNatSelf`. -/
def decodeNatSelf (bs : List Bool) : Option (ℕ × List Bool) :=
  decodeNatSelfAux 0 bs

/-- Exact bit length of `encodeNatSelf n`. -/
theorem length_encodeNatSelf (n : ℕ) :
    (encodeNatSelf n).length = 2 * Nat.log 2 n + 3 := by
  simp only [encodeNatSelf, bitWidth, List.length_append, List.length_replicate, List.length_cons,
    length_encodeNatFixed]
  omega

private theorem decodeNatSelfAux_replicate (k m : ℕ) (rest : List Bool) :
    decodeNatSelfAux k (List.replicate m true ++ rest) = decodeNatSelfAux (k + m) rest := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, decodeNatSelfAux]
    rw [ih (k + 1)]
    congr 1
    omega

/-- `decodeNatSelf` recovers `n` and the trailing suffix from `encodeNatSelf n ++ rest`. -/
theorem decodeNatSelf_encodeNatSelf_append (n : ℕ) (rest : List Bool) :
    decodeNatSelf (encodeNatSelf n ++ rest) = some (n, rest) := by
  unfold decodeNatSelf encodeNatSelf
  rw [List.append_assoc, decodeNatSelfAux_replicate, zero_add]
  simp only [List.cons_append, decodeNatSelfAux]
  have hlen : bitWidth n ≤ (encodeNatFixed (bitWidth n) n ++ rest).length := by
    simp
  simp only [hlen, ↓reduceIte]
  have htake : (encodeNatFixed (bitWidth n) n ++ rest).take (bitWidth n) =
      encodeNatFixed (bitWidth n) n := by
    rw [List.take_left' (length_encodeNatFixed (bitWidth n) n)]
  have hdrop : (encodeNatFixed (bitWidth n) n ++ rest).drop (bitWidth n) = rest := by
    rw [List.drop_left' (length_encodeNatFixed (bitWidth n) n)]
  rw [htake, hdrop, decodeNatFixed_encodeNatFixed (lt_two_pow_bitWidth n)]

/-- Length-prefixed self-delimiting framing of an arbitrary bitstring `bs`. -/
def frameBits (bs : List Bool) : List Bool :=
  encodeNatSelf bs.length ++ bs

/-- Prefix decoder matching `frameBits`. -/
def unframeBits (stream : List Bool) : Option (List Bool × List Bool) :=
  match decodeNatSelf stream with
  | none => none
  | some (len, rest) =>
    if len ≤ rest.length then some (rest.take len, rest.drop len) else none

/-- Exact bit length of `frameBits bs`. -/
theorem length_frameBits (bs : List Bool) :
    (frameBits bs).length = bs.length + 2 * Nat.log 2 bs.length + 3 := by
  simp only [frameBits, List.length_append, length_encodeNatSelf]
  omega

/-- `unframeBits` recovers `bs` and any trailing suffix from `frameBits bs ++ rest`. -/
theorem unframeBits_frameBits_append (bs rest : List Bool) :
    unframeBits (frameBits bs ++ rest) = some (bs, rest) := by
  unfold unframeBits frameBits
  rw [List.append_assoc, decodeNatSelf_encodeNatSelf_append]
  simp

/-- Pair encoding of two bitstrings. -/
def encodePair (a b : List Bool) : List Bool :=
  frameBits a ++ b

/-- Decoder matching `encodePair`. -/
def decodePair (bs : List Bool) : Option (List Bool × List Bool) :=
  unframeBits bs

/-- Exact bit length of `encodePair a b`. -/
theorem length_encodePair (a b : List Bool) :
    (encodePair a b).length = a.length + b.length + 2 * Nat.log 2 a.length + 3 := by
  simp only [encodePair, List.length_append, length_frameBits]
  omega

/-- `decodePair` is a left inverse to `encodePair`. -/
theorem decodePair_encodePair (a b : List Bool) :
    decodePair (encodePair a b) = some (a, b) :=
  unframeBits_frameBits_append a b

/-- Self-delimiting encoding of a list of bitstrings. -/
def encodeBitList (xs : List (List Bool)) : List Bool :=
  encodeNatSelf xs.length ++ (xs.map frameBits).flatten

/-- Helper decoding `k` consecutive framed bitstrings. -/
private def decodeBitListCount : ℕ → List Bool → Option (List (List Bool) × List Bool)
  | 0, stream => some ([], stream)
  | k + 1, stream =>
    match unframeBits stream with
    | none => none
    | some (x, rest) =>
      match decodeBitListCount k rest with
      | none => none
      | some (xs, tail) => some (x :: xs, tail)

/-- Prefix decoder matching `encodeBitList`. -/
def decodeBitList (stream : List Bool) : Option (List (List Bool) × List Bool) :=
  match decodeNatSelf stream with
  | none => none
  | some (k, rest) => decodeBitListCount k rest

private theorem decodeBitListCount_append (xs : List (List Bool)) (rest : List Bool) :
    decodeBitListCount xs.length ((xs.map frameBits).flatten ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
      decodeBitListCount, unframeBits_frameBits_append, ih]

/-- `decodeBitList` recovers `xs` and trailing bits from `encodeBitList xs ++ rest`. -/
theorem decodeBitList_encodeBitList_append (xs : List (List Bool)) (rest : List Bool) :
    decodeBitList (encodeBitList xs ++ rest) = some (xs, rest) := by
  unfold decodeBitList encodeBitList
  rw [List.append_assoc, decodeNatSelf_encodeNatSelf_append]
  exact decodeBitListCount_append xs rest

/-- Bit-length bound for `encodeBitList xs` when every entry has length at most `M`. -/
theorem length_encodeBitList_le (xs : List (List Bool)) (M : ℕ)
    (hM : ∀ x ∈ xs, x.length ≤ M) :
    (encodeBitList xs).length ≤
      2 * Nat.log 2 xs.length + 3 + xs.length * (M + 2 * Nat.log 2 M + 3) := by
  have hflat : (xs.map frameBits).flatten.length ≤ xs.length * (M + 2 * Nat.log 2 M + 3) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hxM : x.length ≤ M := hM x (by simp)
      have hlog : Nat.log 2 x.length ≤ Nat.log 2 M := Nat.log_mono_right hxM
      have ih' := ih (fun y hy ↦ hM y (by simp [hy]))
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        length_frameBits]
      have hmul : (xs.length + 1) * (M + 2 * Nat.log 2 M + 3) =
          xs.length * (M + 2 * Nat.log 2 M + 3) + (M + 2 * Nat.log 2 M + 3) := by
        ring
      omega
  simp only [encodeBitList, List.length_append, length_encodeNatSelf]
  omega

/-- Encoding of an optional bitstring using a 1-bit presence tag. -/
def encodeOption : Option (List Bool) → List Bool
  | none => [false]
  | some bs => true :: bs

/-- Decoder matching `encodeOption`. -/
def decodeOption : List Bool → Option (Option (List Bool))
  | [false] => some none
  | true :: bs => some (some bs)
  | _ => none

/-- `decodeOption` is a left inverse to `encodeOption`. -/
theorem decodeOption_encodeOption (o : Option (List Bool)) :
    decodeOption (encodeOption o) = some o := by
  cases o <;> rfl

/-- Bit length of `encodeOption`. -/
theorem length_encodeOption_le (o : Option (List Bool)) (M : ℕ)
    (hM : ∀ bs, o = some bs → bs.length ≤ M) :
    (encodeOption o).length ≤ M + 1 := by
  cases o with
  | none => simp [encodeOption]
  | some bs =>
    have := hM bs rfl
    simp [encodeOption]; omega

/-- Fixed-width encoding of a list of natural numbers `< 2 ^ w`. -/
def encodeNatListFixed (w : ℕ) (xs : List ℕ) : List Bool :=
  encodeNatSelf xs.length ++ (xs.map (encodeNatFixed w)).flatten

private def decodeNatListFixedCount (w : ℕ) : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, stream => some ([], stream)
  | k + 1, stream =>
    if w ≤ stream.length then
      match decodeNatListFixedCount w k (stream.drop w) with
      | none => none
      | some (xs, rest) => some (decodeNatFixed (stream.take w) :: xs, rest)
    else none

/-- Prefix decoder matching `encodeNatListFixed w`. -/
def decodeNatListFixed (w : ℕ) (stream : List Bool) : Option (List ℕ × List Bool) :=
  match decodeNatSelf stream with
  | none => none
  | some (k, rest) => decodeNatListFixedCount w k rest

private theorem decodeNatListFixedCount_append (w : ℕ) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x < 2 ^ w) (rest : List Bool) :
    decodeNatListFixedCount w xs.length ((xs.map (encodeNatFixed w)).flatten ++ rest) =
      some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
      decodeNatListFixedCount]
    have hlen :
        w ≤ (encodeNatFixed w x ++ ((xs.map (encodeNatFixed w)).flatten ++ rest)).length := by
      simp
    simp only [hlen, ↓reduceIte]
    have htake : (encodeNatFixed w x ++ ((xs.map (encodeNatFixed w)).flatten ++ rest)).take w =
        encodeNatFixed w x := by
      rw [List.take_left' (length_encodeNatFixed w x)]
    have hdrop : (encodeNatFixed w x ++ ((xs.map (encodeNatFixed w)).flatten ++ rest)).drop w =
        (xs.map (encodeNatFixed w)).flatten ++ rest := by
      rw [List.drop_left' (length_encodeNatFixed w x)]
    rw [htake, hdrop, decodeNatFixed_encodeNatFixed (hxs x (by simp)),
      ih (fun y hy ↦ hxs y (by simp [hy]))]

/-- `decodeNatListFixed w` recovers `xs` and trailing bits from
`encodeNatListFixed w xs ++ rest`. -/
theorem decodeNatListFixed_encodeNatListFixed_append (w : ℕ) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x < 2 ^ w) (rest : List Bool) :
    decodeNatListFixed w (encodeNatListFixed w xs ++ rest) = some (xs, rest) := by
  unfold decodeNatListFixed encodeNatListFixed
  rw [List.append_assoc, decodeNatSelf_encodeNatSelf_append]
  exact decodeNatListFixedCount_append w xs hxs rest

/-- Exact bit length of `encodeNatListFixed w xs`. -/
theorem length_encodeNatListFixed (w : ℕ) (xs : List ℕ) :
    (encodeNatListFixed w xs).length = 2 * Nat.log 2 xs.length + 3 + xs.length * w := by
  have hflat : (xs.map (encodeNatFixed w)).flatten.length = xs.length * w := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        length_encodeNatFixed, ih]
      ring
  simp only [encodeNatListFixed, List.length_append, length_encodeNatSelf, hflat]

/-- Encoding of a nested list of fixed-width natural numbers (width `w`). -/
def encodeNatListListFixed (w : ℕ) (xss : List (List ℕ)) : List Bool :=
  encodeNatSelf xss.length ++ (xss.map (encodeNatListFixed w)).flatten

private def decodeNatListListFixedCount (w : ℕ) :
    ℕ → List Bool → Option (List (List ℕ) × List Bool)
  | 0, stream => some ([], stream)
  | k + 1, stream =>
    match decodeNatListFixed w stream with
    | none => none
    | some (xs, rest) =>
      match decodeNatListListFixedCount w k rest with
      | none => none
      | some (xss, tail) => some (xs :: xss, tail)

/-- Prefix decoder matching `encodeNatListListFixed w`. -/
def decodeNatListListFixed (w : ℕ) (stream : List Bool) : Option (List (List ℕ) × List Bool) :=
  match decodeNatSelf stream with
  | none => none
  | some (k, rest) => decodeNatListListFixedCount w k rest

private theorem decodeNatListListFixedCount_append (w : ℕ) (xss : List (List ℕ))
    (hxss : ∀ xs ∈ xss, ∀ x ∈ xs, x < 2 ^ w) (rest : List Bool) :
    decodeNatListListFixedCount w xss.length
      ((xss.map (encodeNatListFixed w)).flatten ++ rest) = some (xss, rest) := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
      decodeNatListListFixedCount,
      decodeNatListFixed_encodeNatListFixed_append w xs (hxss xs (by simp)),
      ih (fun ys hys ↦ hxss ys (by simp [hys]))]

/-- `decodeNatListListFixed w` recovers `xss` and trailing bits. -/
theorem decodeNatListListFixed_encodeNatListListFixed_append (w : ℕ) (xss : List (List ℕ))
    (hxss : ∀ xs ∈ xss, ∀ x ∈ xs, x < 2 ^ w) (rest : List Bool) :
    decodeNatListListFixed w (encodeNatListListFixed w xss ++ rest) = some (xss, rest) := by
  unfold decodeNatListListFixed encodeNatListListFixed
  rw [List.append_assoc, decodeNatSelf_encodeNatSelf_append]
  exact decodeNatListListFixedCount_append w xss hxss rest

/-- Bit-length bound for `encodeNatListListFixed w xss` in terms of `xss.length` and total
element count `(xss.map List.length).sum`. -/
theorem length_encodeNatListListFixed_le (w : ℕ) (xss : List (List ℕ)) :
    (encodeNatListListFixed w xss).length ≤
      2 * Nat.log 2 xss.length + 3 +
        (xss.map List.length).sum * (w + 2) + 3 * xss.length := by
  have hlog_le : ∀ m : ℕ, Nat.log 2 m ≤ m := fun m ↦ Nat.log_le_self 2 m
  have hflat : (xss.map (encodeNatListFixed w)).flatten.length ≤
      (xss.map List.length).sum * (w + 2) + 3 * xss.length := by
    induction xss with
    | nil => simp
    | cons xs xss ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons,
        List.length_cons, length_encodeNatListFixed]
      have h1 : Nat.log 2 xs.length ≤ xs.length := hlog_le xs.length
      have hmul : (xs.length + (xss.map List.length).sum) * (w + 2) =
          xs.length * w + 2 * xs.length + (xss.map List.length).sum * (w + 2) := by
        ring
      omega
  simp only [encodeNatListListFixed, List.length_append, length_encodeNatSelf]
  omega

/-- Auxiliary upper bound `Nat.log 2 m ≤ m`. -/
theorem log_two_le_self (m : ℕ) : Nat.log 2 m ≤ m :=
  Nat.log_le_self 2 m

end BitstringCodecs

/-! ### Labeling Scheme Interfaces -/

section LabelingSchemes

variable {V : Type*}

/-- An `f`-fault-tolerant `s`-`t` vertex-connectivity labeling scheme for a graph `G`
(`main.tex:390-394`). Each vertex receives a bitstring label of length at most `maxLen`, and the
query function decides reachability in `G - F` from only the labels of `s`, `t`, and `F`. -/
structure STConnLabelingScheme (G : SimpleGraph V) (f : ℕ) where
  /-- Binary label assigned to each vertex. -/
  label : V → List Bool
  /-- Query decoder taking `label s`, `label t`, and the multiset of labels of `F`. -/
  query : List Bool → List Bool → Multiset (List Bool) → Bool
  /-- Maximum bit length of any vertex label. -/
  maxLen : ℕ
  /-- Every vertex label has length at most `maxLen` bits. -/
  label_length_le : ∀ v : V, (label v).length ≤ maxLen
  /-- Exact correctness for every fault set `F` of size at most `f` and vertices `s, t ∉ F`. -/
  correct : ∀ (F : Finset V), F.card ≤ f → ∀ (s t : V), s ∉ F → t ∉ F →
    (query (label s) (label t) (F.val.map label) = true ↔ ReachableAvoid G F s t)

/-- An `f`-fault-tolerant terminal-reachability labeling scheme for `(G, U)` (`main.tex:402-406`).
Given only the labels of `F` and `x`, the decoder decides whether `x` is connected to at least
one terminal `u ∈ U` in `G - F`. -/
structure TerminalReachLabelingScheme (G : SimpleGraph V) (U : Finset V) (f : ℕ) where
  /-- Binary label assigned to each vertex. -/
  label : V → List Bool
  /-- Query decoder taking `label x` and the multiset of labels of `F`. -/
  query : List Bool → Multiset (List Bool) → Bool
  /-- Maximum bit length of any vertex label. -/
  maxLen : ℕ
  /-- Every vertex label has length at most `maxLen` bits. -/
  label_length_le : ∀ v : V, (label v).length ≤ maxLen
  /-- Exact correctness for every fault set `F` of size at most `f` and vertex `x ∉ F`. -/
  correct : ∀ (F : Finset V), F.card ≤ f → ∀ (x : V), x ∉ F →
    (query (label x) (F.val.map label) = true ↔ ∃ u ∈ U, ReachableAvoid G F x u)

/-- An `f`-fault-tolerant Steiner connectivity labeling scheme for `(G, U)` under vertex failures
(`main.tex:251-256, 265-269`). Given only the labels of a nonempty fault set `F` with `|F| ≤ f`,
the query algorithm decides whether `F` is a `U`-Steiner cut in `G`. -/
structure SteinerConnLabelingScheme (G : SimpleGraph V) (U : Finset V) (f : ℕ) where
  /-- Binary label assigned to each vertex. -/
  label : V → List Bool
  /-- Query decoder taking only the multiset of labels of `F`. -/
  query : Multiset (List Bool) → Bool
  /-- Maximum bit length of any vertex label. -/
  maxLen : ℕ
  /-- Every vertex label has length at most `maxLen` bits. -/
  label_length_le : ∀ v : V, (label v).length ≤ maxLen
  /-- Exact correctness for every nonempty fault set `F` with `|F| ≤ f`. -/
  correct : ∀ (F : Finset V), F.Nonempty → F.card ≤ f →
    (query (F.val.map label) = true ↔ IsSteinerCut G U F)

/-- An `f`-fault-tolerant Steiner connectivity labeling scheme supporting mixed vertex and edge
failures `F_V ⊆ V`, `F_E ⊆ E` with `|F_V| + |F_E| ≤ f` (`main.tex:271-274`). -/
structure MixedFaultSteinerLabelingScheme [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (f : ℕ) where
  /-- Binary label assigned to each vertex. -/
  vLabel : V → List Bool
  /-- Binary label assigned to each edge in `G`. -/
  eLabel : G.edgeFinset → List Bool
  /-- Query decoder taking the combined multiset of labels of faulty vertices and edges. -/
  query : Multiset (List Bool) → Bool
  /-- Maximum bit length of any vertex or edge label. -/
  maxLen : ℕ
  /-- Every vertex label has length at most `maxLen` bits. -/
  vLabel_length_le : ∀ v : V, (vLabel v).length ≤ maxLen
  /-- Every edge label has length at most `maxLen` bits. -/
  eLabel_length_le : ∀ e : G.edgeFinset, (eLabel e).length ≤ maxLen
  /-- Exact correctness for every nonempty mixed fault set `(F_V, F_E)` with `|F_V| + |F_E| ≤ f`. -/
  correct : ∀ (F_V : Finset V) (F_E : Finset G.edgeFinset),
    (F_V.Nonempty ∨ F_E.Nonempty) → F_V.card + F_E.card ≤ f →
    (query (F_V.val.map vLabel + F_E.val.map eLabel) = true ↔
      IsMixedSteinerCut G U F_V (F_E.image Subtype.val))

/-- If `U` is connected in `G` and `scheme.query 0 = false`, then `scheme` is also correct for
the empty fault set `F = ∅`. -/
theorem SteinerConnLabelingScheme.correct_of_connected {G : SimpleGraph V} {U : Finset V} {f : ℕ}
    (scheme : SteinerConnLabelingScheme G U f)
    (hU : ∀ u₁ ∈ U, ∀ u₂ ∈ U, G.Reachable u₁ u₂)
    (h0 : scheme.query 0 = false)
    (F : Finset V) (hF : F.card ≤ f) :
    scheme.query (F.val.map scheme.label) = true ↔ IsSteinerCut G U F := by
  by_cases hne : F.Nonempty
  · exact scheme.correct F hne hF
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Finset.empty_val, Multiset.map_zero, h0, Bool.false_eq_true, false_iff]
    rintro ⟨w₁, hw₁, _, w₂, hw₂, _, hnr⟩
    exact hnr (reachableAvoid_empty_iff.mpr (hU w₁ hw₁ w₂ hw₂))

/-! ### Unconditional Non-Vacuity Inhabitant of `STConnLabelingScheme` -/

/-- Encodes the full adjacency matrix of a graph on `Fin n` as an `n * n`-bit vector. -/
private def encodeAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  (List.finRange n).flatMap fun u ↦ (List.finRange n).map fun v ↦ decide (G.Adj u v)

private theorem length_encodeAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (encodeAdjMatrix G).length = n * n := by
  simp [encodeAdjMatrix, List.length_flatMap, List.map_const']

private theorem getElem_encodeAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    (encodeAdjMatrix G)[u.val * n + v.val]? = some (decide (G.Adj u v)) := by
  have h1 : ∀ (l : List (Fin n)) (u : Fin n) (k : ℕ),
      l[k]? = some u →
      (l.flatMap fun x ↦ (List.finRange n).map fun y ↦ decide (G.Adj x y))[k * n + v.val]? =
        some (decide (G.Adj u v)) := by
    intro l
    induction l with
    | nil =>
      intro u k hk
      simp at hk
    | cons a l ih =>
      intro u k hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        rcases hk with rfl
        simp only [List.flatMap_cons, zero_mul, zero_add]
        have hlt : v.val < ((List.finRange n).map fun y ↦ decide (G.Adj a y)).length := by
          simp
        rw [List.getElem?_append_left hlt]
        simp
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        simp only [List.flatMap_cons]
        have hlen : ((List.finRange n).map fun y ↦ decide (G.Adj a y)).length = n := by simp
        have hge : n ≤ (k + 1) * n + v.val := by
          have : (k + 1) * n = k * n + n := by ring
          omega
        rw [List.getElem?_append_right (by omega), hlen]
        have hsub : (k + 1) * n + v.val - n = k * n + v.val := by
          have : (k + 1) * n = k * n + n := by ring
          omega
        rw [hsub]
        exact ih u k hk
  have hu : (List.finRange n)[u.val]? = some u := by
    simp
  exact h1 (List.finRange n) u u.val hu

/-- Decodes a graph on `Fin n` from its `n * n`-bit adjacency matrix encoding. -/
private def decodeAdjMatrix (n : ℕ) (bits : List Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ bits[u.val * n + v.val]? = some true ∧ bits[v.val * n + u.val]? = some true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem decodeAdjMatrix_encodeAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    decodeAdjMatrix n (encodeAdjMatrix G) = G := by
  ext u v
  simp only [decodeAdjMatrix, getElem_encodeAdjMatrix, Option.some.injEq, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨G.ne_of_adj h, h, h.symm⟩⟩

/-- Unconditional baseline `STConnLabelingScheme` on any finite graph `G : SimpleGraph (Fin n)`
storing each vertex's identifier together with the adjacency matrix of `G`. This witnesses
non-vacuity of all black-box reductions on arbitrary graphs and fault bounds. -/
noncomputable def trivialSTConnScheme {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : ℕ) : STConnLabelingScheme G f where
  label v := encodeNatSelf v.val ++ encodeAdjMatrix G
  query ls lt mf := by
    classical
    exact match decodeNatSelf ls, decodeNatSelf lt with
    | some (sv, adjBits), some (tv, _) =>
      if hs : sv < n then
        if ht : tv < n then
          let H := decodeAdjMatrix n adjBits
          let F : Finset (Fin n) := Finset.univ.filter fun x ↦
            ∃ lb ∈ mf, (decodeNatSelf lb).map Prod.fst = some x.val
          decide (ReachableAvoid H F ⟨sv, hs⟩ ⟨tv, ht⟩)
        else false
      else false
    | _, _ => false
  maxLen := 2 * Nat.log 2 n + 3 + n * n
  label_length_le v := by
    simp only [List.length_append, length_encodeNatSelf, length_encodeAdjMatrix]
    have hlog : Nat.log 2 v.val ≤ Nat.log 2 n := Nat.log_mono_right (le_of_lt v.isLt)
    omega
  correct F _ s t _ _ := by
    classical
    simp only [decodeNatSelf_encodeNatSelf_append, s.isLt, t.isLt, ↓reduceDIte,
      decodeAdjMatrix_encodeAdjMatrix, decide_eq_true_eq]
    have hFeq : (Finset.univ.filter fun x : Fin n ↦
        ∃ lb ∈ F.val.map (fun v ↦ encodeNatSelf v.val ++ encodeAdjMatrix G),
          (decodeNatSelf lb).map Prod.fst = some x.val) = F := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_map]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hdec⟩
        rw [decodeNatSelf_encodeNatSelf_append] at hdec
        simp only [Option.map_some, Option.some.injEq] at hdec
        have hxy : y = x := Fin.ext hdec
        subst hxy
        exact hy
      · intro hx
        refine ⟨encodeNatSelf x.val ++ encodeAdjMatrix G, ⟨x, hx, rfl⟩, ?_⟩
        rw [decodeNatSelf_encodeNatSelf_append]
        rfl
    rw [hFeq]

end LabelingSchemes

end Papers.arxiv_2506_23215

end
