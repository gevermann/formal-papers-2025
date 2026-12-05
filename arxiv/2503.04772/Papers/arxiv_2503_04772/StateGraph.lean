module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Yin, Jing Gao, "Generating Millions
   Of Lean Theorems With Proofs By Exploring State Transition Graphs", arXiv:2503.04772,
   https://arxiv.org/abs/2503.04772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# Lean State Transition Graphs, Provability, and Optimal Proofs

This module formalizes the state transition graph model from Sections 1, 3.1, 3.2, and 3.4 of
Yin and Gao, *Generating Millions Of Lean Theorems With Proofs By Exploring State Transition
Graphs* (`arXiv:2503.04772`, `main.tex` lines 64, 143–231,
248–258, 313).

## Main definitions

- `ProofStateGraph`: a labelled transition system (`Cslib.LTS State Tactic`) equipped with a
  terminal `ProofFinished` predicate and a tactic length measure.
- `ProofStateGraph.CollapsedNode` and `ProofStateGraph.collapsedLTS`: the quotient graph
  identifying all `ProofFinished` nodes into a single terminal node (`main.tex:254`).
- `ProofStateGraph.HasProof`, `ProofStateGraph.IsProvable`, `ProofStateGraph.proofDistance`,
  and `ProofStateGraph.InDataset`: proof paths, provable states, tactic-count distance, and
  depth-bounded dataset membership (`leanNavigatorMaxDepth = 8`, `main.tex:254, 313`).
- `ProofStateGraph.proofKey` and `ProofStateGraph.IsOptimalProof`: lexicographic proof
  selection minimizing tactic count first and total tactic string length second (`main.tex:254`).

## Main results

- `ProofStateGraph.hasProof_iff_collapsed_mtr` and `ProofStateGraph.isProvable_iff_collapsed`:
  collapsing all `ProofFinished` nodes preserves proof traces and provability bijectively.
- `ProofStateGraph.proofDistance_lt_top_iff_isProvable` and
  `ProofStateGraph.inDataset_iff_proofDistance_le`: exact `ℕ∞` distance characterizations.
- `ProofStateGraph.exists_isOptimalProof` and `ProofStateGraph.isOptimalProof_suffix`: every
  provable state admits a lexicographically optimal proof, and every suffix of an optimal proof
  is optimal for its intermediate state.
-/

public section

namespace Papers.arxiv_2503_04772

universe u v

/-- The maximum tactic distance (`8`) from `ProofFinished` included in the LeanNavigator
dataset (`main.tex:313`). -/
@[expose] def leanNavigatorMaxDepth : ℕ := 8

/-- Explicit value of `leanNavigatorMaxDepth`. -/
theorem leanNavigatorMaxDepth_eq : leanNavigatorMaxDepth = 8 := rfl

/-- A Lean proof state transition graph (§1 `main.tex:64`, §3.4 `main.tex:252–254`): a
`Cslib.LTS` whose nodes are proof states and whose edge labels are tactics, together with a
set of terminal `ProofFinished` nodes and a tactic length function used for tie-breaking among
equal-length proofs. -/
@[ext]
structure ProofStateGraph (State : Type u) (Tactic : Type v) where
  /-- The underlying labelled transition system of proof states and tactics. -/
  lts : Cslib.LTS State Tactic
  /-- Set of `ProofFinished` nodes (`main.tex:254`). -/
  finishedStates : Set State
  /-- `ProofFinished` nodes have no outgoing tactic transitions (`main.tex:254, 301`). -/
  finished_terminal : ∀ s ∈ finishedStates, lts.IsTerminal s
  /-- Length (e.g., string length) of a tactic for shortest-proof tie-breaking
  (`main.tex:254`). -/
  tacticLen : Tactic → ℕ

namespace ProofStateGraph

variable {State : Type u} {Tactic : Type v} (G : ProofStateGraph State Tactic)

/-- Predicate asserting that `s` is a `ProofFinished` node (`main.tex:254`). -/
def isFinished (s : State) : Prop :=
  s ∈ G.finishedStates

/-- Membership characterization for `G.isFinished`. -/
theorem isFinished_iff {s : State} : G.isFinished s ↔ s ∈ G.finishedStates := by rfl

/-- A list of tactics `π` is a proof of state `s` if executing `π` transitions `s` to a
`ProofFinished` node (`main.tex:64, 254`). -/
def HasProof (s : State) (π : List Tactic) : Prop :=
  ∃ s', G.lts.MTr s π s' ∧ G.isFinished s'

/-- A state `s` is provable if some `ProofFinished` node is reachable from `s`
(`main.tex:254`). -/
def IsProvable (s : State) : Prop :=
  ∃ π, G.HasProof s π

/-- A state `s` has a proof within `k` tactics (`main.tex:313`). -/
def HasProofWithin (k : ℕ) (s : State) : Prop :=
  ∃ π, G.HasProof s π ∧ π.length ≤ k

/-- Dataset membership at depth bound `k`: states with a proof of at most `k` tactics
(`main.tex:313`, instantiated at `k = leanNavigatorMaxDepth = 8`). -/
def InDataset (k : ℕ) (s : State) : Prop :=
  G.HasProofWithin k s

/-- The minimum tactic count required to reach a `ProofFinished` node from `s`, taking value
`⊤` when `s` is not provable (`main.tex:254, 313`). -/
noncomputable def proofDistance (s : State) : ℕ∞ :=
  ⨅ (π : List Tactic) (_ : G.HasProof s π), (π.length : ℕ∞)

/-- Total length (sum of `tacticLen`) of the tactics in a proof (`main.tex:254`). -/
@[expose] def proofTotalLen (π : List Tactic) : ℕ :=
  (π.map G.tacticLen).sum

/-- Lexicographic key `(number of tactics, total tactic string length)` used to select the
canonical shortest proof (`main.tex:254`). -/
@[expose] def proofKey (π : List Tactic) : ℕ ×ₗ ℕ :=
  toLex (π.length, G.proofTotalLen π)

/-- A proof `π` of `s` is optimal if it minimizes the number of tactics and breaks ties by
minimizing total tactic string length (`main.tex:254`). -/
def IsOptimalProof (s : State) (π : List Tactic) : Prop :=
  G.HasProof s π ∧ ∀ π', G.HasProof s π' → G.proofKey π ≤ G.proofKey π'

/-! ### Basic proof-path and provability API -/

/-- Characterization of `HasProof` in terms of multistep transitions to a finished node. -/
theorem hasProof_iff {s : State} {π : List Tactic} :
    G.HasProof s π ↔ ∃ s', G.lts.MTr s π s' ∧ G.isFinished s' := by rfl

/-- Characterization of `IsProvable` in terms of the existence of a valid proof. -/
theorem isProvable_iff {s : State} : G.IsProvable s ↔ ∃ π, G.HasProof s π := by rfl

/-- Characterization of `HasProofWithin` in terms of a proof of bounded length. -/
theorem hasProofWithin_iff {k : ℕ} {s : State} :
    G.HasProofWithin k s ↔ ∃ π, G.HasProof s π ∧ π.length ≤ k := by rfl

/-- Characterization of `InDataset` in terms of `HasProofWithin`. -/
theorem inDataset_iff {k : ℕ} {s : State} :
    G.InDataset k s ↔ G.HasProofWithin k s := by rfl

/-- Characterization of `IsOptimalProof` via lexicographic key minimality. -/
theorem isOptimalProof_iff {s : State} {π : List Tactic} :
    G.IsOptimalProof s π ↔
      G.HasProof s π ∧ ∀ π', G.HasProof s π' → G.proofKey π ≤ G.proofKey π' := by rfl

/-- Lower-bound characterization for `G.proofDistance s`. -/
theorem le_proofDistance_iff {d : ℕ∞} {s : State} :
    d ≤ G.proofDistance s ↔ ∀ π, G.HasProof s π → d ≤ (π.length : ℕ∞) := by
  simp only [proofDistance, le_iInf_iff]

/-- `HasProof` holds for the empty tactic list if and only if `s` is already finished. -/
@[simp]
theorem hasProof_nil_iff {s : State} : G.HasProof s [] ↔ G.isFinished s := by
  constructor
  · rintro ⟨s', hmtr, hfin⟩
    rw [Cslib.LTS.MTr.nil_eq G.lts hmtr]
    exact hfin
  · intro hfin
    exact ⟨s, .refl, hfin⟩

/-- If `s` is finished, then only the empty tactic sequence proves `s`. -/
theorem eq_nil_of_isFinished_of_hasProof {s : State} {π : List Tactic}
    (hfin : G.isFinished s) (hπ : G.HasProof s π) : π = [] := by
  rcases hπ with ⟨s', hmtr, _⟩
  cases hmtr with
  | refl => rfl
  | stepL htr _ => exact False.elim (G.finished_terminal s hfin _ _ htr)

/-- Any `ProofFinished` state is provable via the empty tactic sequence. -/
theorem isProvable_of_isFinished {s : State} (hfin : G.isFinished s) : G.IsProvable s :=
  ⟨[], G.hasProof_nil_iff.mpr hfin⟩

/-- Prepending a valid tactic edge extends a proof of the target state to the source state. -/
theorem hasProof_cons {s s' : State} {t : Tactic} {π : List Tactic}
    (htr : G.lts.Tr s t s') (hπ : G.HasProof s' π) : G.HasProof s (t :: π) := by
  rcases hπ with ⟨sf, hmtr, hfin⟩
  exact ⟨sf, .stepL htr hmtr, hfin⟩

/-- Decomposing a non-empty proof into its first tactic step and remaining proof. -/
theorem hasProof_cons_iff {s : State} {t : Tactic} {π : List Tactic} :
    G.HasProof s (t :: π) ↔ ∃ s', G.lts.Tr s t s' ∧ G.HasProof s' π := by
  constructor
  · rintro ⟨sf, hmtr, hfin⟩
    rw [Cslib.LTS.MTr.cons_iff] at hmtr
    rcases hmtr with ⟨s', htr, hmtr'⟩
    exact ⟨s', htr, sf, hmtr', hfin⟩
  · rintro ⟨s', htr, hπ⟩
    exact G.hasProof_cons htr hπ

/-- Prepending a multistep path extends a proof of the target state to the source state. -/
theorem hasProof_append {s₁ s₂ : State} {π₁ π₂ : List Tactic}
    (hmtr : G.lts.MTr s₁ π₁ s₂) (hπ : G.HasProof s₂ π₂) : G.HasProof s₁ (π₁ ++ π₂) := by
  rcases hπ with ⟨sf, hmtr₂, hfin⟩
  exact ⟨sf, hmtr.comp G.lts hmtr₂, hfin⟩

/-- Provability is closed backward along single tactic transitions. -/
theorem isProvable_of_tr {s s' : State} {t : Tactic}
    (htr : G.lts.Tr s t s') (hprov : G.IsProvable s') : G.IsProvable s := by
  rcases hprov with ⟨π, hπ⟩
  exact ⟨t :: π, G.hasProof_cons htr hπ⟩

/-- Provability is closed backward along multistep paths (`main.tex:64, 254`). -/
theorem isProvable_of_mtr {s₁ s₂ : State} {π : List Tactic}
    (hmtr : G.lts.MTr s₁ π s₂) (hprov : G.IsProvable s₂) : G.IsProvable s₁ := by
  rcases hprov with ⟨π₂, hπ₂⟩
  exact ⟨π ++ π₂, G.hasProof_append hmtr hπ₂⟩

/-- Reverse-step theorem generation (§3.2 Examples 1 & 2, `main.tex:197–231`): if a new state
`s` can return to a provable state `s₀` via tactic sequence `πBack`, then `s` is provable by
concatenating `πBack` with any proof of `s₀`. -/
theorem hasProof_of_return_path {s₀ s : State} {πBack π₀ : List Tactic}
    (hback : G.lts.MTr s πBack s₀) (hπ₀ : G.HasProof s₀ π₀) :
    G.HasProof s (πBack ++ π₀) :=
  G.hasProof_append hback hπ₀

/-! ### Collapsing all `ProofFinished` nodes into a single node (`main.tex:254`) -/

/-- The vertex type obtained by collapsing all `ProofFinished` nodes of `G` into a single
distinguished node `proofFinished` (`main.tex:254`). -/
inductive CollapsedNode (G : ProofStateGraph State Tactic) : Type u where
  /-- A non-finished proof state together with the proof that it is not finished. -/
  | openState (s : State) (hnf : ¬ G.isFinished s) : CollapsedNode G
  /-- The single collapsed `ProofFinished` node. -/
  | proofFinished : CollapsedNode G

/-- Quotient projection mapping every finished state to `proofFinished` and every non-finished
state to itself (`main.tex:254`). -/
noncomputable def collapseMap (s : State) : CollapsedNode G := by
  classical
  exact if h : G.isFinished s then .proofFinished else .openState s h

/-- `collapseMap` sends finished states to `proofFinished`. -/
theorem collapseMap_eq_proofFinished_iff {s : State} :
    G.collapseMap s = .proofFinished ↔ G.isFinished s := by
  classical
  simp only [collapseMap]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hc ↦ (by cases hc), fun hf ↦ False.elim (h hf)⟩

/-- `collapseMap` preserves non-finished states verbatim. -/
theorem collapseMap_of_not_isFinished {s : State} (hnf : ¬ G.isFinished s) :
    G.collapseMap s = .openState s hnf := by
  classical
  simp only [collapseMap, hnf, ↓reduceDIte]

/-- The collapsed labelled transition system over `CollapsedNode G`, where transitions into any
`ProofFinished` state redirect to the unique `proofFinished` node (`main.tex:254`). -/
def collapsedLTS : Cslib.LTS (CollapsedNode G) Tactic where
  Tr u t v :=
    match u, v with
    | .openState s _, .openState s' _ => G.lts.Tr s t s'
    | .openState s _, .proofFinished => ∃ s', G.lts.Tr s t s' ∧ G.isFinished s'
    | .proofFinished, _ => False

/-- The single collapsed `proofFinished` node is terminal in `G.collapsedLTS`. -/
theorem collapsedLTS_isTerminal_proofFinished :
    G.collapsedLTS.IsTerminal .proofFinished := by
  intro t v htr
  exact htr

/-- A transition in `G` projects to a transition in `G.collapsedLTS`. -/
theorem collapsedLTS_tr_of_tr {s s' : State} {t : Tactic} (htr : G.lts.Tr s t s') :
    G.collapsedLTS.Tr (G.collapseMap s) t (G.collapseMap s') := by
  have hnf : ¬ G.isFinished s := fun hf ↦ G.finished_terminal s hf t s' htr
  rw [G.collapseMap_of_not_isFinished hnf]
  classical
  by_cases hf' : G.isFinished s'
  · rw [G.collapseMap_eq_proofFinished_iff.mpr hf']
    exact ⟨s', htr, hf'⟩
  · rw [G.collapseMap_of_not_isFinished hf']
    exact htr

private theorem collapsed_mtr_of_hasProof {s : State} {π : List Tactic}
    (hπ : G.HasProof s π) : G.collapsedLTS.MTr (G.collapseMap s) π .proofFinished := by
  rcases hπ with ⟨sf, hmtr, hfin⟩
  induction hmtr with
  | refl =>
    rw [G.collapseMap_eq_proofFinished_iff.mpr hfin]
    exact .refl
  | stepL htr _ ih =>
    exact .stepL (G.collapsedLTS_tr_of_tr htr) (ih hfin)

private theorem hasProof_of_collapsed_mtr_aux {u : CollapsedNode G} {π : List Tactic}
    (hmtr : G.collapsedLTS.MTr u π .proofFinished) :
    ∀ s, G.collapseMap s = u → G.HasProof s π := by
  generalize hv : CollapsedNode.proofFinished = v at hmtr
  induction hmtr with
  | refl =>
    intro s hs
    subst hv
    exact G.hasProof_nil_iff.mpr (G.collapseMap_eq_proofFinished_iff.mp hs)
  | @stepL u₁ t u₂ π' u₃ htr hmtr' ih =>
    subst hv
    intro s hs
    cases u₁ with
    | proofFinished => exact False.elim htr
    | openState s₁ hnf₁ =>
      have hs_eq : s = s₁ := by
        by_cases hf : G.isFinished s
        · rw [G.collapseMap_eq_proofFinished_iff.mpr hf] at hs
          cases hs
        · rw [G.collapseMap_of_not_isFinished hf] at hs
          cases hs
          rfl
      subst hs_eq
      cases u₂ with
      | openState s₂ hnf₂ =>
        have hπ' := ih rfl s₂ (G.collapseMap_of_not_isFinished hnf₂)
        exact G.hasProof_cons htr hπ'
      | proofFinished =>
        rcases htr with ⟨s₂, htr₂, hfin₂⟩
        cases hmtr' with
        | refl => exact ⟨s₂, Cslib.LTS.MTr.single G.lts htr₂, hfin₂⟩
        | stepL hbad _ => exact False.elim hbad

/-- Collapsing all `ProofFinished` nodes into a single terminal node preserves the exact set of
proof tactic sequences of every state (`main.tex:254`). -/
theorem hasProof_iff_collapsed_mtr {s : State} {π : List Tactic} :
    G.HasProof s π ↔ G.collapsedLTS.MTr (G.collapseMap s) π .proofFinished :=
  ⟨G.collapsed_mtr_of_hasProof, fun h ↦ G.hasProof_of_collapsed_mtr_aux h s rfl⟩

/-- A state is provable in `G` if and only if the unique `proofFinished` node is reachable from
its collapsed image in `G.collapsedLTS` (`main.tex:254`). -/
theorem isProvable_iff_collapsed_canReach {s : State} :
    G.IsProvable s ↔ G.collapsedLTS.CanReach (G.collapseMap s) .proofFinished := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π, G.hasProof_iff_collapsed_mtr.mp hπ⟩
  · rintro ⟨π, hmtr⟩
    exact ⟨π, G.hasProof_iff_collapsed_mtr.mpr hmtr⟩

/-! ### `ℕ∞` proof distance and depth-bounded dataset (`main.tex:254, 313`) -/

/-- Any proof `π` of `s` upper-bounds `G.proofDistance s`. -/
theorem proofDistance_le_length {s : State} {π : List Tactic} (hπ : G.HasProof s π) :
    G.proofDistance s ≤ (π.length : ℕ∞) :=
  iInf₂_le π hπ

/-- `ProofFinished` states have proof distance `0`. -/
theorem proofDistance_eq_zero_of_isFinished {s : State} (hfin : G.isFinished s) :
    G.proofDistance s = 0 :=
  le_antisymm (G.proofDistance_le_length (G.hasProof_nil_iff.mpr hfin)) zero_le

/-- A state has proof distance `0` if and only if it is `ProofFinished`. -/
theorem proofDistance_eq_zero_iff {s : State} : G.proofDistance s = 0 ↔ G.isFinished s := by
  constructor
  · intro h0
    have hlt : G.proofDistance s < (1 : ℕ∞) := by rw [h0]; exact zero_lt_one
    rw [proofDistance, iInf_lt_iff] at hlt
    rcases hlt with ⟨π, hlt⟩
    rw [iInf_lt_iff] at hlt
    rcases hlt with ⟨hπ, hlen⟩
    have hlen0 : π.length = 0 := by
      have : π.length < 1 := Nat.cast_lt.mp hlen
      omega
    rw [List.length_eq_zero_iff.mp hlen0] at hπ
    exact G.hasProof_nil_iff.mp hπ
  · exact G.proofDistance_eq_zero_of_isFinished

/-- A state is provable if and only if its proof distance is finite (`< ⊤`). -/
theorem proofDistance_lt_top_iff_isProvable {s : State} :
    G.proofDistance s < ⊤ ↔ G.IsProvable s := by
  constructor
  · intro hlt
    rw [proofDistance, iInf_lt_iff] at hlt
    rcases hlt with ⟨π, hlt⟩
    rw [iInf_lt_iff] at hlt
    exact ⟨π, hlt.1⟩
  · rintro ⟨π, hπ⟩
    exact lt_of_le_of_lt (G.proofDistance_le_length hπ) (WithTop.coe_lt_top π.length)

/-- A state has a proof within `k` tactics if and only if `G.proofDistance s ≤ k`. -/
theorem hasProofWithin_iff_proofDistance_le {k : ℕ} {s : State} :
    G.HasProofWithin k s ↔ G.proofDistance s ≤ (k : ℕ∞) := by
  constructor
  · rintro ⟨π, hπ, hlen⟩
    exact le_trans (G.proofDistance_le_length hπ) (Nat.cast_le.mpr hlen)
  · intro hle
    have hlt : G.proofDistance s < ((k + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    rw [proofDistance, iInf_lt_iff] at hlt
    rcases hlt with ⟨π, hlt⟩
    rw [iInf_lt_iff] at hlt
    rcases hlt with ⟨hπ, hlen⟩
    have hlen' : π.length < k + 1 := Nat.cast_lt.mp hlen
    exact ⟨π, hπ, Nat.lt_succ_iff.mp hlen'⟩

/-- Dataset membership at depth `k` is equivalent to having proof distance at most `k`
(`main.tex:313`). -/
theorem inDataset_iff_proofDistance_le {k : ℕ} {s : State} :
    G.InDataset k s ↔ G.proofDistance s ≤ (k : ℕ∞) :=
  G.hasProofWithin_iff_proofDistance_le

/-- Depth-bounded dataset membership is monotone in the depth bound `k`. -/
@[gcongr]
theorem inDataset_mono {k₁ k₂ : ℕ} {s : State} (hk : k₁ ≤ k₂) (hs : G.InDataset k₁ s) :
    G.InDataset k₂ s := by
  rcases hs with ⟨π, hπ, hlen⟩
  exact ⟨π, hπ, le_trans hlen hk⟩

/-- Every state in the depth-`k` dataset is provable. -/
theorem isProvable_of_inDataset {k : ℕ} {s : State} (hs : G.InDataset k s) : G.IsProvable s := by
  rcases hs with ⟨π, hπ, _⟩
  exact ⟨π, hπ⟩

/-- One-step triangle inequality for proof distance along a tactic edge. -/
theorem proofDistance_le_succ_of_tr {s s' : State} {t : Tactic} (htr : G.lts.Tr s t s') :
    G.proofDistance s ≤ G.proofDistance s' + 1 := by
  by_cases hprov : G.IsProvable s'
  · have hfin : G.proofDistance s' ≠ ⊤ :=
      ne_of_lt (G.proofDistance_lt_top_iff_isProvable.mpr hprov)
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hfin
    change G.proofDistance s' = (n : ℕ∞) at hn
    obtain ⟨π, hπ, hlen⟩ := G.hasProofWithin_iff_proofDistance_le.mpr (le_of_eq hn)
    have hle : G.proofDistance s ≤ ((t :: π).length : ℕ∞) :=
      G.proofDistance_le_length (G.hasProof_cons htr hπ)
    rw [hn]
    calc G.proofDistance s ≤ ((π.length + 1 : ℕ) : ℕ∞) := by simpa using hle
      _ ≤ ((n + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.add_le_add_right hlen 1)
      _ = (n : ℕ∞) + 1 := by simp
  · have htop : G.proofDistance s' = ⊤ :=
      top_unique (le_of_not_gt fun hlt ↦ hprov (G.proofDistance_lt_top_iff_isProvable.mp hlt))
    rw [htop]
    simp

/-! ### Lexicographic shortest-proof selection (`main.tex:254`) -/

/-- `proofTotalLen` of the empty proof is `0`. -/
@[simp]
theorem proofTotalLen_nil : G.proofTotalLen [] = 0 := rfl

/-- `proofTotalLen` is additive across `cons`. -/
@[simp]
theorem proofTotalLen_cons (t : Tactic) (π : List Tactic) :
    G.proofTotalLen (t :: π) = G.tacticLen t + G.proofTotalLen π := rfl

/-- `proofTotalLen` is additive across list concatenation. -/
@[simp]
theorem proofTotalLen_append (π₁ π₂ : List Tactic) :
    G.proofTotalLen (π₁ ++ π₂) = G.proofTotalLen π₁ + G.proofTotalLen π₂ := by
  simp only [proofTotalLen, List.map_append, List.sum_append]

/-- Lexicographic comparison characterization for `G.proofKey`. -/
theorem proofKey_le_iff {π₁ π₂ : List Tactic} :
    G.proofKey π₁ ≤ G.proofKey π₂ ↔
      π₁.length < π₂.length ∨ π₁.length = π₂.length ∧ G.proofTotalLen π₁ ≤ G.proofTotalLen π₂ := by
  rw [proofKey, proofKey, Prod.Lex.toLex_le_toLex]

/-- Every provable state admits a lexicographically optimal proof: minimum number of tactics,
breaking ties by minimum total tactic string length (`main.tex:254`). -/
theorem exists_isOptimalProof {s : State} (hprov : G.IsProvable s) :
    ∃ π, G.IsOptimalProof s π := by
  classical
  have hlenEx : ∃ n : ℕ, ∃ π, G.HasProof s π ∧ π.length = n := by
    rcases hprov with ⟨π, hπ⟩
    exact ⟨π.length, π, hπ, rfl⟩
  let minLen := Nat.find hlenEx
  have hminLen : ∃ π, G.HasProof s π ∧ π.length = minLen := Nat.find_spec hlenEx
  have htotEx : ∃ w : ℕ, ∃ π, G.HasProof s π ∧ π.length = minLen ∧ G.proofTotalLen π = w := by
    rcases hminLen with ⟨π, hπ, hl⟩
    exact ⟨G.proofTotalLen π, π, hπ, hl, rfl⟩
  let minTot := Nat.find htotEx
  rcases Nat.find_spec htotEx with ⟨π, hπ, hlen, htot⟩
  refine ⟨π, hπ, fun π' hπ' ↦ ?_⟩
  rw [proofKey, proofKey, Prod.Lex.toLex_le_toLex]
  have hleLen : minLen ≤ π'.length := Nat.find_min' hlenEx ⟨π', hπ', rfl⟩
  rcases lt_or_eq_of_le hleLen with hlt | heq
  · left; exact hlen ▸ hlt
  · right
    refine ⟨hlen.trans heq, ?_⟩
    rw [htot]
    exact Nat.find_min' htotEx ⟨π', hπ', heq.symm, rfl⟩

/-- Any optimal proof achieves `G.proofDistance s` as its tactic count. -/
theorem isOptimalProof_length_eq_proofDistance {s : State} {π : List Tactic}
    (hopt : G.IsOptimalProof s π) : (π.length : ℕ∞) = G.proofDistance s := by
  apply le_antisymm
  · refine le_iInf₂ fun π' hπ' ↦ Nat.cast_le.mpr ?_
    have hkey := Prod.Lex.toLex_le_toLex.mp (hopt.2 π' hπ')
    rcases hkey with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · exact G.proofDistance_le_length hopt.1

/-- Among all proofs of minimum tactic count, an optimal proof minimizes total tactic string
length (`main.tex:254`). -/
theorem isOptimalProof_totalLen_le {s : State} {π π' : List Tactic}
    (hopt : G.IsOptimalProof s π) (hπ' : G.HasProof s π') (hlen : π'.length = π.length) :
    G.proofTotalLen π ≤ G.proofTotalLen π' := by
  have hkey := Prod.Lex.toLex_le_toLex.mp (hopt.2 π' hπ')
  rcases hkey with hlt | ⟨_, hle⟩
  · omega
  · exact hle

/-- Any two optimal proofs of the same state have the same tactic count and the same total
tactic string length. -/
theorem isOptimalProof_eq_key {s : State} {π₁ π₂ : List Tactic}
    (h₁ : G.IsOptimalProof s π₁) (h₂ : G.IsOptimalProof s π₂) :
    π₁.length = π₂.length ∧ G.proofTotalLen π₁ = G.proofTotalLen π₂ := by
  have hk : G.proofKey π₁ = G.proofKey π₂ := le_antisymm (h₁.2 π₂ h₂.1) (h₂.2 π₁ h₁.1)
  have hp : (π₁.length, G.proofTotalLen π₁) = (π₂.length, G.proofTotalLen π₂) :=
    toLex.injective hk
  exact Prod.mk.inj hp

/-- Bellman optimality principle for lexicographic shortest proofs: if `t :: π` is an optimal
proof of `s` starting with transition `s --[t]--> s'`, then `π` is an optimal proof of `s'`. -/
theorem isOptimalProof_suffix {s s' : State} {t : Tactic} {π : List Tactic}
    (hopt : G.IsOptimalProof s (t :: π)) (htr : G.lts.Tr s t s') (hπ : G.HasProof s' π) :
    G.IsOptimalProof s' π := by
  refine ⟨hπ, fun π' hπ' ↦ ?_⟩
  have hkey := Prod.Lex.toLex_le_toLex.mp (hopt.2 (t :: π') (G.hasProof_cons htr hπ'))
  rw [proofKey, proofKey, Prod.Lex.toLex_le_toLex]
  simp only [List.length_cons, proofTotalLen_cons] at hkey
  rcases hkey with hlt | ⟨heq, hle⟩
  · left; omega
  · right; constructor <;> omega

/-- An optimal proof `π` of `s` decides depth-`k` dataset membership directly via
`π.length ≤ k` (`main.tex:313`). -/
theorem isOptimalProof_inDataset_iff {k : ℕ} {s : State} {π : List Tactic}
    (hopt : G.IsOptimalProof s π) : G.InDataset k s ↔ π.length ≤ k := by
  rw [G.inDataset_iff_proofDistance_le, ← G.isOptimalProof_length_eq_proofDistance hopt]
  exact Nat.cast_le

end ProofStateGraph

end Papers.arxiv_2503_04772
