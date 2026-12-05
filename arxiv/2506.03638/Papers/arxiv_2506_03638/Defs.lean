module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, J B Krishnashree,
   Girija Limaye, Meghana Nasre, "Stability Notions for Hospital Residents with Sizes",
   arXiv:2506.03638, https://arxiv.org/abs/2506.03638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.StableMatching.ManyToOne
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Hospital Residents with Sizes (HRS): Core Definitions and Examples

This module formalizes Section 1 (*Notation and problem definition*) of
Balasundaram, Krishnashree, Limaye, and Nasre, *Stability Notions for Hospital Residents with
Sizes* (`arXiv:2506.03638`), building directly on the upstream many-to-one matching carrier
`Cslib.Algorithms.Lean.StableMatching.ManyToOneMatching` and `ManyToOneInstance`.

## Main definitions

* `Papers.arxiv_2506_03638.HRSInstance`: a Hospital Residents with Sizes instance with strict,
  mutually acceptable preference lists, positive integral agent sizes, and positive integral
  hospital capacities.
* `Papers.arxiv_2506_03638.HRSMatching`: alias for
  `Cslib.Algorithms.Lean.StableMatching.ManyToOneMatching`.
* `Papers.arxiv_2506_03638.HRSInstance.occupancy`,
  `Papers.arxiv_2506_03638.HRSInstance.totalOccupancy`,
  `Papers.arxiv_2506_03638.HRSInstance.IsMatching`,
  `Papers.arxiv_2506_03638.HRSInstance.IsAgentPerfect`: occupancy, feasibility, and
  $\mathcal{A}$-perfectness.
* `Papers.arxiv_2506_03638.HRSInstance.IsBlockingPair`,
  `Papers.arxiv_2506_03638.HRSInstance.IsStable`: blocking pairs (`def:bp`) and stable matchings.
* `Papers.arxiv_2506_03638.HRSInstance.IsOccupancyBlockingPair`,
  `Papers.arxiv_2506_03638.HRSInstance.IsOccupancyStable`: occupancy-blocking pairs
  (`deF:stronger_bp`) and occupancy-stable matchings (`def:weak_stable`).
* `Papers.arxiv_2506_03638.OrderedUniformPartition`,
  `Papers.arxiv_2506_03638.HRSInstance.IsGeneralizedMasterList`: ordered equal-size agent
  partitions and generalized master lists on agents.

## Main results

* `Papers.arxiv_2506_03638.HRSInstance.isStable_iff_manyToOne`: when all agents have unit size,
  HRS stability coincides with `ManyToOneInstance.IsStable`.
* `Papers.arxiv_2506_03638.HRSInstance.IsStable.isOccupancyStable`: every stable matching is
  occupancy-stable.
* `Papers.arxiv_2506_03638.fig1_not_exists_isStable`,
  `Papers.arxiv_2506_03638.fig1_not_isGeneralizedMasterList`,
  `Papers.arxiv_2506_03638.fig1_occStable`: verification of the counterexample in Figure 1
  (`fig:ex1`) and its occupancy-stable matching.
* `Papers.arxiv_2506_03638.fig2_isGeneralizedMasterList`: verification of the generalized
  master list example in Figure 2 (`fig:ex2`).
-/

public section

namespace Papers.arxiv_2506_03638

open Cslib.Algorithms.Lean.StableMatching

/-- A many-to-one matching in an HRS instance assigns each agent to at most one hospital.
Directly reuses `Cslib.Algorithms.Lean.StableMatching.ManyToOneMatching`. -/
public abbrev HRSMatching (m n : ℕ) := ManyToOneMatching m n

/-- A **Hospital Residents with Sizes (HRS)** instance with `m` agents (`Fin m`) and `n` hospitals
(`Fin n`). Each agent `a` has a strictly ordered list `agentPref a` of acceptable hospitals and a
positive integer size `agentSize a`; each hospital `h` has a strictly ordered list `hospPref h` of
acceptable agents and a positive integer capacity `hospCap h`. Acceptability is mutual. -/
@[ext]
structure HRSInstance (m n : ℕ) where
  /-- Strict preference list of acceptable hospitals for each agent, most to least preferred. -/
  agentPref : Fin m → List (Fin n)
  /-- Strict preference list of acceptable agents for each hospital, most to least preferred. -/
  hospPref : Fin n → List (Fin m)
  /-- Integral size `s(a)` of each agent `a`. -/
  agentSize : Fin m → ℕ
  /-- Integral capacity `q(h)` of each hospital `h`. -/
  hospCap : Fin n → ℕ
  /-- Every agent has positive size (`s(a) ≥ 1`). -/
  agentSize_pos : ∀ a, 0 < agentSize a
  /-- Every hospital has positive capacity (`q(h) ≥ 1`). -/
  hospCap_pos : ∀ h, 0 < hospCap h
  /-- Agent preference lists are strict (no duplicate hospitals). -/
  agentPref_nodup : ∀ a, (agentPref a).Nodup
  /-- Hospital preference lists are strict (no duplicate agents). -/
  hospPref_nodup : ∀ h, (hospPref h).Nodup
  /-- Mutual acceptability: `(a, h) ∈ E` iff `h ∈ N(a)` iff `a ∈ N(h)`. -/
  mutual_accept : ∀ a h, h ∈ agentPref a ↔ a ∈ hospPref h

namespace HRSInstance

variable {m n : ℕ} (G : HRSInstance m n)

/-- Underlying `ManyToOneInstance` obtained by forgetting agent sizes (retaining hospital
capacities as unit-slot quotas). When all agents have size `1`, this is the standard HR special
case. -/
@[expose] def toManyToOne : ManyToOneInstance m n where
  resPref := G.agentPref
  hospPref := G.hospPref
  quota := G.hospCap

/-- Number of edges `m = |E(G)|` in the acceptability bipartite graph of `G`. -/
@[expose] def numEdges : ℕ := ∑ a : Fin m, (G.agentPref a).length

/-- Characterization of `numEdges` as the sum of agent preference list lengths. -/
theorem numEdges_eq_sum : G.numEdges = ∑ a : Fin m, (G.agentPref a).length := rfl

/-- An agent `a` is non-unit sized if `s(a) > 1`. -/
@[expose] def IsNonUnit (a : Fin m) : Prop := 1 < G.agentSize a

/-- Characterization of non-unit agents. -/
theorem isNonUnit_iff (a : Fin m) : G.IsNonUnit a ↔ 1 < G.agentSize a := Iff.rfl

/-- Rank of an outcome `o : Option (Fin n)` for agent `a`: `0` is most preferred, and `none`
(unmatched, denoted `⊥`) has rank `(G.agentPref a).length`, strictly worse than every acceptable
hospital. -/
@[expose] def agentRank (a : Fin m) (o : Option (Fin n)) : ℕ :=
  G.toManyToOne.resRank a o

/-- Rank of agent `a` in hospital `h`'s preference list (`0` is most preferred). -/
@[expose] def hospRank (h : Fin n) (a : Fin m) : ℕ :=
  G.toManyToOne.hospRank h a

/-- Agent `a` strictly prefers hospital `h` over its current outcome `o` (`h ≻_a o`), where every
acceptable hospital is strictly preferred over being unmatched (`none`). -/
@[expose] def AgentPrefers (a : Fin m) (h : Fin n) (o : Option (Fin n)) : Prop :=
  G.agentRank a (some h) < G.agentRank a o

/-- Hospital `h` strictly prefers acceptable agent `a` over acceptable agent `a'` (`a ≻_h a'`). -/
@[expose] def HospPrefers (h : Fin n) (a a' : Fin m) : Prop :=
  a ∈ G.hospPref h ∧ a' ∈ G.hospPref h ∧ G.hospRank h a < G.hospRank h a'

instance instDecidableAgentPrefers (a : Fin m) (h : Fin n) (o : Option (Fin n)) :
    Decidable (G.AgentPrefers a h o) :=
  inferInstanceAs (Decidable (_ < _))

instance instDecidableHospPrefers (h : Fin n) (a a' : Fin m) :
    Decidable (G.HospPrefers h a a') :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Characterization of `AgentPrefers`: `h` is acceptable to `a`, and either `a` is unmatched or
`h` appears strictly before `a`'s matched hospital in `G.agentPref a`. -/
theorem agentPrefers_iff (a : Fin m) (h : Fin n) (o : Option (Fin n)) :
    G.AgentPrefers a h o ↔
      h ∈ G.agentPref a ∧
        match o with
        | none => True
        | some h' => (G.agentPref a).idxOf h < (G.agentPref a).idxOf h' := by
  cases o with
  | none =>
    simp [AgentPrefers, agentRank, toManyToOne, ManyToOneInstance.resRank,
      List.idxOf_lt_length_iff]
  | some h' =>
    simp only [AgentPrefers, agentRank, toManyToOne, ManyToOneInstance.resRank]
    constructor
    · intro hlt
      exact ⟨List.idxOf_lt_length_iff.1 (lt_of_lt_of_le hlt List.idxOf_le_length), hlt⟩
    · exact fun ⟨_, hlt⟩ => hlt

/-- If `a` strictly prefers `h` to `o`, then `h` is acceptable to `a`. -/
theorem mem_agentPref_of_agentPrefers {a : Fin m} {h : Fin n} {o : Option (Fin n)}
    (hpref : G.AgentPrefers a h o) : h ∈ G.agentPref a :=
  ((G.agentPrefers_iff a h o).1 hpref).1

/-- If `a` strictly prefers `h` to `o`, then `o ≠ some h`. -/
theorem ne_some_of_agentPrefers {a : Fin m} {h : Fin n} {o : Option (Fin n)}
    (hpref : G.AgentPrefers a h o) : o ≠ some h := by
  rintro rfl
  exact lt_irrefl _ hpref

/-- If `h` is acceptable to `a`, then `a` prefers `h` over being unmatched. -/
theorem agentPrefers_none_of_mem {a : Fin m} {h : Fin n} (hh : h ∈ G.agentPref a) :
    G.AgentPrefers a h none :=
  (G.agentPrefers_iff a h none).2 ⟨hh, trivial⟩

/-- `HospPrefers h` is irreflexive. -/
theorem hospPrefers_irrefl (h : Fin n) (a : Fin m) : ¬ G.HospPrefers h a a :=
  fun ⟨_, _, hlt⟩ => lt_irrefl _ hlt

/-- `HospPrefers h` is asymmetric. -/
theorem hospPrefers_asymm {h : Fin n} {a a' : Fin m} (h1 : G.HospPrefers h a a') :
    ¬ G.HospPrefers h a' a :=
  fun h2 => lt_asymm h1.2.2 h2.2.2

/-- `HospPrefers h` is transitive. -/
theorem hospPrefers_trans {h : Fin n} {a b c : Fin m}
    (h1 : G.HospPrefers h a b) (h2 : G.HospPrefers h b c) : G.HospPrefers h a c :=
  ⟨h1.1, h2.2.1, lt_trans h1.2.2 h2.2.2⟩

/-- Trichotomy for `HospPrefers h` on acceptable agents. -/
theorem hospPrefers_trichotomy {h : Fin n} {a a' : Fin m}
    (ha : a ∈ G.hospPref h) (ha' : a' ∈ G.hospPref h) (hne : a ≠ a') :
    G.HospPrefers h a a' ∨ G.HospPrefers h a' a := by
  rcases lt_trichotomy (G.hospRank h a) (G.hospRank h a') with hlt | heq | hgt
  · exact Or.inl ⟨ha, ha', hlt⟩
  · exfalso
    exact hne ((List.idxOf_inj ha).1 heq)
  · exact Or.inr ⟨ha', ha, hgt⟩

/-- Occupancy `O_M(h) = ∑_{a ∈ M(h)} s(a)` of hospital `h` under matching `M`. -/
@[expose] def occupancy (M : HRSMatching m n) (h : Fin n) : ℕ :=
  ∑ a ∈ M.residents h, G.agentSize a

/-- Characterization of hospital occupancy as the sum of resident sizes. -/
theorem occupancy_eq_sum_residents (M : HRSMatching m n) (h : Fin n) :
    G.occupancy M h = ∑ a ∈ M.residents h, G.agentSize a := rfl

/-- If a hospital has no residents under `M`, its occupancy is `0`. -/
theorem occupancy_of_residents_empty {M : HRSMatching m n} {h : Fin n}
    (he : M.residents h = ∅) : G.occupancy M h = 0 := by
  rw [occupancy_eq_sum_residents, he, Finset.sum_empty]

/-- If a hospital has a unique resident `a` under `M`, its occupancy equals `s(a)`. -/
theorem occupancy_of_residents_singleton {M : HRSMatching m n} {h : Fin n} {a : Fin m}
    (hs : M.residents h = {a}) : G.occupancy M h = G.agentSize a := by
  rw [occupancy_eq_sum_residents, hs, Finset.sum_singleton]

/-- Total occupancy `∑_{h ∈ H} O_M(h)` of matching `M` across all hospitals. -/
@[expose] def totalOccupancy (M : HRSMatching m n) : ℕ :=
  ∑ h : Fin n, G.occupancy M h

/-- Characterization of total occupancy as the sum of per-hospital occupancies. -/
theorem totalOccupancy_eq_sum_hosp (M : HRSMatching m n) :
    G.totalOccupancy M = ∑ h : Fin n, G.occupancy M h := rfl

/-- The total occupancy across hospitals equals the sum of sizes of all matched agents. -/
theorem totalOccupancy_eq_sum_matched (M : HRSMatching m n) :
    G.totalOccupancy M = ∑ a ∈ M.matchedResidents, G.agentSize a := by
  classical
  have hpart :
      ∑ h : Fin n, ∑ a ∈ M.residents h, G.agentSize a =
        ∑ a ∈ M.matchedResidents, G.agentSize a := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) M.residents := by
      intro h₁ _ h₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rw [ManyToOneMatching.mem_residents] at ha₁ ha₂
      exact hne (Option.some.inj (ha₁.symm.trans ha₂))
    rw [← Finset.sum_biUnion hdisj]
    congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ManyToOneMatching.mem_residents,
      ManyToOneMatching.mem_matchedResidents, Option.isSome_iff_exists]
  exact hpart

/-- Any subset `X ⊆ M(h)` has total size at most `O_M(h)`. -/
theorem sum_agentSize_le_occupancy (M : HRSMatching m n) (h : Fin n) {X : Finset (Fin m)}
    (hX : X ⊆ M.residents h) : ∑ a ∈ X, G.agentSize a ≤ G.occupancy M h :=
  Finset.sum_le_sum_of_subset hX

/-- The empty matching assigning no agent to any hospital. -/
@[expose] def emptyMatching : HRSMatching m n := ⟨fun _ => none⟩

/-- Every hospital has empty resident set under the empty matching. -/
@[simp] theorem residents_emptyMatching (h : Fin n) :
    (emptyMatching (m := m) (n := n)).residents h = ∅ := by
  ext a
  simp [emptyMatching]

/-- Every hospital has occupancy `0` under the empty matching. -/
@[simp] theorem occupancy_emptyMatching (h : Fin n) :
    G.occupancy emptyMatching h = 0 := by
  simp [occupancy]

/-- Every agent is unmatched under the empty matching. -/
@[simp] theorem hospital_emptyMatching (a : Fin m) :
    (emptyMatching (m := m) (n := n)).hospital a = none := rfl

/-- A matching `M` is **valid** (individually rational and capacity-feasible) in `G` if every
assigned pair `(a, h)` is mutually acceptable and `O_M(h) ≤ q(h)` for every hospital `h`. -/
@[expose] def IsMatching (M : HRSMatching m n) : Prop :=
  (∀ a h, M.hospital a = some h → h ∈ G.agentPref a) ∧
  ∀ h : Fin n, G.occupancy M h ≤ G.hospCap h

/-- Under a valid matching, if `M.hospital a = some h` then `a ∈ G.hospPref h`. -/
theorem mem_hospPref_of_isMatching {M : HRSMatching m n} (hM : G.IsMatching M) {a : Fin m}
    {h : Fin n} (heq : M.hospital a = some h) : a ∈ G.hospPref h :=
  (G.mutual_accept a h).1 (hM.1 a h heq)

/-- Every valid matching has total occupancy at most the sum of all agent sizes. -/
theorem totalOccupancy_le_sum_agentSize (M : HRSMatching m n) :
    G.totalOccupancy M ≤ ∑ a : Fin m, G.agentSize a := by
  rw [G.totalOccupancy_eq_sum_matched]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The empty matching is always a valid matching. -/
theorem isMatching_emptyMatching : G.IsMatching emptyMatching :=
  ⟨fun _ _ h => by simp [emptyMatching] at h,
    fun h => by rw [G.occupancy_emptyMatching]; exact Nat.zero_le _⟩

/-- A matching `M` is **$\mathcal{A}$-perfect** if every agent is matched to some hospital. -/
@[expose] def IsAgentPerfect (M : HRSMatching m n) : Prop :=
  ∀ a : Fin m, (M.hospital a).isSome

/-- A matching is $\mathcal{A}$-perfect iff its total occupancy equals `∑ a, s(a)`. -/
theorem isAgentPerfect_iff_totalOccupancy_eq (M : HRSMatching m n) :
    IsAgentPerfect M ↔ G.totalOccupancy M = ∑ a : Fin m, G.agentSize a := by
  rw [G.totalOccupancy_eq_sum_matched]
  constructor
  · intro hperf
    have huniv : M.matchedResidents = Finset.univ := by
      ext a
      simp [hperf a]
    rw [huniv]
  · intro heq a
    by_contra hnot
    have hlt : ∑ b ∈ M.matchedResidents, G.agentSize b < ∑ b : Fin m, G.agentSize b := by
      apply Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (i := a) (Finset.mem_univ a)
      · simpa [ManyToOneMatching.mem_matchedResidents] using hnot
      · exact G.agentSize_pos a
      · intro _ _ _
        exact Nat.zero_le _
    omega

/-- **Definition 1 (`def:bp`)**: A pair `(a, h)` is a **blocking pair** with respect to matching
`M` if `(a, h) ∈ E \ M`, `h ≻_a M(a)`, and there exists a (possibly empty) subset `X ⊆ M(h)` of
agents ranked strictly below `a` by `h` such that `O_M(h) - ∑_{a' ∈ X} s(a') + s(a) ≤ q(h)`. -/
@[expose] def IsBlockingPair (M : HRSMatching m n) (a : Fin m) (h : Fin n) : Prop :=
  h ∈ G.agentPref a ∧
  M.hospital a ≠ some h ∧
  G.AgentPrefers a h (M.hospital a) ∧
  ∃ X : Finset (Fin m),
    X ⊆ M.residents h ∧
    (∀ a' ∈ X, G.HospPrefers h a a') ∧
    G.occupancy M h - (∑ a' ∈ X, G.agentSize a') + G.agentSize a ≤ G.hospCap h

/-- **Definition 2**: A matching `M` is **stable** if it is valid and admits no blocking pair. -/
@[expose] def IsStable (M : HRSMatching m n) : Prop :=
  G.IsMatching M ∧ ∀ a h, ¬ G.IsBlockingPair M a h

/-- **Definition 3 (`deF:stronger_bp`)**: A pair `(a, h)` is an **occupancy-blocking pair** with
respect to matching `M` if `(a, h) ∈ E \ M`, `h ≻_a M(a)`, and there exists a (possibly empty)
subset `X ⊆ M(h)` of agents ranked strictly below `a` by `h` such that
`O_M(h) - ∑_{b ∈ X} s(b) + s(a) ≤ q(h)` and `∑_{b ∈ X} s(b) ≤ s(a)`. -/
@[expose] def IsOccupancyBlockingPair (M : HRSMatching m n) (a : Fin m) (h : Fin n) : Prop :=
  h ∈ G.agentPref a ∧
  M.hospital a ≠ some h ∧
  G.AgentPrefers a h (M.hospital a) ∧
  ∃ X : Finset (Fin m),
    X ⊆ M.residents h ∧
    (∀ b ∈ X, G.HospPrefers h a b) ∧
    G.occupancy M h - (∑ b ∈ X, G.agentSize b) + G.agentSize a ≤ G.hospCap h ∧
    ∑ b ∈ X, G.agentSize b ≤ G.agentSize a

/-- **Definition 4 (`def:weak_stable`)**: A matching `M` is **occupancy-stable** if it is valid and
admits no occupancy-blocking pair. -/
@[expose] def IsOccupancyStable (M : HRSMatching m n) : Prop :=
  G.IsMatching M ∧ ∀ a h, ¬ G.IsOccupancyBlockingPair M a h

/-- Every occupancy-blocking pair is a blocking pair. -/
theorem IsOccupancyBlockingPair.isBlockingPair {M : HRSMatching m n} {a : Fin m} {h : Fin n}
    (hbp : G.IsOccupancyBlockingPair M a h) : G.IsBlockingPair M a h :=
  let ⟨h1, h2, h3, X, hXsub, hXpref, hcap, _⟩ := hbp
  ⟨h1, h2, h3, X, hXsub, hXpref, hcap⟩

/-- Every stable matching is occupancy-stable. -/
theorem IsStable.isOccupancyStable {M : HRSMatching m n} (hM : G.IsStable M) :
    G.IsOccupancyStable M :=
  ⟨hM.1, fun a h hbp => hM.2 a h hbp.isBlockingPair⟩

/-- Convenience constructor for `IsBlockingPair`: `h ∈ G.agentPref a` and `M.hospital a ≠ some h`
follow automatically from `G.AgentPrefers a h (M.hospital a)`. -/
theorem isBlockingPair_of_prefers {M : HRSMatching m n} {a : Fin m} {h : Fin n}
    (hpref : G.AgentPrefers a h (M.hospital a)) (X : Finset (Fin m))
    (hXsub : X ⊆ M.residents h) (hXpref : ∀ a' ∈ X, G.HospPrefers h a a')
    (hcap : G.occupancy M h - (∑ a' ∈ X, G.agentSize a') + G.agentSize a ≤ G.hospCap h) :
    G.IsBlockingPair M a h :=
  ⟨G.mem_agentPref_of_agentPrefers hpref, G.ne_some_of_agentPrefers hpref, hpref,
    X, hXsub, hXpref, hcap⟩

/-- Convenience constructor for `IsOccupancyBlockingPair`. -/
theorem isOccupancyBlockingPair_of_prefers {M : HRSMatching m n} {a : Fin m} {h : Fin n}
    (hpref : G.AgentPrefers a h (M.hospital a)) (X : Finset (Fin m))
    (hXsub : X ⊆ M.residents h) (hXpref : ∀ b ∈ X, G.HospPrefers h a b)
    (hcap : G.occupancy M h - (∑ b ∈ X, G.agentSize b) + G.agentSize a ≤ G.hospCap h)
    (hocc : ∑ b ∈ X, G.agentSize b ≤ G.agentSize a) :
    G.IsOccupancyBlockingPair M a h :=
  ⟨G.mem_agentPref_of_agentPrefers hpref, G.ne_some_of_agentPrefers hpref, hpref,
    X, hXsub, hXpref, hcap, hocc⟩

/-- Addition-form rewriting of the capacity condition in a blocking pair (exact because
`∑_{a' ∈ X} s(a') ≤ O_M(h)` for `X ⊆ M(h)`). -/
theorem blockingCap_iff {M : HRSMatching m n} {a : Fin m} {h : Fin n} {X : Finset (Fin m)}
    (hX : X ⊆ M.residents h) :
    G.occupancy M h - (∑ a' ∈ X, G.agentSize a') + G.agentSize a ≤ G.hospCap h ↔
      G.occupancy M h + G.agentSize a ≤ G.hospCap h + ∑ a' ∈ X, G.agentSize a' := by
  have hle := G.sum_agentSize_le_occupancy M h hX
  omega

/-- For uniform agent sizes `∀ a, s(a) = 1`, HRS stability is equivalent to upstream
`ManyToOneInstance.IsStable`. -/
theorem isStable_iff_manyToOne (hunit : ∀ a, G.agentSize a = 1) (M : HRSMatching m n) :
    G.IsStable M ↔ G.toManyToOne.IsStable M := by
  have hocc : ∀ h, G.occupancy M h = (M.residents h).card := by
    intro h
    simp [occupancy, hunit]
  have hmatch : G.IsMatching M ↔
      G.toManyToOne.IsFeasible M ∧ G.toManyToOne.IsIndividuallyRational M := by
    simp only [IsMatching, ManyToOneInstance.IsFeasible, ManyToOneInstance.IsIndividuallyRational,
      toManyToOne, hocc]
    constructor
    · rintro ⟨hir, hcap⟩
      exact ⟨hcap, fun a h heq => ⟨hir a h heq, (G.mutual_accept a h).1 (hir a h heq)⟩⟩
    · rintro ⟨hcap, hir⟩
      exact ⟨fun a h heq => (hir a h heq).1, hcap⟩
  constructor
  · rintro ⟨hM, hno⟩
    obtain ⟨hfeas, hir⟩ := hmatch.1 hM
    refine ⟨hfeas, hir, fun a h hbp => ?_⟩
    rcases hbp with ⟨hpref, hacc, hfree | ⟨a', ha', hrank⟩⟩
    · refine hno a h (G.isBlockingPair_of_prefers hpref ∅ (Finset.empty_subset _) ?_ ?_)
      · intro x hx
        exact nomatch hx
      · simp only [hocc, Finset.sum_empty, Nat.sub_zero, hunit]
        change (M.residents h).card < G.hospCap h at hfree
        omega
    · refine hno a h (G.isBlockingPair_of_prefers hpref {a'} (Finset.singleton_subset_iff.2 ha')
        ?_ ?_)
      · intro x hx
        rw [Finset.mem_singleton.1 hx]
        refine ⟨hacc, G.mem_hospPref_of_isMatching hM ?_, hrank⟩
        exact (ManyToOneMatching.mem_residents).1 ha'
      · have hpos : 1 ≤ (M.residents h).card := Finset.card_pos.2 ⟨a', ha'⟩
        have hle : (M.residents h).card ≤ G.hospCap h := hfeas h
        simp only [hocc, Finset.sum_singleton, hunit]
        omega
  · rintro ⟨hfeas, hir, hno⟩
    have hM : G.IsMatching M := hmatch.2 ⟨hfeas, hir⟩
    refine ⟨hM, fun a h hbp => ?_⟩
    rcases hbp with ⟨hacc, _, hpref, X, hXsub, hXpref, hcap⟩
    have hsum : ∑ a' ∈ X, G.agentSize a' = X.card := by simp [hunit]
    rw [hocc, hsum, hunit] at hcap
    refine hno a h ⟨hpref, (G.mutual_accept a h).1 hacc, ?_⟩
    by_cases hXne : X.Nonempty
    · obtain ⟨a', ha'⟩ := hXne
      exact Or.inr ⟨a', hXsub ha', (hXpref a' ha').2.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hXne] at hcap
      simp only [Finset.card_empty, Nat.sub_zero] at hcap
      exact Or.inl (show (M.residents h).card < G.hospCap h by omega)

/-- Every agent in `G` has a maximum size `s_max` when `m > 0`; `maxSize` returns `0` when
`m = 0` and `max_{a ∈ A} s(a)` otherwise. -/
@[expose] def maxSize : ℕ :=
  (Finset.univ : Finset (Fin m)).sup G.agentSize

/-- Every agent's size is at most `G.maxSize`. -/
theorem agentSize_le_maxSize (a : Fin m) : G.agentSize a ≤ G.maxSize :=
  Finset.le_sup (f := G.agentSize) (Finset.mem_univ a)

end HRSInstance

/-- An ordered partition `⟨A_{t_1}, …, A_{t_f}⟩` of the agent set `Fin m` into `f` size-uniform
classes, represented by the part-assignment map `part : Fin m → Fin f`. -/
@[ext]
structure OrderedUniformPartition {m n : ℕ} (G : HRSInstance m n) (f : ℕ) where
  /-- Index `k ∈ Fin f` of the partition class containing agent `a`. -/
  part : Fin m → Fin f
  /-- All agents in the same class have the same size. -/
  uniform_size : ∀ a a', part a = part a' → G.agentSize a = G.agentSize a'

/-- The **generalized master list** property (`main.tex:143`): every hospital `h` strictly prefers
all of its acceptable agents in earlier classes `A_{t_i}` over all of its acceptable agents in
later classes `A_{t_j}` (`i < j`), while preferences within a single class `A_{t_i}` are
unconstrained. -/
@[expose] def HRSInstance.IsGeneralizedMasterList {m n f : ℕ} (G : HRSInstance m n)
    (P : OrderedUniformPartition G f) : Prop :=
  ∀ h a a', a ∈ G.hospPref h → a' ∈ G.hospPref h →
    P.part a < P.part a' → G.HospPrefers h a a'

/-- Under a generalized master list, for two acceptable agents of `h` in distinct classes,
`h` prefers `a` over `a'` iff `a`'s class precedes `a'`'s class. -/
theorem HRSInstance.IsGeneralizedMasterList.hospPrefers_iff_of_ne {m n f : ℕ}
    {G : HRSInstance m n} {P : OrderedUniformPartition G f}
    (hML : G.IsGeneralizedMasterList P) {h : Fin n} {a a' : Fin m}
    (ha : a ∈ G.hospPref h) (ha' : a' ∈ G.hospPref h) (hne : P.part a ≠ P.part a') :
    G.HospPrefers h a a' ↔ P.part a < P.part a' := by
  constructor
  · intro hpref
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exact absurd (hML h a' a ha' ha hgt) (G.hospPrefers_asymm hpref)
  · exact hML h a a' ha ha'

/-! ### Section 1 Examples: Figure 1 (`fig:ex1`) and Figure 2 (`fig:ex2`) -/

/-- The HRS instance from Figure 1 (`fig:ex1`, `main.tex:128-138`):
* `(1) a₁ : h₂ ≻ h₁`, `(1) a₂ : h₁ ≻ h₂`, `(2) a₃ : h₂`
* `[1] h₁ : a₁ ≻ a₂`, `[2] h₂ : a₂ ≻ a₃ ≻ a₁`. -/
def fig1Instance : HRSInstance 3 2 where
  agentPref
    | 0 => [1, 0]
    | 1 => [0, 1]
    | 2 => [1]
  hospPref
    | 0 => [0, 1]
    | 1 => [1, 2, 0]
  agentSize
    | 0 => 1
    | 1 => 1
    | 2 => 2
  hospCap
    | 0 => 1
    | 1 => 2
  agentSize_pos := by intro a; fin_cases a <;> decide
  hospCap_pos := by intro h; fin_cases h <;> decide
  agentPref_nodup := by intro a; fin_cases a <;> decide
  hospPref_nodup := by intro h; fin_cases h <;> decide
  mutual_accept := by intro a h; fin_cases a <;> fin_cases h <;> decide

/-- Figure 1 (`fig:ex1`) admits no stable matching (`main.tex:128`). -/
theorem fig1_not_exists_isStable : ¬ ∃ M, fig1Instance.IsStable M := by
  rintro ⟨M, hM, hno⟩
  have hIR := hM.1
  have hcap := hM.2
  -- First show a₁ (0) must be matched, otherwise (0, 0) blocks.
  have ha0 : (M.hospital 0).isSome := by
    by_contra hnone
    have h0 : M.hospital 0 = none := Option.not_isSome_iff_eq_none.1 hnone
    refine hno 0 0 (fig1Instance.isBlockingPair_of_prefers ?_ (M.residents 0)
      (Finset.Subset.refl _) ?_ ?_)
    · rw [h0]
      exact fig1Instance.agentPrefers_none_of_mem (by decide)
    · intro a' ha'
      have ha'm : M.hospital a' = some 0 := (ManyToOneMatching.mem_residents).1 ha'
      have hmem : a' ∈ fig1Instance.hospPref 0 := fig1Instance.mem_hospPref_of_isMatching hM ha'm
      fin_cases a'
      · simp [h0] at ha'm
      · decide
      · exact absurd hmem (by decide)
    · simp [HRSInstance.occupancy, fig1Instance]
  -- Similarly a₂ (1) must be matched, otherwise (1, 1) blocks.
  have ha1 : (M.hospital 1).isSome := by
    by_contra hnone
    have h1 : M.hospital 1 = none := Option.not_isSome_iff_eq_none.1 hnone
    refine hno 1 1 (fig1Instance.isBlockingPair_of_prefers ?_ (M.residents 1)
      (Finset.Subset.refl _) ?_ ?_)
    · rw [h1]
      exact fig1Instance.agentPrefers_none_of_mem (by decide)
    · intro a' ha'
      have ha'm : M.hospital a' = some 1 := (ManyToOneMatching.mem_residents).1 ha'
      have hmem : a' ∈ fig1Instance.hospPref 1 := fig1Instance.mem_hospPref_of_isMatching hM ha'm
      fin_cases a'
      · decide
      · simp [h1] at ha'm
      · decide
    · simp [HRSInstance.occupancy, fig1Instance]
  -- Case split on M(0) and M(1).
  obtain ⟨h₀, hh₀⟩ := Option.isSome_iff_exists.1 ha0
  obtain ⟨h₁, hh₁⟩ := Option.isSome_iff_exists.1 ha1
  fin_cases h₀ <;> fin_cases h₁
  · -- M(0) = 0, M(1) = 0: violates q(h₁) = 1.
    have h01 : ({0, 1} : Finset (Fin 3)) ⊆ M.residents 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [ManyToOneMatching.mem_residents, hh₀, hh₁]
    have hsum := Finset.sum_le_sum_of_subset (f := fig1Instance.agentSize) h01
    have hle := hcap 0
    have hval : ∑ x ∈ ({0, 1} : Finset (Fin 3)), fig1Instance.agentSize x = 2 := by decide
    have hq : fig1Instance.hospCap 0 = 1 := rfl
    change ∑ x ∈ M.residents 0, fig1Instance.agentSize x ≤ 1 at hle
    omega
  · -- M(0) = 0, M(1) = 1: a₃ cannot fit in h₂, so (0, 1) blocks with X = ∅.
    have ha2 : M.hospital 2 ≠ some 1 := by
      intro hh₂
      have h12 : ({1, 2} : Finset (Fin 3)) ⊆ M.residents 1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [ManyToOneMatching.mem_residents, hh₁, hh₂]
      have hsum := Finset.sum_le_sum_of_subset (f := fig1Instance.agentSize) h12
      have hle := hcap 1
      have hval : ∑ x ∈ ({1, 2} : Finset (Fin 3)), fig1Instance.agentSize x = 3 := by decide
      change ∑ x ∈ M.residents 1, fig1Instance.agentSize x ≤ 2 at hle
      omega
    have hres1 : M.residents 1 = {1} := by
      ext x
      simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
      fin_cases x
      · simp [hh₀]
      · simp [hh₁]
      · simp [ha2]
    refine hno 0 1 (fig1Instance.isBlockingPair_of_prefers ?_ ∅ (Finset.empty_subset _)
      (fun _ hx => nomatch hx) ?_)
    · rw [hh₀]; decide
    · simp [HRSInstance.occupancy, hres1, fig1Instance]
  · -- M(0) = 1, M(1) = 0: a₃ cannot fit in h₂, so (2, 1) blocks with X = {0}.
    have ha2 : M.hospital 2 = none := by
      cases h2 : M.hospital 2 with
      | none => rfl
      | some h =>
        have hmem := hIR 2 h h2
        fin_cases h
        · exact absurd hmem (by decide)
        · have h02 : ({0, 2} : Finset (Fin 3)) ⊆ M.residents 1 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [ManyToOneMatching.mem_residents, hh₀, h2]
          have hsum := Finset.sum_le_sum_of_subset (f := fig1Instance.agentSize) h02
          have hle := hcap 1
          have hval : ∑ x ∈ ({0, 2} : Finset (Fin 3)), fig1Instance.agentSize x = 3 := by decide
          change ∑ x ∈ M.residents 1, fig1Instance.agentSize x ≤ 2 at hle
          omega
    have hres1 : M.residents 1 = {0} := by
      ext x
      simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton]
      fin_cases x
      · simp [hh₀]
      · simp [hh₁]
      · simp [ha2]
    refine hno 2 1 (fig1Instance.isBlockingPair_of_prefers ?_ {0} (by rw [hres1]) ?_ ?_)
    · rw [ha2]
      exact fig1Instance.agentPrefers_none_of_mem (by decide)
    · intro x hx
      rw [Finset.mem_singleton.1 hx]
      decide
    · simp [HRSInstance.occupancy, hres1, fig1Instance]
  · -- M(0) = 1, M(1) = 1: h₁ is empty, so (1, 0) blocks with X = ∅.
    have hres0 : M.residents 0 = ∅ := by
      ext x
      simp only [ManyToOneMatching.mem_residents, Finset.notMem_empty, iff_false]
      fin_cases x
      · simp [hh₀]
      · simp [hh₁]
      · intro h2
        exact absurd (hIR 2 0 h2) (by decide)
    refine hno 1 0 (fig1Instance.isBlockingPair_of_prefers ?_ ∅ (Finset.empty_subset _)
      (fun _ hx => nomatch hx) ?_)
    · rw [hh₁]; decide
    · simp [HRSInstance.occupancy, hres0, fig1Instance]

/-- Figure 1 (`fig:ex1`) does not admit any generalized master list (`main.tex:143`). -/
theorem fig1_not_isGeneralizedMasterList (f : ℕ)
    (P : OrderedUniformPartition fig1Instance f) :
    ¬ fig1Instance.IsGeneralizedMasterList P := by
  intro hML
  have h12 : P.part 1 ≠ P.part 2 := fun heq => by
    have := P.uniform_size 1 2 heq
    exact absurd this (by decide)
  have h20 : P.part 2 ≠ P.part 0 := fun heq => by
    have := P.uniform_size 2 0 heq
    exact absurd this (by decide)
  have hlt12 : P.part 1 < P.part 2 :=
    (hML.hospPrefers_iff_of_ne (h := 1) (by decide) (by decide) h12).1 (by decide)
  have hlt20 : P.part 2 < P.part 0 :=
    (hML.hospPrefers_iff_of_ne (h := 1) (by decide) (by decide) h20).1 (by decide)
  have hlt10 : P.part 1 < P.part 0 := lt_trans hlt12 hlt20
  have hpref : fig1Instance.HospPrefers 0 1 0 := hML 0 1 0 (by decide) (by decide) hlt10
  exact fig1Instance.hospPrefers_asymm hpref (by decide)

/-- The matching `N = {(a₁, h₁), (a₃, h₂)}` for Figure 1 (`main.tex:175`). -/
def fig1OccStableMatching : HRSMatching 3 2 where
  hospital
    | 0 => some 0
    | 1 => none
    | 2 => some 1

/-- `N = {(a₁, h₁), (a₃, h₂)}` is occupancy-stable in Figure 1 (`main.tex:175`). -/
theorem fig1_occStable : fig1Instance.IsOccupancyStable fig1OccStableMatching := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a h heq
    fin_cases a <;> fin_cases h <;> simp [fig1OccStableMatching, fig1Instance] at heq ⊢
  · intro h
    fin_cases h <;> decide
  · intro a h ⟨hacc, hne, hpref, X, hXsub, hXpref, hcap, hocc⟩
    have h0 : fig1OccStableMatching.residents 0 = {0} := by decide
    have h1 : fig1OccStableMatching.residents 1 = {2} := by decide
    match a, h with
    | 0, 0 => exact hne rfl
    | 0, 1 =>
      rw [h1] at hXsub
      have hX : X = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hx2 : x = 2 := Finset.mem_singleton.1 (hXsub hx)
        subst hx2
        exact absurd (hXpref 2 hx) (by decide)
      rw [hX] at hcap
      exact absurd hcap (by decide)
    | 1, 0 =>
      rw [h0] at hXsub
      have hX : X = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hx0 : x = 0 := Finset.mem_singleton.1 (hXsub hx)
        subst hx0
        exact absurd (hXpref 0 hx) (by decide)
      rw [hX] at hcap
      exact absurd hcap (by decide)
    | 1, 1 =>
      rw [h1] at hXsub
      by_cases h2 : (2 : Fin 3) ∈ X
      · have hX : X = {2} := Finset.Subset.antisymm hXsub (Finset.singleton_subset_iff.2 h2)
        rw [hX] at hocc
        exact absurd hocc (by decide)
      · have hX : X = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have hx2 : x = 2 := Finset.mem_singleton.1 (hXsub hx)
          exact h2 (hx2 ▸ hx)
        rw [hX] at hcap
        exact absurd hcap (by decide)
    | 2, 0 => exact absurd hacc (by decide)
    | 2, 1 => exact hne rfl

/-- Concrete instantiation of Figure 2 (`fig:ex2`, `main.tex:146-156`) with
`s(a₁) = s(a₂) = 1`, `s(a₃) = 2`, `s(a₄) = s(a₅) = 1` and hospital preferences
`h₁ : a₂ ≻ a₁ ≻ a₄`, `h₂ : a₁ ≻ a₂ ≻ a₃`, `h₃ : a₅ ≻ a₄`. -/
def fig2Instance : HRSInstance 5 3 where
  agentPref
    | 0 => [0, 1]
    | 1 => [0, 1]
    | 2 => [1]
    | 3 => [0, 2]
    | 4 => [2]
  hospPref
    | 0 => [1, 0, 3]
    | 1 => [0, 1, 2]
    | 2 => [4, 3]
  agentSize
    | 0 => 1
    | 1 => 1
    | 2 => 2
    | 3 => 1
    | 4 => 1
  hospCap _ := 2
  agentSize_pos := by intro a; fin_cases a <;> decide
  hospCap_pos := fun _ => by decide
  agentPref_nodup := by intro a; fin_cases a <;> decide
  hospPref_nodup := by intro h; fin_cases h <;> decide
  mutual_accept := by intro a h; fin_cases a <;> fin_cases h <;> decide

/-- The generalized master list partition `A_{t_1} = {a₁, a₂}`, `A_{t_2} = {a₃}`,
`A_{t_3} = {a₄, a₅}` for Figure 2 (`fig:ex2`). -/
def fig2Partition : OrderedUniformPartition fig2Instance 3 where
  part
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | 4 => 2
  uniform_size := by intro a a'; fin_cases a <;> fin_cases a' <;> decide

/-- Figure 2 (`fig:ex2`) satisfies the generalized master list property (`main.tex:158`). -/
theorem fig2_isGeneralizedMasterList :
    fig2Instance.IsGeneralizedMasterList fig2Partition := by
  intro h a a' ha ha' hlt
  fin_cases h <;> fin_cases a <;> fin_cases a' <;>
    simp_all [fig2Instance, fig2Partition, HRSInstance.HospPrefers, HRSInstance.hospRank,
      HRSInstance.toManyToOne, ManyToOneInstance.hospRank]

end Papers.arxiv_2506_03638
