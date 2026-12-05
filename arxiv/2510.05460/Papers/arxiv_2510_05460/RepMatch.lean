module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Prasanna Ramakrishnan,
   "Fair metric distortion for matching with preferences", arXiv:2510.05460,
   https://arxiv.org/abs/2510.05460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05460.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# The RepMatch Mechanism (Algorithm 1)

Formalization of Algorithm 1 (`alg:rep-match`, `main.tex:233-241`) of *Fair metric distortion
for matching with preferences* (`arXiv:2510.05460`): RepMatch with size-based representative
promotion, modeled faithfully as a nondeterministic cluster-merging transition system so that:

* upper bounds (Section 4.1) hold for **every** valid execution and tie-breaking choice;
* lower bounds (Section 4.2) exhibit **an** explicit valid execution with worst-case tie-breaking;
* termination and existence (`exists_repMatchOutput`) guarantee that every ordinal instance `σ`
  admits at least one valid RepMatch output matching (yielding a deterministic mechanism
  `repMatchMechanism`).

## Main definitions

* `Papers.arxiv_2510_05460.RepCluster`: a cluster `(agents, rep)` with `rep ∈ agents`.
* `Papers.arxiv_2510_05460.IsClusterPartition`: partition invariant for a set of clusters.
* `Papers.arxiv_2510_05460.repMatchInit`: initial singleton clustering.
* `Papers.arxiv_2510_05460.RepMatchStep`: single size-based merge step of Algorithm 1.
* `Papers.arxiv_2510_05460.IsRepMatchTerminal`: terminal clustering with pairwise disjoint
  representative favorite sets.
* `Papers.arxiv_2510_05460.RepMatchOutput`: relation asserting `M` can be produced by Algorithm 1.
* `Papers.arxiv_2510_05460.repMatchMechanism`: a deterministic realization of Algorithm 1.
-/

public section

namespace Papers.arxiv_2510_05460

open Finset

/-- A cluster of agents maintained by RepMatch, together with its designated representative. -/
@[ext]
structure RepCluster (n : ℕ) where
  /-- The nonempty set of agents in the cluster. -/
  agents : Finset (Fin n)
  /-- The representative agent of the cluster. -/
  rep : Fin n
  /-- The representative belongs to the cluster. -/
  rep_mem : rep ∈ agents

instance instDecidableEqRepCluster {n : ℕ} : DecidableEq (RepCluster n) := fun c₁ c₂ ↦
  decidable_of_iff (c₁.agents = c₂.agents ∧ c₁.rep = c₂.rep) (by
    constructor
    · rintro ⟨ha, hr⟩; exact RepCluster.ext ha hr
    · intro h; subst h; exact ⟨rfl, rfl⟩)

/-- A finite set of clusters forms a partition of the `n` agents. -/
structure IsClusterPartition {n : ℕ} (C : Finset (RepCluster n)) : Prop where
  /-- Distinct clusters have disjoint agent sets. -/
  pairwise_disjoint : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → Disjoint c₁.agents c₂.agents
  /-- Every agent belongs to some cluster in `C`. -/
  covers : ∀ a : Fin n, ∃ c ∈ C, a ∈ c.agents

/-- In a cluster partition, an agent belongs to a unique cluster. -/
theorem IsClusterPartition.eq_of_mem {n : ℕ} {C : Finset (RepCluster n)}
    (hC : IsClusterPartition C) {c₁ c₂ : RepCluster n}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) {a : Fin n} (ha₁ : a ∈ c₁.agents) (ha₂ : a ∈ c₂.agents) :
    c₁ = c₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hC.pairwise_disjoint c₁ hc₁ c₂ hc₂ hne) ha₁ ha₂

/-- The initial singleton clustering `S_i = {a_i}, r_i = a_i` of Algorithm 1. -/
def repMatchInit (n : ℕ) : Finset (RepCluster n) :=
  Finset.univ.image (fun a : Fin n ↦ ⟨{a}, a, Finset.mem_singleton_self a⟩)

/-- The initial clustering is a valid cluster partition. -/
theorem isClusterPartition_repMatchInit (n : ℕ) : IsClusterPartition (repMatchInit n) where
  pairwise_disjoint c₁ hc₁ c₂ hc₂ hne := by
    rcases Finset.mem_image.mp hc₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨a₂, _, rfl⟩
    have ha : a₁ ≠ a₂ := fun h ↦ hne (by subst h; rfl)
    exact Finset.disjoint_singleton.mpr ha
  covers a :=
    ⟨⟨{a}, a, Finset.mem_singleton_self a⟩,
      Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩,
      Finset.mem_singleton_self a⟩

/-- Merge two clusters, promoting `c₁`'s representative. -/
def mergeCluster {n : ℕ} (c₁ c₂ : RepCluster n) : RepCluster n :=
  ⟨c₁.agents ∪ c₂.agents, c₁.rep, Finset.mem_union_left c₂.agents c₁.rep_mem⟩

/-- Agents of a merged cluster are the union of the constituent agent sets. -/
@[simp]
theorem mergeCluster_agents {n : ℕ} (c₁ c₂ : RepCluster n) :
    (mergeCluster c₁ c₂).agents = c₁.agents ∪ c₂.agents := by
  rfl

/-- Representative of `mergeCluster c₁ c₂` is `c₁.rep`. -/
@[simp]
theorem mergeCluster_rep {n : ℕ} (c₁ c₂ : RepCluster n) :
    (mergeCluster c₁ c₂).rep = c₁.rep := by
  rfl

/-- One merge iteration of Algorithm 1 (`alg:rep-match`, `main.tex:235-239`): two distinct clusters
`c₁, c₂ ∈ C` with `|c₂| ≤ |c₁|` whose representatives share a common favorite item within their
respective top `|c₁|` and `|c₂|` items are replaced by `mergeCluster c₁ c₂`. -/
def RepMatchStep {n : ℕ} (σ : Profile n) (C C' : Finset (RepCluster n)) : Prop :=
  ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ c₂.agents.card ≤ c₁.agents.card ∧
    (∃ b : Fin n, b ∈ topItems σ c₁.rep c₁.agents.card ∧
      b ∈ topItems σ c₂.rep c₂.agents.card) ∧
    C' = insert (mergeCluster c₁ c₂) ((C.erase c₁).erase c₂)

/-- `RepMatchStep` preserves `IsClusterPartition`. -/
theorem RepMatchStep.isClusterPartition {n : ℕ} {σ : Profile n}
    {C C' : Finset (RepCluster n)} (hC : IsClusterPartition C) (hstep : RepMatchStep σ C C') :
    IsClusterPartition C' := by
  rcases hstep with ⟨c₁, hc₁, c₂, hc₂, hne, _, _, rfl⟩
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_erase] at hx hy
    rcases hx with rfl | ⟨hx₂, hx₁, hxC⟩ <;> rcases hy with rfl | ⟨hy₂, hy₁, hyC⟩
    · exact absurd rfl hxy
    · rw [mergeCluster_agents, Finset.disjoint_union_left]
      exact ⟨hC.pairwise_disjoint c₁ hc₁ y hyC (Ne.symm hy₁),
        hC.pairwise_disjoint c₂ hc₂ y hyC (Ne.symm hy₂)⟩
    · rw [mergeCluster_agents, Finset.disjoint_union_right]
      exact ⟨hC.pairwise_disjoint x hxC c₁ hc₁ hx₁,
        hC.pairwise_disjoint x hxC c₂ hc₂ hx₂⟩
    · exact hC.pairwise_disjoint x hxC y hyC hxy
  · intro a
    obtain ⟨c, hcC, hac⟩ := hC.covers a
    by_cases h1 : c = c₁
    · subst h1
      exact ⟨mergeCluster c c₂, Finset.mem_insert_self _ _, Finset.mem_union_left _ hac⟩
    · by_cases h2 : c = c₂
      · subst h2
        exact ⟨mergeCluster c₁ c, Finset.mem_insert_self _ _, Finset.mem_union_right _ hac⟩
      · exact ⟨c, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨h2, Finset.mem_erase.mpr ⟨h1, hcC⟩⟩), hac⟩

/-- Multi-step reachability preserves `IsClusterPartition`. -/
theorem isClusterPartition_of_reflTransGen {n : ℕ} {σ : Profile n}
    {C C' : Finset (RepCluster n)} (hC : IsClusterPartition C)
    (hreach : Relation.ReflTransGen (RepMatchStep σ) C C') :
    IsClusterPartition C' := by
  induction hreach with
  | refl => exact hC
  | tail _ hstep ih => exact hstep.isClusterPartition ih

/-- Each merge step strictly decreases the number of clusters. -/
theorem RepMatchStep.card_lt {n : ℕ} {σ : Profile n}
    {C C' : Finset (RepCluster n)} (hC : IsClusterPartition C) (hstep : RepMatchStep σ C C') :
    C'.card < C.card := by
  rcases hstep with ⟨c₁, hc₁, c₂, hc₂, hne, _, _, rfl⟩
  have hnotmem : mergeCluster c₁ c₂ ∉ (C.erase c₁).erase c₂ := by
    intro hmem
    simp only [Finset.mem_erase] at hmem
    have hdisj := hC.pairwise_disjoint (mergeCluster c₁ c₂) hmem.2.2 c₁ hc₁ hmem.2.1
    exact Finset.disjoint_left.mp hdisj (Finset.mem_union_left _ c₁.rep_mem) c₁.rep_mem
  have hc₂_mem : c₂ ∈ C.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hc₂_mem,
    Finset.card_erase_of_mem hc₁]
  have hcard2 : 2 ≤ C.card := by
    have hsub : ({c₁, c₂} : Finset (RepCluster n)) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc
      2 = ({c₁, c₂} : Finset (RepCluster n)).card := (Finset.card_pair hne).symm
      _ ≤ C.card := Finset.card_le_card hsub
  omega

/-- A clustering state `C` is terminal for Algorithm 1 if no two distinct clusters have
overlapping representative favorite sets. -/
def IsRepMatchTerminal {n : ℕ} (σ : Profile n) (C : Finset (RepCluster n)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
    Disjoint (topItems σ c₁.rep c₁.agents.card) (topItems σ c₂.rep c₂.agents.card)

/-- A perfect matching `M` is a valid output of Algorithm 1 (`alg:rep-match`, `main.tex:233-241`)
on preference profile `σ` if there exists a terminal clustering `C` reachable from `repMatchInit n`
such that every agent `a ∈ c.agents` is matched to one of `c.rep`'s favorite `|c.agents|` items. -/
def RepMatchOutput {n : ℕ} (σ : Profile n) (M : Equiv.Perm (Fin n)) : Prop :=
  ∃ C : Finset (RepCluster n),
    Relation.ReflTransGen (RepMatchStep σ) (repMatchInit n) C ∧
    IsRepMatchTerminal σ C ∧
    ∀ c ∈ C, ∀ a ∈ c.agents, M a ∈ topItems σ c.rep c.agents.card

/-- From any cluster partition, RepMatch reaches a terminal clustering in finitely many steps. -/
theorem exists_terminal_of_isClusterPartition {n : ℕ} (σ : Profile n)
    {C : Finset (RepCluster n)} (hC : IsClusterPartition C) :
    ∃ C' : Finset (RepCluster n),
      Relation.ReflTransGen (RepMatchStep σ) C C' ∧ IsRepMatchTerminal σ C' := by
  classical
  induction hcard : C.card using Nat.strong_induction_on generalizing C with
  | _ m ih =>
    by_cases hterm : IsRepMatchTerminal σ C
    · exact ⟨C, Relation.ReflTransGen.refl, hterm⟩
    · unfold IsRepMatchTerminal at hterm
      push Not at hterm
      rcases hterm with ⟨c₁, hc₁, c₂, hc₂, hne, hndisj⟩
      rw [Finset.not_disjoint_iff] at hndisj
      rcases hndisj with ⟨b, hb₁, hb₂⟩
      have hstep_ex : ∃ C₁, RepMatchStep σ C C₁ := by
        rcases le_total c₂.agents.card c₁.agents.card with hle | hle
        · exact ⟨_, c₁, hc₁, c₂, hc₂, hne, hle, ⟨b, hb₁, hb₂⟩, rfl⟩
        · exact ⟨_, c₂, hc₂, c₁, hc₁, hne.symm, hle, ⟨b, hb₂, hb₁⟩, rfl⟩
      rcases hstep_ex with ⟨C₁, hstep⟩
      have hlt : C₁.card < m := hcard ▸ hstep.card_lt hC
      obtain ⟨C', hreach, hterm'⟩ := ih C₁.card hlt (hstep.isClusterPartition hC) rfl
      exact ⟨C', Relation.ReflTransGen.head hstep hreach, hterm'⟩

/-- Every terminal cluster partition admits a valid RepMatch perfect matching. -/
theorem exists_matching_of_terminal {n : ℕ} {σ : Profile n} {C : Finset (RepCluster n)}
    (hC : IsClusterPartition C) (hterm : IsRepMatchTerminal σ C) :
    ∃ M : Equiv.Perm (Fin n),
      ∀ c ∈ C, ∀ a ∈ c.agents, M a ∈ topItems σ c.rep c.agents.card := by
  classical
  have hbij_cluster : ∀ c : RepCluster n,
      Nonempty ({a : Fin n // a ∈ c.agents} ≃
        {b : Fin n // b ∈ topItems σ c.rep c.agents.card}) := by
    intro c
    apply Fintype.card_eq.mp
    simp only [Fintype.card_coe]
    have hle : c.agents.card ≤ n := by
      simpa using Finset.card_le_univ c.agents
    exact (card_topItems_of_le σ c.rep hle).symm
  let eqv : ∀ c : RepCluster n,
      {a : Fin n // a ∈ c.agents} ≃ {b : Fin n // b ∈ topItems σ c.rep c.agents.card} :=
    fun c ↦ Classical.choice (hbij_cluster c)
  let clusterOf : Fin n → RepCluster n := fun a ↦ (hC.covers a).choose
  have hcluster_mem : ∀ a : Fin n, clusterOf a ∈ C := fun a ↦ (hC.covers a).choose_spec.1
  have ha_mem : ∀ a : Fin n, a ∈ (clusterOf a).agents := fun a ↦ (hC.covers a).choose_spec.2
  let f : Fin n → Fin n := fun a ↦ (eqv (clusterOf a) ⟨a, ha_mem a⟩).val
  have hf_mem : ∀ a : Fin n, f a ∈ topItems σ (clusterOf a).rep (clusterOf a).agents.card :=
    fun a ↦ (eqv (clusterOf a) ⟨a, ha_mem a⟩).property
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ heq
    have hce : clusterOf a₁ = clusterOf a₂ := by
      by_contra hne
      have hdisj := hterm (clusterOf a₁) (hcluster_mem a₁) (clusterOf a₂) (hcluster_mem a₂) hne
      exact Finset.disjoint_left.mp hdisj (hf_mem a₁) (heq ▸ hf_mem a₂)
    have haux : ∀ (c₁ c₂ : RepCluster n) (_ : c₁ = c₂)
        (h₁ : a₁ ∈ c₁.agents) (h₂ : a₂ ∈ c₂.agents),
        (eqv c₁ ⟨a₁, h₁⟩).val = (eqv c₂ ⟨a₂, h₂⟩).val → a₁ = a₂ := by
      rintro c _ rfl h₁ h₂ heq'
      exact congrArg Subtype.val ((eqv c).injective (Subtype.ext heq'))
    exact haux (clusterOf a₁) (clusterOf a₂) hce (ha_mem a₁) (ha_mem a₂) heq
  let M : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨M, fun c hc a ha ↦ ?_⟩
  have hce : clusterOf a = c := hC.eq_of_mem (hcluster_mem a) hc (ha_mem a) ha
  simpa [M, hce] using hf_mem a

/-- For every ordinal preference profile `σ`, Algorithm 1 admits at least one valid output
matching (non-vacuity and termination of Algorithm 1). -/
theorem exists_repMatchOutput {n : ℕ} (σ : Profile n) :
    ∃ M : Equiv.Perm (Fin n), RepMatchOutput σ M := by
  obtain ⟨C, hreach, hterm⟩ :=
    exists_terminal_of_isClusterPartition σ (isClusterPartition_repMatchInit n)
  have hC := isClusterPartition_of_reflTransGen (isClusterPartition_repMatchInit n) hreach
  obtain ⟨M, hM⟩ := exists_matching_of_terminal hC hterm
  exact ⟨M, C, hreach, hterm, hM⟩

/-- A deterministic realization of Algorithm 1 (`alg:rep-match`), fixing arbitrary tie-breaking. -/
noncomputable def repMatchMechanism {n : ℕ} (σ : Profile n) : Equiv.Perm (Fin n) :=
  (exists_repMatchOutput σ).choose

/-- Membership characterization for `repMatchInit n`. -/
theorem mem_repMatchInit_iff {n : ℕ} {c : RepCluster n} :
    c ∈ repMatchInit n ↔ ∃ a : Fin n, c = ⟨{a}, a, Finset.mem_singleton_self a⟩ := by
  simp [repMatchInit, eq_comm]

/-- Characterization of a single `RepMatchStep`. -/
theorem repMatchStep_iff {n : ℕ} {σ : Profile n} {C C' : Finset (RepCluster n)} :
    RepMatchStep σ C C' ↔
      ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ c₂.agents.card ≤ c₁.agents.card ∧
        (∃ b : Fin n, b ∈ topItems σ c₁.rep c₁.agents.card ∧
          b ∈ topItems σ c₂.rep c₂.agents.card) ∧
        C' = insert (mergeCluster c₁ c₂) ((C.erase c₁).erase c₂) := by
  rfl

/-- Any singleton clustering `{c}` is trivially terminal for Algorithm 1. -/
theorem isRepMatchTerminal_singleton {n : ℕ} (σ : Profile n) (c : RepCluster n) :
    IsRepMatchTerminal σ {c} := by
  intro c₁ hc₁ c₂ hc₂ hne
  rw [Finset.mem_singleton] at hc₁ hc₂
  exact absurd (hc₁.trans hc₂.symm) hne

/-- Characterization of `RepMatchOutput`. -/
theorem repMatchOutput_iff {n : ℕ} {σ : Profile n} {M : Equiv.Perm (Fin n)} :
    RepMatchOutput σ M ↔
      ∃ C : Finset (RepCluster n),
        Relation.ReflTransGen (RepMatchStep σ) (repMatchInit n) C ∧
        IsRepMatchTerminal σ C ∧
        ∀ c ∈ C, ∀ a ∈ c.agents, M a ∈ topItems σ c.rep c.agents.card := by
  rfl

/-- `repMatchMechanism σ` is always a valid output of Algorithm 1. -/
theorem repMatchMechanism_spec {n : ℕ} (σ : Profile n) :
    RepMatchOutput σ (repMatchMechanism σ) :=
  (exists_repMatchOutput σ).choose_spec

end Papers.arxiv_2510_05460
