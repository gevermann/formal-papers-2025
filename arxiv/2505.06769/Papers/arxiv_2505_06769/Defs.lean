module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Mahdi JafariRaviz,
   Raimundo Saona, Jakub Svoboda, "Value Iteration with Guessing for Markov Chains and Markov
   Decision Processes", arXiv:2505.06769, https://arxiv.org/abs/2505.06769, DOI:
   https://doi.org/10.1007/978-3-031-90653-4_11. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_06769/README.md.
-/

public import PaperLib.Probability.MarkovChain.AbsorbingBellman

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Preliminaries: Markov Decision Processes, Markov Chains, Objectives, and Bellman Operators

Section 2 (`main.tex:310–478`), Definitions 1–3 (`main.tex:500–564`), Definition 5
(`main.tex:1189–1192`), Definition 6 (`\label{def:MEC}`, `main.tex:1564–1573`), and Appendix D
(`main.tex:1626–1642`) of `arXiv:2505.06769` under standard Lean axioms:

* Finite MDPs (`MDP S`), positional strategies (`MDP.Strategy`), Markov chains
  (`MDP.nonempty_unique_strategy_iff_isMarkovChain`), and `MDP.minTransProb`.
* End components (`MDP.IsEndComponent`, `MDP.IsMEC`) and `MDP.isContracting_iff_no_endComponent`.
* Weighted Reachability (`ReachObj`, `valReach`) and SSP (`SSPObj`, `valSSP`), Bellman operators,
  and the Section 2 VI error bound (`reach_vi_error_bound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_06769

open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Topology

section MDPCarrier

/-- A finite **Markov Decision Process (MDP)** (`main.tex:318–337`) on state space `S`, with states
partitioned into decision states (`isProb s = false`, `S_d`) and probabilistic states
(`isProb s = true`, `S_p`), nonempty outgoing neighbor sets `edges s`, and probability transition
distributions `prob s : PMF S` on probabilistic states whose support equals `edges s`. -/
@[ext] structure MDP (S : Type*) [Fintype S] where
  /-- State label: `true` for probabilistic states (`S_p`), `false` for decision states (`S_d`). -/
  isProb : S → Bool
  /-- Outgoing edges `E(s)` from each state `s`. -/
  edges : S → Set S
  /-- Transition distribution `δ(s) ∈ Δ(S)` at probabilistic states. -/
  prob : S → PMF S
  /-- Every state has at least one outgoing edge (`main.tex:331(a)`). -/
  edges_nonempty : ∀ s : S, (edges s).Nonempty
  /-- For probabilistic states `s ∈ S_p`, `E(s) = {s' : δ(s, s') > 0}` (`main.tex:331(b)`). -/
  edges_prob_iff : ∀ s : S, isProb s = true → ∀ s' : S, s' ∈ edges s ↔ prob s s' ≠ 0

variable {S : Type*} [Fintype S]

/-- Decision-state set `S_d = {s | isProb s = false}` (`main.tex:323`). -/
@[expose] def MDP.decisionStates (P : MDP S) : Set S :=
  {s : S | P.isProb s = false}

/-- Probabilistic-state set `S_p = {s | isProb s = true}` (`main.tex:323`). -/
@[expose] def MDP.probStates (P : MDP S) : Set S :=
  {s : S | P.isProb s = true}

/-- The state space `S` is the disjoint union of `decisionStates` and `probStates`. -/
theorem MDP.disjoint_decisionStates_probStates (P : MDP S) :
    Disjoint P.decisionStates P.probStates ∧ P.decisionStates ∪ P.probStates = Set.univ := by
  refine ⟨Set.disjoint_left.mpr fun s hd hp ↦ ?_, Set.ext fun s ↦ ?_⟩
  · change P.isProb s = false at hd
    change P.isProb s = true at hp
    rw [hd] at hp; exact Bool.false_ne_true hp
  · simp only [Set.mem_union, Set.mem_univ, iff_true, MDP.decisionStates, MDP.probStates,
      Set.mem_ofPred_eq]
    cases P.isProb s <;> simp

/-- A **positional strategy** `σ : S_d → S` (`main.tex:338–344`) chooses an outgoing neighbor
`choose s ∈ E(s)` at every decision state `s ∈ S_d` (normalized to `s` on `S_p` so strategies are
determined uniquely by their choices on `S_d`). -/
@[ext] structure MDP.Strategy (P : MDP S) where
  /-- Successor choice at decision states. -/
  choose : S → S
  /-- Every decision state transitions along a valid edge `σ(s) ∈ E(s)`. -/
  choose_mem : ∀ s : S, P.isProb s = false → choose s ∈ P.edges s
  /-- Canonical normalization on probabilistic states (`Strategy` is bijective with `Π s ∈ S_d,
  E(s)`).
  -/
  choose_prob : ∀ s : S, P.isProb s = true → choose s = s

instance (P : MDP S) : Nonempty P.Strategy :=
  ⟨{ choose := fun s ↦ if P.isProb s = true then s else (P.edges_nonempty s).some
     choose_mem := fun s hs ↦ by simp [hs, (P.edges_nonempty s).some_mem]
     choose_prob := fun s hs ↦ by simp [hs] }⟩

/-- Finite type structure on positional strategies `Σ` (`main.tex:342`). -/
instance (P : MDP S) : Fintype P.Strategy := by
  classical
  refine Fintype.ofInjective (MDP.Strategy.choose) fun σ₁ σ₂ h ↦ ?_
  ext s; exact congrFun h s

/-- An MDP `P` is a **Markov Chain (MC)** (`main.tex:345–349`) if every decision state has a unique
successor (`|E(s)| = 1`). -/
@[expose] def MDP.IsMarkovChain (P : MDP S) : Prop :=
  ∀ s : S, P.isProb s = false → ∃! s' : S, s' ∈ P.edges s

/-- Equivalence of the two Section 2 characterizations of Markov chains (`main.tex:346–347`): an
MDP has a unique positional strategy if and only if every decision state has a unique outgoing
edge. -/
theorem MDP.nonempty_unique_strategy_iff_isMarkovChain (P : MDP S) :
    Nonempty (Unique P.Strategy) ↔ P.IsMarkovChain := by
  classical
  constructor
  · rintro ⟨hU⟩ s hs
    obtain ⟨s₀, hs₀⟩ := P.edges_nonempty s
    refine ⟨(default : P.Strategy).choose s, (default : P.Strategy).choose_mem s hs,
      fun s' hs' ↦ ?_⟩
    let σ' : P.Strategy :=
      { choose := fun x ↦ if x = s then s' else (default : P.Strategy).choose x
        choose_mem := fun x hx ↦ by
          by_cases hxs : x = s
          · subst hxs; simp [hs']
          · simp [hxs, (default : P.Strategy).choose_mem x hx]
        choose_prob := fun x hx ↦ by
          have hxs : x ≠ s := fun h ↦ by subst h; rw [hs] at hx; exact Bool.false_ne_true hx
          simp [hxs, (default : P.Strategy).choose_prob x hx] }
    have heq : σ' = default := hU.eq_default σ'
    simpa [σ'] using congrArg (fun τ : P.Strategy ↦ τ.choose s) heq
  · intro hMC
    refine ⟨{ default := Classical.arbitrary P.Strategy, uniq := fun σ ↦ ?_ }⟩
    ext s
    cases hb : P.isProb s
    · obtain ⟨u, _, hu_uniq⟩ := hMC s hb
      rw [hu_uniq _ (σ.choose_mem s hb),
        hu_uniq _ ((Classical.arbitrary P.Strategy).choose_mem s hb)]
    · rw [σ.choose_prob s hb, (Classical.arbitrary P.Strategy).choose_prob s hb]

/-- The discrete-time Markov chain `Cslib.Probability.MarkovChain S` induced by `P` and a
positional strategy `σ` (`main.tex:348`). -/
def MDP.inducedChain (P : MDP S) (σ : P.Strategy) : Cslib.Probability.MarkovChain S where
  step s := if P.isProb s = true then P.prob s else PMF.pure (σ.choose s)

/-- At a probabilistic state `s`, `P.inducedChain σ s = P.prob s`. -/
@[simp] theorem MDP.inducedChain_of_isProb (P : MDP S) (σ : P.Strategy) {s : S}
    (hs : P.isProb s = true) : P.inducedChain σ s = P.prob s := by
  simp [MDP.inducedChain, hs]

/-- At a decision state `s`, `P.inducedChain σ s = PMF.pure (σ.choose s)`. -/
@[simp] theorem MDP.inducedChain_of_not_isProb (P : MDP S) (σ : P.Strategy) {s : S}
    (hs : P.isProb s = false) : P.inducedChain σ s = PMF.pure (σ.choose s) := by
  simp [MDP.inducedChain, hs]

/-- In a Markov chain `M` (`M.IsMarkovChain`), all strategies induce the exact same transition
kernel (`M.mcChain`). -/
@[expose] def MDP.mcChain (M : MDP S) : Cslib.Probability.MarkovChain S :=
  M.inducedChain (Classical.arbitrary M.Strategy)

/-- Independence of `M.inducedChain σ` from `σ` when `M.IsMarkovChain`. -/
theorem MDP.inducedChain_eq_mcChain {M : MDP S} (hMC : M.IsMarkovChain) (σ : M.Strategy) :
    M.inducedChain σ = M.mcChain := by
  obtain ⟨hU⟩ := (M.nonempty_unique_strategy_iff_isMarkovChain).mpr hMC
  rw [MDP.mcChain, Subsingleton.elim σ (Classical.arbitrary M.Strategy)]

/-- At a probabilistic state `s`, `M.mcChain s = M.prob s`. -/
@[simp] theorem MDP.mcChain_of_isProb (M : MDP S) {s : S} (hs : M.isProb s = true) :
    M.mcChain s = M.prob s := by
  simp [MDP.mcChain, hs]

/-- At a decision state with singleton outgoing edge set `{u}`, `M.mcChain s = PMF.pure u`. -/
theorem MDP.mcChain_of_edges_eq_singleton {M : MDP S} {s u : S}
    (hs : M.isProb s = false) (he : M.edges s = {u}) : M.mcChain s = PMF.pure u := by
  have hmem : (Classical.arbitrary M.Strategy).choose s ∈ M.edges s :=
    (Classical.arbitrary M.Strategy).choose_mem s hs
  rw [he, Set.mem_singleton_iff] at hmem
  simp [MDP.mcChain, hs, hmem]

/-- In a Markov chain `M`, at a decision state `s` with outgoing neighbor `u ∈ M.edges s`,
`M.mcChain s = PMF.pure u`. -/
theorem MDP.mcChain_of_isMarkovChain_not_isProb {M : MDP S} (hMC : M.IsMarkovChain) {s u : S}
    (hs : M.isProb s = false) (hu : u ∈ M.edges s) : M.mcChain s = PMF.pure u := by
  obtain ⟨u₀, _, huniq⟩ := hMC s hs
  have hch : (Classical.arbitrary M.Strategy).choose s = u :=
    (huniq _ ((Classical.arbitrary M.Strategy).choose_mem s hs)).trans (huniq u hu).symm
  simp [MDP.mcChain, hs, hch]

/-- The induced MDP `P_σ` (`main.tex:348`) where each decision state `s ∈ S_d` has singleton edge
set `{σ(s)}`. -/
def MDP.induceMC (P : MDP S) (σ : P.Strategy) : MDP S where
  isProb := P.isProb
  edges s := if P.isProb s = true then P.edges s else {σ.choose s}
  prob := P.prob
  edges_nonempty s := by
    cases hb : P.isProb s
    · simp
    · simpa [hb] using P.edges_nonempty s
  edges_prob_iff s hs s' := by
    simpa [hs] using P.edges_prob_iff s hs s'

@[simp] theorem MDP.induceMC_isProb (P : MDP S) (σ : P.Strategy) (s : S) :
    (P.induceMC σ).isProb s = P.isProb s := by rfl

@[simp] theorem MDP.induceMC_prob (P : MDP S) (σ : P.Strategy) (s : S) :
    (P.induceMC σ).prob s = P.prob s := by rfl

@[simp] theorem MDP.induceMC_edges_of_isProb (P : MDP S) (σ : P.Strategy) {s : S}
    (hs : P.isProb s = true) : (P.induceMC σ).edges s = P.edges s := by
  simp [MDP.induceMC, hs]

@[simp] theorem MDP.induceMC_edges_of_not_isProb (P : MDP S) (σ : P.Strategy) {s : S}
    (hs : P.isProb s = false) : (P.induceMC σ).edges s = {σ.choose s} := by
  simp [MDP.induceMC, hs]

/-- `P.induceMC σ` is always a Markov chain (`IsMarkovChain`). -/
theorem MDP.isMarkovChain_induceMC (P : MDP S) (σ : P.Strategy) :
    (P.induceMC σ).IsMarkovChain := by
  intro s hs
  change P.isProb s = false at hs
  exact ⟨σ.choose s, by simp [MDP.induceMC, hs], fun y hy ↦ by simpa [MDP.induceMC, hs] using hy⟩

/-- The transition kernel of `P.induceMC σ` equals `P.inducedChain σ`. -/
theorem MDP.mcChain_induceMC (P : MDP S) (σ : P.Strategy) :
    (P.induceMC σ).mcChain = P.inducedChain σ := by
  let σ₀ : (P.induceMC σ).Strategy :=
    { choose := σ.choose
      choose_mem := fun s hs ↦ by change P.isProb s = false at hs; simp [MDP.induceMC, hs]
      choose_prob := σ.choose_prob }
  rw [← MDP.inducedChain_eq_mcChain (P.isMarkovChain_induceMC σ) σ₀]
  ext s s'; rfl

/-- Smallest positive transition probability `δ_min` (`\smallTransition`, `main.tex:327`) of `P`,
equal to `1` when `P` has no probabilistic states. -/
@[expose] def MDP.minTransProb (P : MDP S) : ℝ := by
  classical
  exact if h : ((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦
      P.isProb p.1 = true ∧ P.prob p.1 p.2 ≠ 0).Nonempty then
    (((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦
      P.isProb p.1 = true ∧ P.prob p.1 p.2 ≠ 0).image
      fun p : S × S ↦ (P.prob p.1 p.2).toReal).min' (h.image _)
  else 1

/-- `P.minTransProb` is strictly positive. -/
theorem MDP.minTransProb_pos (P : MDP S) : 0 < P.minTransProb := by
  classical
  unfold MDP.minTransProb
  split_ifs with h
  · have hy := Finset.min'_mem
      (((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦
        P.isProb p.1 = true ∧ P.prob p.1 p.2 ≠ 0).image
        fun p : S × S ↦ (P.prob p.1 p.2).toReal) (h.image _)
    rcases Finset.mem_image.mp hy with ⟨p, hp, hp_eq⟩
    rw [← hp_eq]
    exact ENNReal.toReal_pos (Finset.mem_filter.mp hp).2.2 ((P.prob p.1).apply_ne_top p.2)
  · exact zero_lt_one

/-- `P.minTransProb ≤ 1`. -/
theorem MDP.minTransProb_le_one (P : MDP S) : P.minTransProb ≤ 1 := by
  classical
  unfold MDP.minTransProb
  split_ifs with h
  · rcases h with ⟨p, hp⟩
    exact (Finset.min'_le _ ((P.prob p.1 p.2).toReal)
      (Finset.mem_image_of_mem (fun q : S × S ↦ (P.prob q.1 q.2).toReal) hp)).trans
      (ENNReal.toReal_mono ENNReal.one_ne_top ((P.prob p.1).coe_le_one p.2))
  · exact le_rfl

/-- Every positive probabilistic transition in `P` has weight at least `P.minTransProb`. -/
theorem MDP.minTransProb_le_prob {P : MDP S} {s s' : S} (hs : P.isProb s = true)
    (hpos : P.prob s s' ≠ 0) : P.minTransProb ≤ (P.prob s s').toReal := by
  classical
  have hmem : (s, s') ∈ (Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦
      P.isProb p.1 = true ∧ P.prob p.1 p.2 ≠ 0 := by simp [hs, hpos]
  have hne : ((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦
      P.isProb p.1 = true ∧ P.prob p.1 p.2 ≠ 0).Nonempty := ⟨(s, s'), hmem⟩
  simp only [MDP.minTransProb, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun q : S × S ↦ (P.prob q.1 q.2).toReal) hmem)

/-- `P.induceMC σ` preserves `minTransProb` (`(P.induceMC σ).minTransProb = P.minTransProb`). -/
@[simp] theorem MDP.minTransProb_induceMC (P : MDP S) (σ : P.Strategy) :
    (P.induceMC σ).minTransProb = P.minTransProb := by
  rfl

/-- Greatest-lower-bound characterization of `P.minTransProb` for bounds `c ≤ 1`. -/
theorem MDP.le_minTransProb {P : MDP S} {c : ℝ} (hc1 : c ≤ 1)
    (h : ∀ s s', P.isProb s = true → P.prob s s' ≠ 0 → c ≤ (P.prob s s').toReal) :
    c ≤ P.minTransProb := by
  classical
  unfold MDP.minTransProb
  split_ifs with hne
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨⟨a, b⟩, hab, rfl⟩
    rcases (Finset.mem_filter.mp hab).2 with ⟨hpa, hpne⟩
    exact h a b hpa hpne
  · exact hc1

/-- When `P` has no probabilistic states, `P.minTransProb = 1`. -/
@[simp] theorem MDP.minTransProb_eq_one_of_forall_not_isProb {P : MDP S}
    (h : ∀ s, P.isProb s = false) : P.minTransProb = 1 :=
  le_antisymm P.minTransProb_le_one
    (MDP.le_minTransProb le_rfl fun s _ hs ↦ by rw [h s] at hs; exact absurd hs Bool.false_ne_true)

/-- For every positional strategy `σ`, `P.minTransProb ≤ minPosProb (P.inducedChain σ)`. -/
theorem MDP.minTransProb_le_minPosProb_inducedChain (P : MDP S) (σ : P.Strategy) :
    P.minTransProb ≤ minPosProb (P.inducedChain σ) := by
  refine le_minPosProb P.minTransProb_le_one fun a b hne ↦ ?_
  cases hpa : P.isProb a
  · classical
    rw [MDP.inducedChain_of_not_isProb P σ hpa, PMF.pure_apply] at hne ⊢
    by_cases hb : b = σ.choose a
    · simp [hb, P.minTransProb_le_one]
    · simp [hb] at hne
  · rw [MDP.inducedChain_of_isProb P σ hpa] at hne ⊢
    exact P.minTransProb_le_prob hpa hne

/-- An infinite **play** `ω : ℕ → S` (`main.tex:350–354`) is an infinite path in `G_P`. -/
def MDP.IsPlay (P : MDP S) (ω : ℕ → S) : Prop :=
  ∀ t : ℕ, ω (t + 1) ∈ P.edges (ω t)

/-- A state `s` is **absorbing** (or a sink, `main.tex:362`) if `E(s) = {s}`. -/
abbrev MDP.IsAbsorbing (P : MDP S) (s : S) : Prop :=
  P.edges s = {s}

/-- At an absorbing state `s`, `P.inducedChain σ s = PMF.pure s` for every strategy `σ`. -/
theorem MDP.inducedChain_of_isAbsorbing {P : MDP S} {s : S} (hs : P.IsAbsorbing s)
    (σ : P.Strategy) : P.inducedChain σ s = PMF.pure s := by
  cases hps : P.isProb s
  · have hmem : σ.choose s ∈ P.edges s := σ.choose_mem s hps
    rw [hs, Set.mem_singleton_iff] at hmem; simp [hps, hmem]
  · ext x
    by_cases hxs : x = s
    · subst hxs
      have hzero : ∀ y ≠ x, P.prob x y = 0 := fun y hy ↦ by
        by_contra hne
        have hy_mem : y ∈ P.edges x := (P.edges_prob_iff x hps y).mpr hne
        rw [hs, Set.mem_singleton_iff] at hy_mem; exact hy hy_mem
      have hsum : ∑ y : S, P.prob x y = 1 := by rw [← (P.prob x).tsum_coe, tsum_fintype]
      rw [Finset.sum_eq_single x (fun y _ hy ↦ hzero y hy) (by simp)] at hsum
      simp [hps, hsum]
    · classical
      have hx_not : x ∉ P.edges s := by rw [hs, Set.mem_singleton_iff]; exact hxs
      have hzero : P.prob s x = 0 :=
        by_contra fun hne ↦ hx_not ((P.edges_prob_iff s hps x).mpr hne)
      simp [hps, hzero, PMF.pure_apply, hxs]

/-- At an absorbing state `s`, `M.mcChain s = PMF.pure s`. -/
theorem MDP.mcChain_of_isAbsorbing {M : MDP S} {s : S} (hs : M.IsAbsorbing s) :
    M.mcChain s = PMF.pure s :=
  M.inducedChain_of_isAbsorbing hs _

/-- Number of directed edges `|E|` (`\numNeighbors`, `main.tex:121, 330`) in the labeled graph of
`P`. -/
@[expose] def MDP.numEdges (P : MDP S) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun p : S × S ↦ p.2 ∈ P.edges p.1).card

end MDPCarrier

section EndComponentsAndContracting

variable {S : Type*} [Fintype S]

/-- Induced-subgraph path reachability inside `U ⊆ S` (`main.tex:1566–1571`). -/
@[expose] def MDP.ReachesInSubgraph (P : MDP S) (U : Set S) (x y : S) : Prop :=
  Relation.ReflTransGen (fun a b ↦ a ∈ U ∧ b ∈ U ∧ b ∈ P.edges a) x y

/-- **End Component** (`main.tex:427–432`, `\label{def:MEC}` `main.tex:1564–1573`): a nonempty
subset `U ⊆ S` of states such that (a) `U` is closed at probabilistic states (`∀ s ∈ U ∩ S_p,
E(s) ⊆ U`), (b) every state in `U` has at least one successor in `U` (non-trivial induced subgraph
transitions), and (c) the induced subgraph on `U` is strongly connected. -/
structure MDP.IsEndComponent (P : MDP S) (U : Set S) : Prop where
  /-- An end component is nonempty. -/
  nonempty : U.Nonempty
  /-- Probabilistic closure (`main.tex:1569`). -/
  prob_closed : ∀ s ∈ U, P.isProb s = true → P.edges s ⊆ U
  /-- Every state in `U` has an outgoing edge staying inside `U`. -/
  has_internal_edge : ∀ s ∈ U, ∃ s' ∈ U, s' ∈ P.edges s
  /-- Strong connectivity of the induced subgraph on `U` (`main.tex:1570`). -/
  strongly_connected : ∀ x ∈ U, ∀ y ∈ U, P.ReachesInSubgraph U x y

/-- **Maximal End Component (MEC)** (`\label{def:MEC}`, `main.tex:1564–1573`): an end component that
is maximal with respect to set inclusion. -/
@[expose] def MDP.IsMEC (P : MDP S) (U : Set S) : Prop :=
  P.IsEndComponent U ∧ ∀ V : Set S, P.IsEndComponent V → U ⊆ V → V = U

/-- An MDP `P` is **contracting** (or halting after collapsing MECs, `main.tex:292, 444–448`) with
respect to target set `T` if under every positional strategy `σ`, every state reaches `T` in
`P.inducedChain σ`. -/
@[expose] def MDP.IsContracting (P : MDP S) (T : Set S) : Prop :=
  ∀ σ : P.Strategy, AllReachSet (P.inducedChain σ) T

/-- Characterization of `MDP.IsContracting` via absence of end components outside `T`
(`main.tex:442–448`, Appendix D `main.tex:1626–1641`): every positional strategy reaches `T` from
all states if and only if `S \ T` contains no end component of `P`. -/
theorem MDP.isContracting_iff_no_endComponent (P : MDP S) (T : Set S) :
    P.IsContracting T ↔ ∀ U : Set S, U ⊆ Tᶜ → ¬ P.IsEndComponent U := by
  classical
  constructor
  · intro hC U hUT hEC
    -- Construct a positional strategy trapping all plays inside `U`.
    let σ : P.Strategy :=
      { choose := fun s ↦
          if hsU : s ∈ U ∧ P.isProb s = false then
            (hEC.has_internal_edge s hsU.1).choose
          else if P.isProb s = true then s
          else (P.edges_nonempty s).some
        choose_mem := fun s hs ↦ by
          by_cases hsU : s ∈ U
          · simp [hsU, hs, (hEC.has_internal_edge s hsU).choose_spec.2]
          · simp [hsU, hs, (P.edges_nonempty s).some_mem]
        choose_prob := fun s hs ↦ by simp [hs] }
    have hclosed : ∀ a ∈ U, ∀ b, P.inducedChain σ a b ≠ 0 → b ∈ U := by
      intro a ha b hne
      cases hpa : P.isProb a
      · have hch : b = σ.choose a := by
          by_contra hne_b
          simp [MDP.inducedChain, hpa, PMF.pure_apply, hne_b] at hne
        rw [hch]; simp only [σ, ha, hpa, and_self, dite_true]
        exact (hEC.has_internal_edge a ha).choose_spec.1
      · have hprob : P.prob a b ≠ 0 := by simpa [MDP.inducedChain, hpa] using hne
        exact hEC.prob_closed a ha hpa ((P.edges_prob_iff a hpa b).mpr hprob)
    rcases hEC.nonempty with ⟨u₀, hu₀⟩
    rcases hC σ u₀ with ⟨t, htT, hpath⟩
    have hpreserve : ∀ x, Relation.ReflTransGen (fun x y ↦ P.inducedChain σ x y ≠ 0) x t →
        x ∈ U → t ∈ U := by
      intro x hxt
      induction hxt using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | @head p q hpq _ ihp => exact fun hp ↦ ihp (hclosed p hp q hpq)
    exact hUT (hpreserve u₀ hpath hu₀) htT
  · intro hno σ s₀
    by_contra hnot
    let R : S → S → Prop := fun a b ↦ P.inducedChain σ a b ≠ 0
    let Cset : Finset S := Finset.univ.filter fun x ↦ Relation.ReflTransGen R s₀ x
    have hs₀C : s₀ ∈ Cset := by simp [Cset, Relation.ReflTransGen.refl]
    let closedSubs : Finset (Finset S) :=
      Finset.univ.filter fun W : Finset S ↦
        W.Nonempty ∧ W ⊆ Cset ∧ ∀ a ∈ W, ∀ b, R a b → b ∈ W
    have hC_in : Cset ∈ closedSubs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨s₀, hs₀C⟩, Finset.Subset.refl _, ?_⟩⟩
      intro a ha b hab; simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.tail hab
    obtain ⟨U₀, hU₀_mem, hU₀_min⟩ :=
      Finset.exists_min_image closedSubs Finset.card ⟨Cset, hC_in⟩
    rcases (Finset.mem_filter.mp hU₀_mem).2 with ⟨hU₀_ne, hU₀_sub, hU₀_closed⟩
    let U : Set S := ↑U₀
    have hUT : U ⊆ Tᶜ := fun u hu huT ↦
      hnot ⟨u, huT, (Finset.mem_filter.mp (hU₀_sub hu)).2⟩
    refine hno U hUT
      { nonempty := Finset.coe_nonempty.mpr hU₀_ne
        prob_closed := ?_
        has_internal_edge := ?_
        strongly_connected := ?_ }
    · intro s hsU hps y hy
      have hprob : P.prob s y ≠ 0 := (P.edges_prob_iff s hps y).mp hy
      have hR : R s y := by simpa [R, MDP.inducedChain, hps] using hprob
      exact hU₀_closed s hsU y hR
    · intro s hsU
      obtain ⟨y, hy⟩ : ∃ y, R s y := by
        by_contra! hall
        have hsum : ∑ y : S, P.inducedChain σ s y = 1 := by
          rw [← (P.inducedChain σ s).tsum_coe, tsum_fintype]
        have hall0 : ∀ y : S, P.inducedChain σ s y = 0 := fun y ↦ not_not.mp (hall y)
        simp [hall0] at hsum
      refine ⟨y, hU₀_closed s hsU y hy, ?_⟩
      cases hps : P.isProb s
      · have hy_eq : y = σ.choose s := by
          by_contra hne
          simp [R, MDP.inducedChain, hps, PMF.pure_apply, hne] at hy
        rw [hy_eq]; exact σ.choose_mem s hps
      · have hprob : P.prob s y ≠ 0 := by simpa [R, MDP.inducedChain, hps] using hy
        exact (P.edges_prob_iff s hps y).mpr hprob
    · intro x hxU y hyU
      let ReachX : Finset S := U₀.filter fun z ↦ P.ReachesInSubgraph U x z
      have hxR : x ∈ ReachX := Finset.mem_filter.mpr ⟨hxU, Relation.ReflTransGen.refl⟩
      have hReachX_in : ReachX ∈ closedSubs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨x, hxR⟩,
          (Finset.filter_subset _ U₀).trans hU₀_sub, ?_⟩⟩
        intro a ha b hab
        rcases Finset.mem_filter.mp ha with ⟨haU, hxa⟩
        have hbU : b ∈ U₀ := hU₀_closed a haU b hab
        have hba_edge : b ∈ P.edges a := by
          cases hpa : P.isProb a
          · have hb_eq : b = σ.choose a := by
              by_contra hne
              simp [R, MDP.inducedChain, hpa, PMF.pure_apply, hne] at hab
            rw [hb_eq]; exact σ.choose_mem a hpa
          · exact (P.edges_prob_iff a hpa b).mpr (by simpa [R, MDP.inducedChain, hpa] using hab)
        exact Finset.mem_filter.mpr ⟨hbU, hxa.tail ⟨haU, hbU, hba_edge⟩⟩
      have hcard_le : U₀.card ≤ ReachX.card := hU₀_min ReachX hReachX_in
      have heq : ReachX = U₀ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ U₀) hcard_le
      have hyU₀ : y ∈ U₀ := hyU
      rw [← heq] at hyU₀; exact (Finset.mem_filter.mp hyU₀).2

end EndComponentsAndContracting

section ObjectivesAndBellman

variable {S : Type*} [Fintype S]

/-- **Weighted Reachability Objective** (`main.tex:366–370`): a nonempty target set `T ⊆ S` of
absorbing states together with nonnegative target weights `w : S → ℝ` (`0 ≤ w(s)` for `s ∈ T`). -/
structure ReachObj (P : MDP S) where
  /-- Target set `T ⊆ S`. -/
  target : Set S
  /-- Nonemptiness of `T` (so `w_min` and `w_max` over `T` are well-defined). -/
  target_nonempty : target.Nonempty
  /-- Every state in `T` is absorbing (`E(s) = {s}`). -/
  target_absorbing : ∀ s ∈ target, P.IsAbsorbing s
  /-- Terminal weight function `w`. -/
  weight : S → ℝ
  /-- Nonnegativity of `w` on `T`. -/
  weight_nonneg : ∀ s ∈ target, 0 ≤ weight s

/-- **Stochastic Shortest Path (SSP) Objective** (`main.tex:371–375`): a nonempty target set `T ⊆ S`
of absorbing states together with strictly positive state weights `w : S → (0, ∞)`. -/
structure SSPObj (P : MDP S) where
  /-- Target set `T ⊆ S`. -/
  target : Set S
  /-- Nonemptiness of `T`. -/
  target_nonempty : target.Nonempty
  /-- Every state in `T` is absorbing (`E(s) = {s}`). -/
  target_absorbing : ∀ s ∈ target, P.IsAbsorbing s
  /-- Strictly positive step/target weight function `w : S → (0, ∞)`. -/
  weight : S → ℝ
  /-- Strict positivity `w(s) > 0` on every state `s ∈ S`. -/
  weight_pos : ∀ s : S, 0 < weight s

/-- Minimum target weight `w_min = min {w(s) : s ∈ T}` for Reachability (`main.tex:376`). -/
@[expose] def ReachObj.wMin {P : MDP S} (obj : ReachObj P) : ℝ := by
  classical
  exact ((Finset.univ.filter (· ∈ obj.target)).image obj.weight).min'
    (Finset.Nonempty.image (obj.target_nonempty.elim fun t ht ↦
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩) obj.weight)

/-- Maximum target weight `w_max = max {w(s) : s ∈ T}` for Reachability (`main.tex:376`). -/
@[expose] def ReachObj.wMax {P : MDP S} (obj : ReachObj P) : ℝ := by
  classical
  exact ((Finset.univ.filter (· ∈ obj.target)).image obj.weight).max'
    (Finset.Nonempty.image (obj.target_nonempty.elim fun t ht ↦
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩) obj.weight)

/-- `0 ≤ obj.wMax` for every `ReachObj`. -/
theorem ReachObj.wMax_nonneg {P : MDP S} (obj : ReachObj P) : 0 ≤ obj.wMax := by
  classical
  rcases obj.target_nonempty with ⟨t, ht⟩
  exact (obj.weight_nonneg t ht).trans
    (Finset.le_max' _ (obj.weight t) (Finset.mem_image_of_mem _ (by simp [ht])))

/-- Every target state `s ∈ T` satisfies `0 ≤ w(s) ≤ obj.wMax`. -/
theorem ReachObj.weight_le_wMax {P : MDP S} (obj : ReachObj P) {s : S} (hs : s ∈ obj.target) :
    obj.weight s ≤ obj.wMax := by
  classical
  exact Finset.le_max' _ (obj.weight s) (Finset.mem_image_of_mem _ (by simp [hs]))

/-- Minimum target weight `w_min = min {w(s) : s ∈ T}` for SSP (`main.tex:376`). -/
@[expose] def SSPObj.wMin {P : MDP S} (obj : SSPObj P) : ℝ := by
  classical
  exact ((Finset.univ.filter (· ∈ obj.target)).image obj.weight).min'
    (Finset.Nonempty.image (obj.target_nonempty.elim fun t ht ↦
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩) obj.weight)

/-- Maximum state weight `w_max = max {w(s) : s ∈ S}` across the domain `S` of `w` for SSP
(repaired domain vs target-only `wMaxTarget`, see `README.md` `## Formalization Notes`). -/
@[expose] def SSPObj.wMax {P : MDP S} (obj : SSPObj P) : ℝ := by
  classical
  exact (Finset.univ.image obj.weight).max'
    (Finset.Nonempty.image (obj.target_nonempty.elim fun t _ ↦
      ⟨t, Finset.mem_univ t⟩) obj.weight)

/-- Target-only maximum `max {w(s) : s ∈ T}` (`main.tex:376`), recorded to state the sharp domain
note for SSP initial upper bounds. -/
def SSPObj.wMaxTarget {P : MDP S} (obj : SSPObj P) : ℝ := by
  classical
  exact ((Finset.univ.filter (· ∈ obj.target)).image obj.weight).max'
    (Finset.Nonempty.image (obj.target_nonempty.elim fun t ht ↦
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩) obj.weight)

/-- Upper bound on `obj.wMaxTarget` from bounds on `obj.target`. -/
theorem SSPObj.wMaxTarget_le {P : MDP S} (obj : SSPObj P) {c : ℝ}
    (h : ∀ s ∈ obj.target, obj.weight s ≤ c) : obj.wMaxTarget ≤ c := by
  classical
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
  exact h s (Finset.mem_filter.mp hs).2

/-- Lower bound `obj.weight s ≤ obj.wMaxTarget` for `s ∈ obj.target`. -/
theorem SSPObj.le_wMaxTarget_of_mem {P : MDP S} (obj : SSPObj P) {s : S} (hs : s ∈ obj.target) :
    obj.weight s ≤ obj.wMaxTarget := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (by simp [hs]))

/-- `0 < obj.wMin` for every `SSPObj`. -/
theorem SSPObj.wMin_pos {P : MDP S} (obj : SSPObj P) : 0 < obj.wMin := by
  classical
  have hne : (Finset.univ.filter (· ∈ obj.target)).Nonempty :=
    obj.target_nonempty.elim fun t ht ↦ ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  rcases Finset.mem_image.mp (Finset.min'_mem _ (hne.image obj.weight)) with ⟨s, _, hs_eq⟩
  unfold SSPObj.wMin; rw [← hs_eq]; exact obj.weight_pos s

/-- For every target state `s ∈ T`, `obj.wMin ≤ obj.weight s`. -/
theorem SSPObj.wMin_le_weight_of_mem {P : MDP S} (obj : SSPObj P) {s : S} (hs : s ∈ obj.target) :
    obj.wMin ≤ obj.weight s := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (by simp [hs]))

/-- For every state `s ∈ S`, `obj.weight s ≤ obj.wMax` and `0 < obj.wMax`. -/
theorem SSPObj.weight_le_wMax {P : MDP S} (obj : SSPObj P) (s : S) :
    obj.weight s ≤ obj.wMax := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))

/-- `0 < obj.wMax` for every `SSPObj`. -/
theorem SSPObj.wMax_pos {P : MDP S} (obj : SSPObj P) : 0 < obj.wMax := by
  rcases obj.target_nonempty with ⟨t, _⟩
  exact (obj.weight_pos t).trans_le (obj.weight_le_wMax t)

/-- `obj.wMin ≤ obj.wMax` for every `SSPObj`. -/
theorem SSPObj.wMin_le_wMax {P : MDP S} (obj : SSPObj P) : obj.wMin ≤ obj.wMax := by
  rcases obj.target_nonempty with ⟨t, ht⟩
  exact (obj.wMin_le_weight_of_mem ht).trans (obj.weight_le_wMax t)

/-- Least-upper-bound property of `ReachObj.wMax`. -/
theorem ReachObj.wMax_le_of_forall_le {P : MDP S} (obj : ReachObj P) {c : ℝ}
    (h : ∀ s ∈ obj.target, obj.weight s ≤ c) : obj.wMax ≤ c := by
  classical
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
  exact h s (Finset.mem_filter.mp hs).2

/-- Least-upper-bound property of `SSPObj.wMax`. -/
theorem SSPObj.wMax_le_of_forall_le {P : MDP S} (obj : SSPObj P) {c : ℝ}
    (h : ∀ s : S, obj.weight s ≤ c) : obj.wMax ≤ c := by
  classical
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
  exact h s

/-- Greatest-lower-bound property of `SSPObj.wMin`. -/
theorem SSPObj.le_wMin_of_forall_ge {P : MDP S} (obj : SSPObj P) {c : ℝ}
    (h : ∀ s ∈ obj.target, c ≤ obj.weight s) : c ≤ obj.wMin := by
  classical
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
  exact h s (Finset.mem_filter.mp hs).2

/-- Optimal **Weighted Reachability Value** `val_P(s; Reach) = max_σ 𝔼_{σ,s}[...]`
(`main.tex:383–384`). -/
@[expose] def valReach (P : MDP S) (obj : ReachObj P) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun σ : P.Strategy ↦
    reachVal (P.inducedChain σ) obj.target obj.weight s

/-- Optimal **SSP Value** `val_P(s; SSP) = min_σ 𝔼_{σ,s}[∑_{t=0}^{t*} w(s_t)]`
(`main.tex:385–386`). -/
@[expose] def valSSP (P : MDP S) (obj : SSPObj P) (s : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun σ : P.Strategy ↦
    sspVal (P.inducedChain σ) obj.target obj.weight s

/-- On a Markov chain `M` (`M.IsMarkovChain`), `valReach M obj` coincides with `reachVal M.mcChain`.
-/
theorem valReach_eq_reachVal_of_isMarkovChain {M : MDP S} (hMC : M.IsMarkovChain)
    (obj : ReachObj M) (s : S) :
    valReach M obj s = reachVal M.mcChain obj.target obj.weight s := by
  unfold valReach; refine le_antisymm (Finset.sup'_le _ _ fun σ _ ↦ ?_) ?_
  · rw [M.inducedChain_eq_mcChain hMC σ]
  · rw [← M.inducedChain_eq_mcChain hMC (Classical.arbitrary M.Strategy)]
    exact Finset.le_sup'
      (f := fun σ : M.Strategy ↦ reachVal (M.inducedChain σ) obj.target obj.weight s)
      (Finset.mem_univ (Classical.arbitrary M.Strategy))

/-- On a Markov chain `M` (`M.IsMarkovChain`), `valSSP M obj` coincides with `sspVal M.mcChain`. -/
theorem valSSP_eq_sspVal_of_isMarkovChain {M : MDP S} (hMC : M.IsMarkovChain)
    (obj : SSPObj M) (s : S) :
    valSSP M obj s = sspVal M.mcChain obj.target obj.weight s := by
  unfold valSSP; refine le_antisymm ?_ (Finset.le_inf' _ _ fun σ _ ↦ ?_)
  · rw [← M.inducedChain_eq_mcChain hMC (Classical.arbitrary M.Strategy)]
    exact Finset.inf'_le
      (f := fun σ : M.Strategy ↦ sspVal (M.inducedChain σ) obj.target obj.weight s)
      (Finset.mem_univ (Classical.arbitrary M.Strategy))
  · rw [M.inducedChain_eq_mcChain hMC σ]

/-- Maximum over outgoing neighbors `max_{s' ∈ E(s)} v(s')` at a state `s`. -/
@[expose] def MDP.maxEdge (P : MDP S) (v : S → ℝ) (s : S) : ℝ := by
  classical
  exact ((Finset.univ.filter (· ∈ P.edges s)).image v).max'
    (Finset.Nonempty.image ((P.edges_nonempty s).elim fun s' hs' ↦
      ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'⟩⟩) v)

/-- Minimum over outgoing neighbors `min_{s' ∈ E(s)} v(s')` at a state `s`. -/
@[expose] def MDP.minEdge (P : MDP S) (v : S → ℝ) (s : S) : ℝ := by
  classical
  exact ((Finset.univ.filter (· ∈ P.edges s)).image v).min'
    (Finset.Nonempty.image ((P.edges_nonempty s).elim fun s' hs' ↦
      ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'⟩⟩) v)

/-- For every `s' ∈ E(s)`, `v s' ≤ P.maxEdge v s`. -/
theorem MDP.le_maxEdge {P : MDP S} (v : S → ℝ) {s s' : S} (hs' : s' ∈ P.edges s) :
    v s' ≤ P.maxEdge v s := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (by simp [hs']))

/-- Attainment of `P.maxEdge v s` at some neighbor `s' ∈ E(s)`. -/
theorem MDP.exists_mem_edges_eq_maxEdge (P : MDP S) (v : S → ℝ) (s : S) :
    ∃ s' ∈ P.edges s, v s' = P.maxEdge v s := by
  classical
  have hne : (Finset.univ.filter (· ∈ P.edges s)).Nonempty :=
    (P.edges_nonempty s).elim fun s' hs' ↦ ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'⟩⟩
  rcases Finset.mem_image.mp (Finset.max'_mem _ (hne.image v)) with ⟨s', hs', hs'_eq⟩
  exact ⟨s', (Finset.mem_filter.mp hs').2, hs'_eq⟩

/-- For every `s' ∈ E(s)`, `P.minEdge v s ≤ v s'`. -/
theorem MDP.minEdge_le {P : MDP S} (v : S → ℝ) {s s' : S} (hs' : s' ∈ P.edges s) :
    P.minEdge v s ≤ v s' := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (by simp [hs']))

/-- Attainment of `P.minEdge v s` at some neighbor `s' ∈ E(s)`. -/
theorem MDP.exists_mem_edges_eq_minEdge (P : MDP S) (v : S → ℝ) (s : S) :
    ∃ s' ∈ P.edges s, v s' = P.minEdge v s := by
  classical
  have hne : (Finset.univ.filter (· ∈ P.edges s)).Nonempty :=
    (P.edges_nonempty s).elim fun s' hs' ↦ ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'⟩⟩
  rcases Finset.mem_image.mp (Finset.min'_mem _ (hne.image v)) with ⟨s', hs', hs'_eq⟩
  exact ⟨s', (Finset.mem_filter.mp hs').2, hs'_eq⟩

/-- **MDP Weighted Reachability Bellman Update** (`\ReachBellman`, `main.tex:403–412, 423`). -/
def reachBellmanMDP (P : MDP S) (T : Set S) (w : S → ℝ) (v : S → ℝ) (s : S) : ℝ :=
  @ite _ (s ∈ T) (Classical.propDecidable _) (w s)
    (if P.isProb s = true then ∑ s' : S, (P.prob s s').toReal * v s' else P.maxEdge v s)

/-- **MDP SSP Bellman Update** (`\SSPBellman`, `main.tex:414–423`). -/
def sspBellmanMDP (P : MDP S) (T : Set S) (w : S → ℝ) (v : S → ℝ) (s : S) : ℝ :=
  @ite _ (s ∈ T) (Classical.propDecidable _) (w s)
    (w s + if P.isProb s = true then ∑ s' : S, (P.prob s s').toReal * v s' else P.minEdge v s)

@[simp] theorem reachBellmanMDP_of_mem (P : MDP S) {T : Set S} (w v : S → ℝ) {s : S}
    (hs : s ∈ T) : reachBellmanMDP P T w v s = w s := by
  simp [reachBellmanMDP, hs]

@[simp] theorem reachBellmanMDP_of_notMem_isProb (P : MDP S) {T : Set S} (w v : S → ℝ) {s : S}
    (hs : s ∉ T) (hp : P.isProb s = true) :
    reachBellmanMDP P T w v s = ∑ s' : S, (P.prob s s').toReal * v s' := by
  simp [reachBellmanMDP, hs, hp]

@[simp] theorem reachBellmanMDP_of_notMem_not_isProb (P : MDP S) {T : Set S} (w v : S → ℝ) {s : S}
    (hs : s ∉ T) (hp : P.isProb s = false) :
    reachBellmanMDP P T w v s = P.maxEdge v s := by
  simp [reachBellmanMDP, hs, hp]

theorem reachBellmanMDP_congr_of_notMem {P₁ P₂ : MDP S} {T₁ T₂ : Set S} {w₁ w₂ v : S → ℝ} {s : S}
    (hs₁ : s ∉ T₁) (hs₂ : s ∉ T₂) (hp : P₁.isProb s = P₂.isProb s)
    (he : P₁.edges s = P₂.edges s) (hpr : P₁.prob s = P₂.prob s) :
    reachBellmanMDP P₁ T₁ w₁ v s = reachBellmanMDP P₂ T₂ w₂ v s := by
  have hmax : P₁.maxEdge v s = P₂.maxEdge v s := by
    refine le_antisymm ?_ ?_
    · obtain ⟨y, hy, hy_eq⟩ := P₁.exists_mem_edges_eq_maxEdge v s
      rw [← hy_eq]; rw [he] at hy; exact P₂.le_maxEdge v hy
    · obtain ⟨y, hy, hy_eq⟩ := P₂.exists_mem_edges_eq_maxEdge v s
      rw [← hy_eq]; rw [← he] at hy; exact P₁.le_maxEdge v hy
  simp only [reachBellmanMDP, ite_eq_right hs₁, ite_eq_right hs₂, hp, hpr, hmax]

@[simp] theorem sspBellmanMDP_of_mem (P : MDP S) {T : Set S} (w v : S → ℝ) {s : S}
    (hs : s ∈ T) : sspBellmanMDP P T w v s = w s := by
  simp [sspBellmanMDP, hs]

@[simp] theorem sspBellmanMDP_of_notMem_isProb (P : MDP S) {T : Set S} (w v : S → ℝ) {s : S}
    (hs : s ∉ T) (hp : P.isProb s = true) :
    sspBellmanMDP P T w v s = w s + ∑ s' : S, (P.prob s s').toReal * v s' := by
  simp [sspBellmanMDP, hs, hp]

@[simp] theorem sspBellmanMDP_of_notMem_not_isProb (P : MDP S) {T : Set S} (w v : S → ℝ) {s : S}
    (hs : s ∉ T) (hp : P.isProb s = false) :
    sspBellmanMDP P T w v s = w s + P.minEdge v s := by
  simp [sspBellmanMDP, hs, hp]

theorem sspBellmanMDP_congr_of_notMem {P₁ P₂ : MDP S} {T₁ T₂ : Set S} {w₁ w₂ v : S → ℝ} {s : S}
    (hs₁ : s ∉ T₁) (hs₂ : s ∉ T₂) (hw : w₁ s = w₂ s) (hp : P₁.isProb s = P₂.isProb s)
    (he : P₁.edges s = P₂.edges s) (hpr : P₁.prob s = P₂.prob s) :
    sspBellmanMDP P₁ T₁ w₁ v s = sspBellmanMDP P₂ T₂ w₂ v s := by
  have hmin : P₁.minEdge v s = P₂.minEdge v s := by
    refine le_antisymm ?_ ?_
    · obtain ⟨y, hy, hy_eq⟩ := P₂.exists_mem_edges_eq_minEdge v s
      rw [← hy_eq]; rw [← he] at hy; exact P₁.minEdge_le v hy
    · obtain ⟨y, hy, hy_eq⟩ := P₁.exists_mem_edges_eq_minEdge v s
      rw [← hy_eq]; rw [he] at hy; exact P₂.minEdge_le v hy
  simp only [sspBellmanMDP, ite_eq_right hs₁, ite_eq_right hs₂, hw, hp, hpr, hmin]

/-- On a Markov chain `M` (`M.IsMarkovChain`), `reachBellmanMDP` agrees identically with
`PaperLib.ProbabilityTheory.reachBellman M.mcChain`. -/
theorem reachBellmanMDP_eq_reachBellman {M : MDP S} (hMC : M.IsMarkovChain) (T : Set S)
    (w v : S → ℝ) :
    reachBellmanMDP M T w v = reachBellman M.mcChain T w v := by
  ext s
  by_cases hs : s ∈ T
  · simp [hs]
  · rw [reachBellman_of_notMem _ _ _ hs]
    cases hps : M.isProb s
    · obtain ⟨u, hu_mem, hu_uniq⟩ := hMC s hps
      obtain ⟨s', hs', heq⟩ := M.exists_mem_edges_eq_maxEdge v s
      rw [reachBellmanMDP_of_notMem_not_isProb M w v hs hps, ← heq, hu_uniq s' hs',
        expectStep_of_eq_pure (M.mcChain_of_isMarkovChain_not_isProb hMC hps hu_mem)]
    · rw [reachBellmanMDP_of_notMem_isProb M w v hs hps,
        expectStep_of_eq_pmf (M.mcChain_of_isProb hps)]

/-- On a Markov chain `M` (`M.IsMarkovChain`), `sspBellmanMDP` agrees identically with
`PaperLib.ProbabilityTheory.sspBellman M.mcChain`. -/
theorem sspBellmanMDP_eq_sspBellman {M : MDP S} (hMC : M.IsMarkovChain) (T : Set S)
    (w v : S → ℝ) :
    sspBellmanMDP M T w v = sspBellman M.mcChain T w v := by
  ext s
  by_cases hs : s ∈ T
  · simp [hs]
  · rw [sspBellman_of_notMem _ _ _ hs]
    cases hps : M.isProb s
    · obtain ⟨u, hu_mem, hu_uniq⟩ := hMC s hps
      obtain ⟨s', hs', heq⟩ := M.exists_mem_edges_eq_minEdge v s
      rw [sspBellmanMDP_of_notMem_not_isProb M w v hs hps, ← heq, hu_uniq s' hs',
        expectStep_of_eq_pure (M.mcChain_of_isMarkovChain_not_isProb hMC hps hu_mem)]
    · rw [sspBellmanMDP_of_notMem_isProb M w v hs hps,
        expectStep_of_eq_pmf (M.mcChain_of_isProb hps)]

/-- Pointwise monotonicity of `reachBellmanMDP`. -/
@[gcongr] theorem reachBellmanMDP_mono {P : MDP S} {T : Set S} {w u v : S → ℝ}
    (h : ∀ s', u s' ≤ v s') (s : S) :
    reachBellmanMDP P T w u s ≤ reachBellmanMDP P T w v s := by
  by_cases hs : s ∈ T
  · simp [hs]
  · simp only [reachBellmanMDP, ite_eq_right hs]
    split_ifs with hps
    · exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (h s') ENNReal.toReal_nonneg
    · obtain ⟨s', hs', heq⟩ := P.exists_mem_edges_eq_maxEdge u s
      rw [← heq]; exact (h s').trans (P.le_maxEdge v hs')

/-- Pointwise monotonicity of `sspBellmanMDP`. -/
@[gcongr] theorem sspBellmanMDP_mono {P : MDP S} {T : Set S} {w u v : S → ℝ}
    (h : ∀ s', u s' ≤ v s') (s : S) :
    sspBellmanMDP P T w u s ≤ sspBellmanMDP P T w v s := by
  by_cases hs : s ∈ T
  · simp [hs]
  · simp only [sspBellmanMDP, ite_eq_right hs]
    split_ifs with hps
    · exact add_le_add le_rfl
        (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (h s') ENNReal.toReal_nonneg)
    · obtain ⟨s', hs', heq⟩ := P.exists_mem_edges_eq_minEdge v s
      rw [← heq]; linarith [P.minEdge_le u hs', h s']

/-- `reachBellmanMDP` dominates `reachBellman (P.inducedChain σ)` for every strategy `σ`. -/
theorem reachBellman_inducedChain_le_reachBellmanMDP (P : MDP S) (T : Set S) (w v : S → ℝ)
    (σ : P.Strategy) (s : S) :
    reachBellman (P.inducedChain σ) T w v s ≤ reachBellmanMDP P T w v s := by
  by_cases hs : s ∈ T
  · simp [hs]
  · rw [reachBellman_of_notMem _ _ _ hs]
    cases hps : P.isProb s
    · rw [reachBellmanMDP_of_notMem_not_isProb P w v hs hps,
        expectStep_of_eq_pure (P.inducedChain_of_not_isProb σ hps)]
      exact P.le_maxEdge v (σ.choose_mem s hps)
    · rw [reachBellmanMDP_of_notMem_isProb P w v hs hps,
        expectStep_of_eq_pmf (P.inducedChain_of_isProb σ hps)]

/-- Greedy maximizing positional strategy achieving `reachBellman = reachBellmanMDP`. -/
def reachGreedyStrategy (P : MDP S) (v : S → ℝ) : P.Strategy where
  choose s := if P.isProb s = true then s else (P.exists_mem_edges_eq_maxEdge v s).choose
  choose_mem s hs := by
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    exact (P.exists_mem_edges_eq_maxEdge v s).choose_spec.1
  choose_prob s hs := by simp [hs]

/-- `reachGreedyStrategy P v` attains `reachBellmanMDP` pointwise. -/
theorem reachBellman_reachGreedyStrategy (P : MDP S) (T : Set S) (w v : S → ℝ) (s : S) :
    reachBellman (P.inducedChain (reachGreedyStrategy P v)) T w v s =
      reachBellmanMDP P T w v s := by
  by_cases hs : s ∈ T
  · simp [hs]
  · rw [reachBellman_of_notMem _ _ _ hs]
    cases hps : P.isProb s
    · rw [reachBellmanMDP_of_notMem_not_isProb P w v hs hps,
        expectStep_of_eq_pure (P.inducedChain_of_not_isProb _ hps)]
      simp only [reachGreedyStrategy, hps, Bool.false_eq_true, ↓reduceIte]
      exact (P.exists_mem_edges_eq_maxEdge v s).choose_spec.2
    · rw [reachBellmanMDP_of_notMem_isProb P w v hs hps,
        expectStep_of_eq_pmf (P.inducedChain_of_isProb _ hps)]

/-- `sspBellmanMDP` lies at or below `sspBellman (P.inducedChain σ)` for every strategy `σ`. -/
theorem sspBellmanMDP_le_sspBellman_inducedChain (P : MDP S) (T : Set S) (w v : S → ℝ)
    (σ : P.Strategy) (s : S) :
    sspBellmanMDP P T w v s ≤ sspBellman (P.inducedChain σ) T w v s := by
  by_cases hs : s ∈ T
  · simp [hs]
  · rw [sspBellman_of_notMem _ _ _ hs]
    cases hps : P.isProb s
    · rw [sspBellmanMDP_of_notMem_not_isProb P w v hs hps,
        expectStep_of_eq_pure (P.inducedChain_of_not_isProb σ hps)]
      linarith [P.minEdge_le v (σ.choose_mem s hps)]
    · rw [sspBellmanMDP_of_notMem_isProb P w v hs hps,
        expectStep_of_eq_pmf (P.inducedChain_of_isProb σ hps)]

/-- Greedy minimizing positional strategy achieving `sspBellman (P.inducedChain σ) = sspBellmanMDP`.
-/
def sspGreedyStrategy (P : MDP S) (v : S → ℝ) : P.Strategy where
  choose s := if P.isProb s = true then s else (P.exists_mem_edges_eq_minEdge v s).choose
  choose_mem s hs := by
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    exact (P.exists_mem_edges_eq_minEdge v s).choose_spec.1
  choose_prob s hs := by simp [hs]

/-- `sspGreedyStrategy P v` attains `sspBellmanMDP` pointwise. -/
theorem sspBellman_sspGreedyStrategy (P : MDP S) (T : Set S) (w v : S → ℝ) (s : S) :
    sspBellman (P.inducedChain (sspGreedyStrategy P v)) T w v s =
      sspBellmanMDP P T w v s := by
  by_cases hs : s ∈ T
  · simp [hs]
  · rw [sspBellman_of_notMem _ _ _ hs]
    cases hps : P.isProb s
    · rw [sspBellmanMDP_of_notMem_not_isProb P w v hs hps,
        expectStep_of_eq_pure (P.inducedChain_of_not_isProb _ hps)]
      simp only [sspGreedyStrategy, hps, Bool.false_eq_true, ↓reduceIte]
      rw [(P.exists_mem_edges_eq_minEdge v s).choose_spec.2]
    · rw [sspBellmanMDP_of_notMem_isProb P w v hs hps,
        expectStep_of_eq_pmf (P.inducedChain_of_isProb _ hps)]

/-- `reachBellmanMDP` is `1`-Lipschitz (non-expansive) in sup-norm. -/
theorem norm_reachBellmanMDP_sub_le (P : MDP S) (T : Set S) (w u v : S → ℝ) :
    ‖reachBellmanMDP P T w u - reachBellmanMDP P T w v‖ ≤ ‖u - v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))]
  intro s; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor
  · have h1 : reachBellmanMDP P T w v s - reachBellmanMDP P T w u s ≤ ‖u - v‖ := by
      let σ := reachGreedyStrategy P v
      have hv := (reachBellman_reachGreedyStrategy P T w v s).symm
      have hu := reachBellman_inducedChain_le_reachBellmanMDP P T w u σ s
      have hlip := norm_affineBellman_sub_le (P.inducedChain σ) T w 0 v u
      have hpt := (norm_le_pi_norm _ s).trans hlip
      rw [Pi.sub_apply, Real.norm_eq_abs, norm_sub_rev] at hpt
      change |reachBellman (P.inducedChain σ) T w v s -
          reachBellman (P.inducedChain σ) T w u s| ≤ ‖u - v‖ at hpt
      linarith [le_abs_self (reachBellman (P.inducedChain σ) T w v s -
        reachBellman (P.inducedChain σ) T w u s)]
    linarith
  · let σ := reachGreedyStrategy P u
    have hu := (reachBellman_reachGreedyStrategy P T w u s).symm
    have hv := reachBellman_inducedChain_le_reachBellmanMDP P T w v σ s
    have hlip := norm_affineBellman_sub_le (P.inducedChain σ) T w 0 u v
    have hpt := (norm_le_pi_norm _ s).trans hlip
    rw [Pi.sub_apply, Real.norm_eq_abs] at hpt
    change |reachBellman (P.inducedChain σ) T w u s -
        reachBellman (P.inducedChain σ) T w v s| ≤ ‖u - v‖ at hpt
    linarith [le_abs_self (reachBellman (P.inducedChain σ) T w u s -
      reachBellman (P.inducedChain σ) T w v s)]

/-- `sspBellmanMDP` is `1`-Lipschitz (non-expansive) in sup-norm. -/
theorem norm_sspBellmanMDP_sub_le (P : MDP S) (T : Set S) (w u v : S → ℝ) :
    ‖sspBellmanMDP P T w u - sspBellmanMDP P T w v‖ ≤ ‖u - v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))]
  intro s; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor
  · have h1 : sspBellmanMDP P T w v s - sspBellmanMDP P T w u s ≤ ‖u - v‖ := by
      let σ := sspGreedyStrategy P u
      have hu := (sspBellman_sspGreedyStrategy P T w u s).symm
      have hv := sspBellmanMDP_le_sspBellman_inducedChain P T w v σ s
      have hlip := norm_affineBellman_sub_le (P.inducedChain σ) T w w v u
      have hpt := (norm_le_pi_norm _ s).trans hlip
      rw [Pi.sub_apply, Real.norm_eq_abs, norm_sub_rev] at hpt
      change |sspBellman (P.inducedChain σ) T w v s -
          sspBellman (P.inducedChain σ) T w u s| ≤ ‖u - v‖ at hpt
      linarith [le_abs_self (sspBellman (P.inducedChain σ) T w v s -
        sspBellman (P.inducedChain σ) T w u s)]
    linarith
  · let σ := sspGreedyStrategy P v
    have hv := (sspBellman_sspGreedyStrategy P T w v s).symm
    have hu := sspBellmanMDP_le_sspBellman_inducedChain P T w u σ s
    have hlip := norm_affineBellman_sub_le (P.inducedChain σ) T w w u v
    have hpt := (norm_le_pi_norm _ s).trans hlip
    rw [Pi.sub_apply, Real.norm_eq_abs] at hpt
    change |sspBellman (P.inducedChain σ) T w u s -
        sspBellman (P.inducedChain σ) T w v s| ≤ ‖u - v‖ at hpt
    linarith [le_abs_self (sspBellman (P.inducedChain σ) T w u s -
      sspBellman (P.inducedChain σ) T w v s)]

/-- Universal-strategy backward attractor `universalAttractor P T k`: states forced into `T` with
positive probability within `k` steps under every sequence of positional choices. -/
private def universalAttractor (P : MDP S) (T : Set S) : ℕ → Finset S
  | 0 => by classical exact Finset.univ.filter (· ∈ T)
  | k + 1 => by
    classical
    let Wk := universalAttractor P T k
    exact Wk ∪ Finset.univ.filter fun s ↦
      if P.isProb s = true then ∃ s' ∈ Wk, s' ∈ P.edges s
      else ∀ s' ∈ P.edges s, s' ∈ Wk

private theorem universalAttractor_card_eq_univ {P : MDP S} {T : Set S} (hC : P.IsContracting T) :
    universalAttractor P T (Fintype.card S) = Finset.univ := by
  classical
  let W := universalAttractor P T
  have hW_mono : ∀ k, W k ⊆ W (k + 1) := fun k x hx ↦ Finset.mem_union_left _ hx
  have hW_le : ∀ {j k}, j ≤ k → W j ⊆ W k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m _ ih => exact ih.trans (hW_mono m)
  have hW_stab : ∃ k₀ ≤ Fintype.card S, W k₀ = W (k₀ + 1) := by
    by_contra! hgrow
    have hcard : ∀ k ≤ Fintype.card S + 1, k ≤ (W k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hlt : (W m).card < (W (m + 1)).card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hW_mono m, hgrow m (by omega)⟩)
        have := ih (by omega)
        omega
    have := hcard (Fintype.card S + 1) le_rfl
    have := Finset.card_le_univ (W (Fintype.card S + 1))
    omega
  rcases hW_stab with ⟨k₀, hk₀, hWk₀⟩
  have hWk₀_univ : W k₀ = Finset.univ := by
    by_contra hne_univ
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ ∉ W k₀ := by
      by_contra! hall
      exact hne_univ (Finset.eq_univ_of_forall hall)
    have hbad_step : ∀ s, s ∉ W k₀ → P.isProb s = false → ∃ s' ∈ P.edges s, s' ∉ W k₀ := by
      intro s hs hps
      by_contra! hall
      have hmem : s ∈ W (k₀ + 1) := by
        change s ∈ universalAttractor P T (k₀ + 1)
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ s, by
            simp only [hps, Bool.false_eq_true, ↓reduceIte]
            exact hall⟩)
      rw [← hWk₀] at hmem; exact hs hmem
    let σ : P.Strategy :=
      { choose := fun s ↦
          if h : s ∉ W k₀ ∧ P.isProb s = false then (hbad_step s h.1 h.2).choose
          else if P.isProb s = true then s else (P.edges_nonempty s).some
        choose_mem := fun s hs ↦ by
          by_cases hsW : s ∉ W k₀
          · simp [hsW, hs, (hbad_step s hsW hs).choose_spec.1]
          · simp [hsW, hs, (P.edges_nonempty s).some_mem]
        choose_prob := fun s hs ↦ by simp [hs] }
    have hclosed_compl : ∀ a, a ∉ W k₀ → ∀ b, P.inducedChain σ a b ≠ 0 → b ∉ W k₀ := by
      intro a ha b hab hbW
      cases hpa : P.isProb a
      · have hb_eq : b = σ.choose a := by
          by_contra hne
          simp [MDP.inducedChain, hpa, PMF.pure_apply, hne] at hab
        rw [hb_eq] at hbW
        have hch_eq : σ.choose a = (hbad_step a ha hpa).choose := by
          dsimp only [σ]; rw [dite_eq_left ⟨ha, hpa⟩]
        rw [hch_eq] at hbW; exact (hbad_step a ha hpa).choose_spec.2 hbW
      · have hprob : P.prob a b ≠ 0 := by simpa [MDP.inducedChain, hpa] using hab
        have hedge : b ∈ P.edges a := (P.edges_prob_iff a hpa b).mpr hprob
        have ha1 : a ∈ W (k₀ + 1) := by
          change a ∈ universalAttractor P T (k₀ + 1)
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ a, by
              simp only [hpa, ↓reduceIte]
              exact ⟨b, hbW, hedge⟩⟩)
        rw [← hWk₀] at ha1; exact ha ha1
    rcases hC σ s₀ with ⟨t, htT, hpath⟩
    have hpres : ∀ x, Relation.ReflTransGen (fun x y ↦ P.inducedChain σ x y ≠ 0) x t →
        x ∉ W k₀ → t ∉ W k₀ := by
      intro x hxt
      induction hxt using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | @head p q hpq _ ihp => exact fun hp ↦ ihp (hclosed_compl p hp q hpq)
    have htW0 : t ∈ W 0 := by simp [W, universalAttractor, htT]
    exact hpres s₀ hpath hs₀ (hW_le (Nat.zero_le k₀) htW0)
  exact Finset.eq_univ_of_forall fun s ↦ hW_le hk₀ (hWk₀_univ ▸ Finset.mem_univ s)

private theorem prob_row_contraction_step (P : MDP S) {s sStar : S} (hps : P.isProb s = true)
    (hsStar_edge : sStar ∈ P.edges s) {k : ℕ} {M : ℝ} (hM : 0 ≤ M) (u' v' : S → ℝ)
    (hstar : |u' sStar - v' sStar| ≤ (1 - P.minTransProb ^ k) * M)
    (hall : ∀ x, |u' x - v' x| ≤ M) :
    |∑ s' : S, (P.prob s s').toReal * u' s' - ∑ s' : S, (P.prob s s').toReal * v' s'| ≤
      (1 - P.minTransProb ^ (k + 1)) * M := by
  classical
  have hp_ge : P.minTransProb ≤ (P.prob s sStar).toReal :=
    P.minTransProb_le_prob hps ((P.edges_prob_iff s hps sStar).mp hsStar_edge)
  calc |∑ s' : S, (P.prob s s').toReal * u' s' - ∑ s' : S, (P.prob s s').toReal * v' s'|
      = |∑ s' : S, (P.prob s s').toReal * (u' s' - v' s')| := by
        rw [← Finset.sum_sub_distrib]; exact congrArg abs (Finset.sum_congr rfl fun s' _ ↦ by ring)
    _ ≤ ∑ s' : S, (P.prob s s').toReal * |u' s' - v' s'| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s' _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ (P.prob s sStar).toReal * ((1 - P.minTransProb ^ k) * M) +
          (1 - (P.prob s sStar).toReal) * M := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sStar)]
        have hst := mul_le_mul_of_nonneg_left hstar (ENNReal.toReal_nonneg (a := P.prob s sStar))
        have hrest : ∑ x ∈ Finset.univ.erase sStar, (P.prob s x).toReal * |u' x - v' x| ≤
            ∑ x ∈ Finset.univ.erase sStar, (P.prob s x).toReal * M :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hall x) ENNReal.toReal_nonneg
        have hsum1 : ∑ x : S, (P.prob s x).toReal = 1 := by
          have hs1 : ∑ x : S, P.prob s x = 1 := by rw [← (P.prob s).tsum_coe, tsum_fintype]
          rw [← ENNReal.toReal_sum (fun x _ ↦ (P.prob s).apply_ne_top x), hs1, ENNReal.toReal_one]
        have herase : ∑ x ∈ Finset.univ.erase sStar, (P.prob s x).toReal =
            1 - (P.prob s sStar).toReal := by
          have := Finset.add_sum_erase Finset.univ (fun x ↦ (P.prob s x).toReal)
            (Finset.mem_univ sStar)
          linarith
        rw [← Finset.sum_mul, herase] at hrest; linarith
    _ ≤ P.minTransProb * ((1 - P.minTransProb ^ k) * M) + (1 - P.minTransProb) * M := by
        have h1 : P.minTransProb * (P.minTransProb ^ k * M) ≤
            (P.prob s sStar).toReal * (P.minTransProb ^ k * M) :=
          mul_le_mul_of_nonneg_right hp_ge (mul_nonneg (pow_nonneg P.minTransProb_pos.le k) hM)
        linarith
    _ = (1 - P.minTransProb ^ (k + 1)) * M := by rw [pow_succ']; ring

private theorem mdpBellman_iterate_sub_le {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (B : (S → ℝ) → (S → ℝ)) (w u v : S → ℝ)
    (hT_B : ∀ f, ∀ s ∈ T, B f s = w s)
    (hlip : ∀ f g, ‖B f - B g‖ ≤ ‖f - g‖)
    (hprob : ∀ x y s, s ∉ T → P.isProb s = true →
      B x s - B y s = ∑ s' : S, (P.prob s s').toReal * x s' -
        ∑ s' : S, (P.prob s s').toReal * y s')
    (hdec : ∀ x y s, s ∉ T → P.isProb s = false →
      ∃ s' ∈ P.edges s, B x s - B y s ≤ x s' - y s')
    (hTu : ∀ s ∈ T, u s = w s) (hTv : ∀ s ∈ T, v s = w s) :
    ‖B^[Fintype.card S] u - B^[Fintype.card S] v‖ ≤
      (1 - P.minTransProb ^ Fintype.card S) * ‖u - v‖ := by
  classical
  have hB_T : ∀ n x, x ∈ T → (B^[n] u) x = w x ∧ (B^[n] v) x = w x := fun n x hx ↦ by
    induction n with
    | zero => exact ⟨hTu x hx, hTv x hx⟩
    | succ n _ => simp [Function.iterate_succ_apply', hT_B _ x hx]
  have hstep_nonexp : ∀ m x, |(B^[m] u) x - (B^[m] v) x| ≤ ‖u - v‖ := fun m x ↦ by
    refine (norm_le_pi_norm (B^[m] u - B^[m] v) x).trans ?_
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [Function.iterate_succ_apply',
      Function.iterate_succ_apply']; exact (hlip _ _).trans ih
  have hlayer : ∀ k, ∀ m ≥ k, ∀ s ∈ universalAttractor P T k,
      |(B^[m] u) s - (B^[m] v) s| ≤ (1 - P.minTransProb ^ k) * ‖u - v‖ := by
    intro k
    induction k with
    | zero =>
      intro m _ s hs0
      rcases hB_T m s (Finset.mem_filter.mp hs0).2 with ⟨hu_s, hv_s⟩
      simp [hu_s, hv_s]
    | succ k ih =>
      intro m hm s hs_succ
      rcases Finset.mem_union.mp hs_succ with hsk | hs_new
      · have h1 := ih m (by omega) s hsk
        have hpow : P.minTransProb ^ (k + 1) ≤ P.minTransProb ^ k :=
          pow_le_pow_of_le_one P.minTransProb_pos.le P.minTransProb_le_one (by omega)
        nlinarith [norm_nonneg (u - v)]
      · by_cases hsT : s ∈ T
        · rcases hB_T m s hsT with ⟨hu_s, hv_s⟩
          rw [hu_s, hv_s, sub_self, abs_zero]
          exact mul_nonneg
            (sub_nonneg.mpr (pow_le_one₀ P.minTransProb_pos.le P.minTransProb_le_one))
            (norm_nonneg _)
        · rw [show m = (m - 1) + 1 by omega,
            Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hcond := (Finset.mem_filter.mp hs_new).2
          cases hps : P.isProb s
          · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hcond
            have hpow : P.minTransProb ^ (k + 1) ≤ P.minTransProb ^ k :=
              pow_le_pow_of_le_one P.minTransProb_pos.le P.minTransProb_le_one (by omega)
            obtain ⟨s₁, hs₁, hd₁⟩ := hdec (B^[m - 1] u) (B^[m - 1] v) s hsT hps
            obtain ⟨s₂, hs₂, hd₂⟩ := hdec (B^[m - 1] v) (B^[m - 1] u) s hsT hps
            have hi₁ := abs_le.mp (ih (m - 1) (by omega) s₁ (hcond s₁ hs₁))
            have hi₂ := abs_le.mp (ih (m - 1) (by omega) s₂ (hcond s₂ hs₂))
            rw [abs_le]
            exact ⟨by nlinarith [hi₂.1, norm_nonneg (u - v)],
              by nlinarith [hi₁.2, norm_nonneg (u - v)]⟩
          · simp only [hps, ↓reduceIte] at hcond
            rcases hcond with ⟨sStar, hsStar_W, hsStar_edge⟩
            rw [hprob _ _ s hsT hps]
            exact prob_row_contraction_step P hps hsStar_edge (norm_nonneg _) _ _
              (ih (m - 1) (by omega) sStar hsStar_W) (hstep_nonexp (m - 1))
  rw [pi_norm_le_iff_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ P.minTransProb_pos.le P.minTransProb_le_one))
      (norm_nonneg _))]
  intro s; rw [Pi.sub_apply, Real.norm_eq_abs]
  exact hlayer (Fintype.card S) (Fintype.card S) le_rfl s
    ((universalAttractor_card_eq_univ hC) ▸ Finset.mem_univ s)

private theorem reachBellmanMDP_iterate_sub_le {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (w u v : S → ℝ) (hTu : ∀ s ∈ T, u s = w s) (hTv : ∀ s ∈ T, v s = w s) :
    ‖(reachBellmanMDP P T w)^[Fintype.card S] u -
      (reachBellmanMDP P T w)^[Fintype.card S] v‖ ≤
      (1 - P.minTransProb ^ Fintype.card S) * ‖u - v‖ :=
  mdpBellman_iterate_sub_le hC (reachBellmanMDP P T w) w u v
    (fun f s hs ↦ reachBellmanMDP_of_mem P w f hs)
    (norm_reachBellmanMDP_sub_le P T w)
    (fun x y s hs hp ↦ by simp [hs, hp])
    (fun x y s hs hp ↦ by
      obtain ⟨s', hs', heq⟩ := P.exists_mem_edges_eq_maxEdge x s
      refine ⟨s', hs', ?_⟩
      rw [reachBellmanMDP_of_notMem_not_isProb P w x hs hp,
        reachBellmanMDP_of_notMem_not_isProb P w y hs hp, ← heq]
      linarith [P.le_maxEdge y hs'])
    hTu hTv

/-- Strict contraction of `(reachBellmanMDP P T w)^[Fintype.card S + 1]` on contracting MDPs. -/
theorem contractingWith_reachBellmanMDP_iterate {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (w : S → ℝ) :
    ContractingWith
      ⟨1 - P.minTransProb ^ Fintype.card S,
        sub_nonneg.mpr (pow_le_one₀ P.minTransProb_pos.le P.minTransProb_le_one)⟩
      ((reachBellmanMDP P T w)^[Fintype.card S + 1]) := by
  refine ⟨?_, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  · change 1 - P.minTransProb ^ Fintype.card S < 1
    linarith [pow_pos P.minTransProb_pos (Fintype.card S)]
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖_ - _‖ ≤ (1 - P.minTransProb ^ Fintype.card S) * ‖u - v‖
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 := reachBellmanMDP_iterate_sub_le hC w (reachBellmanMDP P T w u)
      (reachBellmanMDP P T w v) (fun s hs ↦ by simp [reachBellmanMDP, hs])
      (fun s hs ↦ by simp [reachBellmanMDP, hs])
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_reachBellmanMDP_sub_le P T w u v)
      (sub_nonneg.mpr (pow_le_one₀ P.minTransProb_pos.le P.minTransProb_le_one)))

/-- **Bellman Optimality & Unique Fixpoint for Weighted Reachability**: when `P` is contracting
with respect to `obj.target`, `valReach P obj` is the unique fixed point of `reachBellmanMDP`, and
`reachGreedyStrategy P (valReach P obj)` is an optimal positional strategy (`valReach P obj =
reachVal (P.inducedChain σ*)`). -/
theorem valReach_isFixedPt_and_optimalStrategy {P : MDP S} {obj : ReachObj P}
    (hC : P.IsContracting obj.target) :
    reachBellmanMDP P obj.target obj.weight (valReach P obj) = valReach P obj ∧
      (∀ v, reachBellmanMDP P obj.target obj.weight v = v → v = valReach P obj) ∧
      ∃ σ : P.Strategy, ∀ s, reachVal (P.inducedChain σ) obj.target obj.weight s =
        valReach P obj s := by
  let hc := contractingWith_reachBellmanMDP_iterate hC obj.weight
  let vStar := hc.fixedPoint ((reachBellmanMDP P obj.target obj.weight)^[Fintype.card S + 1])
  have hvStar_fix : reachBellmanMDP P obj.target obj.weight vStar = vStar :=
    hc.isFixedPt_fixedPoint_iterate
  have hvStar_uniq : ∀ v, reachBellmanMDP P obj.target obj.weight v = v → v = vStar := fun v hv ↦
    hc.fixedPoint_unique (Function.IsFixedPt.iterate hv (Fintype.card S + 1))
  let σStar := reachGreedyStrategy P vStar
  have hσStar_eq : reachVal (P.inducedChain σStar) obj.target obj.weight = vStar := by
    symm
    refine affineBellman_fixedPt_unique (hC σStar) (funext fun s ↦ ?_)
    change reachBellman (P.inducedChain σStar) obj.target obj.weight vStar s = vStar s
    rw [reachBellman_reachGreedyStrategy, hvStar_fix]
  have hvStar_ge : ∀ σ : P.Strategy, ∀ s,
      reachVal (P.inducedChain σ) obj.target obj.weight s ≤ vStar s := by
    intro σ s; refine affineBellmanVal_le_of_affineBellman_le (hC σ) (u := vStar) (fun x ↦ ?_) s
    change reachBellman (P.inducedChain σ) obj.target obj.weight vStar x ≤ vStar x
    calc reachBellman (P.inducedChain σ) obj.target obj.weight vStar x
        ≤ reachBellmanMDP P obj.target obj.weight vStar x :=
          reachBellman_inducedChain_le_reachBellmanMDP P obj.target obj.weight vStar σ x
      _ = vStar x := congrFun hvStar_fix x
  have hvStar_val : vStar = valReach P obj := by
    ext s
    unfold valReach; refine le_antisymm ?_ (Finset.sup'_le _ _ fun σ _ ↦ hvStar_ge σ s)
    rw [← hσStar_eq]; exact Finset.le_sup'
      (fun σ : P.Strategy ↦ reachVal (P.inducedChain σ) obj.target obj.weight s)
      (Finset.mem_univ σStar)
  rw [← hvStar_val]; exact ⟨hvStar_fix, hvStar_uniq, σStar, fun s ↦ congrFun hσStar_eq s⟩

private theorem sspBellmanMDP_iterate_sub_le {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (w u v : S → ℝ) (hTu : ∀ s ∈ T, u s = w s) (hTv : ∀ s ∈ T, v s = w s) :
    ‖(sspBellmanMDP P T w)^[Fintype.card S] u -
      (sspBellmanMDP P T w)^[Fintype.card S] v‖ ≤
      (1 - P.minTransProb ^ Fintype.card S) * ‖u - v‖ :=
  mdpBellman_iterate_sub_le hC (sspBellmanMDP P T w) w u v
    (fun f s hs ↦ sspBellmanMDP_of_mem P w f hs)
    (norm_sspBellmanMDP_sub_le P T w)
    (fun x y s hs hp ↦ by simp [hs, hp, add_sub_add_left_eq_sub])
    (fun x y s hs hp ↦ by
      obtain ⟨s', hs', heq⟩ := P.exists_mem_edges_eq_minEdge y s
      refine ⟨s', hs', ?_⟩
      rw [sspBellmanMDP_of_notMem_not_isProb P w x hs hp,
        sspBellmanMDP_of_notMem_not_isProb P w y hs hp, ← heq]
      linarith [P.minEdge_le x hs'])
    hTu hTv

/-- Strict contraction of `(sspBellmanMDP P T w)^[Fintype.card S + 1]` on contracting MDPs. -/
theorem contractingWith_sspBellmanMDP_iterate {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (w : S → ℝ) :
    ContractingWith
      ⟨1 - P.minTransProb ^ Fintype.card S,
        sub_nonneg.mpr (pow_le_one₀ P.minTransProb_pos.le P.minTransProb_le_one)⟩
      ((sspBellmanMDP P T w)^[Fintype.card S + 1]) := by
  refine ⟨?_, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  · change 1 - P.minTransProb ^ Fintype.card S < 1
    linarith [pow_pos P.minTransProb_pos (Fintype.card S)]
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖_ - _‖ ≤ (1 - P.minTransProb ^ Fintype.card S) * ‖u - v‖
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 := sspBellmanMDP_iterate_sub_le hC w (sspBellmanMDP P T w u)
      (sspBellmanMDP P T w v) (fun s hs ↦ by simp [sspBellmanMDP, hs])
      (fun s hs ↦ by simp [sspBellmanMDP, hs])
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_sspBellmanMDP_sub_le P T w u v)
      (sub_nonneg.mpr (pow_le_one₀ P.minTransProb_pos.le P.minTransProb_le_one)))

/-- **Bellman Optimality & Unique Fixpoint for SSP**: when `P` is contracting with respect to
`obj.target`, `valSSP P obj` is the unique fixed point of `sspBellmanMDP`, and
`sspGreedyStrategy P (valSSP P obj)` is an optimal positional strategy (`valSSP P obj =
sspVal (P.inducedChain σ*)`). -/
theorem valSSP_isFixedPt_and_optimalStrategy {P : MDP S} {obj : SSPObj P}
    (hC : P.IsContracting obj.target) :
    sspBellmanMDP P obj.target obj.weight (valSSP P obj) = valSSP P obj ∧
      (∀ v, sspBellmanMDP P obj.target obj.weight v = v → v = valSSP P obj) ∧
      ∃ σ : P.Strategy, ∀ s, sspVal (P.inducedChain σ) obj.target obj.weight s =
        valSSP P obj s := by
  let hc := contractingWith_sspBellmanMDP_iterate hC obj.weight
  let vStar := hc.fixedPoint ((sspBellmanMDP P obj.target obj.weight)^[Fintype.card S + 1])
  have hvStar_fix : sspBellmanMDP P obj.target obj.weight vStar = vStar :=
    hc.isFixedPt_fixedPoint_iterate
  have hvStar_uniq : ∀ v, sspBellmanMDP P obj.target obj.weight v = v → v = vStar := fun v hv ↦
    hc.fixedPoint_unique (Function.IsFixedPt.iterate hv (Fintype.card S + 1))
  let σStar := sspGreedyStrategy P vStar
  have hσStar_eq : sspVal (P.inducedChain σStar) obj.target obj.weight = vStar := by
    symm
    refine affineBellman_fixedPt_unique (hC σStar) (funext fun s ↦ ?_)
    change sspBellman (P.inducedChain σStar) obj.target obj.weight vStar s = vStar s
    rw [sspBellman_sspGreedyStrategy, hvStar_fix]
  have hvStar_le : ∀ σ : P.Strategy, ∀ s,
      vStar s ≤ sspVal (P.inducedChain σ) obj.target obj.weight s := by
    intro σ s; refine le_affineBellmanVal_of_le_affineBellman (hC σ) (l := vStar) (fun x ↦ ?_) s
    change vStar x ≤ sspBellman (P.inducedChain σ) obj.target obj.weight vStar x
    calc vStar x
        = sspBellmanMDP P obj.target obj.weight vStar x := (congrFun hvStar_fix x).symm
      _ ≤ sspBellman (P.inducedChain σ) obj.target obj.weight vStar x :=
          sspBellmanMDP_le_sspBellman_inducedChain P obj.target obj.weight vStar σ x
  have hvStar_val : vStar = valSSP P obj := by
    ext s
    unfold valSSP
    refine le_antisymm (Finset.le_inf' _ _ fun σ _ ↦ hvStar_le σ s) ?_
    rw [← hσStar_eq]
    exact Finset.inf'_le
      (fun σ : P.Strategy ↦ sspVal (P.inducedChain σ) obj.target obj.weight s)
      (Finset.mem_univ σStar)
  rw [← hvStar_val]
  exact ⟨hvStar_fix, hvStar_uniq, σStar, fun s ↦ congrFun hσStar_eq s⟩

/-- Section 2 **Error Bound for Value Iteration** (`main.tex:457–459`): for any initial vector `v₀`
agreeing with `w` on `T` (`v₁` in 1-indexed `main.tex`), after `|S| * i` Bellman updates on a
contracting MDP, `‖v_{|S| * i} - val‖ ≤ (1 - δ_min ^ |S|) ^ i * ‖v₀ - val‖`. -/
theorem reach_vi_error_bound {P : MDP S} {obj : ReachObj P} (hC : P.IsContracting obj.target)
    {v₀ : S → ℝ} (hv₀ : ∀ s ∈ obj.target, v₀ s = obj.weight s) (i : ℕ) :
    ‖(reachBellmanMDP P obj.target obj.weight)^[Fintype.card S * i] v₀ - valReach P obj‖ ≤
      (1 - P.minTransProb ^ Fintype.card S) ^ i * ‖v₀ - valReach P obj‖ := by
  have hfix := (valReach_isFixedPt_and_optimalStrategy hC).1
  have hval_T : ∀ s ∈ obj.target, valReach P obj s = obj.weight s := fun s hs ↦ by
    rw [← hfix]; simp [reachBellmanMDP, hs]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
    have hprev_T : ∀ s ∈ obj.target,
        ((reachBellmanMDP P obj.target obj.weight)^[Fintype.card S * i] v₀) s = obj.weight s := by
      intro s hs
      cases h0 : Fintype.card S * i with
      | zero => exact hv₀ s hs
      | succ m =>
        rw [Function.iterate_succ_apply']
        simp [reachBellmanMDP, hs]
    have hval_iter : (reachBellmanMDP P obj.target obj.weight)^[Fintype.card S] (valReach P obj) =
        valReach P obj := Function.IsFixedPt.iterate hfix _
    calc ‖(reachBellmanMDP P obj.target obj.weight)^[Fintype.card S]
            ((reachBellmanMDP P obj.target obj.weight)^[Fintype.card S * i] v₀) - valReach P obj‖
        = ‖(reachBellmanMDP P obj.target obj.weight)^[Fintype.card S]
            ((reachBellmanMDP P obj.target obj.weight)^[Fintype.card S * i] v₀) -
            (reachBellmanMDP P obj.target obj.weight)^[Fintype.card S] (valReach P obj)‖ := by
          rw [hval_iter]
      _ ≤ (1 - P.minTransProb ^ Fintype.card S) *
            ‖(reachBellmanMDP P obj.target obj.weight)^[Fintype.card S * i] v₀ -
              valReach P obj‖ :=
          reachBellmanMDP_iterate_sub_le hC obj.weight _ _ hprev_T hval_T
      _ ≤ (1 - P.minTransProb ^ Fintype.card S) *
            ((1 - P.minTransProb ^ Fintype.card S) ^ i * ‖v₀ - valReach P obj‖) :=
          mul_le_mul_of_nonneg_left ih
            (sub_nonneg.mpr (pow_le_one₀ P.minTransProb_pos.le P.minTransProb_le_one))
      _ = (1 - P.minTransProb ^ Fintype.card S) ^ (i + 1) * ‖v₀ - valReach P obj‖ := by
          rw [pow_succ']; ring

/-- An `ε`-approximation predicate `‖v - val‖ ≤ ε` (`main.tex:451`). -/
abbrev IsEpsApprox (v val : S → ℝ) (ε : ℝ) : Prop :=
  ‖v - val‖ ≤ ε

end ObjectivesAndBellman

end Papers.arxiv_2505_06769
