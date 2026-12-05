module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20314.ReplicatorRules

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

/-!
# Full $\Delta S$-Nets Systems, Optimal Partial Order, and Constant-Space $\Omega$-Cycle

This module defines the unified 13-rule literal $\Delta S$-Nets reduction systems (`DeltaStep S`,
`DeltaStepQ S`) and 5-group optimal partial order (`OptimalDeltaStep S`, `main.tex:785-844`), the
repaired reduction system (`RepairedDeltaStep S`, `RepairedDeltaStepQ S`), proves closure of
$\Delta_S$ under all interactions and canonicalizations (`main.tex:857`), proves exact
compatibility with $\Delta L$ and $\Delta A$, proves that canonical nets never contain 1-port
delta-0 replicators (`main.tex:596`), and proves the exact 6-step constant-space cyclic reduction
of $\phi_I(\Omega)$ in core $\Delta I$-Nets (`main.tex:361`).

## Main definitions

- `DeltaRuleKind`, `DeltaRuleKind.inSystem`, `OptimalGroup`, `DeltaRuleKind.optGroup`.
- `DeltaStepWith`, `DeltaStep`, `DeltaStepQ`, `ProperDeltaNet`.
- `OptimalAllowed`, `OptimalDeltaStep`, `RepairedDeltaStep`, `RepairedDeltaStepQ`.

## Main results

- `inSystem_of_deltaStep`, `inSystemQ_of_deltaStepQ`, `inSystem_of_repairedDeltaStep`
  (`main.tex:857`).
- `coreStep_imp_deltaStep`, `coreStepQ_imp_deltaStepQ`, `deltaStep_L_iff_coreStep_L`,
  `deltaStep_A_iff_deltaAStep`, `deltaStepQ_A_iff_deltaAStepQ`.
- `translateTerm_no_unit_zero_rep`: no canonical net contains `.replicator l [0]`
  (`main.tex:596`).
- `omega_six_step_cycle_core_I`, `omega_not_normalizable_core_I`, `not_terminating_coreStepQ_I`:
  exact 6-step constant-space cycle of $\phi_I(\Omega)$ (`main.tex:361`).
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### Unified 13-Rule Literal $\Delta S$-Nets System & 5-Group Optimal Order (`main.tex:785-844`)
-/

/-- All 13 literal $\Delta$-Nets reduction operations of Section 4 (`main.tex:785-838`): 7 core
interaction rules plus 6 canonicalization rules. -/
inductive DeltaRuleKind : Type
  | fanAnn
  | eraAnn
  | repAnn
  | fanEra
  | repEra
  | fanRep
  | repRep
  | fanDecay
  | fvarEra
  | auxFanRep
  | unpairedRepMerge
  | partialRepDecay
  | completeRepDecay
  deriving DecidableEq, Repr

/-- Exact subsystem membership `[L,A,I,K]` of each rule in the summary table (`main.tex:785-838`).
-/
@[expose] def DeltaRuleKind.inSystem (S : Calculus) : DeltaRuleKind → Prop
  | .fanAnn => True
  | .eraAnn | .fanEra | .fanDecay | .fvarEra => S = .A ∨ S = .K
  | .repAnn | .fanRep | .repRep | .auxFanRep | .unpairedRepMerge => S = .I ∨ S = .K
  | .repEra | .partialRepDecay | .completeRepDecay => S = .K

/-- The numbered priority groups of the optimal partial order (`main.tex:785-838`). -/
inductive OptimalGroup : Type
  | unordered
  | fanAnn
  | repAnn
  | erasure
  | fanDecay
  | completeRepDecay
  | commutation
  | expansion
  | repCanon
  deriving DecidableEq, Repr

/-- Priority group assignment of each literal $\Delta$-Nets rule (`main.tex:785-838`). -/
@[expose] def DeltaRuleKind.optGroup : DeltaRuleKind → OptimalGroup
  | .eraAnn | .fvarEra => .unordered
  | .fanAnn => .fanAnn
  | .repAnn => .repAnn
  | .fanEra | .repEra => .erasure
  | .fanDecay => .fanDecay
  | .completeRepDecay => .completeRepDecay
  | .fanRep | .repRep => .commutation
  | .auxFanRep => .expansion
  | .unpairedRepMerge | .partialRepDecay => .repCanon

/-- Single literal $\Delta S$-Nets reduction step tagged by rule kind `rk` (`main.tex:785-838`). -/
@[expose] def DeltaStepWith {Var : Type u} (S : Calculus) (rk : DeltaRuleKind)
    (N N' : DeltaNet Var) : Prop :=
  InSystem S N ∧ rk.inSystem S ∧
  match rk with
  | .fanAnn =>
    ∃ (a b : ℕ) (hap : IsActivePair N a b) (hka : N.kind a = .fan) (hkb : N.kind b = .fan),
      N' = applySpec N (annSpec a b 2)
        (validSpec_annSpec hap (by simp [hka]) (by simp [hkb]))
  | .eraAnn =>
    ∃ (a b : ℕ) (hap : IsActivePair N a b) (hka : N.kind a = .eraser) (hkb : N.kind b = .eraser),
      N' = applySpec N (annSpec a b 0)
        (validSpec_annSpec hap (by simp [hka]) (by simp [hkb]))
  | .repAnn =>
    ∃ (a b l : ℕ) (ds : List ℤ) (hap : IsActivePair N a b)
      (hka : N.kind a = .replicator l ds) (hkb : N.kind b = .replicator l ds),
      N' = applySpec N (annSpec a b ds.length)
        (validSpec_annSpec hap (by simp [hka]) (by simp [hkb]))
  | .fanEra =>
    ∃ (f e base : ℕ) (hap : IsActivePair N f e) (hkf : N.kind f = .fan)
      (hke : N.kind e = .eraser) (hfresh : ∀ k < 2, base + k ∉ N.nodes),
      N' = applySpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan))
        (validSpec_bipartiteCommSpec hap (by simpa using hfresh)
          (by simp [hkf]) (by simp [hke])
          (fun _ _ ↦ rfl) (fun _ h ↦ by omega))
  | .repEra =>
    ∃ (r e base l : ℕ) (ds : List ℤ) (hap : IsActivePair N r e)
      (hkr : N.kind r = .replicator l ds) (hke : N.kind e = .eraser)
      (hfresh : ∀ k < ds.length, base + k ∉ N.nodes),
      N' = applySpec N (bipartiteCommSpec r e base ds.length 0
          (fun _ ↦ .eraser) (fun _ ↦ .replicator l ds))
        (validSpec_bipartiteCommSpec hap (by simpa using hfresh)
          (by simp [hkr]) (by simp [hke])
          (fun _ _ ↦ rfl) (fun _ h ↦ by omega))
  | .fanRep =>
    ∃ (f r base l : ℕ) (ds : List ℤ) (hap : IsActivePair N f r)
      (hkf : N.kind f = .fan) (hkr : N.kind r = .replicator l ds)
      (hfresh : ∀ k < 2 + ds.length, base + k ∉ N.nodes),
      N' = applySpec N (bipartiteCommSpec f r base 2 ds.length
          (fun _ ↦ .replicator l ds) (fun _ ↦ .fan))
        (validSpec_bipartiteCommSpec hap hfresh
          (by simp [hkf]) (by simp [hkr])
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  | .repRep =>
    ∃ (a b base l₁ l₂ : ℕ) (d₁ d₂ : List ℤ) (hap : IsActivePair N a b)
      (hka : N.kind a = .replicator l₁ d₁) (hkb : N.kind b = .replicator l₂ d₂)
      (_ : l₁ < l₂) (_ : ∀ d ∈ d₁, 0 ≤ (l₂ : ℤ) + d)
      (hfresh : ∀ k < d₁.length + d₂.length, base + k ∉ N.nodes),
      N' = applySpec N (bipartiteCommSpec a b base d₁.length d₂.length
          (fun i ↦ .replicator ((l₂ : ℤ) + d₁.getD i 0).toNat d₂)
          (fun _ ↦ .replicator l₁ d₁))
        (validSpec_bipartiteCommSpec hap hfresh
          (by simp [hka]) (by simp [hkb])
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  | .fanDecay =>
    ∃ (f e base : ℕ) (hf : f ∈ N.nodes) (he : e ∈ N.nodes) (hne : f ≠ e)
      (hkf : N.kind f = .fan) (hke : N.kind e = .eraser) (hm : N.mate (f, 1) = (e, 0))
      (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes),
      N' = applySpec N (fanDecaySpec f e base)
        (validSpec_fanDecaySpec hf he hne hkf hke hm hb0 hb1)
  | .fvarEra =>
    ∃ (fv e : ℕ) (x : Var) (hfv : fv ∈ N.nodes) (he : e ∈ N.nodes) (hne : fv ≠ e)
      (hkfv : N.kind fv = .fvar x) (hke : N.kind e = .eraser) (hm : N.mate (fv, 0) = (e, 0)),
      N' = applySpec N (fvarEraSpec fv e) (validSpec_fvarEraSpec hfv he hne hkfv hke hm)
  | .auxFanRep =>
    ∃ (f r base l : ℕ) (ds : List ℤ) (hf : f ∈ N.nodes) (hr : r ∈ N.nodes) (hne : f ≠ r)
      (hkf : N.kind f = .fan) (hkr : N.kind r = .replicator l ds) (hm : N.mate (f, 1) = (r, 0))
      (hfresh : ∀ k < 2 + ds.length, base + k ∉ N.nodes),
      N' = applySpec N (auxFanRepSpec f r base l ds)
        (validSpec_auxFanRepSpec hf hr hne hkf hkr hm hfresh)
  | .unpairedRepMerge =>
    ∃ (a b idx base lA lB : ℕ) (dA dB : List ℤ) (ha : a ∈ N.nodes) (hb : b ∈ N.nodes)
      (hne : a ≠ b) (hka : N.kind a = .replicator lA dA) (hkb : N.kind b = .replicator lB dB)
      (hidx : idx < dA.length) (hm : N.mate (a, idx + 1) = (b, 0))
      (_ : 0 ≤ (lB : ℤ) - (lA : ℤ) ∧ (lB : ℤ) - (lA : ℤ) ≤ dA.getD idx 0)
      (hbase : base ∉ N.nodes),
      N' = applySpec N (unpairedRepMergeSpec a b idx base lA dA dB)
        (validSpec_unpairedRepMergeSpec ha hb hne hka hkb hidx hm hbase)
  | .partialRepDecay =>
    ∃ (r e idx base l : ℕ) (ds : List ℤ) (hr : r ∈ N.nodes) (he : e ∈ N.nodes) (hne : r ≠ e)
      (hkr : N.kind r = .replicator l ds) (hke : N.kind e = .eraser)
      (hlen : 2 ≤ ds.length) (hidx : idx < ds.length) (hm : N.mate (r, idx + 1) = (e, 0))
      (hbase : base ∉ N.nodes),
      N' = applySpec N (partialRepDecaySpec r e idx base l ds)
        (validSpec_partialRepDecaySpec hr he hne hkr hke hlen hidx hm hbase)
  | .completeRepDecay =>
    ∃ (r : ℕ) (eras : List ℕ) (base l : ℕ) (ds : List ℤ)
      (hv : CompleteRepDecayValid N r eras base l ds),
      N' = completeRepDecayNet N hv

/-- Single literal $\Delta S$-Nets reduction step on concrete nets. -/
@[expose] def DeltaStep {Var : Type u} (S : Calculus) (N N' : DeltaNet Var) : Prop :=
  ∃ rk : DeltaRuleKind, DeltaStepWith S rk N N'

/-- Single literal $\Delta S$-Nets reduction step on isomorphism classes (`DeltaNetQ`). -/
@[expose] def DeltaStepQ {Var : Type u} (S : Calculus) (q₁ q₂ : DeltaNetQ Var) : Prop :=
  ∃ N₁ N₂ : DeltaNet Var, q₁ = toNetQ N₁ ∧ q₂ = toNetQ N₂ ∧ DeltaStep S N₁ N₂

/-- Proper $\Delta S$-nets under full literal $\Delta S$-reduction (`DeltaStepQ S`). -/
@[expose] def ProperDeltaNet {Var : Type u} [HasFresh Var] (S : Calculus)
    (q : DeltaNetQ Var) : Prop :=
  ∃ q₀ : DeltaNetQ Var, CanonicalNet S q₀ ∧ Relation.ReflTransGen (DeltaStepQ S) q₀ q

/-- Optimal partial-order gate for applying rule `rk` on `N` (`main.tex:785-838`). -/
@[expose] def OptimalAllowed {Var : Type u} (S : Calculus) (rk : DeltaRuleKind)
    (N : DeltaNet Var) : Prop :=
  let hasStep (r : DeltaRuleKind) : Prop := ∃ N', DeltaStepWith S r N N'
  match rk.optGroup with
  | .unordered => True
  | .fanAnn | .repAnn | .erasure => True
  | .fanDecay => ¬ hasStep .fanAnn
  | .completeRepDecay => ¬ hasStep .repAnn
  | .commutation =>
    ¬ hasStep .fanAnn ∧ ¬ hasStep .repAnn ∧ ¬ hasStep .fanEra ∧ ¬ hasStep .repEra ∧
      ¬ hasStep .fanDecay ∧ ¬ hasStep .completeRepDecay
  | .expansion =>
    ¬ hasStep .fanAnn ∧ ¬ hasStep .repAnn ∧ ¬ hasStep .fanEra ∧ ¬ hasStep .repEra ∧
      ¬ hasStep .fanDecay ∧ ¬ hasStep .completeRepDecay ∧ ¬ hasStep .fanRep ∧ ¬ hasStep .repRep
  | .repCanon =>
    ¬ hasStep .fanAnn ∧ ¬ hasStep .repAnn ∧ ¬ hasStep .fanEra ∧ ¬ hasStep .repEra ∧
      ¬ hasStep .fanDecay ∧ ¬ hasStep .completeRepDecay ∧ ¬ hasStep .fanRep ∧ ¬ hasStep .repRep ∧
      ¬ hasStep .auxFanRep

/-- Single optimal partial-order step in $\Delta S$-Nets (`main.tex:785-838`). -/
@[expose] def OptimalDeltaStep {Var : Type u} (S : Calculus) (N N' : DeltaNet Var) : Prop :=
  ∃ rk : DeltaRuleKind, OptimalAllowed S rk N ∧ DeltaStepWith S rk N N'

/-- Repaired $\Delta S$-Nets step augmenting literal `DeltaStep S` with free-variable replication
(`fvRepSpec`) and 1-port delta-0 replicator elimination (`elimUnitZeroRepNet`) for `S ∈ {I, K}`.
-/
@[expose] def RepairedDeltaStep {Var : Type u} (S : Calculus) (N N' : DeltaNet Var) : Prop :=
  DeltaStep S N N' ∨
  (InSystem S N ∧ (S = .I ∨ S = .K) ∧
    ((∃ (fv r base l : ℕ) (x : Var) (ds : List ℤ) (hfv : fv ∈ N.nodes) (hr : r ∈ N.nodes)
        (hne : fv ≠ r) (hkfv : N.kind fv = .fvar x) (hkr : N.kind r = .replicator l ds)
        (hm : N.mate (fv, 0) = (r, 0)) (hfresh : ∀ k < ds.length, base + k ∉ N.nodes),
        N' = applySpec N (fvRepSpec fv r base x ds)
          (validSpec_fvRepSpec hfv hr hne hkfv hkr hm hfresh)) ∨
     (∃ (r l : ℕ) (hr : r ∈ N.nodes) (hkr : N.kind r = .replicator l [0]),
        N' = elimUnitZeroRepNet N hr hkr)))

/-- Quotient-level repaired $\Delta S$-Nets step. -/
@[expose] def RepairedDeltaStepQ {Var : Type u} (S : Calculus) (q₁ q₂ : DeltaNetQ Var) : Prop :=
  ∃ N₁ N₂ : DeltaNet Var, q₁ = toNetQ N₁ ∧ q₂ = toNetQ N₂ ∧ RepairedDeltaStep S N₁ N₂

/-! ### Closure, Subsystem Compatibility, and Canonical Replicator Invariant -/

/-- $\Delta_S$ is closed under every literal $\Delta S$-interaction and canonicalization
(`main.tex:857`). -/
theorem inSystem_of_deltaStepWith {Var : Type u} {S : Calculus} {rk : DeltaRuleKind}
    {N N' : DeltaNet Var} (h : DeltaStepWith S rk N N') : InSystem S N' := by
  obtain ⟨hsys, hrk, hbody⟩ := h
  cases rk with
  | fanAnn =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hbody
    exact inSystem_applySpec _ hsys (by intro _ hm; simp at hm)
  | eraAnn =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hbody
    exact inSystem_applySpec _ hsys (by intro _ hm; simp at hm)
  | repAnn =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hbody
    exact inSystem_applySpec _ hsys (by intro _ hm; simp at hm)
  | fanEra =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hbody
    refine inSystem_applySpec _ hsys fun p hp ↦ ?_
    simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, h, _⟩
    · exact hrk
    · omega
  | repEra =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hbody
    refine inSystem_applySpec _ hsys fun p hp ↦ ?_
    simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, h, _⟩
    · exact Or.inr hrk
    · omega
  | fanRep =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hbody
    refine inSystem_applySpec _ hsys fun p hp ↦ ?_
    simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hrk
    · trivial
  | repRep =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hbody
    refine inSystem_applySpec _ hsys fun p hp ↦ ?_
    simp only [bipartiteCommSpec_addedNodes, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hrk
  | fanDecay =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hbody
    refine inSystem_applySpec _ hsys fun p hp ↦ ?_
    simp only [fanDecaySpec_addedNodes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact hrk
  | fvarEra =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hbody
    exact inSystem_applySpec _ hsys (by intro _ hm; simp at hm)
  | auxFanRep =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hbody
    refine inSystem_applySpec _ hsys fun p hp ↦ ?_
    simp only [auxFanRepSpec_addedNodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hp
    rcases hp with (rfl | rfl) | ⟨_, _, rfl⟩
    · exact hrk
    · exact hrk
    · trivial
  | unpairedRepMerge =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hbody
    refine inSystem_applySpec _ hsys fun p hp ↦ ?_
    simp only [unpairedRepMergeSpec_addedNodes, List.mem_singleton] at hp; subst hp; exact hrk
  | partialRepDecay =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hbody
    refine inSystem_applySpec _ hsys fun p hp ↦ ?_
    rw [partialRepDecaySpec_addedNodes] at hp
    split_ifs at hp
    · cases hp
    · simp only [List.mem_singleton] at hp; subst hp; exact Or.inr hrk
  | completeRepDecay =>
    obtain ⟨_, _, _, _, _, hv, rfl⟩ := hbody
    exact inSystem_completeRepDecayNet hv hsys (Or.inr hrk)

/-- $\Delta_S$ is closed under `DeltaStep S` (`main.tex:857`). -/
theorem inSystem_of_deltaStep {Var : Type u} {S : Calculus} {N N' : DeltaNet Var}
    (h : DeltaStep S N N') : InSystem S N' := by
  obtain ⟨_, hw⟩ := h; exact inSystem_of_deltaStepWith hw

/-- $\Delta_S$ on isomorphism classes is closed under `DeltaStepQ S` (`main.tex:857`). -/
theorem inSystemQ_of_deltaStepQ {Var : Type u} {S : Calculus} {q₁ q₂ : DeltaNetQ Var}
    (h : DeltaStepQ S q₁ q₂) : InSystemQ S q₂ := by
  obtain ⟨_, _, _, rfl, hs⟩ := h; exact inSystem_of_deltaStep hs

/-- $\Delta_S$ is closed under `RepairedDeltaStep S`. -/
theorem inSystem_of_repairedDeltaStep {Var : Type u} {S : Calculus} {N N' : DeltaNet Var}
    (h : RepairedDeltaStep S N N') : InSystem S N' := by
  rcases h with hs | ⟨hsys, _, hfv | helim⟩
  · exact inSystem_of_deltaStep hs
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hfv
    refine inSystem_applySpec _ hsys fun p hp ↦ ?_
    simp only [fvRepSpec_addedNodes, List.mem_map, List.mem_range] at hp
    obtain ⟨_, _, rfl⟩ := hp; trivial
  · obtain ⟨_, _, hr, hkr, rfl⟩ := helim
    exact inSystem_elimUnitZeroRepNet hr hkr hsys

/-- Every core $\Delta S$-interaction is a `DeltaStep S`. -/
theorem coreStep_imp_deltaStep {Var : Type u} {S : Calculus} {N N' : DeltaNet Var}
    (h : CoreStep S N N') : DeltaStep S N N' := by
  obtain ⟨hsys, a, b, base, rk, sp, hap, hfresh, hspec, rfl⟩ := h
  have hka_sys := hsys a hap.1
  have hkb_sys := hsys b hap.2.1
  rcases coreSpec_eq_some_cases hspec with
    ⟨hka, hkb, rfl, rfl⟩ | ⟨hka, hkb, rfl, rfl⟩ | ⟨hka, hkb, rfl, rfl⟩ |
    ⟨l, d, hka, hkb, rfl, rfl⟩ | ⟨l, d, hka, hkb, rfl, rfl⟩ |
    ⟨l, d, hka, hkb, rfl, rfl⟩ | ⟨l₁, d₁, l₂, d₂, hka, hkb, hlt, hnn, rfl, rfl⟩
  · exact ⟨.fanAnn, hsys, trivial, a, b, hap, hka, hkb, rfl⟩
  · rw [hka] at hka_sys
    exact ⟨.eraAnn, hsys, (inSystemKind_eraser_iff S).1 hka_sys, a, b, hap, hka, hkb, rfl⟩
  · rw [hkb] at hkb_sys
    exact ⟨.fanEra, hsys, (inSystemKind_eraser_iff S).1 hkb_sys, a, b, base, hap, hka, hkb,
      fun k hk ↦ hfresh k (by rw [coreSpecFreshCount_fan_era hka hkb]; exact hk), rfl⟩
  · rw [hka] at hka_sys; rw [hkb] at hkb_sys
    have hSK : S = .K := by
      rcases (inSystemKind_replicator_iff S l d).1 hka_sys with rfl | rfl <;>
        rcases (inSystemKind_eraser_iff _).1 hkb_sys with h | h <;> first | rfl | cases h
    exact ⟨.repEra, hsys, hSK, a, b, base, l, d, hap, hka, hkb,
      fun k hk ↦ hfresh k (by rw [coreSpecFreshCount_rep_era hka hkb]; exact hk), rfl⟩
  · rw [hkb] at hkb_sys
    exact ⟨.fanRep, hsys, (inSystemKind_replicator_iff S l d).1 hkb_sys, a, b, base, l, d, hap,
      hka, hkb, fun k hk ↦ hfresh k (by rw [coreSpecFreshCount_fan_rep hka hkb]; exact hk), rfl⟩
  · rw [hka] at hka_sys
    exact ⟨.repAnn, hsys, (inSystemKind_replicator_iff S l d).1 hka_sys, a, b, l, d, hap, hka, hkb,
      rfl⟩
  · rw [hka] at hka_sys
    have hne : ¬ (l₁ = l₂ ∧ d₁ = d₂) := fun hc ↦ Nat.ne_of_lt hlt hc.1
    exact ⟨.repRep, hsys, (inSystemKind_replicator_iff S l₁ d₁).1 hka_sys, a, b, base, l₁, l₂,
      d₁, d₂, hap, hka, hkb, hlt, hnn,
      fun k hk ↦ hfresh k (by rw [coreSpecFreshCount_rep_rep_ne hka hkb hne]; exact hk), rfl⟩

/-- Every quotient-level core step `CoreStepQ S` is a `DeltaStepQ S`. -/
theorem coreStepQ_imp_deltaStepQ {Var : Type u} {S : Calculus} {q₁ q₂ : DeltaNetQ Var}
    (h : CoreStepQ S q₁ q₂) : DeltaStepQ S q₁ q₂ := by
  obtain ⟨N₁, N₂, h1, h2, hs⟩ := h
  exact ⟨N₁, N₂, h1, h2, coreStep_imp_deltaStep hs⟩

/-- For $S = L$, `DeltaStep .L` coincides exactly with `CoreStep .L`. -/
theorem deltaStep_L_iff_coreStep_L {Var : Type u} {N N' : DeltaNet Var} :
    DeltaStep .L N N' ↔ CoreStep .L N N' := by
  constructor
  · rintro ⟨rk, hsys, hrk, hbody⟩
    cases rk <;> simp [DeltaRuleKind.inSystem] at hrk
    obtain ⟨a, b, hap, hka, hkb, rfl⟩ := hbody
    exact ⟨hsys, a, b, N.freshId, .fanAnn, annSpec a b 2, hap,
      fun k _ ↦ N.freshId_add_not_mem k, coreSpec_fan_fan hka hkb, rfl⟩
  · exact coreStep_imp_deltaStep

/-- For $S = A$, `DeltaStep .A` coincides exactly with `DeltaAStep`. -/
theorem deltaStep_A_iff_deltaAStep {Var : Type u} {N N' : DeltaNet Var} :
    DeltaStep .A N N' ↔ DeltaAStep N N' := by
  constructor
  · rintro ⟨rk, hsys, hrk, hbody⟩
    cases rk with
    | fanAnn => exact ⟨.fanAnn, hsys, hbody⟩
    | eraAnn => exact ⟨.eraAnn, hsys, hbody⟩
    | fanEra => exact ⟨.fanEra, hsys, hbody⟩
    | fanDecay => exact ⟨.fanDecay, hsys, hbody⟩
    | fvarEra => exact ⟨.fvarEra, hsys, hbody⟩
    | _ => simp [DeltaRuleKind.inSystem] at hrk
  · rintro ⟨rk, hsys, hbody⟩
    cases rk with
    | fanAnn => exact ⟨.fanAnn, hsys, trivial, hbody⟩
    | eraAnn => exact ⟨.eraAnn, hsys, Or.inl rfl, hbody⟩
    | fanEra => exact ⟨.fanEra, hsys, Or.inl rfl, hbody⟩
    | fanDecay => exact ⟨.fanDecay, hsys, Or.inl rfl, hbody⟩
    | fvarEra => exact ⟨.fvarEra, hsys, Or.inl rfl, hbody⟩

/-- For $S = A$, `DeltaStepQ .A` coincides exactly with `DeltaAStepQ`. -/
theorem deltaStepQ_A_iff_deltaAStepQ {Var : Type u} {q₁ q₂ : DeltaNetQ Var} :
    DeltaStepQ .A q₁ q₂ ↔ DeltaAStepQ q₁ q₂ := by
  constructor
  · rintro ⟨N₁, N₂, h1, h2, hs⟩; exact ⟨N₁, N₂, h1, h2, deltaStep_A_iff_deltaAStep.1 hs⟩
  · rintro ⟨N₁, N₂, h1, h2, hs⟩; exact ⟨N₁, N₂, h1, h2, deltaStep_A_iff_deltaAStep.2 hs⟩

/-- No canonical $\Delta S$-net contains a 1-port delta-0 replicator (`main.tex:596`). -/
theorem translateTerm_no_unit_zero_rep {Var : Type u} [HasFresh Var] (S : Calculus)
    (t : LambdaTerm S Var) {v l : ℕ} :
    (translateTerm S t).kind v ≠ .replicator l [0] := by
  have hfrag : ∀ (u : Term Var) (lv : ℕ) (top : Port) (nxt : ℕ),
      ∀ p ∈ (buildFrag S u lv top nxt).nodes, ∀ l', p.2 ≠ .replicator l' [0] := by
    intro u
    induction u with
    | bvar _ => intro _ _ _ _ hp; simp [buildFrag_bvar] at hp
    | fvar _ =>
      intro _ _ _ _ hp _
      simp only [buildFrag_fvar, List.mem_singleton] at hp
      rw [hp]; simp
    | app M N ihM ihN =>
      intro lv top nxt p hp l'
      simp only [buildFrag_app, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hM | hN
      · simp
      · exact ihM lv _ _ p hM l'
      · exact ihN (lv + 1) _ _ p hN l'
    | abs body ih =>
      intro lv top nxt p hp l'
      rw [buildFrag_abs] at hp
      dsimp only at hp
      cases hsp : (splitBVars (buildFrag S body lv (nxt, 1) (nxt + 1)).bvars).1 with
      | nil =>
        simp only [hsp, List.mem_cons] at hp
        rcases hp with rfl | rfl | hB
        · simp
        · simp
        · exact ih lv _ _ p hB l'
      | cons a rest =>
        cases rest with
        | nil =>
          rcases a with ⟨q, l₀⟩
          simp only [hsp] at hp
          split_ifs at hp with hc
          · simp only [List.mem_cons] at hp
            rcases hp with rfl | hB
            · simp
            · exact ih lv _ _ p hB l'
          · simp only [not_or] at hc
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hB
            · simp
            · intro h; injection h with _ hd; simp at hd; omega
            · exact ih lv _ _ p hB l'
        | cons b tl =>
          simp only [hsp, List.mem_cons] at hp
          rcases hp with rfl | rfl | hB
          · simp
          · intro h; injection h with _ hd; have := congrArg List.length hd; simp at this
          · exact ih lv _ _ p hB l'
  change (match ((0, AgentKind.root) :: (buildFrag S t.term 0 (0, 0) 1).nodes).find?
      (fun p ↦ p.1 = v) with
    | some (_, k) => k | none => .root) ≠ .replicator l [0]
  cases hfind : ((0, AgentKind.root) :: (buildFrag S t.term 0 (0, 0) 1).nodes).find?
      (fun p ↦ p.1 = v) with
  | none => simp
  | some p =>
    rcases p with ⟨w, kw⟩
    have hmem := List.mem_of_find?_eq_some hfind
    simp only [List.mem_cons] at hmem
    rcases hmem with h0 | h1
    · cases h0; simp
    · exact hfrag t.term 0 (0, 0) 1 (w, kw) h1 l

/-! ### Exact 6-Step Constant-Space Cyclic Reduction of $\phi_I(\Omega)$ (`main.tex:361`) -/

private theorem annSpec2_nodes {Var : Type u} {N : DeltaNet Var} {a b : ℕ}
    (hv : ValidSpec N (annSpec a b 2)) :
    (applySpec N (annSpec a b 2) hv).nodes = N.nodes \ {a, b} := by
  simp [applySpec_nodes]

private theorem annSpec2_kind {Var : Type u} {N : DeltaNet Var} {a b : ℕ}
    (hv : ValidSpec N (annSpec a b 2)) (v : ℕ) :
    (applySpec N (annSpec a b 2) hv).kind v = N.kind v := by
  simp [applySpec_kind]

private theorem annSpec2_loops {Var : Type u} {N : DeltaNet Var} {a b : ℕ}
    (hv : ValidSpec N (annSpec a b 2)) :
    (applySpec N (annSpec a b 2) hv).loops =
      (glueOne (a, 2) (b, 2) (glueOne (a, 1) (b, 1)
        (unwireOne (a, 0) (b, 0) N.mate, N.loops))).2 := by
  simp [applySpec_loops, List.range_succ]

private theorem annSpec2_mate {Var : Type u} {N : DeltaNet Var} {a b : ℕ}
    (hv : ValidSpec N (annSpec a b 2)) (p : Port) :
    (applySpec N (annSpec a b 2) hv).mate p =
      (glueOne (a, 2) (b, 2) (glueOne (a, 1) (b, 1)
        (unwireOne (a, 0) (b, 0) N.mate, N.loops))).1 p := by
  simp [applySpec_mate, unionWiring_eval, List.range_succ]

private theorem comm22_nodes {Var : Type u} {N : DeltaNet Var} {a b base : ℕ}
    {kB kA : ℕ → AgentKind Var}
    (hv : ValidSpec N (bipartiteCommSpec a b base 2 2 kB kA)) :
    (applySpec N (bipartiteCommSpec a b base 2 2 kB kA) hv).nodes =
      (N.nodes \ {a, b}) ∪ {base, base + 1, base + 2, base + 3} := by
  ext v
  simp only [applySpec_nodes, bipartiteCommSpec_removed, bipartiteCommSpec_addedNodes,
    List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_insert, Finset.mem_singleton]
  have h0 : base + 0 = base := by omega
  have h2 : base + 2 + 0 = base + 2 := by omega
  have h3 : base + 2 + 1 = base + 3 := by omega
  rw [h0, h2, h3]
  tauto

private theorem comm22_kind {Var : Type u} {N : DeltaNet Var} {a b base : ℕ}
    {kB kA : ℕ → AgentKind Var}
    (hv : ValidSpec N (bipartiteCommSpec a b base 2 2 kB kA)) (v : ℕ) :
    (applySpec N (bipartiteCommSpec a b base 2 2 kB kA) hv).kind v =
      if v = base then kB 0
      else if v = base + 1 then kB 1
      else if v = base + 2 then kA 0
      else if v = base + 3 then kA 1
      else N.kind v := by
  simp only [applySpec_kind, bipartiteCommSpec_addedNodes, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.find?]
  have h0 : base + 0 = base := by omega
  have h2 : base + 2 + 0 = base + 2 := by omega
  have h3 : base + 2 + 1 = base + 3 := by omega
  rw [h0, h2, h3]
  by_cases h1 : v = base
  · subst h1; simp
  · by_cases h2' : v = base + 1
    · subst h2'; simp
    · by_cases h3' : v = base + 2
      · subst h3'; simp
      · by_cases h4' : v = base + 3
        · subst h4'; simp
        · simp [h1, h2', h3', h4', Ne.symm h1, Ne.symm h2', Ne.symm h3', Ne.symm h4']

private theorem comm22_loops {Var : Type u} {N : DeltaNet Var} {a b base : ℕ}
    {kB kA : ℕ → AgentKind Var}
    (hv : ValidSpec N (bipartiteCommSpec a b base 2 2 kB kA)) :
    (applySpec N (bipartiteCommSpec a b base 2 2 kB kA) hv).loops = N.loops := by
  simp [applySpec_loops]

private theorem comm22_mate {Var : Type u} {N : DeltaNet Var} {a b base : ℕ}
    {kB kA : ℕ → AgentKind Var}
    (hv : ValidSpec N (bipartiteCommSpec a b base 2 2 kB kA)) (p : Port) :
    let sw := swapList [((a, 1), (base, 0)), ((a, 2), (base + 1, 0)),
      ((b, 1), (base + 2, 0)), ((b, 2), (base + 3, 0))]
    let iw := [((base, 1), (base + 2, 1)), ((base, 2), (base + 3, 1)),
      ((base + 1, 1), (base + 2, 2)), ((base + 1, 2), (base + 3, 2))]
    (applySpec N (bipartiteCommSpec a b base 2 2 kB kA) hv).mate p =
      if p ∈ (pairPorts iw).toFinset then listWiring iw p
      else sw (unwireOne (a, 0) (b, 0) N.mate (sw.symm p)) := by
  simp [applySpec_mate, unionWiring_eval, List.range_succ]

private structure Omega0State {Var : Type u} (N₀ : DeltaNet Var) : Prop where
  sys : InSystem .I N₀
  nodes : N₀.nodes = {0, 1, 2, 3, 4, 5, 6, 7}
  k0 : N₀.kind 0 = .root
  k1 : N₀.kind 1 = .fan
  k2 : N₀.kind 2 = .fan
  k3 : N₀.kind 3 = .fan
  k4 : N₀.kind 4 = .replicator 1 [-1, 0]
  k5 : N₀.kind 5 = .fan
  k6 : N₀.kind 6 = .fan
  k7 : N₀.kind 7 = .replicator 2 [-1, 0]
  loops : N₀.loops = 0
  m00 : N₀.mate (0, 0) = (1, 1)
  m10 : N₀.mate (1, 0) = (2, 0)
  m12 : N₀.mate (1, 2) = (5, 0)
  m21 : N₀.mate (2, 1) = (3, 1)
  m22 : N₀.mate (2, 2) = (4, 0)
  m30 : N₀.mate (3, 0) = (4, 1)
  m32 : N₀.mate (3, 2) = (4, 2)
  m51 : N₀.mate (5, 1) = (6, 1)
  m52 : N₀.mate (5, 2) = (7, 0)
  m60 : N₀.mate (6, 0) = (7, 1)
  m62 : N₀.mate (6, 2) = (7, 2)

private structure Omega3State {Var : Type u} (N₃ : DeltaNet Var) : Prop where
  sys : InSystem .I N₃
  nodes : N₃.nodes = {0, 3, 6, 8, 10, 11, 12, 13, 14, 15}
  k0 : N₃.kind 0 = .root
  k3 : N₃.kind 3 = .fan
  k6 : N₃.kind 6 = .fan
  k8 : N₃.kind 8 = .replicator 1 [-1, 0]
  k10 : N₃.kind 10 = .fan
  k11 : N₃.kind 11 = .fan
  k12 : N₃.kind 12 = .replicator 1 [-1, 0]
  k13 : N₃.kind 13 = .replicator 2 [-1, 0]
  k14 : N₃.kind 14 = .replicator 1 [-1, 0]
  k15 : N₃.kind 15 = .replicator 1 [-1, 0]
  loops : N₃.loops = 0
  m00 : N₃.mate (0, 0) = (3, 1)
  m30 : N₃.mate (3, 0) = (10, 0)
  m32 : N₃.mate (3, 2) = (11, 0)
  m81 : N₃.mate (8, 1) = (10, 1)
  m82 : N₃.mate (8, 2) = (11, 1)
  m60 : N₃.mate (6, 0) = (14, 0)
  m61 : N₃.mate (6, 1) = (8, 0)
  m62 : N₃.mate (6, 2) = (15, 0)
  m102 : N₃.mate (10, 2) = (12, 0)
  m112 : N₃.mate (11, 2) = (13, 0)
  m122 : N₃.mate (12, 2) = (15, 1)
  m132 : N₃.mate (13, 2) = (15, 2)
  m141 : N₃.mate (14, 1) = (12, 1)
  m142 : N₃.mate (14, 2) = (13, 1)

private structure Omega6State {Var : Type u} (N₆ : DeltaNet Var) : Prop where
  nodes : N₆.nodes = {0, 3, 10, 11, 12, 13, 18, 19}
  k0 : N₆.kind 0 = .root
  k3 : N₆.kind 3 = .fan
  k10 : N₆.kind 10 = .fan
  k11 : N₆.kind 11 = .fan
  k12 : N₆.kind 12 = .replicator 1 [-1, 0]
  k13 : N₆.kind 13 = .replicator 2 [-1, 0]
  k18 : N₆.kind 18 = .fan
  k19 : N₆.kind 19 = .fan
  loops : N₆.loops = 0
  m00 : N₆.mate (0, 0) = (3, 1)
  m30 : N₆.mate (3, 0) = (10, 0)
  m32 : N₆.mate (3, 2) = (11, 0)
  m101 : N₆.mate (10, 1) = (18, 1)
  m102 : N₆.mate (10, 2) = (12, 0)
  m111 : N₆.mate (11, 1) = (19, 1)
  m112 : N₆.mate (11, 2) = (13, 0)
  m180 : N₆.mate (18, 0) = (12, 1)
  m190 : N₆.mate (19, 0) = (13, 1)
  m182 : N₆.mate (18, 2) = (12, 2)
  m192 : N₆.mate (19, 2) = (13, 2)

private theorem omega_state0_translate {Var : Type u} [HasFresh Var] :
    let tΩ : LambdaTerm .I Var := LambdaTerm.ofInLambda (omegaTerm_inLambda_I (Var := Var))
    Omega0State (translateTerm .I tΩ) := by
  intro tΩ
  refine {
    sys := inSystem_translateTerm .I tΩ
    nodes := by
      ext v
      simp [translateTerm_nodes, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]; omega
    k0 := by simp [translateTerm_kind]
    k1 := by
      simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq, List.find?]
    k2 := by
      simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq, List.find?]
    k3 := by
      simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq, List.find?]
    k4 := by
      simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq, List.find?]
    k5 := by
      simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq, List.find?]
    k6 := by
      simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq, List.find?]
    k7 := by
      simp [translateTerm_kind, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq, List.find?]
    loops := rfl
    m00 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
    m10 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
    m12 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
    m21 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
    m22 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
    m30 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
    m32 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
    m51 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
    m52 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
    m60 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
    m62 := by
      simp [translateTerm_mate, buildFrag_app, buildFrag_abs, buildFrag_bvar, tΩ, omegaTerm_eq,
        selfAppTerm_eq]
  }

private theorem omega_step0_to_3 {Var : Type u} {N₀ : DeltaNet Var} (h0 : Omega0State N₀) :
    ∃ N₁ N₂ N₃ : DeltaNet Var,
      CoreStep .I N₀ N₁ ∧ CoreStep .I N₁ N₂ ∧ CoreStep .I N₂ N₃ ∧ Omega3State N₃ := by
  have hm0_11 : N₀.mate (1, 1) = (0, 0) := by rw [← h0.m00, N₀.mate_involutive]
  -- Step 1: fanAnn (1, 2)
  have hap1 : IsActivePair N₀ 1 2 :=
    ⟨by rw [h0.nodes]; simp, by rw [h0.nodes]; simp, by omega,
     by simp [h0.k1], by simp [h0.k2], h0.m10⟩
  have hsp1 : coreSpec N₀ 1 2 8 = some (.fanAnn, annSpec 1 2 2) := coreSpec_fan_fan h0.k1 h0.k2
  have hfr1 : ∀ k < coreSpecFreshCount N₀ 1 2, 8 + k ∉ N₀.nodes := fun k hk ↦ by
    rw [coreSpecFreshCount_fan_fan h0.k1 h0.k2] at hk; omega
  have hvs1 := validSpec_coreSpec hap1 hfr1 hsp1
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : DeltaNet Var, N₁ = applySpec N₀ (annSpec 1 2 2) hvs1 := ⟨_, rfl⟩
  have hstep1 : CoreStep .I N₀ N₁ :=
    ⟨h0.sys, 1, 2, 8, .fanAnn, annSpec 1 2 2, hap1, hfr1, hsp1, hN₁⟩
  have hsys1 : InSystem .I N₁ := inSystem_of_coreStep hstep1
  have h1_nodes : N₁.nodes = {0, 3, 4, 5, 6, 7} := by
    rw [hN₁, annSpec2_nodes, h0.nodes]; ext v; simp; omega
  have h1_kind : ∀ v, N₁.kind v = N₀.kind v := fun v ↦ by rw [hN₁, annSpec2_kind]
  have h1_loops : N₁.loops = 0 := by
    rw [hN₁, annSpec2_loops]
    simp [glueOne_snd_eval, glueOne_fst_eval, unwireOne_eval, hm0_11, h0.m21, h0.m12, h0.loops]
  have hm1_00 : N₁.mate (0, 0) = (3, 1) := by
    rw [hN₁, annSpec2_mate]; simp [glueOne_fst_eval, unwireOne_eval, hm0_11, h0.m21, h0.m12, h0.m22]
  have hm1_50 : N₁.mate (5, 0) = (4, 0) := by
    rw [hN₁, annSpec2_mate]; simp [glueOne_fst_eval, unwireOne_eval, hm0_11, h0.m21, h0.m12, h0.m22]
  have hm1_30 : N₁.mate (3, 0) = (4, 1) := by
    rw [hN₁, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_11, h0.m21, h0.m12, h0.m22, h0.m30]
  have hm1_32 : N₁.mate (3, 2) = (4, 2) := by
    rw [hN₁, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_11, h0.m21, h0.m12, h0.m22, h0.m32]
  have hm1_51 : N₁.mate (5, 1) = (6, 1) := by
    rw [hN₁, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_11, h0.m21, h0.m12, h0.m22, h0.m51]
  have hm1_52 : N₁.mate (5, 2) = (7, 0) := by
    rw [hN₁, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_11, h0.m21, h0.m12, h0.m22, h0.m52]
  have hm1_60 : N₁.mate (6, 0) = (7, 1) := by
    rw [hN₁, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_11, h0.m21, h0.m12, h0.m22, h0.m60]
  have hm1_61 : N₁.mate (6, 1) = (5, 1) := by rw [← hm1_51, N₁.mate_involutive]
  have hm1_62 : N₁.mate (6, 2) = (7, 2) := by
    rw [hN₁, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm0_11, h0.m21, h0.m12, h0.m22, h0.m62]
  clear hN₁ hvs1 hfr1 hsp1 hap1
  -- Step 2: fanRep (5, 4) with base = 8
  have hap2 : IsActivePair N₁ 5 4 :=
    ⟨by rw [h1_nodes]; simp, by rw [h1_nodes]; simp, by omega,
     by simp [h1_kind, h0.k5], by simp [h1_kind, h0.k4], hm1_50⟩
  have hsp2 : coreSpec N₁ 5 4 8 = some (.fanRep,
      bipartiteCommSpec 5 4 8 2 2 (fun _ ↦ .replicator 1 [-1, 0]) (fun _ ↦ .fan)) :=
    coreSpec_fan_rep (by rw [h1_kind, h0.k5]) (by rw [h1_kind, h0.k4])
  have hfr2 : ∀ k < coreSpecFreshCount N₁ 5 4, 8 + k ∉ N₁.nodes := fun k _ ↦ by
    rw [h1_nodes]; simp; omega
  have hvs2 := validSpec_coreSpec hap2 hfr2 hsp2
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : DeltaNet Var,
      N₂ = applySpec N₁ (bipartiteCommSpec 5 4 8 2 2 (fun _ ↦ .replicator 1 [-1, 0])
        (fun _ ↦ .fan)) hvs2 := ⟨_, rfl⟩
  have hstep2 : CoreStep .I N₁ N₂ := ⟨hsys1, 5, 4, 8, .fanRep, _, hap2, hfr2, hsp2, hN₂⟩
  have hsys2 : InSystem .I N₂ := inSystem_of_coreStep hstep2
  have h2_nodes : N₂.nodes = {0, 3, 6, 7, 8, 9, 10, 11} := by
    rw [hN₂, comm22_nodes, h1_nodes]; ext v; simp; omega
  have h2_k : N₂.kind 0 = .root ∧ N₂.kind 3 = .fan ∧ N₂.kind 6 = .fan ∧
      N₂.kind 7 = .replicator 2 [-1, 0] ∧ N₂.kind 8 = .replicator 1 [-1, 0] ∧
      N₂.kind 9 = .replicator 1 [-1, 0] ∧ N₂.kind 10 = .fan ∧ N₂.kind 11 = .fan := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [hN₂, comm22_kind]; simp [h1_kind, h0.k0, h0.k3, h0.k6, h0.k7]
  have h2_loops : N₂.loops = 0 := by rw [hN₂, comm22_loops, h1_loops]
  have hm2_00 : N₂.mate (0, 0) = (3, 1) := by
    rw [hN₂, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_00]
  have hm2_30 : N₂.mate (3, 0) = (10, 0) := by
    rw [hN₂, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_30]
  have hm2_32 : N₂.mate (3, 2) = (11, 0) := by
    rw [hN₂, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_32]
  have hm2_60 : N₂.mate (6, 0) = (7, 1) := by
    rw [hN₂, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_60]
  have hm2_61 : N₂.mate (6, 1) = (8, 0) := by
    rw [hN₂, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_61]
  have hm2_62 : N₂.mate (6, 2) = (7, 2) := by
    rw [hN₂, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_62]
  have hm2_90 : N₂.mate (9, 0) = (7, 0) := by
    rw [hN₂, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm1_52]
  have hm2_81 : N₂.mate (8, 1) = (10, 1) := by rw [hN₂, comm22_mate]; simp
  have hm2_82 : N₂.mate (8, 2) = (11, 1) := by rw [hN₂, comm22_mate]; simp
  have hm2_91 : N₂.mate (9, 1) = (10, 2) := by rw [hN₂, comm22_mate]; simp
  have hm2_92 : N₂.mate (9, 2) = (11, 2) := by rw [hN₂, comm22_mate]; simp
  have hm2_102 : N₂.mate (10, 2) = (9, 1) := by rw [← hm2_91, N₂.mate_involutive]
  have hm2_112 : N₂.mate (11, 2) = (9, 2) := by rw [← hm2_92, N₂.mate_involutive]
  clear hN₂ hvs2 hfr2 hsp2 hap2
  -- Step 3: repRep (9, 7) with base = 12
  have hap3 : IsActivePair N₂ 9 7 :=
    ⟨by rw [h2_nodes]; simp, by rw [h2_nodes]; simp, by omega,
     by simp [h2_k.2.2.2.2.2.1], by simp [h2_k.2.2.2.1], hm2_90⟩
  have hsp3 : coreSpec N₂ 9 7 12 = some (.repRep, bipartiteCommSpec 9 7 12 2 2
      (fun i ↦ .replicator ((2 : ℤ) + ([-1, 0] : List ℤ).getD i 0).toNat [-1, 0])
      (fun _ ↦ .replicator 1 [-1, 0])) := by
    simpa using coreSpec_rep_rep_lt h2_k.2.2.2.2.2.1 h2_k.2.2.2.1 Nat.one_lt_two (by simp)
  have hfr3 : ∀ k < coreSpecFreshCount N₂ 9 7, 12 + k ∉ N₂.nodes := fun k _ ↦ by
    rw [h2_nodes]; simp; omega
  have hvs3 := validSpec_coreSpec hap3 hfr3 hsp3
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : DeltaNet Var,
      N₃ = applySpec N₂ (bipartiteCommSpec 9 7 12 2 2
        (fun i ↦ .replicator ((2 : ℤ) + ([-1, 0] : List ℤ).getD i 0).toNat [-1, 0])
        (fun _ ↦ .replicator 1 [-1, 0])) hvs3 := ⟨_, rfl⟩
  have hstep3 : CoreStep .I N₂ N₃ := ⟨hsys2, 9, 7, 12, .repRep, _, hap3, hfr3, hsp3, hN₃⟩
  have hm3_121 : N₃.mate (12, 1) = (14, 1) := by rw [hN₃, comm22_mate]; simp
  have hm3_131 : N₃.mate (13, 1) = (14, 2) := by rw [hN₃, comm22_mate]; simp
  refine ⟨N₁, N₂, N₃, hstep1, hstep2, hstep3, {
    sys := inSystem_of_coreStep hstep3
    nodes := by rw [hN₃, comm22_nodes, h2_nodes]; ext v; simp; omega
    k0 := by rw [hN₃, comm22_kind]; simp [h2_k]
    k3 := by rw [hN₃, comm22_kind]; simp [h2_k]
    k6 := by rw [hN₃, comm22_kind]; simp [h2_k]
    k8 := by rw [hN₃, comm22_kind]; simp [h2_k]
    k10 := by rw [hN₃, comm22_kind]; simp [h2_k]
    k11 := by rw [hN₃, comm22_kind]; simp [h2_k]
    k12 := by rw [hN₃, comm22_kind]; simp
    k13 := by rw [hN₃, comm22_kind]; simp
    k14 := by rw [hN₃, comm22_kind]; simp
    k15 := by rw [hN₃, comm22_kind]; simp
    loops := by rw [hN₃, comm22_loops, h2_loops]
    m00 := by rw [hN₃, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm2_00]
    m30 := by rw [hN₃, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm2_30]
    m32 := by rw [hN₃, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm2_32]
    m81 := by rw [hN₃, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm2_81]
    m82 := by rw [hN₃, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm2_82]
    m60 := by rw [hN₃, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm2_60]
    m61 := by rw [hN₃, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm2_61]
    m62 := by rw [hN₃, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm2_62]
    m102 := by rw [hN₃, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm2_102]
    m112 := by rw [hN₃, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, hm2_112]
    m122 := by rw [hN₃, comm22_mate]; simp
    m132 := by rw [hN₃, comm22_mate]; simp
    m141 := by rw [← hm3_121, N₃.mate_involutive]
    m142 := by rw [← hm3_131, N₃.mate_involutive]
  }⟩

private theorem omega_step3_to_6 {Var : Type u} {N₃ : DeltaNet Var} (h3 : Omega3State N₃) :
    ∃ N₄ N₅ N₆ : DeltaNet Var,
      CoreStep .I N₃ N₄ ∧ CoreStep .I N₄ N₅ ∧ CoreStep .I N₅ N₆ ∧ Omega6State N₆ := by
  -- Step 4: fanRep (6, 14) with base = 16
  have hap4 : IsActivePair N₃ 6 14 :=
    ⟨by rw [h3.nodes]; simp, by rw [h3.nodes]; simp, by omega,
     by simp [h3.k6], by simp [h3.k14], h3.m60⟩
  have hsp4 : coreSpec N₃ 6 14 16 = some (.fanRep,
      bipartiteCommSpec 6 14 16 2 2 (fun _ ↦ .replicator 1 [-1, 0]) (fun _ ↦ .fan)) :=
    coreSpec_fan_rep h3.k6 h3.k14
  have hfr4 : ∀ k < coreSpecFreshCount N₃ 6 14, 16 + k ∉ N₃.nodes := fun k _ ↦ by
    rw [h3.nodes]; simp; omega
  have hvs4 := validSpec_coreSpec hap4 hfr4 hsp4
  obtain ⟨N₄, hN₄⟩ : ∃ N₄ : DeltaNet Var,
      N₄ = applySpec N₃ (bipartiteCommSpec 6 14 16 2 2 (fun _ ↦ .replicator 1 [-1, 0])
        (fun _ ↦ .fan)) hvs4 := ⟨_, rfl⟩
  have hstep4 : CoreStep .I N₃ N₄ := ⟨h3.sys, 6, 14, 16, .fanRep, _, hap4, hfr4, hsp4, hN₄⟩
  have hsys4 : InSystem .I N₄ := inSystem_of_coreStep hstep4
  have h4_nodes : N₄.nodes = {0, 3, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19} := by
    rw [hN₄, comm22_nodes, h3.nodes]; ext v; simp; omega
  have h4_k : N₄.kind 0 = .root ∧ N₄.kind 3 = .fan ∧ N₄.kind 8 = .replicator 1 [-1, 0] ∧
      N₄.kind 10 = .fan ∧ N₄.kind 11 = .fan ∧ N₄.kind 12 = .replicator 1 [-1, 0] ∧
      N₄.kind 13 = .replicator 2 [-1, 0] ∧ N₄.kind 15 = .replicator 1 [-1, 0] ∧
      N₄.kind 16 = .replicator 1 [-1, 0] ∧ N₄.kind 17 = .replicator 1 [-1, 0] ∧
      N₄.kind 18 = .fan ∧ N₄.kind 19 = .fan := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [hN₄, comm22_kind]; simp [h3.k0, h3.k3, h3.k8, h3.k10, h3.k11, h3.k12, h3.k13, h3.k15]
  have h4_loops : N₄.loops = 0 := by rw [hN₄, comm22_loops, h3.loops]
  have hm4_00 : N₄.mate (0, 0) = (3, 1) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m00]
  have hm4_30 : N₄.mate (3, 0) = (10, 0) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m30]
  have hm4_32 : N₄.mate (3, 2) = (11, 0) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m32]
  have hm4_102 : N₄.mate (10, 2) = (12, 0) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m102]
  have hm4_112 : N₄.mate (11, 2) = (13, 0) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m112]
  have hm4_81 : N₄.mate (8, 1) = (10, 1) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m81]
  have hm4_82 : N₄.mate (8, 2) = (11, 1) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m82]
  have hm4_122 : N₄.mate (12, 2) = (15, 1) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m122]
  have hm4_132 : N₄.mate (13, 2) = (15, 2) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m132]
  have hm4_160 : N₄.mate (16, 0) = (8, 0) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m61]
  have hm4_170 : N₄.mate (17, 0) = (15, 0) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m62]
  have hm4_180 : N₄.mate (18, 0) = (12, 1) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m141]
  have hm4_190 : N₄.mate (19, 0) = (13, 1) := by
    rw [hN₄, comm22_mate]; simp [Equiv.swap_apply_def, unwireOne_eval, h3.m142]
  have hm4_161 : N₄.mate (16, 1) = (18, 1) := by rw [hN₄, comm22_mate]; simp
  have hm4_162 : N₄.mate (16, 2) = (19, 1) := by rw [hN₄, comm22_mate]; simp
  have hm4_171 : N₄.mate (17, 1) = (18, 2) := by rw [hN₄, comm22_mate]; simp
  have hm4_172 : N₄.mate (17, 2) = (19, 2) := by rw [hN₄, comm22_mate]; simp
  have hm4_151 : N₄.mate (15, 1) = (12, 2) := by rw [← hm4_122, N₄.mate_involutive]
  have hm4_152 : N₄.mate (15, 2) = (13, 2) := by rw [← hm4_132, N₄.mate_involutive]
  clear hN₄ hvs4 hfr4 hsp4 hap4
  -- Step 5: repAnn (16, 8)
  have hap5 : IsActivePair N₄ 16 8 :=
    ⟨by rw [h4_nodes]; simp, by rw [h4_nodes]; simp, by omega,
     by simp [h4_k.2.2.2.2.2.2.2.2.1], by simp [h4_k.2.2.1], hm4_160⟩
  have hsp5 : coreSpec N₄ 16 8 20 = some (.repAnn, annSpec 16 8 2) :=
    coreSpec_rep_rep_eq h4_k.2.2.2.2.2.2.2.2.1 h4_k.2.2.1
  have hfr5 : ∀ k < coreSpecFreshCount N₄ 16 8, 20 + k ∉ N₄.nodes := fun k hk ↦ by
    rw [coreSpecFreshCount_rep_rep_eq h4_k.2.2.2.2.2.2.2.2.1 h4_k.2.2.1] at hk; omega
  have hvs5 := validSpec_coreSpec hap5 hfr5 hsp5
  obtain ⟨N₅, hN₅⟩ : ∃ N₅ : DeltaNet Var, N₅ = applySpec N₄ (annSpec 16 8 2) hvs5 := ⟨_, rfl⟩
  have hstep5 : CoreStep .I N₄ N₅ :=
    ⟨hsys4, 16, 8, 20, .repAnn, annSpec 16 8 2, hap5, hfr5, hsp5, hN₅⟩
  have hsys5 : InSystem .I N₅ := inSystem_of_coreStep hstep5
  have h5_nodes : N₅.nodes = {0, 3, 10, 11, 12, 13, 15, 17, 18, 19} := by
    rw [hN₅, annSpec2_nodes, h4_nodes]; ext v; simp; omega
  have h5_kind : ∀ v, N₅.kind v = N₄.kind v := fun v ↦ by rw [hN₅, annSpec2_kind]
  have h5_loops : N₅.loops = 0 := by
    rw [hN₅, annSpec2_loops]
    simp [glueOne_snd_eval, glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, h4_loops]
  have hm5_00 : N₅.mate (0, 0) = (3, 1) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_00]
  have hm5_30 : N₅.mate (3, 0) = (10, 0) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_30]
  have hm5_32 : N₅.mate (3, 2) = (11, 0) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_32]
  have hm5_101 : N₅.mate (10, 1) = (18, 1) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82]
  have hm5_102 : N₅.mate (10, 2) = (12, 0) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_102]
  have hm5_111 : N₅.mate (11, 1) = (19, 1) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82]
  have hm5_112 : N₅.mate (11, 2) = (13, 0) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_112]
  have hm5_180 : N₅.mate (18, 0) = (12, 1) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_180]
  have hm5_190 : N₅.mate (19, 0) = (13, 1) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_190]
  have hm5_170 : N₅.mate (17, 0) = (15, 0) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_170]
  have hm5_171 : N₅.mate (17, 1) = (18, 2) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_171]
  have hm5_172 : N₅.mate (17, 2) = (19, 2) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_172]
  have hm5_151 : N₅.mate (15, 1) = (12, 2) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_151]
  have hm5_152 : N₅.mate (15, 2) = (13, 2) := by
    rw [hN₅, annSpec2_mate]
    simp [glueOne_fst_eval, unwireOne_eval, hm4_161, hm4_81, hm4_162, hm4_82, hm4_152]
  clear hN₅ hvs5 hfr5 hsp5 hap5
  -- Step 6: repAnn (17, 15)
  have hap6 : IsActivePair N₅ 17 15 :=
    ⟨by rw [h5_nodes]; simp, by rw [h5_nodes]; simp, by omega,
     by simp [h5_kind, h4_k.2.2.2.2.2.2.2.2.2.1],
     by simp [h5_kind, h4_k.2.2.2.2.2.2.2.1], hm5_170⟩
  have hsp6 : coreSpec N₅ 17 15 20 = some (.repAnn, annSpec 17 15 2) :=
    coreSpec_rep_rep_eq (by rw [h5_kind, h4_k.2.2.2.2.2.2.2.2.2.1])
      (by rw [h5_kind, h4_k.2.2.2.2.2.2.2.1])
  have hfr6 : ∀ k < coreSpecFreshCount N₅ 17 15, 20 + k ∉ N₅.nodes := fun k hk ↦ by
    rw [coreSpecFreshCount_rep_rep_eq (by rw [h5_kind, h4_k.2.2.2.2.2.2.2.2.2.1])
      (by rw [h5_kind, h4_k.2.2.2.2.2.2.2.1])] at hk
    omega
  have hvs6 := validSpec_coreSpec hap6 hfr6 hsp6
  obtain ⟨N₆, hN₆⟩ : ∃ N₆ : DeltaNet Var, N₆ = applySpec N₅ (annSpec 17 15 2) hvs6 := ⟨_, rfl⟩
  have hstep6 : CoreStep .I N₅ N₆ :=
    ⟨hsys5, 17, 15, 20, .repAnn, annSpec 17 15 2, hap6, hfr6, hsp6, hN₆⟩
  refine ⟨N₄, N₅, N₆, hstep4, hstep5, hstep6, {
    nodes := by rw [hN₆, annSpec2_nodes, h5_nodes]; ext v; simp; omega
    k0 := by rw [hN₆, annSpec2_kind, h5_kind, h4_k.1]
    k3 := by rw [hN₆, annSpec2_kind, h5_kind, h4_k.2.1]
    k10 := by rw [hN₆, annSpec2_kind, h5_kind, h4_k.2.2.2.1]
    k11 := by rw [hN₆, annSpec2_kind, h5_kind, h4_k.2.2.2.2.1]
    k12 := by rw [hN₆, annSpec2_kind, h5_kind, h4_k.2.2.2.2.2.1]
    k13 := by rw [hN₆, annSpec2_kind, h5_kind, h4_k.2.2.2.2.2.2.1]
    k18 := by rw [hN₆, annSpec2_kind, h5_kind, h4_k.2.2.2.2.2.2.2.2.2.2.1]
    k19 := by rw [hN₆, annSpec2_kind, h5_kind, h4_k.2.2.2.2.2.2.2.2.2.2.2]
    loops := by
      rw [hN₆, annSpec2_loops]
      simp [glueOne_snd_eval, glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172,
        h5_loops]
    m00 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152, hm5_00]
    m30 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152, hm5_30]
    m32 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152, hm5_32]
    m101 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152, hm5_101]
    m102 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152, hm5_102]
    m111 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152, hm5_111]
    m112 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152, hm5_112]
    m180 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152, hm5_180]
    m190 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152, hm5_190]
    m182 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152]
    m192 := by
      rw [hN₆, annSpec2_mate]
      simp [glueOne_fst_eval, unwireOne_eval, hm5_171, hm5_151, hm5_172, hm5_152]
  }⟩

private theorem omega_iso_0_6 {Var : Type u} {N₀ N₆ : DeltaNet Var}
    (h0 : Omega0State N₀) (h6 : Omega6State N₆) : Nonempty (NetIso N₀ N₆) := by
  have hm0_11 : N₀.mate (1, 1) = (0, 0) := by rw [← h0.m00, N₀.mate_involutive]
  have hm0_20 : N₀.mate (2, 0) = (1, 0) := by rw [← h0.m10, N₀.mate_involutive]
  have hm0_50 : N₀.mate (5, 0) = (1, 2) := by rw [← h0.m12, N₀.mate_involutive]
  have hm0_31 : N₀.mate (3, 1) = (2, 1) := by rw [← h0.m21, N₀.mate_involutive]
  have hm0_40 : N₀.mate (4, 0) = (2, 2) := by rw [← h0.m22, N₀.mate_involutive]
  have hm0_41 : N₀.mate (4, 1) = (3, 0) := by rw [← h0.m30, N₀.mate_involutive]
  have hm0_42 : N₀.mate (4, 2) = (3, 2) := by rw [← h0.m32, N₀.mate_involutive]
  have hm0_61 : N₀.mate (6, 1) = (5, 1) := by rw [← h0.m51, N₀.mate_involutive]
  have hm0_70 : N₀.mate (7, 0) = (5, 2) := by rw [← h0.m52, N₀.mate_involutive]
  have hm0_71 : N₀.mate (7, 1) = (6, 0) := by rw [← h0.m60, N₀.mate_involutive]
  have hm0_72 : N₀.mate (7, 2) = (6, 2) := by rw [← h0.m62, N₀.mate_involutive]
  have hm6_31 : N₆.mate (3, 1) = (0, 0) := by rw [← h6.m00, N₆.mate_involutive]
  have hm6_100 : N₆.mate (10, 0) = (3, 0) := by rw [← h6.m30, N₆.mate_involutive]
  have hm6_110 : N₆.mate (11, 0) = (3, 2) := by rw [← h6.m32, N₆.mate_involutive]
  have hm6_181 : N₆.mate (18, 1) = (10, 1) := by rw [← h6.m101, N₆.mate_involutive]
  have hm6_120 : N₆.mate (12, 0) = (10, 2) := by rw [← h6.m102, N₆.mate_involutive]
  have hm6_191 : N₆.mate (19, 1) = (11, 1) := by rw [← h6.m111, N₆.mate_involutive]
  have hm6_130 : N₆.mate (13, 0) = (11, 2) := by rw [← h6.m112, N₆.mate_involutive]
  have hm6_121 : N₆.mate (12, 1) = (18, 0) := by rw [← h6.m180, N₆.mate_involutive]
  have hm6_131 : N₆.mate (13, 1) = (19, 0) := by rw [← h6.m190, N₆.mate_involutive]
  have hm6_122 : N₆.mate (12, 2) = (18, 2) := by rw [← h6.m182, N₆.mate_involutive]
  have hm6_132 : N₆.mate (13, 2) = (19, 2) := by rw [← h6.m192, N₆.mate_involutive]
  let f : ℕ → ℕ := fun v ↦
    match v with
    | 0 => 0 | 1 => 3 | 2 => 10 | 3 => 18 | 4 => 12 | 5 => 11 | 6 => 19 | 7 => 13 | _ => v
  let g : ℕ → ℕ := fun v ↦
    match v with
    | 0 => 0 | 3 => 1 | 10 => 2 | 18 => 3 | 12 => 4 | 11 => 5 | 19 => 6 | 13 => 7 | _ => v
  refine ⟨{
    toFun := f
    invFun := g
    map_mem := fun v hv ↦ by
      rw [h0.nodes] at hv; rw [h6.nodes]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [f]
    inv_mem := fun v hv ↦ by
      rw [h6.nodes] at hv; rw [h0.nodes]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [g]
    left_inv := fun v hv ↦ by
      rw [h0.nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    right_inv := fun v hv ↦ by
      rw [h6.nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    map_kind := fun v hv ↦ by
      rw [h0.nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [f, h0.k0, h0.k1, h0.k2, h0.k3, h0.k4, h0.k5, h0.k6, h0.k7,
          h6.k0, h6.k3, h6.k10, h6.k11, h6.k12, h6.k13, h6.k18, h6.k19]
    map_mate := fun ⟨v, j⟩ ⟨hv, hj⟩ ↦ by
      rw [h0.nodes] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [h0.k0, AgentKind.numPorts_root] at hj
        have hj0 : j = 0 := by omega
        subst hj0; simp [f, h0.m00, h6.m00]
      · simp only [h0.k1, AgentKind.numPorts_fan] at hj; interval_cases j <;>
          simp [f, h0.m10, hm0_11, h0.m12, h6.m30, hm6_31, h6.m32]
      · simp only [h0.k2, AgentKind.numPorts_fan] at hj; interval_cases j <;>
          simp [f, hm0_20, h0.m21, h0.m22, hm6_100, h6.m101, h6.m102]
      · simp only [h0.k3, AgentKind.numPorts_fan] at hj; interval_cases j <;>
          simp [f, h0.m30, hm0_31, h0.m32, h6.m180, hm6_181, h6.m182]
      · simp only [h0.k4, AgentKind.numPorts_replicator, List.length_cons, List.length_nil] at hj
        have hj3 : j < 3 := by omega
        interval_cases j <;>
          simp [f, hm0_40, hm0_41, hm0_42, hm6_120, hm6_121, hm6_122]
      · simp only [h0.k5, AgentKind.numPorts_fan] at hj; interval_cases j <;>
          simp [f, hm0_50, h0.m51, h0.m52, hm6_110, h6.m111, h6.m112]
      · simp only [h0.k6, AgentKind.numPorts_fan] at hj; interval_cases j <;>
          simp [f, h0.m60, hm0_61, h0.m62, h6.m190, hm6_191, h6.m192]
      · simp only [h0.k7, AgentKind.numPorts_replicator, List.length_cons, List.length_nil] at hj
        have hj3 : j < 3 := by omega
        interval_cases j <;>
          simp [f, hm0_70, hm0_71, hm0_72, hm6_130, hm6_131, hm6_132]
    map_loops := by rw [h6.loops, h0.loops]
  }⟩

private theorem omega_six_step_concrete {Var : Type u} [HasFresh Var] :
    let tΩ : LambdaTerm .I Var := LambdaTerm.ofInLambda (omegaTerm_inLambda_I (Var := Var))
    ∃ N₁ N₂ N₃ N₄ N₅ N₆ : DeltaNet Var,
      CoreStep .I (translateTerm .I tΩ) N₁ ∧
      CoreStep .I N₁ N₂ ∧
      CoreStep .I N₂ N₃ ∧
      CoreStep .I N₃ N₄ ∧
      CoreStep .I N₄ N₅ ∧
      CoreStep .I N₅ N₆ ∧
      (translateTerm .I tΩ).nodes.card = 8 ∧
      N₆.nodes.card = 8 ∧
      Nonempty (NetIso (translateTerm .I tΩ) N₆) := by
  intro tΩ
  have h0 : Omega0State (translateTerm .I tΩ) := omega_state0_translate (Var := Var)
  obtain ⟨N₁, N₂, N₃, hstep1, hstep2, hstep3, h3⟩ := omega_step0_to_3 h0
  obtain ⟨N₄, N₅, N₆, hstep4, hstep5, hstep6, h6⟩ := omega_step3_to_6 h3
  exact ⟨N₁, N₂, N₃, N₄, N₅, N₆, hstep1, hstep2, hstep3, hstep4, hstep5, hstep6,
    by rw [h0.nodes]; decide, by rw [h6.nodes]; decide, omega_iso_0_6 h0 h6⟩

/-- Exact 6-step constant-space cyclic reduction of $\phi_I(\Omega)$ in core $\Delta I$-Nets
(`main.tex:361`): $\phi_I((\lambda x.\, x\, x)(\lambda y.\, y\, y))$ reduces in 6 core
$\Delta I$-interactions back to $\phi_I(\Omega)$ itself (8 initial and final nodes, zero
delimiter accumulation). -/
theorem omega_six_step_cycle_core_I {Var : Type u} [HasFresh Var] :
    let tΩ : LambdaTerm .I Var := LambdaTerm.ofInLambda (omegaTerm_inLambda_I (Var := Var))
    Relation.RelatesInSteps (CoreStepQ .I) (phiQ .I tΩ) (phiQ .I tΩ) 6 := by
  intro tΩ
  obtain ⟨N₁, N₂, N₃, N₄, N₅, N₆, h1, h2, h3, h4, h5, h6, _, _, hiso⟩ :=
    omega_six_step_concrete (Var := Var)
  have hq : toNetQ N₆ = phiQ .I tΩ := (toNetQ_eq_iff.2 hiso).symm
  refine Relation.RelatesInSteps.head _ (toNetQ N₁) _ 5 ⟨_, N₁, rfl, rfl, h1⟩ ?_
  refine Relation.RelatesInSteps.head _ (toNetQ N₂) _ 4 ⟨N₁, N₂, rfl, rfl, h2⟩ ?_
  refine Relation.RelatesInSteps.head _ (toNetQ N₃) _ 3 ⟨N₂, N₃, rfl, rfl, h3⟩ ?_
  refine Relation.RelatesInSteps.head _ (toNetQ N₄) _ 2 ⟨N₃, N₄, rfl, rfl, h4⟩ ?_
  refine Relation.RelatesInSteps.head _ (toNetQ N₅) _ 1 ⟨N₄, N₅, rfl, rfl, h5⟩ ?_
  refine Relation.RelatesInSteps.head _ (toNetQ N₆) _ 0 ⟨N₅, N₆, rfl, rfl, h6⟩ ?_
  rw [hq]
  exact Relation.RelatesInSteps.refl _

private theorem relatesInSteps_trans {α : Type*} {r : α → α → Prop} {a b c : α} {m n : ℕ}
    (h1 : Relation.RelatesInSteps r a b m) (h2 : Relation.RelatesInSteps r b c n) :
    Relation.RelatesInSteps r a c (m + n) := by
  induction h2 with
  | refl => simpa using h1
  | tail _ _ _ _ hbc ih => exact Relation.RelatesInSteps.tail _ _ _ _ ih hbc

private theorem reflTransGen_to_relatesInSteps {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : ∃ m, Relation.RelatesInSteps r a b m := by
  induction h with
  | refl => exact ⟨0, Relation.RelatesInSteps.refl _⟩
  | tail _ hs ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, Relation.RelatesInSteps.tail _ _ _ m hm hs⟩

/-- $\phi_I(\Omega)$ is not normalizable under core $\Delta I$-interactions (`main.tex:352, 361`),
proved directly from its 6-step cycle and perfect confluence (`coreStepQ_perfectConfluent`). -/
theorem omega_not_normalizable_core_I {Var : Type u} [HasFresh Var] :
    let tΩ : LambdaTerm .I Var := LambdaTerm.ofInLambda (omegaTerm_inLambda_I (Var := Var))
    ¬ Relation.Normalizable (CoreStepQ .I) (phiQ .I tΩ) := by
  intro tΩ ⟨u, hrt, hnorm⟩
  obtain ⟨m, hm⟩ := reflTransGen_to_relatesInSteps hrt
  have h6 := omega_six_step_cycle_core_I (Var := Var)
  have hm6 := relatesInSteps_trans h6 hm
  have hEq := (coreStepQ_perfectConfluent (S := .I) (Var := Var)).uniform_normalization hm hm6
    hnorm hnorm
  omega

/-- Core $\Delta I$-Nets is not strongly normalizing (witnessed by $\phi_I(\Omega)$). -/
theorem not_terminating_coreStepQ_I {Var : Type u} [HasFresh Var] :
    ¬ Relation.Terminating (CoreStepQ .I (Var := Var)) := by
  intro ht
  let tΩ : LambdaTerm .I Var := LambdaTerm.ofInLambda (omegaTerm_inLambda_I (Var := Var))
  have hnorm : Relation.Normalizable (CoreStepQ .I) (phiQ .I tΩ) := by
    classical
    refine WellFounded.induction
      (C := fun a ↦ Relation.Normalizable (CoreStepQ .I) a) ht (phiQ .I tΩ) fun a ih ↦ ?_
    by_cases hred : ∃ b, CoreStepQ .I a b
    · obtain ⟨b, hab⟩ := hred
      obtain ⟨u, hbu, hnu⟩ := ih b hab
      exact ⟨u, Relation.ReflTransGen.head hab hbu, hnu⟩
    · exact ⟨a, Relation.ReflTransGen.refl, hred⟩
  exact omega_not_normalizable_core_I hnorm

end Papers.arxiv_2505_20314

end
