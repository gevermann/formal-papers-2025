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

public import Papers.arxiv_2505_20314.Readback

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# $\Delta A$-Nets: Canonicalization Rules, Termination, and $\Delta_A^c \subsetneq \Delta_A^p$

This module formalizes the two $\Delta A$-Nets canonicalization rules from Section 4, Figure 5
(`main.tex:623-681`): **fan decay** (`fanDecaySpec`) and **free-variable erasure** (`fvarEraSpec`),
together with the full five-rule $\Delta A$-reduction relation (`DeltaAStep`, `DeltaAStepQ`),
pure canonicalization without fan annihilation (`PureCanonAStep`, `PureCanonAStepQ`), and the
optimal partial order deferring fan decay until no fan–fan active pair exists (`OptimalDeltaAStep`,
`OptimalDeltaAStepQ`, `main.tex:680`).

## Main definitions

- `fanDecaySpec`, `fvarEraSpec`: exact `LocalSpec` representations of Figure 5.
- `DeltaARuleKind`, `DeltaAStepWith`, `DeltaAStep`, `DeltaAStepQ`: the five $\Delta A$ rules.
- `PureCanonAStep`, `PureCanonAStepQ`: the four non-annihilation $\Delta A$ rules.
- `OptimalDeltaAStep`, `OptimalDeltaAStepQ`: the optimal $\Delta A$ partial order (`main.tex:680`).
- `affineMeasure`, `affineMeasureQ`: node-counting measure $2 \cdot \#\mathrm{fan} + \#\mathrm{era}$
  for $\Delta A$-Nets.

## Main results

- `validSpec_fanDecaySpec`, `validSpec_fvarEraSpec`: validity of Figure 5 specs.
- `inSystem_of_deltaAStep`, `rootNodes_of_deltaAStep`: $\Delta_A$ closure and root preservation.
- `terminating_deltaAStepQ`, `terminating_pureCanonAStepQ`, `terminating_optimalDeltaAStepQ`:
  unconditional strong normalization of all $\Delta A$-reductions.
- `exists_properCore_A_not_canonical`: strict inclusion $\Delta_A^c \subsetneq \Delta_A^p$
  (`main.tex:628-629, 863`).
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### $\Delta A$-Nets Canonicalization Rules (Figure 5, `main.tex:632-676`) -/

/-- Fan-decay canonicalization rule (`main.tex:638-655`, Figure 5 left): an eraser `e` connected to
auxiliary port `1` of a fan `f` removes `f` and `e` and attaches two fresh erasers (`base`,
`base + 1`) to the former mates of `(f, 0)` and `(f, 2)`. -/
@[expose] def fanDecaySpec {Var : Type u} (f e base : ℕ) : LocalSpec Var where
  removed := {f, e}
  unwireEdges := [((f, 1), (e, 0))]
  gluePairs := []
  addedNodes := [(base, .eraser), (base + 1, .eraser)]
  boundaryMap := [((f, 0), (base, 0)), ((f, 2), (base + 1, 0))]
  internalWires := []

/-- Free-variable erasure canonicalization rule (`main.tex:659-670`, Figure 5 right): an eraser `e`
connected to a free variable `fv` removes both nodes and the wire between them. -/
@[expose] def fvarEraSpec {Var : Type u} (fv e : ℕ) : LocalSpec Var where
  removed := {fv, e}
  unwireEdges := [((fv, 0), (e, 0))]
  gluePairs := []
  addedNodes := []
  boundaryMap := []
  internalWires := []

/-- Validity of `fanDecaySpec` whenever fan `f` has port `1` wired to eraser `e` port `0` and
`base, base + 1` are fresh. -/
theorem validSpec_fanDecaySpec {Var : Type u} {N : DeltaNet Var} {f e base : ℕ}
    (hf : f ∈ N.nodes) (he : e ∈ N.nodes) (hne : f ≠ e)
    (hkf : N.kind f = .fan) (hke : N.kind e = .eraser)
    (hm : N.mate (f, 1) = (e, 0))
    (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes) :
    ValidSpec N (fanDecaySpec f e base) := by
  have hbf : base ≠ f := fun h ↦ hb0 (h ▸ hf)
  have hbe : base ≠ e := fun h ↦ hb0 (h ▸ he)
  have hb1f : base + 1 ≠ f := fun h ↦ hb1 (h ▸ hf)
  have hb1e : base + 1 ≠ e := fun h ↦ hb1 (h ▸ he)
  refine {
    removed_sub := by
      intro x hx
      simp only [fanDecaySpec, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    added_fresh := by
      intro p hp
      simp only [fanDecaySpec, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption
    added_nodup := by
      simp [fanDecaySpec]
    unwire_single := ⟨(f, 1), (e, 0), rfl, by simp [fanDecaySpec], by simp [fanDecaySpec],
      ⟨hf, by simp [hkf]⟩, hm⟩
    glue_nodup := List.nodup_nil
    bmap_nodup := by
      simp [fanDecaySpec, hbf, hbf.symm, hb1f.symm]
    int_nodup := List.nodup_nil
    glue_disj_bmap := by intro _ h; cases h
    glue_live := by intro _ h; cases h
    bmap_sides := by
      intro p hp
      simp only [fanDecaySpec, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨by simp [fanDecaySpec], ⟨hf, by simp [hkf]⟩, ?_, .eraser,
          by simp [fanDecaySpec], by simp⟩
        intro q hq
        simp only [fanDecaySpec, List.mem_singleton] at hq; subst hq
        exact ⟨by simp, by simp [hne]⟩
      · refine ⟨by simp [fanDecaySpec], ⟨hf, by simp [hkf]⟩, ?_, .eraser,
          by simp [fanDecaySpec], by simp⟩
        intro q hq
        simp only [fanDecaySpec, List.mem_singleton] at hq; subst hq
        exact ⟨by simp, by simp [hne]⟩
    int_sides := by intro _ h; cases h
    removed_covered := by
      intro p hpr hpL
      simp only [fanDecaySpec, Finset.mem_insert, Finset.mem_singleton] at hpr
      rcases hpr with hpf | hpe
      · have hp3 : p.2 < 3 := by
          have := hpL.2; rw [hpf, hkf] at this; exact this
        have hc : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2 := by omega
        rcases hc with h0 | h1 | h2
        · exact Or.inr (Or.inr (by
            have : p = (f, 0) := Prod.ext hpf h0
            rw [this]; simp [fanDecaySpec]))
        · exact Or.inl (by
            have : p = (f, 1) := Prod.ext hpf h1
            rw [this]; simp [fanDecaySpec])
        · exact Or.inr (Or.inr (by
            have : p = (f, 2) := Prod.ext hpf h2
            rw [this]; simp [fanDecaySpec]))
      · have hp1 : p.2 < 1 := by
          have := hpL.2; rw [hpe, hke] at this; exact this
        have h0 : p.2 = 0 := by omega
        exact Or.inl (by
          have : p = (e, 0) := Prod.ext hpe h0
          rw [this]; simp [fanDecaySpec])
    added_covered := by
      intro v k j hmem hj
      simp only [fanDecaySpec, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [AgentKind.numPorts_eraser] at hj
        have h0 : j = 0 := by omega
        subst h0; exact Or.inl (by simp [fanDecaySpec])
      · simp only [AgentKind.numPorts_eraser] at hj
        have h0 : j = 0 := by omega
        subst h0; exact Or.inl (by simp [fanDecaySpec])
  }

/-- Validity of `fvarEraSpec` whenever free variable `fv` has port `0` wired to eraser `e` port `0`.
-/
theorem validSpec_fvarEraSpec {Var : Type u} {N : DeltaNet Var} {fv e : ℕ} {x : Var}
    (hfv : fv ∈ N.nodes) (he : e ∈ N.nodes) (hne : fv ≠ e)
    (hkfv : N.kind fv = .fvar x) (hke : N.kind e = .eraser)
    (hm : N.mate (fv, 0) = (e, 0)) :
    ValidSpec N (fvarEraSpec fv e) := by
  refine {
    removed_sub := by
      intro w hw
      simp only [fvarEraSpec, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    added_fresh := by intro _ h; cases h
    added_nodup := List.nodup_nil
    unwire_single := ⟨(fv, 0), (e, 0), rfl, by simp [fvarEraSpec], by simp [fvarEraSpec],
      ⟨hfv, by simp [hkfv]⟩, hm⟩
    glue_nodup := List.nodup_nil
    bmap_nodup := List.nodup_nil
    int_nodup := List.nodup_nil
    glue_disj_bmap := by intro _ h; cases h
    glue_live := by intro _ h; cases h
    bmap_sides := by intro _ h; cases h
    int_sides := by intro _ h; cases h
    removed_covered := by
      intro p hpr hpL
      simp only [fvarEraSpec, Finset.mem_insert, Finset.mem_singleton] at hpr
      rcases hpr with hp1 | hp2
      · have h0 : p.2 = 0 := by
          have := hpL.2; rw [hp1, hkfv] at this; simp at this; omega
        exact Or.inl (by
          have : p = (fv, 0) := Prod.ext hp1 h0
          rw [this]; simp [fvarEraSpec])
      · have h0 : p.2 = 0 := by
          have := hpL.2; rw [hp2, hke] at this; simp at this; omega
        exact Or.inl (by
          have : p = (e, 0) := Prod.ext hp2 h0
          rw [this]; simp [fvarEraSpec])
    added_covered := by intro _ _ _ h; simp [fvarEraSpec] at h
  }

/-! ### The Five $\Delta A$-Nets Reduction Rules -/

/-- The five interaction and canonicalization rules of $\Delta A$-Nets (`main.tex:623-681`). -/
inductive DeltaARuleKind : Type
  /-- Core fan–fan annihilation. -/
  | fanAnn
  /-- Core fan–eraser erasure. -/
  | fanEra
  /-- Core eraser–eraser annihilation. -/
  | eraAnn
  /-- Canonicalization fan decay (Figure 5 left). -/
  | fanDecay
  /-- Canonicalization free-variable erasure (Figure 5 right). -/
  | fvarEra
  deriving DecidableEq, Repr

/-- Single labeled $\Delta A$-Nets step (either a core $\Delta A$-interaction or a Figure 5
canonicalization step) on concrete nets. -/
@[expose] def DeltaAStepWith {Var : Type u} (rk : DeltaARuleKind) (N N' : DeltaNet Var) : Prop :=
  InSystem .A N ∧
  match rk with
  | .fanAnn =>
    ∃ (a b : ℕ) (hap : IsActivePair N a b) (_ : N.kind a = .fan) (_ : N.kind b = .fan),
      N' = applySpec N (annSpec a b 2)
        (validSpec_annSpec hap (by simp [*]) (by simp [*]))
  | .fanEra =>
    ∃ (f e base : ℕ) (hap : IsActivePair N f e) (_ : N.kind f = .fan) (_ : N.kind e = .eraser)
      (hfresh : ∀ k < 2, base + k ∉ N.nodes),
      N' = applySpec N (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan))
        (validSpec_bipartiteCommSpec hap (by simpa using hfresh)
          (by simp [*]) (by simp [*])
          (fun _ _ ↦ rfl) (fun _ h ↦ by omega))
  | .eraAnn =>
    ∃ (a b : ℕ) (hap : IsActivePair N a b) (_ : N.kind a = .eraser) (_ : N.kind b = .eraser),
      N' = applySpec N (annSpec a b 0)
        (validSpec_annSpec hap (by simp [*]) (by simp [*]))
  | .fanDecay =>
    ∃ (f e base : ℕ) (hf : f ∈ N.nodes) (he : e ∈ N.nodes) (hne : f ≠ e)
      (hkf : N.kind f = .fan) (hke : N.kind e = .eraser) (hm : N.mate (f, 1) = (e, 0))
      (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes),
      N' = applySpec N (fanDecaySpec f e base)
        (validSpec_fanDecaySpec hf he hne hkf hke hm hb0 hb1)
  | .fvarEra =>
    ∃ (fv e : ℕ) (x : Var) (hfv : fv ∈ N.nodes) (he : e ∈ N.nodes) (hne : fv ≠ e)
      (hkfv : N.kind fv = .fvar x) (hke : N.kind e = .eraser) (hm : N.mate (fv, 0) = (e, 0)),
      N' = applySpec N (fvarEraSpec fv e)
        (validSpec_fvarEraSpec hfv he hne hkfv hke hm)

/-- Any single $\Delta A$-Nets step (core interaction or canonicalization) on concrete nets. -/
@[expose] def DeltaAStep {Var : Type u} (N N' : DeltaNet Var) : Prop :=
  ∃ rk, DeltaAStepWith rk N N'

/-- Pure canonicalization step in $\Delta A$-Nets: all $\Delta A$ rules except fan annihilation. -/
@[expose] def PureCanonAStep {Var : Type u} (N N' : DeltaNet Var) : Prop :=
  ∃ rk, rk ≠ .fanAnn ∧ DeltaAStepWith rk N N'

/-- Predicate stating that a concrete net contains a fan–fan active pair. -/
@[expose] def HasFanAnnPair {Var : Type u} (N : DeltaNet Var) : Prop :=
  ∃ a b, IsActivePair N a b ∧ N.kind a = .fan ∧ N.kind b = .fan

/-- Optimal partial-order $\Delta A$-step (`main.tex:680`): fan decay is applied only when no
fan–fan active pair exists in the net. -/
@[expose] def OptimalDeltaAStep {Var : Type u} (N N' : DeltaNet Var) : Prop :=
  ∃ rk, (rk = .fanDecay → ¬ HasFanAnnPair N) ∧ DeltaAStepWith rk N N'

/-- Single $\Delta A$-Nets step on isomorphism classes `DeltaNetQ`. -/
@[expose] def DeltaAStepQ {Var : Type u} (q₁ q₂ : DeltaNetQ Var) : Prop :=
  ∃ N₁ N₂, q₁ = toNetQ N₁ ∧ q₂ = toNetQ N₂ ∧ DeltaAStep N₁ N₂

/-- Single pure canonicalization step (without fan annihilation) on `DeltaNetQ`. -/
@[expose] def PureCanonAStepQ {Var : Type u} (q₁ q₂ : DeltaNetQ Var) : Prop :=
  ∃ N₁ N₂, q₁ = toNetQ N₁ ∧ q₂ = toNetQ N₂ ∧ PureCanonAStep N₁ N₂

/-- Single optimal partial-order $\Delta A$-step on `DeltaNetQ` (`main.tex:680`). -/
@[expose] def OptimalDeltaAStepQ {Var : Type u} (q₁ q₂ : DeltaNetQ Var) : Prop :=
  ∃ N₁ N₂, q₁ = toNetQ N₁ ∧ q₂ = toNetQ N₂ ∧ OptimalDeltaAStep N₁ N₂

/-- Proper $\Delta A$-nets reachable from canonical $\Delta A$-nets under all $\Delta A$ rules. -/
@[expose] def ProperDeltaANet {Var : Type u} [HasFresh Var] (q : DeltaNetQ Var) : Prop :=
  ∃ q₀, CanonicalNet .A q₀ ∧ Relation.ReflTransGen DeltaAStepQ q₀ q

/-! ### Closure, Inclusion, and Root Preservation Lemmas -/

/-- `HasFanAnnPair` is invariant under net isomorphism. -/
theorem hasFanAnnPair_of_netIso {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂)
    (h : HasFanAnnPair N₁) : HasFanAnnPair N₂ := by
  obtain ⟨a, b, ⟨ha, hb, hne, haA, hbA, hm⟩, hka, hkb⟩ := h
  refine ⟨e.toFun a, e.toFun b, ⟨e.map_mem a ha, e.map_mem b hb,
    fun h' ↦ hne (by rw [← e.left_inv a ha, h', e.left_inv b hb]),
    by rw [e.map_kind a ha]; exact haA, by rw [e.map_kind b hb]; exact hbA, ?_⟩,
    by rw [e.map_kind a ha, hka], by rw [e.map_kind b hb, hkb]⟩
  have hL : N₁.livePort (a, 0) := ⟨ha, by simp [hka]⟩
  simpa [hm] using e.map_mate (a, 0) hL

/-- $\Delta_A$ is closed under every labeled $\Delta A$-step (`main.tex:857`). -/
theorem inSystem_of_deltaAStepWith {Var : Type u} {rk : DeltaARuleKind} {N N' : DeltaNet Var}
    (h : DeltaAStepWith rk N N') : InSystem .A N' := by
  obtain ⟨hsys, hbody⟩ := h
  cases rk with
  | fanAnn =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hbody
    exact inSystem_applySpec _ hsys (by intro _ hm; simp at hm)
  | fanEra =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hbody
    refine inSystem_applySpec _ hsys ?_
    intro p hp
    simp only [bipartiteCommSpec_addedNodes, List.range_succ, List.range_zero, List.map_cons,
      List.map_nil, List.nil_append, List.cons_append, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [inSystemKind_eraser_iff]
  | eraAnn =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hbody
    exact inSystem_applySpec _ hsys (by intro _ hm; simp at hm)
  | fanDecay =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hbody
    refine inSystem_applySpec _ hsys ?_
    intro p hp
    simp only [fanDecaySpec, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [inSystemKind_eraser_iff]
  | fvarEra =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hbody
    exact inSystem_applySpec _ hsys (by intro _ hm; simp [fvarEraSpec] at hm)

/-- $\Delta_A$ is closed under every $\Delta A$-step. -/
theorem inSystem_of_deltaAStep {Var : Type u} {N N' : DeltaNet Var} (h : DeltaAStep N N') :
    InSystem .A N' := by
  obtain ⟨_, hw⟩ := h
  exact inSystem_of_deltaAStepWith hw

/-- $\Delta_A$ on isomorphism classes is closed under `DeltaAStepQ`. -/
theorem inSystemQ_of_deltaAStepQ {Var : Type u} {q₁ q₂ : DeltaNetQ Var} (h : DeltaAStepQ q₁ q₂) :
    InSystemQ .A q₂ := by
  obtain ⟨_, _, _, rfl, hs⟩ := h
  exact inSystem_of_deltaAStep hs

/-- Every $\Delta A$-step preserves the set of root nodes verbatim. -/
theorem rootNodes_of_deltaAStepWith {Var : Type u} {rk : DeltaARuleKind} {N N' : DeltaNet Var}
    (h : DeltaAStepWith rk N N') : N'.rootNodes = N.rootNodes := by
  obtain ⟨_, hbody⟩ := h
  cases rk with
  | fanAnn =>
    obtain ⟨a, b, _, hka, hkb, rfl⟩ := hbody
    refine rootNodes_applySpec _ ?_ (by intro _ hm; simp at hm)
    intro v hv
    simp only [annSpec_removed, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [hka, hkb]
  | fanEra =>
    obtain ⟨f, e, base, _, hkf, hke, _, rfl⟩ := hbody
    refine rootNodes_applySpec _ ?_ ?_
    · intro v hv
      simp only [bipartiteCommSpec_removed, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [hkf, hke]
    · intro p hp
      simp only [bipartiteCommSpec_addedNodes, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.nil_append, List.cons_append, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
  | eraAnn =>
    obtain ⟨a, b, _, hka, hkb, rfl⟩ := hbody
    refine rootNodes_applySpec _ ?_ (by intro _ hm; simp at hm)
    intro v hv
    simp only [annSpec_removed, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [hka, hkb]
  | fanDecay =>
    obtain ⟨f, e, base, _, _, _, hkf, hke, _, _, _, rfl⟩ := hbody
    refine rootNodes_applySpec _ ?_ ?_
    · intro v hv
      simp only [fanDecaySpec, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [hkf, hke]
    · intro p hp
      simp only [fanDecaySpec, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
  | fvarEra =>
    obtain ⟨fv, e, x, _, _, _, hkfv, hke, _, rfl⟩ := hbody
    refine rootNodes_applySpec _ ?_ (by intro _ hm; simp [fvarEraSpec] at hm)
    intro v hv
    simp only [fvarEraSpec, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [hkfv, hke]

/-- Every core $\Delta A$-interaction is a `DeltaAStep`. -/
theorem coreStep_A_imp_deltaAStep {Var : Type u} {N N' : DeltaNet Var}
    (h : CoreStep .A N N') : DeltaAStep N N' := by
  obtain ⟨hsys, a, b, base, rk, sp, hap, hfresh, hspec, rfl⟩ := h
  have hka_sys := hsys a hap.1
  have hkb_sys := hsys b hap.2.1
  rcases coreSpec_eq_some_cases hspec with
    ⟨hka, hkb, rfl, rfl⟩ | ⟨hka, hkb, rfl, rfl⟩ | ⟨hka, hkb, rfl, rfl⟩ |
    ⟨l, d, hka, _, _, _⟩ | ⟨l, d, _, hkb, _, _⟩ |
    ⟨l, d, hka, _, _, _⟩ | ⟨l₁, d₁, _, _, hka, _, _, _, _, _⟩
  · exact ⟨.fanAnn, hsys, a, b, hap, hka, hkb, rfl⟩
  · exact ⟨.eraAnn, hsys, a, b, hap, hka, hkb, rfl⟩
  · have hf2 : ∀ k < 2, base + k ∉ N.nodes := fun k hk ↦
      hfresh k (by rw [coreSpecFreshCount_fan_era hka hkb]; exact hk)
    exact ⟨.fanEra, hsys, a, b, base, hap, hka, hkb, hf2, rfl⟩
  · rw [hka, inSystemKind_replicator_iff] at hka_sys; cases hka_sys <;> contradiction
  · rw [hkb, inSystemKind_replicator_iff] at hkb_sys; cases hkb_sys <;> contradiction
  · rw [hka, inSystemKind_replicator_iff] at hka_sys; cases hka_sys <;> contradiction
  · rw [hka, inSystemKind_replicator_iff] at hka_sys; cases hka_sys <;> contradiction

/-- Every core $\Delta A$-interaction on `DeltaNetQ` is a `DeltaAStepQ`. -/
theorem coreStepQ_A_imp_deltaAStepQ {Var : Type u} {q₁ q₂ : DeltaNetQ Var}
    (h : CoreStepQ .A q₁ q₂) : DeltaAStepQ q₁ q₂ := by
  obtain ⟨N₁, N₂, h1, h2, hs⟩ := h
  exact ⟨N₁, N₂, h1, h2, coreStep_A_imp_deltaAStep hs⟩

/-- Every `PureCanonAStepQ` is a `DeltaAStepQ`. -/
theorem pureCanonAStepQ_imp_deltaAStepQ {Var : Type u} {q₁ q₂ : DeltaNetQ Var}
    (h : PureCanonAStepQ q₁ q₂) : DeltaAStepQ q₁ q₂ := by
  obtain ⟨N₁, N₂, h1, h2, rk, _, hw⟩ := h
  exact ⟨N₁, N₂, h1, h2, rk, hw⟩

/-- Every `OptimalDeltaAStepQ` is a `DeltaAStepQ`. -/
theorem optimalDeltaAStepQ_imp_deltaAStepQ {Var : Type u} {q₁ q₂ : DeltaNetQ Var}
    (h : OptimalDeltaAStepQ q₁ q₂) : DeltaAStepQ q₁ q₂ := by
  obtain ⟨N₁, N₂, h1, h2, rk, _, hw⟩ := h
  exact ⟨N₁, N₂, h1, h2, rk, hw⟩

/-- Every `ProperCoreNet .A` net is a `ProperDeltaANet`. -/
theorem properCore_A_imp_properDeltaA {Var : Type u} [HasFresh Var] {q : DeltaNetQ Var}
    (h : ProperCoreNet .A q) : ProperDeltaANet q := by
  obtain ⟨q₀, hc, hsteps⟩ := h
  refine ⟨q₀, hc, ?_⟩
  induction hsteps with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (coreStepQ_A_imp_deltaAStepQ hs)

/-- `OptimalDeltaAStepQ` has the exact same normal forms as `DeltaAStepQ` (`main.tex:680`). -/
theorem normal_optimalDeltaAStepQ_iff {Var : Type u} {q : DeltaNetQ Var} :
    Relation.Normal OptimalDeltaAStepQ q ↔ Relation.Normal DeltaAStepQ q := by
  constructor
  · rintro hopt ⟨q', N₁, N₂, hq1, hq2, rk, hw⟩
    by_cases hfan : HasFanAnnPair N₁
    · obtain ⟨a, b, hap, hka, hkb⟩ := hfan
      let N₃ := applySpec N₁ (annSpec a b 2)
        (validSpec_annSpec hap (by simp [hka]) (by simp [hkb]))
      exact hopt ⟨toNetQ N₃, N₁, N₃, hq1, rfl, .fanAnn, (by intro h; cases h),
        hw.1, a, b, hap, hka, hkb, rfl⟩
    · exact hopt ⟨q', N₁, N₂, hq1, hq2, rk, fun _ ↦ hfan, hw⟩
  · rintro hda ⟨q', hopt⟩
    exact hda ⟨q', optimalDeltaAStepQ_imp_deltaAStepQ hopt⟩

/-! ### Unconditional Strong Normalization of $\Delta A$-Nets -/

/-- Decidable predicate recognizing fan agents without requiring `DecidableEq Var`. -/
@[expose] def AgentKind.isFan {Var : Type u} : AgentKind Var → Bool
  | .fan => true
  | _ => false

/-- Decidable predicate recognizing eraser agents without requiring `DecidableEq Var`. -/
@[expose] def AgentKind.isEraser {Var : Type u} : AgentKind Var → Bool
  | .eraser => true
  | _ => false

/-- Count of nodes in `N` satisfying kind predicate `p`. -/
@[expose] def countKind {Var : Type u} (p : AgentKind Var → Bool) (N : DeltaNet Var) : ℕ :=
  (N.nodes.filter fun v ↦ p (N.kind v) = true).card

/-- Strict termination measure $2 \cdot \#\mathrm{fan} + \#\mathrm{era}$ for $\Delta A$-Nets. -/
@[expose] def affineMeasure {Var : Type u} (N : DeltaNet Var) : ℕ :=
  2 * countKind AgentKind.isFan N + countKind AgentKind.isEraser N

private theorem countKind_of_netIso {Var : Type u} (p : AgentKind Var → Bool)
    {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂) : countKind p N₁ = countKind p N₂ := by
  classical
  unfold countKind
  refine Finset.card_bij (fun v _ ↦ e.toFun v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨e.map_mem v hv.1, by rw [e.map_kind v hv.1]; exact hv.2⟩
  · intro v₁ hv₁ v₂ hv₂ h
    rw [← e.left_inv v₁ (Finset.mem_filter.1 hv₁).1, h, e.left_inv v₂ (Finset.mem_filter.1 hv₂).1]
  · intro w hw
    simp only [Finset.mem_filter] at hw
    refine ⟨e.invFun w, Finset.mem_filter.2 ⟨e.inv_mem w hw.1, ?_⟩, e.right_inv w hw.1⟩
    have hk := e.map_kind (e.invFun w) (e.inv_mem w hw.1)
    rw [e.right_inv w hw.1] at hk
    rw [← hk]; exact hw.2

/-- `affineMeasure` is invariant under net isomorphism. -/
theorem affineMeasure_of_netIso {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂) :
    affineMeasure N₁ = affineMeasure N₂ := by
  simp only [affineMeasure, countKind_of_netIso AgentKind.isFan e,
    countKind_of_netIso AgentKind.isEraser e]

/-- Quotient-level $\Delta A$ termination measure on `DeltaNetQ`. -/
@[expose] def affineMeasureQ {Var : Type u} : DeltaNetQ Var → ℕ :=
  Quotient.lift affineMeasure fun _ _ ⟨e⟩ ↦ affineMeasure_of_netIso e

@[simp] theorem affineMeasureQ_toNetQ {Var : Type u} (N : DeltaNet Var) :
    affineMeasureQ (toNetQ N) = affineMeasure N := rfl

private theorem countKind_applySpec {Var : Type u} (p : AgentKind Var → Bool)
    {N : DeltaNet Var} {sp : LocalSpec Var} (hv : ValidSpec N sp) :
    countKind p (applySpec N sp hv) +
      (sp.removed.filter fun v ↦ p (N.kind v) = true).card =
    countKind p N + (sp.addedNodes.filter fun q ↦ p q.2).length := by
  classical
  let N' := applySpec N sp hv
  have hdisj : Disjoint (N.nodes \ sp.removed) (sp.addedNodes.map Prod.fst).toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [List.mem_toFinset, List.mem_map] at hv2
    obtain ⟨⟨w, k⟩, hwk, rfl⟩ := hv2
    exact hv.added_fresh (w, k) hwk (Finset.mem_sdiff.1 hv1).1
  have hnodes : N'.nodes = (N.nodes \ sp.removed) ∪ (sp.addedNodes.map Prod.fst).toFinset := rfl
  have hfilt_union :
      (N'.nodes.filter fun v ↦ p (N'.kind v) = true) =
      ((N.nodes \ sp.removed).filter fun v ↦ p (N.kind v) = true) ∪
      ((sp.addedNodes.map Prod.fst).toFinset.filter fun v ↦ p (N'.kind v) = true) := by
    rw [hnodes, Finset.filter_union]
    congr 1
    refine Finset.filter_congr fun v hvS ↦ ?_
    have hvN : v ∈ N.nodes := (Finset.mem_sdiff.1 hvS).1
    have hnot : v ∉ sp.addedNodes.map Prod.fst := by
      intro hm; obtain ⟨⟨w, k⟩, hwk, rfl⟩ := List.mem_map.1 hm
      exact hv.added_fresh (w, k) hwk hvN
    change (p (match sp.addedNodes.find? (fun q ↦ q.1 = v) with
      | some (_, k) => k | none => N.kind v) = true) ↔ p (N.kind v) = true
    rw [find?_eq_none_of_not_mem hnot]
  have hdisj_f : Disjoint ((N.nodes \ sp.removed).filter fun v ↦ p (N.kind v) = true)
      ((sp.addedNodes.map Prod.fst).toFinset.filter fun v ↦ p (N'.kind v) = true) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj)
  have hcard_old :
      ((N.nodes \ sp.removed).filter fun v ↦ p (N.kind v) = true).card +
      (sp.removed.filter fun v ↦ p (N.kind v) = true).card = countKind p N := by
    have hsub : (sp.removed.filter fun v ↦ p (N.kind v) = true) ⊆
        (N.nodes.filter fun v ↦ p (N.kind v) = true) := fun v hv' ↦ by
      simp only [Finset.mem_filter] at hv' ⊢
      exact ⟨hv.removed_sub hv'.1, hv'.2⟩
    have hsdiff : ((N.nodes \ sp.removed).filter fun v ↦ p (N.kind v) = true) =
        (N.nodes.filter fun v ↦ p (N.kind v) = true) \
        (sp.removed.filter fun v ↦ p (N.kind v) = true) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, fun h ↦ h2 h.1⟩,
        fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, fun hr ↦ h2 ⟨hr, h3⟩⟩, h3⟩⟩
    rw [hsdiff, Finset.card_sdiff_add_card_eq_card hsub]; rfl
  have hcard_new :
      ((sp.addedNodes.map Prod.fst).toFinset.filter fun v ↦ p (N'.kind v) = true).card =
      (sp.addedNodes.filter fun q ↦ p q.2).length := by
    have hnd_f : ((sp.addedNodes.filter fun q ↦ p q.2).map Prod.fst).Nodup :=
      hv.added_nodup.sublist (List.Sublist.map Prod.fst (List.filter_sublist))
    have hset : ((sp.addedNodes.map Prod.fst).toFinset.filter fun v ↦ p (N'.kind v) = true) =
        ((sp.addedNodes.filter fun q ↦ p q.2).map Prod.fst).toFinset := by
      ext v
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨⟨⟨w, k⟩, hwk, rfl⟩, hpv⟩
        have hkv : N'.kind w = k := by
          change (match sp.addedNodes.find? (fun q ↦ q.1 = w) with
            | some (_, k') => k' | none => N.kind w) = k
          rw [find?_eq_some_of_mem_nodup hv.added_nodup hwk]
        rw [hkv] at hpv
        exact ⟨(w, k), ⟨hwk, hpv⟩, rfl⟩
      · rintro ⟨⟨w, k⟩, ⟨hwk, hpk⟩, rfl⟩
        have hkv : N'.kind w = k := by
          change (match sp.addedNodes.find? (fun q ↦ q.1 = w) with
            | some (_, k') => k' | none => N.kind w) = k
          rw [find?_eq_some_of_mem_nodup hv.added_nodup hwk]
        exact ⟨⟨(w, k), hwk, rfl⟩, by rw [hkv]; exact hpk⟩
    rw [hset, List.toFinset_card_of_nodup hnd_f, List.length_map]
  change (N'.nodes.filter fun v ↦ p (N'.kind v) = true).card + _ = _
  rw [hfilt_union, Finset.card_union_of_disjoint hdisj_f, hcard_new]
  omega

/-- Every $\Delta A$-step strictly decreases `affineMeasure`. -/
theorem affineMeasure_lt_of_deltaAStepWith {Var : Type u} {rk : DeltaARuleKind}
    {N N' : DeltaNet Var} (h : DeltaAStepWith rk N N') :
    affineMeasure N' < affineMeasure N := by
  obtain ⟨_, hbody⟩ := h
  unfold affineMeasure
  cases rk with
  | fanAnn =>
    obtain ⟨a, b, hap, hka, hkb, rfl⟩ := hbody
    have hne := hap.2.2.1
    have hvs : ValidSpec N (annSpec a b 2) :=
      validSpec_annSpec (n := 2) hap (by simp [hka]) (by simp [hkb])
    have hf := countKind_applySpec AgentKind.isFan hvs
    have he := countKind_applySpec AgentKind.isEraser hvs
    have hrem : (annSpec (Var := Var) a b 2).removed = {a, b} := rfl
    have hadd : (annSpec (Var := Var) a b 2).addedNodes = [] := rfl
    have hrf : (({a, b} : Finset ℕ).filter fun v ↦ (N.kind v).isFan = true).card = 2 := by
      have : ({a, b} : Finset ℕ).filter (fun v ↦ (N.kind v).isFan = true) = {a, b} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> simp [hka, hkb, AgentKind.isFan]
      rw [this, Finset.card_pair hne]
    have hre : (({a, b} : Finset ℕ).filter fun v ↦ (N.kind v).isEraser = true).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [hka, hkb, AgentKind.isEraser]
    rw [hrem, hadd, hrf] at hf; rw [hrem, hadd, hre] at he
    simp only [List.filter_nil, List.length_nil] at hf he; omega
  | fanEra =>
    obtain ⟨f, e, base, hap, hkf, hke, hfresh, rfl⟩ := hbody
    have hvs : ValidSpec N
        (bipartiteCommSpec f e base 2 0 (fun _ ↦ .eraser) (fun _ ↦ .fan)) :=
      validSpec_bipartiteCommSpec (n₁ := 2) (n₂ := 0) hap (by simpa using hfresh)
        (by simp [hkf]) (by simp [hke])
        (fun _ _ ↦ rfl) (fun _ h ↦ by omega)
    have hf := countKind_applySpec AgentKind.isFan hvs
    have he := countKind_applySpec AgentKind.isEraser hvs
    have hrem : (bipartiteCommSpec (Var := Var) f e base 2 0
        (fun _ ↦ .eraser) (fun _ ↦ .fan)).removed = {f, e} := rfl
    have hadd : (bipartiteCommSpec (Var := Var) f e base 2 0
        (fun _ ↦ .eraser) (fun _ ↦ .fan)).addedNodes =
        [(base, .eraser), (base + 1, .eraser)] := by
      simp [List.range_succ]
    have hrf : (({f, e} : Finset ℕ).filter fun v ↦ (N.kind v).isFan = true).card = 1 := by
      have : ({f, e} : Finset ℕ).filter (fun v ↦ (N.kind v).isFan = true) = {f} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩
          · rfl
          · simp [hke, AgentKind.isFan] at hv
        · rintro rfl; exact ⟨Or.inl rfl, by simp [hkf, AgentKind.isFan]⟩
      rw [this, Finset.card_singleton]
    have hre : (({f, e} : Finset ℕ).filter fun v ↦ (N.kind v).isEraser = true).card = 1 := by
      have : ({f, e} : Finset ℕ).filter (fun v ↦ (N.kind v).isEraser = true) = {e} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩
          · simp [hkf, AgentKind.isEraser] at hv
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by simp [hke, AgentKind.isEraser]⟩
      rw [this, Finset.card_singleton]
    rw [hrem, hadd, hrf] at hf; rw [hrem, hadd, hre] at he
    simp only [List.filter_cons, List.filter_nil, AgentKind.isFan, AgentKind.isEraser,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hf he; omega
  | eraAnn =>
    obtain ⟨a, b, hap, hka, hkb, rfl⟩ := hbody
    have hne := hap.2.2.1
    have hvs : ValidSpec N (annSpec a b 0) :=
      validSpec_annSpec (n := 0) hap (by simp [hka]) (by simp [hkb])
    have hf := countKind_applySpec AgentKind.isFan hvs
    have he := countKind_applySpec AgentKind.isEraser hvs
    have hrem : (annSpec (Var := Var) a b 0).removed = {a, b} := rfl
    have hadd : (annSpec (Var := Var) a b 0).addedNodes = [] := rfl
    have hrf : (({a, b} : Finset ℕ).filter fun v ↦ (N.kind v).isFan = true).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [hka, hkb, AgentKind.isFan]
    have hre : (({a, b} : Finset ℕ).filter fun v ↦ (N.kind v).isEraser = true).card = 2 := by
      have : ({a, b} : Finset ℕ).filter (fun v ↦ (N.kind v).isEraser = true) = {a, b} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> simp [hka, hkb, AgentKind.isEraser]
      rw [this, Finset.card_pair hne]
    rw [hrem, hadd, hrf] at hf; rw [hrem, hadd, hre] at he
    simp only [List.filter_nil, List.length_nil] at hf he; omega
  | fanDecay =>
    obtain ⟨f, e, base, hfN, heN, hne, hkf, hke, hm, hb0, hb1, rfl⟩ := hbody
    have hvs := validSpec_fanDecaySpec hfN heN hne hkf hke hm hb0 hb1
    have hf := countKind_applySpec AgentKind.isFan hvs
    have he := countKind_applySpec AgentKind.isEraser hvs
    have hrem : (fanDecaySpec (Var := Var) f e base).removed = {f, e} := rfl
    have hadd : (fanDecaySpec (Var := Var) f e base).addedNodes =
        [(base, .eraser), (base + 1, .eraser)] := rfl
    have hrf : (({f, e} : Finset ℕ).filter fun v ↦ (N.kind v).isFan = true).card = 1 := by
      have : ({f, e} : Finset ℕ).filter (fun v ↦ (N.kind v).isFan = true) = {f} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩
          · rfl
          · simp [hke, AgentKind.isFan] at hv
        · rintro rfl; exact ⟨Or.inl rfl, by simp [hkf, AgentKind.isFan]⟩
      rw [this, Finset.card_singleton]
    have hre : (({f, e} : Finset ℕ).filter fun v ↦ (N.kind v).isEraser = true).card = 1 := by
      have : ({f, e} : Finset ℕ).filter (fun v ↦ (N.kind v).isEraser = true) = {e} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩
          · simp [hkf, AgentKind.isEraser] at hv
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by simp [hke, AgentKind.isEraser]⟩
      rw [this, Finset.card_singleton]
    rw [hrem, hadd, hrf] at hf; rw [hrem, hadd, hre] at he
    simp only [List.filter_cons, List.filter_nil, AgentKind.isFan, AgentKind.isEraser,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hf he; omega
  | fvarEra =>
    obtain ⟨fv, e, x, hfvN, heN, hne, hkfv, hke, hm, rfl⟩ := hbody
    have hvs := validSpec_fvarEraSpec hfvN heN hne hkfv hke hm
    have hf := countKind_applySpec AgentKind.isFan hvs
    have he := countKind_applySpec AgentKind.isEraser hvs
    have hrem : (fvarEraSpec (Var := Var) fv e).removed = {fv, e} := rfl
    have hadd : (fvarEraSpec (Var := Var) fv e).addedNodes = [] := rfl
    have hrf : (({fv, e} : Finset ℕ).filter fun v ↦ (N.kind v).isFan = true).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [hkfv, hke, AgentKind.isFan]
    have hre : (({fv, e} : Finset ℕ).filter fun v ↦ (N.kind v).isEraser = true).card = 1 := by
      have : ({fv, e} : Finset ℕ).filter (fun v ↦ (N.kind v).isEraser = true) = {e} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩
          · simp [hkfv, AgentKind.isEraser] at hv
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by simp [hke, AgentKind.isEraser]⟩
      rw [this, Finset.card_singleton]
    rw [hrem, hadd, hrf] at hf; rw [hrem, hadd, hre] at he
    simp only [List.filter_nil, List.length_nil] at hf he; omega

/-- Every `DeltaAStepQ` strictly decreases `affineMeasureQ`. -/
theorem affineMeasureQ_lt_of_deltaAStepQ {Var : Type u} {q₁ q₂ : DeltaNetQ Var}
    (h : DeltaAStepQ q₁ q₂) : affineMeasureQ q₂ < affineMeasureQ q₁ := by
  obtain ⟨N₁, N₂, rfl, rfl, _, hw⟩ := h
  exact affineMeasure_lt_of_deltaAStepWith hw

/-- Strong normalization of full $\Delta A$-reductions (`DeltaAStepQ`) on all nets. -/
theorem terminating_deltaAStepQ {Var : Type u} :
    Relation.Terminating (DeltaAStepQ (Var := Var)) := by
  refine Subrelation.wf (r := InvImage (· < ·) (affineMeasureQ (Var := Var))) ?_
    (InvImage.wf _ wellFounded_lt)
  intro _ _ h
  exact affineMeasureQ_lt_of_deltaAStepQ h

/-- Strong normalization of pure $\Delta A$-canonicalization (`PureCanonAStepQ`). -/
theorem terminating_pureCanonAStepQ {Var : Type u} :
    Relation.Terminating (PureCanonAStepQ (Var := Var)) := by
  refine Subrelation.wf (r := InvImage (· < ·) (affineMeasureQ (Var := Var))) ?_
    (InvImage.wf _ wellFounded_lt)
  intro _ _ h
  exact affineMeasureQ_lt_of_deltaAStepQ (pureCanonAStepQ_imp_deltaAStepQ h)

/-- Strong normalization of the optimal partial-order $\Delta A$-reduction (`OptimalDeltaAStepQ`).
-/
theorem terminating_optimalDeltaAStepQ {Var : Type u} :
    Relation.Terminating (OptimalDeltaAStepQ (Var := Var)) := by
  refine Subrelation.wf (r := InvImage (· < ·) (affineMeasureQ (Var := Var))) ?_
    (InvImage.wf _ wellFounded_lt)
  intro _ _ h
  exact affineMeasureQ_lt_of_deltaAStepQ (optimalDeltaAStepQ_imp_deltaAStepQ h)

/-! ### Strict Inclusion $\Delta_A^c \subsetneq \Delta_A^p$ (`main.tex:628-629, 863`) -/

/-- Strict inclusion $\Delta_A^c \subsetneq \Delta_A^p$ (`main.tex:628-629, 863`):
for any free variable $a$, applying the constant abstraction $(\lambda x.\, a)\, a \in \Lambda_A$
produces in one core fan-annihilation step a proper $\Delta A$-net with a disconnected
eraser–free-variable component that is normal under core $\Delta A$-interactions and not canonical.
-/
theorem exists_properCore_A_not_canonical {Var : Type u} [HasFresh Var] :
    ∃ q : DeltaNetQ Var, ProperCoreNet .A q ∧ Relation.Normal (CoreStepQ .A) q ∧
      ¬ CanonicalNet .A q := by
  obtain ⟨a, _⟩ := fresh_exists (∅ : Finset Var)
  let tTerm : Term Var := Term.app (Term.abs (Term.fvar a)) (Term.fvar a)
  have ht_in : InLambda .A tTerm := by
    refine ⟨(Term.lcAt_iff_LC _).1 rfl, ?_⟩
    simp [tTerm, isCalculusTerm_app_iff, isCalculusTerm_abs_iff]
  let t : LambdaTerm .A Var := LambdaTerm.ofInLambda ht_in
  let N₀ : DeltaNet Var := translateTerm .A t
  -- Concrete structure of `translateTerm .A ((λx. a) a)`:
  -- Node 0: root, Node 1: app fan, Node 2: abs fan, Node 3: fvar a (body),
  -- Node 4: eraser (unused x), Node 5: fvar a (arg).
  have hres : buildFrag .A t.term 0 (0, 0) 1 =
      ⟨6, [(1, .fan), (2, .fan), (4, .eraser), (3, .fvar a), (5, .fvar a)],
        [((0, 0), (1, 1)), ((1, 0), (2, 0)), ((2, 2), (4, 0)), ((2, 1), (3, 0)),
         ((1, 2), (5, 0))], []⟩ := by
    simp [t, tTerm, buildFrag_app, buildFrag_abs, buildFrag_fvar]
  have hN0_nodes : N₀.nodes = {0, 1, 2, 3, 4, 5} := by
    ext v
    simp [N₀, translateTerm_nodes, hres]
    omega
  have hk0 : N₀.kind 0 = .root := by simp [N₀, translateTerm_kind, List.find?]
  have hk1 : N₀.kind 1 = .fan := by simp [N₀, translateTerm_kind, hres, List.find?]
  have hk2 : N₀.kind 2 = .fan := by simp [N₀, translateTerm_kind, hres, List.find?]
  have hk3 : N₀.kind 3 = .fvar a := by simp [N₀, translateTerm_kind, hres, List.find?]
  have hk4 : N₀.kind 4 = .eraser := by simp [N₀, translateTerm_kind, hres, List.find?]
  have hk5 : N₀.kind 5 = .fvar a := by simp [N₀, translateTerm_kind, hres, List.find?]
  have hm12 : N₀.mate (1, 0) = (2, 0) := by simp [N₀, translateTerm_mate, hres]
  have hm01 : N₀.mate (0, 0) = (1, 1) := by simp [N₀, translateTerm_mate, hres]
  have hm23 : N₀.mate (2, 1) = (3, 0) := by simp [N₀, translateTerm_mate, hres]
  have hm24 : N₀.mate (2, 2) = (4, 0) := by simp [N₀, translateTerm_mate, hres]
  have hm15 : N₀.mate (1, 2) = (5, 0) := by simp [N₀, translateTerm_mate, hres]
  have hap : IsActivePair N₀ 1 2 :=
    ⟨by rw [hN0_nodes]; simp, by rw [hN0_nodes]; simp, by omega,
     by simp [hk1], by simp [hk2], hm12⟩
  have hspec : coreSpec N₀ 1 2 N₀.freshId = some (.fanAnn, annSpec 1 2 2) :=
    coreSpec_fan_fan hk1 hk2
  have hvs := validSpec_coreSpec hap (fun k _ ↦ N₀.freshId_add_not_mem k) hspec
  let N₁ : DeltaNet Var := applySpec N₀ (annSpec 1 2 2) hvs
  have hstep : CoreStep .A N₀ N₁ :=
    ⟨inSystem_translateTerm .A t, 1, 2, N₀.freshId, .fanAnn, annSpec 1 2 2, hap,
     fun k _ ↦ N₀.freshId_add_not_mem k, hspec, rfl⟩
  have hproper : ProperCoreNet .A (toNetQ N₁) :=
    ⟨phiQ .A t, ⟨t, rfl⟩, Relation.ReflTransGen.single ⟨N₀, N₁, rfl, rfl, hstep⟩⟩
  have hN1_nodes : N₁.nodes = {0, 3, 4, 5} := by
    have h1 : N₁.nodes = N₀.nodes \ {1, 2} := by simp [N₁, applySpec_nodes]
    rw [h1, hN0_nodes]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; omega
  have hN1_kind : ∀ v ∈ N₁.nodes, N₁.kind v = N₀.kind v := fun v _ ↦ by
    simp [N₁, applySpec_kind]
  have hnorm : Relation.Normal (CoreStepQ .A) (toNetQ N₁) := by
    rintro ⟨q', M₁, M₂, hq1, _, _, x, y, _, _, _, hapM, _, _⟩
    obtain ⟨e⟩ := toNetQ_eq_iff.1 hq1
    have hx_ag : (N₁.kind (e.invFun x)).isAgent = true := by
      have hk := e.map_kind (e.invFun x) (e.inv_mem x hapM.1)
      rw [e.right_inv x hapM.1] at hk
      rw [← hk]; exact hapM.2.2.2.1
    have hy_ag : (N₁.kind (e.invFun y)).isAgent = true := by
      have hk := e.map_kind (e.invFun y) (e.inv_mem y hapM.2.1)
      rw [e.right_inv y hapM.2.1] at hk
      rw [← hk]; exact hapM.2.2.2.2.1
    have hxe : e.invFun x = 4 := by
      have hmem := e.inv_mem x hapM.1
      rw [hN1_kind _ hmem] at hx_ag
      rw [hN1_nodes] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · rw [h, hk0] at hx_ag; simp at hx_ag
      · rw [h, hk3] at hx_ag; simp at hx_ag
      · exact h
      · rw [h, hk5] at hx_ag; simp at hx_ag
    have hye : e.invFun y = 4 := by
      have hmem := e.inv_mem y hapM.2.1
      rw [hN1_kind _ hmem] at hy_ag
      rw [hN1_nodes] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · rw [h, hk0] at hy_ag; simp at hy_ag
      · rw [h, hk3] at hy_ag; simp at hy_ag
      · exact h
      · rw [h, hk5] at hy_ag; simp at hy_ag
    have hxy : x = y := by
      rw [← e.right_inv x hapM.1, ← e.right_inv y hapM.2.1, hxe, hye]
    exact hapM.2.2.1 hxy
  have hnot_can : ¬ CanonicalNet .A (toNetQ N₁) := by
    rintro ⟨u, hu⟩
    -- Compute `N₁.mate (0, 0) = (3, 0)` so `readback N₁ = some (.fvar a)`.
    have hm1_0 : N₁.mate (0, 0) = (3, 0) := by
      have hm11 : N₀.mate (1, 1) = (0, 0) := by rw [← hm01, N₀.mate_involutive]
      have hm20 : N₀.mate (2, 0) = (1, 0) := by rw [← hm12, N₀.mate_involutive]
      simp [N₁, applySpec_mate, unionWiring_eval, List.range_succ, List.range_zero,
        glueOne_fst_eval, unwireOne_eval, hm11, hm23, hm15, hm24]
    have hrb_N1 : readback N₁ = some (.fvar a) := by
      have h0_mem : 0 ∈ N₁.nodes := by rw [hN1_nodes]; simp
      have h3_mem : 3 ∈ N₁.nodes := by rw [hN1_nodes]; simp
      have hN1_k0 : N₁.kind 0 = .root := (hN1_kind 0 h0_mem).trans hk0
      have hN1_k3 : N₁.kind 3 = .fvar a := (hN1_kind 3 h3_mem).trans hk3
      have hroots : N₁.rootNodes = {0} := by
        ext v; simp only [DeltaNet.mem_rootNodes, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, hrv⟩
          rw [hN1_kind v hv] at hrv; rw [hN1_nodes] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · rfl
          · simp [hk3] at hrv
          · simp [hk4] at hrv
          · simp [hk5] at hrv
        · rintro rfl; exact ⟨h0_mem, by simp [hN1_k0]⟩
      exact readback_eq_fvar hroots hm1_0 hN1_k3
    have hu_eq : u.term = .fvar a := by
      have h1 : readbackQ (toNetQ N₁) = readbackQ (phiQ .A u) := congrArg readbackQ hu
      rw [readbackQ_phiQ] at h1
      change readback N₁ = some u.term at h1
      rw [hrb_N1] at h1
      exact Option.some.inj h1.symm
    obtain ⟨e⟩ := toNetQ_eq_iff.1 hu
    have hcard_eq : N₁.nodes.card = (translateTerm .A u).nodes.card := by
      refine Finset.card_bij (fun v _ ↦ e.toFun v) (fun v hv ↦ e.map_mem v hv)
        (fun v₁ h1 v₂ h2 h ↦ by rw [← e.left_inv v₁ h1, h, e.left_inv v₂ h2])
        (fun w hw ↦ ⟨e.invFun w, e.inv_mem w hw, e.right_inv w hw⟩)
    have hcard_u : (translateTerm .A u).nodes.card = 2 := by
      simp [translateTerm_nodes, hu_eq, buildFrag_fvar]
    have hcard_1 : N₁.nodes.card = 4 := by rw [hN1_nodes]; decide
    omega
  exact ⟨toNetQ N₁, hproper, hnorm, hnot_can⟩

section AffineRulesAPI

variable {Var : Type u}

/-- Removed nodes of `fanDecaySpec`. -/
@[simp] theorem fanDecaySpec_removed (f e base : ℕ) :
    (fanDecaySpec (Var := Var) f e base).removed = {f, e} := rfl

/-- Unwired edges of `fanDecaySpec`. -/
@[simp] theorem fanDecaySpec_unwireEdges (f e base : ℕ) :
    (fanDecaySpec (Var := Var) f e base).unwireEdges = [((f, 1), (e, 0))] := rfl

/-- Glued pairs of `fanDecaySpec`. -/
@[simp] theorem fanDecaySpec_gluePairs (f e base : ℕ) :
    (fanDecaySpec (Var := Var) f e base).gluePairs = [] := rfl

/-- Added nodes of `fanDecaySpec`. -/
@[simp] theorem fanDecaySpec_addedNodes (f e base : ℕ) :
    (fanDecaySpec (Var := Var) f e base).addedNodes = [(base, .eraser), (base + 1, .eraser)] := rfl

/-- Boundary map of `fanDecaySpec`. -/
@[simp] theorem fanDecaySpec_boundaryMap (f e base : ℕ) :
    (fanDecaySpec (Var := Var) f e base).boundaryMap =
      [((f, 0), (base, 0)), ((f, 2), (base + 1, 0))] := rfl

/-- Internal wires of `fanDecaySpec`. -/
@[simp] theorem fanDecaySpec_internalWires (f e base : ℕ) :
    (fanDecaySpec (Var := Var) f e base).internalWires = [] := rfl

/-- Removed nodes of `fvarEraSpec`. -/
@[simp] theorem fvarEraSpec_removed (fv e : ℕ) :
    (fvarEraSpec (Var := Var) fv e).removed = {fv, e} := rfl

/-- Unwired edges of `fvarEraSpec`. -/
@[simp] theorem fvarEraSpec_unwireEdges (fv e : ℕ) :
    (fvarEraSpec (Var := Var) fv e).unwireEdges = [((fv, 0), (e, 0))] := rfl

/-- Glued pairs of `fvarEraSpec`. -/
@[simp] theorem fvarEraSpec_gluePairs (fv e : ℕ) :
    (fvarEraSpec (Var := Var) fv e).gluePairs = [] := rfl

/-- Added nodes of `fvarEraSpec`. -/
@[simp] theorem fvarEraSpec_addedNodes (fv e : ℕ) :
    (fvarEraSpec (Var := Var) fv e).addedNodes = [] := rfl

/-- Boundary map of `fvarEraSpec`. -/
@[simp] theorem fvarEraSpec_boundaryMap (fv e : ℕ) :
    (fvarEraSpec (Var := Var) fv e).boundaryMap = [] := rfl

/-- Internal wires of `fvarEraSpec`. -/
@[simp] theorem fvarEraSpec_internalWires (fv e : ℕ) :
    (fvarEraSpec (Var := Var) fv e).internalWires = [] := rfl

end AffineRulesAPI

end Papers.arxiv_2505_20314

end
