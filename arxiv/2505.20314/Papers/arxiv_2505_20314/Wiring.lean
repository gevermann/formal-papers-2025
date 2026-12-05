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


public import Papers.arxiv_2505_20314.SubstructureLambda
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Basic

/-!
# $\Delta$-Nets Carrier, Net Isomorphism, and Port-Wiring Algebra (`arXiv:2505.20314`)

This module defines the $\Delta$-Nets interaction-net carrier (Section 2, `main.tex:367-426`,
Figure 3), net isomorphism and its quotient `DeltaNetQ`, subsystem membership `InSystem`, and
the algebraic port-wiring combinators (`unwireOne`, `glueOne`, `conjWiring`, `glueList`,
`unionWiring`, `swapList`, `listWiring`) underpinning local interaction rewriting and perfect
confluence.

## Main definitions

- `AgentKind`, `Port`, `DeltaNet`, `InSystem`, `InSystemQ`.
- `NetIso`, `NetEquiv`, `netSetoid`, `DeltaNetQ`, `toNetQ`.
- `IsWiring`, `unwireOne`, `glueOne`, `conjWiring`, `glueList`, `unionWiring`, `swapList`,
  `listWiring`.

## Main results

- `glueOne_comm`, `glueList_comm`: strict commutativity of port contraction on disjoint live
  ports.
- `conjWiring_glueOne`, `conjWiring_glueList`: equivariance of port contraction under port
  permutations.
-/

public section

namespace Papers.arxiv_2505_20314

universe u

/-- A node kind in a $\Delta$-net: the three agent types of Figure 3 (`fan`, `eraser`,
`replicator`) plus the two single-port non-agent interface nodes (`root`, `fvar`) of Section 3
(`main.tex:369-426, 584, 602`). -/
inductive AgentKind (Var : Type u) : Type u
  /-- Single-port interface root node of a net. -/
  | root
  /-- Single-port non-agent free-variable node labelled by `x : Var`. -/
  | fvar (x : Var)
  /-- Fan agent: 1 principal port (`0`) and 2 auxiliary ports (`1`, `2`). -/
  | fan
  /-- Eraser agent: 1 principal port (`0`) and 0 auxiliary ports. -/
  | eraser
  /-- Replicator agent with level `l : ℕ` and auxiliary-port level deltas `deltas : List ℤ`
  (1 principal port `0` and `deltas.length` auxiliary ports `1 .. deltas.length`). -/
  | replicator (level : ℕ) (deltas : List ℤ)
  deriving DecidableEq, Repr

/-- Number of ports of a node kind (port `0` is principal or interface; `1 .. arity` are
auxiliary ports). -/
@[expose] def AgentKind.numPorts {Var : Type u} : AgentKind Var → ℕ
  | .root => 1
  | .fvar _ => 1
  | .fan => 3
  | .eraser => 1
  | .replicator _ deltas => deltas.length + 1

/-- Whether a node kind is an active interaction agent (as opposed to `root` or `fvar`). -/
@[expose] def AgentKind.isAgent {Var : Type u} : AgentKind Var → Bool
  | .root => false
  | .fvar _ => false
  | .fan => true
  | .eraser => true
  | .replicator _ _ => true

/-- Whether a node kind is permitted in subsystem $\Delta_S$ (`main.tex:435-441`). -/
@[expose] def InSystemKind {Var : Type u} (S : Calculus) : AgentKind Var → Prop
  | .root => True
  | .fvar _ => True
  | .fan => True
  | .eraser => S = .A ∨ S = .K
  | .replicator _ _ => S = .I ∨ S = .K

instance instDecidableInSystemKind {Var : Type u} (S : Calculus) (k : AgentKind Var) :
    Decidable (InSystemKind S k) := by
  cases k <;> unfold InSystemKind <;> infer_instance

/-- A port identifier `(nodeId, portIdx)` in a $\Delta$-net. -/
abbrev Port : Type := ℕ × ℕ

/-- A finite $\Delta$-net: a finite set of node identifiers with kinds, a fixed-point-free
involution `mate` pairing all live ports (fixing non-live ports), and a count of closed
agentless wire loops. -/
@[ext] structure DeltaNet (Var : Type u) where
  /-- Finite set of node identifiers present in the net. -/
  nodes : Finset ℕ
  /-- Kind of each node identifier (meaningful on `nodes`). -/
  kind : ℕ → AgentKind Var
  /-- Port wiring involution: maps each live port to its distinct connected partner and fixes
  all non-live ports. -/
  mate : Port → Port
  /-- Count of closed agentless wire loops created by cyclic annihilations. -/
  loops : ℕ
  /-- `mate` is an involution. -/
  mate_involutive : ∀ p, mate (mate p) = p
  /-- No live port is wired directly to itself. -/
  mate_ne_self : ∀ p, p.1 ∈ nodes → p.2 < (kind p.1).numPorts → mate p ≠ p
  /-- Every live port is wired to another live port. -/
  mate_live : ∀ p, p.1 ∈ nodes → p.2 < (kind p.1).numPorts →
    (mate p).1 ∈ nodes ∧ (mate p).2 < (kind (mate p).1).numPorts
  /-- Non-live ports are fixed by `mate`. -/
  mate_dead : ∀ p, ¬ (p.1 ∈ nodes ∧ p.2 < (kind p.1).numPorts) → mate p = p

/-- Predicate asserting that port `p` is a live port of `N`. -/
@[expose] def DeltaNet.livePort {Var : Type u} (N : DeltaNet Var) (p : Port) : Prop :=
  p.1 ∈ N.nodes ∧ p.2 < (N.kind p.1).numPorts

/-- Membership of a net in subsystem $\Delta_S$ (`main.tex:435-441, 460`). -/
@[expose] def InSystem {Var : Type u} (S : Calculus) (N : DeltaNet Var) : Prop :=
  ∀ v ∈ N.nodes, InSystemKind S (N.kind v)

/-- The finite set of all live ports of a net. -/
@[expose] def DeltaNet.portSet {Var : Type u} (N : DeltaNet Var) : Finset Port :=
  N.nodes.biUnion fun v ↦ (Finset.range (N.kind v).numPorts).image (fun i ↦ (v, i))

theorem DeltaNet.mem_portSet_iff {Var : Type u} (N : DeltaNet Var) (p : Port) :
    p ∈ N.portSet ↔ N.livePort p := by
  simp only [DeltaNet.portSet, DeltaNet.livePort, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨v, hv, i, hi, hp⟩
    cases p
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨hv, hi⟩
  · rintro ⟨hv, hi⟩
    exact ⟨p.1, hv, p.2, hi, rfl⟩

/-- Fresh node identifier strictly greater than every node in `N`. -/
@[expose] def DeltaNet.freshId {Var : Type u} (N : DeltaNet Var) : ℕ :=
  N.nodes.sup id + 1

theorem DeltaNet.freshId_add_not_mem {Var : Type u} (N : DeltaNet Var) (k : ℕ) :
    N.freshId + k ∉ N.nodes := by
  intro hmem
  have hle : N.freshId + k ≤ N.nodes.sup id := Finset.le_sup (f := id) hmem
  simp only [DeltaNet.freshId] at hle
  omega

/-- Isomorphism between two $\Delta$-nets preserving node kinds, port wiring, and loop count. -/
structure NetIso {Var : Type u} (N₁ N₂ : DeltaNet Var) where
  /-- Forward node bijection. -/
  toFun : ℕ → ℕ
  /-- Inverse node bijection. -/
  invFun : ℕ → ℕ
  /-- Forward map preserves node membership. -/
  map_mem : ∀ v ∈ N₁.nodes, toFun v ∈ N₂.nodes
  /-- Inverse map preserves node membership. -/
  inv_mem : ∀ v ∈ N₂.nodes, invFun v ∈ N₁.nodes
  /-- Left inverse on `N₁.nodes`. -/
  left_inv : ∀ v ∈ N₁.nodes, invFun (toFun v) = v
  /-- Right inverse on `N₂.nodes`. -/
  right_inv : ∀ v ∈ N₂.nodes, toFun (invFun v) = v
  /-- Preservation of node kinds. -/
  map_kind : ∀ v ∈ N₁.nodes, N₂.kind (toFun v) = N₁.kind v
  /-- Preservation of wire connections. -/
  map_mate : ∀ p, N₁.livePort p →
    N₂.mate (toFun p.1, p.2) = (toFun (N₁.mate p).1, (N₁.mate p).2)
  /-- Preservation of closed wire loop count. -/
  map_loops : N₁.loops = N₂.loops

/-- Existence of a net isomorphism. -/
@[expose] def NetEquiv {Var : Type u} (N₁ N₂ : DeltaNet Var) : Prop :=
  Nonempty (NetIso N₁ N₂)

/-- Reflexive net isomorphism. -/
@[expose] def NetIso.refl {Var : Type u} (N : DeltaNet Var) : NetIso N N where
  toFun := id
  invFun := id
  map_mem _ h := h
  inv_mem _ h := h
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  map_kind _ _ := rfl
  map_mate _ _ := rfl
  map_loops := rfl

/-- Symmetric net isomorphism. -/
@[expose] def NetIso.symm {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂)
  : NetIso N₂ N₁ where
  toFun := e.invFun
  invFun := e.toFun
  map_mem := e.inv_mem
  inv_mem := e.map_mem
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_kind v hv := by
    have h := e.map_kind (e.invFun v) (e.inv_mem v hv)
    rw [e.right_inv v hv] at h
    exact h.symm
  map_mate p hp := by
    have h1 : N₁.livePort (e.invFun p.1, p.2) := by
      refine ⟨e.inv_mem p.1 hp.1, ?_⟩
      have hk := e.map_kind (e.invFun p.1) (e.inv_mem p.1 hp.1)
      rw [e.right_inv p.1 hp.1] at hk
      rw [← hk]
      exact hp.2
    have hm := e.map_mate (e.invFun p.1, p.2) h1
    rw [e.right_inv p.1 hp.1] at hm
    have h2 : N₁.livePort (N₁.mate (e.invFun p.1, p.2)) :=
      N₁.mate_live _ h1.1 h1.2
    have hm' := congrArg (fun q : Port ↦ (e.invFun q.1, q.2)) hm
    have hinv : e.invFun (e.toFun (N₁.mate (e.invFun p.1, p.2)).1) =
        (N₁.mate (e.invFun p.1, p.2)).1 := e.left_inv _ h2.1
    simp only [hinv] at hm'
    exact hm'.symm
  map_loops := e.map_loops.symm

/-- Transitive composition of net isomorphisms. -/
@[expose] def NetIso.trans {Var : Type u} {N₁ N₂ N₃ : DeltaNet Var}
    (e₁ : NetIso N₁ N₂) (e₂ : NetIso N₂ N₃) : NetIso N₁ N₃ where
  toFun v := e₂.toFun (e₁.toFun v)
  invFun v := e₁.invFun (e₂.invFun v)
  map_mem v hv := e₂.map_mem _ (e₁.map_mem v hv)
  inv_mem v hv := e₁.inv_mem _ (e₂.inv_mem v hv)
  left_inv v hv := by rw [e₂.left_inv _ (e₁.map_mem v hv), e₁.left_inv v hv]
  right_inv v hv := by rw [e₁.right_inv _ (e₂.inv_mem v hv), e₂.right_inv v hv]
  map_kind v hv := by rw [e₂.map_kind _ (e₁.map_mem v hv), e₁.map_kind v hv]
  map_mate p hp := by
    have hp2 : N₂.livePort (e₁.toFun p.1, p.2) := by
      refine ⟨e₁.map_mem p.1 hp.1, ?_⟩
      rw [e₁.map_kind p.1 hp.1]; exact hp.2
    rw [e₂.map_mate _ hp2, e₁.map_mate p hp]
  map_loops := e₁.map_loops.trans e₂.map_loops

/-- Forward map of a `NetIso` is injective on `N₁.nodes`. -/
theorem NetIso.injOn {Var : Type u} {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂)
    {u v : ℕ} (hu : u ∈ N₁.nodes) (hv : v ∈ N₁.nodes) (h : e.toFun u = e.toFun v) : u = v := by
  have h1 := congrArg e.invFun h
  rw [e.left_inv u hu, e.left_inv v hv] at h1
  exact h1

/-- `NetEquiv` is an equivalence relation on `DeltaNet Var`. -/
theorem netEquiv_equivalence (Var : Type u) : Equivalence (NetEquiv (Var := Var)) where
  refl N := ⟨NetIso.refl N⟩
  symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
  trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩

/-- Setoid of $\Delta$-nets modulo net isomorphism. -/
@[expose] def netSetoid (Var : Type u) : Setoid (DeltaNet Var) where
  r := NetEquiv
  iseqv := netEquiv_equivalence Var

/-- $\Delta$-nets modulo net isomorphism. -/
abbrev DeltaNetQ (Var : Type u) : Type u := Quotient (netSetoid Var)

/-- Quotient projection from a concrete net to its isomorphism class. -/
@[expose] def toNetQ {Var : Type u} (N : DeltaNet Var) : DeltaNetQ Var :=
  Quotient.mk (netSetoid Var) N

theorem toNetQ_eq_iff {Var : Type u} {N₁ N₂ : DeltaNet Var} :
    toNetQ N₁ = toNetQ N₂ ↔ NetEquiv N₁ N₂ :=
  Quotient.eq (r := netSetoid Var)

/-- `InSystem S` is preserved under net isomorphism. -/
theorem inSystem_of_netIso {Var : Type u} {S : Calculus} {N₁ N₂ : DeltaNet Var}
    (e : NetIso N₁ N₂) (h : InSystem S N₁) : InSystem S N₂ := by
  intro v hv
  have hu := e.inv_mem v hv
  have hk := e.map_kind (e.invFun v) hu
  rw [e.right_inv v hv] at hk
  rw [hk]
  exact h _ hu

/-- Subsystem membership $\Delta_S$ lifted to isomorphism classes. -/
@[expose] def InSystemQ {Var : Type u} (S : Calculus) : DeltaNetQ Var → Prop :=
  Quotient.lift (InSystem S) fun _ _ ⟨e⟩ ↦
    propext ⟨inSystem_of_netIso e, inSystem_of_netIso e.symm⟩

@[simp] theorem inSystemQ_toNetQ {Var : Type u} (S : Calculus) (N : DeltaNet Var) :
    InSystemQ S (toNetQ N) ↔ InSystem S N := Iff.rfl

/-! ### Abstract Port-Wiring Engine (`unwireOne`, `glueOne`, `conjWiring`, `unionWiring`) -/

section WiringEngine

/-- A valid fixed-point-free port wiring on a finite support `S : Finset Port`. -/
@[expose] def IsWiring (S : Finset Port) (m : Port → Port) : Prop :=
  (∀ p, m (m p) = p) ∧
  (∀ p ∈ S, m p ≠ p ∧ m p ∈ S) ∧
  (∀ p ∉ S, m p = p)

/-- Delete an existing wire `(p, q)` from a wiring (fixing `p` and `q` without creating a loop). -/
@[expose] def unwireOne (p q : Port) (m : Port → Port) : Port → Port :=
  fun x ↦ if x = p ∨ x = q then x else m x

theorem unwireOne_swap (p q : Port) (m : Port → Port) :
    unwireOne p q m = unwireOne q p m := by
  funext x
  simp only [unwireOne, or_comm]

theorem unwireOne_comm (p₁ q₁ p₂ q₂ : Port) (m : Port → Port) :
    unwireOne p₂ q₂ (unwireOne p₁ q₁ m) = unwireOne p₁ q₁ (unwireOne p₂ q₂ m) := by
  funext x
  simp only [unwireOne]
  by_cases h1 : x = p₁ ∨ x = q₁ <;> by_cases h2 : x = p₂ ∨ x = q₂ <;> simp [h1, h2]

theorem isWiring_unwireOne {S : Finset Port} {m : Port → Port} {p q : Port}
    (hw : IsWiring S m) (hp : p ∈ S) (hm : m p = q) :
    IsWiring ((S.erase p).erase q) (unwireOne p q m) := by
  obtain ⟨hinv, hlive, hdead⟩ := hw
  have hmq : m q = p := by rw [← hm, hinv]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [unwireOne]
    by_cases hx : x = p ∨ x = q
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hmx : ¬ (m x = p ∨ m x = q) := by
        rintro (h1 | h2)
        · exact hx (Or.inr (by rw [← hm, ← h1, hinv]))
        · exact hx (Or.inl (by rw [← hmq, ← h2, hinv]))
      simp [hmx, hinv x]
  · intro x hx
    simp only [Finset.mem_erase] at hx
    obtain ⟨hxq, hxp, hxS⟩ := hx
    have hnot : ¬ (x = p ∨ x = q) := by rintro (rfl | rfl) <;> contradiction
    simp only [unwireOne, hnot, ↓reduceIte]
    refine ⟨(hlive x hxS).1, Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, (hlive x hxS).2⟩⟩⟩
    · intro h; exact hxp (by rw [← hmq, ← h, hinv])
    · intro h; exact hxq (by rw [← hm, ← h, hinv])
  · intro x hx
    simp only [unwireOne]
    by_cases h : x = p ∨ x = q
    · simp [h]
    · simp only [h, ↓reduceIte]
      apply hdead
      intro hxS
      exact hx (Finset.mem_erase.2 ⟨fun hq ↦ h (Or.inr hq),
        Finset.mem_erase.2 ⟨fun hp' ↦ h (Or.inl hp'), hxS⟩⟩)

/-- Contract/glue two distinct live ports `(p, q)`: if already connected, removes the wire and
increments `loops`; otherwise removes `p, q` and wires `m p` directly to `m q`. -/
@[expose] def glueOne (p q : Port) (s : (Port → Port) × ℕ) : (Port → Port) × ℕ :=
  let m := s.1
  let l := s.2
  if m p = q then
    (fun x ↦ if x = p ∨ x = q then x else m x, l + 1)
  else
    let a := m p
    let b := m q
    (fun x ↦ if x = p ∨ x = q then x else if x = a then b else if x = b then a else m x, l)

theorem isWiring_glueOne {S : Finset Port} {m : Port → Port} {l : ℕ} {p q : Port}
    (hw : IsWiring S m) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    IsWiring ((S.erase p).erase q) (glueOne p q (m, l)).1 := by
  by_cases hmq : m p = q
  · simp only [glueOne, hmq, ↓reduceIte]
    exact isWiring_unwireOne hw hp hmq
  · obtain ⟨hinv, hlive, hdead⟩ := hw
    have haS : m p ∈ S := (hlive p hp).2
    have hbS : m q ∈ S := (hlive q hq).2
    have hap : m p ≠ p := (hlive p hp).1
    have hbq : m q ≠ q := (hlive q hq).1
    have hbp : m q ≠ p := fun h ↦ hmq (by rw [← h, hinv])
    have hab : m p ≠ m q := fun h ↦ hne (by rw [← hinv p, h, hinv q])
    simp only [glueOne, hmq, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases h1 : x = p ∨ x = q
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases hxa : x = m p
        · subst hxa
          have hb1 : ¬ (m q = p ∨ m q = q) := by rintro (h | h) <;> contradiction
          simp [hb1, hab.symm]
        · by_cases hxb : x = m q
          · subst hxb
            have ha1 : ¬ (m p = p ∨ m p = q) := by rintro (h | h) <;> contradiction
            simp [hxa, ha1]
          · simp only [hxa, hxb, ↓reduceIte]
            have hmx1 : ¬ (m x = p ∨ m x = q) := by
              rintro (h | h)
              · exact hxa (by rw [← h, hinv])
              · exact hxb (by rw [← h, hinv])
            have hmxa : m x ≠ m p := fun h ↦ h1 (Or.inl (by rw [← hinv x, h, hinv]))
            have hmxb : m x ≠ m q := fun h ↦ h1 (Or.inr (by rw [← hinv x, h, hinv]))
            simp [hmx1, hmxa, hmxb, hinv x]
    · intro x hx
      simp only [Finset.mem_erase] at hx
      obtain ⟨hxq, hxp, hxS⟩ := hx
      have hnot : ¬ (x = p ∨ x = q) := by rintro (rfl | rfl) <;> contradiction
      simp only [hnot, ↓reduceIte]
      by_cases hxa : x = m p
      · subst hxa
        simp only [↓reduceIte]
        exact ⟨hab.symm, Finset.mem_erase.2 ⟨hbq, Finset.mem_erase.2 ⟨hbp, hbS⟩⟩⟩
      · by_cases hxb : x = m q
        · subst hxb
          simp only [hxa, ↓reduceIte]
          exact ⟨hab, Finset.mem_erase.2 ⟨hmq, Finset.mem_erase.2 ⟨hap, haS⟩⟩⟩
        · simp only [hxa, hxb, ↓reduceIte]
          refine ⟨(hlive x hxS).1, Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2
            ⟨?_, (hlive x hxS).2⟩⟩⟩
          · intro h; exact hxb (by rw [← h, hinv])
          · intro h; exact hxa (by rw [← h, hinv])
    · intro x hx
      by_cases h1 : x = p ∨ x = q
      · simp [h1]
      · have hxS : x ∉ S := fun h ↦
          hx (Finset.mem_erase.2 ⟨fun hq' ↦ h1 (Or.inr hq'),
            Finset.mem_erase.2 ⟨fun hp' ↦ h1 (Or.inl hp'), h⟩⟩)
        have hxa : x ≠ m p := fun h ↦ hxS (h ▸ haS)
        have hxb : x ≠ m q := fun h ↦ hxS (h ▸ hbS)
        simp [h1, hxa, hxb, hdead x hxS]

/-- Symmetry of `glueOne` in its two port arguments. -/
theorem glueOne_swap {S : Finset Port} {m : Port → Port} {l : ℕ} {p q : Port}
    (hw : IsWiring S m) (hne : p ≠ q) :
    glueOne p q (m, l) = glueOne q p (m, l) := by
  obtain ⟨hinv, _, _⟩ := hw
  have hiff : m p = q ↔ m q = p := ⟨fun h ↦ by rw [← h, hinv], fun h ↦ by rw [← h, hinv]⟩
  have hab : m p ≠ m q := fun h ↦ hne (by rw [← hinv p, h, hinv q])
  by_cases hmq : m p = q
  · have hmp : m q = p := hiff.1 hmq
    simp only [glueOne, hmq, hmp, ↓reduceIte, Prod.mk.injEq, and_true]
    funext x
    by_cases hx : x = p ∨ x = q
    · rcases hx with rfl | rfl <;> simp
    · have hx' : ¬ (x = q ∨ x = p) := fun h ↦ hx h.symm
      simp [hx, hx']
  · have hmp : m q ≠ p := fun h ↦ hmq (hiff.2 h)
    simp only [glueOne, hmq, hmp, ↓reduceIte, Prod.mk.injEq, and_true]
    funext x
    by_cases hx : x = p ∨ x = q
    · rcases hx with rfl | rfl <;> simp
    · have hx' : ¬ (x = q ∨ x = p) := fun h ↦ hx h.symm
      simp only [hx, hx', ↓reduceIte]
      by_cases hxa : x = m p
      · subst hxa; simp [hab]
      · by_cases hxb : x = m q
        · subst hxb; simp [hab.symm]
        · simp [hxa, hxb]

/-- `unwireOne` commutes with `glueOne` on disjoint ports when the unwired edge is live. -/
theorem unwireOne_glueOne_comm {S : Finset Port} {m : Port → Port} {l : ℕ}
    {u v p q : Port} (hw : IsWiring S m) (hmu : m u = v)
    (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q) :
    (unwireOne u v (glueOne p q (m, l)).1, (glueOne p q (m, l)).2) =
      glueOne p q (unwireOne u v m, l) := by
  obtain ⟨hinv, _, _⟩ := hw
  have hmv : m v = u := by rw [← hmu, hinv]
  have hmi : Function.Injective m := Function.LeftInverse.injective hinv
  have hmp_u : m p ≠ u := fun h ↦ hvp (hmi (h.trans hmv.symm)).symm
  have hmp_v : m p ≠ v := fun h ↦ hup (hmi (h.trans hmu.symm)).symm
  have hmq_u : m q ≠ u := fun h ↦ hvq (hmi (h.trans hmv.symm)).symm
  have hmq_v : m q ≠ v := fun h ↦ huq (hmi (h.trans hmu.symm)).symm
  have hpnot : ¬ (p = u ∨ p = v) := by
    rintro (rfl | rfl)
    · exact hup rfl
    · exact hvp rfl
  have hqnot : ¬ (q = u ∨ q = v) := by
    rintro (rfl | rfl)
    · exact huq rfl
    · exact hvq rfl
  by_cases hmq : m p = q
  · apply Prod.ext
    · funext x
      simp only [glueOne, unwireOne, hpnot, hmq, ↓reduceIte]
      by_cases h1 : x = u ∨ x = v <;> by_cases h2 : x = p ∨ x = q <;> simp_all
    · simp [glueOne, unwireOne, hpnot, hmq]
  · apply Prod.ext
    · funext x
      simp only [glueOne, unwireOne, hpnot, hqnot, hmq, ↓reduceIte]
      by_cases h1 : x = u ∨ x = v
      · rcases h1 with rfl | rfl
        · simp [hup, huq, hmp_u.symm, hmq_u.symm]
        · simp [hvp, hvq, hmp_v.symm, hmq_v.symm]
      · simp [h1]
    · simp [glueOne, unwireOne, hpnot, hmq]

private theorem glueOne_of_eq {p q : Port} {m : Port → Port} {l : ℕ} (h : m p = q) :
    glueOne p q (m, l) = (fun x ↦ if x = p ∨ x = q then x else m x, l + 1) := by
  simp [glueOne, h]

private theorem glueOne_of_ne {p q : Port} {m : Port → Port} {l : ℕ} (h : m p ≠ q) :
    glueOne p q (m, l) =
      (fun x ↦ if x = p ∨ x = q then x else
        if x = m p then m q else if x = m q then m p else m x, l) := by
  simp [glueOne, h]

/-- Core diamond lemma: `glueOne` commutes strictly on any four pairwise distinct live ports. -/
theorem glueOne_comm {S : Finset Port} {m : Port → Port} {l : ℕ} {p₁ q₁ p₂ q₂ : Port}
    (hw : IsWiring S m) (hp₁ : p₁ ∈ S) (hq₁ : q₁ ∈ S) (hp₂ : p₂ ∈ S) (hq₂ : q₂ ∈ S)
    (h12 : p₁ ≠ q₁) (h13 : p₁ ≠ p₂) (h14 : p₁ ≠ q₂)
    (h23 : q₁ ≠ p₂) (h24 : q₁ ≠ q₂) (h34 : p₂ ≠ q₂) :
    glueOne p₂ q₂ (glueOne p₁ q₁ (m, l)) = glueOne p₁ q₁ (glueOne p₂ q₂ (m, l)) := by
  obtain ⟨hinv, hlive, _⟩ := hw
  have hap₁ : m p₁ ≠ p₁ := (hlive p₁ hp₁).1
  have hbq₁ : m q₁ ≠ q₁ := (hlive q₁ hq₁).1
  have hap₂ : m p₂ ≠ p₂ := (hlive p₂ hp₂).1
  have hbq₂ : m q₂ ≠ q₂ := (hlive q₂ hq₂).1
  have hinv_sym : ∀ a b, m a = b → m b = a := fun a b h ↦ by rw [← h, hinv]
  have hmi : ∀ a b, m a = m b → a = b := fun a b h ↦ by rw [← hinv a, h, hinv b]
  by_cases h1 : m p₁ = q₁
  · rw [glueOne_of_eq h1]
    by_cases h2 : m p₂ = q₂
    · rw [glueOne_of_eq h2]
      let f₁ : Port → Port := fun x ↦ if x = p₁ ∨ x = q₁ then x else m x
      let f₂ : Port → Port := fun x ↦ if x = p₂ ∨ x = q₂ then x else m x
      have h2' : f₁ p₂ = q₂ := by simp [f₁, h13.symm, h23.symm, h2]
      have h1' : f₂ p₁ = q₁ := by simp [f₂, h13, h14, h1]
      change glueOne p₂ q₂ (f₁, l + 1) = glueOne p₁ q₁ (f₂, l + 1)
      rw [glueOne_of_eq h2', glueOne_of_eq h1']
      apply Prod.ext
      · funext x; dsimp only [f₁, f₂]
        by_cases hx1 : x = p₁ ∨ x = q₁ <;> by_cases hx2 : x = p₂ ∨ x = q₂ <;> simp_all
      · rfl
    · rw [glueOne_of_ne h2]
      let f₁ : Port → Port := fun x ↦ if x = p₁ ∨ x = q₁ then x else m x
      let f₂ : Port → Port := fun x ↦ if x = p₂ ∨ x = q₂ then x else
        if x = m p₂ then m q₂ else if x = m q₂ then m p₂ else m x
      have h2' : f₁ p₂ ≠ q₂ := by simp [f₁, h13.symm, h23.symm, h2]
      have h1' : f₂ p₁ = q₁ := by
        have ha : p₁ ≠ m p₂ := fun h ↦ h23 (hmi _ _ ((hinv_sym _ _ h1).trans h))
        have hb : p₁ ≠ m q₂ := fun h ↦ h24 (hmi _ _ ((hinv_sym _ _ h1).trans h))
        simp [f₂, h13, h14, ha, hb, h1]
      change glueOne p₂ q₂ (f₁, l + 1) = glueOne p₁ q₁ (f₂, l)
      rw [glueOne_of_ne h2', glueOne_of_eq h1']
      apply Prod.ext
      · funext x
        have h1s := hinv_sym _ _ h1
        dsimp only [f₁, f₂]; grind
      · rfl
  · rw [glueOne_of_ne h1]
    by_cases h2 : m p₂ = q₂
    · rw [glueOne_of_eq h2]
      let f₁ : Port → Port := fun x ↦ if x = p₁ ∨ x = q₁ then x else
        if x = m p₁ then m q₁ else if x = m q₁ then m p₁ else m x
      let f₂ : Port → Port := fun x ↦ if x = p₂ ∨ x = q₂ then x else m x
      have h2' : f₁ p₂ = q₂ := by
        have ha : p₂ ≠ m p₁ := fun h ↦ h14 (hmi _ _ (h.symm.trans (hinv_sym _ _ h2).symm))
        have hb : p₂ ≠ m q₁ := fun h ↦ h24 (hmi _ _ (h.symm.trans (hinv_sym _ _ h2).symm))
        simp [f₁, h13.symm, h23.symm, ha, hb, h2]
      have h1' : f₂ p₁ ≠ q₁ := by simp [f₂, h13, h14, h1]
      change glueOne p₂ q₂ (f₁, l) = glueOne p₁ q₁ (f₂, l + 1)
      rw [glueOne_of_eq h2', glueOne_of_ne h1']
      apply Prod.ext
      · funext x
        have h2s := hinv_sym _ _ h2
        dsimp only [f₁, f₂]; grind
      · rfl
    · rw [glueOne_of_ne h2]
      let f₁ : Port → Port := fun x ↦ if x = p₁ ∨ x = q₁ then x else
        if x = m p₁ then m q₁ else if x = m q₁ then m p₁ else m x
      let f₂ : Port → Port := fun x ↦ if x = p₂ ∨ x = q₂ then x else
        if x = m p₂ then m q₂ else if x = m q₂ then m p₂ else m x
      have hloop_iff : f₁ p₂ = q₂ ↔ f₂ p₁ = q₁ := by
        dsimp only [f₁, f₂]
        grind
      by_cases hl : f₁ p₂ = q₂
      · have hl' : f₂ p₁ = q₁ := hloop_iff.1 hl
        change glueOne p₂ q₂ (f₁, l) = glueOne p₁ q₁ (f₂, l)
        rw [glueOne_of_eq hl, glueOne_of_eq hl']
        apply Prod.ext
        · funext x; dsimp only [f₁, f₂] at hl hl' ⊢; grind
        · rfl
      · have hl' : f₂ p₁ ≠ q₁ := fun hc ↦ hl (hloop_iff.2 hc)
        change glueOne p₂ q₂ (f₁, l) = glueOne p₁ q₁ (f₂, l)
        rw [glueOne_of_ne hl, glueOne_of_ne hl']
        apply Prod.ext
        · funext x
          have hf1p2 : f₁ p₂ = if m p₁ = p₂ then m q₁ else if m q₁ = p₂ then m p₁ else m p₂ := by
            dsimp only [f₁]; grind
          have hf1q2 : f₁ q₂ = if m p₁ = q₂ then m q₁ else if m q₁ = q₂ then m p₁ else m q₂ := by
            dsimp only [f₁]; grind
          have hf2p1 : f₂ p₁ = if m p₂ = p₁ then m q₂ else if m q₂ = p₁ then m p₂ else m p₁ := by
            dsimp only [f₂]; grind
          have hf2q1 : f₂ q₁ = if m p₂ = q₁ then m q₂ else if m q₂ = q₁ then m p₂ else m q₁ := by
            dsimp only [f₂]; grind
          rw [hf1p2, hf1q2, hf2p1, hf2q1]
          dsimp only [f₁, f₂]
          by_cases hx1 : x = p₁ ∨ x = q₁
          · grind
          · by_cases hx2 : x = p₂ ∨ x = q₂
            · grind
            · grind
        · rfl

/-- Conjugate a wiring state by a port permutation `τ : Equiv.Perm Port`. -/
@[expose] def conjWiring (τ : Equiv.Perm Port) (s : (Port → Port) × ℕ) : (Port → Port) × ℕ :=
  (fun x ↦ τ (s.1 (τ.symm x)), s.2)

theorem isWiring_conjWiring {S : Finset Port} {m : Port → Port} {l : ℕ}
    (τ : Equiv.Perm Port) (hw : IsWiring S m) :
    IsWiring (S.map τ.toEmbedding) (conjWiring τ (m, l)).1 := by
  obtain ⟨hinv, hlive, hdead⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · intro p; simp [conjWiring, hinv]
  · intro p hp
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hp
    obtain ⟨q, hqS, rfl⟩ := hp
    simp only [conjWiring, Equiv.symm_apply_apply]
    exact ⟨fun h ↦ (hlive q hqS).1 (τ.injective h),
      Finset.mem_map.2 ⟨m q, (hlive q hqS).2, rfl⟩⟩
  · intro p hp
    have hq : τ.symm p ∉ S := fun h ↦ hp (Finset.mem_map.2 ⟨τ.symm p, h, by simp⟩)
    simp [conjWiring, hdead _ hq]

/-- Equivariance of `unwireOne` under any port permutation `τ`. -/
theorem conjWiring_unwireOne (τ : Equiv.Perm Port) (p q : Port) (m : Port → Port) :
    (fun x ↦ τ (unwireOne p q m (τ.symm x))) =
      unwireOne (τ p) (τ q) (fun x ↦ τ (m (τ.symm x))) := by
  funext x
  simp only [unwireOne]
  by_cases hx : x = τ p ∨ x = τ q
  · rcases hx with rfl | rfl <;> simp
  · have hx' : ¬ (τ.symm x = p ∨ τ.symm x = q) := by
      rintro (h | h)
      · exact hx (Or.inl (by rw [← h, Equiv.apply_symm_apply]))
      · exact hx (Or.inr (by rw [← h, Equiv.apply_symm_apply]))
    simp [hx, hx']

/-- Equivariance of `glueOne` under any port permutation `τ`. -/
theorem conjWiring_glueOne (τ : Equiv.Perm Port) (p q : Port) (s : (Port → Port) × ℕ) :
    conjWiring τ (glueOne p q s) = glueOne (τ p) (τ q) (conjWiring τ s) := by
  rcases s with ⟨m, l⟩
  have hiff : m p = q ↔ τ (m (τ.symm (τ p))) = τ q := by
    simp [Equiv.symm_apply_apply]
  by_cases hmq : m p = q
  · have hmq' : τ (m (τ.symm (τ p))) = τ q := hiff.1 hmq
    simp only [conjWiring, glueOne, hmq, hmq', ↓reduceIte, Prod.mk.injEq, and_true]
    funext x
    by_cases hx : x = τ p ∨ x = τ q
    · rcases hx with rfl | rfl <;> simp
    · have hx' : ¬ (τ.symm x = p ∨ τ.symm x = q) := by
        rintro (h | h)
        · exact hx (Or.inl (by rw [← h, Equiv.apply_symm_apply]))
        · exact hx (Or.inr (by rw [← h, Equiv.apply_symm_apply]))
      simp [hx, hx']
  · let f : Port → Port := fun x ↦ τ (m (τ.symm x))
    have hmq' : f (τ p) ≠ τ q := fun h ↦ hmq (hiff.2 h)
    change conjWiring τ (glueOne p q (m, l)) = glueOne (τ p) (τ q) (f, l)
    rw [glueOne_of_ne hmq, glueOne_of_ne hmq']
    apply Prod.ext
    · funext x
      simp only [conjWiring, f, Equiv.symm_apply_apply]
      by_cases hx : x = τ p ∨ x = τ q
      · rcases hx with rfl | rfl <;> simp
      · have hx' : ¬ (τ.symm x = p ∨ τ.symm x = q) := by
          rintro (h | h)
          · exact hx (Or.inl (by rw [← h, Equiv.apply_symm_apply]))
          · exact hx (Or.inr (by rw [← h, Equiv.apply_symm_apply]))
        simp only [hx, hx', ↓reduceIte]
        by_cases hxa : τ.symm x = m p
        · have hxa' : x = τ (m p) := by rw [← hxa, Equiv.apply_symm_apply]
          simp [hxa']
        · have hxa' : x ≠ τ (m p) := fun h ↦ hxa (by rw [h, Equiv.symm_apply_apply])
          by_cases hxb : τ.symm x = m q
          · have hxb' : x = τ (m q) := by rw [← hxb, Equiv.apply_symm_apply]
            have hmpq : m q ≠ m p := by rwa [← hxb]
            simp [hxb', hmpq]
          · have hxb' : x ≠ τ (m q) := fun h ↦ hxb (by rw [h, Equiv.symm_apply_apply])
            simp [hxa, hxa', hxb, hxb']
    · rfl

/-- Fold `glueOne` over a list of port pairs. -/
@[expose] def glueList : List (Port × Port) → (Port → Port) × ℕ → (Port → Port) × ℕ
  | [], s => s
  | (p, q) :: rest, s => glueList rest (glueOne p q s)

/-- All port endpoints occurring in a list of port pairs. -/
@[expose] def pairPorts : List (Port × Port) → List Port
  | [] => []
  | (p, q) :: rest => p :: q :: pairPorts rest

theorem pairPorts_append (xs ys : List (Port × Port)) :
    pairPorts (xs ++ ys) = pairPorts xs ++ pairPorts ys := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨p, q⟩; simp [pairPorts, ih]

theorem mem_pairPorts_iff {ps : List (Port × Port)} {x : Port} :
    x ∈ pairPorts ps ↔ (∃ y, (x, y) ∈ ps) ∨ (∃ y, (y, x) ∈ ps) := by
  induction ps with
  | nil => simp [pairPorts]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [pairPorts, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (rfl | rfl | ⟨y, h⟩ | ⟨y, h⟩)
      · exact Or.inl ⟨b, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨a, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨y, Or.inr h⟩
      · exact Or.inr ⟨y, Or.inr h⟩
    · rintro (⟨y, ⟨rfl, rfl⟩ | h⟩ | ⟨y, ⟨rfl, rfl⟩ | h⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ⟨y, h⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨y, h⟩))

theorem isWiring_glueList : ∀ (ps : List (Port × Port)) {S : Finset Port} {m : Port → Port}
    {l : ℕ}, IsWiring S m → (pairPorts ps).Nodup → (∀ x ∈ pairPorts ps, x ∈ S) →
    IsWiring (S \ (pairPorts ps).toFinset) (glueList ps (m, l)).1
  | [], _, _, _, hw, _, _ => by simpa [glueList, pairPorts] using hw
  | (p, q) :: rest, S, m, l, hw, hnd, hmem => by
    simp only [pairPorts, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hpq, hp_rest⟩, hq_rest, hnd_rest⟩ := hnd
    have hpS : p ∈ S := hmem p (by simp [pairPorts])
    have hqS : q ∈ S := hmem q (by simp [pairPorts])
    have hw1 := isWiring_glueOne hw hpS hqS hpq (l := l)
    have hmem' : ∀ x ∈ pairPorts rest, x ∈ (S.erase p).erase q := by
      intro x hx
      refine Finset.mem_erase.2 ⟨fun hxq ↦ hq_rest (hxq ▸ hx),
        Finset.mem_erase.2 ⟨fun hxp ↦ hp_rest (hxp ▸ hx), hmem x (by simp [pairPorts, hx])⟩⟩
    have ih := isWiring_glueList rest hw1 hnd_rest hmem' (l := (glueOne p q (m, l)).2)
    have hset : ((S.erase p).erase q) \ (pairPorts rest).toFinset =
        S \ (pairPorts ((p, q) :: rest)).toFinset := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, pairPorts, List.toFinset_cons,
        Finset.mem_insert, not_or]
      tauto
    rw [hset] at ih
    exact ih

theorem conjWiring_glueList (τ : Equiv.Perm Port) :
    ∀ (ps : List (Port × Port)) (s : (Port → Port) × ℕ),
      conjWiring τ (glueList ps s) =
        glueList (ps.map fun (p, q) ↦ (τ p, τ q)) (conjWiring τ s)
  | [], _ => rfl
  | (p, q) :: rest, s => by
    simp only [glueList, List.map_cons]
    rw [conjWiring_glueList τ rest (glueOne p q s), conjWiring_glueOne]

theorem glueList_map_swap : ∀ (ps : List (Port × Port)) {S : Finset Port} {m : Port → Port}
    {l : ℕ}, IsWiring S m → (pairPorts ps).Nodup → (∀ x ∈ pairPorts ps, x ∈ S) →
    glueList (ps.map fun (p, q) ↦ (q, p)) (m, l) = glueList ps (m, l)
  | [], _, _, _, _, _, _ => rfl
  | (p, q) :: rest, S, m, l, hw, hnd, hmem => by
    simp only [pairPorts, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hpq, hp_r⟩, hq_r, hnd_r⟩ := hnd
    have hpS : p ∈ S := hmem p (by simp [pairPorts])
    have hqS : q ∈ S := hmem q (by simp [pairPorts])
    have hsw : glueOne q p (m, l) = glueOne p q (m, l) := (glueOne_swap hw hpq).symm
    have hw1 := isWiring_glueOne hw hpS hqS hpq (l := l)
    have hmem' : ∀ x ∈ pairPorts rest, x ∈ (S.erase p).erase q := by
      intro x hx
      refine Finset.mem_erase.2 ⟨fun hxq ↦ hq_r (hxq ▸ hx),
        Finset.mem_erase.2 ⟨fun hxp ↦ hp_r (hxp ▸ hx), hmem x (by simp [pairPorts, hx])⟩⟩
    simp only [List.map_cons, glueList, hsw]
    exact glueList_map_swap rest hw1 hnd_r hmem'

theorem unwireOne_glueList_comm :
    ∀ (ps : List (Port × Port)) {S : Finset Port} {m : Port → Port} {l : ℕ} {u v : Port},
      IsWiring S m → (pairPorts ps).Nodup → (∀ x ∈ pairPorts ps, x ∈ S) →
      m u = v → u ∉ pairPorts ps → v ∉ pairPorts ps →
      (unwireOne u v (glueList ps (m, l)).1, (glueList ps (m, l)).2) =
        glueList ps (unwireOne u v m, l)
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (p, q) :: rest, S, m, l, u, v, hw, hnd, hmem, hmu, hun, hvn => by
    simp only [pairPorts, List.nodup_cons, List.mem_cons, not_or] at hnd hun hvn
    obtain ⟨⟨hpq, hp_r⟩, hq_r, hnd_r⟩ := hnd
    obtain ⟨hup, huq, hur⟩ := hun
    obtain ⟨hvp, hvq, hvr⟩ := hvn
    have hpS : p ∈ S := hmem p (by simp [pairPorts])
    have hqS : q ∈ S := hmem q (by simp [pairPorts])
    have hw1 := isWiring_glueOne hw hpS hqS hpq (l := l)
    have hcomm := unwireOne_glueOne_comm hw hmu hup huq hvp hvq (l := l)
    have hmu1 : (glueOne p q (m, l)).1 u = v := by
      have hinv := hw.1
      have hmi := Function.LeftInverse.injective hinv
      have hmv : m v = u := by rw [← hmu, hinv]
      have hmp_u : m p ≠ u := fun h ↦ hvp (hmi (h.trans hmv.symm)).symm
      have hmq_u : m q ≠ u := fun h ↦ hvq (hmi (h.trans hmv.symm)).symm
      by_cases hmq : m p = q
      · simp [glueOne, hmq, hup, huq, hmu]
      · simp [glueOne, hmq, hup, huq, hmp_u.symm, hmq_u.symm, hmu]
    have hmem' : ∀ x ∈ pairPorts rest, x ∈ (S.erase p).erase q := by
      intro x hx
      refine Finset.mem_erase.2 ⟨fun hxq ↦ hq_r (hxq ▸ hx),
        Finset.mem_erase.2 ⟨fun hxp ↦ hp_r (hxp ▸ hx), hmem x (by simp [pairPorts, hx])⟩⟩
    simp only [glueList]
    rw [unwireOne_glueList_comm rest hw1 hnd_r hmem' hmu1 hur hvr, hcomm]

theorem glueOne_glueList_comm :
    ∀ (ps : List (Port × Port)) {S : Finset Port} {m : Port → Port} {l : ℕ} {p q : Port},
      IsWiring S m → (p :: q :: pairPorts ps).Nodup →
      (∀ x ∈ p :: q :: pairPorts ps, x ∈ S) →
      glueOne p q (glueList ps (m, l)) = glueList ps (glueOne p q (m, l))
  | [], _, _, _, _, _, _, _, _ => rfl
  | (a, b) :: rest, S, m, l, p, q, hw, hnd, hmem => by
    simp only [pairPorts, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hpq, hpa, hpb, hp_r⟩, ⟨hqa, hqb, hq_r⟩, ⟨hab, ha_r⟩, hb_r, hnd_r⟩ := hnd
    have hpS : p ∈ S := hmem p (by simp)
    have hqS : q ∈ S := hmem q (by simp)
    have haS : a ∈ S := hmem a (by simp [pairPorts])
    have hbS : b ∈ S := hmem b (by simp [pairPorts])
    have hcomm := glueOne_comm hw haS hbS hpS hqS hab (Ne.symm hpa) (Ne.symm hqa)
      (Ne.symm hpb) (Ne.symm hqb) hpq (l := l)
    simp only [glueList]
    have hw_ab := isWiring_glueOne hw haS hbS hab (l := l)
    have hnd' : (p :: q :: pairPorts rest).Nodup := by
      simp [List.nodup_cons, hpq, hp_r, hq_r, hnd_r]
    have hmem' : ∀ x ∈ p :: q :: pairPorts rest, x ∈ (S.erase a).erase b := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact Finset.mem_erase.2 ⟨hpb, Finset.mem_erase.2 ⟨hpa, hpS⟩⟩
      · exact Finset.mem_erase.2 ⟨hqb, Finset.mem_erase.2 ⟨hqa, hqS⟩⟩
      · exact Finset.mem_erase.2 ⟨fun h ↦ hb_r (h ▸ hx),
          Finset.mem_erase.2 ⟨fun h ↦ ha_r (h ▸ hx), hmem x (by simp [pairPorts, hx])⟩⟩
    rw [glueOne_glueList_comm rest hw_ab hnd' hmem', hcomm]

/-- Disjoint lists of port-gluing pairs commute strictly on any valid wiring. -/
theorem glueList_comm :
    ∀ (ps₁ ps₂ : List (Port × Port)) {S : Finset Port} {m : Port → Port} {l : ℕ},
      IsWiring S m → (pairPorts ps₁ ++ pairPorts ps₂).Nodup →
      (∀ x ∈ pairPorts ps₁ ++ pairPorts ps₂, x ∈ S) →
      glueList ps₂ (glueList ps₁ (m, l)) = glueList ps₁ (glueList ps₂ (m, l))
  | [], _, _, _, _, _, _, _ => rfl
  | (p, q) :: rest₁, ps₂, S, m, l, hw, hnd, hmem => by
    simp only [pairPorts, List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append,
      not_or] at hnd
    obtain ⟨⟨hpq, hp1, hp2⟩, ⟨hq1, hq2⟩, hnd_tail⟩ := hnd
    have hpS : p ∈ S := hmem p (by simp [pairPorts])
    have hqS : q ∈ S := hmem q (by simp [pairPorts])
    have hnd_ps₂ : (p :: q :: pairPorts ps₂).Nodup := by
      have hnd2 : (pairPorts ps₂).Nodup := (List.nodup_append.1 hnd_tail).2.1
      simp [List.nodup_cons, hpq, hp2, hq2, hnd2]
    have hmem_ps₂ : ∀ x ∈ p :: q :: pairPorts ps₂, x ∈ S := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hpS
      · exact hqS
      · exact hmem x (by simp [pairPorts, hx])
    have hw1 := isWiring_glueOne hw hpS hqS hpq (l := l)
    have hmem_tail : ∀ x ∈ pairPorts rest₁ ++ pairPorts ps₂, x ∈ (S.erase p).erase q := by
      intro x hx
      simp only [List.mem_append] at hx
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, ?_⟩⟩
      · rintro rfl; rcases hx with h | h <;> contradiction
      · rintro rfl; rcases hx with h | h <;> contradiction
      · rcases hx with h | h
        · exact hmem x (by simp [pairPorts, h])
        · exact hmem x (by simp [pairPorts, h])
    simp only [glueList]
    rw [glueList_comm rest₁ ps₂ hw1 hnd_tail hmem_tail,
      ← glueOne_glueList_comm ps₂ hw hnd_ps₂ hmem_ps₂]

/-- Union of two wirings with disjoint supports. -/
@[expose] def unionWiring (S₁ : Finset Port) (m₁ m₂ : Port → Port) : Port → Port :=
  fun x ↦ if x ∈ S₁ then m₁ x else m₂ x

theorem isWiring_unionWiring {S₁ S₂ : Finset Port} {m₁ m₂ : Port → Port}
    (hw₁ : IsWiring S₁ m₁) (hw₂ : IsWiring S₂ m₂) (hdisj : Disjoint S₁ S₂) :
    IsWiring (S₁ ∪ S₂) (unionWiring S₁ m₁ m₂) := by
  obtain ⟨hi1, hl1, hd1⟩ := hw₁
  obtain ⟨hi2, hl2, hd2⟩ := hw₂
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [unionWiring]
    by_cases hx : x ∈ S₁
    · simp [hx, (hl1 x hx).2, hi1 x]
    · simp only [hx, ↓reduceIte]
      by_cases hx2 : x ∈ S₂
      · have hmx : m₂ x ∉ S₁ := Finset.disjoint_right.1 hdisj (hl2 x hx2).2
        simp [hmx, hi2 x]
      · simp [hd2 x hx2, hx]
  · intro x hx
    simp only [Finset.mem_union] at hx
    rcases hx with hx1 | hx2
    · simp only [unionWiring, hx1, ↓reduceIte]
      exact ⟨(hl1 x hx1).1, Finset.mem_union_left S₂ (hl1 x hx1).2⟩
    · have hx1 : x ∉ S₁ := Finset.disjoint_right.1 hdisj hx2
      simp only [unionWiring, hx1, ↓reduceIte]
      exact ⟨(hl2 x hx2).1, Finset.mem_union_right S₁ (hl2 x hx2).2⟩
  · intro x hx
    simp only [Finset.mem_union, not_or] at hx
    simp [unionWiring, hx.1, hd2 x hx.2]

theorem unwireOne_unionWiring {S₁ : Finset Port} {m₁ m₂ : Port → Port} {p q : Port}
    (hp : p ∉ S₁) (hq : q ∉ S₁) :
    unwireOne p q (unionWiring S₁ m₁ m₂) = unionWiring S₁ m₁ (unwireOne p q m₂) := by
  funext x
  simp only [unwireOne, unionWiring]
  by_cases hx : x ∈ S₁
  · have hnot : ¬ (x = p ∨ x = q) := by rintro (rfl | rfl) <;> contradiction
    simp [hx, hnot]
  · simp [hx]

theorem glueOne_unionWiring {S₁ S₂ : Finset Port} {m₁ m₂ : Port → Port} {l : ℕ} {p q : Port}
    (hw₂ : IsWiring S₂ m₂) (hdisj : Disjoint S₁ S₂) (hp : p ∈ S₂) (hq : q ∈ S₂) :
    glueOne p q (unionWiring S₁ m₁ m₂, l) =
      (unionWiring S₁ m₁ (glueOne p q (m₂, l)).1, (glueOne p q (m₂, l)).2) := by
  have hp1 : p ∉ S₁ := Finset.disjoint_right.1 hdisj hp
  have hq1 : q ∉ S₁ := Finset.disjoint_right.1 hdisj hq
  have hmp1 : m₂ p ∉ S₁ := Finset.disjoint_right.1 hdisj (hw₂.2.1 p hp).2
  have hmq1 : m₂ q ∉ S₁ := Finset.disjoint_right.1 hdisj (hw₂.2.1 q hq).2
  by_cases hmq : m₂ p = q
  · apply Prod.ext
    · funext x
      simp only [glueOne, unionWiring, hp1, hmq, ↓reduceIte]
      by_cases hx : x ∈ S₁
      · have hnot : ¬ (x = p ∨ x = q) := by rintro (rfl | rfl) <;> contradiction
        simp [hx, hnot]
      · simp [hx]
    · simp [glueOne, unionWiring, hp1, hmq]
  · apply Prod.ext
    · funext x
      simp only [glueOne, unionWiring, hp1, hq1, hmq, ↓reduceIte]
      by_cases hx : x ∈ S₁
      · have h1 : ¬ (x = p ∨ x = q) := by rintro (rfl | rfl) <;> contradiction
        have h2 : x ≠ m₂ p := fun h ↦ hmp1 (h ▸ hx)
        have h3 : x ≠ m₂ q := fun h ↦ hmq1 (h ▸ hx)
        simp [hx, h1, h2, h3]
      · simp [hx]
    · simp [glueOne, unionWiring, hp1, hmq]

theorem glueList_unionWiring :
    ∀ (ps : List (Port × Port)) {S₁ S₂ : Finset Port} {m₁ m₂ : Port → Port} {l : ℕ},
      IsWiring S₂ m₂ → Disjoint S₁ S₂ → (pairPorts ps).Nodup →
      (∀ x ∈ pairPorts ps, x ∈ S₂) →
      glueList ps (unionWiring S₁ m₁ m₂, l) =
        (unionWiring S₁ m₁ (glueList ps (m₂, l)).1, (glueList ps (m₂, l)).2)
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | (p, q) :: rest, S₁, S₂, m₁, m₂, l, hw₂, hdisj, hnd, hmem => by
    simp only [pairPorts, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hpq, hp_r⟩, hq_r, hnd_r⟩ := hnd
    have hp2 : p ∈ S₂ := hmem p (by simp [pairPorts])
    have hq2 : q ∈ S₂ := hmem q (by simp [pairPorts])
    have hstep := glueOne_unionWiring hw₂ hdisj hp2 hq2 (m₁ := m₁) (l := l)
    have hw2' := isWiring_glueOne hw₂ hp2 hq2 hpq (l := l)
    have hdisj' : Disjoint S₁ ((S₂.erase p).erase q) :=
      Disjoint.mono_right (fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) hdisj
    have hmem' : ∀ x ∈ pairPorts rest, x ∈ (S₂.erase p).erase q := by
      intro x hx
      refine Finset.mem_erase.2 ⟨fun hxq ↦ hq_r (hxq ▸ hx),
        Finset.mem_erase.2 ⟨fun hxp ↦ hp_r (hxp ▸ hx), hmem x (by simp [pairPorts, hx])⟩⟩
    simp only [glueList, hstep]
    exact glueList_unionWiring rest hw2' hdisj' hnd_r hmem'

theorem unionWiring_comm {S₁ S₂ : Finset Port} {m₁ m₂ m₃ : Port → Port}
    (hdisj : Disjoint S₁ S₂) :
    unionWiring S₁ m₁ (unionWiring S₂ m₂ m₃) = unionWiring S₂ m₂ (unionWiring S₁ m₁ m₃) := by
  funext x
  simp only [unionWiring]
  by_cases h1 : x ∈ S₁
  · have h2 : x ∉ S₂ := Finset.disjoint_left.1 hdisj h1
    simp [h1, h2]
  · by_cases h2 : x ∈ S₂ <;> simp [h1, h2]

/-- Permutation swapping a list of pairwise disjoint port pairs `(old_i, new_i)`. -/
@[expose] def swapList : List (Port × Port) → Equiv.Perm Port
  | [] => Equiv.refl Port
  | (a, b) :: rest => (Equiv.swap a b).trans (swapList rest)

theorem swapList_apply_of_not_mem : ∀ (ps : List (Port × Port)) {x : Port},
    x ∉ pairPorts ps → swapList ps x = x
  | [], _, _ => rfl
  | (a, b) :: rest, x, hx => by
    simp only [pairPorts, List.mem_cons, not_or] at hx
    obtain ⟨hxa, hxb, hxr⟩ := hx
    simp only [swapList, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    exact swapList_apply_of_not_mem rest hxr

theorem swapList_symm_of_not_mem {ps : List (Port × Port)} {x : Port}
    (hx : x ∉ pairPorts ps) : (swapList ps).symm x = x := by
  rw [Equiv.symm_apply_eq]
  exact (swapList_apply_of_not_mem ps hx).symm

theorem swapList_left : ∀ (ps : List (Port × Port)) {a b : Port},
    (pairPorts ps).Nodup → (a, b) ∈ ps → swapList ps a = b
  | [], _, _, _, h => by cases h
  | (p, q) :: rest, a, b, hnd, hmem => by
    simp only [pairPorts, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨_, hp_r⟩, hq_r, hnd_r⟩ := hnd
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · simp only [swapList, Equiv.trans_apply, Equiv.swap_apply_left]
      exact swapList_apply_of_not_mem rest hq_r
    · have ha_r : a ∈ pairPorts rest := mem_pairPorts_iff.2 (Or.inl ⟨b, hmem'⟩)
      have hap : a ≠ p := fun h ↦ hp_r (h ▸ ha_r)
      have haq : a ≠ q := fun h ↦ hq_r (h ▸ ha_r)
      simp only [swapList, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hap haq]
      exact swapList_left rest hnd_r hmem'

theorem swapList_right : ∀ (ps : List (Port × Port)) {a b : Port},
    (pairPorts ps).Nodup → (a, b) ∈ ps → swapList ps b = a
  | [], _, _, _, h => by cases h
  | (p, q) :: rest, a, b, hnd, hmem => by
    simp only [pairPorts, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨_, hp_r⟩, hq_r, hnd_r⟩ := hnd
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · simp only [swapList, Equiv.trans_apply, Equiv.swap_apply_right]
      exact swapList_apply_of_not_mem rest hp_r
    · have hb_r : b ∈ pairPorts rest := mem_pairPorts_iff.2 (Or.inr ⟨a, hmem'⟩)
      have hbp : b ≠ p := fun h ↦ hp_r (h ▸ hb_r)
      have hbq : b ≠ q := fun h ↦ hq_r (h ▸ hb_r)
      simp only [swapList, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hbp hbq]
      exact swapList_right rest hnd_r hmem'

/-- `swapList` is an involution when `pairPorts ps` has no duplicates. -/
theorem swapList_involutive {ps : List (Port × Port)} (hnd : (pairPorts ps).Nodup) (x : Port) :
    swapList ps (swapList ps x) = x := by
  by_cases hx : x ∈ pairPorts ps
  · rcases mem_pairPorts_iff.1 hx with ⟨y, hxy⟩ | ⟨y, hyx⟩
    · rw [swapList_left ps hnd hxy, swapList_right ps hnd hxy]
    · rw [swapList_right ps hnd hyx, swapList_left ps hnd hyx]
  · rw [swapList_apply_of_not_mem ps hx, swapList_apply_of_not_mem ps hx]

theorem swapList_symm_eq {ps : List (Port × Port)} (hnd : (pairPorts ps).Nodup) :
    (swapList ps).symm = swapList ps := by
  ext1 x
  rw [Equiv.symm_apply_eq]
  exact (swapList_involutive hnd x).symm

/-- Two disjoint `swapList` permutations commute. -/
theorem swapList_comm {ps₁ ps₂ : List (Port × Port)}
    (hnd₁ : (pairPorts ps₁).Nodup) (hnd₂ : (pairPorts ps₂).Nodup)
    (hdisj : ∀ x ∈ pairPorts ps₁, x ∉ pairPorts ps₂) (x : Port) :
    swapList ps₁ (swapList ps₂ x) = swapList ps₂ (swapList ps₁ x) := by
  by_cases h1 : x ∈ pairPorts ps₁
  · have h2 : x ∉ pairPorts ps₂ := hdisj x h1
    have h1' : swapList ps₁ x ∈ pairPorts ps₁ := by
      rcases mem_pairPorts_iff.1 h1 with ⟨y, hxy⟩ | ⟨y, hyx⟩
      · rw [swapList_left ps₁ hnd₁ hxy]; exact mem_pairPorts_iff.2 (Or.inr ⟨x, hxy⟩)
      · rw [swapList_right ps₁ hnd₁ hyx]; exact mem_pairPorts_iff.2 (Or.inl ⟨x, hyx⟩)
    rw [swapList_apply_of_not_mem ps₂ h2, swapList_apply_of_not_mem ps₂ (hdisj _ h1')]
  · by_cases h2 : x ∈ pairPorts ps₂
    · have h2' : swapList ps₂ x ∈ pairPorts ps₂ := by
        rcases mem_pairPorts_iff.1 h2 with ⟨y, hxy⟩ | ⟨y, hyx⟩
        · rw [swapList_left ps₂ hnd₂ hxy]; exact mem_pairPorts_iff.2 (Or.inr ⟨x, hxy⟩)
        · rw [swapList_right ps₂ hnd₂ hyx]; exact mem_pairPorts_iff.2 (Or.inl ⟨x, hyx⟩)
      have h2n : swapList ps₂ x ∉ pairPorts ps₁ := fun hc ↦ hdisj _ hc h2'
      rw [swapList_apply_of_not_mem ps₁ h1, swapList_apply_of_not_mem ps₁ h2n]
    · rw [swapList_apply_of_not_mem ps₁ h1, swapList_apply_of_not_mem ps₂ h2,
        swapList_apply_of_not_mem ps₁ h1]

theorem conjWiring_unionWiring_of_fix {S₁ : Finset Port} {m₁ m₂ : Port → Port} {l : ℕ}
    {τ : Equiv.Perm Port} (hw₁ : IsWiring S₁ m₁) (hfix : ∀ x ∈ S₁, τ x = x) :
    conjWiring τ (unionWiring S₁ m₁ m₂, l) =
      (unionWiring S₁ m₁ (conjWiring τ (m₂, l)).1, l) := by
  simp only [conjWiring, Prod.mk.injEq, and_true]
  funext x
  simp only [unionWiring]
  by_cases hx : x ∈ S₁
  · have hsym : τ.symm x = x := by rw [Equiv.symm_apply_eq]; exact (hfix x hx).symm
    have hmx : m₁ x ∈ S₁ := (hw₁.2.1 x hx).2
    simp [hx, hsym, hfix _ hmx]
  · have hsym : τ.symm x ∉ S₁ := by
      intro hc
      have heq : x = τ.symm x := by
        have h := hfix _ hc
        rwa [Equiv.apply_symm_apply] at h
      exact hx (heq ▸ hc)
    simp [hx, hsym]

/-- Build a wiring function from a list of disjoint undirected port pairs. -/
@[expose] def listWiring : List (Port × Port) → Port → Port
  | [] => id
  | (p, q) :: rest => fun x ↦ if x = p then q else if x = q then p else listWiring rest x

theorem isWiring_listWiring : ∀ (ws : List (Port × Port)),
    (pairPorts ws).Nodup → IsWiring (pairPorts ws).toFinset (listWiring ws)
  | [], _ => by
    refine ⟨fun _ ↦ rfl, ?_, fun _ _ ↦ rfl⟩
    intro p hp; simp [pairPorts] at hp
  | (p, q) :: rest, hnd => by
    simp only [pairPorts, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hpq, hp_r⟩, hq_r, hnd_r⟩ := hnd
    obtain ⟨hi, hl, hd⟩ := isWiring_listWiring rest hnd_r
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases hxp : x = p
      · subst hxp; simp [listWiring, Ne.symm hpq]
      · by_cases hxq : x = q
        · subst hxq; simp [listWiring]
        · simp only [listWiring, hxp, hxq, ↓reduceIte]
          by_cases hxr : x ∈ pairPorts rest
          · have hm := (hl x (List.mem_toFinset.2 hxr)).2
            have hmp : listWiring rest x ≠ p := fun h ↦ hp_r (List.mem_toFinset.1 (h ▸ hm))
            have hmq : listWiring rest x ≠ q := fun h ↦ hq_r (List.mem_toFinset.1 (h ▸ hm))
            simp [hmp, hmq, hi x]
          · have hfx := hd x (by simpa using hxr)
            simp [hfx, hxp, hxq]
    · intro x hx
      simp only [pairPorts, List.toFinset_cons, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxr
      · exact ⟨by simp [listWiring, Ne.symm hpq], by simp [listWiring, pairPorts]⟩
      · exact ⟨by simp [listWiring, Ne.symm hpq, hpq], by simp [listWiring, pairPorts, Ne.symm hpq]⟩
      · have hxp : x ≠ p := fun h ↦ hp_r (List.mem_toFinset.1 (h ▸ hxr))
        have hxq : x ≠ q := fun h ↦ hq_r (List.mem_toFinset.1 (h ▸ hxr))
        simp only [listWiring, hxp, hxq, ↓reduceIte]
        exact ⟨(hl x hxr).1, by simp [pairPorts, (hl x hxr).2]⟩
    · intro x hx
      simp only [pairPorts, List.toFinset_cons, Finset.mem_insert, not_or] at hx
      simp [listWiring, hx.1, hx.2.1, hd x hx.2.2]

theorem listWiring_left : ∀ (ws : List (Port × Port)) {p q : Port},
    (pairPorts ws).Nodup → (p, q) ∈ ws → listWiring ws p = q
  | [], _, _, _, h => by cases h
  | (a, b) :: rest, p, q, hnd, hmem => by
    simp only [pairPorts, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨_, ha_r⟩, hb_r, hnd_r⟩ := hnd
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · simp [listWiring]
    · have hp_r : p ∈ pairPorts rest := mem_pairPorts_iff.2 (Or.inl ⟨q, hmem'⟩)
      have hpa : p ≠ a := fun h ↦ ha_r (h ▸ hp_r)
      have hpb : p ≠ b := fun h ↦ hb_r (h ▸ hp_r)
      simp only [listWiring, hpa, hpb, ↓reduceIte]
      exact listWiring_left rest hnd_r hmem'

theorem listWiring_right : ∀ (ws : List (Port × Port)) {p q : Port},
    (pairPorts ws).Nodup → (p, q) ∈ ws → listWiring ws q = p
  | [], _, _, _, h => by cases h
  | (a, b) :: rest, p, q, hnd, hmem => by
    simp only [pairPorts, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hab, ha_r⟩, hb_r, hnd_r⟩ := hnd
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · simp [listWiring, Ne.symm hab]
    · have hq_r : q ∈ pairPorts rest := mem_pairPorts_iff.2 (Or.inr ⟨p, hmem'⟩)
      have hqa : q ≠ a := fun h ↦ ha_r (h ▸ hq_r)
      have hqb : q ≠ b := fun h ↦ hb_r (h ▸ hq_r)
      simp only [listWiring, hqa, hqb, ↓reduceIte]
      exact listWiring_right rest hnd_r hmem'

end WiringEngine

section WiringAPI

variable {Var : Type u}

/-- Port count of `.root`. -/
@[simp] theorem AgentKind.numPorts_root : (AgentKind.root : AgentKind Var).numPorts = 1 := rfl

/-- Port count of `.fvar x`. -/
@[simp] theorem AgentKind.numPorts_fvar (x : Var) : (AgentKind.fvar x).numPorts = 1 := rfl

/-- Port count of `.fan`. -/
@[simp] theorem AgentKind.numPorts_fan : (AgentKind.fan : AgentKind Var).numPorts = 3 := rfl

/-- Port count of `.eraser`. -/
@[simp] theorem AgentKind.numPorts_eraser : (AgentKind.eraser : AgentKind Var).numPorts = 1 := rfl

/-- Port count of `.replicator l ds`. -/
@[simp] theorem AgentKind.numPorts_replicator (l : ℕ) (ds : List ℤ) :
    (AgentKind.replicator l ds : AgentKind Var).numPorts = ds.length + 1 := rfl

/-- `.root` is not an active interaction agent. -/
@[simp] theorem AgentKind.isAgent_root : (AgentKind.root : AgentKind Var).isAgent = false := rfl

/-- `.fvar x` is not an active interaction agent. -/
@[simp] theorem AgentKind.isAgent_fvar (x : Var) : (AgentKind.fvar x).isAgent = false := rfl

/-- `.fan` is an active interaction agent. -/
@[simp] theorem AgentKind.isAgent_fan : (AgentKind.fan : AgentKind Var).isAgent = true := rfl

/-- `.eraser` is an active interaction agent. -/
@[simp] theorem AgentKind.isAgent_eraser : (AgentKind.eraser : AgentKind Var).isAgent = true := rfl

/-- `.replicator l ds` is an active interaction agent. -/
@[simp] theorem AgentKind.isAgent_replicator (l : ℕ) (ds : List ℤ) :
    (AgentKind.replicator l ds : AgentKind Var).isAgent = true := rfl

/-- Subsystem membership for `.root`. -/
@[simp] theorem inSystemKind_root (S : Calculus) :
    InSystemKind S (AgentKind.root : AgentKind Var) ↔ True := Iff.rfl

/-- Subsystem membership for `.fvar x`. -/
@[simp] theorem inSystemKind_fvar (S : Calculus) (x : Var) :
    InSystemKind S (AgentKind.fvar x) ↔ True := Iff.rfl

/-- Subsystem membership for `.fan`. -/
@[simp] theorem inSystemKind_fan (S : Calculus) :
    InSystemKind S (AgentKind.fan : AgentKind Var) ↔ True := Iff.rfl

/-- Subsystem membership for `.eraser`. -/
theorem inSystemKind_eraser_iff (S : Calculus) :
    InSystemKind S (AgentKind.eraser : AgentKind Var) ↔ S = .A ∨ S = .K := Iff.rfl

/-- Subsystem membership for `.replicator l ds`. -/
theorem inSystemKind_replicator_iff (S : Calculus) (l : ℕ) (ds : List ℤ) :
    InSystemKind S (AgentKind.replicator l ds : AgentKind Var) ↔ S = .I ∨ S = .K := Iff.rfl

/-- Characterization of `DeltaNet.livePort`. -/
theorem DeltaNet.livePort_iff (N : DeltaNet Var) (p : Port) :
    N.livePort p ↔ p.1 ∈ N.nodes ∧ p.2 < (N.kind p.1).numPorts := Iff.rfl

/-- Forward map of `NetIso.symm`. -/
@[simp] theorem NetIso.symm_toFun {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂) :
    e.symm.toFun = e.invFun := rfl

/-- Inverse map of `NetIso.symm`. -/
@[simp] theorem NetIso.symm_invFun {N₁ N₂ : DeltaNet Var} (e : NetIso N₁ N₂) :
    e.symm.invFun = e.toFun := rfl

/-- Pointwise evaluation of `unwireOne`. -/
theorem unwireOne_eval (p q : Port) (m : Port → Port) (x : Port) :
    unwireOne p q m x = if x = p ∨ x = q then x else m x := rfl

/-- Wiring component of `glueOne`. -/
theorem glueOne_fst_eval (p q : Port) (s : (Port → Port) × ℕ) (x : Port) :
    (glueOne p q s).1 x =
      if s.1 p = q then (if x = p ∨ x = q then x else s.1 x)
      else if x = p ∨ x = q then x
        else if x = s.1 p then s.1 q else if x = s.1 q then s.1 p else s.1 x := by
  by_cases h : s.1 p = q <;> simp [glueOne, h]

/-- Loop-count component of `glueOne`. -/
theorem glueOne_snd_eval (p q : Port) (s : (Port → Port) × ℕ) :
    (glueOne p q s).2 = if s.1 p = q then s.2 + 1 else s.2 := by
  by_cases h : s.1 p = q <;> simp [glueOne, h]

/-- Wiring component of `conjWiring`. -/
@[simp] theorem conjWiring_fst (τ : Equiv.Perm Port) (s : (Port → Port) × ℕ) (x : Port) :
    (conjWiring τ s).1 x = τ (s.1 (τ.symm x)) := rfl

/-- Loop-count component of `conjWiring`. -/
@[simp] theorem conjWiring_snd (τ : Equiv.Perm Port) (s : (Port → Port) × ℕ) :
    (conjWiring τ s).2 = s.2 := rfl

/-- `glueList` on the empty list. -/
@[simp] theorem glueList_nil (s : (Port → Port) × ℕ) : glueList [] s = s := rfl

/-- `glueList` on a cons pair. -/
@[simp] theorem glueList_cons (p q : Port) (rest : List (Port × Port)) (s : (Port → Port) × ℕ) :
    glueList ((p, q) :: rest) s = glueList rest (glueOne p q s) := rfl

/-- `pairPorts` on the empty list. -/
@[simp] theorem pairPorts_nil : pairPorts [] = [] := rfl

/-- `pairPorts` on a cons pair. -/
@[simp] theorem pairPorts_cons (p q : Port) (rest : List (Port × Port)) :
    pairPorts ((p, q) :: rest) = p :: q :: pairPorts rest := rfl

/-- Pointwise evaluation of `unionWiring`. -/
theorem unionWiring_eval (S₁ : Finset Port) (m₁ m₂ : Port → Port) (x : Port) :
    unionWiring S₁ m₁ m₂ x = if x ∈ S₁ then m₁ x else m₂ x := rfl

/-- `swapList` on the empty list. -/
@[simp] theorem swapList_nil : swapList [] = Equiv.refl Port := rfl

/-- `swapList` on a cons pair. -/
@[simp] theorem swapList_cons (a b : Port) (rest : List (Port × Port)) :
    swapList ((a, b) :: rest) = (Equiv.swap a b).trans (swapList rest) := rfl

/-- `listWiring` on the empty list. -/
@[simp] theorem listWiring_nil (x : Port) : listWiring [] x = x := rfl

/-- `listWiring` on a cons pair. -/
@[simp] theorem listWiring_cons (p q : Port) (rest : List (Port × Port)) (x : Port) :
    listWiring ((p, q) :: rest) x = if x = p then q else if x = q then p else listWiring rest x :=
  rfl

end WiringAPI

end Papers.arxiv_2505_20314
