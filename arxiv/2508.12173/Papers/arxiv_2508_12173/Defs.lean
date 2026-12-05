module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suyash Gupta, Dakai Kang, Dahlia Malkhi,
   Mohammad Sadoghi, "Carry the Tail in Consensus Protocols", arXiv:2508.12173,
   https://arxiv.org/abs/2508.12173. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems
public import CslibFrontier.Computability.Distributed.PartialSynchrony.Basic
public import CslibFrontier.Computability.Distributed.RoundRobin
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Carry-the-Tail Protocol Definitions and Inductive Invariants

This module defines the core mathematical model of the **Carry-the-Tail** streamlined BFT
consensus protocol from Gupta, Kang, Malkhi, and Sadoghi, *"Carry the Tail in Consensus
Protocols"* (`arXiv:2508.12173`, compiled full version `main.tex`).

We reuse upstream `CslibFrontier` distributed-consensus infrastructure:
* `Cslib.Distributed.PartialSynchrony.quorum_inter_notMem` and `IsGST`,
* `Cslib.Distributed.ByzantineQuorum.thresholdQuorums` and
  `isThresholdDisseminationQuorumSystem_thresholdQuorums_sub`,
* `Cslib.Distributed.rotatingCoordinator`.

## Main definitions

* `Papers.arxiv_2508_12173.quorumSize`: Byzantine quorum threshold `Fintype.card P - f`
  (equal to `2 * f + 1` when `Fintype.card P = 3 * f + 1`).
* `Papers.arxiv_2508_12173.EmptyCert`, `Block`: concrete inductive block tree carrying
  views, payloads, quorum-certified ancestors (`B.qc`), full reinstated blocks
  (`B.reinstated`), and attached empty-certificates (`main.tex:337, 358-362, 702-707`).
* `Papers.arxiv_2508_12173.Block.Extends`, `Block.Conflicts`, `Block.height`, `Block.chain`:
  tree extension partial order `⪰`, conflict relation, ledger height, and ledger prefix.
* `Papers.arxiv_2508_12173.CarryMsg`, `HasValidQC`, `EmptyCert.ValidIn`, `Block.CarryValidIn`:
  ideal-authentication network messages, quorum/empty certificates, and the recursive Carry Rule
  (`main.tex:348-349, 700-718`).
* `Papers.arxiv_2508_12173.ReplicaState`, `CarryState`, `CarryStep`, `CarryReachable`:
  view-by-view operational transition system for Carry-the-Tail (`main.tex:607-697, 724-757`).
* `Papers.arxiv_2508_12173.IsRhoIsolated`, `ViewTrace`, `SatisfiesLiveness`: formalizations
  of Definition 1 (`ρ`-tail-resilience) and Definition 2 (Liveness).

## Main results

* Structural block-tree theorems (`Block.extends_antisymm`, `Block.extends_linear_of_common`,
  `Block.eq_of_not_conflicts_of_height_eq`, `Block.chain_getElem?_of_extends`).
* `Papers.arxiv_2508_12173.CarryInv` and `CarryReachable.inv`: full inductive invariants of
  reachable Carry-the-Tail configurations under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_12173

open Finset
open Cslib.Distributed
open Cslib.Distributed.PartialSynchrony
open Cslib.Distributed.ByzantineQuorum

/-! ### Quorum threshold and intersection -/

/-- Byzantine quorum size `|P| - f`, matching `thresholdQuorums P (Fintype.card P - f)` and
equaling `2 * f + 1` when `|P| = 3 * f + 1` (`main.tex:303, 348, 1169`). -/
@[expose] def quorumSize (P : Type*) [Fintype P] (f : ℕ) : ℕ :=
  Fintype.card P - f

/-- When `|P| = 3 * f + 1`, `quorumSize P f` equals `2 * f + 1`. -/
theorem quorumSize_eq_two_mul_add_one {P : Type*} [Fintype P] {f : ℕ}
    (hn : Fintype.card P = 3 * f + 1) : quorumSize P f = 2 * f + 1 := by
  unfold quorumSize
  omega

/-- Whenever `|F| ≤ f`, the honest complement `Finset.univ \ F` forms a quorum of size at least
`quorumSize P f`. -/
theorem quorumSize_le_card_honest {P : Type*} [Fintype P] [DecidableEq P] {f : ℕ}
    {F : Finset P} (hF : F.card ≤ f) : quorumSize P f ≤ (Finset.univ \ F).card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  unfold quorumSize
  omega

/-- A set of size at least `quorumSize P f` belongs to the upstream Byzantine dissemination
quorum system `thresholdQuorums P (quorumSize P f)`. -/
theorem mem_thresholdQuorums_quorumSize {P : Type*} [Fintype P] {f : ℕ} {S : Finset P} :
    S ∈ (thresholdQuorums P (quorumSize P f)).quorums ↔ quorumSize P f ≤ S.card :=
  mem_thresholdQuorums_iff

/-- Under `3 * f + 1 ≤ |P|`, `thresholdQuorums P (quorumSize P f)` is a threshold dissemination
quorum system in the sense of `Cslib.Distributed.ByzantineQuorum`. -/
theorem isDisseminationQuorumSystem_quorumSize {P : Type*} [Fintype P] [DecidableEq P] {f : ℕ}
    (hn : 3 * f + 1 ≤ Fintype.card P) :
    (thresholdQuorums P (quorumSize P f)).IsThresholdDisseminationQuorumSystem f :=
  isThresholdDisseminationQuorumSystem_thresholdQuorums_sub (by omega)

/-- Any two quorums of size at least `quorumSize P f` intersect in at least one honest replica
(`∉ F`) when `3 * f + 1 ≤ |P|` and `|F| ≤ f` (`main.tex:1131-1133`). -/
theorem quorum_inter_honest {P : Type*} [Fintype P] [DecidableEq P] {f : ℕ}
    {F S₁ S₂ : Finset P} (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hS₁ : quorumSize P f ≤ S₁.card) (hS₂ : quorumSize P f ≤ S₂.card) :
    ∃ p ∈ S₁ ∩ S₂, p ∉ F := by
  apply quorum_inter_notMem
  unfold quorumSize at hS₁ hS₂
  omega

/-- Any quorum `S` of size at least `quorumSize P f` contains at least `f + 1` honest replicas
when `3 * f + 1 ≤ |P|` and `|F| ≤ f`. -/
theorem card_honest_of_quorum {P : Type*} [Fintype P] [DecidableEq P] {f : ℕ}
    {F S : Finset P} (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hS : quorumSize P f ≤ S.card) : f + 1 ≤ (S \ F).card := by
  have hsub : S.card ≤ (S \ F).card + F.card := by
    have := Finset.card_sdiff_add_card_inter S F
    have hinter : (S ∩ F).card ≤ F.card := Finset.card_le_card Finset.inter_subset_right
    omega
  unfold quorumSize at hS
  omega

/-- Any set of at least `f + 1` honest replicas (`⊆ univ \ F`) intersects every quorum of size
at least `quorumSize P f` in an honest replica (`main.tex:784, 813-818`). -/
theorem honest_subset_inter_quorum {P : Type*} [Fintype P] [DecidableEq P] {f : ℕ}
    {F H S : Finset P} (hHF : ∀ p ∈ H, p ∉ F) (hH : f + 1 ≤ H.card)
    (hS : quorumSize P f ≤ S.card) : ∃ p ∈ H ∩ S, p ∉ F := by
  have hiu := Finset.card_union_add_card_inter H S
  have hu : (H ∪ S).card ≤ Fintype.card P := Finset.card_le_univ _
  unfold quorumSize at hS
  have hpos : 0 < (H ∩ S).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, hp, hHF p (Finset.mem_of_mem_inter_left hp)⟩

/-- Any quorum of size at least `quorumSize P f` contains at least one honest replica
when `3 * f + 1 ≤ |P|` and `|F| ≤ f`. -/
theorem quorum_has_honest {P : Type*} [Fintype P] {f : ℕ}
    {F S : Finset P} (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hS : quorumSize P f ≤ S.card) : ∃ p ∈ S, p ∉ F := by
  classical
  obtain ⟨p, hp, hnot⟩ := quorum_inter_honest hn hF hS hS
  exact ⟨p, Finset.mem_of_mem_inter_left hp, hnot⟩

/-! ### Empty certificates and inductive block tree -/

/-- An empty-view certificate aggregating signature shares on `empty(view)` from `signers`
(`main.tex:209, 706`). -/
@[ext]
structure EmptyCert (P : Type*) where
  /-- View number certified as empty. -/
  view : ℕ
  /-- Replicas contributing signature shares on `empty(view)`. -/
  signers : Finset P

/-- A block in the Carry-the-Tail protocol (`main.tex:337, 358-362, 702-707`).
`genesis` is the root block at view `0`; `direct` directly extends a certified predecessor
`qcBlock` (`B.reinstated = none`); `reinstatedBlock` additionally embeds a full uncertified
reinstated tail `reinstated` (`B.reinstated = some r`). -/
inductive Block (P V : Type*) where
  /-- The pre-certified genesis block at view `0`. -/
  | genesis
  /-- A proposed block extending `qcBlock` directly (no reinstated block). -/
  | direct (view : ℕ) (payload : V) (qcBlock : Block P V) (qcVoters : Finset P)
      (emptyCerts : List (EmptyCert P))
  /-- A proposed block extending `qcBlock` and reinstating `reinstated` in full. -/
  | reinstatedBlock (view : ℕ) (payload : V) (qcBlock : Block P V) (qcVoters : Finset P)
      (reinstated : Block P V) (emptyCerts : List (EmptyCert P))

namespace Block

variable {P V : Type*}

/-- View number `view(B)` of block `B` (`0` for `genesis`; `main.tex:337`). -/
@[expose] def view : Block P V → ℕ
  | .genesis => 0
  | .direct v _ _ _ _ => v
  | .reinstatedBlock v _ _ _ _ _ => v

/-- Certified predecessor block referenced by `B.qc` (`genesis` for `genesis`). -/
@[expose] def qcBlock : Block P V → Block P V
  | .genesis => .genesis
  | .direct _ _ q _ _ => q
  | .reinstatedBlock _ _ q _ _ _ => q

/-- Quorum voters supporting `B.qc` (`∅` for `genesis`). -/
@[expose] def qcVoters : Block P V → Finset P
  | .genesis => ∅
  | .direct _ _ _ vs _ => vs
  | .reinstatedBlock _ _ _ vs _ _ => vs

/-- Optional reinstated block `B.reinstated` (`main.tex:360, 705`). -/
@[expose] def reinstated : Block P V → Option (Block P V)
  | .genesis => none
  | .direct _ _ _ _ _ => none
  | .reinstatedBlock _ _ _ _ r _ => some r

/-- Empty-view certificates directly attached to `B`. -/
@[expose] def emptyCerts : Block P V → List (EmptyCert P)
  | .genesis => []
  | .direct _ _ _ _ ecs => ecs
  | .reinstatedBlock _ _ _ _ _ ecs => ecs

/-- Immediate chain parent of `B`: `B.reinstated` if present, otherwise `B.qcBlock`
(`none` for `genesis`; `main.tex:359-361`). -/
@[expose] def parent : Block P V → Option (Block P V)
  | .genesis => none
  | .direct _ _ q _ _ => some q
  | .reinstatedBlock _ _ _ _ r _ => some r

/-- Ledger height (position `k` in the committed chain, `0` for `genesis`; `main.tex:1170`). -/
@[expose] def height : Block P V → ℕ
  | .genesis => 0
  | .direct _ _ q _ _ => q.height + 1
  | .reinstatedBlock _ _ _ _ r _ => r.height + 1

/-- Committed ledger prefix ending at `B`, ordered from `genesis` to `B`. -/
@[expose] def chain : Block P V → List (Block P V)
  | .genesis => [.genesis]
  | b@(.direct _ _ q _ _) => q.chain ++ [b]
  | b@(.reinstatedBlock _ _ _ _ r _) => r.chain ++ [b]

/-- All empty-certificates attached to `B` or recursively embedded in its chain of reinstated
blocks (`main.tex:706`). -/
@[expose] def allEmptyCerts : Block P V → List (EmptyCert P)
  | .genesis => []
  | .direct _ _ _ _ ecs => ecs
  | .reinstatedBlock _ _ _ _ r ecs => ecs ++ r.allEmptyCerts

/-- Transitive block extension relation `b ⪰ a` (`main.tex:361`), defined as the
reflexive-transitive closure of the immediate parent link. -/
@[expose] def Extends (b a : Block P V) : Prop :=
  Relation.ReflTransGen (fun x y => x.parent = some y) b a

/-- Two blocks conflict when neither extends the other (`main.tex:356, 1156`). -/
@[expose] def Conflicts (a b : Block P V) : Prop :=
  ¬ a.Extends b ∧ ¬ b.Extends a

@[simp] theorem view_genesis : (Block.genesis : Block P V).view = 0 := rfl

@[simp] theorem view_direct (v : ℕ) (tx : V) (q : Block P V) (vs : Finset P)
    (ecs : List (EmptyCert P)) : (Block.direct v tx q vs ecs).view = v := rfl

@[simp] theorem view_reinstatedBlock (v : ℕ) (tx : V) (q : Block P V) (vs : Finset P)
    (r : Block P V) (ecs : List (EmptyCert P)) :
    (Block.reinstatedBlock v tx q vs r ecs).view = v := rfl

@[simp] theorem qcBlock_direct (v : ℕ) (tx : V) (q : Block P V) (vs : Finset P)
    (ecs : List (EmptyCert P)) : (Block.direct v tx q vs ecs).qcBlock = q := rfl

@[simp] theorem qcBlock_reinstatedBlock (v : ℕ) (tx : V) (q : Block P V) (vs : Finset P)
    (r : Block P V) (ecs : List (EmptyCert P)) :
    (Block.reinstatedBlock v tx q vs r ecs).qcBlock = q := rfl

@[simp] theorem height_genesis : (Block.genesis : Block P V).height = 0 := rfl

@[simp] theorem height_direct (v : ℕ) (tx : V) (q : Block P V) (vs : Finset P)
    (ecs : List (EmptyCert P)) : (Block.direct v tx q vs ecs).height = q.height + 1 := rfl

@[simp] theorem height_reinstatedBlock (v : ℕ) (tx : V) (q : Block P V) (vs : Finset P)
    (r : Block P V) (ecs : List (EmptyCert P)) :
    (Block.reinstatedBlock v tx q vs r ecs).height = r.height + 1 := rfl

@[simp] theorem parent_direct (v : ℕ) (tx : V) (q : Block P V) (vs : Finset P)
    (ecs : List (EmptyCert P)) : (Block.direct v tx q vs ecs).parent = some q := rfl

@[simp] theorem parent_reinstatedBlock (v : ℕ) (tx : V) (q : Block P V) (vs : Finset P)
    (r : Block P V) (ecs : List (EmptyCert P)) :
    (Block.reinstatedBlock v tx q vs r ecs).parent = some r := rfl

@[simp] theorem allEmptyCerts_direct (v : ℕ) (tx : V) (q : Block P V) (vs : Finset P)
    (ecs : List (EmptyCert P)) : (Block.direct v tx q vs ecs).allEmptyCerts = ecs := rfl

/-- If `p` is the immediate parent of `b`, then `b.height = p.height + 1`. -/
theorem height_eq_succ_of_parent {b p : Block P V} (hp : b.parent = some p) :
    b.height = p.height + 1 := by
  cases b with
  | genesis => simp [parent] at hp
  | direct _ _ _ _ _ => cases hp; rfl
  | reinstatedBlock _ _ _ _ _ _ => cases hp; rfl

/-- Every block extends itself. -/
theorem extends_refl (b : Block P V) : b.Extends b :=
  Relation.ReflTransGen.refl

/-- Extension is transitive. -/
theorem extends_trans {a b c : Block P V} (hab : a.Extends b) (hbc : b.Extends c) :
    a.Extends c :=
  Relation.ReflTransGen.trans hab hbc

/-- A block extends its immediate parent. -/
theorem extends_of_parent {b p : Block P V} (hp : b.parent = some p) : b.Extends p :=
  Relation.ReflTransGen.single hp

/-- If `b` extends `a`, then `a.height ≤ b.height`. -/
theorem height_le_of_extends {b a : Block P V} (h : b.Extends a) : a.height ≤ b.height := by
  induction h with
  | refl => exact le_rfl
  | @tail c d _ hcd ih =>
    have hsucc := height_eq_succ_of_parent hcd
    omega

/-- If `b` strictly extends `a` (`b ≠ a`), then `a.height < b.height`. -/
theorem height_lt_of_extends_of_ne {b a : Block P V} (h : b.Extends a) (hne : b ≠ a) :
    a.height < b.height := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | @head c d hcd hda _ =>
    have hsucc := height_eq_succ_of_parent hcd
    have hle := height_le_of_extends hda
    omega

/-- Extension is antisymmetric on the block tree. -/
theorem extends_antisymm {a b : Block P V} (hab : a.Extends b) (hba : b.Extends a) : a = b := by
  by_contra hne
  have h1 := height_lt_of_extends_of_ne hab hne
  have h2 := height_lt_of_extends_of_ne hba (Ne.symm hne)
  omega

/-- Because every block has at most one parent, any two ancestors of a common block `c` are
comparable under `Extends` (ancestor linearity). -/
theorem extends_linear_of_common {c a b : Block P V} (hca : c.Extends a) (hcb : c.Extends b) :
    a.Extends b ∨ b.Extends a := by
  induction hca using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl hcb
  | @head x y hxy hya ih =>
    cases hcb using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inr (Relation.ReflTransGen.head hxy hya)
    | @head x' z hxz hzb =>
      have hyz : y = z := Option.some.inj (hxy.symm.trans hxz)
      subst hyz
      exact ih hzb

/-- Non-conflicting blocks at the same ledger height are identical (`main.tex:1179-1185`). -/
theorem eq_of_not_conflicts_of_height_eq {a b : Block P V}
    (hnc : ¬ a.Conflicts b) (hh : a.height = b.height) : a = b := by
  have hcomp : a.Extends b ∨ b.Extends a := by
    by_contra h
    push Not at h
    exact hnc h
  rcases hcomp with hab | hba
  · by_contra hne
    have := height_lt_of_extends_of_ne hab hne
    omega
  · by_contra hne
    have := height_lt_of_extends_of_ne hba (Ne.symm hne)
    omega

/-- The ledger chain ending at `b` has length `b.height + 1`. -/
theorem chain_length (b : Block P V) : b.chain.length = b.height + 1 := by
  induction b with
  | genesis => rfl
  | direct v tx q vs ecs ihq =>
    simp only [chain, height, List.length_append, List.length_singleton, ihq]
  | reinstatedBlock v tx q vs r ecs _ ihr =>
    simp only [chain, height, List.length_append, List.length_singleton, ihr]

/-- Every block sits at index `b.height` in its own ledger chain `b.chain`. -/
theorem chain_getElem?_height (b : Block P V) : b.chain[b.height]? = some b := by
  cases b with
  | genesis => rfl
  | direct v tx q vs ecs =>
    simp only [chain, height]
    rw [List.getElem?_append_right (by rw [chain_length])]
    rw [chain_length]
    simp
  | reinstatedBlock v tx q vs r ecs =>
    simp only [chain, height]
    rw [List.getElem?_append_right (by rw [chain_length])]
    rw [chain_length]
    simp

/-- If `p` is the parent of `b`, then `p.chain` is a prefix of `b.chain`. -/
theorem chain_prefix_of_parent {b p : Block P V} (hp : b.parent = some p) :
    p.chain <+: b.chain := by
  cases b with
  | genesis => simp [parent] at hp
  | direct v tx q vs ecs =>
    simp only [parent, Option.some.injEq] at hp
    subst hp
    exact ⟨[Block.direct v tx q vs ecs], rfl⟩
  | reinstatedBlock v tx q vs r ecs =>
    simp only [parent, Option.some.injEq] at hp
    subst hp
    exact ⟨[Block.reinstatedBlock v tx q vs r ecs], rfl⟩

/-- If `b` extends `a`, then `a.chain` is a prefix of `b.chain`. -/
theorem chain_prefix_of_extends {b a : Block P V} (h : b.Extends a) :
    a.chain <+: b.chain := by
  induction h with
  | refl => exact List.prefix_refl _
  | @tail c d _ hcd ih => exact (chain_prefix_of_parent hcd).trans ih

/-- If `b` extends `a`, then `a` appears at ledger position `a.height` in `b.chain`. -/
theorem chain_getElem?_of_extends {b a : Block P V} (h : b.Extends a) :
    b.chain[a.height]? = some a := by
  obtain ⟨rest, hrest⟩ := chain_prefix_of_extends h
  rw [← hrest, List.getElem?_append_left (by rw [chain_length]; omega)]
  exact chain_getElem?_height a

/-- Every entry `b.chain[k]? = some a` satisfies `b.Extends a` and `a.height = k`. -/
theorem extends_and_height_of_chain_getElem? {b a : Block P V} {k : ℕ}
    (hk : b.chain[k]? = some a) : b.Extends a ∧ a.height = k := by
  induction b generalizing k with
  | genesis =>
    cases k with
    | zero =>
      simp only [chain, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨extends_refl _, rfl⟩
    | succ k' => simp [chain] at hk
  | direct v tx q vs ecs ihq =>
    simp only [chain] at hk
    by_cases hlt : k < q.chain.length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨hext, hh⟩ := ihq hk
      exact ⟨extends_trans (extends_of_parent rfl) hext, hh⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hk
      have hlen := chain_length q
      cases hdiff : k - q.chain.length with
      | zero =>
        rw [hdiff] at hk
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        refine ⟨extends_refl _, ?_⟩
        simp only [height]
        omega
      | succ m =>
        rw [hdiff] at hk
        simp at hk
  | reinstatedBlock v tx q vs r ecs _ ihr =>
    simp only [chain] at hk
    by_cases hlt : k < r.chain.length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨hext, hh⟩ := ihr hk
      exact ⟨extends_trans (extends_of_parent rfl) hext, hh⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hk
      have hlen := chain_length r
      cases hdiff : k - r.chain.length with
      | zero =>
        rw [hdiff] at hk
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        refine ⟨extends_refl _, ?_⟩
        simp only [height]
        omega
      | succ m =>
        rw [hdiff] at hk
        simp at hk

end Block

/-! ### Authenticated messages, QCs, and the Carry Rule -/

/-- Authenticated messages transmitted on the network in Carry-the-Tail
(`main.tex:428-434, 732-751`). -/
inductive CarryMsg (P V : Type*) where
  /-- Proposal of block `b`, signed by `leader b.view`. -/
  | proposal (b : Block P V)
  /-- Threshold vote signature-share on block `b`, signed by `sender`. -/
  | vote (b : Block P V) (sender : P)
  /-- Threshold empty-view signature-share `empty(view)`, signed by `sender`. -/
  | emptyShare (view : ℕ) (sender : P)
  /-- `NEW-VIEW` handover message for `targetView` signed by `sender`, carrying its `lock`
  certificate, voted blocks from the past `ρ` views, and abstained empty views from the past
  `ρ` views (`main.tex:735-740`). -/
  | newView (targetView : ℕ) (sender : P) (lock : Block P V) (lockVoters : Finset P)
      (recentVotes : List (Block P V)) (recentEmpties : List ℕ)

/-- Authenticated signer identity of a `CarryMsg` under leader schedule `leader`. -/
@[expose] def CarryMsg.signer {P V : Type*} (leader : ℕ → P) : CarryMsg P V → P
  | .proposal b => leader b.view
  | .vote _ s => s
  | .emptyShare _ s => s
  | .newView _ s _ _ _ _ => s

/-- Signer of a proposal message is the leader of the block's view. -/
@[simp] theorem CarryMsg.signer_proposal {P V : Type*} (leader : ℕ → P) (b : Block P V) :
    (CarryMsg.proposal b).signer leader = leader b.view := rfl

/-- Signer of a vote message is its sender. -/
@[simp] theorem CarryMsg.signer_vote {P V : Type*} (leader : ℕ → P) (b : Block P V) (s : P) :
    (CarryMsg.vote b s).signer leader = s := rfl

/-- Signer of an empty-view share is its sender. -/
@[simp] theorem CarryMsg.signer_emptyShare {P V : Type*} (leader : ℕ → P) (w : ℕ) (s : P) :
    (CarryMsg.emptyShare (V := V) w s).signer leader = s := rfl

/-- Signer of a `NEW-VIEW` message is its sender. -/
@[simp] theorem CarryMsg.signer_newView {P V : Type*} (leader : ℕ → P) (v : ℕ) (s : P)
    (lk : Block P V) (lvs : Finset P) (rvs : List (Block P V)) (res : List ℕ) :
    (CarryMsg.newView v s lk lvs rvs res).signer leader = s := rfl

/-- The list of up to `ρ` positive views immediately preceding `targetView`. -/
@[expose] def recentViews (targetView ρ : ℕ) : List ℕ :=
  (List.range targetView).filter fun w => decide (0 < w ∧ targetView ≤ w + ρ)

/-- Membership characterization of `recentViews`. -/
theorem mem_recentViews_iff {targetView ρ w : ℕ} :
    w ∈ recentViews targetView ρ ↔ 0 < w ∧ w < targetView ∧ targetView ≤ w + ρ := by
  simp only [recentViews, List.mem_filter, List.mem_range, decide_eq_true_eq]
  tauto

/-- `recentViews targetView ρ` has length at most `ρ` (used for Definition 3 linearity). -/
theorem length_recentViews_le (targetView ρ : ℕ) :
    (recentViews targetView ρ).length ≤ ρ := by
  have hnodup : (recentViews targetView ρ).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hsub : (recentViews targetView ρ).toFinset ⊆
      Finset.Ico (targetView - ρ) targetView := by
    intro w hw
    rw [List.mem_toFinset, mem_recentViews_iff] at hw
    rw [Finset.mem_Ico]
    omega
  calc
    (recentViews targetView ρ).toFinset.card
      ≤ (Finset.Ico (targetView - ρ) targetView).card := Finset.card_le_card hsub
    _ = targetView - (targetView - ρ) := Nat.card_Ico _ _
    _ ≤ ρ := by omega

/-- Valid Quorum Certificate predicate (`main.tex:348-349`): either `b = genesis`, or `b` is a
positive-view proposed block supported by at least `quorumSize P f` vote shares in `net`. -/
@[expose] def HasValidQC {P V : Type*} [Fintype P] (f : ℕ) (net : Set (CarryMsg P V))
    (b : Block P V) (voters : Finset P) : Prop :=
  b = .genesis ∨
    (0 < b.view ∧ CarryMsg.proposal b ∈ net ∧
      quorumSize P f ≤ voters.card ∧ ∀ q ∈ voters, CarryMsg.vote b q ∈ net)

/-- Monotonicity of `HasValidQC` under network growth. -/
theorem HasValidQC.mono {P V : Type*} [Fintype P] {f : ℕ}
    {net₁ net₂ : Set (CarryMsg P V)} (hsub : net₁ ⊆ net₂)
    {b : Block P V} {voters : Finset P} (h : HasValidQC f net₁ b voters) :
    HasValidQC f net₂ b voters := by
  rcases h with rfl | ⟨hv, hp, hcard, hvot⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hv, hsub hp, hcard, fun q hq => hsub (hvot q hq)⟩

/-- Validity of an empty-view certificate over `net` (`main.tex:209, 706`): at least
`quorumSize P f` replicas issued `emptyShare ec.view` in `net`. -/
@[expose] def EmptyCert.ValidIn {P V : Type*} [Fintype P] (f : ℕ)
    (net : Set (CarryMsg P V)) (ec : EmptyCert P) : Prop :=
  quorumSize P f ≤ ec.signers.card ∧
    ∀ q ∈ ec.signers, CarryMsg.emptyShare ec.view q ∈ net

/-- Monotonicity of `EmptyCert.ValidIn` under network growth. -/
theorem EmptyCert.ValidIn.mono {P V : Type*} [Fintype P] {f : ℕ}
    {net₁ net₂ : Set (CarryMsg P V)} (hsub : net₁ ⊆ net₂)
    {ec : EmptyCert P} (h : ec.ValidIn f net₁) : ec.ValidIn f net₂ :=
  ⟨h.1, fun q hq => hsub (h.2 q hq)⟩

/-- Recursive Carry Rule and structural block validity over network `net` with window `ρ`
(`main.tex:700-707`):
* `genesis` is valid;
* a `direct` block carries a valid QC `(qcB, qcV)` with `qcB.view < v` and valid `qcB`;
* a `reinstatedBlock` additionally embeds a proposed, recursively valid `r` with
  `qcB.view < r.view < v` and `r.Extends qcB`;
* whenever `v ≤ qcB.view + ρ`, every view `u` with `qcB.view < u < v` is either extended by
  some ancestor `c` of `b` (`b.Extends c ∧ c.view = u`) or justified by a valid empty
  certificate in `b.allEmptyCerts` (`main.tex:706`). -/
@[expose] def Block.CarryValidIn {P V : Type*} [Fintype P] (f ρ : ℕ)
    (net : Set (CarryMsg P V)) : Block P V → Prop
  | .genesis => True
  | b@(.direct v _ qcB qcV _) =>
      qcB.view < v ∧
      HasValidQC f net qcB qcV ∧
      qcB.CarryValidIn f ρ net ∧
      (v ≤ qcB.view + ρ →
        ∀ u, qcB.view < u → u < v →
          (∃ c, b.Extends c ∧ c.view = u) ∨
          (∃ ec ∈ b.allEmptyCerts, ec.view = u ∧ ec.ValidIn f net))
  | b@(.reinstatedBlock v _ qcB qcV r _) =>
      qcB.view < v ∧
      HasValidQC f net qcB qcV ∧
      qcB.CarryValidIn f ρ net ∧
      CarryMsg.proposal r ∈ net ∧
      qcB.view < r.view ∧
      r.view < v ∧
      r.Extends qcB ∧
      r.CarryValidIn f ρ net ∧
      (v ≤ qcB.view + ρ →
        ∀ u, qcB.view < u → u < v →
          (∃ c, b.Extends c ∧ c.view = u) ∨
          (∃ ec ∈ b.allEmptyCerts, ec.view = u ∧ ec.ValidIn f net))

/-- Monotonicity of `Block.CarryValidIn` under network growth. -/
theorem Block.CarryValidIn.mono {P V : Type*} [Fintype P] {f ρ : ℕ}
    {net₁ net₂ : Set (CarryMsg P V)} (hsub : net₁ ⊆ net₂)
    {b : Block P V} (h : b.CarryValidIn f ρ net₁) : b.CarryValidIn f ρ net₂ := by
  induction b with
  | genesis => trivial
  | direct v tx qcB qcV ecs ihq =>
    obtain ⟨hlt, hqc, hqcv, hjust⟩ := h
    refine ⟨hlt, hqc.mono hsub, ihq hqcv, fun hwin u hlu huv => ?_⟩
    rcases hjust hwin u hlu huv with hanc | ⟨ec, hec, hev, hval⟩
    · exact Or.inl hanc
    · exact Or.inr ⟨ec, hec, hev, hval.mono hsub⟩
  | reinstatedBlock v tx qcB qcV r ecs ihq ihr =>
    obtain ⟨hlt, hqc, hqcv, hpr, h1, h2, hext, hrv, hjust⟩ := h
    refine ⟨hlt, hqc.mono hsub, ihq hqcv, hsub hpr, h1, h2, hext, ihr hrv,
      fun hwin u hlu huv => ?_⟩
    rcases hjust hwin u hlu huv with hanc | ⟨ec, hec, hev, hval⟩
    · exact Or.inl hanc
    · exact Or.inr ⟨ec, hec, hev, hval.mono hsub⟩

/-- Every Carry-valid block extends its `qcBlock` (`main.tex:359-361`). -/
theorem Block.extends_qcBlock_of_carryValid {P V : Type*} [Fintype P] {f ρ : ℕ}
    {net : Set (CarryMsg P V)} {b : Block P V} (h : b.CarryValidIn f ρ net) :
    b.Extends b.qcBlock := by
  cases b with
  | genesis => exact Block.extends_refl _
  | direct _ _ _ _ _ => exact Block.extends_of_parent rfl
  | reinstatedBlock _ _ _ _ _ _ =>
    exact Block.extends_trans (Block.extends_of_parent rfl) h.2.2.2.2.2.2.1

/-- For any Carry-valid block `b` with parent `p`, `p.view < b.view` and `p` is Carry-valid. -/
theorem Block.parent_lt_and_carryValid {P V : Type*} [Fintype P] {f ρ : ℕ}
    {net : Set (CarryMsg P V)} {b p : Block P V}
    (hb : b.CarryValidIn f ρ net) (hp : b.parent = some p) :
    p.view < b.view ∧ p.CarryValidIn f ρ net ∧
      (0 < p.view → CarryMsg.proposal p ∈ net) := by
  cases b with
  | genesis => simp [Block.parent] at hp
  | direct v tx qcB qcV ecs =>
    simp only [Block.parent, Option.some.injEq] at hp
    subst hp
    obtain ⟨hlt, hqc, hqcv, _⟩ := hb
    refine ⟨hlt, hqcv, fun hpos => ?_⟩
    rcases hqc with rfl | ⟨_, hprop, _, _⟩
    · simp at hpos
    · exact hprop
  | reinstatedBlock v tx qcB qcV r ecs =>
    simp only [Block.parent, Option.some.injEq] at hp
    subst hp
    obtain ⟨_, _, _, hpr, _, hrv, _, hrval, _⟩ := hb
    exact ⟨hrv, hrval, fun _ => hpr⟩

/-- Along any extension chain from a Carry-valid block `b` to an ancestor `c`, views are
monotone, `c` is Carry-valid, and if `c ≠ b` and `0 < c.view` then `proposal c ∈ net`. -/
theorem Block.ancestor_carryValid_and_proposal {P V : Type*} [Fintype P] {f ρ : ℕ}
    {net : Set (CarryMsg P V)} {b c : Block P V}
    (hb : b.CarryValidIn f ρ net) (hext : b.Extends c) :
    c.view ≤ b.view ∧ c.CarryValidIn f ρ net ∧
      (c ≠ b → 0 < c.view → CarryMsg.proposal c ∈ net) := by
  induction hext using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨le_rfl, hb, fun hne => (hne rfl).elim⟩
  | @head x y hxy hyc ih =>
    obtain ⟨hylt, hyval, hyprop⟩ := Block.parent_lt_and_carryValid hb hxy
    obtain ⟨hcle, hcval, hcprop⟩ := ih hyval
    refine ⟨le_trans hcle (le_of_lt hylt), hcval, fun _ hcpos => ?_⟩
    by_cases hcy : c = y
    · subst hcy
      exact hyprop hcpos
    · exact hcprop hcy hcpos

/-- Strict view monotonicity along strict ancestors of a Carry-valid block. -/
theorem Block.view_lt_of_extends_of_ne {P V : Type*} [Fintype P] {f ρ : ℕ}
    {net : Set (CarryMsg P V)} {b c : Block P V}
    (hb : b.CarryValidIn f ρ net) (hext : b.Extends c) (hne : c ≠ b) :
    c.view < b.view := by
  cases hext using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | @head x y hxy hyc =>
    obtain ⟨hylt, hyval, _⟩ := Block.parent_lt_and_carryValid hb hxy
    obtain ⟨hcle, _, _⟩ := Block.ancestor_carryValid_and_proposal hyval hyc
    omega

/-- Any Carry-valid non-genesis block has a valid QC for its `qcBlock`, which is Carry-valid
and has strictly smaller view. -/
theorem Block.qc_valid_of_carryValid {P V : Type*} [Fintype P] {f ρ : ℕ}
    {net : Set (CarryMsg P V)} {b : Block P V} (hb : b.CarryValidIn f ρ net) (hpos : 0 < b.view) :
    b.qcBlock.view < b.view ∧ HasValidQC f net b.qcBlock b.qcVoters ∧
      b.qcBlock.CarryValidIn f ρ net := by
  cases b with
  | genesis => simp at hpos
  | direct _ _ _ _ _ => exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  | reinstatedBlock _ _ _ _ _ _ => exact ⟨hb.1, hb.2.1, hb.2.2.1⟩

/-- Carry-Rule justification extraction: for any Carry-valid non-genesis block `b` with
`b.view ≤ b.qcBlock.view + ρ`, every strictly intervening view `u` is either extended by an
ancestor of `b` or certified empty in `b.allEmptyCerts`. -/
theorem Block.carry_justification {P V : Type*} [Fintype P] {f ρ : ℕ}
    {net : Set (CarryMsg P V)} {b : Block P V} (hb : b.CarryValidIn f ρ net)
    (hwin : b.view ≤ b.qcBlock.view + ρ) {u : ℕ}
    (hlu : b.qcBlock.view < u) (huv : u < b.view) :
    (∃ c, b.Extends c ∧ c.view = u) ∨
    (∃ ec ∈ b.allEmptyCerts, ec.view = u ∧ ec.ValidIn f net) := by
  cases b with
  | genesis => simp at huv
  | direct _ _ _ _ _ => exact hb.2.2.2 hwin u hlu huv
  | reinstatedBlock _ _ _ _ _ _ => exact hb.2.2.2.2.2.2.2.2 hwin u hlu huv

/-! ### Replica state, global state, and operational transitions -/

/-- Local operational state of a Carry-the-Tail replica (`main.tex:610-641`). -/
@[ext]
structure ReplicaState (P V : Type*) where
  /-- Current active view (`1` initially, after pre-certified `genesis` view `0`). -/
  currentView : ℕ
  /-- Locked certified block (`genesis` initially). -/
  lock : Block P V
  /-- Voters witnessing `lock`'s QC (`∅` for `genesis`). -/
  lockVoters : Finset P
  /-- Highest block voted for by this replica (`genesis` initially). -/
  highestVote : Block P V
  /-- Block voted for in each view (`none` if the replica did not vote in that view). -/
  votedIn : ℕ → Option (Block P V)
  /-- Views in which this replica exited without voting and emitted an `emptyShare`. -/
  abstained : Set ℕ
  /-- Views in which this replica has already proposed a block as leader. -/
  proposedIn : Set ℕ
  /-- Blocks locally committed by this replica via the Commit Rule. -/
  committed : Set (Block P V)

/-- Global configuration of the Carry-the-Tail protocol. -/
@[ext]
structure CarryState (P V : Type*) where
  /-- Set of authenticated messages transmitted on the network. -/
  network : Set (CarryMsg P V)
  /-- Per-replica local state (authoritative for honest replicas `i ∉ F`). -/
  replicas : P → ReplicaState P V

/-- Initial global configuration with empty network, view `1`, and every replica locked on
the pre-certified `genesis` block at view `0`. -/
@[expose] def initCarryState (P V : Type*) : CarryState P V where
  network := ∅
  replicas _ :=
    { currentView := 1
      lock := .genesis
      lockVoters := ∅
      highestVote := .genesis
      votedIn := fun _ => none
      abstained := ∅
      proposedIn := ∅
      committed := ∅ }

/-- Network of `initCarryState` is empty. -/
@[simp] theorem initCarryState_network (P V : Type*) : (initCarryState P V).network = ∅ := rfl

/-- Every replica starts at view `1` in `initCarryState`. -/
@[simp] theorem initCarryState_currentView (P V : Type*) (p : P) :
    ((initCarryState P V).replicas p).currentView = 1 := rfl

/-- Every replica starts locked on `genesis` in `initCarryState`. -/
@[simp] theorem initCarryState_lock (P V : Type*) (p : P) :
    ((initCarryState P V).replicas p).lock = .genesis := rfl

/-- Voting Rule (`main.tex:647-650, 711-718`): replica `r` accepts proposal `b` over network
`net` when `r.lock.view ≤ b.qcBlock.view` and `b` satisfies the Carry Rule. -/
@[expose] def VotingRule {P V : Type*} [Fintype P] (f ρ : ℕ) (net : Set (CarryMsg P V))
    (r : ReplicaState P V) (b : Block P V) : Prop :=
  r.lock.view ≤ b.qcBlock.view ∧ b.CarryValidIn f ρ net

/-- Resulting global state when honest replica `i` exits its current view `v`, emitting an
`emptyShare` if it abstained in `v`, sending its `NEW-VIEW` message for `v + 1`, and advancing
`currentView` to `v + 1` (`main.tex:632-641, 732-740`). -/
@[expose] def exitViewState {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) (i : P) : CarryState P V :=
  let r := st.replicas i
  let v := r.currentView
  let abstained' := if (r.votedIn v).isNone then insert v r.abstained else r.abstained
  let net₁ := if (r.votedIn v).isNone then
      insert (CarryMsg.emptyShare v i) st.network
    else st.network
  let rvs := (recentViews (v + 1) ρ).filterMap r.votedIn
  let res := (recentViews (v + 1) ρ).filter fun w => (r.votedIn w).isNone
  let nv := CarryMsg.newView (v + 1) i r.lock r.lockVoters rvs res
  { network := insert nv net₁
    replicas := Function.update st.replicas i
      { r with
        currentView := v + 1
        abstained := abstained' } }

/-- `exitViewState` only adds messages to the network. -/
theorem exitViewState_network_subset {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) (i : P) : st.network ⊆ (exitViewState ρ st i).network := by
  unfold exitViewState; dsimp only
  refine Set.Subset.trans ?_ (Set.subset_insert _ _)
  split_ifs
  · exact Set.subset_insert _ _
  · exact Set.Subset.rfl

/-- `exitViewState` adds no proposals to the network. -/
theorem exitViewState_mem_proposal_iff {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) (i : P) (b : Block P V) :
    CarryMsg.proposal b ∈ (exitViewState ρ st i).network ↔
      CarryMsg.proposal b ∈ st.network := by
  unfold exitViewState; dsimp only
  simp only [Set.mem_insert_iff, reduceCtorEq, false_or]; split_ifs <;> simp

/-- `exitViewState` adds no votes to the network. -/
theorem exitViewState_mem_vote_iff {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) (i : P) (b : Block P V) (q : P) :
    CarryMsg.vote b q ∈ (exitViewState ρ st i).network ↔ CarryMsg.vote b q ∈ st.network := by
  unfold exitViewState; dsimp only
  simp only [Set.mem_insert_iff, reduceCtorEq, false_or]; split_ifs <;> simp

/-- Exact characterization of `emptyShare` messages after `exitViewState`. -/
theorem exitViewState_mem_emptyShare_iff {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) (i : P) (w : ℕ) (q : P) :
    CarryMsg.emptyShare w q ∈ (exitViewState ρ st i).network ↔
      CarryMsg.emptyShare w q ∈ st.network ∨
        (q = i ∧ w = (st.replicas i).currentView ∧ (st.replicas i).votedIn w = none) := by
  unfold exitViewState; dsimp only
  simp only [Set.mem_insert_iff, reduceCtorEq, false_or]
  split_ifs with hnone
  · simp only [Set.mem_insert_iff, CarryMsg.emptyShare.injEq]
    have hnone' := Option.isNone_iff_eq_none.mp hnone
    constructor
    · rintro (⟨rfl, rfl⟩ | hold)
      · exact Or.inr ⟨rfl, rfl, hnone'⟩
      · exact Or.inl hold
    · rintro (hold | ⟨rfl, rfl, _⟩)
      · exact Or.inr hold
      · exact Or.inl ⟨rfl, rfl⟩
  · constructor
    · exact Or.inl
    · rintro (hold | ⟨rfl, rfl, hvn⟩)
      · exact hold
      · exact absurd (Option.isNone_iff_eq_none.mpr hvn) hnone

/-- `exitViewState` increments replica `i`'s `currentView` by `1`. -/
theorem exitViewState_currentView_self {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) (i : P) :
    ((exitViewState ρ st i).replicas i).currentView = (st.replicas i).currentView + 1 := by
  simp [exitViewState]

/-- `exitViewState` leaves every replica `p ≠ i` completely unchanged. -/
theorem exitViewState_replicas_ne {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) {i p : P} (h : p ≠ i) :
    (exitViewState ρ st i).replicas p = st.replicas p := by simp [exitViewState, h]

/-- `exitViewState` preserves every replica's `lock`. -/
theorem exitViewState_lock {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) (i p : P) :
    ((exitViewState ρ st i).replicas p).lock = (st.replicas p).lock := by
  by_cases h : p = i <;> [ (subst h; simp [exitViewState]) ; simp [exitViewState, h] ]

/-- `exitViewState` preserves every replica's `votedIn` map. -/
theorem exitViewState_votedIn {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) (i p : P) :
    ((exitViewState ρ st i).replicas p).votedIn = (st.replicas p).votedIn := by
  by_cases h : p = i <;> [ (subst h; simp [exitViewState]) ; simp [exitViewState, h] ]

/-- `exitViewState` preserves every replica's `proposedIn` set. -/
theorem exitViewState_proposedIn {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) (i p : P) :
    ((exitViewState ρ st i).replicas p).proposedIn = (st.replicas p).proposedIn := by
  by_cases h : p = i <;> [ (subst h; simp [exitViewState]) ; simp [exitViewState, h] ]

/-- `exitViewState` preserves every replica's `committed` set. -/
theorem exitViewState_committed {P V : Type*} [DecidableEq P] (ρ : ℕ)
    (st : CarryState P V) (i p : P) :
    ((exitViewState ρ st i).replicas p).committed = (st.replicas p).committed := by
  by_cases h : p = i <;> [ (subst h; simp [exitViewState]) ; simp [exitViewState, h] ]

/-- Single-step operational semantics of Carry-the-Tail (`main.tex:607-697, 724-757`) under
leader schedule `leader`, fault bound `f`, tail window `ρ`, and static Byzantine set `F`. -/
inductive CarryStep {P V : Type*} [Fintype P] [DecidableEq P]
    (leader : ℕ → P) (f ρ : ℕ) (F : Finset P) :
    CarryState P V → CarryState P V → Prop where
  /-- Honest leader `leader b.view ∉ F` proposes a Carry-valid block `b` once in `b.view`. -/
  | honestPropose {st : CarryState P V} {b : Block P V}
      (hhon : leader b.view ∉ F)
      (hpos : 0 < b.view)
      (hfresh : b.view ∉ (st.replicas (leader b.view)).proposedIn)
      (hval : b.CarryValidIn f ρ st.network) :
      CarryStep leader f ρ F st
        { network := insert (CarryMsg.proposal b) st.network
          replicas := Function.update st.replicas (leader b.view)
            { st.replicas (leader b.view) with
              proposedIn := insert b.view (st.replicas (leader b.view)).proposedIn } }
  /-- Honest replica `i ∉ F` accepts proposal `b` in its current view per `VotingRule`, emits
  its vote share, and updates `lock` and `highestVote`. -/
  | honestVote {st : CarryState P V} {i : P} {b : Block P V}
      (hhon : i ∉ F)
      (hview : b.view = (st.replicas i).currentView)
      (hnotv : (st.replicas i).votedIn b.view = none)
      (hprop : CarryMsg.proposal b ∈ st.network)
      (hrule : VotingRule f ρ st.network (st.replicas i) b) :
      CarryStep leader f ρ F st
        { network := insert (CarryMsg.vote b i) st.network
          replicas := Function.update st.replicas i
            { st.replicas i with
              lock := b.qcBlock
              lockVoters := b.qcVoters
              highestVote := b
              votedIn := Function.update (st.replicas i).votedIn b.view (some b) } }
  /-- Honest replica `i ∉ F` exits its current view and emits `NEW-VIEW` (and `emptyShare` if
  it abstained). -/
  | honestExitView {st : CarryState P V} {i : P}
      (hhon : i ∉ F) :
      CarryStep leader f ρ F st (exitViewState ρ st i)
  /-- Honest replica `i ∉ F` commits block `b` in the prefix of `b₀` upon observing two
  consecutive valid QCs `(b₀, vs₀)` and `(b₁, vs₁)` with `b₁.qcBlock = b₀`
  (`main.tex:460-461, 1161`). -/
  | honestCommit {st : CarryState P V} {i : P} {b₀ b₁ b : Block P V} {vs₀ vs₁ : Finset P}
      (hhon : i ∉ F)
      (hqc₀ : HasValidQC f st.network b₀ vs₀)
      (hqc₁ : HasValidQC f st.network b₁ vs₁)
      (hconsec : b₁.view = b₀.view + 1)
      (hlink : b₁.qcBlock = b₀)
      (hext : b₀.Extends b) :
      CarryStep leader f ρ F st
        { st with
          replicas := Function.update st.replicas i
            { st.replicas i with
              committed := insert b (st.replicas i).committed } }
  /-- Faulty replica `m.signer leader ∈ F` injects an authenticated message `m` onto the
  network. -/
  | byzSend {st : CarryState P V} {m : CarryMsg P V}
      (hbyz : m.signer leader ∈ F) :
      CarryStep leader f ρ F st
        { st with network := insert m st.network }

/-- Reachable Carry-the-Tail global configurations from `initCarryState P V`. -/
inductive CarryReachable {P V : Type*} [Fintype P] [DecidableEq P]
    (leader : ℕ → P) (f ρ : ℕ) (F : Finset P) : CarryState P V → Prop where
  /-- The initial configuration is reachable. -/
  | init : CarryReachable leader f ρ F (initCarryState P V)
  /-- Taking a valid `CarryStep` from a reachable configuration yields a reachable state. -/
  | step {st st' : CarryState P V} :
      CarryReachable leader f ρ F st →
      CarryStep leader f ρ F st st' →
      CarryReachable leader f ρ F st'

/-- Honest replica `i` has committed block `b` in state `st`. -/
@[expose] def Committed {P V : Type*} (st : CarryState P V) (i : P) (b : Block P V) : Prop :=
  b ∈ (st.replicas i).committed

/-- Characterization of `Committed` as membership in the replica's local committed set. -/
theorem committed_iff {P V : Type*} (st : CarryState P V) (i : P) (b : Block P V) :
    Committed st i b ↔ b ∈ (st.replicas i).committed := Iff.rfl

/-- Honest replica `i` has committed block `b` at ledger position `k` (`b.height = k`) in
state `st` (`main.tex:1170`). -/
@[expose] def CommittedAt {P V : Type*} (st : CarryState P V) (i : P) (k : ℕ)
    (b : Block P V) : Prop :=
  Committed st i b ∧ b.height = k

/-! ### Core inductive invariants of reachable states -/

/-- Master inductive invariant of reachable Carry-the-Tail configurations. -/
structure CarryInv {P V : Type*} [Fintype P]
    (leader : ℕ → P) (f ρ : ℕ) (F : Finset P) (st : CarryState P V) : Prop where
  /-- Every honest replica's current view is at least `1`. -/
  view_pos : ∀ i ∉ F, 1 ≤ (st.replicas i).currentView
  /-- Honest vote messages match `votedIn` exactly. -/
  vote_iff_votedIn : ∀ i ∉ F, ∀ b,
    CarryMsg.vote b i ∈ st.network ↔ (st.replicas i).votedIn b.view = some b
  /-- Recorded honest votes only occur in views `1 ≤ w ≤ currentView` and match their key. -/
  votedIn_bounds : ∀ i ∉ F, ∀ w b, (st.replicas i).votedIn w = some b →
    0 < w ∧ w ≤ (st.replicas i).currentView ∧ b.view = w
  /-- Honest empty-share messages match `abstained` exactly. -/
  empty_iff_abstained : ∀ i ∉ F, ∀ w,
    CarryMsg.emptyShare w i ∈ st.network ↔ w ∈ (st.replicas i).abstained
  /-- Honest abstentions occur strictly before `currentView` and never coincide with a vote. -/
  abstained_bounds : ∀ i ∉ F, ∀ w, w ∈ (st.replicas i).abstained →
    0 < w ∧ w < (st.replicas i).currentView ∧ (st.replicas i).votedIn w = none
  /-- Every honest replica abstained in every positive view `< currentView` where it did not
  vote. -/
  past_vote_or_empty : ∀ i ∉ F, ∀ w, 0 < w → w < (st.replicas i).currentView →
    (st.replicas i).votedIn w = none → w ∈ (st.replicas i).abstained
  /-- Every honest vote is on a proposed, Carry-valid block whose QC view is `≤ lock.view`. -/
  vote_valid : ∀ i ∉ F, ∀ b, CarryMsg.vote b i ∈ st.network →
    0 < b.view ∧ CarryMsg.proposal b ∈ st.network ∧
      b.CarryValidIn f ρ st.network ∧ b.qcBlock.view ≤ (st.replicas i).lock.view
  /-- Honest vote QC views are monotone across strictly increasing views. -/
  vote_qc_mono : ∀ i ∉ F, ∀ b₁ b₂,
    CarryMsg.vote b₁ i ∈ st.network → CarryMsg.vote b₂ i ∈ st.network →
    b₁.view < b₂.view → b₁.qcBlock.view ≤ b₂.qcBlock.view
  /-- Every honest replica's `lock` is a Carry-valid block with a valid QC in `net`. -/
  lock_valid : ∀ i ∉ F,
    HasValidQC f st.network (st.replicas i).lock (st.replicas i).lockVoters ∧
      (st.replicas i).lock.CarryValidIn f ρ st.network
  /-- Every honest replica's locked block has view strictly below its `currentView`. -/
  lock_view_lt : ∀ i ∉ F, (st.replicas i).lock.view < (st.replicas i).currentView
  /-- Honest leaders never equivocate: at most one proposal per view, tracked by `proposedIn`. -/
  proposal_unique : ∀ b₁ b₂,
    CarryMsg.proposal b₁ ∈ st.network → CarryMsg.proposal b₂ ∈ st.network →
    b₁.view = b₂.view → leader b₁.view ∉ F → b₁ = b₂
  /-- Every honest-leader proposal is recorded in `proposedIn` and is Carry-valid. -/
  proposal_honest_mem : ∀ b,
    CarryMsg.proposal b ∈ st.network → leader b.view ∉ F →
    0 < b.view ∧ b.view ∈ (st.replicas (leader b.view)).proposedIn ∧
      b.CarryValidIn f ρ st.network
  /-- Every block committed by an honest replica lies in the prefix of two consecutive QCs. -/
  committed_sound : ∀ i ∉ F, ∀ b, Committed st i b →
    ∃ b₀ vs₀ b₁ vs₁,
      HasValidQC f st.network b₀ vs₀ ∧ HasValidQC f st.network b₁ vs₁ ∧
      b₁.view = b₀.view + 1 ∧ b₁.qcBlock = b₀ ∧ b₀.Extends b

/-- The initial configuration satisfies `CarryInv`. -/
theorem carryInv_init {P V : Type*} [Fintype P] (leader : ℕ → P) (f ρ : ℕ) (F : Finset P) :
    CarryInv leader f ρ F (initCarryState P V) where
  view_pos _ _ := le_rfl
  vote_iff_votedIn _ _ _ := by simp [initCarryState]
  votedIn_bounds _ _ _ _ h := by simp [initCarryState] at h
  empty_iff_abstained _ _ _ := by simp [initCarryState]
  abstained_bounds _ _ _ h := by simp [initCarryState] at h
  past_vote_or_empty _ _ w h1 h2 _ := by simp [initCarryState] at h2; omega
  vote_valid _ _ _ h := by simp [initCarryState] at h
  vote_qc_mono _ _ _ _ h := by simp [initCarryState] at h
  lock_valid _ _ := ⟨Or.inl rfl, trivial⟩
  lock_view_lt _ _ := by simp [initCarryState]
  proposal_unique _ _ h := by simp [initCarryState] at h
  proposal_honest_mem _ h := by simp [initCarryState] at h
  committed_sound _ _ _ h := by simp [Committed, initCarryState] at h

/-- Every single `CarryStep` preserves `CarryInv`. -/
theorem CarryInv.step {P V : Type*} [Fintype P] [DecidableEq P]
    {leader : ℕ → P} {f ρ : ℕ} {F : Finset P} {st st' : CarryState P V}
    (hinv : CarryInv leader f ρ F st) (hstep : CarryStep leader f ρ F st st') :
    CarryInv leader f ρ F st' := by
  cases hstep with
  | @honestPropose b hhon hpos hfresh hval =>
    have hsub : st.network ⊆ insert (CarryMsg.proposal b) st.network := Set.subset_insert _ _
    set reps' := Function.update st.replicas (leader b.view)
      { st.replicas (leader b.view) with
        proposedIn := insert b.view (st.replicas (leader b.view)).proposedIn }
    have hrep_eq : ∀ i, (reps' i).currentView = (st.replicas i).currentView := fun i => by
      by_cases hi : i = leader b.view <;> simp [reps', hi]
    have hvot_eq : ∀ i, (reps' i).votedIn = (st.replicas i).votedIn := fun i => by
      by_cases hi : i = leader b.view <;> simp [reps', hi]
    have habs_eq : ∀ i, (reps' i).abstained = (st.replicas i).abstained := fun i => by
      by_cases hi : i = leader b.view <;> simp [reps', hi]
    have hlock_eq : ∀ i, (reps' i).lock = (st.replicas i).lock := fun i => by
      by_cases hi : i = leader b.view <;> simp [reps', hi]
    have hlockv_eq : ∀ i, (reps' i).lockVoters = (st.replicas i).lockVoters := fun i => by
      by_cases hi : i = leader b.view <;> simp [reps', hi]
    have hcomm_eq : ∀ i, (reps' i).committed = (st.replicas i).committed := fun i => by
      by_cases hi : i = leader b.view <;> simp [reps', hi]
    refine
      { view_pos := fun i hi => by rw [hrep_eq]; exact hinv.view_pos i hi
        vote_iff_votedIn := fun i hi x => by
          rw [hvot_eq, Set.mem_insert_iff]
          simpa using hinv.vote_iff_votedIn i hi x
        votedIn_bounds := fun i hi w x hx => by
          rw [hrep_eq]; rw [hvot_eq] at hx; exact hinv.votedIn_bounds i hi w x hx
        empty_iff_abstained := fun i hi w => by
          rw [habs_eq, Set.mem_insert_iff]
          simpa using hinv.empty_iff_abstained i hi w
        abstained_bounds := fun i hi w hw => by
          rw [hrep_eq, hvot_eq]; rw [habs_eq] at hw; exact hinv.abstained_bounds i hi w hw
        past_vote_or_empty := fun i hi w h1 h2 h3 => by
          rw [habs_eq]; rw [hrep_eq] at h2; rw [hvot_eq] at h3
          exact hinv.past_vote_or_empty i hi w h1 h2 h3
        vote_valid := fun i hi x hx => by
          rw [hlock_eq]
          simp only [Set.mem_insert_iff, reduceCtorEq, false_or] at hx
          obtain ⟨h1, h2, h3, h4⟩ := hinv.vote_valid i hi x hx
          exact ⟨h1, hsub h2, h3.mono hsub, h4⟩
        vote_qc_mono := fun i hi b₁ b₂ h₁ h₂ hlt => by
          simp only [Set.mem_insert_iff, reduceCtorEq, false_or] at h₁ h₂
          exact hinv.vote_qc_mono i hi b₁ b₂ h₁ h₂ hlt
        lock_valid := fun i hi => by
          rw [hlock_eq, hlockv_eq]
          obtain ⟨h1, h2⟩ := hinv.lock_valid i hi
          exact ⟨h1.mono hsub, h2.mono hsub⟩
        lock_view_lt := fun i hi => by
          rw [hlock_eq, hrep_eq]
          exact hinv.lock_view_lt i hi
        proposal_unique := fun b₁ b₂ h₁ h₂ heq hlead => by
          simp only [Set.mem_insert_iff, CarryMsg.proposal.injEq] at h₁ h₂
          rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
          · rfl
          · exfalso
            have hmem := (hinv.proposal_honest_mem b₂ h₂ (heq ▸ hlead)).2.1
            rw [← heq] at hmem
            exact hfresh hmem
          · exfalso
            have hmem := (hinv.proposal_honest_mem b₁ h₁ hlead).2.1
            rw [heq] at hmem
            exact hfresh hmem
          · exact hinv.proposal_unique b₁ b₂ h₁ h₂ heq hlead
        proposal_honest_mem := fun x hx hlead => by
          simp only [Set.mem_insert_iff, CarryMsg.proposal.injEq] at hx
          rcases hx with rfl | hx
          · refine ⟨hpos, ?_, hval.mono hsub⟩
            simp [reps']
          · obtain ⟨h1, h2, h3⟩ := hinv.proposal_honest_mem x hx hlead
            refine ⟨h1, ?_, h3.mono hsub⟩
            by_cases hll : leader x.view = leader b.view
            · rw [hll]; simp [reps', hll ▸ h2]
            · simp [reps', hll, h2]
        committed_sound := fun i hi x hx => by
          rw [Committed, hcomm_eq] at hx
          obtain ⟨b₀, vs₀, b₁, vs₁, h1, h2, h3, h4, h5⟩ := hinv.committed_sound i hi x hx
          exact ⟨b₀, vs₀, b₁, vs₁, h1.mono hsub, h2.mono hsub, h3, h4, h5⟩ }
  | @honestVote i b hhon hview hnotv hprop hrule =>
    have hsub : st.network ⊆ insert (CarryMsg.vote b i) st.network := Set.subset_insert _ _
    have hpos : 0 < b.view := by
      have := hinv.view_pos i hhon
      omega
    refine
      { view_pos := fun j hj => by
          by_cases hji : j = i
          · subst hji; simpa using hinv.view_pos j hj
          · simpa [hji] using hinv.view_pos j hj
        vote_iff_votedIn := fun j hj x => by
          by_cases hji : j = i
          · subst hji
            simp only [Set.mem_insert_iff, CarryMsg.vote.injEq, and_true,
              Function.update_self]
            by_cases hxv : x.view = b.view
            · rw [hxv, Function.update_self, Option.some.injEq, eq_comm]
              constructor
              · rintro (rfl | hxold)
                · rfl
                · exfalso
                  have := (hinv.vote_iff_votedIn j hj x).mp hxold
                  rw [hxv, hnotv] at this
                  simp at this
              · rintro rfl; exact Or.inl rfl
            · rw [Function.update_of_ne hxv]
              constructor
              · rintro (rfl | hxold)
                · exact (hxv rfl).elim
                · exact (hinv.vote_iff_votedIn j hj x).mp hxold
              · intro hx
                exact Or.inr ((hinv.vote_iff_votedIn j hj x).mpr hx)
          · simp only [Set.mem_insert_iff, CarryMsg.vote.injEq, hji, and_false, false_or,
              Function.update_of_ne hji]
            exact hinv.vote_iff_votedIn j hj x
        votedIn_bounds := fun j hj w x hx => by
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self] at hx ⊢
            by_cases hwb : w = b.view
            · subst hwb
              rw [Function.update_self, Option.some.injEq] at hx
              subst hx
              exact ⟨hpos, le_of_eq hview, rfl⟩
            · rw [Function.update_of_ne hwb] at hx
              exact hinv.votedIn_bounds j hj w x hx
          · simp only [Function.update_of_ne hji] at hx ⊢
            exact hinv.votedIn_bounds j hj w x hx
        empty_iff_abstained := fun j hj w => by
          by_cases hji : j = i
          · subst hji
            simp only [Set.mem_insert_iff, reduceCtorEq, false_or, Function.update_self]
            exact hinv.empty_iff_abstained j hj w
          · simp only [Set.mem_insert_iff, reduceCtorEq, false_or, Function.update_of_ne hji]
            exact hinv.empty_iff_abstained j hj w
        abstained_bounds := fun j hj w hw => by
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self] at hw ⊢
            obtain ⟨h1, h2, h3⟩ := hinv.abstained_bounds j hj w hw
            have hne : w ≠ b.view := by omega
            exact ⟨h1, h2, by rw [Function.update_of_ne hne]; exact h3⟩
          · simp only [Function.update_of_ne hji] at hw ⊢
            exact hinv.abstained_bounds j hj w hw
        past_vote_or_empty := fun j hj w h1 h2 h3 => by
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self] at h2 h3 ⊢
            have hne : w ≠ b.view := by omega
            rw [Function.update_of_ne hne] at h3
            exact hinv.past_vote_or_empty j hj w h1 h2 h3
          · simp only [Function.update_of_ne hji] at h2 h3 ⊢
            exact hinv.past_vote_or_empty j hj w h1 h2 h3
        vote_valid := fun j hj x hx => by
          by_cases hji : j = i
          · subst hji
            simp only [Set.mem_insert_iff, CarryMsg.vote.injEq, and_true,
              Function.update_self] at hx ⊢
            rcases hx with rfl | hx
            · exact ⟨hpos, hsub hprop, hrule.2.mono hsub, le_rfl⟩
            · obtain ⟨h1, h2, h3, h4⟩ := hinv.vote_valid j hj x hx
              exact ⟨h1, hsub h2, h3.mono hsub, le_trans h4 hrule.1⟩
          · simp only [Set.mem_insert_iff, CarryMsg.vote.injEq, hji, and_false, false_or,
              Function.update_of_ne hji] at hx ⊢
            obtain ⟨h1, h2, h3, h4⟩ := hinv.vote_valid j hj x hx
            exact ⟨h1, hsub h2, h3.mono hsub, h4⟩
        vote_qc_mono := fun j hj b₁ b₂ h₁ h₂ hlt => by
          by_cases hji : j = i
          · subst hji
            simp only [Set.mem_insert_iff, CarryMsg.vote.injEq, and_true] at h₁ h₂
            rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
            · omega
            · exfalso
              have hv₂ := (hinv.votedIn_bounds j hj b₂.view b₂
                ((hinv.vote_iff_votedIn j hj b₂).mp h₂)).2.1
              omega
            · have hle := (hinv.vote_valid j hj b₁ h₁).2.2.2
              exact le_trans hle hrule.1
            · exact hinv.vote_qc_mono j hj b₁ b₂ h₁ h₂ hlt
          · simp only [Set.mem_insert_iff, CarryMsg.vote.injEq, hji, and_false, false_or]
              at h₁ h₂
            exact hinv.vote_qc_mono j hj b₁ b₂ h₁ h₂ hlt
        lock_valid := fun j hj => by
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self]
            obtain ⟨_, hqc, hqcv⟩ := Block.qc_valid_of_carryValid hrule.2 hpos
            exact ⟨hqc.mono hsub, hqcv.mono hsub⟩
          · simp only [Function.update_of_ne hji]
            obtain ⟨h1, h2⟩ := hinv.lock_valid j hj
            exact ⟨h1.mono hsub, h2.mono hsub⟩
        lock_view_lt := fun j hj => by
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self]
            have hlt := (Block.qc_valid_of_carryValid hrule.2 hpos).1
            omega
          · simp only [Function.update_of_ne hji]
            exact hinv.lock_view_lt j hj
        proposal_unique := fun b₁ b₂ h₁ h₂ heq hlead => by
          simp only [Set.mem_insert_iff, reduceCtorEq, false_or] at h₁ h₂
          exact hinv.proposal_unique b₁ b₂ h₁ h₂ heq hlead
        proposal_honest_mem := fun x hx hlead => by
          simp only [Set.mem_insert_iff, reduceCtorEq, false_or] at hx
          obtain ⟨h1, h2, h3⟩ := hinv.proposal_honest_mem x hx hlead
          refine ⟨h1, ?_, h3.mono hsub⟩
          by_cases hli : leader x.view = i
          · rw [hli]; simp only [Function.update_self]; exact hli ▸ h2
          · simp [hli, h2]
        committed_sound := fun j hj x hx => by
          have hx' : Committed st j x := by
            by_cases hji : j = i
            · subst hji; simpa [Committed] using hx
            · simpa [Committed, hji] using hx
          obtain ⟨b₀, vs₀, b₁, vs₁, h1, h2, h3, h4, h5⟩ := hinv.committed_sound j hj x hx'
          exact ⟨b₀, vs₀, b₁, vs₁, h1.mono hsub, h2.mono hsub, h3, h4, h5⟩ }
  | @honestExitView i hhon =>
    have hsub := exitViewState_network_subset ρ st i
    refine
      { view_pos := fun j hj => by
          by_cases hji : j = i
          · subst hji; rw [exitViewState_currentView_self]; omega
          · rw [exitViewState_replicas_ne ρ st hji]; exact hinv.view_pos j hj
        vote_iff_votedIn := fun j hj x => by
          rw [exitViewState_mem_vote_iff, exitViewState_votedIn]
          exact hinv.vote_iff_votedIn j hj x
        votedIn_bounds := fun j hj w x hx => by
          rw [exitViewState_votedIn] at hx
          obtain ⟨h1, h2, h3⟩ := hinv.votedIn_bounds j hj w x hx
          by_cases hji : j = i
          · subst hji; rw [exitViewState_currentView_self]; exact ⟨h1, Nat.le_succ_of_le h2, h3⟩
          · rw [exitViewState_replicas_ne ρ st hji]; exact ⟨h1, h2, h3⟩
        empty_iff_abstained := fun j hj w => by
          rw [exitViewState_mem_emptyShare_iff]
          by_cases hji : j = i
          · subst hji
            simp only [exitViewState, Function.update_self, true_and]
            split_ifs with hnone
            · rw [hinv.empty_iff_abstained j hj w, Set.mem_insert_iff]
              have hvn := Option.isNone_iff_eq_none.mp hnone
              exact ⟨fun h => h.elim Or.inr fun ⟨hw, _⟩ => Or.inl hw,
                fun h => h.elim (fun hw => Or.inr ⟨hw, hw ▸ hvn⟩) Or.inl⟩
            · rw [hinv.empty_iff_abstained j hj w]
              exact ⟨fun h => h.elim id fun ⟨hw, hvn⟩ =>
                absurd (Option.isNone_iff_eq_none.mpr (hw ▸ hvn)) hnone, Or.inl⟩
          · rw [exitViewState_replicas_ne ρ st hji]
            simp only [hji, false_and, or_false, hinv.empty_iff_abstained j hj w]
        abstained_bounds := fun j hj w hw => by
          rw [exitViewState_votedIn]
          by_cases hji : j = i
          · subst hji
            rw [exitViewState_currentView_self]
            simp only [exitViewState, Function.update_self] at hw
            split_ifs at hw with hnone
            · rcases Set.mem_insert_iff.mp hw with rfl | hwold
              · exact ⟨hinv.view_pos j hj, Nat.lt_succ_self _, Option.isNone_iff_eq_none.mp hnone⟩
              · obtain ⟨h1, h2, h3⟩ := hinv.abstained_bounds j hj w hwold
                exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
            · obtain ⟨h1, h2, h3⟩ := hinv.abstained_bounds j hj w hw
              exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
          · rw [exitViewState_replicas_ne ρ st hji] at hw ⊢
            exact hinv.abstained_bounds j hj w hw
        past_vote_or_empty := fun j hj w h1 h2 h3 => by
          rw [exitViewState_votedIn] at h3
          by_cases hji : j = i
          · subst hji
            rw [exitViewState_currentView_self] at h2
            simp only [exitViewState, Function.update_self]
            by_cases hwv : w = (st.replicas j).currentView
            · subst hwv; simp [h3]
            · have hold := hinv.past_vote_or_empty j hj w h1 (by omega) h3
              split_ifs
              · exact Set.mem_insert_of_mem _ hold
              · exact hold
          · rw [exitViewState_replicas_ne ρ st hji] at h2 ⊢
            exact hinv.past_vote_or_empty j hj w h1 h2 h3
        vote_valid := fun j hj x hx => by
          rw [exitViewState_mem_vote_iff] at hx
          obtain ⟨h1, h2, h3, h4⟩ := hinv.vote_valid j hj x hx
          exact ⟨h1, hsub h2, h3.mono hsub, by rw [exitViewState_lock]; exact h4⟩
        vote_qc_mono := fun j hj b₁ b₂ h₁ h₂ hlt => by
          rw [exitViewState_mem_vote_iff] at h₁ h₂
          exact hinv.vote_qc_mono j hj b₁ b₂ h₁ h₂ hlt
        lock_valid := fun j hj => by
          obtain ⟨h1, h2⟩ := hinv.lock_valid j hj
          rw [exitViewState_lock]
          by_cases hji : j = i
          · subst hji; simp only [exitViewState, Function.update_self]
            exact ⟨h1.mono hsub, h2.mono hsub⟩
          · rw [exitViewState_replicas_ne ρ st hji]; exact ⟨h1.mono hsub, h2.mono hsub⟩
        lock_view_lt := fun j hj => by
          rw [exitViewState_lock]
          have hlt := hinv.lock_view_lt j hj
          by_cases hji : j = i
          · subst hji; rw [exitViewState_currentView_self]; omega
          · rw [exitViewState_replicas_ne ρ st hji]; exact hlt
        proposal_unique := fun b₁ b₂ h₁ h₂ heq hlead => by
          rw [exitViewState_mem_proposal_iff] at h₁ h₂
          exact hinv.proposal_unique b₁ b₂ h₁ h₂ heq hlead
        proposal_honest_mem := fun x hx hlead => by
          rw [exitViewState_mem_proposal_iff] at hx
          obtain ⟨h1, h2, h3⟩ := hinv.proposal_honest_mem x hx hlead
          exact ⟨h1, by rw [exitViewState_proposedIn]; exact h2, h3.mono hsub⟩
        committed_sound := fun j hj x hx => by
          rw [committed_iff, exitViewState_committed] at hx
          obtain ⟨b₀, vs₀, b₁, vs₁, h1, h2, h3, h4, h5⟩ := hinv.committed_sound j hj x hx
          exact ⟨b₀, vs₀, b₁, vs₁, h1.mono hsub, h2.mono hsub, h3, h4, h5⟩ }
  | @honestCommit i b₀ b₁ b vs₀ vs₁ hhon hqc₀ hqc₁ hconsec hlink hext =>
    refine
      { view_pos := fun j hj => by
          by_cases hji : j = i <;> [ (subst hji; simpa using hinv.view_pos j hj) ;
            simpa [hji] using hinv.view_pos j hj ]
        vote_iff_votedIn := fun j hj x => by
          by_cases hji : j = i <;> [ (subst hji; simpa using hinv.vote_iff_votedIn j hj x) ;
            simpa [hji] using hinv.vote_iff_votedIn j hj x ]
        votedIn_bounds := fun j hj w x hx => by
          by_cases hji : j = i <;>
            [ (subst hji; simpa using hinv.votedIn_bounds j hj w x (by simpa using hx)) ;
              simpa [hji] using hinv.votedIn_bounds j hj w x (by simpa [hji] using hx) ]
        empty_iff_abstained := fun j hj w => by
          by_cases hji : j = i <;> [ (subst hji; simpa using hinv.empty_iff_abstained j hj w) ;
            simpa [hji] using hinv.empty_iff_abstained j hj w ]
        abstained_bounds := fun j hj w hw => by
          by_cases hji : j = i <;>
            [ (subst hji; simpa using hinv.abstained_bounds j hj w (by simpa using hw)) ;
              simpa [hji] using hinv.abstained_bounds j hj w (by simpa [hji] using hw) ]
        past_vote_or_empty := fun j hj w h1 h2 h3 => by
          by_cases hji : j = i <;>
            [ (subst hji; simpa using hinv.past_vote_or_empty j hj w h1
                (by simpa using h2) (by simpa using h3)) ;
              simpa [hji] using hinv.past_vote_or_empty j hj w h1
                (by simpa [hji] using h2) (by simpa [hji] using h3) ]
        vote_valid := fun j hj x hx => by
          by_cases hji : j = i <;> [ (subst hji; simpa using hinv.vote_valid j hj x hx) ;
            simpa [hji] using hinv.vote_valid j hj x hx ]
        vote_qc_mono := hinv.vote_qc_mono
        lock_valid := fun j hj => by
          by_cases hji : j = i <;> [ (subst hji; simpa using hinv.lock_valid j hj) ;
            simpa [hji] using hinv.lock_valid j hj ]
        lock_view_lt := fun j hj => by
          by_cases hji : j = i <;> [ (subst hji; simpa using hinv.lock_view_lt j hj) ;
            simpa [hji] using hinv.lock_view_lt j hj ]
        proposal_unique := hinv.proposal_unique
        proposal_honest_mem := fun x hx hlead => by
          obtain ⟨h1, h2, h3⟩ := hinv.proposal_honest_mem x hx hlead
          refine ⟨h1, ?_, h3⟩
          by_cases hli : leader x.view = i
          · rw [hli]; simp only [Function.update_self]; exact hli ▸ h2
          · simp [hli, h2]
        committed_sound := fun j hj x hx => by
          by_cases hji : j = i
          · subst hji
            simp only [Committed, Function.update_self, Set.mem_insert_iff] at hx
            rcases hx with rfl | hxold
            · exact ⟨b₀, vs₀, b₁, vs₁, hqc₀, hqc₁, hconsec, hlink, hext⟩
            · exact hinv.committed_sound j hj x hxold
          · simp only [Committed, Function.update_of_ne hji] at hx
            exact hinv.committed_sound j hj x hx }
  | @byzSend m hbyz =>
    have hsub : st.network ⊆ insert m st.network := Set.subset_insert _ _
    have hnot_vote : ∀ i ∉ F, ∀ b, CarryMsg.vote b i ≠ m := by
      intro i hi b heq
      subst heq
      exact hi hbyz
    have hnot_empty : ∀ i ∉ F, ∀ w, CarryMsg.emptyShare w i ≠ m := by
      intro i hi w heq
      subst heq
      exact hi hbyz
    have hnot_prop : ∀ b, leader b.view ∉ F → CarryMsg.proposal b ≠ m := by
      intro b hlead heq
      subst heq
      exact hlead hbyz
    refine
      { view_pos := hinv.view_pos
        vote_iff_votedIn := fun i hi b => by
          simp only [Set.mem_insert_iff, hnot_vote i hi b, false_or]
          exact hinv.vote_iff_votedIn i hi b
        votedIn_bounds := hinv.votedIn_bounds
        empty_iff_abstained := fun i hi w => by
          simp only [Set.mem_insert_iff, hnot_empty i hi w, false_or]
          exact hinv.empty_iff_abstained i hi w
        abstained_bounds := hinv.abstained_bounds
        past_vote_or_empty := hinv.past_vote_or_empty
        vote_valid := fun i hi b hb => by
          simp only [Set.mem_insert_iff, hnot_vote i hi b, false_or] at hb
          obtain ⟨h1, h2, h3, h4⟩ := hinv.vote_valid i hi b hb
          exact ⟨h1, hsub h2, h3.mono hsub, h4⟩
        vote_qc_mono := fun i hi b₁ b₂ h₁ h₂ hlt => by
          simp only [Set.mem_insert_iff, hnot_vote i hi _, false_or] at h₁ h₂
          exact hinv.vote_qc_mono i hi b₁ b₂ h₁ h₂ hlt
        lock_valid := fun i hi => by
          obtain ⟨h1, h2⟩ := hinv.lock_valid i hi
          exact ⟨h1.mono hsub, h2.mono hsub⟩
        lock_view_lt := hinv.lock_view_lt
        proposal_unique := fun b₁ b₂ h₁ h₂ heq hlead => by
          simp only [Set.mem_insert_iff, hnot_prop b₁ hlead,
            hnot_prop b₂ (heq ▸ hlead), false_or] at h₁ h₂
          exact hinv.proposal_unique b₁ b₂ h₁ h₂ heq hlead
        proposal_honest_mem := fun b hb hlead => by
          simp only [Set.mem_insert_iff, hnot_prop b hlead, false_or] at hb
          obtain ⟨h1, h2, h3⟩ := hinv.proposal_honest_mem b hb hlead
          exact ⟨h1, h2, h3.mono hsub⟩
        committed_sound := fun i hi b hb => by
          obtain ⟨b₀, vs₀, b₁, vs₁, h1, h2, h3, h4, h5⟩ := hinv.committed_sound i hi b hb
          exact ⟨b₀, vs₀, b₁, vs₁, h1.mono hsub, h2.mono hsub, h3, h4, h5⟩ }

/-- Every reachable Carry-the-Tail configuration satisfies `CarryInv`. -/
theorem CarryReachable.inv {P V : Type*} [Fintype P] [DecidableEq P]
    {leader : ℕ → P} {f ρ : ℕ} {F : Finset P} {st : CarryState P V}
    (hr : CarryReachable leader f ρ F st) : CarryInv leader f ρ F st := by
  induction hr with
  | init => exact carryInv_init leader f ρ F
  | step _ hstep ih => exact ih.step hstep

/-! ### Immediate invariant consequences -/

/-- No honest replica ever votes for two distinct blocks in the same view. -/
theorem CarryInv.honest_vote_unique {P V : Type*} [Fintype P]
    {leader : ℕ → P} {f ρ : ℕ} {F : Finset P} {st : CarryState P V}
    (hinv : CarryInv leader f ρ F st) {i : P} (hi : i ∉ F) {b₁ b₂ : Block P V}
    (h₁ : CarryMsg.vote b₁ i ∈ st.network) (h₂ : CarryMsg.vote b₂ i ∈ st.network)
    (hv : b₁.view = b₂.view) : b₁ = b₂ := by
  have hv₁ := (hinv.vote_iff_votedIn i hi b₁).mp h₁
  have hv₂ := (hinv.vote_iff_votedIn i hi b₂).mp h₂
  rw [hv] at hv₁
  exact Option.some.inj (hv₁.symm.trans hv₂)

/-- No honest replica ever both votes for a block in view `v` and signs `empty(v)`. -/
theorem CarryInv.honest_vote_not_empty {P V : Type*} [Fintype P]
    {leader : ℕ → P} {f ρ : ℕ} {F : Finset P} {st : CarryState P V}
    (hinv : CarryInv leader f ρ F st) {i : P} (hi : i ∉ F) {b : Block P V}
    (hv : CarryMsg.vote b i ∈ st.network) (he : CarryMsg.emptyShare b.view i ∈ st.network) :
    False := by
  have h1 := (hinv.vote_iff_votedIn i hi b).mp hv
  have h2 := (hinv.abstained_bounds i hi b.view ((hinv.empty_iff_abstained i hi b.view).mp he)).2.2
  rw [h1] at h2
  simp at h2

/-- Any block with a valid QC in a reachable state is Carry-valid. -/
theorem CarryInv.qc_carryValid {P V : Type*} [Fintype P]
    {leader : ℕ → P} {f ρ : ℕ} {F : Finset P} {st : CarryState P V}
    (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinv : CarryInv leader f ρ F st) {b : Block P V} {vs : Finset P}
    (hqc : HasValidQC f st.network b vs) : b.CarryValidIn f ρ st.network := by
  rcases hqc with rfl | ⟨_, _, hcard, hvot⟩
  · trivial
  · obtain ⟨p, hp, hhon⟩ := quorum_has_honest hn hF hcard
    exact (hinv.vote_valid p hhon b (hvot p hp)).2.2.1

/-! ### Definitions 1, 2, and 3: `ρ`-isolation, Liveness, and Linearity -/

/-- Definition 1 (`main.tex:232-235, 772`): a proposal view `v` is *not* `ρ`-isolated under
leader schedule `leader` and Byzantine set `F` when there exist two honest views `x` and `y`
bracketing `v` within span `ρ`: `x < v < y ≤ x + ρ`. `IsRhoIsolated` is the negation. -/
@[expose] def IsRhoIsolated {P : Type*} (leader : ℕ → P) (F : Finset P) (ρ v : ℕ) : Prop :=
  ¬ ∃ x y, leader x ∉ F ∧ leader y ∉ F ∧ x < v ∧ v < y ∧ y ≤ x + ρ

/-- A view-by-view execution trace of Carry-the-Tail, recording the global reachable state
`state v` at the start of view `v` (with honest replicas synchronized at `currentView = v` for
every view `v ≥ 1`). -/
structure ViewTrace {P : Type*} (V : Type*) [Fintype P] [DecidableEq P]
    (leader : ℕ → P) (f ρ : ℕ) (F : Finset P) where
  /-- Global protocol state at the start of view `v` (`v ≥ 1`; `state 0 = initCarryState`). -/
  state : ℕ → CarryState P V
  /-- Every trace state is reachable from `initCarryState P V`. -/
  reachable : ∀ v, CarryReachable leader f ρ F (state v)
  /-- Network messages accumulate monotonically across views. -/
  net_mono : ∀ v, (state v).network ⊆ (state (v + 1)).network
  /-- Committed logs accumulate monotonically across views. -/
  committed_mono : ∀ v i, ((state v).replicas i).committed ⊆ ((state (v + 1)).replicas i).committed
  /-- View synchronization: at the start of view `v ≥ 1`, every honest replica is in view `v`. -/
  view_sync : ∀ v ≥ 1, ∀ i ∉ F, ((state v).replicas i).currentView = v

/-- Definition 2 (Liveness, `main.tex:258-260, 1217-1219`): in a view trace `tr`, for every
bound `k : ℕ`, there exists a view `v` and an honest replica `i ∉ F` that has committed a
finite set `S` of at least `k` distinct positive-view blocks proposed by honest leaders. -/
@[expose] def SatisfiesLiveness {P V : Type*} [Fintype P] [DecidableEq P]
    {leader : ℕ → P} {f ρ : ℕ} {F : Finset P}
    (tr : ViewTrace V leader f ρ F) : Prop :=
  ∀ k : ℕ, ∃ (v : ℕ) (i : P) (S : Finset (Block P V)),
    i ∉ F ∧ k ≤ S.card ∧
    ∀ b ∈ S, Committed (tr.state v) i b ∧ 0 < b.view ∧ leader b.view ∉ F

end Papers.arxiv_2508_12173
