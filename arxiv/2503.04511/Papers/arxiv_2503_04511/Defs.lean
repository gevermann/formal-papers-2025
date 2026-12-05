module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Hovhannes A.
   Harutyunyan, "Source-Oblivious Broadcast", arXiv:2503.04511,
   https://arxiv.org/abs/2503.04511. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Source-Oblivious Broadcast: Core Definitions and Lower Bounds

This module defines the general synchronous broadcast model and the fully-adaptive
source-oblivious (universal-list) broadcast model from Pierre Fraigniaud and
Hovhannes A. Harutyunyan, *Source-Oblivious Broadcast* (`arXiv:2503.04511`),
together with basic structural properties, the information-theoretic `⌈log₂ n⌉`
lower bound, the prefix-skipping lemma for fully-adaptive universal lists, and the
leading-ones function `L(n)`.

## Main definitions

* `Papers.arxiv_2503_04511.BroadcastProtocol`: a general round-by-round broadcast
  schedule where each informed vertex calls at most one neighbor per round.
* `Papers.arxiv_2503_04511.broadcastTimeFrom` / `broadcastTime`: the minimum
  number of rounds `b(G, s)` and `b(G) = max_s b(G, s)` in `ℕ∞`.
* `Papers.arxiv_2503_04511.UniversalListScheme`: a source-oblivious collection of
  duplicate-free neighbor lists `(ℓ_v)_{v ∈ V(G)}`.
* `Papers.arxiv_2503_04511.faBroadcastTimeFrom` / `faBroadcastTime`: the
  fully-adaptive source-oblivious broadcast times `b_fa(G, s, L)` and `b_fa(G)` in `ℕ∞`.
* `Papers.arxiv_2503_04511.leadingOnes`: the number `L(x)` of consecutive leading
  `1`s in the binary representation of `x - 1`.

## Main results

* `clog_two_le_broadcastTimeFrom`, `clog_two_le_broadcastTime`,
  `clog_two_le_faBroadcastTime`: information-theoretic lower bound `⌈log₂ |V|⌉`.
* `broadcastTime_le_faBroadcastTime`: `b(G) ≤ b_fa(G)`.
* `UniversalListScheme.informed_of_split`: prefix-skipping round bound for
  fully-adaptive universal lists.
* `leadingOnes_eq_sub_sub_one`: `L(2^m - 2^k - r) = m - k - 1` for
  `0 ≤ k ≤ m - 2` and `0 ≤ r < 2^k`.
-/

public section

namespace Papers.arxiv_2503_04511

section GeneralBroadcast

variable {V W : Type*}

/-- A synchronous general broadcast schedule on a simple graph `G`. At round `r` (0-indexed),
each informed vertex `v` transmits the message to `call r v` (if `some u`), which must be
a neighbor of `v` in `G`. -/
@[ext]
structure BroadcastProtocol (G : SimpleGraph V) where
  /-- The neighbor (if any) called by vertex `v` during round `r + 1`. -/
  call : ℕ → V → Option V
  /-- Every call is along an edge of `G`. -/
  adj_of_call : ∀ r v u, call r v = some u → G.Adj v u

/-- The set of vertices informed after `r` rounds of `P` starting from source `s`. -/
def BroadcastProtocol.informed {G : SimpleGraph V} (P : BroadcastProtocol G) (s : V) :
    ℕ → Set V
  | 0 => {s}
  | r + 1 => P.informed s r ∪ { u | ∃ v ∈ P.informed s r, P.call r v = some u }

@[simp]
theorem BroadcastProtocol.informed_zero {G : SimpleGraph V} (P : BroadcastProtocol G) (s : V) :
    P.informed s 0 = {s} := by
  rfl

theorem BroadcastProtocol.informed_succ {G : SimpleGraph V} (P : BroadcastProtocol G) (s : V)
    (r : ℕ) :
    P.informed s (r + 1) =
      P.informed s r ∪ { u | ∃ v ∈ P.informed s r, P.call r v = some u } := by
  rfl

theorem BroadcastProtocol.mem_informed_succ {G : SimpleGraph V} (P : BroadcastProtocol G)
    (s : V) (r : ℕ) {u : V} :
    u ∈ P.informed s (r + 1) ↔
      u ∈ P.informed s r ∨ ∃ v ∈ P.informed s r, P.call r v = some u := by
  rfl

theorem BroadcastProtocol.informed_subset_succ {G : SimpleGraph V} (P : BroadcastProtocol G)
    (s : V) (r : ℕ) : P.informed s r ⊆ P.informed s (r + 1) :=
  Set.subset_union_left

theorem BroadcastProtocol.informed_mono {G : SimpleGraph V} (P : BroadcastProtocol G) (s : V) :
    Monotone (P.informed s) :=
  monotone_nat_of_le_succ fun r ↦ P.informed_subset_succ s r

theorem BroadcastProtocol.self_mem_informed {G : SimpleGraph V} (P : BroadcastProtocol G)
    (s : V) (r : ℕ) : s ∈ P.informed s r :=
  P.informed_mono s (Nat.zero_le r) rfl

/-- Embed a broadcast protocol from a spanning subgraph `G ≤ H` into `H`. -/
def BroadcastProtocol.ofLe {G H : SimpleGraph V} (h : G ≤ H) (P : BroadcastProtocol G) :
    BroadcastProtocol H where
  call := P.call
  adj_of_call r v u hcall := h (P.adj_of_call r v u hcall)

@[simp]
theorem BroadcastProtocol.ofLe_call {G H : SimpleGraph V} (h : G ≤ H) (P : BroadcastProtocol G) :
    (P.ofLe h).call = P.call := by
  rfl

@[simp]
theorem BroadcastProtocol.informed_ofLe {G H : SimpleGraph V} (h : G ≤ H)
    (P : BroadcastProtocol G) (s : V) (r : ℕ) :
    (P.ofLe h).informed s r = P.informed s r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [informed_succ, informed_succ, ih, ofLe_call]

/-- Transport a broadcast protocol along a graph isomorphism `e : G ≃g H`. -/
def BroadcastProtocol.mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (P : BroadcastProtocol G) : BroadcastProtocol H where
  call r w := (P.call r (e.symm w)).map e
  adj_of_call r w u hcall := by
    rcases Option.map_eq_some_iff.mp hcall with ⟨v, hv, rfl⟩
    have hadj := P.adj_of_call r (e.symm w) v hv
    simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hadj

@[simp]
theorem BroadcastProtocol.mapIso_call {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (P : BroadcastProtocol G) (r : ℕ) (w : W) :
    (P.mapIso e).call r w = (P.call r (e.symm w)).map e := by
  rfl

theorem BroadcastProtocol.informed_mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (P : BroadcastProtocol G) (s : V) (r : ℕ) :
    (P.mapIso e).informed (e s) r = e '' P.informed s r := by
  induction r with
  | zero => simp [informed_zero]
  | succ r ih =>
    ext w
    rw [informed_succ, ih, informed_succ]
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, mapIso_call,
      Option.map_eq_some_iff]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨v, ⟨x, hx, rfl⟩, y, hy, rfl⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      · refine ⟨y, Or.inr ⟨x, hx, ?_⟩, rfl⟩
        simpa [e.symm_apply_apply] using hy
    · rintro ⟨y, hy | ⟨x, hx, hcall⟩, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨e x, ⟨x, hx, rfl⟩, y, by simpa [e.symm_apply_apply] using hcall, rfl⟩

/-- At each round the number of informed vertices at most doubles, so after `r` rounds
at most `2 ^ r` vertices are informed. -/
theorem BroadcastProtocol.ncard_informed_le_two_pow [Finite V] {G : SimpleGraph V}
    (P : BroadcastProtocol G) (s : V) (r : ℕ) :
    (P.informed s r).ncard ≤ 2 ^ r := by
  classical
  induction r with
  | zero => simp [informed_zero]
  | succ r ih =>
    have hfin : (P.informed s r).Finite := Set.toFinite _
    have hfin2 : (P.informed s (r + 1)).Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfin2]
    rw [Set.ncard_eq_toFinset_card _ hfin] at ih
    let target : V → Finset V := fun v ↦
      match P.call r v with
      | some u => {u}
      | none => ∅
    have hsub : hfin2.toFinset ⊆ hfin.toFinset ∪ hfin.toFinset.biUnion target := by
      intro u hu
      rw [Set.Finite.mem_toFinset, BroadcastProtocol.mem_informed_succ] at hu
      rw [Finset.mem_union, Finset.mem_biUnion]
      rcases hu with hu | ⟨v, hv, hcall⟩
      · exact Or.inl (hfin.mem_toFinset.mpr hu)
      · exact Or.inr ⟨v, hfin.mem_toFinset.mpr hv, by simp [target, hcall]⟩
    have hcard_target : ∀ v, (target v).card ≤ 1 := fun v ↦ by
      cases hcall : P.call r v <;> simp [target, hcall]
    have hbi : (hfin.toFinset.biUnion target).card ≤ hfin.toFinset.card := by
      calc (hfin.toFinset.biUnion target).card
          ≤ ∑ v ∈ hfin.toFinset, (target v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ hfin.toFinset, 1 := Finset.sum_le_sum fun v _ ↦ hcard_target v
        _ = hfin.toFinset.card := by simp
    calc hfin2.toFinset.card
        ≤ (hfin.toFinset ∪ hfin.toFinset.biUnion target).card := Finset.card_le_card hsub
      _ ≤ hfin.toFinset.card + (hfin.toFinset.biUnion target).card := Finset.card_union_le _ _
      _ ≤ hfin.toFinset.card + hfin.toFinset.card := by omega
      _ ≤ 2 ^ r + 2 ^ r := by omega
      _ = 2 ^ (r + 1) := by ring

/-- If a general broadcast protocol informs all of `V` in `r` rounds, then `⌈log₂ |V|⌉ ≤ r`. -/
theorem BroadcastProtocol.clog_two_le_of_informed_eq_univ [Fintype V] {G : SimpleGraph V}
    (P : BroadcastProtocol G) {s : V} {r : ℕ} (h : P.informed s r = Set.univ) :
    Nat.clog 2 (Fintype.card V) ≤ r := by
  have hle := P.ncard_informed_le_two_pow s r
  rw [h, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle

/-- The general broadcast time `b(G, s)` from source `s` in graph `G`, valued in `ℕ∞`
(`⊤` if no finite protocol informs all vertices from `s`). -/
noncomputable def broadcastTimeFrom (G : SimpleGraph V) (s : V) : ℕ∞ :=
  sInf { t : ℕ∞ | ∃ (r : ℕ) (P : BroadcastProtocol G), t = (r : ℕ∞) ∧ P.informed s r = Set.univ }

/-- The general broadcast time `b(G) = max_{s ∈ V} b(G, s)` of graph `G`, valued in `ℕ∞`. -/
noncomputable def broadcastTime (G : SimpleGraph V) : ℕ∞ :=
  ⨆ s : V, broadcastTimeFrom G s

theorem broadcastTimeFrom_le_of_informed {G : SimpleGraph V} {s : V} {r : ℕ}
    (P : BroadcastProtocol G) (h : P.informed s r = Set.univ) :
    broadcastTimeFrom G s ≤ r :=
  csInf_le (OrderBot.bddBelow _) ⟨r, P, rfl, h⟩

theorem broadcastTimeFrom_le_iff {G : SimpleGraph V} {s : V} {r : ℕ} :
    broadcastTimeFrom G s ≤ r ↔ ∃ P : BroadcastProtocol G, P.informed s r = Set.univ := by
  constructor
  · intro hle
    by_contra hne
    have hlb : ((r + 1 : ℕ) : ℕ∞) ≤ broadcastTimeFrom G s := by
      refine le_csInf ?_ ?_
      · by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [broadcastTimeFrom, hempty, sInf_empty] at hle
        simp at hle
      · rintro t ⟨r', P, rfl, hP⟩
        have hlt : r < r' := by
          by_contra hge
          push Not at hge
          have huniv : P.informed s r = Set.univ :=
            Set.eq_univ_of_subset (P.informed_mono s hge) hP
          exact hne ⟨P, huniv⟩
        exact_mod_cast hlt
    have : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := hlb.trans hle
    exact absurd (Nat.cast_le.mp this) (by omega)
  · rintro ⟨P, hP⟩
    exact broadcastTimeFrom_le_of_informed P hP

theorem broadcastTime_le_iff {G : SimpleGraph V} {r : ℕ} :
    broadcastTime G ≤ r ↔ ∀ s : V, ∃ P : BroadcastProtocol G, P.informed s r = Set.univ := by
  simp only [broadcastTime, iSup_le_iff, broadcastTimeFrom_le_iff]

theorem broadcastTimeFrom_le_broadcastTime (G : SimpleGraph V) (s : V) :
    broadcastTimeFrom G s ≤ broadcastTime G :=
  le_iSup (broadcastTimeFrom G) s

theorem broadcastTime_le_of_forall {G : SimpleGraph V} {t : ℕ∞}
    (h : ∀ s : V, broadcastTimeFrom G s ≤ t) : broadcastTime G ≤ t :=
  iSup_le h

theorem broadcastTimeFrom_anti {G H : SimpleGraph V} (h : G ≤ H) (s : V) :
    broadcastTimeFrom H s ≤ broadcastTimeFrom G s := by
  refine le_sInf ?_
  rintro t ⟨r, P, rfl, hP⟩
  exact broadcastTimeFrom_le_of_informed (P.ofLe h) (by simpa using hP)

theorem broadcastTime_anti {G H : SimpleGraph V} (h : G ≤ H) :
    broadcastTime H ≤ broadcastTime G :=
  iSup_mono fun s ↦ broadcastTimeFrom_anti h s

theorem broadcastTimeFrom_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : V) :
    broadcastTimeFrom H (e s) = broadcastTimeFrom G s := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro t ⟨r, P, rfl, hP⟩
    refine broadcastTimeFrom_le_of_informed (P.mapIso e) ?_
    rw [BroadcastProtocol.informed_mapIso, hP, Set.image_univ, e.surjective.range_eq]
  · refine le_sInf ?_
    rintro t ⟨r, P, rfl, hP⟩
    have h' : (P.mapIso e.symm).informed s r = Set.univ := by
      have hs : e.symm (e s) = s := e.symm_apply_apply s
      rw [← hs, BroadcastProtocol.informed_mapIso, hP, Set.image_univ, e.symm.surjective.range_eq]
    exact broadcastTimeFrom_le_of_informed (P.mapIso e.symm) h'

theorem broadcastTime_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    broadcastTime H = broadcastTime G := by
  unfold broadcastTime
  rw [← e.surjective.iSup_comp]
  exact iSup_congr fun s ↦ broadcastTimeFrom_congr e s

/-- Information-theoretic lower bound `⌈log₂ |V|⌉ ≤ b(G, s)`. -/
theorem clog_two_le_broadcastTimeFrom [Fintype V] (G : SimpleGraph V) (s : V) :
    (Nat.clog 2 (Fintype.card V) : ℕ∞) ≤ broadcastTimeFrom G s := by
  refine le_sInf ?_
  rintro t ⟨r, P, rfl, hP⟩
  exact_mod_cast P.clog_two_le_of_informed_eq_univ hP

/-- Information-theoretic lower bound `⌈log₂ |V|⌉ ≤ b(G)` for every nonempty finite graph. -/
theorem clog_two_le_broadcastTime [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (Nat.clog 2 (Fintype.card V) : ℕ∞) ≤ broadcastTime G := by
  obtain ⟨s⟩ := ‹Nonempty V›
  exact (clog_two_le_broadcastTimeFrom G s).trans (le_iSup (broadcastTimeFrom G) s)

end GeneralBroadcast

section FullyAdaptiveBroadcast

variable {V W : Type*}

/-- The first element of list `l` not belonging to `S`, or `none` if all elements of `l` lie in `S`.
This captures the fully-adaptive skipping rule: an informed vertex skips all already-informed
neighbors in its list and transmits to the first uninformed neighbor. -/
noncomputable def firstUninformed (S : Set V) : List V → Option V
  | [] => none
  | u :: rest =>
    have := Classical.propDecidable (u ∈ S)
    if u ∈ S then firstUninformed S rest else some u

@[simp]
theorem firstUninformed_nil (S : Set V) : firstUninformed S [] = none := by
  rfl

theorem firstUninformed_cons_of_mem {S : Set V} {u : V} (hu : u ∈ S) (rest : List V) :
    firstUninformed S (u :: rest) = firstUninformed S rest := by
  simp [firstUninformed, hu]

theorem firstUninformed_cons_of_notMem {S : Set V} {u : V} (hu : u ∉ S) (rest : List V) :
    firstUninformed S (u :: rest) = some u := by
  simp [firstUninformed, hu]

theorem firstUninformed_append_of_forall_mem {S : Set V} {l₁ l₂ : List V}
    (h : ∀ x ∈ l₁, x ∈ S) :
    firstUninformed S (l₁ ++ l₂) = firstUninformed S l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a t ih =>
    rw [List.cons_append, firstUninformed_cons_of_mem (h a List.mem_cons_self)]
    exact ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)

theorem firstUninformed_append_of_eq_some {S : Set V} {l₁ l₂ : List V} {u : V}
    (h : firstUninformed S l₁ = some u) :
    firstUninformed S (l₁ ++ l₂) = some u := by
  induction l₁ with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a ∈ S
    · rw [firstUninformed_cons_of_mem ha] at h
      rw [List.cons_append, firstUninformed_cons_of_mem ha]
      exact ih h
    · rw [firstUninformed_cons_of_notMem ha] at h
      rw [List.cons_append, firstUninformed_cons_of_notMem ha]
      exact h

theorem mem_and_notMem_of_firstUninformed_eq_some {S : Set V} {l : List V} {u : V}
    (h : firstUninformed S l = some u) : u ∈ l ∧ u ∉ S := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a ∈ S
    · rw [firstUninformed_cons_of_mem ha] at h
      obtain ⟨hm, hnm⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hm, hnm⟩
    · rw [firstUninformed_cons_of_notMem ha] at h
      have : a = u := Option.some.inj h
      subst this
      exact ⟨List.mem_cons_self, ha⟩

theorem firstUninformed_eq_none_iff {S : Set V} {l : List V} :
    firstUninformed S l = none ↔ ∀ x ∈ l, x ∈ S := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a ∈ S
    · rw [firstUninformed_cons_of_mem ha, ih]
      simp [ha]
    · rw [firstUninformed_cons_of_notMem ha]
      constructor
      · intro h; cases h
      · intro h; exact absurd (h a List.mem_cons_self) ha

theorem firstUninformed_map_equiv (e : V ≃ W) (S : Set V) (l : List V) :
    firstUninformed (e '' S) (l.map e) = (firstUninformed S l).map e := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons]
    by_cases ha : a ∈ S
    · have hea : e a ∈ e '' S := ⟨a, ha, rfl⟩
      rw [firstUninformed_cons_of_mem ha, firstUninformed_cons_of_mem hea, ih]
    · have hea : e a ∉ e '' S := by
        rintro ⟨x, hx, hxe⟩
        exact ha (e.injective hxe ▸ hx)
      rw [firstUninformed_cons_of_notMem ha, firstUninformed_cons_of_notMem hea]
      rfl

/-- Number of entries in `l` that do not belong to `S`. -/
noncomputable def countUninformed (S : Set V) : List V → ℕ
  | [] => 0
  | a :: t =>
    have := Classical.propDecidable (a ∈ S)
    (if a ∈ S then 0 else 1) + countUninformed S t

@[simp]
theorem countUninformed_nil (S : Set V) : countUninformed S [] = 0 := by
  rfl

theorem countUninformed_cons_of_mem {S : Set V} {a : V} (ha : a ∈ S) (t : List V) :
    countUninformed S (a :: t) = countUninformed S t := by
  simp [countUninformed, ha]

theorem countUninformed_cons_of_notMem {S : Set V} {a : V} (ha : a ∉ S) (t : List V) :
    countUninformed S (a :: t) = 1 + countUninformed S t := by
  simp [countUninformed, ha]

theorem countUninformed_append (S : Set V) (l₁ l₂ : List V) :
    countUninformed S (l₁ ++ l₂) = countUninformed S l₁ + countUninformed S l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    rw [List.cons_append]
    by_cases ha : a ∈ S
    · rw [countUninformed_cons_of_mem ha, countUninformed_cons_of_mem ha, ih]
    · rw [countUninformed_cons_of_notMem ha, countUninformed_cons_of_notMem ha, ih]
      omega

theorem countUninformed_eq_zero_iff {S : Set V} {l : List V} :
    countUninformed S l = 0 ↔ ∀ x ∈ l, x ∈ S := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a ∈ S
    · rw [countUninformed_cons_of_mem ha, ih]
      simp [ha]
    · rw [countUninformed_cons_of_notMem ha]
      constructor
      · intro h; omega
      · intro h; exact absurd (h a List.mem_cons_self) ha

theorem countUninformed_le_length (S : Set V) (l : List V) :
    countUninformed S l ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a ∈ S
    · rw [countUninformed_cons_of_mem ha, List.length_cons]; omega
    · rw [countUninformed_cons_of_notMem ha, List.length_cons]; omega

theorem countUninformed_anti {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂) (l : List V) :
    countUninformed S₂ l ≤ countUninformed S₁ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha1 : a ∈ S₁
    · rw [countUninformed_cons_of_mem ha1, countUninformed_cons_of_mem (hsub ha1)]
      exact ih
    · rw [countUninformed_cons_of_notMem ha1]
      by_cases ha2 : a ∈ S₂
      · rw [countUninformed_cons_of_mem ha2]; omega
      · rw [countUninformed_cons_of_notMem ha2]; omega

theorem countUninformed_lt_of_mem {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂) {l : List V} {x : V}
    (hx_mem : x ∈ l) (hx1 : x ∉ S₁) (hx2 : x ∈ S₂) :
    countUninformed S₂ l < countUninformed S₁ l := by
  induction l with
  | nil => cases hx_mem
  | cons a t ih =>
    rcases List.mem_cons.mp hx_mem with rfl | hxt
    · rw [countUninformed_cons_of_notMem hx1, countUninformed_cons_of_mem hx2]
      have := countUninformed_anti hsub t
      omega
    · have ih' := ih hxt
      by_cases ha1 : a ∈ S₁
      · rw [countUninformed_cons_of_mem ha1, countUninformed_cons_of_mem (hsub ha1)]
        exact ih'
      · rw [countUninformed_cons_of_notMem ha1]
        by_cases ha2 : a ∈ S₂
        · rw [countUninformed_cons_of_mem ha2]; omega
        · rw [countUninformed_cons_of_notMem ha2]; omega

/-- A source-oblivious universal list scheme on a simple graph `G`: each vertex `v` stores
a duplicate-free ordered list `list v` of neighbors of `v`. -/
@[ext]
structure UniversalListScheme (G : SimpleGraph V) where
  /-- Ordered neighbor list stored at each vertex. -/
  list : V → List V
  /-- Every entry in `list v` is adjacent to `v` in `G`. -/
  adj_of_mem : ∀ v u, u ∈ list v → G.Adj v u
  /-- No vertex appears twice in `list v`. -/
  nodup : ∀ v, (list v).Nodup

/-- The empty universal list scheme (inhabitancy witness). -/
def UniversalListScheme.empty (G : SimpleGraph V) : UniversalListScheme G where
  list _ := []
  adj_of_mem _ _ h := absurd h (List.not_mem_nil)
  nodup _ := List.nodup_nil

instance (G : SimpleGraph V) : Inhabited (UniversalListScheme G) :=
  ⟨UniversalListScheme.empty G⟩

/-- The set of vertices informed after `r` rounds of fully-adaptive broadcast using
universal lists `L` starting from source `s`. -/
noncomputable def UniversalListScheme.informed {G : SimpleGraph V}
    (L : UniversalListScheme G) (s : V) : ℕ → Set V
  | 0 => {s}
  | r + 1 =>
    L.informed s r ∪
      { u | ∃ v ∈ L.informed s r, firstUninformed (L.informed s r) (L.list v) = some u }

@[simp]
theorem UniversalListScheme.informed_zero {G : SimpleGraph V} (L : UniversalListScheme G)
    (s : V) : L.informed s 0 = {s} := by
  rfl

theorem UniversalListScheme.informed_succ {G : SimpleGraph V} (L : UniversalListScheme G)
    (s : V) (r : ℕ) :
    L.informed s (r + 1) =
      L.informed s r ∪
        { u | ∃ v ∈ L.informed s r, firstUninformed (L.informed s r) (L.list v) = some u } := by
  rfl

theorem UniversalListScheme.mem_informed_succ {G : SimpleGraph V} (L : UniversalListScheme G)
    (s : V) (r : ℕ) {u : V} :
    u ∈ L.informed s (r + 1) ↔
      u ∈ L.informed s r ∨
        ∃ v ∈ L.informed s r, firstUninformed (L.informed s r) (L.list v) = some u := by
  rfl

theorem UniversalListScheme.informed_subset_succ {G : SimpleGraph V}
    (L : UniversalListScheme G) (s : V) (r : ℕ) :
    L.informed s r ⊆ L.informed s (r + 1) :=
  Set.subset_union_left

theorem UniversalListScheme.informed_mono {G : SimpleGraph V} (L : UniversalListScheme G)
    (s : V) : Monotone (L.informed s) :=
  monotone_nat_of_le_succ fun r ↦ L.informed_subset_succ s r

theorem UniversalListScheme.self_mem_informed {G : SimpleGraph V} (L : UniversalListScheme G)
    (s : V) (r : ℕ) : s ∈ L.informed s r :=
  L.informed_mono s (Nat.zero_le r) rfl

/-- Executing a fully-adaptive universal list scheme `L` from source `s` defines a valid
general broadcast protocol on `G`. -/
noncomputable def UniversalListScheme.toBroadcastProtocol {G : SimpleGraph V}
    (L : UniversalListScheme G) (s : V) : BroadcastProtocol G where
  call r v := firstUninformed (L.informed s r) (L.list v)
  adj_of_call _ v u h := L.adj_of_mem v u (mem_and_notMem_of_firstUninformed_eq_some h).1

@[simp]
theorem UniversalListScheme.toBroadcastProtocol_call {G : SimpleGraph V}
    (L : UniversalListScheme G) (s : V) (r : ℕ) (v : V) :
    (L.toBroadcastProtocol s).call r v = firstUninformed (L.informed s r) (L.list v) := by
  rfl

@[simp]
theorem UniversalListScheme.informed_toBroadcastProtocol {G : SimpleGraph V}
    (L : UniversalListScheme G) (s : V) (r : ℕ) :
    (L.toBroadcastProtocol s).informed s r = L.informed s r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [BroadcastProtocol.informed_succ, informed_succ, ih]
    simp

/-- Embed a universal list scheme from a spanning subgraph `G ≤ H` into `H`. -/
def UniversalListScheme.ofLe {G H : SimpleGraph V} (h : G ≤ H)
    (L : UniversalListScheme G) : UniversalListScheme H where
  list := L.list
  adj_of_mem v u hu := h (L.adj_of_mem v u hu)
  nodup := L.nodup

@[simp]
theorem UniversalListScheme.ofLe_list {G H : SimpleGraph V} (h : G ≤ H)
    (L : UniversalListScheme G) : (L.ofLe h).list = L.list := by
  rfl

@[simp]
theorem UniversalListScheme.informed_ofLe {G H : SimpleGraph V} (h : G ≤ H)
    (L : UniversalListScheme G) (s : V) (r : ℕ) :
    (L.ofLe h).informed s r = L.informed s r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [informed_succ, informed_succ, ih, ofLe_list]

/-- Transport a universal list scheme along a graph isomorphism `e : G ≃g H`. -/
def UniversalListScheme.mapIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (L : UniversalListScheme G) : UniversalListScheme H where
  list w := (L.list (e.symm w)).map e
  adj_of_mem w u hu := by
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    have hadj := L.adj_of_mem (e.symm w) v hv
    simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hadj
  nodup w := (L.nodup (e.symm w)).map e.injective

@[simp]
theorem UniversalListScheme.mapIso_list {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (L : UniversalListScheme G) (w : W) :
    (L.mapIso e).list w = (L.list (e.symm w)).map e := by
  rfl

theorem UniversalListScheme.informed_mapIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (L : UniversalListScheme G) (s : V) (r : ℕ) :
    (L.mapIso e).informed (e s) r = e '' L.informed s r := by
  induction r with
  | zero => simp [informed_zero]
  | succ r ih =>
    ext w
    rw [informed_succ, ih, informed_succ]
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, mapIso_list]
    have hmap : ∀ x : V,
        firstUninformed (e '' L.informed s r) ((L.list x).map e) =
          (firstUninformed (L.informed s r) (L.list x)).map e := fun x ↦
      firstUninformed_map_equiv e.toEquiv (L.informed s r) (L.list x)
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨v, ⟨x, hx, rfl⟩, hcall⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      · rw [e.symm_apply_apply, hmap] at hcall
        rcases Option.map_eq_some_iff.mp hcall with ⟨y, hy, rfl⟩
        exact ⟨y, Or.inr ⟨x, hx, hy⟩, rfl⟩
    · rintro ⟨y, hy | ⟨x, hx, hcall⟩, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · refine Or.inr ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
        rw [e.symm_apply_apply, hmap, hcall]
        rfl

/-- Master prefix-skipping lemma for fully-adaptive broadcast: if `v` is informed by round `t₀`,
`L.list v = l₁ ++ y :: l₂`, and at most `k` entries of `l₁` are still uninformed at round `t₀`,
then `y` is informed by round `t₀ + k + 1`. -/
theorem UniversalListScheme.informed_of_split {G : SimpleGraph V}
    (L : UniversalListScheme G) (s : V) {v y : V} {l₁ l₂ : List V}
    (hlist : L.list v = l₁ ++ y :: l₂) :
    ∀ {k t₀ : ℕ}, v ∈ L.informed s t₀ →
      countUninformed (L.informed s t₀) l₁ ≤ k →
      y ∈ L.informed s (t₀ + k + 1) := by
  intro k
  induction k with
  | zero =>
    intro t₀ hv hcount
    have hall : ∀ x ∈ l₁, x ∈ L.informed s t₀ :=
      countUninformed_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcount)
    by_cases hy : y ∈ L.informed s t₀
    · exact L.informed_subset_succ s t₀ hy
    · rw [Nat.add_zero, mem_informed_succ]
      right
      refine ⟨v, hv, ?_⟩
      rw [hlist, firstUninformed_append_of_forall_mem hall, firstUninformed_cons_of_notMem hy]
  | succ k ih =>
    intro t₀ hv hcount
    cases hfu : firstUninformed (L.informed s t₀) l₁ with
    | none =>
      have hall : ∀ x ∈ l₁, x ∈ L.informed s t₀ := firstUninformed_eq_none_iff.mp hfu
      have hy1 : y ∈ L.informed s (t₀ + 1) := by
        by_cases hy : y ∈ L.informed s t₀
        · exact L.informed_subset_succ s t₀ hy
        · rw [mem_informed_succ]
          right
          refine ⟨v, hv, ?_⟩
          rw [hlist, firstUninformed_append_of_forall_mem hall, firstUninformed_cons_of_notMem hy]
      exact L.informed_mono s (by omega) hy1
    | some x =>
      obtain ⟨hx_mem, hx_not⟩ := mem_and_notMem_of_firstUninformed_eq_some hfu
      have hx_next : x ∈ L.informed s (t₀ + 1) := by
        rw [mem_informed_succ]
        right
        refine ⟨v, hv, ?_⟩
        rw [hlist]
        exact firstUninformed_append_of_eq_some hfu
      have hlt :
          countUninformed (L.informed s (t₀ + 1)) l₁ <
            countUninformed (L.informed s t₀) l₁ :=
        countUninformed_lt_of_mem (L.informed_subset_succ s t₀) hx_mem hx_not hx_next
      have hnext_count : countUninformed (L.informed s (t₀ + 1)) l₁ ≤ k := by omega
      have hres := ih (L.informed_subset_succ s t₀ hv) hnext_count
      have heq : t₀ + 1 + k + 1 = t₀ + (k + 1) + 1 := by omega
      exact heq ▸ hres

/-- Convenient specialization of `informed_of_split`: if `L.list v = pref ++ mid ++ y :: rest`
and all vertices in `pref` are already informed at round `t₀` alongside `v`, then `y` is
informed by round `t₀ + mid.length + 1`. -/
theorem UniversalListScheme.informed_of_prefix_mid {G : SimpleGraph V}
    (L : UniversalListScheme G) (s : V) {v y : V} {pref mid rest : List V} {t₀ : ℕ}
    (hlist : L.list v = pref ++ mid ++ y :: rest) (hv : v ∈ L.informed s t₀)
    (hpref : ∀ x ∈ pref, x ∈ L.informed s t₀) :
    y ∈ L.informed s (t₀ + mid.length + 1) := by
  refine L.informed_of_split s (l₁ := pref ++ mid) (l₂ := rest)
    (by simpa [List.append_assoc] using hlist) hv ?_
  rw [countUninformed_append, countUninformed_eq_zero_iff.mpr hpref, zero_add]
  exact countUninformed_le_length _ _

/-- The fully-adaptive source-oblivious broadcast time `b_fa(G, s, L)` from source `s`
under list scheme `L`, valued in `ℕ∞`. -/
noncomputable def faBroadcastTimeFrom (G : SimpleGraph V) (s : V)
    (L : UniversalListScheme G) : ℕ∞ :=
  sInf { t : ℕ∞ | ∃ r : ℕ, t = (r : ℕ∞) ∧ L.informed s r = Set.univ }

/-- The fully-adaptive source-oblivious broadcast time `b_fa(G) = min_L max_s b_fa(G, s, L)`
of graph `G`, valued in `ℕ∞`. -/
noncomputable def faBroadcastTime (G : SimpleGraph V) : ℕ∞ :=
  ⨅ L : UniversalListScheme G, ⨆ s : V, faBroadcastTimeFrom G s L

theorem faBroadcastTimeFrom_le_of_informed {G : SimpleGraph V} {s : V}
    {L : UniversalListScheme G} {r : ℕ} (h : L.informed s r = Set.univ) :
    faBroadcastTimeFrom G s L ≤ r :=
  csInf_le (OrderBot.bddBelow _) ⟨r, rfl, h⟩

theorem faBroadcastTimeFrom_le_iff {G : SimpleGraph V} {s : V}
    {L : UniversalListScheme G} {r : ℕ} :
    faBroadcastTimeFrom G s L ≤ r ↔ L.informed s r = Set.univ := by
  constructor
  · intro hle
    by_contra hne
    have hlb : ((r + 1 : ℕ) : ℕ∞) ≤ faBroadcastTimeFrom G s L := by
      refine le_csInf ?_ ?_
      · by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [faBroadcastTimeFrom, hempty, sInf_empty] at hle
        simp at hle
      · rintro t ⟨r', rfl, hL⟩
        have hlt : r < r' := by
          by_contra hge
          push Not at hge
          exact hne (Set.eq_univ_of_subset (L.informed_mono s hge) hL)
        exact_mod_cast hlt
    have : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := hlb.trans hle
    exact absurd (Nat.cast_le.mp this) (by omega)
  · exact faBroadcastTimeFrom_le_of_informed

theorem faBroadcastTime_le_of_scheme {G : SimpleGraph V} (L : UniversalListScheme G) {r : ℕ}
    (h : ∀ s : V, L.informed s r = Set.univ) :
    faBroadcastTime G ≤ r :=
  iInf_le_of_le L (iSup_le fun s ↦ faBroadcastTimeFrom_le_of_informed (h s))

theorem faBroadcastTime_le_iff {G : SimpleGraph V} {r : ℕ} :
    faBroadcastTime G ≤ r ↔
      ∃ L : UniversalListScheme G, ∀ s : V, L.informed s r = Set.univ := by
  constructor
  · intro hle
    by_contra hne
    push Not at hne
    have hlb : ((r + 1 : ℕ) : ℕ∞) ≤ faBroadcastTime G := by
      refine le_iInf fun L ↦ ?_
      obtain ⟨s, hs⟩ := hne L
      have hnot : ¬ faBroadcastTimeFrom G s L ≤ r := by
        rwa [faBroadcastTimeFrom_le_iff]
      have hgt : (r : ℕ∞) < faBroadcastTimeFrom G s L := lt_of_not_ge hnot
      have hsucc : ((r + 1 : ℕ) : ℕ∞) ≤ faBroadcastTimeFrom G s L := by
        cases hval : faBroadcastTimeFrom G s L with
        | top => exact le_top
        | coe m =>
          rw [hval] at hgt
          exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
      exact hsucc.trans (le_iSup (fun s ↦ faBroadcastTimeFrom G s L) s)
    have : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := hlb.trans hle
    exact absurd (Nat.cast_le.mp this) (by omega)
  · rintro ⟨L, hL⟩
    exact faBroadcastTime_le_of_scheme L hL

theorem broadcastTimeFrom_le_faBroadcastTimeFrom {G : SimpleGraph V} (s : V)
    (L : UniversalListScheme G) :
    broadcastTimeFrom G s ≤ faBroadcastTimeFrom G s L := by
  refine le_sInf ?_
  rintro t ⟨r, rfl, hL⟩
  exact broadcastTimeFrom_le_of_informed (L.toBroadcastProtocol s) (by simpa using hL)

theorem broadcastTime_le_faBroadcastTime (G : SimpleGraph V) :
    broadcastTime G ≤ faBroadcastTime G :=
  le_iInf fun L ↦ iSup_mono fun s ↦ broadcastTimeFrom_le_faBroadcastTimeFrom s L

theorem clog_two_le_faBroadcastTime [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (Nat.clog 2 (Fintype.card V) : ℕ∞) ≤ faBroadcastTime G :=
  (clog_two_le_broadcastTime G).trans (broadcastTime_le_faBroadcastTime G)

theorem faBroadcastTime_anti {G H : SimpleGraph V} (h : G ≤ H) :
    faBroadcastTime H ≤ faBroadcastTime G := by
  refine le_iInf fun L ↦ iInf_le_of_le (L.ofLe h) (iSup_mono fun s ↦ ?_)
  refine le_sInf ?_
  rintro t ⟨r, rfl, hL⟩
  exact faBroadcastTimeFrom_le_of_informed (by simpa using hL)

theorem faBroadcastTimeFrom_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : V) (L : UniversalListScheme G) :
    faBroadcastTimeFrom H (e s) (L.mapIso e) = faBroadcastTimeFrom G s L := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro t ⟨r, rfl, hL⟩
    refine faBroadcastTimeFrom_le_of_informed ?_
    rw [UniversalListScheme.informed_mapIso, hL, Set.image_univ, e.surjective.range_eq]
  · refine le_sInf ?_
    rintro t ⟨r, rfl, hL⟩
    refine faBroadcastTimeFrom_le_of_informed ?_
    rw [UniversalListScheme.informed_mapIso] at hL
    ext x
    simp only [Set.mem_univ, iff_true]
    have hx : e x ∈ e '' L.informed s r := hL.symm ▸ Set.mem_univ (e x)
    rcases hx with ⟨y, hy, hye⟩
    exact e.injective hye ▸ hy

theorem faBroadcastTime_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    faBroadcastTime H = faBroadcastTime G := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun L ↦ iInf_le_of_le (L.mapIso e) ?_
    rw [← e.surjective.iSup_comp]
    exact iSup_mono fun s ↦ (faBroadcastTimeFrom_congr e s L).le
  · refine le_iInf fun L ↦ iInf_le_of_le (L.mapIso e.symm) ?_
    rw [← e.symm.surjective.iSup_comp]
    exact iSup_mono fun w ↦ (faBroadcastTimeFrom_congr e.symm w L).le

end FullyAdaptiveBroadcast

section LeadingOnes

/-- For a positive integer `x`, `leadingOnes x` (denoted `L(x)` in the paper) is the number of
consecutive leading `1`s in the binary representation of `x - 1`. -/
def leadingOnes (x : ℕ) : ℕ :=
  ((Nat.digits 2 (x - 1)).reverse.takeWhile (· == 1)).length

@[simp]
theorem leadingOnes_one : leadingOnes 1 = 0 := by
  decide

theorem leadingOnes_twelve : leadingOnes 12 = 1 := by
  decide

private theorem digits_two_length_le : ∀ {k rem : ℕ}, rem < 2 ^ k → (Nat.digits 2 rem).length ≤ k
  | 0, rem, hrem => by
    have : rem = 0 := by omega
    subst this
    simp
  | k + 1, rem, hrem => by
    by_cases h0 : rem = 0
    · subst h0; simp
    · rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero h0), List.length_cons]
      have hhalf : rem / 2 < 2 ^ k := by
        rw [pow_succ] at hrem
        omega
      have := digits_two_length_le hhalf
      omega

private theorem digits_two_pow_sub_one (d : ℕ) :
    Nat.digits 2 (2 ^ d - 1) = List.replicate d 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpos : 0 < 2 ^ (d + 1) - 1 := by
      have : 2 ≤ 2 ^ (d + 1) := Nat.le_self_pow (by omega) 2
      omega
    rw [Nat.digits_def' (by decide : 1 < 2) hpos]
    have hmod : (2 ^ (d + 1) - 1) % 2 = 1 := by
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    have hdiv : (2 ^ (d + 1) - 1) / 2 = 2 ^ d - 1 := by
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    rw [hmod, hdiv, ih, List.replicate_succ]

theorem leadingOnes_two_pow (d : ℕ) : leadingOnes (2 ^ d) = d := by
  unfold leadingOnes
  rw [digits_two_pow_sub_one, List.reverse_replicate]
  have htw : (List.replicate d 1).takeWhile (· == 1) = List.replicate d 1 := by
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ, ih]
  rw [htw, List.length_replicate]

private theorem digits_two_add_mul_two_pow {q rem k : ℕ} (hq : 0 < q) (hrem : rem < 2 ^ k) :
    Nat.digits 2 (rem + q * 2 ^ k) =
      Nat.digits 2 rem ++ List.replicate (k - (Nat.digits 2 rem).length) 0 ++ Nat.digits 2 q := by
  induction k generalizing rem with
  | zero =>
    have hr0 : rem = 0 := by omega
    subst hr0
    simp
  | succ k ih =>
    have hpos : 0 < rem + q * 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      nlinarith
    rw [Nat.digits_def' (by decide : 1 < 2) hpos]
    have hmod : (rem + q * 2 ^ (k + 1)) % 2 = rem % 2 := by
      rw [pow_succ, ← mul_assoc, mul_comm (q * 2 ^ k) 2]
      omega
    have hdiv : (rem + q * 2 ^ (k + 1)) / 2 = rem / 2 + q * 2 ^ k := by
      rw [pow_succ, ← mul_assoc]
      omega
    have hhalf : rem / 2 < 2 ^ k := by
      rw [pow_succ] at hrem
      omega
    rw [hmod, hdiv, ih hhalf]
    by_cases hrem0 : rem = 0
    · subst hrem0
      simp [List.replicate_succ]
    · have hrempos : 0 < rem := Nat.pos_of_ne_zero hrem0
      rw [Nat.digits_def' (by decide : 1 < 2) hrempos]
      have hlen : (Nat.digits 2 (rem / 2)).length ≤ k := digits_two_length_le hhalf
      simp only [List.length_cons, List.cons_append]
      have hsub : k + 1 - ((Nat.digits 2 (rem / 2)).length + 1) =
          k - (Nat.digits 2 (rem / 2)).length := by omega
      rw [hsub]

/-- For every `n = 2^m - 2^k - r` with `0 ≤ k ≤ m - 2` and `0 ≤ r < 2^k`, the binary
representation of `n - 1` has exactly `m - k - 1` leading `1`s. -/
theorem leadingOnes_eq_sub_sub_one {m k r : ℕ} (hk : k + 2 ≤ m) (hr : r < 2 ^ k) :
    leadingOnes (2 ^ m - 2 ^ k - r) = m - k - 1 := by
  unfold leadingOnes
  set t := m - k - 1 with ht_def
  have htpos : 0 < t := by omega
  have hm_eq : m = t + (k + 1) := by omega
  set rem := 2 ^ k - 1 - r with hrem_def
  have hrem_lt : rem < 2 ^ k := by omega
  have hpow_ge : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
  have hval : 2 ^ m - 2 ^ k - r - 1 = rem + (2 ^ t - 1) * 2 ^ (k + 1) := by
    have hmul : (2 ^ t - 1) * 2 ^ (k + 1) = 2 ^ m - 2 ^ (k + 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_add, ← hm_eq]
    rw [hmul]
    omega
  have hqpos : 0 < 2 ^ t - 1 := by
    have : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
    omega
  have hrem_lt2 : rem < 2 ^ (k + 1) := by omega
  rw [hval, digits_two_add_mul_two_pow hqpos hrem_lt2, digits_two_pow_sub_one]
  have hlen_le : (Nat.digits 2 rem).length ≤ k := digits_two_length_le hrem_lt
  have hgap : 1 ≤ k + 1 - (Nat.digits 2 rem).length := by omega
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hgap
  rw [show k + 1 - (Nat.digits 2 rem).length = g + 1 by omega, List.replicate_succ']
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc, List.reverse_cons,
    List.nil_append, List.cons_append]
  have htw : ∀ (a : ℕ) (xs : List ℕ),
      (List.replicate a 1 ++ 0 :: xs).takeWhile (· == 1) = List.replicate a 1 := by
    intro a xs
    induction a with
    | zero => rfl
    | succ a iha => simp [List.replicate_succ, iha]
  rw [htw, List.length_replicate]

/-- For every `k ≥ 0` and every `n` satisfying `2^k < n` and `2 * n ≤ 3 * 2^k` (the
subtraction-free form of `2^k < n ≤ 2^k + 2^(k - 1)`), we have `L(n) = 1` (Remark in §1.3). -/
theorem leadingOnes_eq_one_of_range {k n : ℕ}
    (hlo : 2 ^ k < n) (hhi : 2 * n ≤ 3 * 2 ^ k) :
    leadingOnes n = 1 := by
  have hk : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hlo hhi
    omega
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
  have hpow2 : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    omega
  set r := 2 ^ k + 2 ^ (k - 1) - n
  have hr : r < 2 ^ (k - 1) := by omega
  have hn : n = 2 ^ (k + 1) - 2 ^ (k - 1) - r := by omega
  rw [hn, leadingOnes_eq_sub_sub_one (m := k + 1) (k := k - 1) (by omega) hr]
  omega

/-- Every integer `n ≥ 2` has `leadingOnes n ≥ 1`. -/
theorem one_le_leadingOnes {n : ℕ} (hn : 2 ≤ n) : 1 ≤ leadingOnes n := by
  unfold leadingOnes
  have hne : n - 1 ≠ 0 := by omega
  have hnonnil : (Nat.digits 2 (n - 1)).reverse ≠ [] := by
    simp [Nat.digits_eq_nil_iff_eq_zero, hne]
  have hlast : (Nat.digits 2 (n - 1)).getLast (by simp [Nat.digits_eq_nil_iff_eq_zero, hne]) ≠ 0 :=
    Nat.getLast_digit_ne_zero 2 hne
  have hlt : (Nat.digits 2 (n - 1)).getLast (by simp [Nat.digits_eq_nil_iff_eq_zero, hne]) < 2 :=
    Nat.digits_lt_base (by decide) (List.getLast_mem _)
  have hhead_eq : (Nat.digits 2 (n - 1)).reverse.head hnonnil = 1 := by
    rw [List.head_reverse]
    omega
  cases hrev : (Nat.digits 2 (n - 1)).reverse with
  | nil => exact absurd hrev hnonnil
  | cons a t =>
    simp only [hrev, List.head_cons] at hhead_eq
    subst hhead_eq
    simp

end LeadingOnes

end Papers.arxiv_2503_04511
