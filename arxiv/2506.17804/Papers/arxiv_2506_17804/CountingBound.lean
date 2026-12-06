module

/-
Source paper attribution (adapted work):
- Title: Greedy Gossiping
- Author: Kada K. Williams (2025)
- Source: arXiv:2506.17804v1 (https://arxiv.org/abs/2506.17804v1)
- Copyright: Copyright © 2025 Kada K. Williams
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Warranty disclaimer: Licensed work is provided "as-is" without warranty of any kind
  (CC BY 4.0 §5).
- Adaptation notice: This file is an AI-generated Lean 4 formalization adapted from the source
  paper.
- Non-endorsement: The author and licensor do not endorse this adaptation or its use.
-/

public import Papers.arxiv_2506_17804.NoSelfGossip

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Section 2.4 — Per-Vertex Counting Bounds and the Case $n \le m \le 2n - 6$

This module formalizes Section 2.4 (`main.tex:93-110`) of Kada K. Williams, *Greedy Gossiping*
(`arXiv:2506.17804v1`):

1. **Per-vertex call classifications and counts (`main.tex:95-98`)**:
   - `Papers.arxiv_2506_17804.passesGossipOf`, `Papers.arxiv_2506_17804.informsVertex`:
     predicates for whether call $t$ passes on $v_i$'s gossip or lies on a temporal path informing
     $v_i$.
   - `Papers.arxiv_2506_17804.passingCalls`, `Papers.arxiv_2506_17804.informingCalls`,
     `Papers.arxiv_2506_17804.incidentCalls`, `Papers.arxiv_2506_17804.incidentCallsCard`
     ($d_i$), `Papers.arxiv_2506_17804.unrelatedCalls`,
     `Papers.arxiv_2506_17804.unrelatedCallsCard` ($c_i$).
2. **Lemma 4 (`main.tex:95-104`)**:
   - `Papers.arxiv_2506_17804.knownCard_sub_one_le_card_informingCalls` ($\ge b_i - 1$ informing
     calls) and `Papers.arxiv_2506_17804.hearersCard_sub_one_le_card_passingCalls` ($\ge a_i - 1$
     passing calls).
   - `Papers.arxiv_2506_17804.hearsOwnGossip_of_passes_and_informs`: if a call not involving $v_i$
     both passes on $v_i$'s gossip and informs $v_i$, then $v_i$ hears her own gossip.
   - `Papers.arxiv_2506_17804.hearersCard_sub_incident_add_known_add_unrelated_le`,
     `Papers.arxiv_2506_17804.hearersCard_add_knownCard_add_unrelated_le`,
     `Papers.arxiv_2506_17804.hearersCard_add_knownCard_le`: **Lemma 4**, proving
     $(a_i - 1 - d_i) + (b_i - 1) + c_i \le m$ and $a_i + b_i \le m + 2 + d_i - c_i$ when $v_i$ does
     not hear her own gossip.
3. **Double counting and the regime $n - 1 \le m \le 2n - 6$ (`main.tex:106-110`)**:
   - `Papers.arxiv_2506_17804.sum_incidentCallsCard_eq_two_mul_length`: $\sum_i d_i = 2m$.
   - `Papers.arxiv_2506_17804.two_mul_totalGossip_add_sum_unrelated_le`,
     `Papers.arxiv_2506_17804.two_mul_totalGossip_le`: $2N + \sum_i c_i \le n(m + 2) + 2m$.
   - `Papers.arxiv_2506_17804.two_mul_optimalGossipCount_eq_add_factor`,
     `Papers.arxiv_2506_17804.section24_printed_identity_counterexample`,
     `Papers.arxiv_2506_17804.totalGossip_le_optimalGossipCount_of_le_two_mul_sub_six`: resolution
     of $n - 1 \le m \le 2n - 6$ ($4 \le m' \le n - 1$) under no self-gossip.

## Main declarations

- `Papers.arxiv_2506_17804.passesGossipOf`, `Papers.arxiv_2506_17804.informsVertex`,
  `Papers.arxiv_2506_17804.incidentCallsCard`, `Papers.arxiv_2506_17804.unrelatedCallsCard`
- `Papers.arxiv_2506_17804.hearersCard_add_knownCard_le`,
  `Papers.arxiv_2506_17804.sum_incidentCallsCard_eq_two_mul_length`,
  `Papers.arxiv_2506_17804.two_mul_totalGossip_add_sum_unrelated_le`,
  `Papers.arxiv_2506_17804.two_mul_totalGossip_le`,
  `Papers.arxiv_2506_17804.two_mul_optimalGossipCount_eq_add_factor`,
  `Papers.arxiv_2506_17804.section24_printed_identity_counterexample`,
  `Papers.arxiv_2506_17804.totalGossip_le_optimalGossipCount_of_le_two_mul_sub_six`

## Source correspondence

- `main.tex`, Section 2.4, Lemma 4 (lines 93--110).

## Formalization Notes

See `README.md#formalization-notes` (Item 1): in `main.tex:108` (`arXiv:2506.17804v1`),
subtracting $n(m + 2) + 2m$ from $2n^2 - 2\sum_{j=1}^{m'-1} j$ with $m = 2n - 2 - m'$ yields
$-m'^2 + (n + 3)m' - 4(n - 1) = (m' - 4)(n - 1 - m')$ rather than the printed
$-m'^2 + (n + 3)m' - 4(n + 1) = (m' - 4)(n + 1 - m')$. The literal printed identity is refuted at
$n = 6, m' = 5$ in `section24_printed_identity_counterexample`, while the repaired identity
`two_mul_optimalGossipCount_eq_add_factor` remains non-negative on $4 \le m' \le n - 1$.
-/

public section

namespace Papers.arxiv_2506_17804

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-! ### Section 2.4 — Per-Vertex Call Counts and Lemma 4 (`main.tex:93-110`) -/

/-- Call `t` passes on the gossip of `v` if at least one participant of `calls[t]` knows `v`'s
gossip prior to call `t` (so both participants know `v`'s gossip after call `t`). -/
def passesGossipOf (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) : Prop :=
  ∃ u ∈ calls[t], v ∈ gossipState (calls.take t) u

lemma passesGossipOf_def (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    passesGossipOf calls v t = ∃ u ∈ calls[t], v ∈ gossipState (calls.take t) u := by rfl

lemma passesGossipOf_iff (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    passesGossipOf calls v t ↔ ∃ u ∈ calls[t], v ∈ gossipState (calls.take t) u := by rfl

noncomputable instance instDecidablePassesGossipOf (calls : List (Sym2 V)) (v : V)
    (t : Fin calls.length) : Decidable (passesGossipOf calls v t) :=
  Classical.propDecidable _

/-- Call `t` informs `v` if at least one participant of `calls[t]` reaches `v` via a temporal walk
in the remaining calls `calls.drop (t + 1)`. -/
def informsVertex (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) : Prop :=
  ∃ u ∈ calls[t], u ∈ gossipState (calls.drop ((t : ℕ) + 1)) v

lemma informsVertex_def (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    informsVertex calls v t =
      ∃ u ∈ calls[t], u ∈ gossipState (calls.drop ((t : ℕ) + 1)) v := by rfl

lemma informsVertex_iff (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    informsVertex calls v t ↔
      ∃ u ∈ calls[t], u ∈ gossipState (calls.drop ((t : ℕ) + 1)) v := by rfl

noncomputable instance instDecidableInformsVertex (calls : List (Sym2 V)) (v : V)
    (t : Fin calls.length) : Decidable (informsVertex calls v t) :=
  Classical.propDecidable _

/-- The set of call indices in `calls` that pass on the gossip of `v`. -/
noncomputable def passingCalls (calls : List (Sym2 V)) (v : V) : Finset (Fin calls.length) :=
  Finset.univ.filter fun t ↦ passesGossipOf calls v t

@[simp, grind =]
lemma mem_passingCalls_iff (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    t ∈ passingCalls calls v ↔ passesGossipOf calls v t := by
  simp [passingCalls]

/-- The set of call indices in `calls` that inform `v`. -/
noncomputable def informingCalls (calls : List (Sym2 V)) (v : V) : Finset (Fin calls.length) :=
  Finset.univ.filter fun t ↦ informsVertex calls v t

@[simp, grind =]
lemma mem_informingCalls_iff (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    t ∈ informingCalls calls v ↔ informsVertex calls v t := by
  simp [informingCalls]

/-- The set of call indices in `calls` directly involving `v`. -/
def incidentCalls (calls : List (Sym2 V)) (v : V) : Finset (Fin calls.length) :=
  Finset.univ.filter fun t ↦ v ∈ calls[t]

lemma incidentCalls_def (calls : List (Sym2 V)) (v : V) :
    incidentCalls calls v = Finset.univ.filter fun t ↦ v ∈ calls[t] := by rfl

@[simp, grind =]
lemma mem_incidentCalls_iff (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    t ∈ incidentCalls calls v ↔ v ∈ calls[t] := by
  simp [incidentCalls]

/-- Number of calls directly involving `v` ($d_i$ in Lemma 4; `main.tex:96`). -/
def incidentCallsCard (calls : List (Sym2 V)) (v : V) : ℕ :=
  (incidentCalls calls v).card

lemma incidentCallsCard_def (calls : List (Sym2 V)) (v : V) :
    incidentCallsCard calls v = (incidentCalls calls v).card := by rfl

/-- The set of call indices in `calls` that neither inform `v` nor pass on the gossip of `v`. -/
noncomputable def unrelatedCalls (calls : List (Sym2 V)) (v : V) : Finset (Fin calls.length) :=
  Finset.univ.filter fun t ↦ ¬ informsVertex calls v t ∧ ¬ passesGossipOf calls v t

@[simp, grind =]
lemma mem_unrelatedCalls_iff (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    t ∈ unrelatedCalls calls v ↔ ¬ informsVertex calls v t ∧ ¬ passesGossipOf calls v t := by
  simp [unrelatedCalls]

/-- Number of calls that neither inform `v` nor pass on the gossip of `v` ($c_i$ in Lemma 4;
`main.tex:96`). -/
noncomputable def unrelatedCallsCard (calls : List (Sym2 V)) (v : V) : ℕ :=
  (unrelatedCalls calls v).card

lemma unrelatedCallsCard_def (calls : List (Sym2 V)) (v : V) :
    unrelatedCallsCard calls v = (unrelatedCalls calls v).card := by rfl

/-- If call `t` passes on `v`'s gossip, informs `v`, and does not directly involve `v`, then `v`
hears her own gossip (`main.tex:101`). -/
theorem hearsOwnGossip_of_passes_and_informs {calls : List (Sym2 V)} (hvalid : IsValidCallSeq calls)
    {v : V} {t : Fin calls.length} (hnot_mem : v ∉ calls[t])
    (hpass : passesGossipOf calls v t) (hinf : informsVertex calls v t) :
    HearsOwnGossip calls v := by
  rcases hpass with ⟨u₁, hu₁_mem, hu₁_state⟩
  rcases hinf with ⟨u₂, hu₂_mem, hu₂_state⟩
  have hk : (t : ℕ) + 1 ≤ calls.length := t.isLt
  have hu₂_ne : u₂ ≠ v := fun h ↦ hnot_mem (h ▸ hu₂_mem)
  have hu₂_after : v ∈ gossipState (calls.take ((t : ℕ) + 1)) u₂ := by
    rw [List.take_add_one, List.getElem?_eq_getElem t.isLt, Option.toList_some,
      gossipState_concat]
    have hcall : calls[(t : ℕ)] = calls[t] := rfl
    rw [hcall]
    generalize he : calls[t] = e at hu₁_mem hu₂_mem
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.mem_iff] at hu₁_mem hu₂_mem
      rw [gossipStep_mk]
      simp only [hu₂_mem, ↓reduceIte, mem_union]
      rcases hu₁_mem with rfl | rfl
      · exact Or.inl hu₁_state
      · exact Or.inr hu₁_state
  exact hearsOwnGossip_of_split hvalid hk hu₂_ne hu₂_after hu₂_state

/-- Characterization of `gossipState (s(x, y) :: rest) v` via `gossipState rest v`. -/
lemma mem_gossipState_cons_iff (x y : V) (rest : List (Sym2 V)) (u v : V) :
    u ∈ gossipState (s(x, y) :: rest) v ↔
      if u = x ∨ u = y then
        x ∈ gossipState rest v ∨ y ∈ gossipState rest v
      else
        u ∈ gossipState rest v := by
  rw [← mem_gossipState_reverse_iff, List.reverse_cons, gossipState_concat, gossipStep_mk]
  split_ifs with h
  · simp [mem_gossipState_reverse_iff]
  · exact mem_gossipState_reverse_iff rest v u

/-- There are at least $b_i - 1$ calls that inform $v_i$ (`main.tex:101`). -/
theorem knownCard_sub_one_le_card_informingCalls (calls : List (Sym2 V)) (v : V) :
    knownCard calls v - 1 ≤ (informingCalls calls v).card := by
  induction calls with
  | nil => simp
  | cons e rest ih =>
    let emb : Fin rest.length ↪ Fin (e :: rest).length :=
      ⟨Fin.succ, fun a b hab ↦ Fin.succ_inj.mp hab⟩
    have hinf_rest : ∀ r : Fin rest.length,
        informsVertex (e :: rest) v (emb r) ↔ informsVertex rest v r := by
      intro r
      have hdrop : List.drop ((emb r : ℕ) + 1) (e :: rest) = List.drop ((r : ℕ) + 1) rest := rfl
      have hget : (e :: rest)[emb r] = rest[r] := rfl
      simp only [informsVertex_iff, hdrop, hget]
    have himg_sub : (informingCalls rest v).map emb ⊆ informingCalls (e :: rest) v := by
      intro t ht
      simp only [mem_map, mem_informingCalls_iff] at ht ⊢
      rcases ht with ⟨r, hr, rfl⟩
      exact (hinf_rest r).mpr hr
    induction e using Sym2.ind with
    | _ x y =>
      let zeroIdx : Fin (s(x, y) :: rest).length := ⟨0, by simp⟩
      have hzero_inf :
          informsVertex (s(x, y) :: rest) v zeroIdx ↔
            x ∈ gossipState rest v ∨ y ∈ gossipState rest v := by
        simp [informsVertex_iff, zeroIdx]
      by_cases hxy : x ∈ gossipState rest v ∨ y ∈ gossipState rest v
      · have hzero_mem : zeroIdx ∈ informingCalls (s(x, y) :: rest) v := by
          rw [mem_informingCalls_iff, hzero_inf]
          exact hxy
        have hzero_not_img : zeroIdx ∉ (informingCalls rest v).map emb := by
          simp only [mem_map, not_exists, not_and]
          intro r _ heq
          exact Fin.succ_ne_zero r heq
        have hcard_inf : (informingCalls rest v).card + 1 ≤
            (informingCalls (s(x, y) :: rest) v).card := by
          have hsub : insert zeroIdx ((informingCalls rest v).map emb) ⊆
              informingCalls (s(x, y) :: rest) v :=
            insert_subset_iff.mpr ⟨hzero_mem, himg_sub⟩
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hzero_not_img, card_map] at hle
          exact hle
        have hcard_known : knownCard (s(x, y) :: rest) v ≤ knownCard rest v + 1 := by
          rw [knownCard_def, knownCard_def]
          rcases hxy with hx | hy
          · have hsub : gossipState (s(x, y) :: rest) v ⊆ insert y (gossipState rest v) := by
              intro u hu
              rw [mem_gossipState_cons_iff] at hu
              rw [mem_insert]
              split_ifs at hu with hu_xy
              · rcases hu_xy with rfl | rfl
                · exact Or.inr hx
                · exact Or.inl rfl
              · exact Or.inr hu
            exact (card_le_card hsub).trans (card_insert_le _ _)
          · have hsub : gossipState (s(x, y) :: rest) v ⊆ insert x (gossipState rest v) := by
              intro u hu
              rw [mem_gossipState_cons_iff] at hu
              rw [mem_insert]
              split_ifs at hu with hu_xy
              · rcases hu_xy with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr hy
              · exact Or.inr hu
            exact (card_le_card hsub).trans (card_insert_le _ _)
        omega
      · have hsame : gossipState (s(x, y) :: rest) v = gossipState rest v := by
          ext u
          rw [mem_gossipState_cons_iff]
          simp only [not_or] at hxy
          split_ifs with hu_xy
          · simp only [hxy.1, hxy.2, or_self, false_iff]
            rcases hu_xy with rfl | rfl
            · exact hxy.1
            · exact hxy.2
          · rfl
        have hcard_eq : knownCard (s(x, y) :: rest) v = knownCard rest v := by
          rw [knownCard_def, knownCard_def, hsame]
        have hle := card_le_card himg_sub
        rw [card_map] at hle
        omega

section Fintype

variable [Fintype V]

/-- There are at least $a_i - 1$ calls that pass on the gossip of $v_i$ (`main.tex:101`). -/
theorem hearersCard_sub_one_le_card_passingCalls (calls : List (Sym2 V)) (v : V) :
    hearersCard calls v - 1 ≤ (passingCalls calls v).card := by
  induction calls using List.reverseRecOn with
  | nil => simp
  | append_singleton prev e ih =>
    have hlen : (prev ++ [e]).length = prev.length + 1 := by simp
    let emb : Fin prev.length ↪ Fin (prev ++ [e]).length :=
      ⟨fun r ↦ r.castSucc.cast hlen.symm, fun a b hab ↦ by
        have hval : (a : ℕ) = (b : ℕ) := by
          simpa using congrArg Fin.val hab
        exact Fin.ext hval⟩
    have hpass_prev : ∀ r : Fin prev.length,
        passesGossipOf (prev ++ [e]) v (emb r) ↔ passesGossipOf prev v r := by
      intro r
      have hemb_val : (emb r : ℕ) = (r : ℕ) := rfl
      simp only [passesGossipOf_iff, Fin.getElem_fin, hemb_val]
      rw [List.getElem_append_left r.isLt,
        List.take_append_of_le_length (le_of_lt r.isLt)]
    have himg_sub : (passingCalls prev v).map emb ⊆ passingCalls (prev ++ [e]) v := by
      intro t ht
      simp only [mem_map, mem_passingCalls_iff] at ht ⊢
      rcases ht with ⟨r, hr, rfl⟩
      exact (hpass_prev r).mpr hr
    induction e using Sym2.ind with
    | _ x y =>
      let lastIdx : Fin (prev ++ [s(x, y)]).length :=
        (Fin.last prev.length).cast hlen.symm
      have hlast_pass :
          passesGossipOf (prev ++ [s(x, y)]) v lastIdx ↔
            v ∈ gossipState prev x ∨ v ∈ gossipState prev y := by
        simp only [passesGossipOf_iff, lastIdx, Fin.getElem_fin, Fin.val_cast, Fin.val_last]
        rw [List.getElem_append_right (le_refl _),
          List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)]
        simp
      by_cases hxy : v ∈ gossipState prev x ∨ v ∈ gossipState prev y
      · have hlast_mem : lastIdx ∈ passingCalls (prev ++ [s(x, y)]) v := by
          rw [mem_passingCalls_iff, hlast_pass]
          exact hxy
        have hlast_not_img : lastIdx ∉ (passingCalls prev v).map emb := by
          simp only [mem_map, not_exists, not_and]
          intro r _ heq
          have hval : (r : ℕ) = prev.length := congrArg Fin.val heq
          exact ne_of_lt r.isLt hval
        have hcard_pass : (passingCalls prev v).card + 1 ≤
            (passingCalls (prev ++ [s(x, y)]) v).card := by
          have hsub : insert lastIdx ((passingCalls prev v).map emb) ⊆
              passingCalls (prev ++ [s(x, y)]) v :=
            insert_subset_iff.mpr ⟨hlast_mem, himg_sub⟩
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hlast_not_img, card_map] at hle
          exact hle
        have hcard_hear : hearersCard (prev ++ [s(x, y)]) v ≤ hearersCard prev v + 1 := by
          rw [hearersCard_def, hearersCard_def]
          rcases hxy with hx | hy
          · have hsub : hearersOf (prev ++ [s(x, y)]) v ⊆ insert y (hearersOf prev v) := by
              intro u hu
              rw [mem_hearersOf_iff, gossipState_concat, gossipStep_mk] at hu
              rw [mem_insert, mem_hearersOf_iff]
              split_ifs at hu with hu_xy
              · rcases hu_xy with rfl | rfl
                · exact Or.inr hx
                · exact Or.inl rfl
              · exact Or.inr hu
            exact (card_le_card hsub).trans (card_insert_le _ _)
          · have hsub : hearersOf (prev ++ [s(x, y)]) v ⊆ insert x (hearersOf prev v) := by
              intro u hu
              rw [mem_hearersOf_iff, gossipState_concat, gossipStep_mk] at hu
              rw [mem_insert, mem_hearersOf_iff]
              split_ifs at hu with hu_xy
              · rcases hu_xy with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr hy
              · exact Or.inr hu
            exact (card_le_card hsub).trans (card_insert_le _ _)
        omega
      · have hsame : hearersOf (prev ++ [s(x, y)]) v = hearersOf prev v := by
          ext u
          simp only [mem_hearersOf_iff, gossipState_concat, gossipStep_mk]
          simp only [not_or] at hxy
          split_ifs with hu_xy
          · simp only [mem_union, hxy.1, hxy.2, or_self, false_iff]
            rcases hu_xy with rfl | rfl
            · exact hxy.1
            · exact hxy.2
          · rfl
        have hcard_eq : hearersCard (prev ++ [s(x, y)]) v = hearersCard prev v := by
          rw [hearersCard_def, hearersCard_def, hsame]
        have hle := card_le_card himg_sub
        rw [card_map] at hle
        omega

/-- **Lemma 4 (`main.tex:95-98`, intermediate inequality `main.tex:102`)**: If participant `v`
does not hear her own gossip in a valid call schedule `calls`, then
$$(a_v - 1 - d_v) + (b_v - 1) + c_v \le m.$$ -/
theorem hearersCard_sub_incident_add_known_add_unrelated_le {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) {v : V} (hno : ¬ HearsOwnGossip calls v) :
    (hearersCard calls v - 1 - incidentCallsCard calls v) +
      (knownCard calls v - 1) + unrelatedCallsCard calls v ≤ calls.length := by
  let A' := passingCalls calls v \ incidentCalls calls v
  let B := informingCalls calls v
  let C := unrelatedCalls calls v
  have hdisj_AB : Disjoint A' B := by
    rw [Finset.disjoint_left]
    intro t htA htB
    simp only [A', B, mem_sdiff, mem_passingCalls_iff, mem_incidentCalls_iff,
      mem_informingCalls_iff] at htA htB
    exact hno (hearsOwnGossip_of_passes_and_informs hvalid htA.2 htA.1 htB)
  have hdisj_AC : Disjoint A' C := by
    rw [Finset.disjoint_left]
    intro t htA htC
    simp only [A', C, mem_sdiff, mem_passingCalls_iff, mem_unrelatedCalls_iff] at htA htC
    exact htC.2 htA.1
  have hdisj_BC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro t htB htC
    simp only [B, C, mem_informingCalls_iff, mem_unrelatedCalls_iff] at htB htC
    exact htC.1 htB
  have hcard_union : A'.card + B.card + C.card ≤ calls.length := by
    have hdisj_ABC : Disjoint (A' ∪ B) C := disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩
    have h1 : (A' ∪ B ∪ C).card = A'.card + B.card + C.card := by
      rw [card_union_of_disjoint hdisj_ABC, card_union_of_disjoint hdisj_AB]
    have h2 : (A' ∪ B ∪ C).card ≤ calls.length := by
      simpa using card_le_univ (A' ∪ B ∪ C)
    omega
  have hA' : hearersCard calls v - 1 - incidentCallsCard calls v ≤ A'.card := by
    have hpass : hearersCard calls v - 1 - (incidentCalls calls v).card ≤
        (passingCalls calls v).card - (incidentCalls calls v).card :=
      Nat.sub_le_sub_right (hearersCard_sub_one_le_card_passingCalls calls v) _
    rw [incidentCallsCard_def]
    exact hpass.trans (le_card_sdiff (incidentCalls calls v) (passingCalls calls v))
  have hB : knownCard calls v - 1 ≤ B.card :=
    knownCard_sub_one_le_card_informingCalls calls v
  exact (Nat.add_le_add (Nat.add_le_add hA' hB) (le_refl C.card)).trans hcard_union

/-- **Lemma 4 (`main.tex:95-98`)**: Suppose that $v_i$ does not hear her own gossip. Let $a_i$ be
the number of dons who know the gossip of $v_i$, $b_i$ be the number of gossips known by $v_i$,
$c_i$ be the number of calls that neither inform $v_i$ nor pass on the gossip of $v_i$, and $d_i$
be the number of calls with $v_i$. Then
$$a_i + b_i + c_i \le m + 2 + d_i \quad\text{and}\quad a_i + b_i \le m + 2 + d_i - c_i.$$ -/
theorem hearersCard_add_knownCard_add_unrelated_le {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) {v : V} (hno : ¬ HearsOwnGossip calls v) :
    hearersCard calls v + knownCard calls v + unrelatedCallsCard calls v ≤
      calls.length + 2 + incidentCallsCard calls v := by
  have hmain := hearersCard_sub_incident_add_known_add_unrelated_le hvalid hno
  have ha : 1 ≤ hearersCard calls v := one_le_hearersCard calls v
  have hb : 1 ≤ knownCard calls v := one_le_knownCard calls v
  omega

/-- **Lemma 4 (`main.tex:95-98`, subtracted form)**: If `v` does not hear her own gossip in a
valid call schedule `calls`, then
$$a_v + b_v \le m + 2 + d_v - c_v.$$ -/
theorem hearersCard_add_knownCard_le {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) {v : V} (hno : ¬ HearsOwnGossip calls v) :
    hearersCard calls v + knownCard calls v ≤
      calls.length + 2 + incidentCallsCard calls v - unrelatedCallsCard calls v := by
  have h := hearersCard_add_knownCard_add_unrelated_le hvalid hno
  omega

/-- Double counting of incident calls (`main.tex:106`): in any valid call schedule of length $m$,
$\sum_{i=1}^n d_i = 2m$. -/
theorem sum_incidentCallsCard_eq_two_mul_length {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) :
    ∑ v : V, incidentCallsCard calls v = 2 * calls.length := by
  simp only [incidentCallsCard_def, incidentCalls_def]
  have hcard : ∀ s : Finset (Fin calls.length),
      s.card = ∑ t : Fin calls.length, if t ∈ s then 1 else 0 := by
    intro s; simp
  simp_rw [hcard, mem_filter, mem_univ, true_and]
  rw [Finset.sum_comm]
  have heach : ∀ t : Fin calls.length,
      (∑ v : V, if v ∈ calls[t] then 1 else 0) = 2 := by
    intro t
    have hnd : ¬ calls[t].IsDiag :=
      (isValidCallSeq_iff calls).mp hvalid calls[t] (List.getElem_mem t.isLt)
    generalize calls[t] = e at hnd
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hset : (Finset.univ.filter fun v : V ↦ v ∈ s(x, y)) = {x, y} := by
        ext v; simp
      have hsum : (∑ v : V, if v ∈ s(x, y) then 1 else 0) =
          (Finset.univ.filter fun v : V ↦ v ∈ s(x, y)).card := by
        rw [← Finset.sum_filter]
        simp
      rw [hsum, hset, card_pair hxy]
  rw [Finset.sum_congr rfl fun t _ ↦ heach t]
  simp [mul_comm]

/-- Summing Lemma 4 over all vertices yields $2N + \sum_{i=1}^n c_i \le n(m + 2) + 2m$
(`main.tex:106, 146-147`). -/
theorem two_mul_totalGossip_add_sum_unrelated_le {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) (hno : ∀ v : V, ¬ HearsOwnGossip calls v) :
    2 * totalGossip calls + ∑ v : V, unrelatedCallsCard calls v ≤
      Fintype.card V * (calls.length + 2) + 2 * calls.length := by
  have hsum :
      (∑ v : V, (hearersCard calls v + knownCard calls v + unrelatedCallsCard calls v)) ≤
        ∑ v : V, (calls.length + 2 + incidentCallsCard calls v) :=
    Finset.sum_le_sum fun v _ ↦ hearersCard_add_knownCard_add_unrelated_le hvalid (hno v)
  simp only [Finset.sum_add_distrib, sum_hearersCard_eq_totalGossip,
    sum_knownCard_eq_totalGossip, sum_incidentCallsCard_eq_two_mul_length hvalid,
    Finset.sum_const, card_univ, smul_eq_mul] at hsum
  rw [Nat.left_distrib]
  omega

/-- Summing Lemma 4 over all vertices yields $2N \le n(m + 2) + 2m$ (`main.tex:106`). -/
theorem two_mul_totalGossip_le {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) (hno : ∀ v : V, ¬ HearsOwnGossip calls v) :
    2 * totalGossip calls ≤ Fintype.card V * (calls.length + 2) + 2 * calls.length := by
  have h := two_mul_totalGossip_add_sum_unrelated_le hvalid hno
  omega

private lemma two_mul_sum_Ico_eq (m' : ℕ) :
    2 * (∑ j ∈ Finset.Ico 1 m', j) = m' * (m' - 1) := by
  induction m' with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k'
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), Nat.mul_add]
      rw [ih]
      simp only [Nat.add_sub_cancel]
      have hring : (k' + 1) * k' + 2 * (k' + 1) = (k' + 1 + 1) * (k' + 1) := by ring
      exact hring

/-- Algebraic identity from Section 2.4 (`main.tex:107-108`): for $m = 2n - 2 - m'$ with
$4 \le m' \le n - 1$,
$$2n^2 - 2\sum_{j=1}^{m'-1} j = (n(m + 2) + 2m) + (m' - 4)(n - 1 - m').$$ -/
theorem two_mul_optimalGossipCount_eq_add_factor {n m m' : ℕ}
    (hm_eq : m = 2 * n - 2 - m') (hm'₁ : 4 ≤ m') (hm'₂ : m' ≤ n - 1) :
    2 * optimalGossipCount n m =
      (n * (m + 2) + 2 * m) + (m' - 4) * (n - 1 - m') := by
  have hge : n - 1 ≤ m := by omega
  have hsub : 2 * n - 2 - m = m' := by omega
  rw [optimalGossipCount_of_ge_sub_one hge, hsub, Nat.mul_sub_left_distrib, two_mul_sum_Ico_eq]
  let k : ℕ := m' - 4
  let d : ℕ := n - 1 - m'
  have hm'_def : m' = k + 4 := by omega
  have hm'1_def : m' - 1 = k + 3 := by omega
  have hn_def : n = k + d + 5 := by omega
  have hm_def : m = k + 2 * d + 4 := by omega
  have hf1 : m' - 4 = k := rfl
  have hf2 : n - 1 - m' = d := rfl
  rw [hm'1_def, hf1, hf2, hm'_def, hn_def, hm_def]
  have hpoly : 2 * (k + d + 5) ^ 2 =
      ((k + d + 5) * (k + 2 * d + 4 + 2) + 2 * (k + 2 * d + 4) + k * d) +
        (k + 4) * (k + 3) := by ring
  omega

/-- **Section 2.4 Bound (`main.tex:106-109`)**: Whenever $n - 1 \le m \le 2n - 6$ and no don hears
her own gossip, the total gossip knowledge satisfies $N \le \text{optimalGossipCount } n\; m$. -/
theorem totalGossip_le_optimalGossipCount_of_le_two_mul_sub_six {n m : ℕ}
    (hcard : Fintype.card V = n) (hm₁ : n - 1 ≤ m) (hm₂ : m ≤ 2 * n - 6)
    {calls : List (Sym2 V)} (hlen : calls.length = m) (hvalid : IsValidCallSeq calls)
    (hno : ∀ v : V, ¬ HearsOwnGossip calls v) :
    totalGossip calls ≤ optimalGossipCount n m := by
  by_cases hn : 5 ≤ n
  · let m' : ℕ := 2 * n - 2 - m
    have hm'_def : m' = 2 * n - 2 - m := rfl
    have hm_eq : m = 2 * n - 2 - m' := by omega
    have hm'₁ : 4 ≤ m' := by omega
    have hm'₂ : m' ≤ n - 1 := by omega
    have h2N := two_mul_totalGossip_le hvalid hno
    rw [hcard, hlen] at h2N
    have hopt := two_mul_optimalGossipCount_eq_add_factor hm_eq hm'₁ hm'₂
    have hfactor : 0 ≤ (m' - 4) * (n - 1 - m') := Nat.zero_le _
    omega
  · have hm0 : m = 0 := by omega
    subst hm0
    have hnil : calls = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    rw [totalGossip_nil, hcard, optimalGossipCount_of_le_sub_one (by omega)]
    simp

end Fintype

/-- **Counterexample witness for `main.tex:108` (`arXiv:2506.17804v1`)**: In Section 2.4, with
$m = 2n - 2 - m'$ and $4 \le m' \le n - 1$, the printed display
`$-m'^2 + (n + 3)m' - 4(n + 1) = (m' - 4)(n + 1 - m')$` fails at $(n, m', m) = (6, 5, 5)$: the
true difference $2n^2 - 2\sum_{j=1}^{m'-1} j - (n(m + 2) + 2m) = (m' - 4)(n - 1 - m')$ equals $0$,
whereas the printed LHS equals $-8$ and the printed RHS equals $2$. See
`README.md#formalization-notes`. -/
theorem section24_printed_identity_counterexample :
    ∃ n m' m : ℤ,
      4 ≤ m' ∧ m' ≤ n - 1 ∧ m = 2 * n - 2 - m' ∧
        (2 * n ^ 2 - m' * (m' - 1)) - (n * (m + 2) + 2 * m) ≠
          -m' ^ 2 + (n + 3) * m' - 4 * (n + 1) ∧
        (2 * n ^ 2 - m' * (m' - 1)) - (n * (m + 2) + 2 * m) ≠
          (m' - 4) * (n + 1 - m') ∧
        -m' ^ 2 + (n + 3) * m' - 4 * (n + 1) ≠ (m' - 4) * (n + 1 - m') := by
  refine ⟨6, 5, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Papers.arxiv_2506_17804
