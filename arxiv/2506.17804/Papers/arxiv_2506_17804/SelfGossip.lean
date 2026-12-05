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

public import Papers.arxiv_2506_17804.StarSchedule

/-!
# Section 2.3 (Part 1) — Self-Gossip Cycles and Invariance Properties

This module formalizes the self-gossip cycle predicate (`HearsOwnGossip`) from Section 2.3
(`main.tex:75-79`) of Kada K. Williams, *Greedy Gossiping* (`arXiv:2506.17804v1`) and its
structural characterizations:

1. **Self-gossip cycles (`HearsOwnGossip`)**:
   - `Papers.arxiv_2506_17804.HearsOwnGossip`: existence of a subsequence of call times
     $t_0 < t_1 < \dots < t_j$ ($j \ge 1$) forming a non-trivial temporal cycle from $v$ back to
     $v$ (`main.tex:77-79`).
   - `Papers.arxiv_2506_17804.hearsOwnGossip_of_split`,
     `Papers.arxiv_2506_17804.hearsOwnGossip_iff_exists_split`: characterization of
     `HearsOwnGossip calls v` via an intermediate time split $0 \le k \le m$ and an intermediate
     don $x \neq v$ such that $v \in K_k(x)$ and $x$ reaches $v$ in the remaining $m - k$ calls.
2. **Invariance under time reversal and disjoint call swaps**:
   - `Papers.arxiv_2506_17804.hearsOwnGossip_reverse_iff`: invariance of `HearsOwnGossip` under
     time reversal.
   - `Papers.arxiv_2506_17804.DisjointSwapEquiv.hearsOwnGossip_iff`: invariance of
     `HearsOwnGossip` under swapping consecutive disjoint calls.

## Main declarations

- `Papers.arxiv_2506_17804.HearsOwnGossip`,
  `Papers.arxiv_2506_17804.hearsOwnGossip_of_split`,
  `Papers.arxiv_2506_17804.hearsOwnGossip_iff_exists_split`,
  `Papers.arxiv_2506_17804.hearsOwnGossip_reverse_iff`,
  `Papers.arxiv_2506_17804.DisjointSwapEquiv.hearsOwnGossip_iff`

## Source correspondence

- `main.tex`, Section 2.3 (lines 75--79) and Section 2.5
  (lines 118--125).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_17804

open Finset SimpleGraph

variable {V : Type*}

/-! ### Self-Gossip Cycles (`HearsOwnGossip`) -/

section SelfGossip

/-- Participant `v` hears her own gossip in `calls` if there is a subsequence of call times
$t_0 < t_1 < \dots < t_j$ ($j \ge 1$) along which `v` calls $v_{i_1}$, who calls $v_{i_2}$, ...,
until $v_{i_j}$ calls `v`, with consecutive participants distinct (`main.tex:77-79`). -/
def HearsOwnGossip (calls : List (Sym2 V)) (v : V) : Prop :=
  ∃ (j : ℕ) (_ : 1 ≤ j) (w : Fin (j + 2) → V) (t : Fin (j + 1) → Fin calls.length),
    w 0 = v ∧ w (Fin.last (j + 1)) = v ∧ StrictMono t ∧
      (∀ r : Fin (j + 1), w r.castSucc ≠ w r.succ) ∧
      ∀ r : Fin (j + 1), calls[t r] = s(w r.castSucc, w r.succ)

lemma hearsOwnGossip_def (calls : List (Sym2 V)) (v : V) :
    HearsOwnGossip calls v =
      ∃ (j : ℕ) (_ : 1 ≤ j) (w : Fin (j + 2) → V) (t : Fin (j + 1) → Fin calls.length),
        w 0 = v ∧ w (Fin.last (j + 1)) = v ∧ StrictMono t ∧
          (∀ r : Fin (j + 1), w r.castSucc ≠ w r.succ) ∧
          ∀ r : Fin (j + 1), calls[t r] = s(w r.castSucc, w r.succ) := by rfl

lemma hearsOwnGossip_iff (calls : List (Sym2 V)) (v : V) :
    HearsOwnGossip calls v ↔
      ∃ (j : ℕ) (_ : 1 ≤ j) (w : Fin (j + 2) → V) (t : Fin (j + 1) → Fin calls.length),
        w 0 = v ∧ w (Fin.last (j + 1)) = v ∧ StrictMono t ∧
          (∀ r : Fin (j + 1), w r.castSucc ≠ w r.succ) ∧
          ∀ r : Fin (j + 1), calls[t r] = s(w r.castSucc, w r.succ) := by rfl

/-- If `calls` is a valid call sequence and at some split index `k ≤ calls.length` a participant
`x ≠ v` knows `v`'s gossip after `calls.take k` while `v` learns `x`'s state during `calls.drop k`,
then `v` hears her own gossip in `calls`. -/
theorem hearsOwnGossip_of_split [DecidableEq V] {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) {k : ℕ} (hk : k ≤ calls.length) {v x : V}
    (hxv : x ≠ v) (h1 : v ∈ gossipState (calls.take k) x)
    (h2 : x ∈ gossipState (calls.drop k) v) :
    HearsOwnGossip calls v := by
  rw [mem_gossipState_iff_hasTemporalWalk, hasTemporalWalk_iff] at h1 h2
  rcases h1 with ⟨k₁, w₁, t₁, hw₁0, hw₁k, hmono₁, hedge₁⟩
  rcases h2 with ⟨k₂, w₂, t₂, hw₂0, hw₂k, hmono₂, hedge₂⟩
  have hk₁ : 1 ≤ k₁ := by
    by_contra h0
    have hk₁0 : k₁ = 0 := by omega
    subst hk₁0
    exact hxv (hw₁k.symm.trans hw₁0)
  have hk₂ : 1 ≤ k₂ := by
    by_contra h0
    have hk₂0 : k₂ = 0 := by omega
    subst hk₂0
    exact hxv (hw₂0.symm.trans hw₂k)
  have hlen_take : (calls.take k).length = k := List.length_take_of_le hk
  have hlen_drop : (calls.drop k).length = calls.length - k := List.length_drop
  let j : ℕ := k₁ + k₂ - 1
  have hj : 1 ≤ j := by omega
  have hj1 : j + 1 = k₁ + k₂ := by omega
  let w : Fin (j + 2) → V := fun r ↦
    if h : (r : ℕ) ≤ k₁ then
      w₁ ⟨(r : ℕ), by omega⟩
    else
      w₂ ⟨(r : ℕ) - k₁, by omega⟩
  let t : Fin (j + 1) → Fin calls.length := fun r ↦
    if h : (r : ℕ) < k₁ then
      ⟨(t₁ ⟨(r : ℕ), h⟩ : ℕ), by
        have hlt := (t₁ ⟨(r : ℕ), h⟩).isLt
        omega⟩
    else
      ⟨k + (t₂ ⟨(r : ℕ) - k₁, by omega⟩ : ℕ), by
        have hlt := (t₂ ⟨(r : ℕ) - k₁, by omega⟩).isLt
        omega⟩
  have hedge : ∀ r : Fin (j + 1), calls[t r] = s(w r.castSucc, w r.succ) := by
    intro r
    by_cases hr : (r : ℕ) < k₁
    · have hrc : (r : ℕ) ≤ k₁ := Nat.le_of_lt hr
      have hrs : (r : ℕ) + 1 ≤ k₁ := hr
      have htr : (t r : ℕ) = (t₁ ⟨(r : ℕ), hr⟩ : ℕ) := by simp [t, hr]
      have hw_cast : w r.castSucc = w₁ ⟨(r : ℕ), by omega⟩ := by
        simp [w, hrc]
      have hw_succ : w r.succ = w₁ ⟨(r : ℕ) + 1, by omega⟩ := by
        simp [w, Fin.val_succ, hrs]
      rw [hw_cast, hw_succ]
      have hstep := hedge₁ ⟨(r : ℕ), hr⟩
      rw [Fin.getElem_fin, List.getElem_take] at hstep
      rw [Fin.getElem_fin]
      have hidx : calls[(t r : ℕ)] = calls[(t₁ ⟨(r : ℕ), hr⟩ : ℕ)] := by
        congr 1
      rw [hidx]
      exact hstep
    · have hrs : ¬ ((r : ℕ) + 1 ≤ k₁) := by omega
      have htr : (t r : ℕ) = k + (t₂ ⟨(r : ℕ) - k₁, by omega⟩ : ℕ) := by simp [t, hr]
      have hw_cast : w r.castSucc = w₂ ⟨(r : ℕ) - k₁, by omega⟩ := by
        by_cases hrc : (r : ℕ) ≤ k₁
        · have heq : (r : ℕ) = k₁ := by omega
          simp only [w, Fin.val_castSucc, heq, le_refl, ↓reduceDIte, Nat.sub_self]
          exact hw₁k.trans hw₂0.symm
        · simp [w, hrc]
      have hw_succ : w r.succ = w₂ ⟨(r : ℕ) - k₁ + 1, by omega⟩ := by
        have hsub : (r : ℕ) + 1 - k₁ = (r : ℕ) - k₁ + 1 := by omega
        simp only [w, Fin.val_succ, hrs, ↓reduceDIte]
        congr 1
        ext
        exact hsub
      rw [hw_cast, hw_succ]
      have hstep := hedge₂ ⟨(r : ℕ) - k₁, by omega⟩
      rw [Fin.getElem_fin, List.getElem_drop] at hstep
      rw [Fin.getElem_fin]
      have hidx : calls[(t r : ℕ)] = calls[k + (t₂ ⟨(r : ℕ) - k₁, by omega⟩ : ℕ)] := by
        congr 1
      rw [hidx]
      exact hstep
  refine ⟨j, hj, w, t, ?_, ?_, ?_, ?_, hedge⟩
  · simp [w, hw₁0]
  · have hnot : ¬ (j + 1 ≤ k₁) := by omega
    have hsub : j + 1 - k₁ = k₂ := by omega
    simp only [w, Fin.val_last, hnot, ↓reduceDIte]
    have hfin : (⟨j + 1 - k₁, by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := Fin.ext hsub
    rw [hfin, hw₂k]
  · intro a b hab
    rw [Fin.lt_def] at hab ⊢
    by_cases ha : (a : ℕ) < k₁
    · by_cases hb : (b : ℕ) < k₁
      · simp only [t, ha, hb, ↓reduceDIte]
        exact hmono₁ (Fin.lt_def.mpr hab)
      · simp only [t, ha, hb, ↓reduceDIte]
        have hlt := (t₁ ⟨(a : ℕ), ha⟩).isLt
        omega
    · have hb : ¬ (b : ℕ) < k₁ := by omega
      simp only [t, ha, hb, ↓reduceDIte]
      have hlt2 : (⟨(a : ℕ) - k₁, by omega⟩ : Fin k₂) < ⟨(b : ℕ) - k₁, by omega⟩ := by
        rw [Fin.lt_def]; dsimp; omega
      have hm2 := hmono₂ hlt2
      rw [Fin.lt_def] at hm2
      omega
  · intro r
    exact hvalid.ne_of_getElem_eq (t r) (hedge r)

/-- Characterization of `HearsOwnGossip calls v` for a valid call sequence via an intermediate
time split $0 \le k \le m$ and an intermediate don $x \neq v$. -/
theorem hearsOwnGossip_iff_exists_split [DecidableEq V] {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) (v : V) :
    HearsOwnGossip calls v ↔
      ∃ (k : ℕ) (_ : k ≤ calls.length) (x : V),
        x ≠ v ∧ v ∈ gossipState (calls.take k) x ∧ x ∈ gossipState (calls.drop k) v := by
  constructor
  · rintro ⟨j, hj, w, t, hw0, hwk, hmono, hne, hedge⟩
    let k : ℕ := (t 0 : ℕ) + 1
    have hk : k ≤ calls.length := (t 0).isLt
    let x : V := w 1
    have hxv : x ≠ v := by
      have h01 := hne 0
      simpa [hw0, x] using h01.symm
    refine ⟨k, hk, x, hxv, ?_, ?_⟩
    · rw [mem_gossipState_iff_hasTemporalWalk, hasTemporalWalk_iff]
      have hlen_take : (calls.take k).length = k := List.length_take_of_le hk
      refine ⟨1, fun r ↦ if (r : ℕ) = 0 then v else x,
        fun _ ↦ ⟨(t 0 : ℕ), by omega⟩, rfl, rfl, fun a b hab ↦ by
          have ha := a.isLt; have hb := b.isLt; omega, fun r ↦ ?_⟩
      have hr : (r : ℕ) = 0 := by have := r.isLt; omega
      rw [Fin.getElem_fin, List.getElem_take]
      have h0 := hedge 0
      rw [Fin.getElem_fin] at h0
      simpa [hr, hw0, x] using h0
    · rw [mem_gossipState_iff_hasTemporalWalk, hasTemporalWalk_iff]
      have hlen_drop : (calls.drop k).length = calls.length - k := List.length_drop
      let w' : Fin (j + 1) → V := fun r ↦ w r.succ
      have ht_ge : ∀ r : Fin j, k ≤ (t r.succ : ℕ) := by
        intro r
        have hlt : t 0 < t r.succ := hmono (Fin.succ_pos r)
        rw [Fin.lt_def] at hlt
        omega
      let t' : Fin j → Fin (calls.drop k).length := fun r ↦
        ⟨(t r.succ : ℕ) - k, by
          have hlt := (t r.succ).isLt
          have hge := ht_ge r
          omega⟩
      refine ⟨j, w', t', rfl, ?_, ?_, ?_⟩
      · simp [w', hwk]
      · intro a b hab
        rw [Fin.lt_def]
        dsimp [t']
        have hlt : t a.succ < t b.succ := hmono (Fin.succ_lt_succ_iff.mpr hab)
        rw [Fin.lt_def] at hlt
        have ha := ht_ge a
        have hb := ht_ge b
        omega
      · intro r
        rw [Fin.getElem_fin, List.getElem_drop]
        have hadd : k + ((t r.succ : ℕ) - k) = (t r.succ : ℕ) :=
          Nat.add_sub_of_le (ht_ge r)
        have hidx : calls[k + (t' r : ℕ)] = calls[t r.succ] := by
          rw [Fin.getElem_fin]
          congr 1
        rw [hidx, hedge r.succ]
        dsimp [w']
  · rintro ⟨k, hk, x, hxv, h1, h2⟩
    exact hearsOwnGossip_of_split hvalid hk hxv h1 h2

/-- Time-reversal preserves `HearsOwnGossip` for any valid call sequence. -/
theorem hearsOwnGossip_reverse_iff {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) (v : V) :
    HearsOwnGossip calls.reverse v ↔ HearsOwnGossip calls v := by
  classical
  rw [hearsOwnGossip_iff_exists_split hvalid.reverse, hearsOwnGossip_iff_exists_split hvalid]
  constructor
  · rintro ⟨k, hk, x, hxv, h1, h2⟩
    rw [List.length_reverse] at hk
    refine ⟨calls.length - k, by omega, x, hxv, ?_, ?_⟩
    · have hdrop : (calls.reverse).drop k = (calls.take (calls.length - k)).reverse := by
        rw [List.drop_reverse]
      rw [hdrop, mem_gossipState_reverse_iff] at h2
      exact h2
    · have htake : (calls.reverse).take k = (calls.drop (calls.length - k)).reverse := by
        rw [List.take_reverse]
      rw [htake, mem_gossipState_reverse_iff] at h1
      exact h1
  · rintro ⟨k, hk, x, hxv, h1, h2⟩
    refine ⟨calls.length - k, by rw [List.length_reverse]; omega, x, hxv, ?_, ?_⟩
    · rw [List.take_reverse, Nat.sub_sub_self hk, mem_gossipState_reverse_iff]
      exact h2
    · rw [List.drop_reverse, Nat.sub_sub_self hk, mem_gossipState_reverse_iff]
      exact h1

/-- Swapping consecutive disjoint calls preserves `HearsOwnGossip`. -/
theorem DisjointSwapEquiv.hearsOwnGossip_iff {c₁ c₂ : List (Sym2 V)}
    (h : DisjointSwapEquiv c₁ c₂) (hv₁ : IsValidCallSeq c₁) (v : V) :
    HearsOwnGossip c₁ v ↔ HearsOwnGossip c₂ v := by
  classical
  have hstep : ∀ {a b : List (Sym2 V)}, DisjointSwapStep a b → IsValidCallSeq a →
      HearsOwnGossip a v → HearsOwnGossip b v := by
    intro a b hab hva ha
    have hvb : IsValidCallSeq b := hva.of_perm hab.perm
    rw [hearsOwnGossip_iff_exists_split hva] at ha
    rw [hearsOwnGossip_iff_exists_split hvb]
    rcases hab with ⟨pre, suf, e₁, e₂, hdisj⟩
    rcases ha with ⟨k, hk, x, hxv, h1, h2⟩
    by_cases hkeq : k = pre.length + 1
    · subst hkeq
      have htake_pre : (pre ++ e₁ :: e₂ :: suf).take (pre.length + 1) = pre ++ [e₁] := by
        rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_self_left]
        rfl
      have hdrop_pre : (pre ++ e₁ :: e₂ :: suf).drop (pre.length + 1) = e₂ :: suf := by
        rw [List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_self_left]
        rfl
      rw [htake_pre] at h1
      rw [hdrop_pre] at h2
      by_cases hxe₁ : x ∈ e₁
      · refine ⟨pre.length + 2, by simp, x, hxv, ?_, ?_⟩
        · have htake2 : (pre ++ e₂ :: e₁ :: suf).take (pre.length + 2) =
              pre ++ [e₂, e₁] := by
            rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_self_left]
            rfl
          have hswap_pre : DisjointSwapEquiv (pre ++ [e₁, e₂]) (pre ++ [e₂, e₁]) :=
            (disjointSwapEquiv_iff _ _).mpr
              (Relation.ReflTransGen.single (DisjointSwapStep.swap pre [] e₁ e₂ hdisj))
          rw [htake2, ← hswap_pre.gossipState_eq]
          have hsub := subset_gossipStep (gossipState (pre ++ [e₁])) e₂ x
          have hcat : pre ++ [e₁, e₂] = (pre ++ [e₁]) ++ [e₂] := by simp
          rw [hcat, gossipState_concat]
          exact hsub h1
        · have hdrop2 : (pre ++ e₂ :: e₁ :: suf).drop (pre.length + 2) = suf := by
            rw [List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_self_left]
            rfl
          rw [hdrop2]
          have hnot_e₂ : x ∉ e₂ := fun hxe₂ ↦ hdisj x ⟨hxe₁, hxe₂⟩
          rw [mem_gossipState_iff_hasTemporalWalk, hasTemporalWalk_iff] at h2 ⊢
          rcases h2 with ⟨m, w, t, hw0, hwm, hmono, hedge⟩
          cases m with
          | zero =>
            have hxv' : x = v := hw0.symm.trans hwm
            exact absurd hxv' hxv
          | succ m =>
            by_cases ht0 : (t 0 : ℕ) = 0
            · have he0 := hedge 0
              simp only [Fin.getElem_fin, ht0, List.getElem_cons_zero] at he0
              have hx_in : x ∈ e₂ := by
                rw [he0]; simp [hw0]
              exact absurd hx_in hnot_e₂
            · have hge1 : ∀ r : Fin (m + 1), 1 ≤ (t r : ℕ) := by
                intro r
                have hle : (t 0 : ℕ) ≤ (t r : ℕ) := hmono.monotone (Fin.zero_le r)
                omega
              refine ⟨m + 1, w, fun r ↦ ⟨(t r : ℕ) - 1, by
                have hlt := (t r).isLt
                have hr1 := hge1 r
                simp only [List.length_cons] at hlt
                omega⟩, hw0, hwm, fun i j hij ↦ by
                  rw [Fin.lt_def]
                  dsimp
                  have hlt := hmono hij
                  rw [Fin.lt_def] at hlt
                  have hi := hge1 i; have hj := hge1 j
                  omega, fun r ↦ ?_⟩
              have hstep_r := hedge r
              have hr1 := hge1 r
              rw [Fin.getElem_fin] at hstep_r ⊢
              rcases Nat.exists_eq_succ_of_ne_zero (by omega : (t r : ℕ) ≠ 0) with ⟨tr', htr'⟩
              simp only [htr', List.getElem_cons_succ] at hstep_r ⊢
              exact hstep_r
      · rw [gossipState_concat, gossipStep_of_not_mem _ hxe₁] at h1
        refine ⟨pre.length, by simp, x, hxv, ?_, ?_⟩
        · simp [List.take_append_of_le_length (le_refl pre.length), h1]
        · have hdrop0 : (pre ++ e₂ :: e₁ :: suf).drop pre.length = e₂ :: e₁ :: suf := by
            simp
          rw [hdrop0]
          have hswap_suf : DisjointSwapEquiv (e₁ :: e₂ :: suf) (e₂ :: e₁ :: suf) :=
            (disjointSwapEquiv_iff _ _).mpr
              (Relation.ReflTransGen.single (DisjointSwapStep.swap [] suf e₁ e₂ hdisj))
          rw [← hswap_suf.gossipState_eq]
          have hcat : (e₁ :: e₂ :: suf) = [e₁] ++ (e₂ :: suf) := rfl
          rw [hcat, ← mem_gossipState_reverse_iff, List.reverse_append]
          have hsub := gossipState_subset_append (e₂ :: suf).reverse [e₁].reverse x
          rw [← mem_gossipState_reverse_iff] at h2
          exact hsub h2
    · refine ⟨k, by simp at hk ⊢; omega, x, hxv, ?_, ?_⟩
      · by_cases hle : k ≤ pre.length
        · rw [List.take_append_of_le_length hle] at h1 ⊢
          exact h1
        · have hge2 : pre.length + 2 ≤ k := by omega
          have htake1 : (pre ++ e₁ :: e₂ :: suf).take k =
              pre ++ e₁ :: e₂ :: suf.take (k - (pre.length + 2)) := by
            have hcat : pre ++ e₁ :: e₂ :: suf = (pre ++ [e₁, e₂]) ++ suf := by simp
            rw [hcat, List.take_append, List.take_of_length_le (by simp; omega)]
            simp
          have htake2 : (pre ++ e₂ :: e₁ :: suf).take k =
              pre ++ e₂ :: e₁ :: suf.take (k - (pre.length + 2)) := by
            have hcat : pre ++ e₂ :: e₁ :: suf = (pre ++ [e₂, e₁]) ++ suf := by simp
            rw [hcat, List.take_append, List.take_of_length_le (by simp; omega)]
            simp
          have hswap_take :
              DisjointSwapEquiv
                (pre ++ e₁ :: e₂ :: suf.take (k - (pre.length + 2)))
                (pre ++ e₂ :: e₁ :: suf.take (k - (pre.length + 2))) :=
            (disjointSwapEquiv_iff _ _).mpr
              (Relation.ReflTransGen.single
                (DisjointSwapStep.swap pre (suf.take (k - (pre.length + 2))) e₁ e₂ hdisj))
          rw [htake1] at h1
          rw [htake2, ← hswap_take.gossipState_eq]
          exact h1
      · by_cases hle : k ≤ pre.length
        · have hdrop1 : (pre ++ e₁ :: e₂ :: suf).drop k =
              pre.drop k ++ e₁ :: e₂ :: suf := List.drop_append_of_le_length hle
          have hdrop2 : (pre ++ e₂ :: e₁ :: suf).drop k =
              pre.drop k ++ e₂ :: e₁ :: suf := List.drop_append_of_le_length hle
          have hswap_drop :
              DisjointSwapEquiv
                (pre.drop k ++ e₁ :: e₂ :: suf)
                (pre.drop k ++ e₂ :: e₁ :: suf) :=
            (disjointSwapEquiv_iff _ _).mpr
              (Relation.ReflTransGen.single
                (DisjointSwapStep.swap (pre.drop k) suf e₁ e₂ hdisj))
          rw [hdrop1] at h2
          rw [hdrop2, ← hswap_drop.gossipState_eq]
          exact h2
        · have hge2 : pre.length + 2 ≤ k := by omega
          have hdrop1 : (pre ++ e₁ :: e₂ :: suf).drop k =
              suf.drop (k - (pre.length + 2)) := by
            have hcat : pre ++ e₁ :: e₂ :: suf = (pre ++ [e₁, e₂]) ++ suf := by simp
            rw [hcat, List.drop_append, List.drop_of_length_le (by simp; omega)]
            simp
          have hdrop2 : (pre ++ e₂ :: e₁ :: suf).drop k =
              suf.drop (k - (pre.length + 2)) := by
            have hcat : pre ++ e₂ :: e₁ :: suf = (pre ++ [e₂, e₁]) ++ suf := by simp
            rw [hcat, List.drop_append, List.drop_of_length_le (by simp; omega)]
            simp
          rw [hdrop1] at h2
          rw [hdrop2]
          exact h2
  rw [disjointSwapEquiv_iff] at h
  induction h with
  | refl => rfl
  | @tail b c h₁ ihstep ih =>
    have hvb : IsValidCallSeq b :=
      hv₁.of_perm (DisjointSwapEquiv.perm ((disjointSwapEquiv_iff _ _).mpr h₁))
    have hvc : IsValidCallSeq c := hvb.of_perm ihstep.perm
    exact ih.trans ⟨hstep ihstep hvb, hstep ihstep.symm hvc⟩

end SelfGossip

end Papers.arxiv_2506_17804
