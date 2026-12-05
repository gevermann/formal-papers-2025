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

public import Papers.arxiv_2506_17804.CountingBound
public import Papers.arxiv_2506_17804.Lemma5

/-!
# Section 2.5 (Part 3) — First/Final Calls, Lemma 6, and Lemma 7

This module formalizes the first-call, final-call, mutual-call, and miscellaneous-call structure of
Section 2.5 of Kada K. Williams, *"Greedy Gossiping"* (`arXiv:2506.17804v1`), lines 127--144:

1. **First and final calls (`main.tex:127-135`)**:
   - `IsFirstCallOf calls v t` and `IsFinalCallOf calls v t`: call `t` is the first (resp. final)
     call involving don `v`.
   - `IsMutualFirstCall calls t` and `IsMutualFinalCall calls t`: call `t` is the first (resp.
     final) call for both of its participants.
   - `mutualFirstCalls calls`, `mutualFinalCalls calls`, `miscCalls calls`, and
     `miscEdgeList calls`.
2. **Lemma 6 (`main.tex:127-133`) and its time-reversed dual**:
   - `not_mem_hearersOf_of_firstCall_lt` and `hearersCard_lt_card_of_firstCall_lt`: if no don hears
     her own gossip, `t₁` is the first call of `v₁` (`calls[t₁] = s(v₁, v₂)`), and `t₀ < t₁` is an
     earlier call `calls[t₀] = s(v₂, v₃)`, then `v₃ ∉ hearersOf calls v₁` (`a₁ < n`).
   - `isMutualFirstCall_of_hearersCard_eq_card` and `isMutualFinalCall_of_knownCard_eq_card`: if
     $a_v = n$ (resp. $b_v = n$), then $v$'s first (resp. final) call is mutual.
   - `hearersOf_eq_of_isMutualFirstCall` and `gossipState_eq_of_isMutualFinalCall`: mutual first
     callers share the same set of hearers (`a₁ = a₂`), and mutual final callers end with the same
     gossip state (`b₁ = b₂`).
3. **Lemma 7 (`main.tex:137-143`)**:
   - `one_le_unrelatedCallsCard_of_no_misc_isolated`: when there are at most $n - 4$ miscellaneous
     calls and they do not isolate any vertex, every don $v$ has at least one unrelated call
     (`1 ≤ unrelatedCallsCard calls v`, i.e. $c_v \ge 1$).

## Main declarations

- `Papers.arxiv_2506_17804.IsFirstCallOf`, `Papers.arxiv_2506_17804.IsFinalCallOf`,
  `Papers.arxiv_2506_17804.IsMutualFirstCall`, `Papers.arxiv_2506_17804.IsMutualFinalCall`
- `Papers.arxiv_2506_17804.mutualFirstCalls`, `Papers.arxiv_2506_17804.mutualFinalCalls`,
  `Papers.arxiv_2506_17804.miscCalls`, `Papers.arxiv_2506_17804.miscEdgeList`
- `Papers.arxiv_2506_17804.not_mem_hearersOf_of_firstCall_lt`,
  `Papers.arxiv_2506_17804.hearersCard_lt_card_of_firstCall_lt`,
  `Papers.arxiv_2506_17804.isMutualFirstCall_of_hearersCard_eq_card`,
  `Papers.arxiv_2506_17804.isMutualFinalCall_of_knownCard_eq_card`,
  `Papers.arxiv_2506_17804.hearersCard_eq_of_isMutualFirstCall`,
  `Papers.arxiv_2506_17804.knownCard_eq_of_isMutualFinalCall`
- `Papers.arxiv_2506_17804.one_le_unrelatedCallsCard_of_no_misc_isolated`

## Source correspondence

- `main.tex`, Section 2.5, Lemma 6 and Lemma 7 (lines 127--144).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_17804

open Finset SimpleGraph

variable {V : Type*}

/-! ### First Calls, Final Calls, Mutual Calls, and Miscellaneous Calls (`main.tex:127-136`) -/

/-- Call `t` is the first call of participant `v` in `calls` if `v ∈ calls[t]` and `v` does not
participate in any earlier call `s < t`. -/
def IsFirstCallOf (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) : Prop :=
  v ∈ calls[t] ∧ ∀ s : Fin calls.length, s < t → v ∉ calls[s]

lemma isFirstCallOf_def (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    IsFirstCallOf calls v t = (v ∈ calls[t] ∧ ∀ s : Fin calls.length, s < t → v ∉ calls[s]) := by
  rfl

lemma isFirstCallOf_iff (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    IsFirstCallOf calls v t ↔ v ∈ calls[t] ∧ ∀ s : Fin calls.length, s < t → v ∉ calls[s] := by
  rfl

noncomputable instance instDecidableIsFirstCallOf (calls : List (Sym2 V)) (v : V)
    (t : Fin calls.length) : Decidable (IsFirstCallOf calls v t) :=
  Classical.propDecidable _

/-- Call `t` is the final call of participant `v` in `calls` if `v ∈ calls[t]` and `v` does not
participate in any later call `s > t`. -/
def IsFinalCallOf (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) : Prop :=
  v ∈ calls[t] ∧ ∀ s : Fin calls.length, t < s → v ∉ calls[s]

lemma isFinalCallOf_def (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    IsFinalCallOf calls v t = (v ∈ calls[t] ∧ ∀ s : Fin calls.length, t < s → v ∉ calls[s]) := by
  rfl

lemma isFinalCallOf_iff (calls : List (Sym2 V)) (v : V) (t : Fin calls.length) :
    IsFinalCallOf calls v t ↔ v ∈ calls[t] ∧ ∀ s : Fin calls.length, t < s → v ∉ calls[s] := by
  rfl

noncomputable instance instDecidableIsFinalCallOf (calls : List (Sym2 V)) (v : V)
    (t : Fin calls.length) : Decidable (IsFinalCallOf calls v t) :=
  Classical.propDecidable _

lemma IsFirstCallOf.unique {calls : List (Sym2 V)} {v : V} {t₁ t₂ : Fin calls.length}
    (h₁ : IsFirstCallOf calls v t₁) (h₂ : IsFirstCallOf calls v t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact False.elim (h₂.2 t₁ hlt h₁.1)
  · rfl
  · exact False.elim (h₁.2 t₂ hgt h₂.1)

lemma IsFinalCallOf.unique {calls : List (Sym2 V)} {v : V} {t₁ t₂ : Fin calls.length}
    (h₁ : IsFinalCallOf calls v t₁) (h₂ : IsFinalCallOf calls v t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact False.elim (h₁.2 t₂ hlt h₂.1)
  · rfl
  · exact False.elim (h₂.2 t₁ hgt h₁.1)

lemma exists_isFirstCallOf_of_exists_mem {calls : List (Sym2 V)} {v : V}
    (h : ∃ t : Fin calls.length, v ∈ calls[t]) :
    ∃ t : Fin calls.length, IsFirstCallOf calls v t := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n < calls.length, v ∈ calls[n] := by
    rcases h with ⟨t, ht⟩
    exact ⟨t.val, t.isLt, ht⟩
  let n := Nat.find hex
  rcases Nat.find_spec hex with ⟨hn, hmem⟩
  refine ⟨⟨n, hn⟩, hmem, ?_⟩
  intro s hs hs_mem
  exact Nat.find_min hex hs ⟨s.isLt, hs_mem⟩

lemma exists_isFinalCallOf_of_exists_mem {calls : List (Sym2 V)} {v : V}
    (h : ∃ t : Fin calls.length, v ∈ calls[t]) :
    ∃ t : Fin calls.length, IsFinalCallOf calls v t := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < calls.length,
      v ∈ calls[calls.length - 1 - k]'(by omega) := by
    rcases h with ⟨t, ht⟩
    refine ⟨calls.length - 1 - t.val, by omega, ?_⟩
    have h_eq : calls.length - 1 - (calls.length - 1 - t.val) = t.val := by omega
    simpa [h_eq] using ht
  let k := Nat.find hex
  rcases Nat.find_spec hex with ⟨hk, hmem⟩
  refine ⟨⟨calls.length - 1 - k, by omega⟩, hmem, ?_⟩
  intro s hs hs_mem
  have hlt_k : calls.length - 1 - s.val < k := by
    change calls.length - 1 - k < s.val at hs
    omega
  apply Nat.find_min hex hlt_k
  refine ⟨by omega, ?_⟩
  have h_eq : calls.length - 1 - (calls.length - 1 - s.val) = s.val := by omega
  simpa [h_eq] using hs_mem

/-- Call `t` is a mutual first call if it is the first call for every participant in `calls[t]`
(`main.tex:135`). -/
def IsMutualFirstCall (calls : List (Sym2 V)) (t : Fin calls.length) : Prop :=
  ∀ v ∈ calls[t], IsFirstCallOf calls v t

lemma isMutualFirstCall_def (calls : List (Sym2 V)) (t : Fin calls.length) :
    IsMutualFirstCall calls t = ∀ v ∈ calls[t], IsFirstCallOf calls v t := by rfl

lemma isMutualFirstCall_iff (calls : List (Sym2 V)) (t : Fin calls.length) :
    IsMutualFirstCall calls t ↔ ∀ v ∈ calls[t], IsFirstCallOf calls v t := by rfl

noncomputable instance instDecidableIsMutualFirstCall (calls : List (Sym2 V))
    (t : Fin calls.length) : Decidable (IsMutualFirstCall calls t) :=
  Classical.propDecidable _

/-- Call `t` is a mutual final call if it is the final call for every participant in `calls[t]`
(`main.tex:135`). -/
def IsMutualFinalCall (calls : List (Sym2 V)) (t : Fin calls.length) : Prop :=
  ∀ v ∈ calls[t], IsFinalCallOf calls v t

lemma isMutualFinalCall_def (calls : List (Sym2 V)) (t : Fin calls.length) :
    IsMutualFinalCall calls t = ∀ v ∈ calls[t], IsFinalCallOf calls v t := by rfl

lemma isMutualFinalCall_iff (calls : List (Sym2 V)) (t : Fin calls.length) :
    IsMutualFinalCall calls t ↔ ∀ v ∈ calls[t], IsFinalCallOf calls v t := by rfl

noncomputable instance instDecidableIsMutualFinalCall (calls : List (Sym2 V))
    (t : Fin calls.length) : Decidable (IsMutualFinalCall calls t) :=
  Classical.propDecidable _

/-- The finset of mutual first call indices in `calls`. -/
noncomputable def mutualFirstCalls (calls : List (Sym2 V)) : Finset (Fin calls.length) :=
  Finset.univ.filter (IsMutualFirstCall calls)

lemma mutualFirstCalls_def (calls : List (Sym2 V)) :
    mutualFirstCalls calls = Finset.univ.filter (IsMutualFirstCall calls) := by rfl

@[simp, grind =]
lemma mem_mutualFirstCalls_iff (calls : List (Sym2 V)) (t : Fin calls.length) :
    t ∈ mutualFirstCalls calls ↔ IsMutualFirstCall calls t := by
  simp [mutualFirstCalls]

/-- The finset of mutual final call indices in `calls`. -/
noncomputable def mutualFinalCalls (calls : List (Sym2 V)) : Finset (Fin calls.length) :=
  Finset.univ.filter (IsMutualFinalCall calls)

lemma mutualFinalCalls_def (calls : List (Sym2 V)) :
    mutualFinalCalls calls = Finset.univ.filter (IsMutualFinalCall calls) := by rfl

@[simp, grind =]
lemma mem_mutualFinalCalls_iff (calls : List (Sym2 V)) (t : Fin calls.length) :
    t ∈ mutualFinalCalls calls ↔ IsMutualFinalCall calls t := by
  simp [mutualFinalCalls]

/-- The finset of miscellaneous call indices in `calls`, i.e. calls that are neither mutual first
calls nor mutual final calls (`main.tex:135`). -/
noncomputable def miscCalls (calls : List (Sym2 V)) : Finset (Fin calls.length) :=
  Finset.univ \ (mutualFirstCalls calls ∪ mutualFinalCalls calls)

lemma miscCalls_def (calls : List (Sym2 V)) :
    miscCalls calls = Finset.univ \ (mutualFirstCalls calls ∪ mutualFinalCalls calls) := by rfl

@[simp, grind =]
lemma mem_miscCalls_iff (calls : List (Sym2 V)) (t : Fin calls.length) :
    t ∈ miscCalls calls ↔ ¬ IsMutualFirstCall calls t ∧ ¬ IsMutualFinalCall calls t := by
  simp [miscCalls, not_or]

/-- The list of miscellaneous call edges in `calls` in temporal order. -/
noncomputable def miscEdgeList (calls : List (Sym2 V)) : List (Sym2 V) :=
  ((List.finRange calls.length).filter fun t ↦ decide (t ∈ miscCalls calls)).map fun t ↦ calls[t]

lemma miscEdgeList_def (calls : List (Sym2 V)) :
    miscEdgeList calls =
      ((List.finRange calls.length).filter fun t ↦ decide (t ∈ miscCalls calls)).map
        fun t ↦ calls[t] := by rfl

lemma length_miscEdgeList (calls : List (Sym2 V)) :
    (miscEdgeList calls).length = (miscCalls calls).card := by
  rw [miscEdgeList_def, List.length_map]
  have htoFinset :
      ((List.finRange calls.length).filter fun t ↦ decide (t ∈ miscCalls calls)).toFinset =
        miscCalls calls := by
    ext t
    simp
  have hnodup :
      ((List.finRange calls.length).filter fun t ↦ decide (t ∈ miscCalls calls)).Nodup :=
    (List.nodup_finRange calls.length).filter _
  rw [← List.toFinset_card_of_nodup hnodup, htoFinset]

lemma getElem_mem_miscEdgeList {calls : List (Sym2 V)} {t : Fin calls.length}
    (ht : t ∈ miscCalls calls) : calls[t] ∈ miscEdgeList calls := by
  rw [miscEdgeList_def, List.mem_map]
  exact ⟨t, List.mem_filter.mpr ⟨List.mem_finRange t, decide_eq_true ht⟩, rfl⟩

/-! ### Gossip Propagation Across Concatenations -/

variable [DecidableEq V]

lemma subset_gossipState_append (l₁ l₂ : List (Sym2 V)) (v : V) :
    gossipState l₁ v ⊆ gossipState (l₁ ++ l₂) v := by
  induction l₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton init e ih =>
    rw [← List.append_assoc, gossipState_concat]
    exact ih.trans (subset_gossipStep _ _ _)

lemma mem_gossipState_of_mem {l : List (Sym2 V)} {x y : V} (h : s(x, y) ∈ l) :
    y ∈ gossipState l x := by
  rcases List.mem_iff_append.mp h with ⟨l₁, l₂, rfl⟩
  have h1 : y ∈ gossipState (l₁ ++ [s(x, y)]) x := by
    rw [gossipState_concat, gossipStep_mk]
    simp [self_mem_gossipState]
  simpa using subset_gossipState_append (l₁ ++ [s(x, y)]) l₂ x h1

lemma mem_gossipState_iff_eq_of_forall_not_mem {l : List (Sym2 V)} {v : V}
    (h : ∀ e ∈ l, v ∉ e) (w : V) :
    v ∈ gossipState l w ↔ w = v := by
  induction l using List.reverseRecOn generalizing w with
  | nil =>
    simp [gossipState_nil, eq_comm]
  | append_singleton init e ih =>
    induction e using Sym2.ind with
    | _ x y =>
      have hinit : ∀ e' ∈ init, v ∉ e' := fun e' he' ↦ h e' (List.mem_append_left _ he')
      have hxy : v ∉ s(x, y) := h s(x, y) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      simp only [Sym2.mem_iff, not_or] at hxy
      rw [gossipState_concat, gossipStep_mk]
      split_ifs with hw
      · have hw_ne : w ≠ v := by
          rcases hw with rfl | rfl
          · exact Ne.symm hxy.1
          · exact Ne.symm hxy.2
        simp [ih hinit x, ih hinit y, Ne.symm hxy.1, Ne.symm hxy.2, hw_ne]
      · exact ih hinit w

lemma mem_gossipState_append_iff (l₁ l₂ : List (Sym2 V)) (a b : V) :
    a ∈ gossipState (l₁ ++ l₂) b ↔ ∃ u : V, a ∈ gossipState l₁ u ∧ u ∈ gossipState l₂ b := by
  induction l₂ using List.reverseRecOn generalizing b with
  | nil =>
    simp [gossipState_nil]
  | append_singleton init e ih =>
    induction e using Sym2.ind with
    | _ x y =>
      rw [← List.append_assoc, gossipState_concat, gossipState_concat, gossipStep_mk, gossipStep_mk]
      split_ifs with hb
      · simp only [mem_union, ih x, ih y]
        exact ⟨fun h ↦ h.elim (fun ⟨u, hu1, hu2⟩ ↦ ⟨u, hu1, Or.inl hu2⟩)
            (fun ⟨u, hu1, hu2⟩ ↦ ⟨u, hu1, Or.inr hu2⟩),
          fun ⟨u, hu1, hu2⟩ ↦ hu2.elim (fun hx ↦ Or.inl ⟨u, hu1, hx⟩)
            (fun hy ↦ Or.inr ⟨u, hu1, hy⟩)⟩
      · exact ih b

/-! ### Lemma 6 and Mutual First/Final Call Consequences (`main.tex:127-136`) -/

/-- **Lemma 6 (`main.tex:127-133`, `gossipState` form)**: Suppose no don hears her own gossip in a
valid call schedule `calls`. If `t₁` is the first call of `v₁` (`calls[t₁] = s(v₁, v₂)`), and `v₂`
had an earlier call `t₀ < t₁` with `v₃` (`calls[t₀] = s(v₂, v₃)`), then `v₃` never hears `v₁`'s
gossip (`v₁ ∉ gossipState calls v₃`). -/
theorem not_mem_gossipState_of_firstCall_lt {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) (hno : ∀ v : V, ¬ HearsOwnGossip calls v)
    {v₁ v₂ v₃ : V} {t₀ t₁ : Fin calls.length}
    (ht₁ : IsFirstCallOf calls v₁ t₁) (he₁ : calls[t₁] = s(v₁, v₂))
    (hlt : t₀ < t₁) (he₀ : calls[t₀] = s(v₂, v₃)) :
    v₁ ∉ gossipState calls v₃ := by
  intro hmem
  have htake_succ : calls.take ((t₁ : ℕ) + 1) = calls.take (t₁ : ℕ) ++ [s(v₁, v₂)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem t₁.isLt, Option.toList_some]
    exact congrArg (fun x ↦ calls.take (t₁ : ℕ) ++ [x]) he₁
  have hnot_v₁ : ∀ e ∈ calls.take (t₁ : ℕ), v₁ ∉ e := by
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
    rw [List.getElem_take]
    have hi_lt : i < (t₁ : ℕ) := by rw [List.length_take] at hi; omega
    exact ht₁.2 ⟨i, hi_lt.trans t₁.isLt⟩ hi_lt
  have hv₁_pref : ∀ u : V,
      v₁ ∈ gossipState (calls.take ((t₁ : ℕ) + 1)) u ↔ u = v₁ ∨ u = v₂ := by
    intro u
    rw [htake_succ, gossipState_concat, gossipStep_mk]
    split_ifs with hu
    · simp only [mem_union, mem_gossipState_iff_eq_of_forall_not_mem hnot_v₁, true_or, hu]
    · rw [mem_gossipState_iff_eq_of_forall_not_mem hnot_v₁]
      exact ⟨fun h ↦ False.elim (hu (Or.inl h)), fun h ↦ False.elim (hu h)⟩
  have ht₀_mem : s(v₂, v₃) ∈ calls.take (t₁ : ℕ) := by
    rw [← he₀, List.mem_iff_getElem]
    refine ⟨(t₀ : ℕ), ?_, by rw [List.getElem_take]; rfl⟩
    rw [List.length_take]
    exact lt_min hlt t₀.isLt
  have hv₃_v₂ : v₃ ∈ gossipState (calls.take (t₁ : ℕ)) v₂ := mem_gossipState_of_mem ht₀_mem
  have hv₃_pref : ∀ u : V, (u = v₁ ∨ u = v₂) →
      v₃ ∈ gossipState (calls.take ((t₁ : ℕ) + 1)) u := by
    intro u hu
    rw [htake_succ, gossipState_concat, gossipStep_mk]
    simp only [hu, ↓reduceIte, mem_union]
    exact Or.inr hv₃_v₂
  have hv₁_ne_v₃ : v₁ ≠ v₃ := by
    intro h_eq
    subst h_eq
    apply ht₁.2 t₀ hlt
    rw [he₀]; simp
  have hv₂_ne_v₃ : v₂ ≠ v₃ := by
    have hnd : ¬ calls[t₀].IsDiag :=
      (isValidCallSeq_iff calls).mp hvalid calls[t₀] (List.getElem_mem t₀.isLt)
    rwa [he₀, Sym2.mk_isDiag_iff] at hnd
  have hsplit_eq : calls = calls.take ((t₁ : ℕ) + 1) ++ calls.drop ((t₁ : ℕ) + 1) :=
    (List.take_append_drop ((t₁ : ℕ) + 1) calls).symm
  rw [hsplit_eq, mem_gossipState_append_iff] at hmem
  rcases hmem with ⟨u, hu₁, hu₂⟩
  have hu_eq : u = v₁ ∨ u = v₂ := (hv₁_pref u).mp hu₁
  have hu_ne : u ≠ v₃ := by rcases hu_eq with rfl | rfl <;> assumption
  exact hno v₃ (hearsOwnGossip_of_split hvalid (by omega) hu_ne (hv₃_pref u hu_eq) hu₂)

/-- Time-reversed dual of Lemma 6: if no don hears her own gossip in a valid call schedule `calls`,
`t₁` is the final call of `v₁` (`calls[t₁] = s(v₁, v₂)`), and `v₂` has a later call `t₂ > t₁` with
`v₃` (`calls[t₂] = s(v₂, v₃)`), then `v₁` never learns `v₃`'s gossip (`v₃ ∉ gossipState calls v₁`).
-/
theorem not_mem_gossipState_of_lt_finalCall {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) (hno : ∀ v : V, ¬ HearsOwnGossip calls v)
    {v₁ v₂ v₃ : V} {t₁ t₂ : Fin calls.length}
    (ht₁ : IsFinalCallOf calls v₁ t₁) (he₁ : calls[t₁] = s(v₁, v₂))
    (hlt : t₁ < t₂) (he₂ : calls[t₂] = s(v₂, v₃)) :
    v₃ ∉ gossipState calls v₁ := by
  intro hmem
  have htake_succ : calls.take ((t₁ : ℕ) + 1) = calls.take (t₁ : ℕ) ++ [s(v₁, v₂)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem t₁.isLt, Option.toList_some]
    exact congrArg (fun x ↦ calls.take (t₁ : ℕ) ++ [x]) he₁
  have hnot_v₁ : ∀ e ∈ calls.drop ((t₁ : ℕ) + 1), v₁ ∉ e := by
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
    rw [List.getElem_drop]
    have hi_lt : (t₁ : ℕ) + 1 + i < calls.length := by rw [List.length_drop] at hi; omega
    have hlt_i : t₁ < ⟨(t₁ : ℕ) + 1 + i, hi_lt⟩ := by
      change (t₁ : ℕ) < (t₁ : ℕ) + 1 + i; omega
    exact ht₁.2 ⟨(t₁ : ℕ) + 1 + i, hi_lt⟩ hlt_i
  have hstate_v₁ : gossipState calls v₁ = gossipState (calls.take ((t₁ : ℕ) + 1)) v₁ := by
    conv_lhs => rw [← List.take_append_drop ((t₁ : ℕ) + 1) calls]
    exact gossipState_append_eq_of_forall_not_mem _ _ hnot_v₁
  have hstate_eq :
      gossipState (calls.take ((t₁ : ℕ) + 1)) v₁ =
        gossipState (calls.take ((t₁ : ℕ) + 1)) v₂ := by
    rw [htake_succ, gossipState_concat, gossipStep_mk]
    simp
  rw [hstate_v₁, hstate_eq] at hmem
  have ht₂_mem : s(v₃, v₂) ∈ calls.drop ((t₁ : ℕ) + 1) := by
    rw [Sym2.eq_swap, ← he₂, List.mem_iff_getElem]
    refine ⟨(t₂ : ℕ) - ((t₁ : ℕ) + 1), ?_, ?_⟩
    · rw [List.length_drop]
      have : (t₁ : ℕ) < (t₂ : ℕ) := hlt
      omega
    · rw [List.getElem_drop]
      congr 1
      have : (t₁ : ℕ) < (t₂ : ℕ) := hlt
      omega
  have hv₂_suf : v₂ ∈ gossipState (calls.drop ((t₁ : ℕ) + 1)) v₃ :=
    mem_gossipState_of_mem ht₂_mem
  have hv₂_ne_v₃ : v₂ ≠ v₃ := by
    have hnd : ¬ calls[t₂].IsDiag :=
      (isValidCallSeq_iff calls).mp hvalid calls[t₂] (List.getElem_mem t₂.isLt)
    rwa [he₂, Sym2.mk_isDiag_iff] at hnd
  exact hno v₃ (hearsOwnGossip_of_split hvalid (by omega) hv₂_ne_v₃ hmem hv₂_suf)

/-- If `t` is a mutual first call `calls[t] = s(v₁, v₂)`, then after all calls, whoever hears
`v₁`'s gossip also hears `v₂`'s gossip (`main.tex:135`). -/
theorem mem_gossipState_iff_of_isMutualFirstCall {calls : List (Sym2 V)} {t : Fin calls.length}
    (ht : IsMutualFirstCall calls t) {v₁ v₂ : V} (he : calls[t] = s(v₁, v₂)) (w : V) :
    v₁ ∈ gossipState calls w ↔ v₂ ∈ gossipState calls w := by
  have ht₁ : IsFirstCallOf calls v₁ t := ht v₁ (by rw [he]; simp)
  have ht₂ : IsFirstCallOf calls v₂ t := ht v₂ (by rw [he]; simp)
  have htake_succ : calls.take ((t : ℕ) + 1) = calls.take (t : ℕ) ++ [s(v₁, v₂)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem t.isLt, Option.toList_some]
    exact congrArg (fun x ↦ calls.take (t : ℕ) ++ [x]) he
  have hnot_v₁ : ∀ e ∈ calls.take (t : ℕ), v₁ ∉ e := by
    intro e he'
    rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
    rw [List.getElem_take]
    have hi_lt : i < (t : ℕ) := by rw [List.length_take] at hi; omega
    exact ht₁.2 ⟨i, hi_lt.trans t.isLt⟩ hi_lt
  have hnot_v₂ : ∀ e ∈ calls.take (t : ℕ), v₂ ∉ e := by
    intro e he'
    rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
    rw [List.getElem_take]
    have hi_lt : i < (t : ℕ) := by rw [List.length_take] at hi; omega
    exact ht₂.2 ⟨i, hi_lt.trans t.isLt⟩ hi_lt
  have hpref_iff : ∀ u : V,
      v₁ ∈ gossipState (calls.take ((t : ℕ) + 1)) u ↔
        v₂ ∈ gossipState (calls.take ((t : ℕ) + 1)) u := by
    intro u
    rw [htake_succ, gossipState_concat, gossipStep_mk]
    split_ifs with hu
    · simp [mem_gossipState_iff_eq_of_forall_not_mem hnot_v₁,
        mem_gossipState_iff_eq_of_forall_not_mem hnot_v₂]
    · rw [mem_gossipState_iff_eq_of_forall_not_mem hnot_v₁,
        mem_gossipState_iff_eq_of_forall_not_mem hnot_v₂]
      exact ⟨fun h ↦ False.elim (hu (Or.inl h)), fun h ↦ False.elim (hu (Or.inr h))⟩
  conv_lhs => rw [← List.take_append_drop ((t : ℕ) + 1) calls, mem_gossipState_append_iff]
  conv_rhs => rw [← List.take_append_drop ((t : ℕ) + 1) calls, mem_gossipState_append_iff]
  exact exists_congr fun u ↦ and_congr_left fun _ ↦ hpref_iff u

/-- If `t` is a mutual final call `calls[t] = s(v₁, v₂)`, then after all calls, `v₁` and `v₂` know
the exact same set of gossips (`main.tex:135`). -/
theorem gossipState_eq_of_isMutualFinalCall {calls : List (Sym2 V)} {t : Fin calls.length}
    (ht : IsMutualFinalCall calls t) {v₁ v₂ : V} (he : calls[t] = s(v₁, v₂)) :
    gossipState calls v₁ = gossipState calls v₂ := by
  have ht₁ : IsFinalCallOf calls v₁ t := ht v₁ (by rw [he]; simp)
  have ht₂ : IsFinalCallOf calls v₂ t := ht v₂ (by rw [he]; simp)
  have htake_succ : calls.take ((t : ℕ) + 1) = calls.take (t : ℕ) ++ [s(v₁, v₂)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem t.isLt, Option.toList_some]
    exact congrArg (fun x ↦ calls.take (t : ℕ) ++ [x]) he
  have hnot_v₁ : ∀ e ∈ calls.drop ((t : ℕ) + 1), v₁ ∉ e := by
    intro e he'
    rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
    rw [List.getElem_drop]
    have hi_lt : (t : ℕ) + 1 + i < calls.length := by rw [List.length_drop] at hi; omega
    have hlt_i : t < ⟨(t : ℕ) + 1 + i, hi_lt⟩ := by change (t : ℕ) < (t : ℕ) + 1 + i; omega
    exact ht₁.2 ⟨(t : ℕ) + 1 + i, hi_lt⟩ hlt_i
  have hnot_v₂ : ∀ e ∈ calls.drop ((t : ℕ) + 1), v₂ ∉ e := by
    intro e he'
    rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
    rw [List.getElem_drop]
    have hi_lt : (t : ℕ) + 1 + i < calls.length := by rw [List.length_drop] at hi; omega
    have hlt_i : t < ⟨(t : ℕ) + 1 + i, hi_lt⟩ := by change (t : ℕ) < (t : ℕ) + 1 + i; omega
    exact ht₂.2 ⟨(t : ℕ) + 1 + i, hi_lt⟩ hlt_i
  have h₁ : gossipState calls v₁ = gossipState (calls.take ((t : ℕ) + 1)) v₁ := by
    conv_lhs => rw [← List.take_append_drop ((t : ℕ) + 1) calls]
    exact gossipState_append_eq_of_forall_not_mem _ _ hnot_v₁
  have h₂ : gossipState calls v₂ = gossipState (calls.take ((t : ℕ) + 1)) v₂ := by
    conv_lhs => rw [← List.take_append_drop ((t : ℕ) + 1) calls]
    exact gossipState_append_eq_of_forall_not_mem _ _ hnot_v₂
  rw [h₁, h₂, htake_succ, gossipState_concat, gossipStep_mk]
  simp

/-- If `t` is a mutual final call `calls[t] = s(v₁, v₂)`, then `knownCard calls v₁ =
knownCard calls v₂` (`main.tex:135`). -/
theorem knownCard_eq_of_isMutualFinalCall {calls : List (Sym2 V)} {t : Fin calls.length}
    (ht : IsMutualFinalCall calls t) {v₁ v₂ : V} (he : calls[t] = s(v₁, v₂)) :
    knownCard calls v₁ = knownCard calls v₂ := by
  rw [knownCard_def, knownCard_def, gossipState_eq_of_isMutualFinalCall ht he]

/-! ### Miscellaneous Walk Component Containment for Lemma 7 (`main.tex:141-143`) -/

private lemma passesGossipOf_misc_mem_compMap {calls : List (Sym2 V)} {v : V}
    {t : Fin calls.length} (hpass : passesGossipOf calls v t) :
    ∃ u ∈ calls[t],
      u ∈ compMap (miscEdgeList calls) v ∨
        ∃ (t₀ : Fin calls.length) (w₁ : V),
          IsFirstCallOf calls v t₀ ∧ calls[t₀] = s(v, w₁) ∧
            u ∈ compMap (miscEdgeList calls) w₁ := by
  rw [passesGossipOf_iff] at hpass
  rcases hpass with ⟨u, hu_mem, hv_u⟩
  refine ⟨u, hu_mem, ?_⟩
  rw [mem_gossipState_iff_hasTemporalWalk, hasTemporalWalk_iff] at hv_u
  rcases hv_u with ⟨k, w, idx, hw0, hwk, hmono, hedge⟩
  rcases k with _ | k
  · left
    have huv : u = v := hwk.symm.trans hw0
    subst huv; exact self_mem_compMap _ _
  · have hlen_take : (calls.take (t : ℕ)).length = (t : ℕ) :=
      List.length_take_of_le (le_of_lt t.isLt)
    let τ : Fin (k + 1) → Fin calls.length := fun r ↦
      ⟨(idx r : ℕ), ((idx r).isLt.trans_eq hlen_take).trans t.isLt⟩
    have hτ_lt : ∀ r : Fin (k + 1), τ r < t := fun r ↦ (idx r).isLt.trans_eq hlen_take
    have hτ_mono : StrictMono τ := fun a b hab ↦ hmono hab
    have hτ_edge : ∀ r : Fin (k + 1), calls[τ r] = s(w r.castSucc, w r.succ) := by
      intro r
      have h := hedge r
      change (calls.take (t : ℕ))[(idx r : ℕ)] = _ at h
      rwa [List.getElem_take] at h
    have hnot_final : ∀ r : Fin (k + 1), ¬ IsMutualFinalCall calls (τ r) := by
      intro r hfin
      have hfinal_r : IsFinalCallOf calls (w r.succ) (τ r) :=
        hfin (w r.succ) (by rw [hτ_edge r]; simp)
      by_cases hr : (r : ℕ) < k
      · let r' : Fin (k + 1) := ⟨(r : ℕ) + 1, by omega⟩
        have hlt_rr' : τ r < τ r' := hτ_mono (by change (r : ℕ) < (r : ℕ) + 1; omega)
        have hmem_r' : w r.succ ∈ calls[τ r'] := by
          have : w r.succ = w r'.castSucc := by congr 1
          rw [this, hτ_edge r']; simp
        exact hfinal_r.2 (τ r') hlt_rr' hmem_r'
      · have hr_eq : r = Fin.last k := by ext; simp; omega
        have hw_eq : w r.succ = u := by
          have : r.succ = Fin.last (k + 1) := by ext; simp [hr_eq]
          rw [this, hwk]
        rw [hw_eq] at hfinal_r
        exact hfinal_r.2 t (hτ_lt r) hu_mem
    have hnot_first_succ : ∀ (r : Fin (k + 1)), 0 < (r : ℕ) →
        ¬ IsMutualFirstCall calls (τ r) := by
      intro r hr_pos hfirst
      have hfirst_r : IsFirstCallOf calls (w r.castSucc) (τ r) :=
        hfirst (w r.castSucc) (by rw [hτ_edge r]; simp)
      let r_prev : Fin (k + 1) := ⟨(r : ℕ) - 1, by omega⟩
      have hlt_prev : τ r_prev < τ r := hτ_mono (by change (r : ℕ) - 1 < (r : ℕ); omega)
      have hmem_prev : w r.castSucc ∈ calls[τ r_prev] := by
        have : w r.castSucc = w r_prev.succ := by congr 1; ext; dsimp [r_prev]; omega
        rw [this, hτ_edge r_prev]; simp
      exact hfirst_r.2 (τ r_prev) hlt_prev hmem_prev
    have hcomp_tail : ∀ m : ℕ, (hm : m ≤ k + 1) → 1 ≤ m →
        w ⟨m, by omega⟩ ∈ compMap (miscEdgeList calls) (w ⟨1, by omega⟩) := by
      intro m hm h1
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hm'0 : m' = 0
        · subst hm'0; exact self_mem_compMap _ _
        · have hprev := ih (by omega) (by omega)
          let r : Fin (k + 1) := ⟨m', by omega⟩
          have hr_misc : τ r ∈ miscCalls calls :=
            (mem_miscCalls_iff calls (τ r)).mpr ⟨hnot_first_succ r (by change 0 < m'; omega),
              hnot_final r⟩
          have hedge_mem : s(w r.castSucc, w r.succ) ∈ miscEdgeList calls := by
            rw [← hτ_edge r]; exact getElem_mem_miscEdgeList hr_misc
          have heq_comp :
              compMap (miscEdgeList calls) (w r.succ) =
                compMap (miscEdgeList calls) (w r.castSucc) :=
            compMap_eq_of_mem_edge hedge_mem (by simp) (by simp)
          rw [compMap_eq_of_mem] at hprev ⊢
          exact heq_comp.trans hprev
    have hu_in_w1 : u ∈ compMap (miscEdgeList calls) (w ⟨1, by omega⟩) := by
      have h := hcomp_tail (k + 1) (le_refl _) (by omega)
      simpa [Fin.last] using (hwk ▸ h)
    by_cases hfirst0 : IsMutualFirstCall calls (τ 0)
    · right
      have hw0_edge : calls[τ 0] = s(v, w ⟨1, by omega⟩) := by simpa [hw0] using hτ_edge 0
      exact ⟨τ 0, w ⟨1, by omega⟩, hfirst0 v (by rw [hw0_edge]; simp), hw0_edge, hu_in_w1⟩
    · left
      have h0_misc : τ 0 ∈ miscCalls calls :=
        (mem_miscCalls_iff calls (τ 0)).mpr ⟨hfirst0, hnot_final 0⟩
      have hedge0 : s(v, w ⟨1, by omega⟩) ∈ miscEdgeList calls := by
        have hw0_edge : calls[τ 0] = s(v, w ⟨1, by omega⟩) := by simpa [hw0] using hτ_edge 0
        rw [← hw0_edge]; exact getElem_mem_miscEdgeList h0_misc
      rw [compMap_eq_of_mem_edge hedge0 (u := v) (v := w ⟨1, by omega⟩) (by simp) (by simp)]
      exact hu_in_w1

private lemma informsVertex_misc_mem_compMap {calls : List (Sym2 V)} {v : V}
    {t : Fin calls.length} (hinf : informsVertex calls v t) :
    ∃ u ∈ calls[t],
      u ∈ compMap (miscEdgeList calls) v ∨
        ∃ (t₁ : Fin calls.length) (w₂ : V),
          IsFinalCallOf calls v t₁ ∧ calls[t₁] = s(w₂, v) ∧
            u ∈ compMap (miscEdgeList calls) w₂ := by
  rw [informsVertex_iff] at hinf
  rcases hinf with ⟨u, hu_mem, hu_v⟩
  refine ⟨u, hu_mem, ?_⟩
  rw [mem_gossipState_iff_hasTemporalWalk, hasTemporalWalk_iff] at hu_v
  rcases hu_v with ⟨k, w, idx, hw0, hwk, hmono, hedge⟩
  rcases k with _ | k
  · left
    have huv : u = v := hw0.symm.trans hwk
    subst huv; exact self_mem_compMap _ _
  · have hlen_drop : (calls.drop ((t : ℕ) + 1)).length = calls.length - ((t : ℕ) + 1) :=
      List.length_drop
    let τ : Fin (k + 1) → Fin calls.length := fun r ↦
      ⟨(t : ℕ) + 1 + (idx r : ℕ), by
        have hlt : (idx r : ℕ) < calls.length - ((t : ℕ) + 1) := (idx r).isLt.trans_eq hlen_drop
        omega⟩
    have hτ_gt : ∀ r : Fin (k + 1), t < τ r := fun r ↦ by
      change (t : ℕ) < (t : ℕ) + 1 + (idx r : ℕ); omega
    have hτ_mono : StrictMono τ := fun a b hab ↦ by
      have h := hmono hab
      change (t : ℕ) + 1 + (idx a : ℕ) < (t : ℕ) + 1 + (idx b : ℕ); omega
    have hτ_edge : ∀ r : Fin (k + 1), calls[τ r] = s(w r.castSucc, w r.succ) := by
      intro r
      have h := hedge r
      change (calls.drop ((t : ℕ) + 1))[(idx r : ℕ)] = _ at h
      rwa [List.getElem_drop] at h
    have hnot_first : ∀ r : Fin (k + 1), ¬ IsMutualFirstCall calls (τ r) := by
      intro r hfirst
      have hfirst_r : IsFirstCallOf calls (w r.castSucc) (τ r) :=
        hfirst (w r.castSucc) (by rw [hτ_edge r]; simp)
      by_cases hr : 0 < (r : ℕ)
      · let r_prev : Fin (k + 1) := ⟨(r : ℕ) - 1, by omega⟩
        have hlt_prev : τ r_prev < τ r := hτ_mono (by change (r : ℕ) - 1 < (r : ℕ); omega)
        have hmem_prev : w r.castSucc ∈ calls[τ r_prev] := by
          have : w r.castSucc = w r_prev.succ := by congr 1; ext; dsimp [r_prev]; omega
          rw [this, hτ_edge r_prev]; simp
        exact hfirst_r.2 (τ r_prev) hlt_prev hmem_prev
      · have hr0 : r = 0 := by ext; change (r : ℕ) = 0; omega
        have hw_eq : w r.castSucc = u := by
          have : r.castSucc = 0 := by ext; simp [hr0]
          rw [this, hw0]
        rw [hw_eq] at hfirst_r
        exact hfirst_r.2 t (hτ_gt r) hu_mem
    have hnot_final_init : ∀ (r : Fin (k + 1)), (r : ℕ) < k →
        ¬ IsMutualFinalCall calls (τ r) := by
      intro r hr_lt hfinal
      have hfinal_r : IsFinalCallOf calls (w r.succ) (τ r) :=
        hfinal (w r.succ) (by rw [hτ_edge r]; simp)
      let r_next : Fin (k + 1) := ⟨(r : ℕ) + 1, by omega⟩
      have hlt_next : τ r < τ r_next := hτ_mono (by change (r : ℕ) < (r : ℕ) + 1; omega)
      have hmem_next : w r.succ ∈ calls[τ r_next] := by
        have : w r.succ = w r_next.castSucc := by congr 1
        rw [this, hτ_edge r_next]; simp
      exact hfinal_r.2 (τ r_next) hlt_next hmem_next
    have hcomp_init : ∀ m : ℕ, (hm : m ≤ k) →
        w ⟨m, by omega⟩ ∈ compMap (miscEdgeList calls) u := by
      intro m hm
      induction m with
      | zero => simpa [hw0] using self_mem_compMap (miscEdgeList calls) u
      | succ m' ih =>
        have hprev := ih (by omega)
        let r : Fin (k + 1) := ⟨m', by omega⟩
        have hr_misc : τ r ∈ miscCalls calls :=
          (mem_miscCalls_iff calls (τ r)).mpr ⟨hnot_first r,
            hnot_final_init r (by change m' < k; omega)⟩
        have hedge_mem : s(w r.castSucc, w r.succ) ∈ miscEdgeList calls := by
          rw [← hτ_edge r]; exact getElem_mem_miscEdgeList hr_misc
        have heq_comp :
            compMap (miscEdgeList calls) (w r.succ) =
              compMap (miscEdgeList calls) (w r.castSucc) :=
          compMap_eq_of_mem_edge hedge_mem (by simp) (by simp)
        rw [compMap_eq_of_mem] at hprev ⊢
        exact heq_comp.trans hprev
    have hu_in_wk : u ∈ compMap (miscEdgeList calls) (w ⟨k, by omega⟩) :=
      compMap_symm _ (hcomp_init k (le_refl k))
    let r_last : Fin (k + 1) := Fin.last k
    have hlast_edge : calls[τ r_last] = s(w ⟨k, by omega⟩, v) := by
      have h := hτ_edge r_last
      have h1 : w r_last.castSucc = w ⟨k, by omega⟩ := rfl
      have h2 : w r_last.succ = v := by
        have : r_last.succ = Fin.last (k + 1) := rfl
        rw [this, hwk]
      rwa [h1, h2] at h
    by_cases hfinal_last : IsMutualFinalCall calls (τ r_last)
    · right
      exact ⟨τ r_last, w ⟨k, by omega⟩, hfinal_last v (by rw [hlast_edge]; simp),
        hlast_edge, hu_in_wk⟩
    · left
      have hlast_misc : τ r_last ∈ miscCalls calls :=
        (mem_miscCalls_iff calls (τ r_last)).mpr ⟨hnot_first r_last, hfinal_last⟩
      have hedge_last : s(w ⟨k, by omega⟩, v) ∈ miscEdgeList calls := by
        rw [← hlast_edge]; exact getElem_mem_miscEdgeList hlast_misc
      rw [← compMap_eq_of_mem_edge hedge_last (u := w ⟨k, by omega⟩) (v := v) (by simp) (by simp)]
      exact hu_in_wk

section Fintype

variable [Fintype V]

/-- **Lemma 6 (`main.tex:127-133`)**: Suppose no don hears her own gossip in a valid call schedule
`calls`. If `t₁` is the first call of `v₁` (`calls[t₁] = s(v₁, v₂)`), and `v₂` had an earlier call
`t₀ < t₁` with `v₃` (`calls[t₀] = s(v₂, v₃)`), then `v₃` never hears `v₁`'s gossip
(`v₃ ∉ hearersOf calls v₁`). -/
theorem not_mem_hearersOf_of_firstCall_lt {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) (hno : ∀ v : V, ¬ HearsOwnGossip calls v)
    {v₁ v₂ v₃ : V} {t₀ t₁ : Fin calls.length}
    (ht₁ : IsFirstCallOf calls v₁ t₁) (he₁ : calls[t₁] = s(v₁, v₂))
    (hlt : t₀ < t₁) (he₀ : calls[t₀] = s(v₂, v₃)) :
    v₃ ∉ hearersOf calls v₁ := by
  rw [mem_hearersOf_iff]
  exact not_mem_gossipState_of_firstCall_lt hvalid hno ht₁ he₁ hlt he₀

/-- **Lemma 6 (`main.tex:127-133`, cardinality form)**: If no don hears her own gossip in a valid
call schedule `calls`, `t₁` is the first call of `v₁` (`calls[t₁] = s(v₁, v₂)`), and `v₂` had an
earlier call `t₀ < t₁` (`calls[t₀] = s(v₂, v₃)`), then `hearersCard calls v₁ < Fintype.card V`
($a_1 \ne n$). -/
theorem hearersCard_lt_card_of_firstCall_lt {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) (hno : ∀ v : V, ¬ HearsOwnGossip calls v)
    {v₁ v₂ v₃ : V} {t₀ t₁ : Fin calls.length}
    (ht₁ : IsFirstCallOf calls v₁ t₁) (he₁ : calls[t₁] = s(v₁, v₂))
    (hlt : t₀ < t₁) (he₀ : calls[t₀] = s(v₂, v₃)) :
    hearersCard calls v₁ < Fintype.card V := by
  rw [hearersCard_def]
  apply Finset.card_lt_card
  rw [ssubset_univ_iff]
  intro huniv
  have hmem : v₃ ∈ hearersOf calls v₁ := by rw [huniv]; exact mem_univ v₃
  exact not_mem_hearersOf_of_firstCall_lt hvalid hno ht₁ he₁ hlt he₀ hmem

/-- **Consequence of Lemma 6 (`main.tex:135`)**: If no don hears her own gossip in a valid call
schedule `calls`, `hearersCard calls v₁ = Fintype.card V` ($a_{v_1} = n$), and `t₁` is the first
call of `v₁`, then `t₁` is a mutual first call (`IsMutualFirstCall calls t₁`). -/
theorem isMutualFirstCall_of_hearersCard_eq_card {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) (hno : ∀ v : V, ¬ HearsOwnGossip calls v)
    {v₁ : V} (ha : hearersCard calls v₁ = Fintype.card V)
    {t₁ : Fin calls.length} (ht₁ : IsFirstCallOf calls v₁ t₁) :
    IsMutualFirstCall calls t₁ := by
  rcases Sym2.mem_iff_exists.mp ht₁.1 with ⟨v₂, he₁⟩
  intro w hw
  rw [he₁, Sym2.mem_iff] at hw
  rcases hw with rfl | rfl
  · exact ht₁
  · refine ⟨by rw [he₁]; simp, ?_⟩
    intro t₀ hlt hmem₀
    rcases Sym2.mem_iff_exists.mp hmem₀ with ⟨v₃, he₀⟩
    have hlt_card := hearersCard_lt_card_of_firstCall_lt hvalid hno ht₁ he₁ hlt he₀
    omega

/-- **Time-reversed dual of Lemma 6 (`main.tex:135`)**: If no don hears her own gossip in a valid
call schedule `calls`, `knownCard calls v₁ = Fintype.card V` ($b_{v_1} = n$), and `t₁` is the final
call of `v₁`, then `t₁` is a mutual final call (`IsMutualFinalCall calls t₁`). -/
theorem isMutualFinalCall_of_knownCard_eq_card {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) (hno : ∀ v : V, ¬ HearsOwnGossip calls v)
    {v₁ : V} (hb : knownCard calls v₁ = Fintype.card V)
    {t₁ : Fin calls.length} (ht₁ : IsFinalCallOf calls v₁ t₁) :
    IsMutualFinalCall calls t₁ := by
  rcases Sym2.mem_iff_exists.mp ht₁.1 with ⟨v₂, he₁⟩
  intro w hw
  rw [he₁, Sym2.mem_iff] at hw
  rcases hw with rfl | rfl
  · exact ht₁
  · refine ⟨by rw [he₁]; simp, ?_⟩
    intro t₂ hlt hmem₂
    rcases Sym2.mem_iff_exists.mp hmem₂ with ⟨v₃, he₂⟩
    have hnot := not_mem_gossipState_of_lt_finalCall hvalid hno ht₁ he₁ hlt he₂
    have huniv : gossipState calls v₁ = Finset.univ :=
      eq_univ_of_card (gossipState calls v₁) (by rwa [← knownCard_def])
    rw [huniv] at hnot
    exact hnot (mem_univ v₃)

/-- If `t` is a mutual first call `calls[t] = s(v₁, v₂)`, then `hearersOf calls v₁ =
hearersOf calls v₂` (`main.tex:135`). -/
theorem hearersOf_eq_of_isMutualFirstCall {calls : List (Sym2 V)} {t : Fin calls.length}
    (ht : IsMutualFirstCall calls t) {v₁ v₂ : V} (he : calls[t] = s(v₁, v₂)) :
    hearersOf calls v₁ = hearersOf calls v₂ := by
  ext w
  rw [mem_hearersOf_iff, mem_hearersOf_iff]
  exact mem_gossipState_iff_of_isMutualFirstCall ht he w

/-- If `t` is a mutual first call `calls[t] = s(v₁, v₂)`, then `hearersCard calls v₁ =
hearersCard calls v₂` (`main.tex:135`). -/
theorem hearersCard_eq_of_isMutualFirstCall {calls : List (Sym2 V)} {t : Fin calls.length}
    (ht : IsMutualFirstCall calls t) {v₁ v₂ : V} (he : calls[t] = s(v₁, v₂)) :
    hearersCard calls v₁ = hearersCard calls v₂ := by
  rw [hearersCard_def, hearersCard_def, hearersOf_eq_of_isMutualFirstCall ht he]

/-- **Lemma 7 (`main.tex:137-143`)**: Suppose there are at most $n - 4$ miscellaneous calls
(`(miscCalls calls).card + 4 ≤ Fintype.card V`), and the miscellaneous calls do not isolate any
vertex (`∀ w : V, ∃ t ∈ miscCalls calls, w ∈ calls[t]`). Then every don $v$ has at least one
unrelated call (`1 ≤ unrelatedCallsCard calls v`, i.e. $c_v \ge 1$). -/
theorem one_le_unrelatedCallsCard_of_no_misc_isolated {calls : List (Sym2 V)}
    (hmisc_card : (miscCalls calls).card + 4 ≤ Fintype.card V)
    (hno_iso : ∀ w : V, ∃ t ∈ miscCalls calls, w ∈ calls[t]) (v : V) :
    1 ≤ unrelatedCallsCard calls v := by
  have h4_comp : 4 ≤ (components (miscEdgeList calls)).card := by
    have hle := card_univ_le_length_add_card_components (V := V) (miscEdgeList calls)
    rw [length_miscEdgeList] at hle
    omega
  let w₁ : V :=
    if h : ∃ (w : V) (t₀ : Fin calls.length), IsFirstCallOf calls v t₀ ∧ calls[t₀] = s(v, w)
    then h.choose else v
  let w₂ : V :=
    if h : ∃ (w : V) (t₁ : Fin calls.length), IsFinalCallOf calls v t₁ ∧ calls[t₁] = s(w, v)
    then h.choose else v
  let badComps : Finset (Finset V) :=
    {compMap (miscEdgeList calls) v,
     compMap (miscEdgeList calls) w₁,
     compMap (miscEdgeList calls) w₂}
  have hbad_card : badComps.card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_two) 1)
  have hex_comp : ∃ C ∈ components (miscEdgeList calls), C ∉ badComps := by
    by_contra hsub
    push Not at hsub
    have hle : (components (miscEdgeList calls)).card ≤ badComps.card := card_le_card hsub
    omega
  rcases hex_comp with ⟨C, hC_mem, hC_not_bad⟩
  rw [mem_components_iff] at hC_mem
  rcases hC_mem with ⟨w, rfl⟩
  rcases hno_iso w with ⟨t, ht_misc, hw_t⟩
  have hcomp_u : ∀ u ∈ calls[t],
      compMap (miscEdgeList calls) u = compMap (miscEdgeList calls) w := by
    intro u hu_t
    exact compMap_eq_of_mem_edge (getElem_mem_miscEdgeList ht_misc) hu_t hw_t
  have ht_unrel : t ∈ unrelatedCalls calls v := by
    rw [mem_unrelatedCalls_iff]
    refine ⟨?_, ?_⟩
    · intro hinf
      rcases informsVertex_misc_mem_compMap hinf with
        ⟨u, hu_t, hu_v | ⟨t₁, w₂', ht₁, he₁, hu_w₂'⟩⟩
      · have hC_eq : compMap (miscEdgeList calls) u = compMap (miscEdgeList calls) v :=
          (compMap_eq_of_mem _).mp hu_v
        rw [hcomp_u u hu_t] at hC_eq
        exact hC_not_bad (by simp [badComps, hC_eq])
      · have hex : ∃ (w : V) (t₁ : Fin calls.length),
            IsFinalCallOf calls v t₁ ∧ calls[t₁] = s(w, v) := ⟨w₂', t₁, ht₁, he₁⟩
        have hw₂_def : w₂ = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
        rcases hex.choose_spec with ⟨t₁_c, ht₁_c, he₁_c⟩
        have ht₁_eq : t₁ = t₁_c := ht₁.unique ht₁_c
        have he_eq : s(w₂', v) = s(w₂, v) := by
          rw [← he₁, ht₁_eq, hw₂_def, he₁_c]
        have hw₂'_eq : w₂' = w₂ ∨ w₂' = v := by
          rw [Sym2.eq_iff] at he_eq
          rcases he_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hC_eq : compMap (miscEdgeList calls) u = compMap (miscEdgeList calls) w₂' :=
          (compMap_eq_of_mem _).mp hu_w₂'
        rw [hcomp_u u hu_t] at hC_eq
        rcases hw₂'_eq with rfl | rfl <;> exact hC_not_bad (by simp [badComps, hC_eq])
    · intro hpass
      rcases passesGossipOf_misc_mem_compMap hpass with
        ⟨u, hu_t, hu_v | ⟨t₀, w₁', ht₀, he₀, hu_w₁'⟩⟩
      · have hC_eq : compMap (miscEdgeList calls) u = compMap (miscEdgeList calls) v :=
          (compMap_eq_of_mem _).mp hu_v
        rw [hcomp_u u hu_t] at hC_eq
        exact hC_not_bad (by simp [badComps, hC_eq])
      · have hex : ∃ (w : V) (t₀ : Fin calls.length),
            IsFirstCallOf calls v t₀ ∧ calls[t₀] = s(v, w) := ⟨w₁', t₀, ht₀, he₀⟩
        have hw₁_def : w₁ = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
        rcases hex.choose_spec with ⟨t₀_c, ht₀_c, he₀_c⟩
        have ht₀_eq : t₀ = t₀_c := ht₀.unique ht₀_c
        have he_eq : s(v, w₁') = s(v, w₁) := by
          rw [← he₀, ht₀_eq, hw₁_def, he₀_c]
        have hw₁'_eq : w₁' = w₁ ∨ w₁' = v := by
          rw [Sym2.eq_iff] at he_eq
          rcases he_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hC_eq : compMap (miscEdgeList calls) u = compMap (miscEdgeList calls) w₁' :=
          (compMap_eq_of_mem _).mp hu_w₁'
        rw [hcomp_u u hu_t] at hC_eq
        rcases hw₁'_eq with rfl | rfl <;> exact hC_not_bad (by simp [badComps, hC_eq])
  rw [unrelatedCallsCard_def]
  exact Finset.card_pos.mpr ⟨t, ht_unrel⟩

end Fintype

end Papers.arxiv_2506_17804
