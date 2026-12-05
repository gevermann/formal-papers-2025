module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04897.MelonMixedBoth
public import Papers.arxiv_2504_04897.MelonSmall

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Mixed Melon Graphs with a Single Odd Path or a Single Even Path

This module formalizes the remaining two mixed melon theorems from Section 3.3 of
Calamoneri–Corò–Paesani (`arXiv:2504.04897`):
1. **Theorem `lem:mixedmelonsingleo`** (`mixedMelon_singleOdd_evc_eq_vc_add_one`): for any mixed
   `k`-melon graph (`k ≥ 3`) with `|P_o| = 1`, `evc(G) = vc(G) + 1`, and `mixedSingleOddClass len`
   is a minimum eternal vertex cover class.
2. **Theorem `lem:mixedmelonsinglee`** (`mixedMelon_singleEven_evc_eq_vc`): for any mixed
   `k`-melon graph (`k ≥ 3`) with `|P_e| = 1`, `evc(G) = vc(G)`, and `mixedSingleEvenClass len` is
   a minimum eternal vertex cover class.
-/

namespace Papers.arxiv_2504_04897

public section

section ReflectionParityHelpers

private lemma even_rev_index_of_even {L j : ℕ} (hL : Even L) (hj : j < L - 1) :
    Even (L - 2 - j) ↔ Even j := by
  obtain ⟨m, hm⟩ := hL
  rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact ⟨fun _ ↦ ⟨q, hq⟩, fun _ ↦ ⟨m - 1 - q, by omega⟩⟩
  · exact ⟨fun ⟨r, hr⟩ ↦ by omega, fun ⟨r, hr⟩ ↦ by omega⟩

private lemma odd_rev_index_of_even {L j : ℕ} (hL : Even L) (hj : j < L - 1) :
    Odd (L - 2 - j) ↔ Odd j := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, even_rev_index_of_even hL hj]

private lemma even_rev_index_of_odd {L j : ℕ} (hL : Odd L) (hj : j < L - 1) :
    Even (L - 2 - j) ↔ Odd j := by
  obtain ⟨m, hm⟩ := hL
  rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact ⟨fun ⟨r, hr⟩ ↦ by omega, fun ⟨r, hr⟩ ↦ by omega⟩
  · exact ⟨fun _ ↦ ⟨q, hq⟩, fun _ ↦ ⟨m - 1 - q, by omega⟩⟩

private lemma odd_rev_index_of_odd {L j : ℕ} (hL : Odd L) (hj : j < L - 1) :
    Odd (L - 2 - j) ↔ Even j := by
  rw [← Nat.not_even_iff_odd, even_rev_index_of_odd hL hj, Nat.not_odd_iff_even]

end ReflectionParityHelpers

section MixedMelonSingleOdd

/-- The configuration `U_{x, P_e}` of Section 3.3 for a mixed melon graph with `|P_o| = 1`:
`pe` is external, every other even path is internal, and the unique odd path is an `s`-path
(`isS = true`) or a `t`-path (`isS = false`). -/
def mixedSingleOddConfig {k : ℕ} (len : Fin k → ℕ) (isS : Bool) (pe : Fin k) :
    Set (MelonVert len) :=
  { v | match v with
        | .source => True
        | .sink => True
        | .inner i j =>
          if Even (len i) then
            if i = pe then Even j.1 else Odd j.1
          else
            if isS then Even j.1 else Odd j.1 }

/-- The eternal vertex cover class `𝒰 = { U_{x, P_e} | x ∈ {s, t}, P_e ∈ P_e }` of
Theorem `lem:mixedmelonsingleo`. -/
def mixedSingleOddClass {k : ℕ} (len : Fin k → ℕ) : Set (Set (MelonVert len)) :=
  { U | ∃ (isS : Bool) (pe : Fin k), pe ∈ evenPathSet len ∧ U = mixedSingleOddConfig len isS pe }

private lemma melonRevIso_image_mixedSingleOddConfig {k : ℕ} (len : Fin k → ℕ)
    (isS : Bool) (pe : Fin k) :
    melonRevIso len '' mixedSingleOddConfig len isS pe = mixedSingleOddConfig len (!isS) pe := by
  ext v
  rw [Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    cases w with
    | source => rw [melonRevIso_source]; trivial
    | sink => rw [melonRevIso_sink]; trivial
    | inner i j =>
      rw [melonRevIso_inner]
      change (if Even (len i) then if i = pe then Even (len i - 2 - j.1) else Odd (len i - 2 - j.1)
        else if !isS then Even (len i - 2 - j.1) else Odd (len i - 2 - j.1))
      change (if Even (len i) then if i = pe then Even j.1 else Odd j.1
        else if isS then Even j.1 else Odd j.1) at hw
      by_cases hev : Even (len i)
      · simp only [hev, ↓reduceIte] at hw ⊢
        by_cases hipe : i = pe
        · subst hipe; simp only [↓reduceIte] at hw ⊢
          exact (even_rev_index_of_even hev j.isLt).mpr hw
        · simp only [hipe, ↓reduceIte] at hw ⊢
          exact (odd_rev_index_of_even hev j.isLt).mpr hw
      · have hodd : Odd (len i) := Nat.not_even_iff_odd.mp hev
        simp only [hev, ↓reduceIte] at hw ⊢
        cases isS <;>
          simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hw ⊢
        · exact (even_rev_index_of_odd hodd j.isLt).mpr hw
        · exact (odd_rev_index_of_odd hodd j.isLt).mpr hw
  · intro hv
    refine ⟨melonRevIso len v, ?_, melonRevIso_involutive len v⟩
    cases v with
    | source => rw [melonRevIso_source]; trivial
    | sink => rw [melonRevIso_sink]; trivial
    | inner i j =>
      rw [melonRevIso_inner]
      change (if Even (len i) then if i = pe then Even (len i - 2 - j.1) else Odd (len i - 2 - j.1)
        else if isS then Even (len i - 2 - j.1) else Odd (len i - 2 - j.1))
      change (if Even (len i) then if i = pe then Even j.1 else Odd j.1
        else if !isS then Even j.1 else Odd j.1) at hv
      by_cases hev : Even (len i)
      · simp only [hev, ↓reduceIte] at hv ⊢
        by_cases hipe : i = pe
        · subst hipe; simp only [↓reduceIte] at hv ⊢
          exact (even_rev_index_of_even hev j.isLt).mpr hv
        · simp only [hipe, ↓reduceIte] at hv ⊢
          exact (odd_rev_index_of_even hev j.isLt).mpr hv
      · have hodd : Odd (len i) := Nat.not_even_iff_odd.mp hev
        simp only [hev, ↓reduceIte] at hv ⊢
        cases isS <;>
          simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hv ⊢
        · exact (odd_rev_index_of_odd hodd j.isLt).mpr hv
        · exact (even_rev_index_of_odd hodd j.isLt).mpr hv

private lemma mixedSingleOddConfig_isVertexCover {k : ℕ} {len : Fin k → ℕ}
    (isS : Bool) (pe : Fin k) :
    (melonGraph len).IsVertexCover (mixedSingleOddConfig len isS pe) := by
  intro u v hadj
  cases u with
  | source => exact Or.inl trivial
  | sink => exact Or.inl trivial
  | inner i j =>
    cases v with
    | source => exact Or.inr trivial
    | sink => exact Or.inr trivial
    | inner i' j' =>
      obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len i i' j j').mp hadj
      · change (if Even (len i) then if i = pe then Even j.1 else Odd j.1
            else if isS then Even j.1 else Odd j.1) ∨
          (if Even (len i) then if i = pe then Even j'.1 else Odd j'.1
            else if isS then Even j'.1 else Odd j'.1)
        rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj_ev : Even j.1 := ⟨q, hq⟩
          have hj'_odd : Odd j'.1 := ⟨q, by omega⟩
          split_ifs <;> [exact Or.inl hj_ev; exact Or.inr hj'_odd; exact Or.inl hj_ev;
            exact Or.inr hj'_odd]
        · have hj_odd : Odd j.1 := ⟨q, hq⟩
          have hj'_ev : Even j'.1 := ⟨q + 1, by omega⟩
          split_ifs <;> [exact Or.inr hj'_ev; exact Or.inl hj_odd; exact Or.inr hj'_ev;
            exact Or.inl hj_odd]
      · change (if Even (len i) then if i = pe then Even j.1 else Odd j.1
            else if isS then Even j.1 else Odd j.1) ∨
          (if Even (len i) then if i = pe then Even j'.1 else Odd j'.1
            else if isS then Even j'.1 else Odd j'.1)
        rcases Nat.even_or_odd j'.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj'_ev : Even j'.1 := ⟨q, hq⟩
          have hj_odd : Odd j.1 := ⟨q, by omega⟩
          split_ifs <;> [exact Or.inr hj'_ev; exact Or.inl hj_odd; exact Or.inr hj'_ev;
            exact Or.inl hj_odd]
        · have hj'_odd : Odd j'.1 := ⟨q, hq⟩
          have hj_ev : Even j.1 := ⟨q + 1, by omega⟩
          split_ifs <;> [exact Or.inl hj_ev; exact Or.inr hj'_odd; exact Or.inl hj_ev;
            exact Or.inr hj'_odd]

private lemma mixedSingleOddConfig_card {k : ℕ} {len : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ len i) (isS : Bool) {pe : Fin k} (hpe : pe ∈ evenPathSet len) :
    (mixedSingleOddConfig len isS pe).ncard = 3 + melonInnerBase len := by
  rw [ncard_melonVert_eq]
  rw [terminalCard_of_mem_mem trivial trivial]
  have hpe_ev : Even (len pe) := mem_evenPathSet.mp hpe
  have hpath : ∀ i : Fin k, pathInnerCard len (mixedSingleOddConfig len isS pe) i =
      (len i - 1) / 2 + if i = pe then 1 else 0 := by
    intro i
    rcases Nat.even_or_odd (len i) with hev | hodd
    · by_cases hi : i = pe
      · subst hi
        have hext : IsExternalInner len (mixedSingleOddConfig len isS i) i :=
          ⟨hev, fun j ↦ by simp [mixedSingleOddConfig, hev]⟩
        rw [pathInnerCard_of_isExternalInner (hpos i) hext]; simp only [↓reduceIte]
        have := hpos i; obtain ⟨m, hm⟩ := hev; omega
      · have hint : IsInternalPath len (mixedSingleOddConfig len isS pe) i :=
          ⟨hev, trivial, trivial, fun j ↦ by simp [mixedSingleOddConfig, hev, hi]⟩
        rw [pathInnerCard_of_isInternalPath (hpos i) hint,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Nat.add_zero]
        have := hpos i; obtain ⟨m, hm⟩ := hev; omega
    · have hne : i ≠ pe := fun h ↦ by
        rw [h] at hodd; exact Nat.not_even_iff_odd.mpr hodd hpe_ev
      have hnot_ev : ¬ Even (len i) := Nat.not_even_iff_odd.mpr hodd
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.add_zero]
      cases isS
      · have ht : IsTPath len (mixedSingleOddConfig len false pe) i :=
          ⟨hodd, trivial, fun j ↦ by simp [mixedSingleOddConfig, hnot_ev]⟩
        exact pathInnerCard_of_isTPath ht
      · have hs : IsSPath len (mixedSingleOddConfig len true pe) i :=
          ⟨hodd, trivial, fun j ↦ by simp [mixedSingleOddConfig, hnot_ev]⟩
        exact pathInnerCard_of_isSPath hs
  simp_rw [hpath]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ pe (fun _ ↦ 1),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ pe) h)]
  rw [melonInnerBase_eq]
  omega

/-- Single-path upward shift on the unique odd path `po` (fixing all other vertices). -/
private def singleOddUpFun {k : ℕ} {len : Fin k → ℕ} (po : Fin k) :
    MelonVert len → MelonVert len
  | .source => .source
  | .sink => .sink
  | .inner i j =>
    if _ : i = po then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else .inner i j

private def singleOddUpInv {k : ℕ} {len : Fin k → ℕ} (po : Fin k) :
    MelonVert len → MelonVert len
  | .source => .source
  | .sink => .sink
  | .inner i j =>
    if _ : i = po then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else .inner i j

/-- Three-path downward shift (`po` toward `sink`, `pe` and `pe'` toward `source`) for
Theorem `lem:mixedmelonsingleo` when `len po ≥ 3`. -/
private def singleOddDownFun {k : ℕ} {len : Fin k → ℕ} {po pe pe' : Fin k}
    (hpo3 : 3 ≤ len po) (hpe'2 : 2 ≤ len pe') :
    MelonVert len → MelonVert len
  | .source => .inner po ⟨len po - 2, by omega⟩
  | .sink => .inner pe' ⟨0, by omega⟩
  | .inner i j =>
    if _ : i = po then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else if _ : i = pe then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else if _ : i = pe' then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else .inner i j

private def singleOddDownInv {k : ℕ} {len : Fin k → ℕ} {po pe pe' : Fin k}
    (hpo3 : 3 ≤ len po) (hpe2 : 2 ≤ len pe) :
    MelonVert len → MelonVert len
  | .sink => .inner po ⟨0, by omega⟩
  | .source => .inner pe ⟨len pe - 2, by omega⟩
  | .inner i j =>
    if _ : i = po then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else if _ : i = pe then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else if _ : i = pe' then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else .inner i j

/-- **Theorem `lem:mixedmelonsingleo`**: for any mixed `k`-melon graph (`k ≥ 3`) with `|P_o| = 1`,
`evc(G) = vc(G) + 1`, and `mixedSingleOddClass len` is a minimum eternal vertex cover class. -/
theorem mixedMelon_singleOdd_evc_eq_vc_add_one {k : ℕ} (hk : 3 ≤ k) {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len) (ho1 : (oddPathSet len).card = 1) :
    eternalVertexCoverNum (melonGraph len) = (melonGraph len).vertexCoverNum + 1 ∧
      IsMinEternalVertexCoverClass (melonGraph len) (mixedSingleOddClass len) := by
  have he2 : 2 ≤ (evenPathSet len).card := by
    have hsum := card_evenPathSet_add_oddPathSet len; omega
  have hvc_eq := (melonGraph_vc_of_two_le_even hk hsimple.1 he2).1
  have hlb := melonGraph_vc_add_one_le_evc_of_two_le_even hk hsimple he2
  obtain ⟨po, hpo_eq⟩ := Finset.card_eq_one.mp ho1
  have hpo_mem : po ∈ oddPathSet len := by rw [hpo_eq]; exact Finset.mem_singleton_self po
  have hpo_odd : Odd (len po) := mem_oddPathSet.mp hpo_mem
  have hpo_nev : ¬ Even (len po) := Nat.not_even_iff_odd.mpr hpo_odd
  have hodd_unique : ∀ i : Fin k, Odd (len i) → i = po := fun i hi ↦ by
    have hmem : i ∈ oddPathSet len := mem_oddPathSet.mpr hi
    rw [hpo_eq, Finset.mem_singleton] at hmem; exact hmem
  obtain ⟨pe₀, hpe₀⟩ := Finset.card_pos.mp (by omega : 0 < (evenPathSet len).card)
  -- First prove defense for `isS = true`; `isS = false` follows via `melonRevIso`.
  have defend_true : ∀ pe ∈ evenPathSet len, ∀ u v : MelonVert len,
      (melonGraph len).Adj u v →
      ∃ U' ∈ mixedSingleOddClass len,
        Defends (melonGraph len) (mixedSingleOddConfig len true pe) U' u v := by
    intro pe hpe u v hadj
    have hpe_ev : Even (len pe) := mem_evenPathSet.mp hpe
    have hpe_pos : 1 ≤ len pe := hsimple.1 pe
    have hpe2 : 2 ≤ len pe := by obtain ⟨m, hm⟩ := hpe_ev; omega
    -- Defense on any even path via `evenPair_defend_swap`.
    have defend_even : ∀ i ∈ evenPathSet len,
        (∃ j : Fin (len i - 1), u = .inner i j ∨ v = .inner i j) →
        ∃ U' ∈ mixedSingleOddClass len,
          Defends (melonGraph len) (mixedSingleOddConfig len true pe) U' u v := by
      intro i hi hon_i
      by_cases hipe : i = pe
      · subst hipe
        obtain ⟨i', hi', hne'⟩ := Finset.exists_mem_ne (by omega : 1 < (evenPathSet len).card) i
        have hi'_ev : Even (len i') := mem_evenPathSet.mp hi'
        refine ⟨mixedSingleOddConfig len true i', ⟨true, i', hi', rfl⟩, ?_⟩
        refine evenPair_defend_swap hne' (hsimple.1 i') (hsimple.1 i)
          ⟨hi'_ev, trivial, trivial, fun j ↦ by simp [mixedSingleOddConfig, hi'_ev, hne']⟩
          ⟨⟨hpe_ev, fun j ↦ by simp [mixedSingleOddConfig, hpe_ev]⟩, trivial, trivial⟩
          ⟨⟨hi'_ev, fun j ↦ by simp [mixedSingleOddConfig, hi'_ev]⟩, trivial, trivial⟩
          ⟨hpe_ev, trivial, trivial, fun j ↦ by simp [mixedSingleOddConfig, hpe_ev, hne'.symm]⟩
          (fun r hr1 hr2 j ↦ by simp [mixedSingleOddConfig, hr1, hr2]) hadj (Or.inr hon_i)
      · have hi_ev : Even (len i) := mem_evenPathSet.mp hi
        refine ⟨mixedSingleOddConfig len true i, ⟨true, i, hi, rfl⟩, ?_⟩
        refine evenPair_defend_swap hipe (hsimple.1 i) (hsimple.1 pe)
          ⟨hi_ev, trivial, trivial, fun j ↦ by simp [mixedSingleOddConfig, hi_ev, hipe]⟩
          ⟨⟨hpe_ev, fun j ↦ by simp [mixedSingleOddConfig, hpe_ev]⟩, trivial, trivial⟩
          ⟨⟨hi_ev, fun j ↦ by simp [mixedSingleOddConfig, hi_ev]⟩, trivial, trivial⟩
          ⟨hpe_ev, trivial, trivial, fun j ↦ by simp [mixedSingleOddConfig, hpe_ev, Ne.symm hipe]⟩
          (fun r hr1 hr2 j ↦ by simp [mixedSingleOddConfig, hr1, hr2]) hadj (Or.inl hon_i)
    -- Defense on an inner vertex of the unique odd path `po` (so `3 ≤ len po`).
    have defend_po : ∀ j : Fin (len po - 1), ∀ w : MelonVert len,
        (melonGraph len).Adj (.inner po j) w →
        ∃ U' ∈ mixedSingleOddClass len,
          Defends (melonGraph len) (mixedSingleOddConfig len true pe) U' (.inner po j) w := by
      intro j w h
      have hpo3 : 3 ≤ len po := by have := j.isLt; obtain ⟨m, hm⟩ := hpo_odd; omega
      obtain ⟨pe', hpe', hne_pe'⟩ := Finset.exists_mem_ne (by omega : 1 < (evenPathSet len).card) pe
      have hpe'_ev : Even (len pe') := mem_evenPathSet.mp hpe'
      have hpe'_pos : 1 ≤ len pe' := hsimple.1 pe'
      have hpe'2 : 2 ≤ len pe' := by obtain ⟨m, hm⟩ := hpe'_ev; omega
      have hpo_ne_pe : po ≠ pe := fun heq ↦ hpo_nev (heq ▸ hpe_ev)
      have hpo_ne_pe' : po ≠ pe' := fun heq ↦ hpo_nev (heq ▸ hpe'_ev)
      -- Upward bijection `eUp : config true pe ≃ config false pe`.
      have hUp_mem : ∀ x ∈ mixedSingleOddConfig len true pe,
          singleOddUpFun po x ∈ mixedSingleOddConfig len false pe := by
        intro x hx
        cases x with
        | source => trivial
        | sink => trivial
        | inner i j' =>
          dsimp [singleOddUpFun]
          by_cases hi : i = po
          · subst hi
            have hev_j : Even j'.1 := by simpa [mixedSingleOddConfig, hpo_nev] using hx
            obtain ⟨m, hm⟩ := hpo_odd; obtain ⟨q, hq⟩ := hev_j
            have hlt : j'.1 + 1 < len i - 1 := by omega
            simp only [↓reduceDIte, hlt]
            change (if Even (len i) then _ else if false then _ else Odd (j'.1 + 1))
            simp only [hpo_nev, ↓reduceIte, Bool.false_eq_true]
            exact ⟨q, by omega⟩
          · have hi_ev : Even (len i) := by
              rcases Nat.even_or_odd (len i) with hev | hodd
              · exact hev
              · exact absurd (hodd_unique i hodd) hi
            simp only [hi]
            simpa [mixedSingleOddConfig, hi_ev] using hx
      have hUpInv_mem : ∀ y ∈ mixedSingleOddConfig len false pe,
          singleOddUpInv po y ∈ mixedSingleOddConfig len true pe := by
        intro y hy
        cases y with
        | source => trivial
        | sink => trivial
        | inner i j' =>
          dsimp [singleOddUpInv]
          by_cases hi : i = po
          · subst hi
            have hodd_j : Odd j'.1 := by simpa [mixedSingleOddConfig, hpo_nev] using hy
            obtain ⟨q, hq⟩ := hodd_j
            have hne0 : j'.1 ≠ 0 := by omega
            simp only [hne0]
            change (if Even (len i) then _ else if true then Even (j'.1 - 1) else _)
            simp only [hpo_nev, ↓reduceIte]
            exact ⟨q, by omega⟩
          · have hi_ev : Even (len i) := by
              rcases Nat.even_or_odd (len i) with hev | hodd
              · exact hev
              · exact absurd (hodd_unique i hodd) hi
            simp only [hi]
            simpa [mixedSingleOddConfig, hi_ev] using hy
      let eUp : mixedSingleOddConfig len true pe ≃ mixedSingleOddConfig len false pe :=
        { toFun := fun x ↦ ⟨singleOddUpFun po x.1, hUp_mem x.1 x.2⟩
          invFun := fun y ↦ ⟨singleOddUpInv po y.1, hUpInv_mem y.1 y.2⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
            cases x with
            | source => rfl
            | sink => rfl
            | inner i j' =>
              by_cases hi : i = po
              · subst hi
                have hev_j : Even j'.1 := by simpa [mixedSingleOddConfig, hpo_nev] using hx
                obtain ⟨m, hm⟩ := hpo_odd; obtain ⟨q, hq⟩ := hev_j
                have hlt : j'.1 + 1 < len i - 1 := by omega
                simp only [singleOddUpFun, singleOddUpInv, ↓reduceDIte, hlt,
                  Nat.add_eq_zero_iff, one_ne_zero, and_false]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
              · simp [singleOddUpFun, singleOddUpInv, hi]
          right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
            cases y with
            | source => rfl
            | sink => rfl
            | inner i j' =>
              by_cases hi : i = po
              · subst hi
                have hodd_j : Odd j'.1 := by simpa [mixedSingleOddConfig, hpo_nev] using hy
                obtain ⟨m, hm⟩ := hpo_odd; obtain ⟨q, hq⟩ := hodd_j
                have hne0 : j'.1 ≠ 0 := by omega
                have hlt : j'.1 - 1 + 1 < len i - 1 := by omega
                simp only [singleOddUpFun, singleOddUpInv, ↓reduceDIte, hne0, hlt]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
              · simp [singleOddUpFun, singleOddUpInv, hi] }
      have heUp_val (x : mixedSingleOddConfig len true pe) :
          (eUp x).1 = singleOddUpFun po x.1 := rfl
      have hUp_move : ∀ x : mixedSingleOddConfig len true pe,
          (eUp x).1 = x.1 ∨ (melonGraph len).Adj x.1 (eUp x).1 := by
        rintro ⟨x, hx⟩
        rw [heUp_val]
        cases x with
        | source => exact Or.inl rfl
        | sink => exact Or.inl rfl
        | inner i j' =>
          dsimp only [singleOddUpFun]
          by_cases hi : i = po
          · subst hi
            have hev_j : Even j'.1 := by simpa [mixedSingleOddConfig, hpo_nev] using hx
            obtain ⟨m, hm⟩ := hpo_odd; obtain ⟨q, hq⟩ := hev_j
            have hlt : j'.1 + 1 < len i - 1 := by omega
            simp only [↓reduceDIte, hlt]
            exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl rfl⟩)
          · simp only [hi, ↓reduceDIte]; exact Or.inl trivial
      -- Downward 3-path bijection `eDown : config true pe ≃ config false pe'`.
      have hDown_mem : ∀ x ∈ mixedSingleOddConfig len true pe,
          singleOddDownFun (po := po) (pe := pe) (pe' := pe') hpo3 hpe'2 x ∈
            mixedSingleOddConfig len false pe' := by
        intro x hx
        cases x with
        | source =>
          change (if Even (len po) then _ else if false then _ else Odd (len po - 2))
          simp only [hpo_nev, ↓reduceIte, Bool.false_eq_true]
          obtain ⟨m, hm⟩ := hpo_odd; exact ⟨m - 1, by omega⟩
        | sink =>
          change (if Even (len pe') then if pe' = pe' then Even 0 else _ else _)
          simp [hpe'_ev]
        | inner i j' =>
          dsimp [singleOddDownFun]
          by_cases hi : i = po
          · subst hi
            have hev_j : Even j'.1 := by simpa [mixedSingleOddConfig, hpo_nev] using hx
            by_cases h0 : j'.1 = 0
            · simp only [h0]; trivial
            · simp only [h0]
              change (if Even (len i) then _ else if false then _ else Odd (j'.1 - 1))
              simp only [hpo_nev, ↓reduceIte, Bool.false_eq_true]
              obtain ⟨q, hq⟩ := hev_j; exact ⟨q - 1, by omega⟩
          · by_cases hipe : i = pe
            · subst hipe
              have hev_j : Even j'.1 := by simpa [mixedSingleOddConfig, hpe_ev] using hx
              simp only [hi]
              by_cases hlt : j'.1 + 1 < len i - 1
              · simp only [hlt, ↓reduceDIte]
                change (if Even (len i) then if i = pe' then _ else Odd (j'.1 + 1) else _)
                simp only [hpe_ev, hne_pe'.symm, ↓reduceIte]
                obtain ⟨q, hq⟩ := hev_j; exact ⟨q, by omega⟩
              · simp only [hlt, ↓reduceDIte]; trivial
            · by_cases hipe' : i = pe'
              · subst hipe'
                have hodd_j : Odd j'.1 := by
                  simpa [mixedSingleOddConfig, hpe'_ev, hne_pe'] using hx
                have ⟨m, hm⟩ := hpe'_ev; obtain ⟨q, hq⟩ := hodd_j
                have hlt : j'.1 + 1 < len i - 1 := by omega
                simp only [hi, hipe, ↓reduceDIte, hlt]
                change (if Even (len i) then if i = i then Even (j'.1 + 1) else _ else _)
                simp only [hpe'_ev, ↓reduceIte]
                exact ⟨q + 1, by omega⟩
              · have hi_ev : Even (len i) := by
                  rcases Nat.even_or_odd (len i) with hev | hodd
                  · exact hev
                  · exact absurd (hodd_unique i hodd) hi
                simp only [hi, hipe, hipe']
                simpa [mixedSingleOddConfig, hi_ev, hipe, hipe'] using hx
      have hDownInv_mem : ∀ y ∈ mixedSingleOddConfig len false pe',
          singleOddDownInv (po := po) (pe := pe) (pe' := pe') hpo3 hpe2 y ∈
            mixedSingleOddConfig len true pe := by
        intro y hy
        cases y with
        | sink =>
          change (if Even (len po) then _ else if true then Even 0 else _)
          simp [hpo_nev]
        | source =>
          change (if Even (len pe) then if pe = pe then Even (len pe - 2) else _ else _)
          simp only [hpe_ev, ↓reduceIte]
          obtain ⟨m, hm⟩ := hpe_ev; exact ⟨m - 1, by omega⟩
        | inner i j' =>
          dsimp [singleOddDownInv]
          by_cases hi : i = po
          · subst hi
            have hodd_j : Odd j'.1 := by simpa [mixedSingleOddConfig, hpo_nev] using hy
            by_cases hlt : j'.1 + 1 < len i - 1
            · simp only [hlt, ↓reduceDIte]
              change (if Even (len i) then _ else if true then Even (j'.1 + 1) else _)
              simp only [hpo_nev, ↓reduceIte]
              obtain ⟨q, hq⟩ := hodd_j; exact ⟨q + 1, by omega⟩
            · simp only [hlt, ↓reduceDIte]; trivial
          · by_cases hipe : i = pe
            · subst hipe
              have hodd_j : Odd j'.1 := by
                simpa [mixedSingleOddConfig, hpe_ev, hne_pe'.symm] using hy
              obtain ⟨q, hq⟩ := hodd_j
              have hne0 : j'.1 ≠ 0 := by omega
              simp only [hi, hne0]
              change (if Even (len i) then if i = i then Even (j'.1 - 1) else _ else _)
              simp only [hpe_ev, ↓reduceIte]
              exact ⟨q, by omega⟩
            · by_cases hipe' : i = pe'
              · subst hipe'
                have hev_j : Even j'.1 := by simpa [mixedSingleOddConfig, hpe'_ev] using hy
                simp only [hi, hipe]
                by_cases h0 : j'.1 = 0
                · simp only [h0]; trivial
                · simp only [h0]
                  change (if Even (len i) then if i = pe then _ else Odd (j'.1 - 1) else _)
                  simp only [hpe'_ev, hne_pe', ↓reduceIte]
                  obtain ⟨q, hq⟩ := hev_j; exact ⟨q - 1, by omega⟩
              · have hi_ev : Even (len i) := by
                  rcases Nat.even_or_odd (len i) with hev | hodd
                  · exact hev
                  · exact absurd (hodd_unique i hodd) hi
                simp only [hi, hipe, hipe']
                simpa [mixedSingleOddConfig, hi_ev, hipe, hipe'] using hy
      let eDown : mixedSingleOddConfig len true pe ≃ mixedSingleOddConfig len false pe' :=
        { toFun := fun x ↦
            ⟨singleOddDownFun (po := po) (pe := pe) (pe' := pe') hpo3 hpe'2 x.1, hDown_mem x.1 x.2⟩
          invFun := fun y ↦
            ⟨singleOddDownInv (po := po) (pe := pe) (pe' := pe') hpo3 hpe2 y.1,
              hDownInv_mem y.1 y.2⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
            cases x with
            | source =>
              have hnot : ¬ (len po - 2 + 1 < len po - 1) := by omega
              simp [singleOddDownFun, singleOddDownInv, hnot]
            | sink =>
              simp [singleOddDownFun, singleOddDownInv, hpo_ne_pe'.symm, hne_pe']
            | inner i j' =>
              by_cases hi : i = po
              · subst hi
                by_cases h0 : j'.1 = 0
                · simp only [singleOddDownFun, singleOddDownInv, ↓reduceDIte, h0]
                  exact congrArg (MelonVert.inner i) (Fin.ext h0.symm)
                · have hlt : j'.1 - 1 + 1 < len i - 1 := by omega
                  simp only [singleOddDownFun, singleOddDownInv, ↓reduceDIte, h0, hlt]
                  exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
              · by_cases hipe : i = pe
                · subst hipe
                  by_cases hlt : j'.1 + 1 < len i - 1
                  · simp only [singleOddDownFun, singleOddDownInv, hi, ↓reduceDIte, hlt,
                      Nat.add_eq_zero_iff, one_ne_zero, and_false]
                    exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
                  · simp only [singleOddDownFun, singleOddDownInv, hi, ↓reduceDIte, hlt]
                    exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
                · by_cases hipe' : i = pe'
                  · subst hipe'
                    have hodd_j : Odd j'.1 := by
                      simpa [mixedSingleOddConfig, hpe'_ev, hne_pe'] using hx
                    obtain ⟨m, hm⟩ := hpe'_ev; obtain ⟨q, hq⟩ := hodd_j
                    have hlt : j'.1 + 1 < len i - 1 := by omega
                    simp only [singleOddDownFun, singleOddDownInv, hi, hipe, ↓reduceDIte, hlt,
                      Nat.add_eq_zero_iff, one_ne_zero, and_false]
                    exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
                  · simp [singleOddDownFun, singleOddDownInv, hi, hipe, hipe']
          right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
            cases y with
            | sink =>
              simp [singleOddDownFun, singleOddDownInv]
            | source =>
              have hnot : ¬ (len pe - 2 + 1 < len pe - 1) := by omega
              simp [singleOddDownFun, singleOddDownInv, hpo_ne_pe.symm, hnot]
            | inner i j' =>
              by_cases hi : i = po
              · subst hi
                by_cases hlt : j'.1 + 1 < len i - 1
                · simp only [singleOddDownFun, singleOddDownInv, ↓reduceDIte, hlt,
                    Nat.add_eq_zero_iff, one_ne_zero, and_false]
                  exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
                · simp only [singleOddDownFun, singleOddDownInv, ↓reduceDIte, hlt]
                  exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
              · by_cases hipe : i = pe
                · subst hipe
                  have hodd_j : Odd j'.1 := by
                    simpa [mixedSingleOddConfig, hpe_ev, hne_pe'.symm] using hy
                  obtain ⟨q, hq⟩ := hodd_j
                  have hne0 : j'.1 ≠ 0 := by omega
                  have hlt : j'.1 - 1 + 1 < len i - 1 := by omega
                  simp only [singleOddDownFun, singleOddDownInv, hi, ↓reduceDIte, hne0, hlt]
                  exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
                · by_cases hipe' : i = pe'
                  · subst hipe'
                    by_cases h0 : j'.1 = 0
                    · simp only [singleOddDownFun, singleOddDownInv, hi, hipe, ↓reduceDIte, h0]
                      exact congrArg (MelonVert.inner i) (Fin.ext h0.symm)
                    · have hlt : j'.1 - 1 + 1 < len i - 1 := by omega
                      simp only [singleOddDownFun, singleOddDownInv, hi, hipe, ↓reduceDIte, h0, hlt]
                      exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
                  · simp [singleOddDownFun, singleOddDownInv, hi, hipe, hipe'] }
      have heDown_val (x : mixedSingleOddConfig len true pe) :
          (eDown x).1 = singleOddDownFun (po := po) (pe := pe) (pe' := pe') hpo3 hpe'2 x.1 := rfl
      have hDown_move : ∀ x : mixedSingleOddConfig len true pe,
          (eDown x).1 = x.1 ∨ (melonGraph len).Adj x.1 (eDown x).1 := by
        rintro ⟨x, hx⟩
        rw [heDown_val]
        cases x with
        | source =>
          exact Or.inr ((melonGraph_adj_source_inner len po _).mpr (by dsimp; omega))
        | sink =>
          exact Or.inr ((melonGraph_adj_sink_inner len pe' _).mpr rfl)
        | inner i j' =>
          dsimp only [singleOddDownFun]
          by_cases hi : i = po
          · subst hi
            by_cases h0 : j'.1 = 0
            · simp only [↓reduceDIte, h0]
              exact Or.inr ((melonGraph_adj_sink_inner len i j').mpr h0).symm
            · simp only [↓reduceDIte, h0]
              exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr
                ⟨rfl, Or.inr (by dsimp; omega)⟩)
          · by_cases hipe : i = pe
            · subst hipe
              simp only [hi, ↓reduceDIte]
              by_cases hlt : j'.1 + 1 < len i - 1
              · simp only [hlt, ↓reduceDIte]
                exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl rfl⟩)
              · simp only [hlt, ↓reduceDIte]
                exact Or.inr ((melonGraph_adj_source_inner len i j').mpr (by omega)).symm
            · by_cases hipe' : i = pe'
              · subst hipe'
                simp only [hi, hipe, ↓reduceDIte]
                by_cases hlt : j'.1 + 1 < len i - 1
                · simp only [hlt, ↓reduceDIte]
                  exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl rfl⟩)
                · simp only [hlt, ↓reduceDIte]
                  exact Or.inr ((melonGraph_adj_source_inner len i j').mpr (by omega)).symm
              · simp only [hi, hipe, hipe', ↓reduceDIte]; exact Or.inl trivial
      cases w with
      | sink =>
        have hj0 := (melonGraph_adj_sink_inner len po j).mp h.symm
        have hj_mem : MelonVert.inner po j ∈ mixedSingleOddConfig len true pe := by
          change (if Even (len po) then _ else if true then Even j.1 else _)
          simp [hpo_nev, hj0]
        refine ⟨mixedSingleOddConfig len false pe', ⟨false, pe', hpe', rfl⟩,
          defends_of_equiv h eDown hDown_move ⟨⟨.inner po j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩⟩
        rw [heDown_val]; simp [singleOddDownFun, hj0]
      | source =>
        have hjL := (melonGraph_adj_source_inner len po j).mp h.symm
        refine ⟨mixedSingleOddConfig len false pe', ⟨false, pe', hpe', rfl⟩,
          defends_of_equiv h eDown hDown_move ⟨⟨.source, trivial⟩, Or.inr ⟨rfl, ?_⟩⟩⟩
        rw [heDown_val]
        exact congrArg (MelonVert.inner po) (Fin.ext (by dsimp; omega))
      | inner i' j' =>
        obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len po i' j j').mp h
        · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hj_mem : MelonVert.inner po j ∈ mixedSingleOddConfig len true pe := by
              change (if Even (len po) then _ else if true then Even j.1 else _)
              simp only [hpo_nev, ↓reduceIte]; exact ⟨q, hq⟩
            have hlt : j.1 + 1 < len po - 1 := by omega
            refine ⟨mixedSingleOddConfig len false pe, ⟨false, pe, hpe, rfl⟩,
              defends_of_equiv h eUp hUp_move ⟨⟨.inner po j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩⟩
            rw [heUp_val]; simp only [singleOddUpFun, ↓reduceDIte, hlt]
            exact congrArg (MelonVert.inner po) (Fin.ext hstep)
          · have hj'_mem : MelonVert.inner po j' ∈ mixedSingleOddConfig len true pe := by
              change (if Even (len po) then _ else if true then Even j'.1 else _)
              simp only [hpo_nev, ↓reduceIte]; exact ⟨q + 1, by omega⟩
            have hne0 : j'.1 ≠ 0 := by omega
            refine ⟨mixedSingleOddConfig len false pe', ⟨false, pe', hpe', rfl⟩,
              defends_of_equiv h eDown hDown_move ⟨⟨.inner po j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩⟩
            rw [heDown_val]; simp only [singleOddDownFun, ↓reduceDIte, hne0]
            exact congrArg (MelonVert.inner po) (Fin.ext (by dsimp; omega))
        · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hj_mem : MelonVert.inner po j ∈ mixedSingleOddConfig len true pe := by
              change (if Even (len po) then _ else if true then Even j.1 else _)
              simp only [hpo_nev, ↓reduceIte]; exact ⟨q, hq⟩
            have hne0 : j.1 ≠ 0 := by omega
            refine ⟨mixedSingleOddConfig len false pe', ⟨false, pe', hpe', rfl⟩,
              defends_of_equiv h eDown hDown_move ⟨⟨.inner po j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩⟩
            rw [heDown_val]; simp only [singleOddDownFun, ↓reduceDIte, hne0]
            exact congrArg (MelonVert.inner po) (Fin.ext (by dsimp; omega))
          · have hj'_mem : MelonVert.inner po j' ∈ mixedSingleOddConfig len true pe := by
              change (if Even (len po) then _ else if true then Even j'.1 else _)
              simp only [hpo_nev, ↓reduceIte]; exact ⟨q, by omega⟩
            have hlt : j'.1 + 1 < len po - 1 := by omega
            refine ⟨mixedSingleOddConfig len false pe, ⟨false, pe, hpe, rfl⟩,
              defends_of_equiv h eUp hUp_move ⟨⟨.inner po j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩⟩
            rw [heUp_val]; simp only [singleOddUpFun, ↓reduceDIte, hlt]
            exact congrArg (MelonVert.inner po) (Fin.ext hstep)
    cases u with
    | inner i j =>
      rcases Nat.even_or_odd (len i) with hev | hodd
      · exact defend_even i (mem_evenPathSet.mpr hev) ⟨j, Or.inl rfl⟩
      · have hi : i = po := hodd_unique i hodd; subst hi
        exact defend_po j v hadj
    | sink =>
      cases v with
      | inner i j =>
        rcases Nat.even_or_odd (len i) with hev | hodd
        · exact defend_even i (mem_evenPathSet.mpr hev) ⟨j, Or.inr rfl⟩
        · have hi : i = po := hodd_unique i hodd; subst hi
          obtain ⟨U', hU', hdef⟩ := defend_po j .sink hadj.symm
          exact ⟨U', hU', hdef.symm⟩
      | sink => exact absurd hadj ((melonGraph len).loopless.irrefl _)
      | source =>
        exact ⟨mixedSingleOddConfig len true pe, ⟨true, pe, hpe, rfl⟩,
          defends_of_mem_both hadj trivial trivial⟩
    | source =>
      cases v with
      | inner i j =>
        rcases Nat.even_or_odd (len i) with hev | hodd
        · exact defend_even i (mem_evenPathSet.mpr hev) ⟨j, Or.inr rfl⟩
        · have hi : i = po := hodd_unique i hodd; subst hi
          obtain ⟨U', hU', hdef⟩ := defend_po j .source hadj.symm
          exact ⟨U', hU', hdef.symm⟩
      | source => exact absurd hadj ((melonGraph len).loopless.irrefl _)
      | sink =>
        exact ⟨mixedSingleOddConfig len true pe, ⟨true, pe, hpe, rfl⟩,
          defends_of_mem_both hadj trivial trivial⟩
  have hclass : IsEternalVertexCoverClass (melonGraph len) (mixedSingleOddClass len)
      ((3 + melonInnerBase len : ℕ) : ℕ∞) := by
    refine ⟨⟨mixedSingleOddConfig len true pe₀, true, pe₀, hpe₀, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨isS, pe, hpe, rfl⟩
      refine ⟨mixedSingleOddConfig_isVertexCover isS pe, ?_⟩
      rw [← (Set.toFinite _).cast_ncard_eq, mixedSingleOddConfig_card hsimple.1 isS hpe]
    · rintro _ ⟨isS, pe, hpe, rfl⟩ u v hadj
      cases isS
      · -- `isS = false`: transfer from `isS = true` via `melonRevIso`.
        have hadj' : (melonGraph len).Adj (melonRevIso len u) (melonRevIso len v) :=
          (melonRevIso len).map_rel_iff.mpr hadj
        obtain ⟨U', ⟨b', pe', hpe', rfl⟩, hdef⟩ := defend_true pe hpe _ _ hadj'
        have hmap := hdef.map_iso (melonRevIso len)
        rw [melonRevIso_image_mixedSingleOddConfig, melonRevIso_image_mixedSingleOddConfig,
          melonRevIso_involutive, melonRevIso_involutive] at hmap
        exact ⟨mixedSingleOddConfig len (!b') pe', ⟨!b', pe', hpe', rfl⟩, hmap⟩
      · exact defend_true pe hpe u v hadj
  have h3_eq : ((3 + melonInnerBase len : ℕ) : ℕ∞) = (melonGraph len).vertexCoverNum + 1 := by
    rw [hvc_eq]; norm_cast; omega
  have hub : eternalVertexCoverNum (melonGraph len) ≤ (melonGraph len).vertexCoverNum + 1 :=
    h3_eq ▸ hclass.eternalVertexCoverNum_le
  have hevc_eq : eternalVertexCoverNum (melonGraph len) = (melonGraph len).vertexCoverNum + 1 :=
    le_antisymm hub hlb
  refine ⟨hevc_eq, ?_⟩
  rwa [isMinEternalVertexCoverClass_iff, hevc_eq, ← h3_eq]

end MixedMelonSingleOdd

end

end Papers.arxiv_2504_04897
