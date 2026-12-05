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

section MixedMelonSingleEven

/-- The configuration `U_s` of Theorem `lem:mixedmelonsinglee`: `source ∈ U_s`, `sink ∉ U_s`,
the unique even path has external inner pattern, and every odd path is an `s`-path. -/
def mixedSingleEvenSConfig {k : ℕ} (len : Fin k → ℕ) : Set (MelonVert len) :=
  { v | match v with
        | .source => True
        | .sink => False
        | .inner _ j => Even j.1 }

/-- The configuration `U_t` of Theorem `lem:mixedmelonsinglee`: `sink ∈ U_t`, `source ∉ U_t`,
the unique even path has external inner pattern, and every odd path is a `t`-path. -/
def mixedSingleEvenTConfig {k : ℕ} (len : Fin k → ℕ) : Set (MelonVert len) :=
  { v | match v with
        | .source => False
        | .sink => True
        | .inner i j => if Even (len i) then Even j.1 else Odd j.1 }

/-- The configuration `U_{S_o}` of Theorem `lem:mixedmelonsinglee`: `source, sink ∈ U_{S_o}`,
the unique even path is internal, every odd path in `So` is an `s`-path, and every odd path
outside `So` is a `t`-path. -/
def mixedSingleEvenMidConfig {k : ℕ} (len : Fin k → ℕ) (So : Finset (Fin k)) :
    Set (MelonVert len) :=
  { v | match v with
        | .source => True
        | .sink => True
        | .inner i j =>
          if Even (len i) then Odd j.1
          else if i ∈ So then Even j.1 else Odd j.1 }

/-- The eternal vertex cover class `𝒰 = {U_s, U_t} ∪ { U_{S_o} | ∅ ≠ S_o ⊂ P_o }` of
Theorem `lem:mixedmelonsinglee`. -/
def mixedSingleEvenClass {k : ℕ} (len : Fin k → ℕ) : Set (Set (MelonVert len)) :=
  { U | U = mixedSingleEvenSConfig len ∨ U = mixedSingleEvenTConfig len ∨
    ∃ So : Finset (Fin k), So ⊆ oddPathSet len ∧ So.Nonempty ∧ So ≠ oddPathSet len ∧
      U = mixedSingleEvenMidConfig len So }

private lemma melonRevIso_image_SConfig {k : ℕ} (len : Fin k → ℕ) :
    melonRevIso len '' mixedSingleEvenSConfig len = mixedSingleEvenTConfig len := by
  ext v
  rw [Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    cases w with
    | source => rw [melonRevIso_source]; trivial
    | sink => rw [melonRevIso_sink]; exact hw
    | inner i j =>
      rw [melonRevIso_inner]
      change (if Even (len i) then Even (len i - 2 - j.1) else Odd (len i - 2 - j.1))
      change Even j.1 at hw
      by_cases hev : Even (len i)
      · simp only [hev, ↓reduceIte]
        exact (even_rev_index_of_even hev j.isLt).mpr hw
      · simp only [hev, ↓reduceIte]
        exact (odd_rev_index_of_odd (Nat.not_even_iff_odd.mp hev) j.isLt).mpr hw
  · intro hv
    refine ⟨melonRevIso len v, ?_, melonRevIso_involutive len v⟩
    cases v with
    | source => rw [melonRevIso_source]; exact hv
    | sink => rw [melonRevIso_sink]; trivial
    | inner i j =>
      rw [melonRevIso_inner]
      change Even (len i - 2 - j.1)
      change (if Even (len i) then Even j.1 else Odd j.1) at hv
      by_cases hev : Even (len i)
      · simp only [hev, ↓reduceIte] at hv
        exact (even_rev_index_of_even hev j.isLt).mpr hv
      · simp only [hev, ↓reduceIte] at hv
        exact (even_rev_index_of_odd (Nat.not_even_iff_odd.mp hev) j.isLt).mpr hv

private lemma melonRevIso_image_TConfig {k : ℕ} (len : Fin k → ℕ) :
    melonRevIso len '' mixedSingleEvenTConfig len = mixedSingleEvenSConfig len := by
  rw [← melonRevIso_image_SConfig len, ← Set.image_comp]
  have hcomp : (melonRevIso len ∘ melonRevIso len) = id := funext (melonRevIso_involutive len)
  rw [hcomp, Set.image_id]

private lemma melonRevIso_image_MidConfig {k : ℕ} (len : Fin k → ℕ) (So : Finset (Fin k)) :
    melonRevIso len '' mixedSingleEvenMidConfig len So =
      mixedSingleEvenMidConfig len (oddPathSet len \ So) := by
  ext v
  rw [Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    cases w with
    | source => rw [melonRevIso_source]; trivial
    | sink => rw [melonRevIso_sink]; trivial
    | inner i j =>
      rw [melonRevIso_inner]
      change (if Even (len i) then Odd (len i - 2 - j.1)
        else if i ∈ oddPathSet len \ So then Even (len i - 2 - j.1) else Odd (len i - 2 - j.1))
      change (if Even (len i) then Odd j.1 else if i ∈ So then Even j.1 else Odd j.1) at hw
      by_cases hev : Even (len i)
      · simp only [hev, ↓reduceIte] at hw ⊢
        exact (odd_rev_index_of_even hev j.isLt).mpr hw
      · have hodd : Odd (len i) := Nat.not_even_iff_odd.mp hev
        have hi_odd : i ∈ oddPathSet len := mem_oddPathSet.mpr hodd
        simp only [hev, ↓reduceIte, Finset.mem_sdiff, hi_odd, true_and] at hw ⊢
        by_cases hiSo : i ∈ So
        · simp only [hiSo, ↓reduceIte, not_true_eq_false] at hw ⊢
          exact (odd_rev_index_of_odd hodd j.isLt).mpr hw
        · simp only [hiSo, ↓reduceIte, not_false_eq_true] at hw ⊢
          exact (even_rev_index_of_odd hodd j.isLt).mpr hw
  · intro hv
    refine ⟨melonRevIso len v, ?_, melonRevIso_involutive len v⟩
    cases v with
    | source => rw [melonRevIso_source]; trivial
    | sink => rw [melonRevIso_sink]; trivial
    | inner i j =>
      rw [melonRevIso_inner]
      change (if Even (len i) then Odd (len i - 2 - j.1)
        else if i ∈ So then Even (len i - 2 - j.1) else Odd (len i - 2 - j.1))
      change (if Even (len i) then Odd j.1
        else if i ∈ oddPathSet len \ So then Even j.1 else Odd j.1) at hv
      by_cases hev : Even (len i)
      · simp only [hev, ↓reduceIte] at hv ⊢
        exact (odd_rev_index_of_even hev j.isLt).mpr hv
      · have hodd : Odd (len i) := Nat.not_even_iff_odd.mp hev
        have hi_odd : i ∈ oddPathSet len := mem_oddPathSet.mpr hodd
        simp only [hev, ↓reduceIte, Finset.mem_sdiff, hi_odd, true_and] at hv ⊢
        by_cases hiSo : i ∈ So
        · simp only [hiSo, ↓reduceIte, not_true_eq_false] at hv ⊢
          exact (even_rev_index_of_odd hodd j.isLt).mpr hv
        · simp only [hiSo, ↓reduceIte, not_false_eq_true] at hv ⊢
          exact (odd_rev_index_of_odd hodd j.isLt).mpr hv

private lemma mixedSingleEvenSConfig_isVertexCover {k : ℕ} {len : Fin k → ℕ} :
    (melonGraph len).IsVertexCover (mixedSingleEvenSConfig len) := by
  intro u v hadj
  cases u with
  | source => exact Or.inl trivial
  | sink =>
    cases v with
    | sink => exact absurd hadj ((melonGraph len).loopless.irrefl _)
    | source => exact Or.inr trivial
    | inner i j =>
      have hj0 := (melonGraph_adj_sink_inner len i j).mp hadj
      right; change Even j.1; rw [hj0]; exact ⟨0, rfl⟩
  | inner i j =>
    cases v with
    | source => exact Or.inr trivial
    | sink =>
      have hj0 := (melonGraph_adj_sink_inner len i j).mp hadj.symm
      left; change Even j.1; rw [hj0]; exact ⟨0, rfl⟩
    | inner i' j' =>
      obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len i i' j j').mp hadj
      · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; exact ⟨q, hq⟩
        · right; exact ⟨q + 1, by omega⟩
      · rcases Nat.even_or_odd j'.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · right; exact ⟨q, hq⟩
        · left; exact ⟨q + 1, by omega⟩

private lemma mixedSingleEvenMidConfig_isVertexCover {k : ℕ} {len : Fin k → ℕ}
    (So : Finset (Fin k)) :
    (melonGraph len).IsVertexCover (mixedSingleEvenMidConfig len So) := by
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
      · change (if Even (len i) then Odd j.1 else if i ∈ So then Even j.1 else Odd j.1) ∨
          (if Even (len i) then Odd j'.1 else if i ∈ So then Even j'.1 else Odd j'.1)
        rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj_ev : Even j.1 := ⟨q, hq⟩
          have hj'_odd : Odd j'.1 := ⟨q, by omega⟩
          split_ifs <;> [exact Or.inr hj'_odd; exact Or.inl hj_ev; exact Or.inr hj'_odd]
        · have hj_odd : Odd j.1 := ⟨q, hq⟩
          have hj'_ev : Even j'.1 := ⟨q + 1, by omega⟩
          split_ifs <;> [exact Or.inl hj_odd; exact Or.inr hj'_ev; exact Or.inl hj_odd]
      · change (if Even (len i) then Odd j.1 else if i ∈ So then Even j.1 else Odd j.1) ∨
          (if Even (len i) then Odd j'.1 else if i ∈ So then Even j'.1 else Odd j'.1)
        rcases Nat.even_or_odd j'.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hj'_ev : Even j'.1 := ⟨q, hq⟩
          have hj_odd : Odd j.1 := ⟨q, by omega⟩
          split_ifs <;> [exact Or.inl hj_odd; exact Or.inr hj'_ev; exact Or.inl hj_odd]
        · have hj'_odd : Odd j'.1 := ⟨q, hq⟩
          have hj_ev : Even j.1 := ⟨q + 1, by omega⟩
          split_ifs <;> [exact Or.inr hj'_odd; exact Or.inl hj_ev; exact Or.inr hj'_odd]

/-- Shift A from `U_s` to `U_{P_o \ {po}}`: shifts `pe` toward `source` and `po` toward `sink`. -/
private def sToMidAFun {k : ℕ} {len : Fin k → ℕ} {pe po : Fin k} (hpo_odd : Odd (len po)) :
    MelonVert len → MelonVert len
  | .source =>
    if h1 : len po = 1 then .sink
    else .inner po ⟨len po - 2, by obtain ⟨m, hm⟩ := hpo_odd; omega⟩
  | .sink => .sink
  | .inner i j =>
    if _ : i = pe then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else if _ : i = po then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else .inner i j

private def sToMidAInv {k : ℕ} {len : Fin k → ℕ} {pe po : Fin k}
    (hpe2 : 2 ≤ len pe) (hpo_odd : Odd (len po)) :
    MelonVert len → MelonVert len
  | .source => .inner pe ⟨len pe - 2, by omega⟩
  | .sink =>
    if h1 : len po = 1 then .source
    else .inner po ⟨0, by obtain ⟨m, hm⟩ := hpo_odd; omega⟩
  | .inner i j =>
    if _ : i = pe then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else if _ : i = po then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else .inner i j

/-- Shift B from `U_s` to `U_{P_o \ {po}}`: shifts `pe` toward `sink` and `po` toward `source`. -/
private def sToMidBFun {k : ℕ} {len : Fin k → ℕ} (pe po : Fin k) :
    MelonVert len → MelonVert len
  | .source => .source
  | .sink => .sink
  | .inner i j =>
    if _ : i = pe then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else if _ : i = po then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else .inner i j

private def sToMidBInv {k : ℕ} {len : Fin k → ℕ} {pe po : Fin k} (hpe2 : 2 ≤ len pe) :
    MelonVert len → MelonVert len
  | .source => .source
  | .sink => .inner pe ⟨0, by omega⟩
  | .inner i j =>
    if _ : i = pe then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else if _ : i = po then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else .inner i j

/-- Shift C from `U_{S_o}` to `U_s`: moves `sink` into `pe`, shifts `pe` toward `source`, and
shifts every `t`-path (`i ∉ So`) toward `sink` (`Odd j → Even j`), fixing `source` and `So`. -/
private def midToSFun {k : ℕ} {len : Fin k → ℕ} {pe : Fin k} (hpe2 : 2 ≤ len pe)
    (So : Finset (Fin k)) : MelonVert len → MelonVert len
  | .source => .source
  | .sink => .inner pe ⟨0, by omega⟩
  | .inner i j =>
    if _ : i = pe then
      if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source
    else if i ∈ So then .inner i j
    else if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩

private def midToSInv {k : ℕ} {len : Fin k → ℕ} (pe : Fin k) (So : Finset (Fin k)) :
    MelonVert len → MelonVert len
  | .source => .source
  | .sink => .sink
  | .inner i j =>
    if _ : i = pe then
      if _ : j.1 = 0 then .sink else .inner i ⟨j.1 - 1, by omega⟩
    else if i ∈ So then .inner i j
    else if hj : j.1 + 1 < len i - 1 then .inner i ⟨j.1 + 1, hj⟩ else .source

private lemma mixedSingleEven_defend_from_S {k : ℕ} {len : Fin k → ℕ}
    (ho2 : 2 ≤ (oddPathSet len).card) {pe : Fin k}
    (hpe_ev : Even (len pe)) (hpe2 : 2 ≤ len pe)
    (heven_unique : ∀ i : Fin k, Even (len i) → i = pe) :
    ∀ u v : MelonVert len, (melonGraph len).Adj u v →
      ∃ U' ∈ mixedSingleEvenClass len,
        Defends (melonGraph len) (mixedSingleEvenSConfig len) U' u v := by
  -- Helper: for `po ∈ oddPathSet len`, `U_s → U_{P_o \ {po}}` defends any edge on `pe` or `po`.
  have defend_S_pair : ∀ po ∈ oddPathSet len, ∀ u v : MelonVert len,
      (melonGraph len).Adj u v →
      ((∃ j : Fin (len pe - 1), u = .inner pe j ∨ v = .inner pe j) ∨
       (∃ j : Fin (len po - 1), u = .inner po j ∨ v = .inner po j) ∨
       ((u = .sink ∧ v = .source ∨ u = .source ∧ v = .sink) ∧ len po = 1)) →
      ∃ U' ∈ mixedSingleEvenClass len,
        Defends (melonGraph len) (mixedSingleEvenSConfig len) U' u v := by
    intro po hpo u v hadj hon
    have hpo_odd : Odd (len po) := mem_oddPathSet.mp hpo
    have hpo_nev : ¬ Even (len po) := Nat.not_even_iff_odd.mpr hpo_odd
    have hpe_ne_po : pe ≠ po := fun h ↦ hpo_nev (h ▸ hpe_ev)
    let So' := (oddPathSet len).erase po
    have hSo'_sub : So' ⊆ oddPathSet len := Finset.erase_subset po _
    have hSo'_nonempty : So'.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hc := congrArg Finset.card hemp
      rw [Finset.card_erase_of_mem hpo, Finset.card_empty] at hc
      omega
    have hSo'_ne : So' ≠ oddPathSet len := fun h ↦
      (Finset.mem_erase.mp (h.symm ▸ hpo)).1 rfl
    have hpo_not_So' : po ∉ So' := Finset.notMem_erase po _
    have hU'_mem : mixedSingleEvenMidConfig len So' ∈ mixedSingleEvenClass len :=
      Or.inr (Or.inr ⟨So', hSo'_sub, hSo'_nonempty, hSo'_ne, rfl⟩)
    -- Bijection A: `eA : U_s ≃ U_{So'}`.
    have hA_mem : ∀ x ∈ mixedSingleEvenSConfig len,
        sToMidAFun (pe := pe) (po := po) hpo_odd x ∈ mixedSingleEvenMidConfig len So' := by
      intro x hx
      cases x with
      | sink => exact hx.elim
      | source =>
        dsimp [sToMidAFun]
        split_ifs with h1
        · trivial
        · change (if Even (len po) then _ else if po ∈ So' then _ else Odd (len po - 2))
          simp only [hpo_nev, hpo_not_So', ↓reduceIte]
          obtain ⟨m, hm⟩ := hpo_odd; exact ⟨m - 1, by omega⟩
      | inner i j =>
        change Even j.1 at hx
        dsimp [sToMidAFun]
        by_cases hipe : i = pe
        · subst hipe
          by_cases hlt : j.1 + 1 < len i - 1
          · simp only [hlt, ↓reduceDIte]
            change (if Even (len i) then Odd (j.1 + 1) else _)
            simp only [hpe_ev, ↓reduceIte]
            obtain ⟨q, hq⟩ := hx; exact ⟨q, by omega⟩
          · simp only [hlt, ↓reduceDIte]; trivial
        · by_cases hipo : i = po
          · subst hipo
            simp only [hipe]
            by_cases h0 : j.1 = 0
            · simp only [h0]; trivial
            · simp only [h0]
              change (if Even (len i) then _ else if i ∈ So' then _ else Odd (j.1 - 1))
              simp only [hpo_nev, hpo_not_So', ↓reduceIte]
              obtain ⟨q, hq⟩ := hx; exact ⟨q - 1, by omega⟩
          · have hi_odd : Odd (len i) := by
              rcases Nat.even_or_odd (len i) with hev | hodd
              · exact absurd (heven_unique i hev) hipe
              · exact hodd
            have hi_So' : i ∈ So' := Finset.mem_erase.mpr ⟨hipo, mem_oddPathSet.mpr hi_odd⟩
            simp only [hipe, hipo]
            change (if Even (len i) then _ else if i ∈ So' then Even j.1 else _)
            simp only [Nat.not_even_iff_odd.mpr hi_odd, hi_So', ↓reduceIte]
            exact hx
    have hAInv_mem : ∀ y ∈ mixedSingleEvenMidConfig len So',
        sToMidAInv (pe := pe) (po := po) hpe2 hpo_odd y ∈ mixedSingleEvenSConfig len := by
      intro y hy
      cases y with
      | source =>
        change Even (len pe - 2)
        obtain ⟨m, hm⟩ := hpe_ev; exact ⟨m - 1, by omega⟩
      | sink =>
        dsimp [sToMidAInv]
        split_ifs with h1
        · trivial
        · change Even 0; exact ⟨0, rfl⟩
      | inner i j =>
        dsimp [sToMidAInv]
        by_cases hipe : i = pe
        · subst hipe
          have hodd_j : Odd j.1 := by simpa [mixedSingleEvenMidConfig, hpe_ev] using hy
          obtain ⟨q, hq⟩ := hodd_j
          have hne0 : j.1 ≠ 0 := by omega
          simp only [hne0]
          change Even (j.1 - 1); exact ⟨q, by omega⟩
        · by_cases hipo : i = po
          · subst hipo
            have hodd_j : Odd j.1 := by
              simpa [mixedSingleEvenMidConfig, hpo_nev, hpo_not_So'] using hy
            simp only [hipe]
            by_cases hlt : j.1 + 1 < len i - 1
            · simp only [hlt, ↓reduceDIte]
              change Even (j.1 + 1)
              obtain ⟨q, hq⟩ := hodd_j; exact ⟨q + 1, by omega⟩
            · simp only [hlt, ↓reduceDIte]; trivial
          · have hi_odd : Odd (len i) := by
              rcases Nat.even_or_odd (len i) with hev | hodd
              · exact absurd (heven_unique i hev) hipe
              · exact hodd
            have hi_So' : i ∈ So' := Finset.mem_erase.mpr ⟨hipo, mem_oddPathSet.mpr hi_odd⟩
            simp only [hipe, hipo]
            simpa [mixedSingleEvenSConfig, mixedSingleEvenMidConfig,
              Nat.not_even_iff_odd.mpr hi_odd, hi_So'] using hy
    let eA : mixedSingleEvenSConfig len ≃ mixedSingleEvenMidConfig len So' :=
      { toFun := fun x ↦ ⟨sToMidAFun (pe := pe) (po := po) hpo_odd x.1, hA_mem x.1 x.2⟩
        invFun := fun y ↦ ⟨sToMidAInv (pe := pe) (po := po) hpe2 hpo_odd y.1, hAInv_mem y.1 y.2⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          cases x with
          | sink => exact hx.elim
          | source =>
            dsimp [sToMidAFun]
            split_ifs with h1
            · simp [sToMidAInv, h1]
            · have hnot : ¬ (len po - 2 + 1 < len po - 1) := by omega
              simp [sToMidAInv, hpe_ne_po.symm, hnot]
          | inner i j =>
            by_cases hipe : i = pe
            · subst hipe
              by_cases hlt : j.1 + 1 < len i - 1
              · simp only [sToMidAFun, sToMidAInv, ↓reduceDIte, hlt, Nat.add_eq_zero_iff,
                  one_ne_zero, and_false]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
              · simp only [sToMidAFun, sToMidAInv, ↓reduceDIte, hlt]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
            · by_cases hipo : i = po
              · subst hipo
                have hne1 : len i ≠ 1 := by have := j.isLt; omega
                by_cases h0 : j.1 = 0
                · simp only [sToMidAFun, sToMidAInv, hipe, ↓reduceDIte, h0, hne1]
                  exact congrArg (MelonVert.inner i) (Fin.ext h0.symm)
                · have hlt : j.1 - 1 + 1 < len i - 1 := by omega
                  simp only [sToMidAFun, sToMidAInv, hipe, ↓reduceDIte, h0, hlt]
                  exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
              · simp [sToMidAFun, sToMidAInv, hipe, hipo]
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
          cases y with
          | source =>
            have hnot : ¬ (len pe - 2 + 1 < len pe - 1) := by omega
            simp [sToMidAFun, sToMidAInv, hnot]
          | sink =>
            dsimp [sToMidAInv]
            split_ifs with h1
            · simp [sToMidAFun, h1]
            · simp [sToMidAFun, hpe_ne_po.symm]
          | inner i j =>
            by_cases hipe : i = pe
            · subst hipe
              have hodd_j : Odd j.1 := by simpa [mixedSingleEvenMidConfig, hpe_ev] using hy
              obtain ⟨q, hq⟩ := hodd_j
              have hne0 : j.1 ≠ 0 := by omega
              have hlt : j.1 - 1 + 1 < len i - 1 := by omega
              simp only [sToMidAFun, sToMidAInv, ↓reduceDIte, hne0, hlt]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
            · by_cases hipo : i = po
              · subst hipo
                have hne1 : len i ≠ 1 := by have := j.isLt; omega
                by_cases hlt : j.1 + 1 < len i - 1
                · simp only [sToMidAFun, sToMidAInv, hipe, ↓reduceDIte, hlt, Nat.add_eq_zero_iff,
                    one_ne_zero, and_false]
                  exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
                · simp only [sToMidAFun, sToMidAInv, hipe, ↓reduceDIte, hlt, hne1]
                  exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
              · simp [sToMidAFun, sToMidAInv, hipe, hipo] }
    have heA_val (x : mixedSingleEvenSConfig len) :
        (eA x).1 = sToMidAFun (pe := pe) (po := po) hpo_odd x.1 := rfl
    have hA_move : ∀ x : mixedSingleEvenSConfig len,
        (eA x).1 = x.1 ∨ (melonGraph len).Adj x.1 (eA x).1 := by
      rintro ⟨x, hx⟩
      rw [heA_val]
      cases x with
      | sink => exact hx.elim
      | source =>
        dsimp only [sToMidAFun]
        split_ifs with h1
        · exact Or.inr ((melonGraph_adj_sink_source len).mpr ⟨po, h1⟩).symm
        · have ⟨m, hm⟩ := hpo_odd
          exact Or.inr ((melonGraph_adj_source_inner len po _).mpr (by dsimp; omega))
      | inner i j =>
        dsimp only [sToMidAFun]
        by_cases hipe : i = pe
        · subst hipe
          by_cases hlt : j.1 + 1 < len i - 1
          · simp only [↓reduceDIte, hlt]
            exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl rfl⟩)
          · simp only [↓reduceDIte, hlt]
            exact Or.inr ((melonGraph_adj_source_inner len i j).mpr (by omega)).symm
        · by_cases hipo : i = po
          · subst hipo
            simp only [hipe, ↓reduceDIte]
            by_cases h0 : j.1 = 0
            · simp only [h0, ↓reduceDIte]
              exact Or.inr ((melonGraph_adj_sink_inner len i j).mpr h0).symm
            · simp only [h0, ↓reduceDIte]
              exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr
                ⟨rfl, Or.inr (by dsimp; omega)⟩)
          · simp only [hipe, hipo, ↓reduceDIte]; exact Or.inl trivial
    -- Bijection B: `eB : U_s ≃ U_{So'}`.
    have hB_mem : ∀ x ∈ mixedSingleEvenSConfig len,
        sToMidBFun pe po x ∈ mixedSingleEvenMidConfig len So' := by
      intro x hx
      cases x with
      | sink => exact hx.elim
      | source => trivial
      | inner i j =>
        change Even j.1 at hx
        dsimp [sToMidBFun]
        by_cases hipe : i = pe
        · subst hipe
          by_cases h0 : j.1 = 0
          · simp only [h0]; trivial
          · simp only [h0]
            change (if Even (len i) then Odd (j.1 - 1) else _)
            simp only [hpe_ev, ↓reduceIte]
            obtain ⟨q, hq⟩ := hx; exact ⟨q - 1, by omega⟩
        · by_cases hipo : i = po
          · subst hipo
            obtain ⟨m, hm⟩ := hpo_odd; obtain ⟨q, hq⟩ := hx
            have hlt : j.1 + 1 < len i - 1 := by omega
            simp only [hipe, ↓reduceDIte, hlt]
            change (if Even (len i) then _ else if i ∈ So' then _ else Odd (j.1 + 1))
            simp only [hpo_nev, hpo_not_So', ↓reduceIte]
            exact ⟨q, by omega⟩
          · have hi_odd : Odd (len i) := by
              rcases Nat.even_or_odd (len i) with hev | hodd
              · exact absurd (heven_unique i hev) hipe
              · exact hodd
            have hi_So' : i ∈ So' := Finset.mem_erase.mpr ⟨hipo, mem_oddPathSet.mpr hi_odd⟩
            simp only [hipe, hipo]
            change (if Even (len i) then _ else if i ∈ So' then Even j.1 else _)
            simp only [Nat.not_even_iff_odd.mpr hi_odd, hi_So', ↓reduceIte]
            exact hx
    have hBInv_mem : ∀ y ∈ mixedSingleEvenMidConfig len So',
        sToMidBInv (pe := pe) (po := po) hpe2 y ∈ mixedSingleEvenSConfig len := by
      intro y hy
      cases y with
      | source => trivial
      | sink => change Even 0; exact ⟨0, rfl⟩
      | inner i j =>
        dsimp [sToMidBInv]
        by_cases hipe : i = pe
        · subst hipe
          have hodd_j : Odd j.1 := by simpa [mixedSingleEvenMidConfig, hpe_ev] using hy
          obtain ⟨m, hm⟩ := hpe_ev; obtain ⟨q, hq⟩ := hodd_j
          have hlt : j.1 + 1 < len i - 1 := by omega
          simp only [↓reduceDIte, hlt]
          change Even (j.1 + 1); exact ⟨q + 1, by omega⟩
        · by_cases hipo : i = po
          · subst hipo
            have hodd_j : Odd j.1 := by
              simpa [mixedSingleEvenMidConfig, hpo_nev, hpo_not_So'] using hy
            obtain ⟨q, hq⟩ := hodd_j
            have hne0 : j.1 ≠ 0 := by omega
            simp only [hipe, hne0]
            change Even (j.1 - 1); exact ⟨q, by omega⟩
          · have hi_odd : Odd (len i) := by
              rcases Nat.even_or_odd (len i) with hev | hodd
              · exact absurd (heven_unique i hev) hipe
              · exact hodd
            have hi_So' : i ∈ So' := Finset.mem_erase.mpr ⟨hipo, mem_oddPathSet.mpr hi_odd⟩
            simp only [hipe, hipo]
            simpa [mixedSingleEvenSConfig, mixedSingleEvenMidConfig,
              Nat.not_even_iff_odd.mpr hi_odd, hi_So'] using hy
    let eB : mixedSingleEvenSConfig len ≃ mixedSingleEvenMidConfig len So' :=
      { toFun := fun x ↦ ⟨sToMidBFun pe po x.1, hB_mem x.1 x.2⟩
        invFun := fun y ↦ ⟨sToMidBInv (pe := pe) (po := po) hpe2 y.1, hBInv_mem y.1 y.2⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          cases x with
          | sink => exact hx.elim
          | source => rfl
          | inner i j =>
            by_cases hipe : i = pe
            · subst hipe
              by_cases h0 : j.1 = 0
              · simp only [sToMidBFun, sToMidBInv, ↓reduceDIte, h0]
                exact congrArg (MelonVert.inner i) (Fin.ext h0.symm)
              · have hlt : j.1 - 1 + 1 < len i - 1 := by omega
                simp only [sToMidBFun, sToMidBInv, ↓reduceDIte, h0, hlt]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
            · by_cases hipo : i = po
              · subst hipo
                change Even j.1 at hx
                obtain ⟨m, hm⟩ := hpo_odd; obtain ⟨q, hq⟩ := hx
                have hlt : j.1 + 1 < len i - 1 := by omega
                simp only [sToMidBFun, sToMidBInv, hipe, ↓reduceDIte, hlt, Nat.add_eq_zero_iff,
                  one_ne_zero, and_false]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
              · simp [sToMidBFun, sToMidBInv, hipe, hipo]
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
          cases y with
          | source => rfl
          | sink => simp [sToMidBFun, sToMidBInv]
          | inner i j =>
            by_cases hipe : i = pe
            · subst hipe
              have hodd_j : Odd j.1 := by simpa [mixedSingleEvenMidConfig, hpe_ev] using hy
              obtain ⟨m, hm⟩ := hpe_ev; obtain ⟨q, hq⟩ := hodd_j
              have hlt : j.1 + 1 < len i - 1 := by omega
              simp only [sToMidBFun, sToMidBInv, ↓reduceDIte, hlt, Nat.add_eq_zero_iff,
                one_ne_zero, and_false]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
            · by_cases hipo : i = po
              · subst hipo
                have hodd_j : Odd j.1 := by
                  simpa [mixedSingleEvenMidConfig, hpo_nev, hpo_not_So'] using hy
                obtain ⟨m, hm⟩ := hpo_odd; obtain ⟨q, hq⟩ := hodd_j
                have hne0 : j.1 ≠ 0 := by omega
                have hlt : j.1 - 1 + 1 < len i - 1 := by omega
                simp only [sToMidBFun, sToMidBInv, hipe, ↓reduceDIte, hne0, hlt]
                exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
              · simp [sToMidBFun, sToMidBInv, hipe, hipo] }
    have heB_val (x : mixedSingleEvenSConfig len) : (eB x).1 = sToMidBFun pe po x.1 := rfl
    have hB_move : ∀ x : mixedSingleEvenSConfig len,
        (eB x).1 = x.1 ∨ (melonGraph len).Adj x.1 (eB x).1 := by
      rintro ⟨x, hx⟩
      rw [heB_val]
      cases x with
      | sink => exact hx.elim
      | source => exact Or.inl rfl
      | inner i j =>
        dsimp only [sToMidBFun]
        by_cases hipe : i = pe
        · subst hipe
          by_cases h0 : j.1 = 0
          · simp only [↓reduceDIte, h0]
            exact Or.inr ((melonGraph_adj_sink_inner len i j).mpr h0).symm
          · simp only [↓reduceDIte, h0]
            exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr
              ⟨rfl, Or.inr (by dsimp; omega)⟩)
        · by_cases hipo : i = po
          · subst hipo
            change Even j.1 at hx
            obtain ⟨m, hm⟩ := hpo_odd; obtain ⟨q, hq⟩ := hx
            have hlt : j.1 + 1 < len i - 1 := by omega
            simp only [hipe, ↓reduceDIte, hlt]
            exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl rfl⟩)
          · simp only [hipe, hipo, ↓reduceDIte]; exact Or.inl trivial
    have defend_pe_edge : ∀ j : Fin (len pe - 1), ∀ w : MelonVert len,
        (melonGraph len).Adj (.inner pe j) w →
        Defends (melonGraph len) (mixedSingleEvenSConfig len)
          (mixedSingleEvenMidConfig len So') (.inner pe j) w := by
      intro j w h
      cases w with
      | sink =>
        have hj0 := (melonGraph_adj_sink_inner len pe j).mp h.symm
        have hj_mem : MelonVert.inner pe j ∈ mixedSingleEvenSConfig len := by
          change Even j.1; rw [hj0]; exact ⟨0, rfl⟩
        refine defends_of_equiv h eB hB_move ⟨⟨.inner pe j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [heB_val]; simp [sToMidBFun, hj0]
      | source =>
        have hjL := (melonGraph_adj_source_inner len pe j).mp h.symm
        obtain ⟨m, hm⟩ := hpe_ev
        have hj_mem : MelonVert.inner pe j ∈ mixedSingleEvenSConfig len := by
          change Even j.1; exact ⟨m - 1, by omega⟩
        have hnot : ¬ (j.1 + 1 < len pe - 1) := by omega
        refine defends_of_equiv h eA hA_move ⟨⟨.inner pe j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [heA_val]; simp [sToMidAFun, hnot]
      | inner i' j' =>
        obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len pe i' j j').mp h
        · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hj_mem : MelonVert.inner pe j ∈ mixedSingleEvenSConfig len := ⟨q, hq⟩
            have hlt : j.1 + 1 < len pe - 1 := by omega
            refine defends_of_equiv h eA hA_move ⟨⟨.inner pe j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
            rw [heA_val]; simp only [sToMidAFun, ↓reduceDIte, hlt]
            exact congrArg (MelonVert.inner pe) (Fin.ext hstep)
          · have hj'_mem : MelonVert.inner pe j' ∈ mixedSingleEvenSConfig len :=
              ⟨q + 1, by omega⟩
            have hne0 : j'.1 ≠ 0 := by omega
            refine defends_of_equiv h eB hB_move ⟨⟨.inner pe j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
            rw [heB_val]; simp only [sToMidBFun, ↓reduceDIte, hne0]
            exact congrArg (MelonVert.inner pe) (Fin.ext (by dsimp; omega))
        · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hj_mem : MelonVert.inner pe j ∈ mixedSingleEvenSConfig len := ⟨q, hq⟩
            have hne0 : j.1 ≠ 0 := by omega
            refine defends_of_equiv h eB hB_move ⟨⟨.inner pe j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
            rw [heB_val]; simp only [sToMidBFun, ↓reduceDIte, hne0]
            exact congrArg (MelonVert.inner pe) (Fin.ext (by dsimp; omega))
          · have hj'_mem : MelonVert.inner pe j' ∈ mixedSingleEvenSConfig len :=
              ⟨q, by omega⟩
            have hlt : j'.1 + 1 < len pe - 1 := by omega
            refine defends_of_equiv h eA hA_move ⟨⟨.inner pe j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
            rw [heA_val]; simp only [sToMidAFun, ↓reduceDIte, hlt]
            exact congrArg (MelonVert.inner pe) (Fin.ext hstep)
    have defend_po_edge : ∀ j : Fin (len po - 1), ∀ w : MelonVert len,
        (melonGraph len).Adj (.inner po j) w →
        Defends (melonGraph len) (mixedSingleEvenSConfig len)
          (mixedSingleEvenMidConfig len So') (.inner po j) w := by
      intro j w h
      have hne1 : len po ≠ 1 := by have := j.isLt; omega
      cases w with
      | sink =>
        have hj0 := (melonGraph_adj_sink_inner len po j).mp h.symm
        have hj_mem : MelonVert.inner po j ∈ mixedSingleEvenSConfig len := by
          change Even j.1; rw [hj0]; exact ⟨0, rfl⟩
        refine defends_of_equiv h eA hA_move ⟨⟨.inner po j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [heA_val]; simp [sToMidAFun, hpe_ne_po.symm, hj0]
      | source =>
        have hjL := (melonGraph_adj_source_inner len po j).mp h.symm
        refine defends_of_equiv h eA hA_move ⟨⟨.source, trivial⟩, Or.inr ⟨rfl, ?_⟩⟩
        rw [heA_val]; simp only [sToMidAFun, hne1, ↓reduceDIte]
        exact congrArg (MelonVert.inner po) (Fin.ext (by dsimp; omega))
      | inner i' j' =>
        obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len po i' j j').mp h
        · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hj_mem : MelonVert.inner po j ∈ mixedSingleEvenSConfig len := ⟨q, hq⟩
            have hlt : j.1 + 1 < len po - 1 := by omega
            refine defends_of_equiv h eB hB_move ⟨⟨.inner po j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
            rw [heB_val]; simp only [sToMidBFun, hpe_ne_po.symm, ↓reduceDIte, hlt]
            exact congrArg (MelonVert.inner po) (Fin.ext hstep)
          · have hj'_mem : MelonVert.inner po j' ∈ mixedSingleEvenSConfig len :=
              ⟨q + 1, by omega⟩
            have hne0 : j'.1 ≠ 0 := by omega
            refine defends_of_equiv h eA hA_move ⟨⟨.inner po j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
            rw [heA_val]; simp only [sToMidAFun, hpe_ne_po.symm, ↓reduceDIte, hne0]
            exact congrArg (MelonVert.inner po) (Fin.ext (by dsimp; omega))
        · rcases Nat.even_or_odd j.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hj_mem : MelonVert.inner po j ∈ mixedSingleEvenSConfig len := ⟨q, hq⟩
            have hne0 : j.1 ≠ 0 := by omega
            refine defends_of_equiv h eA hA_move ⟨⟨.inner po j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
            rw [heA_val]; simp only [sToMidAFun, hpe_ne_po.symm, ↓reduceDIte, hne0]
            exact congrArg (MelonVert.inner po) (Fin.ext (by dsimp; omega))
          · have hj'_mem : MelonVert.inner po j' ∈ mixedSingleEvenSConfig len :=
              ⟨q, by omega⟩
            have hlt : j'.1 + 1 < len po - 1 := by omega
            refine defends_of_equiv h eB hB_move ⟨⟨.inner po j', hj'_mem⟩, Or.inr ⟨rfl, ?_⟩⟩
            rw [heB_val]; simp only [sToMidBFun, hpe_ne_po.symm, ↓reduceDIte, hlt]
            exact congrArg (MelonVert.inner po) (Fin.ext hstep)
    refine ⟨mixedSingleEvenMidConfig len So', hU'_mem, ?_⟩
    rcases hon with ⟨j, rfl | rfl⟩ | ⟨j, rfl | rfl⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1⟩
    · exact defend_pe_edge j v hadj
    · exact (defend_pe_edge j u hadj.symm).symm
    · exact defend_po_edge j v hadj
    · exact (defend_po_edge j u hadj.symm).symm
    · refine defends_of_equiv hadj eA hA_move ⟨⟨.source, trivial⟩, Or.inr ⟨rfl, ?_⟩⟩
      rw [heA_val]; simp [sToMidAFun, h1]
    · refine defends_of_equiv hadj eA hA_move ⟨⟨.source, trivial⟩, Or.inl ⟨rfl, ?_⟩⟩
      rw [heA_val]; simp [sToMidAFun, h1]
  intro u v hadj
  obtain ⟨po₀, hpo₀⟩ := Finset.card_pos.mp (by omega : 0 < (oddPathSet len).card)
  cases u with
  | inner i j =>
    rcases Nat.even_or_odd (len i) with hev | hodd
    · have hi : i = pe := heven_unique i hev; subst hi
      exact defend_S_pair po₀ hpo₀ _ v hadj (Or.inl ⟨j, Or.inl rfl⟩)
    · exact defend_S_pair i (mem_oddPathSet.mpr hodd) _ v hadj
        (Or.inr (Or.inl ⟨j, Or.inl rfl⟩))
  | sink =>
    cases v with
    | inner i j =>
      rcases Nat.even_or_odd (len i) with hev | hodd
      · have hi : i = pe := heven_unique i hev; subst hi
        exact defend_S_pair po₀ hpo₀ _ _ hadj (Or.inl ⟨j, Or.inr rfl⟩)
      · exact defend_S_pair i (mem_oddPathSet.mpr hodd) _ _ hadj
          (Or.inr (Or.inl ⟨j, Or.inr rfl⟩))
    | sink => exact absurd hadj ((melonGraph len).loopless.irrefl _)
    | source =>
      obtain ⟨i, hi1⟩ := (melonGraph_adj_sink_source len).mp hadj
      have hi_odd : Odd (len i) := by rw [hi1]; exact ⟨0, rfl⟩
      exact defend_S_pair i (mem_oddPathSet.mpr hi_odd) _ _ hadj
        (Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hi1⟩))
  | source =>
    cases v with
    | inner i j =>
      rcases Nat.even_or_odd (len i) with hev | hodd
      · have hi : i = pe := heven_unique i hev; subst hi
        exact defend_S_pair po₀ hpo₀ _ _ hadj (Or.inl ⟨j, Or.inr rfl⟩)
      · exact defend_S_pair i (mem_oddPathSet.mpr hodd) _ _ hadj
          (Or.inr (Or.inl ⟨j, Or.inr rfl⟩))
    | source => exact absurd hadj ((melonGraph len).loopless.irrefl _)
    | sink =>
      obtain ⟨i, hi1⟩ := (melonGraph_adj_sink_source len).mp hadj.symm
      have hi_odd : Odd (len i) := by rw [hi1]; exact ⟨0, rfl⟩
      exact defend_S_pair i (mem_oddPathSet.mpr hi_odd) _ _ hadj
        (Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hi1⟩))

private lemma mixedSingleEven_midToS_defend {k : ℕ} {len : Fin k → ℕ}
    {pe : Fin k} (hpe_ev : Even (len pe)) (hpe2 : 2 ≤ len pe)
    (heven_unique : ∀ i : Fin k, Even (len i) → i = pe) :
    ∀ So : Finset (Fin k),
      (∀ j : Fin (len pe - 1), (melonGraph len).Adj .sink (.inner pe j) →
        Defends (melonGraph len) (mixedSingleEvenMidConfig len So)
          (mixedSingleEvenSConfig len) .sink (.inner pe j)) ∧
      (∀ j j' : Fin (len pe - 1), Odd j.1 → j.1 + 1 = j'.1 →
        Defends (melonGraph len) (mixedSingleEvenMidConfig len So)
          (mixedSingleEvenSConfig len) (.inner pe j) (.inner pe j')) := by
  intro So
  have hC_mem : ∀ x ∈ mixedSingleEvenMidConfig len So,
      midToSFun (pe := pe) hpe2 So x ∈ mixedSingleEvenSConfig len := by
    intro x hx
    cases x with
    | source => trivial
    | sink => change Even 0; exact ⟨0, rfl⟩
    | inner i j =>
      dsimp [midToSFun]
      by_cases hipe : i = pe
      · subst hipe
        have hodd_j : Odd j.1 := by simpa [mixedSingleEvenMidConfig, hpe_ev] using hx
        obtain ⟨m, hm⟩ := hpe_ev; obtain ⟨q, hq⟩ := hodd_j
        have hlt : j.1 + 1 < len i - 1 := by omega
        simp only [↓reduceDIte, hlt]
        change Even (j.1 + 1); exact ⟨q + 1, by omega⟩
      · have hi_odd : Odd (len i) := by
          rcases Nat.even_or_odd (len i) with hev | hodd
          · exact absurd (heven_unique i hev) hipe
          · exact hodd
        have hi_nev : ¬ Even (len i) := Nat.not_even_iff_odd.mpr hi_odd
        simp only [hipe]
        by_cases hSo : i ∈ So
        · simp only [hSo, ↓reduceIte]
          simpa [mixedSingleEvenSConfig, mixedSingleEvenMidConfig, hi_nev, hSo] using hx
        · have hodd_j : Odd j.1 := by simpa [mixedSingleEvenMidConfig, hi_nev, hSo] using hx
          obtain ⟨q, hq⟩ := hodd_j
          have hne0 : j.1 ≠ 0 := by omega
          simp only [hSo, ↓reduceIte, hne0]
          change Even (j.1 - 1); exact ⟨q, by omega⟩
  have hCInv_mem : ∀ y ∈ mixedSingleEvenSConfig len,
      midToSInv pe So y ∈ mixedSingleEvenMidConfig len So := by
    intro y hy
    cases y with
    | sink => exact hy.elim
    | source => trivial
    | inner i j =>
      change Even j.1 at hy
      dsimp [midToSInv]
      by_cases hipe : i = pe
      · subst hipe
        by_cases h0 : j.1 = 0
        · simp only [h0]; trivial
        · simp only [h0]
          change (if Even (len i) then Odd (j.1 - 1) else _)
          simp only [hpe_ev, ↓reduceIte]
          obtain ⟨q, hq⟩ := hy; exact ⟨q - 1, by omega⟩
      · have hi_odd : Odd (len i) := by
          rcases Nat.even_or_odd (len i) with hev | hodd
          · exact absurd (heven_unique i hev) hipe
          · exact hodd
        have hi_nev : ¬ Even (len i) := Nat.not_even_iff_odd.mpr hi_odd
        simp only [hipe]
        by_cases hSo : i ∈ So
        · simp only [hSo, ↓reduceIte]
          change (if Even (len i) then _ else if i ∈ So then Even j.1 else _)
          simp only [hi_nev, hSo, ↓reduceIte]; exact hy
        · obtain ⟨m, hm⟩ := hi_odd; obtain ⟨q, hq⟩ := hy
          have hlt : j.1 + 1 < len i - 1 := by omega
          simp only [hSo, ↓reduceIte, hlt]
          change (if Even (len i) then _ else if i ∈ So then _ else Odd (j.1 + 1))
          simp only [hi_nev, hSo, ↓reduceIte]; exact ⟨q, by omega⟩
  let eC : mixedSingleEvenMidConfig len So ≃ mixedSingleEvenSConfig len :=
    { toFun := fun x ↦ ⟨midToSFun (pe := pe) hpe2 So x.1, hC_mem x.1 x.2⟩
      invFun := fun y ↦ ⟨midToSInv pe So y.1, hCInv_mem y.1 y.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        cases x with
        | source => rfl
        | sink => simp [midToSFun, midToSInv]
        | inner i j =>
          by_cases hipe : i = pe
          · subst hipe
            have hodd_j : Odd j.1 := by simpa [mixedSingleEvenMidConfig, hpe_ev] using hx
            obtain ⟨m, hm⟩ := hpe_ev; obtain ⟨q, hq⟩ := hodd_j
            have hlt : j.1 + 1 < len i - 1 := by omega
            simp only [midToSFun, midToSInv, ↓reduceDIte, hlt, Nat.add_eq_zero_iff,
              one_ne_zero, and_false]
            exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp))
          · have hi_odd : Odd (len i) := by
              rcases Nat.even_or_odd (len i) with hev | hodd
              · exact absurd (heven_unique i hev) hipe
              · exact hodd
            have hi_nev : ¬ Even (len i) := Nat.not_even_iff_odd.mpr hi_odd
            by_cases hSo : i ∈ So
            · simp [midToSFun, midToSInv, hipe, hSo]
            · have hodd_j : Odd j.1 := by simpa [mixedSingleEvenMidConfig, hi_nev, hSo] using hx
              obtain ⟨m, hm⟩ := hi_odd; obtain ⟨q, hq⟩ := hodd_j
              have hne0 : j.1 ≠ 0 := by omega
              have hlt : j.1 - 1 + 1 < len i - 1 := by omega
              simp only [midToSFun, midToSInv, hipe, ↓reduceDIte, hSo, ↓reduceIte, hne0, hlt]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        cases y with
        | sink => exact hy.elim
        | source => rfl
        | inner i j =>
          change Even j.1 at hy
          by_cases hipe : i = pe
          · subst hipe
            by_cases h0 : j.1 = 0
            · simp only [midToSFun, midToSInv, ↓reduceDIte, h0]
              exact congrArg (MelonVert.inner i) (Fin.ext h0.symm)
            · have hlt : j.1 - 1 + 1 < len i - 1 := by omega
              simp only [midToSFun, midToSInv, ↓reduceDIte, h0, hlt]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
          · have hi_odd : Odd (len i) := by
              rcases Nat.even_or_odd (len i) with hev | hodd
              · exact absurd (heven_unique i hev) hipe
              · exact hodd
            by_cases hSo : i ∈ So
            · simp [midToSFun, midToSInv, hipe, hSo]
            · obtain ⟨m, hm⟩ := hi_odd; obtain ⟨q, hq⟩ := hy
              have hlt : j.1 + 1 < len i - 1 := by omega
              simp only [midToSFun, midToSInv, hipe, ↓reduceDIte, hSo, ↓reduceIte, hlt,
                Nat.add_eq_zero_iff, one_ne_zero, and_false]
              exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp)) }
  have heC_val (x : mixedSingleEvenMidConfig len So) :
      (eC x).1 = midToSFun (pe := pe) hpe2 So x.1 := rfl
  have hC_move : ∀ x : mixedSingleEvenMidConfig len So,
      (eC x).1 = x.1 ∨ (melonGraph len).Adj x.1 (eC x).1 := by
    rintro ⟨x, hx⟩
    rw [heC_val]
    cases x with
    | source => exact Or.inl rfl
    | sink => exact Or.inr ((melonGraph_adj_sink_inner len pe _).mpr rfl)
    | inner i j =>
      dsimp only [midToSFun]
      by_cases hipe : i = pe
      · subst hipe
        have hodd_j : Odd j.1 := by simpa [mixedSingleEvenMidConfig, hpe_ev] using hx
        obtain ⟨m, hm⟩ := hpe_ev; obtain ⟨q, hq⟩ := hodd_j
        have hlt : j.1 + 1 < len i - 1 := by omega
        simp only [↓reduceDIte, hlt]
        exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr ⟨rfl, Or.inl rfl⟩)
      · have hi_odd : Odd (len i) := by
          rcases Nat.even_or_odd (len i) with hev | hodd
          · exact absurd (heven_unique i hev) hipe
          · exact hodd
        have hi_nev : ¬ Even (len i) := Nat.not_even_iff_odd.mpr hi_odd
        simp only [hipe, ↓reduceDIte]
        by_cases hSo : i ∈ So
        · simp only [hSo, ↓reduceIte]; exact Or.inl trivial
        · have hodd_j : Odd j.1 := by simpa [mixedSingleEvenMidConfig, hi_nev, hSo] using hx
          obtain ⟨q, hq⟩ := hodd_j
          have hne0 : j.1 ≠ 0 := by omega
          simp only [hSo, ↓reduceIte, hne0]
          exact Or.inr ((melonGraph_adj_inner_inner len i i _ _).mpr
            ⟨rfl, Or.inr (by dsimp; omega)⟩)
  refine ⟨fun j h ↦ ?_, fun j j' hj_odd hstep ↦ ?_⟩
  · have hj0 := (melonGraph_adj_sink_inner len pe j).mp h
    refine defends_of_equiv h eC hC_move ⟨⟨.sink, trivial⟩, Or.inl ⟨rfl, ?_⟩⟩
    rw [heC_val]; exact congrArg (MelonVert.inner pe) (Fin.ext hj0.symm)
  · have hadj : (melonGraph len).Adj (.inner pe j) (.inner pe j') :=
      (melonGraph_adj_inner_inner len pe pe j j').mpr ⟨rfl, Or.inl hstep⟩
    have hj_mem : MelonVert.inner pe j ∈ mixedSingleEvenMidConfig len So := by
      change (if Even (len pe) then Odd j.1 else _)
      simp only [hpe_ev, ↓reduceIte]; exact hj_odd
    have hlt : j.1 + 1 < len pe - 1 := by omega
    refine defends_of_equiv hadj eC hC_move ⟨⟨.inner pe j, hj_mem⟩, Or.inl ⟨rfl, ?_⟩⟩
    rw [heC_val]; simp only [midToSFun, ↓reduceDIte, hlt]
    exact congrArg (MelonVert.inner pe) (Fin.ext hstep)

/-- **Theorem `lem:mixedmelonsinglee`**: for any mixed `k`-melon graph (`k ≥ 3`) with `|P_e| = 1`,
`evc(G) = vc(G) = 2 + melonInnerBase len`, and `mixedSingleEvenClass len` is a minimum eternal
vertex cover class of `G`. -/
theorem mixedMelon_singleEven_evc_eq_vc {k : ℕ} (hk : 3 ≤ k) {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len) (he1 : (evenPathSet len).card = 1) :
    eternalVertexCoverNum (melonGraph len) = (melonGraph len).vertexCoverNum ∧
      (melonGraph len).vertexCoverNum = ((2 + melonInnerBase len : ℕ) : ℕ∞) ∧
      IsMinEternalVertexCoverClass (melonGraph len) (mixedSingleEvenClass len) := by
  have ho2 : 2 ≤ (oddPathSet len).card := by
    have hsum := card_evenPathSet_add_oddPathSet len; omega
  obtain ⟨pe, hpe_eq⟩ := Finset.card_eq_one.mp he1
  have hpe_mem : pe ∈ evenPathSet len := by rw [hpe_eq]; exact Finset.mem_singleton_self pe
  have hpe_ev : Even (len pe) := mem_evenPathSet.mp hpe_mem
  have hpe_pos : 1 ≤ len pe := hsimple.1 pe
  have hpe2 : 2 ≤ len pe := by obtain ⟨m, hm⟩ := hpe_ev; omega
  have heven_unique : ∀ i : Fin k, Even (len i) → i = pe := fun i hi ↦ by
    have hmem : i ∈ evenPathSet len := mem_evenPathSet.mpr hi
    rw [hpe_eq, Finset.mem_singleton] at hmem; exact hmem
  -- Step 1: Lower bound `2 + melonInnerBase len ≤ vc(G)`.
  have hvc_ge : ((2 + melonInnerBase len : ℕ) : ℕ∞) ≤ (melonGraph len).vertexCoverNum := by
    rw [SimpleGraph.vertexCoverNum]
    refine le_iInf₂ fun U hU ↦ ?_
    rw [← (Set.toFinite U).cast_ncard_eq]
    norm_cast
    rw [ncard_melonVert_eq]
    have hge_all : ∀ i : Fin k, (len i - 1) / 2 ≤ pathInnerCard len U i := fun i ↦
      pathInnerCard_ge_half hU i
    rw [melonInnerBase_eq]
    by_cases hs : MelonVert.source ∈ U
    · by_cases ht : MelonVert.sink ∈ U
      · rw [terminalCard_of_mem_mem hs ht]
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hge_all i
        omega
      · rw [terminalCard_of_mem_notMem hs ht]
        have hpe_ge := pathInnerCard_ge_of_even_of_missing_terminal hU hpe_pos hpe_ev (Or.inr ht)
        have h1 : ∑ i : Fin k, ((len i - 1) / 2 + if i = pe then 1 else 0) ≤
            ∑ i : Fin k, pathInnerCard len U i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hi
          · subst hi; obtain ⟨m, hm⟩ := hpe_ev; omega
          · rw [Nat.add_zero]; exact hge_all i
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ pe (fun _ ↦ 1),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ pe) h)] at h1
        omega
    · by_cases ht : MelonVert.sink ∈ U
      · rw [terminalCard_of_notMem_mem hs ht]
        have hpe_ge := pathInnerCard_ge_of_even_of_missing_terminal hU hpe_pos hpe_ev (Or.inl hs)
        have h1 : ∑ i : Fin k, ((len i - 1) / 2 + if i = pe then 1 else 0) ≤
            ∑ i : Fin k, pathInnerCard len U i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hi
          · subst hi; obtain ⟨m, hm⟩ := hpe_ev; omega
          · rw [Nat.add_zero]; exact hge_all i
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ pe (fun _ ↦ 1),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ pe) h)] at h1
        omega
      · rw [terminalCard_of_notMem_notMem hs ht]
        have h1 : ∑ i : Fin k, ((len i - 1) / 2 + 1) ≤
            ∑ i : Fin k, pathInnerCard len U i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases Nat.even_or_odd (len i) with hev | hodd
          · have hge := pathInnerCard_ge_of_even_of_missing_terminal hU (hsimple.1 i) hev
              (Or.inl hs)
            have := hsimple.1 i; obtain ⟨m, hm⟩ := hev; omega
          · exact pathInnerCard_ge_of_odd_of_missing_both hU hodd hs ht
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at h1
        omega
  -- Step 2: Cardinalities of `U_s`, `U_t`, and `U_{S_o}`.
  have hS_card : (mixedSingleEvenSConfig len).ncard = 2 + melonInnerBase len := by
    rw [ncard_melonVert_eq, terminalCard_of_mem_notMem trivial (fun h ↦ h)]
    have hpath : ∀ i : Fin k, pathInnerCard len (mixedSingleEvenSConfig len) i =
        (len i - 1) / 2 + if i = pe then 1 else 0 := by
      intro i
      rcases Nat.even_or_odd (len i) with hev | hodd
      · have hi : i = pe := heven_unique i hev; subst hi
        have hext : IsExternalInner len (mixedSingleEvenSConfig len) i :=
          ⟨hev, fun j ↦ Iff.rfl⟩
        rw [pathInnerCard_of_isExternalInner hpe_pos hext]; simp only [↓reduceIte]
        have := hsimple.1 i; obtain ⟨m, hm⟩ := hev; omega
      · have hne : i ≠ pe := fun h ↦ by
          rw [h] at hodd; exact Nat.not_even_iff_odd.mpr hodd hpe_ev
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.add_zero]
        exact pathInnerCard_of_isSPath ⟨hodd, trivial, fun _ ↦ Iff.rfl⟩
    simp_rw [hpath]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ pe (fun _ ↦ 1),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ pe) h)]
    rw [melonInnerBase_eq]; omega
  have hT_card : (mixedSingleEvenTConfig len).ncard = 2 + melonInnerBase len := by
    rw [← melonRevIso_image_SConfig len,
      Set.ncard_image_of_injective _ (melonRevIso len).injective, hS_card]
  have hT_vc : (melonGraph len).IsVertexCover (mixedSingleEvenTConfig len) := by
    rw [← melonRevIso_image_SConfig len]
    intro u v hadj
    rcases mixedSingleEvenSConfig_isVertexCover ((melonRevIso len).map_rel_iff.mpr hadj) with
      h | h
    · left; exact ⟨melonRevIso len u, h, melonRevIso_involutive len u⟩
    · right; exact ⟨melonRevIso len v, h, melonRevIso_involutive len v⟩
  have hMid_card : ∀ So : Finset (Fin k),
      (mixedSingleEvenMidConfig len So).ncard = 2 + melonInnerBase len := by
    intro So
    rw [ncard_melonVert_eq, terminalCard_of_mem_mem trivial trivial]
    have hpath : ∀ i : Fin k, pathInnerCard len (mixedSingleEvenMidConfig len So) i =
        (len i - 1) / 2 := by
      intro i
      rcases Nat.even_or_odd (len i) with hev | hodd
      · rw [pathInnerCard_of_isInternalPath (hsimple.1 i)
            ⟨hev, trivial, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hev]⟩]
        have := hsimple.1 i; obtain ⟨m, hm⟩ := hev; omega
      · have hnev : ¬ Even (len i) := Nat.not_even_iff_odd.mpr hodd
        by_cases hSo : i ∈ So
        · exact pathInnerCard_of_isSPath
            ⟨hodd, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hnev, hSo]⟩
        · exact pathInnerCard_of_isTPath
            ⟨hodd, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hnev, hSo]⟩
    simp_rw [hpath]
  have defend_from_S := mixedSingleEven_defend_from_S ho2 hpe_ev hpe2 heven_unique
  have midToS_defend := mixedSingleEven_midToS_defend hpe_ev hpe2 heven_unique
  -- Step 5: Assemble the EVC class `mixedSingleEvenClass len` of size `2 + melonInnerBase len`.
  have hclass : IsEternalVertexCoverClass (melonGraph len) (mixedSingleEvenClass len)
      ((2 + melonInnerBase len : ℕ) : ℕ∞) := by
    refine ⟨⟨mixedSingleEvenSConfig len, Or.inl rfl⟩, ?_, ?_⟩
    · rintro _ (rfl | rfl | ⟨So, _, _, _, rfl⟩)
      · refine ⟨mixedSingleEvenSConfig_isVertexCover, ?_⟩
        rw [← (Set.toFinite _).cast_ncard_eq, hS_card]
      · refine ⟨hT_vc, ?_⟩
        rw [← (Set.toFinite _).cast_ncard_eq, hT_card]
      · refine ⟨mixedSingleEvenMidConfig_isVertexCover So, ?_⟩
        rw [← (Set.toFinite _).cast_ncard_eq, hMid_card So]
    · rintro _ (rfl | rfl | ⟨So, hSo_sub, hSo_nonempty, hSo_ne, rfl⟩) u v hadj
      · exact defend_from_S u v hadj
      · -- From `U_t`: transfer from `U_s` via `melonRevIso`.
        have hadj' : (melonGraph len).Adj (melonRevIso len u) (melonRevIso len v) :=
          (melonRevIso len).map_rel_iff.mpr hadj
        obtain ⟨U', hU', hdef⟩ := defend_from_S _ _ hadj'
        have hmap := hdef.map_iso (melonRevIso len)
        rw [melonRevIso_image_SConfig, melonRevIso_involutive, melonRevIso_involutive] at hmap
        refine ⟨melonRevIso len '' U', ?_, hmap⟩
        rcases hU' with rfl | rfl | ⟨So', hsub', hne', hneall', rfl⟩
        · exact Or.inr (Or.inl (melonRevIso_image_SConfig len))
        · exact Or.inl (melonRevIso_image_TConfig len)
        · rw [melonRevIso_image_MidConfig len So']
          refine Or.inr (Or.inr ⟨oddPathSet len \ So', Finset.sdiff_subset, ?_, ?_, rfl⟩)
          · rw [Finset.sdiff_nonempty]; intro h; exact hneall' (Finset.Subset.antisymm hsub' h)
          · intro h
            obtain ⟨x, hx⟩ := hne'
            have hmem : x ∈ oddPathSet len \ So' := h.symm ▸ hsub' hx
            exact (Finset.mem_sdiff.mp hmem).2 hx
      · -- From `U_{So}`: odd-path edges use `oddPair_defend_swap`; `pe` edges use `midToS_defend`
        -- (and `melonRevIso` for the reverse direction).
        have defend_mid_odd : ∀ i ∈ oddPathSet len,
            ((∃ j : Fin (len i - 1), u = .inner i j ∨ v = .inner i j) ∨
              ((u = .sink ∧ v = .source ∨ u = .source ∧ v = .sink) ∧ len i = 1)) →
            ∃ U' ∈ mixedSingleEvenClass len,
              Defends (melonGraph len) (mixedSingleEvenMidConfig len So) U' u v := by
          intro i hi hon_i
          have hi_odd : Odd (len i) := mem_oddPathSet.mp hi
          have hi_nev : ¬ Even (len i) := Nat.not_even_iff_odd.mpr hi_odd
          by_cases hiSo : i ∈ So
          · have hdiff_ne : (oddPathSet len \ So).Nonempty := by
              rw [Finset.sdiff_nonempty]; intro h; exact hSo_ne (Finset.Subset.antisymm hSo_sub h)
            obtain ⟨i', hi'⟩ := hdiff_ne
            rw [Finset.mem_sdiff] at hi'
            have hi'_odd : Odd (len i') := mem_oddPathSet.mp hi'.1
            have hi'_nev : ¬ Even (len i') := Nat.not_even_iff_odd.mpr hi'_odd
            have hne_ii' : i ≠ i' := fun h ↦ hi'.2 (h ▸ hiSo)
            let So' := insert i' (So.erase i)
            have hSo'_sub : So' ⊆ oddPathSet len := fun r hr ↦ by
              rcases Finset.mem_insert.mp hr with rfl | hr'
              · exact hi'.1
              · exact hSo_sub (Finset.mem_of_mem_erase hr')
            have hSo'_nonempty : So'.Nonempty := ⟨i', Finset.mem_insert_self _ _⟩
            have hSo'_ne : So' ≠ oddPathSet len := fun h ↦ by
              rcases Finset.mem_insert.mp (h.symm ▸ hi) with heq | hr'
              · exact hne_ii' heq
              · exact (Finset.mem_erase.mp hr').1 rfl
            have hi_not_So' : i ∉ So' := fun h ↦ by
              rcases Finset.mem_insert.mp h with heq | hr'
              · exact hne_ii' heq
              · exact (Finset.mem_erase.mp hr').1 rfl
            have hi'_in_So' : i' ∈ So' := Finset.mem_insert_self _ _
            refine ⟨mixedSingleEvenMidConfig len So',
              Or.inr (Or.inr ⟨So', hSo'_sub, hSo'_nonempty, hSo'_ne, rfl⟩), ?_⟩
            refine oddPair_defend_swap hne_ii'
              ⟨hi_odd, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hi_nev, hiSo]⟩
              ⟨hi'_odd, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hi'_nev, hi'.2]⟩
              ⟨hi_odd, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hi_nev, hi_not_So']⟩
              ⟨hi'_odd, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hi'_nev, hi'_in_So']⟩
              (fun r hr1 hr2 j ↦ by
                have hmem : r ∈ So ↔ r ∈ So' := by
                  simp only [So', Finset.mem_insert, Finset.mem_erase, hr2, false_or, hr1,
                    ne_eq, not_false_eq_true, true_and]
                simp [mixedSingleEvenMidConfig, hmem])
              hadj ?_
            rcases hon_i with h | ⟨h1, h2⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨h1, Or.inl h2⟩)
          · obtain ⟨i', hi'So⟩ := hSo_nonempty
            have hi' : i' ∈ oddPathSet len := hSo_sub hi'So
            have hi'_odd : Odd (len i') := mem_oddPathSet.mp hi'
            have hi'_nev : ¬ Even (len i') := Nat.not_even_iff_odd.mpr hi'_odd
            have hne_i'i : i' ≠ i := fun h ↦ hiSo (h ▸ hi'So)
            let So' := insert i (So.erase i')
            have hSo'_sub : So' ⊆ oddPathSet len := fun r hr ↦ by
              rcases Finset.mem_insert.mp hr with rfl | hr'
              · exact hi
              · exact hSo_sub (Finset.mem_of_mem_erase hr')
            have hSo'_nonempty : So'.Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
            have hSo'_ne : So' ≠ oddPathSet len := fun h ↦ by
              rcases Finset.mem_insert.mp (h.symm ▸ hi') with heq | hr'
              · exact hne_i'i heq
              · exact (Finset.mem_erase.mp hr').1 rfl
            have hi'_not_So' : i' ∉ So' := fun h ↦ by
              rcases Finset.mem_insert.mp h with heq | hr'
              · exact hne_i'i heq
              · exact (Finset.mem_erase.mp hr').1 rfl
            have hi_in_So' : i ∈ So' := Finset.mem_insert_self _ _
            refine ⟨mixedSingleEvenMidConfig len So',
              Or.inr (Or.inr ⟨So', hSo'_sub, hSo'_nonempty, hSo'_ne, rfl⟩), ?_⟩
            refine oddPair_defend_swap hne_i'i
              ⟨hi'_odd, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hi'_nev, hi'So]⟩
              ⟨hi_odd, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hi_nev, hiSo]⟩
              ⟨hi'_odd, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hi'_nev, hi'_not_So']⟩
              ⟨hi_odd, trivial, fun j ↦ by simp [mixedSingleEvenMidConfig, hi_nev, hi_in_So']⟩
              (fun r hr1 hr2 j ↦ by
                have hmem : r ∈ So ↔ r ∈ So' := by
                  simp only [So', Finset.mem_insert, Finset.mem_erase, hr2, false_or, hr1,
                    ne_eq, not_false_eq_true, true_and]
                simp [mixedSingleEvenMidConfig, hmem])
              hadj ?_
            rcases hon_i with h | ⟨h1, h2⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨h1, Or.inr h2⟩)
        -- Helper: defend any edge incident to an inner vertex `j` of `pe` from `U_{So}`.
        have defend_mid_pe : ∀ j : Fin (len pe - 1), ∀ w : MelonVert len,
            (melonGraph len).Adj (.inner pe j) w →
            ∃ U' ∈ mixedSingleEvenClass len,
              Defends (melonGraph len) (mixedSingleEvenMidConfig len So) U' (.inner pe j) w := by
          intro j w h
          have hSo_comp_rev :
              melonRevIso len '' mixedSingleEvenMidConfig len (oddPathSet len \ So) =
                mixedSingleEvenMidConfig len So := by
            rw [melonRevIso_image_MidConfig]
            congr 1
            ext x
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨hx, hnot⟩; by_contra hxSo; exact hnot ⟨hx, hxSo⟩
            · intro hxSo; exact ⟨hSo_sub hxSo, fun ⟨_, h⟩ ↦ h hxSo⟩
          cases w with
          | sink =>
            exact ⟨mixedSingleEvenSConfig len, Or.inl rfl,
              ((midToS_defend So).1 j h.symm).symm⟩
          | source =>
            have hrev_adj : (melonGraph len).Adj .sink
                (.inner pe ⟨len pe - 2 - j.1, by omega⟩) := by
              simpa [melonRevIso_source, melonRevIso_inner] using
                (melonRevIso len).map_rel_iff.mpr h.symm
            have hdef := (midToS_defend (oddPathSet len \ So)).1 _ hrev_adj
            have hmap := hdef.map_iso (melonRevIso len)
            rw [hSo_comp_rev, melonRevIso_image_SConfig, melonRevIso_sink,
              melonRevIso_inner] at hmap
            have hfin : (⟨len pe - 2 - (len pe - 2 - j.1), by omega⟩ : Fin (len pe - 1)) = j :=
              Fin.ext (by dsimp; omega)
            rw [hfin] at hmap
            exact ⟨mixedSingleEvenTConfig len, Or.inr (Or.inl rfl), hmap.symm⟩
          | inner i' j' =>
            obtain ⟨rfl, hstep | hstep⟩ := (melonGraph_adj_inner_inner len pe i' j j').mp h
            · rcases Nat.even_or_odd j.1 with hev | hodd
              · -- `j` even, `j' = j + 1` odd: reversed edge has `rev j'` odd, `rev j' + 1 = rev j`.
                let rj : Fin (len pe - 1) := ⟨len pe - 2 - j.1, by omega⟩
                let rj' : Fin (len pe - 1) := ⟨len pe - 2 - j'.1, by omega⟩
                have hrj'_odd : Odd rj'.1 := (odd_rev_index_of_even hpe_ev j'.isLt).mpr
                  (by obtain ⟨q, hq⟩ := hev; exact ⟨q, by omega⟩)
                have hrstep : rj'.1 + 1 = rj.1 := by dsimp [rj, rj']; omega
                have hdef := (midToS_defend (oddPathSet len \ So)).2 rj' rj hrj'_odd hrstep
                have hmap := hdef.map_iso (melonRevIso len)
                rw [hSo_comp_rev, melonRevIso_image_SConfig, melonRevIso_inner,
                  melonRevIso_inner] at hmap
                have hf1 : (⟨len pe - 2 - rj'.1, by omega⟩ : Fin (len pe - 1)) = j' :=
                  Fin.ext (by dsimp [rj']; omega)
                have hf2 : (⟨len pe - 2 - rj.1, by omega⟩ : Fin (len pe - 1)) = j :=
                  Fin.ext (by dsimp [rj]; omega)
                rw [hf1, hf2] at hmap
                exact ⟨mixedSingleEvenTConfig len, Or.inr (Or.inl rfl), hmap.symm⟩
              · exact ⟨mixedSingleEvenSConfig len, Or.inl rfl,
                  (midToS_defend So).2 j j' hodd hstep⟩
            · rcases Nat.even_or_odd j'.1 with hev | hodd
              · let rj : Fin (len pe - 1) := ⟨len pe - 2 - j.1, by omega⟩
                let rj' : Fin (len pe - 1) := ⟨len pe - 2 - j'.1, by omega⟩
                have hrj_odd : Odd rj.1 := (odd_rev_index_of_even hpe_ev j.isLt).mpr
                  (by obtain ⟨q, hq⟩ := hev; exact ⟨q, by omega⟩)
                have hrstep : rj.1 + 1 = rj'.1 := by dsimp [rj, rj']; omega
                have hdef := (midToS_defend (oddPathSet len \ So)).2 rj rj' hrj_odd hrstep
                have hmap := hdef.map_iso (melonRevIso len)
                rw [hSo_comp_rev, melonRevIso_image_SConfig, melonRevIso_inner,
                  melonRevIso_inner] at hmap
                have hf1 : (⟨len pe - 2 - rj.1, by omega⟩ : Fin (len pe - 1)) = j :=
                  Fin.ext (by dsimp [rj]; omega)
                have hf2 : (⟨len pe - 2 - rj'.1, by omega⟩ : Fin (len pe - 1)) = j' :=
                  Fin.ext (by dsimp [rj']; omega)
                rw [hf1, hf2] at hmap
                exact ⟨mixedSingleEvenTConfig len, Or.inr (Or.inl rfl), hmap⟩
              · exact ⟨mixedSingleEvenSConfig len, Or.inl rfl,
                  ((midToS_defend So).2 j' j hodd hstep).symm⟩
        cases u with
        | inner i j =>
          rcases Nat.even_or_odd (len i) with hev | hodd
          · have hi : i = pe := heven_unique i hev; subst hi
            exact defend_mid_pe j v hadj
          · exact defend_mid_odd i (mem_oddPathSet.mpr hodd) (Or.inl ⟨j, Or.inl rfl⟩)
        | sink =>
          cases v with
          | inner i j =>
            rcases Nat.even_or_odd (len i) with hev | hodd
            · have hi : i = pe := heven_unique i hev; subst hi
              obtain ⟨U', hU', hdef⟩ := defend_mid_pe j .sink hadj.symm
              exact ⟨U', hU', hdef.symm⟩
            · exact defend_mid_odd i (mem_oddPathSet.mpr hodd) (Or.inl ⟨j, Or.inr rfl⟩)
          | sink => exact absurd hadj ((melonGraph len).loopless.irrefl _)
          | source =>
            exact ⟨mixedSingleEvenMidConfig len So,
              Or.inr (Or.inr ⟨So, hSo_sub, hSo_nonempty, hSo_ne, rfl⟩),
              defends_of_mem_both hadj trivial trivial⟩
        | source =>
          cases v with
          | inner i j =>
            rcases Nat.even_or_odd (len i) with hev | hodd
            · have hi : i = pe := heven_unique i hev; subst hi
              obtain ⟨U', hU', hdef⟩ := defend_mid_pe j .source hadj.symm
              exact ⟨U', hU', hdef.symm⟩
            · exact defend_mid_odd i (mem_oddPathSet.mpr hodd) (Or.inl ⟨j, Or.inr rfl⟩)
          | source => exact absurd hadj ((melonGraph len).loopless.irrefl _)
          | sink =>
            exact ⟨mixedSingleEvenMidConfig len So,
              Or.inr (Or.inr ⟨So, hSo_sub, hSo_nonempty, hSo_ne, rfl⟩),
              defends_of_mem_both hadj trivial trivial⟩
  have hle := vertexCoverNum_le_eternalVertexCoverNum (melonGraph len)
  have hevc_le := hclass.eternalVertexCoverNum_le
  have hvc_eq : (melonGraph len).vertexCoverNum = ((2 + melonInnerBase len : ℕ) : ℕ∞) :=
    le_antisymm (hle.trans hevc_le) hvc_ge
  have hevc_eq : eternalVertexCoverNum (melonGraph len) = ((2 + melonInnerBase len : ℕ) : ℕ∞) :=
    le_antisymm hevc_le (hvc_ge.trans hle)
  refine ⟨hevc_eq.trans hvc_eq.symm, hvc_eq, ?_⟩
  rwa [isMinEternalVertexCoverClass_iff, hevc_eq]

end MixedMelonSingleEven

end

end Papers.arxiv_2504_04897
