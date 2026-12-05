module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Avigad, Lior Goldberg, David Levit,
   Yoav Seginer, Alon Titelman, "A Proof-Producing Compiler for Blockchain Applications",
   arXiv:2501.15002, https://arxiv.org/abs/2501.15002. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Chain
public import Papers.arxiv_2501_15002.CairoMachine

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dictionaries in a Read-Only Memory Model (`squash_dict`)

This module formalizes Section 8 of
Jeremy Avigad, Lior Goldberg, David Levit, Yoav Seginer, and Alon Titelman,
*A Proof-Producing Compiler for Blockchain Applications* (`arXiv:2501.15002`, `main.tex:1206-1388`).

## Main definitions

* `dictAccessSize`: the memory footprint `3` (`π_DictAccess.SIZE`) of a `(key, prev, next)` entry.
* `PiDictAccess`: a dictionary access record stored at a Cairo memory address
  (`main.tex:1330-1333`).
* `piArrayToList`, `keyList`, `sortedKeys`, `isSquashed`: array-reading and dictionary consistency
  predicates (`main.tex:1318-1328`).
* `specSquashDict`: high-level specification of `squash_dict` (`main.tex:1311-1328`).
* `SquashDictCheck`: the nondeterministic verification checks executed by CairoZero's `squash_dict`
  (sorted keys, strictly increasing per-key access indices, consecutive read-write consistency,
  endpoint matching, and field-level total access count check, `main.tex:1338-1386`).

## Main results

* `sortedKeys_nodup`: strictly increasing field keys under the field characteristic are pairwise
  distinct.
* `squashDict_totalCount_no_wraparound`: under `κ < 2 ^ 50` and `ringChar F = 0 ∨ 2 ^ 100 <
  ringChar F`, the field-level sum-of-counts assertion lifts without wraparound to exact
  natural-number equality (`main.tex:1355-1375`).
* `squashDict_indexMap_bijective`: injectivity plus the non-wrapped count check implies that the
  union of per-key index lists forms a bijection onto `Fin n` (`main.tex:1348-1353`).
* `squashDict_sound`: full soundness proof that `SquashDictCheck` implies `specSquashDict`
  (`main.tex:1338-1386`).
* `squashDict_worked_example`: concrete verification of the 7-access-to-3-key dictionary example
  from `main.tex:1246-1290` over `ZMod cairoPrime`.
-/

public section

namespace Papers.arxiv_2501_15002

/-! ### Dictionary Access Structures and Specification -/

/-- Number of field elements per `DictAccess` triple `(key, prev, next)` (`main.tex:1332-1333`). -/
@[expose] def dictAccessSize : ℕ := 3

/-- A dictionary access `(key, prev_value, new_value)` together with its base memory address
(`main.tex:1330-1333`, `π_DictAccess`). -/
@[ext]
public structure PiDictAccess {F : Type*} [Ring F] (mem : F → F) where
  /-- Base memory pointer of the triple `(key, prev_value, new_value)`. -/
  addr : F

/-- Dictionary key stored at offset `0` of a `PiDictAccess`. -/
@[expose] def PiDictAccess.key {F : Type*} [Ring F] {mem : F → F}
    (a : PiDictAccess mem) : F := mem a.addr

/-- Previous value stored at offset `1` of a `PiDictAccess`. -/
@[expose] def PiDictAccess.prevValue {F : Type*} [Ring F] {mem : F → F}
    (a : PiDictAccess mem) : F := mem (a.addr + 1)

/-- New value stored at offset `2` of a `PiDictAccess`. -/
@[expose] def PiDictAccess.newValue {F : Type*} [Ring F] {mem : F → F}
    (a : PiDictAccess mem) : F := mem (a.addr + 2)

/-- Read an array of `n` consecutive `PiDictAccess` entries starting at `start`
(`main.tex:1318-1319`, `π_array_to_list`). -/
@[expose] def piArrayToList {F : Type*} [Ring F] (mem : F → F)
    (start : PiDictAccess mem) (n : ℕ) : List (PiDictAccess mem) :=
  (List.range n).map (fun i ↦ ⟨start.addr + ((i * dictAccessSize : ℕ) : F)⟩)

/-- Extract the list of keys from a list of `PiDictAccess` entries (`main.tex:1323`, `key_list`).
-/
@[expose] def keyList {F : Type*} [Ring F] {mem : F → F}
    (l : List (PiDictAccess mem)) : List F :=
  l.map PiDictAccess.key

/-- `sortedKeys l` asserts that the keys of `l` are casts of strictly increasing natural numbers
strictly below the characteristic of `F` (or arbitrary `ℕ` in characteristic `0`)
(`main.tex:1321`). -/
public def sortedKeys {F : Type*} [Field F] {mem : F → F}
    (l : List (PiDictAccess mem)) : Prop :=
  ∃ ks : List ℕ, ks.Pairwise (· < ·) ∧
    (∀ k ∈ ks, ringChar F = 0 ∨ k < ringChar F) ∧
    keyList l = ks.map Nat.cast

/-- `isSquashed accesses s` asserts that `accesses` is a nonempty consistent read-write history
for `s.key` whose initial previous value is `s.prevValue` and final new value is `s.newValue`
(`main.tex:1231-1235, 1326-1328, 1379-1382`). -/
public def isSquashed {F : Type*} [Ring F] {mem : F → F}
    (accesses : List (PiDictAccess mem)) (s : PiDictAccess mem) : Prop :=
  ∃ hnn : accesses ≠ [],
    (∀ e ∈ accesses, e.key = s.key) ∧
    accesses.IsChain (fun e₁ e₂ ↦ e₁.newValue = e₂.prevValue) ∧
    (accesses.head hnn).prevValue = s.prevValue ∧
    (accesses.getLast hnn).newValue = s.newValue

/-- Specification of `squash_dict` (`main.tex:1311-1328`, `def spec_squash_dict`). -/
public def specSquashDict {F : Type*} [Field F] [DecidableEq F]
    (mem : F → F) (κ : ℕ) (_rangeCheckPtr : F)
    (dictAccesses dictAccessesEnd squashedDict : PiDictAccess mem)
    (_ρRangeCheckPtr : F) (ρSquashedDict : PiDictAccess mem) : Prop :=
  κ < 2 ^ 50 →
  ∃ n < κ, ∃ m < κ,
    dictAccessesEnd.addr = dictAccesses.addr + ((n * dictAccessSize : ℕ) : F) ∧
    ρSquashedDict.addr = squashedDict.addr + ((m * dictAccessSize : ℕ) : F) ∧
    let squashed := piArrayToList mem squashedDict m
    let accesses := piArrayToList mem dictAccesses n
    sortedKeys squashed ∧
    (keyList squashed).toFinset = (keyList accesses).toFinset ∧
    ∀ s : PiDictAccess mem, s ∈ squashed →
      isSquashed (accesses.filter (fun e ↦ decide (e.key = s.key))) s

/-! ### Key Distinctness and Non-Wraparound Lemmas -/

private lemma natCast_inj_lt_char {F : Type*} [Field F] {a b : ℕ}
    (ha : ringChar F = 0 ∨ a < ringChar F)
    (hb : ringChar F = 0 ∨ b < ringChar F)
    (heq : (a : F) = (b : F)) : a = b := by
  rcases le_total a b with hle | hle
  · have hsub : ((b - a : ℕ) : F) = 0 := by rw [Nat.cast_sub hle, heq, sub_self]
    have hdvd := (ringChar.spec F _).mp hsub
    rcases hb with h0 | hlt
    · rw [h0, zero_dvd_iff] at hdvd; omega
    · by_contra hne
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  · have hsub : ((a - b : ℕ) : F) = 0 := by rw [Nat.cast_sub hle, heq, sub_self]
    have hdvd := (ringChar.spec F _).mp hsub
    rcases ha with h0 | hlt
    · rw [h0, zero_dvd_iff] at hdvd; omega
    · by_contra hne
      have := Nat.le_of_dvd (by omega) hdvd
      omega

/-- A `sortedKeys` list has pairwise distinct keys (`Nodup`). -/
public theorem sortedKeys_nodup {F : Type*} [Field F] {mem : F → F}
    {l : List (PiDictAccess mem)} (h : sortedKeys l) : (keyList l).Nodup := by
  rcases h with ⟨ks, hpw, hlt, hmap⟩
  rw [hmap, List.nodup_map_iff_inj_on hpw.nodup]
  intro a ha b hb heq
  exact natCast_inj_lt_char (hlt a ha) (hlt b hb) heq

private lemma pairwise_lt_length_le {l : List ℕ} {n : ℕ}
    (hpw : l.Pairwise (· < ·)) (hbdd : ∀ i ∈ l, i < n) : l.length ≤ n := by
  have hnodup : l.Nodup := hpw.nodup
  have hsub : l.toFinset ⊆ Finset.range n := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (hbdd x hx)
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

/-- Field non-wraparound lemma for `squash_dict` (`main.tex:1355-1375`): if `m < κ`, `n < κ`,
`κ < 2 ^ 50`, each per-key index list is strictly increasing inside `[0, n)`, and
`ringChar F = 0 ∨ 2 ^ 100 < ringChar F`, then field equality of the total entry count with `n`
implies exact natural-number equality `∑ j, (idxs j).length = n`. -/
public theorem squashDict_totalCount_no_wraparound {F : Type*} [Field F]
    (hchar : ringChar F = 0 ∨ 2 ^ 100 < ringChar F)
    {κ n m : ℕ} (hκ : κ < 2 ^ 50) (hn : n < κ) (hm : m < κ)
    (idxs : Fin m → List ℕ)
    (hpw : ∀ j, (idxs j).Pairwise (· < ·))
    (hbdd : ∀ j, ∀ i ∈ idxs j, i < n)
    (hsum : ((∑ j : Fin m, (idxs j).length : ℕ) : F) = (n : F)) :
    ∑ j : Fin m, (idxs j).length = n := by
  have hsum_le : ∑ j : Fin m, (idxs j).length ≤ m * n := by
    calc ∑ j : Fin m, (idxs j).length
        ≤ ∑ _j : Fin m, n := Finset.sum_le_sum (fun j _ ↦ pairwise_lt_length_le (hpw j) (hbdd j))
      _ = m * n := by simp
  have hmn_lt : m * n < 2 ^ 100 := by
    have hm50 : m < 2 ^ 50 := lt_trans hm hκ
    have hn50 : n < 2 ^ 50 := lt_trans hn hκ
    calc m * n < 2 ^ 50 * 2 ^ 50 := Nat.mul_lt_mul'' hm50 hn50
      _ = 2 ^ 100 := by norm_num
  have hsum_lt : ∑ j : Fin m, (idxs j).length < 2 ^ 100 := lt_of_le_of_lt hsum_le hmn_lt
  have hn_lt : n < 2 ^ 100 := by omega
  apply natCast_inj_lt_char _ _ hsum
  · rcases hchar with h0 | hgt
    · exact Or.inl h0
    · exact Or.inr (lt_trans hsum_lt hgt)
  · rcases hchar with h0 | hgt
    · exact Or.inl h0
    · exact Or.inr (lt_trans hn_lt hgt)

/-! ### Nondeterministic `squash_dict` Verification Witness and Bijection Soundness -/

/-- The verification checks established by CairoZero's `squash_dict` / `squash_dict_inner` loop
(`main.tex:1338-1386`). -/
public structure SquashDictCheck {F : Type*} [Field F] (mem : F → F) (κ : ℕ)
    (dictAccesses dictAccessesEnd squashedDict ρSquashedDict : PiDictAccess mem) where
  /-- Number of accesses in the input array. -/
  n : ℕ
  /-- Number of distinct keys in the squashed output array. -/
  m : ℕ
  /-- Step-count bound on `n`. -/
  hn : n < κ
  /-- Step-count bound on `m`. -/
  hm : m < κ
  /-- Input array end pointer matches `dictAccesses + n * 3`. -/
  hend : dictAccessesEnd.addr = dictAccesses.addr + ((n * dictAccessSize : ℕ) : F)
  /-- Output array end pointer matches `squashedDict + m * 3`. -/
  hρend : ρSquashedDict.addr = squashedDict.addr + ((m * dictAccessSize : ℕ) : F)
  /-- The squashed keys are strictly sorted below `char F`. -/
  hsorted : sortedKeys (piArrayToList mem squashedDict m)
  /-- For each squashed entry `j`, the verified list of input access indices for that key. -/
  idxs : Fin m → List ℕ
  /-- Each per-key access index list is nonempty. -/
  hidxs_ne : ∀ j : Fin m, idxs j ≠ []
  /-- Each per-key access index list is strictly increasing. -/
  hidxs_pw : ∀ j : Fin m, (idxs j).Pairwise (· < ·)
  /-- Every index in `idxs j` is within `[0, n)`. -/
  hidxs_lt : ∀ j : Fin m, ∀ i ∈ idxs j, i < n
  /-- Every entry referenced by `idxs j` carries the `j`-th squashed key. -/
  hidxs_key : ∀ j : Fin m, ∀ i ∈ idxs j,
    (⟨dictAccesses.addr + ((i * dictAccessSize : ℕ) : F)⟩ : PiDictAccess mem).key =
      (⟨squashedDict.addr + ((j.val * dictAccessSize : ℕ) : F)⟩ : PiDictAccess mem).key
  /-- Consecutive accesses in `idxs j` are read-write consistent (`new = next.prev`). -/
  hidxs_chain : ∀ j : Fin m,
    ((idxs j).map (fun i ↦ (⟨dictAccesses.addr + ((i * dictAccessSize : ℕ) : F)⟩ :
      PiDictAccess mem))).IsChain (fun e₁ e₂ ↦ e₁.newValue = e₂.prevValue)
  /-- The first access for key `j` matches the squashed entry's `prevValue`. -/
  hidxs_first : ∀ j : Fin m,
    (⟨dictAccesses.addr + (((idxs j).head (hidxs_ne j) * dictAccessSize : ℕ) : F)⟩ :
      PiDictAccess mem).prevValue =
      (⟨squashedDict.addr + ((j.val * dictAccessSize : ℕ) : F)⟩ : PiDictAccess mem).prevValue
  /-- The last access for key `j` matches the squashed entry's `newValue`. -/
  hidxs_last : ∀ j : Fin m,
    (⟨dictAccesses.addr + (((idxs j).getLast (hidxs_ne j) * dictAccessSize : ℕ) : F)⟩ :
      PiDictAccess mem).newValue =
      (⟨squashedDict.addr + ((j.val * dictAccessSize : ℕ) : F)⟩ : PiDictAccess mem).newValue
  /-- Field-level total access count check `∑ j, (idxs j).length = n` in `F`. -/
  hsum_eq : ((∑ j : Fin m, (idxs j).length : ℕ) : F) = (n : F)

/-- Index map from per-key local positions `(j, t)` to input array indices `Fin w.n`
(`main.tex:1348-1353`). -/
public def SquashDictCheck.indexMap {F : Type*} [Field F] {mem : F → F} {κ : ℕ}
    {da daEnd sq ρSq : PiDictAccess mem}
    (w : SquashDictCheck mem κ da daEnd sq ρSq) :
    (Σ j : Fin w.m, Fin (w.idxs j).length) → Fin w.n :=
  fun ⟨j, t⟩ ↦ ⟨(w.idxs j)[t.val], w.hidxs_lt j _ (List.getElem_mem t.isLt)⟩

/-- Injectivity of `SquashDictCheck.indexMap`: no input access index is counted twice across
different keys or within the same key (`main.tex:1348-1350, 1368`). -/
public theorem squashDict_indexMap_injective {F : Type*} [Field F] {mem : F → F} {κ : ℕ}
    {da daEnd sq ρSq : PiDictAccess mem}
    (w : SquashDictCheck mem κ da daEnd sq ρSq) :
    Function.Injective w.indexMap := by
  rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ heq
  have hval : (w.idxs j₁)[t₁.val] = (w.idxs j₂)[t₂.val] := congrArg Fin.val heq
  have hj : j₁ = j₂ := by
    have hk₁ := w.hidxs_key j₁ _ (List.getElem_mem t₁.isLt)
    have hk₂ := w.hidxs_key j₂ _ (List.getElem_mem t₂.isLt)
    rw [hval] at hk₁
    have hkey_eq :
        (⟨sq.addr + ((j₁.val * dictAccessSize : ℕ) : F)⟩ : PiDictAccess mem).key =
        (⟨sq.addr + ((j₂.val * dictAccessSize : ℕ) : F)⟩ : PiDictAccess mem).key :=
      hk₁.symm.trans hk₂
    have hnodup : (keyList (piArrayToList mem sq w.m)).Nodup := sortedKeys_nodup w.hsorted
    have hlen : (keyList (piArrayToList mem sq w.m)).length = w.m := by
      simp [keyList, piArrayToList]
    have hget : ∀ j : Fin w.m,
        (keyList (piArrayToList mem sq w.m))[j.val]'(by omega) =
          (⟨sq.addr + ((j.val * dictAccessSize : ℕ) : F)⟩ : PiDictAccess mem).key := by
      intro j
      simp [keyList, piArrayToList]
    have hidx_eq : j₁.val = j₂.val :=
      (List.Nodup.getElem_inj_iff hnodup).mp (by rw [hget j₁, hget j₂]; exact hkey_eq)
    exact Fin.ext hidx_eq
  subst hj
  have hpw := w.hidxs_pw j₁
  have ht_eq : t₁.val = t₂.val := by
    rcases lt_trichotomy t₁.val t₂.val with hlt | he | hgt
    · exact absurd hval (ne_of_lt ((List.pairwise_iff_getElem.mp hpw) _ _ t₁.isLt t₂.isLt hlt))
    · exact he
    · exact absurd hval.symm
        (ne_of_lt ((List.pairwise_iff_getElem.mp hpw) _ _ t₂.isLt t₁.isLt hgt))
  cases Fin.ext ht_eq
  rfl

/-- Bijectivity of `SquashDictCheck.indexMap` under `κ < 2 ^ 50` and
`ringChar F = 0 ∨ 2 ^ 100 < ringChar F` (`main.tex:1351-1353`). -/
public theorem squashDict_indexMap_bijective {F : Type*} [Field F]
    (hchar : ringChar F = 0 ∨ 2 ^ 100 < ringChar F)
    {mem : F → F} {κ : ℕ} {da daEnd sq ρSq : PiDictAccess mem}
    (w : SquashDictCheck mem κ da daEnd sq ρSq) (hκ : κ < 2 ^ 50) :
    Function.Bijective w.indexMap := by
  have hsum_nat : ∑ j : Fin w.m, (w.idxs j).length = w.n :=
    squashDict_totalCount_no_wraparound hchar hκ w.hn w.hm w.idxs w.hidxs_pw w.hidxs_lt w.hsum_eq
  have hcard : Fintype.card (Σ j : Fin w.m, Fin (w.idxs j).length) = Fintype.card (Fin w.n) := by
    simp [hsum_nat]
  exact (Fintype.bijective_iff_injective_and_card w.indexMap).mpr
    ⟨squashDict_indexMap_injective w, hcard⟩

private lemma eq_of_pairwise_lt_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr List.mem_cons_self
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := (hmem a).mp List.mem_cons_self
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb_in : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · have h1 := h₁.1 b hb_as
            have h2 := h₂.1 a ha_bs
            omega
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      constructor
      · intro hx
        have hlt : a < x := h₁.1 x hx
        have hx_in : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx_in with rfl | hx_bs
        · omega
        · exact hx_bs
      · intro hx
        have hlt : a < x := h₂.1 x hx
        have hx_in : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx_in with rfl | hx_as
        · omega
        · exact hx_as

/-- Core soundness theorem for `squash_dict` (`main.tex:1311-1386`): any memory configuration
passing `SquashDictCheck` over a field of characteristic `0` or `> 2 ^ 100` satisfies
`specSquashDict`. -/
public theorem squashDict_sound {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F = 0 ∨ 2 ^ 100 < ringChar F)
    (mem : F → F) (κ : ℕ) (rangeCheckPtr ρRangeCheckPtr : F)
    (dictAccesses dictAccessesEnd squashedDict ρSquashedDict : PiDictAccess mem)
    (w : SquashDictCheck mem κ dictAccesses dictAccessesEnd squashedDict ρSquashedDict) :
    specSquashDict mem κ rangeCheckPtr dictAccesses dictAccessesEnd squashedDict
      ρRangeCheckPtr ρSquashedDict := by
  intro hκ
  have hbij := squashDict_indexMap_bijective hchar w hκ
  refine ⟨w.n, w.hn, w.m, w.hm, w.hend, w.hρend, w.hsorted, ?_, ?_⟩
  · -- Key finsets coincide
    ext k
    simp only [List.mem_toFinset, keyList, piArrayToList, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨s, ⟨j, hj, rfl⟩, rfl⟩
      let jFin : Fin w.m := ⟨j, hj⟩
      let i0 := (w.idxs jFin).head (w.hidxs_ne jFin)
      have hi0_mem : i0 ∈ w.idxs jFin := List.head_mem (w.hidxs_ne jFin)
      have hi0_lt : i0 < w.n := w.hidxs_lt jFin i0 hi0_mem
      refine ⟨⟨dictAccesses.addr + ((i0 * dictAccessSize : ℕ) : F)⟩, ⟨i0, hi0_lt, rfl⟩, ?_⟩
      exact w.hidxs_key jFin i0 hi0_mem
    · rintro ⟨e, ⟨i, hi, rfl⟩, rfl⟩
      obtain ⟨⟨j, t⟩, hjt⟩ := hbij.2 ⟨i, hi⟩
      have hi_eq : (w.idxs j)[t.val] = i := congrArg Fin.val hjt
      refine ⟨⟨squashedDict.addr + ((j.val * dictAccessSize : ℕ) : F)⟩, ⟨j.val, j.isLt, rfl⟩, ?_⟩
      have hkey := w.hidxs_key j _ (List.getElem_mem t.isLt)
      rw [hi_eq] at hkey
      exact hkey.symm
  · -- Every squashed entry is the squash of the filtered accesses for its key
    intro s hs
    simp only [piArrayToList, List.mem_map, List.mem_range] at hs
    rcases hs with ⟨j, hj, rfl⟩
    let jFin : Fin w.m := ⟨j, hj⟩
    let mkAcc : ℕ → PiDictAccess mem :=
      fun i ↦ ⟨dictAccesses.addr + ((i * dictAccessSize : ℕ) : F)⟩
    let targetKey : F :=
      (⟨squashedDict.addr + ((j * dictAccessSize : ℕ) : F)⟩ : PiDictAccess mem).key
    have hfilter_eq :
        (piArrayToList mem dictAccesses w.n).filter (fun e ↦ decide (e.key = targetKey)) =
          (w.idxs jFin).map mkAcc := by
      unfold piArrayToList
      rw [List.filter_map]
      congr 1
      have hpw_range : (List.range w.n).Pairwise (· < ·) := List.pairwise_lt_range
      have hpw_filt : ((List.range w.n).filter
          (fun i ↦ decide ((mkAcc i).key = targetKey))).Pairwise (· < ·) :=
        hpw_range.filter _
      apply eq_of_pairwise_lt_mem_iff hpw_filt (w.hidxs_pw jFin)
      intro i
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨hi_lt, hkey_i⟩
        obtain ⟨⟨j', t'⟩, hjt⟩ := hbij.2 ⟨i, hi_lt⟩
        have hi_eq : (w.idxs j')[t'.val] = i := congrArg Fin.val hjt
        have hj'_key := w.hidxs_key j' _ (List.getElem_mem t'.isLt)
        rw [hi_eq] at hj'_key
        have hsq_key_eq :
            (⟨squashedDict.addr + ((j'.val * dictAccessSize : ℕ) : F)⟩ : PiDictAccess mem).key =
            (⟨squashedDict.addr + ((jFin.val * dictAccessSize : ℕ) : F)⟩ :
              PiDictAccess mem).key :=
          hj'_key.symm.trans hkey_i
        have hnodup := sortedKeys_nodup w.hsorted
        have hget : ∀ q : Fin w.m,
            (keyList (piArrayToList mem squashedDict w.m))[q.val]'(by simp [keyList, piArrayToList])
              = (⟨squashedDict.addr + ((q.val * dictAccessSize : ℕ) : F)⟩ :
                PiDictAccess mem).key := by
          intro q; simp [keyList, piArrayToList]
        have hj_eq : j' = jFin := Fin.ext <|
          (List.Nodup.getElem_inj_iff hnodup).mp (by rw [hget j', hget jFin]; exact hsq_key_eq)
        subst hj_eq
        rw [← hi_eq]
        exact List.getElem_mem t'.isLt
      · intro hi_mem
        exact ⟨w.hidxs_lt jFin i hi_mem, w.hidxs_key jFin i hi_mem⟩
    rw [hfilter_eq]
    have hnn : (w.idxs jFin).map mkAcc ≠ [] := by
      simp [w.hidxs_ne jFin]
    refine ⟨hnn, ?_, w.hidxs_chain jFin, ?_, ?_⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
      exact w.hidxs_key jFin i hi
    · rw [List.head_map]
      exact w.hidxs_first jFin
    · rw [List.getLast_map]
      exact w.hidxs_last jFin

/-! ### Concrete Worked Example (`main.tex:1246-1290`) on `ZMod cairoPrime` -/

/-- Memory encoding the exact 7-access dictionary example from `main.tex:1246-1290`:
input array at `100` (`(7,3,2), (5,4,4), (7,2,10), (0,2,3), (7,10,0), (0,3,4), (0,4,5)`)
and squashed output array at `200` (`(0,2,5), (5,4,4), (7,3,0)`). -/
private def exampleDictMem : ZMod cairoPrime → ZMod cairoPrime :=
  fun addr ↦
    -- Input array at 100..120 (7 entries × 3 words)
    if addr = 100 then 7 else if addr = 101 then 3 else if addr = 102 then 2
    else if addr = 103 then 5 else if addr = 104 then 4 else if addr = 105 then 4
    else if addr = 106 then 7 else if addr = 107 then 2 else if addr = 108 then 10
    else if addr = 109 then 0 else if addr = 110 then 2 else if addr = 111 then 3
    else if addr = 112 then 7 else if addr = 113 then 10 else if addr = 114 then 0
    else if addr = 115 then 0 else if addr = 116 then 3 else if addr = 117 then 4
    else if addr = 118 then 0 else if addr = 119 then 4 else if addr = 120 then 5
    -- Squashed output array at 200..208 (3 entries × 3 words)
    else if addr = 200 then 0 else if addr = 201 then 2 else if addr = 202 then 5
    else if addr = 203 then 5 else if addr = 204 then 4 else if addr = 205 then 4
    else if addr = 206 then 7 else if addr = 207 then 3 else if addr = 208 then 0
    else 0

private lemma two_pow_100_lt_ringChar_cairoPrime :
    ringChar (ZMod cairoPrime) = 0 ∨ 2 ^ 100 < ringChar (ZMod cairoPrime) := by
  right
  rw [ZMod.ringChar_zmod_n]
  exact two_pow_100_lt_cairoPrime

/-- Verification of the concrete 7-entry-to-3-entry dictionary squashing example from
`main.tex:1246-1290` over `ZMod cairoPrime`, serving as an unconditional non-vacuity witness for
`SquashDictCheck` and `squashDict_sound`. -/
public theorem squashDict_worked_example :
    have : Fact cairoPrime.Prime := ⟨cairoPrime_prime⟩
    ∃ mem : ZMod cairoPrime → ZMod cairoPrime,
      keyList (piArrayToList mem ⟨100⟩ 7) = [7, 5, 7, 0, 7, 0, 0] ∧
      keyList (piArrayToList mem ⟨200⟩ 3) = [0, 5, 7] ∧
      specSquashDict mem 100 0 ⟨100⟩ ⟨121⟩ ⟨200⟩ 0 ⟨209⟩ := by
  have hchar := two_pow_100_lt_ringChar_cairoPrime
  have hlt_cairo : ∀ k ∈ [0, 5, 7],
      ringChar (ZMod cairoPrime) = 0 ∨ k < ringChar (ZMod cairoPrime) := by
    intro k hk
    right
    rw [ZMod.ringChar_zmod_n]
    have hgt := two_pow_100_lt_cairoPrime
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> omega
  have hin_keys : keyList (piArrayToList exampleDictMem ⟨100⟩ 7) = [7, 5, 7, 0, 7, 0, 0] := by
    unfold keyList piArrayToList dictAccessSize PiDictAccess.key exampleDictMem
    decide
  have hout_keys : keyList (piArrayToList exampleDictMem ⟨200⟩ 3) = [0, 5, 7] := by
    unfold keyList piArrayToList dictAccessSize PiDictAccess.key exampleDictMem
    decide
  have hkeys : keyList (piArrayToList exampleDictMem ⟨200⟩ 3) = ([0, 5, 7].map Nat.cast) := by
    simpa using hout_keys
  have hkey0 : ∀ i ∈ [3, 5, 6],
      (⟨(100 : ZMod cairoPrime) + ((i * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).key =
      (⟨(200 : ZMod cairoPrime) + ((0 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).key := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      · unfold PiDictAccess.key dictAccessSize exampleDictMem; decide
  have hkey1 : ∀ i ∈ [1],
      (⟨(100 : ZMod cairoPrime) + ((i * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).key =
      (⟨(200 : ZMod cairoPrime) + ((1 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).key := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl
    unfold PiDictAccess.key dictAccessSize exampleDictMem; decide
  have hkey2 : ∀ i ∈ [0, 2, 4],
      (⟨(100 : ZMod cairoPrime) + ((i * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).key =
      (⟨(200 : ZMod cairoPrime) + ((2 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).key := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      · unfold PiDictAccess.key dictAccessSize exampleDictMem; decide
  have hch0 : (([3, 5, 6]).map (fun i ↦
      (⟨(100 : ZMod cairoPrime) + ((i * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem))).IsChain (fun e₁ e₂ ↦ e₁.newValue = e₂.prevValue) := by
    simp only [List.map_cons, List.map_nil]
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.isChain_singleton _))
    · unfold PiDictAccess.newValue PiDictAccess.prevValue dictAccessSize exampleDictMem; decide
    · unfold PiDictAccess.newValue PiDictAccess.prevValue dictAccessSize exampleDictMem; decide
  have hch2 : (([0, 2, 4]).map (fun i ↦
      (⟨(100 : ZMod cairoPrime) + ((i * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem))).IsChain (fun e₁ e₂ ↦ e₁.newValue = e₂.prevValue) := by
    simp only [List.map_cons, List.map_nil]
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.isChain_singleton _))
    · unfold PiDictAccess.newValue PiDictAccess.prevValue dictAccessSize exampleDictMem; decide
    · unfold PiDictAccess.newValue PiDictAccess.prevValue dictAccessSize exampleDictMem; decide
  have hfirst0 : (⟨(100 : ZMod cairoPrime) + ((3 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
      PiDictAccess exampleDictMem).prevValue =
      (⟨(200 : ZMod cairoPrime) + ((0 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).prevValue := by
    unfold PiDictAccess.prevValue dictAccessSize exampleDictMem; decide
  have hfirst1 : (⟨(100 : ZMod cairoPrime) + ((1 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
      PiDictAccess exampleDictMem).prevValue =
      (⟨(200 : ZMod cairoPrime) + ((1 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).prevValue := by
    unfold PiDictAccess.prevValue dictAccessSize exampleDictMem; decide
  have hfirst2 : (⟨(100 : ZMod cairoPrime) + ((0 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
      PiDictAccess exampleDictMem).prevValue =
      (⟨(200 : ZMod cairoPrime) + ((2 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).prevValue := by
    unfold PiDictAccess.prevValue dictAccessSize exampleDictMem; decide
  have hlast0 : (⟨(100 : ZMod cairoPrime) + ((6 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
      PiDictAccess exampleDictMem).newValue =
      (⟨(200 : ZMod cairoPrime) + ((0 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).newValue := by
    unfold PiDictAccess.newValue dictAccessSize exampleDictMem; decide
  have hlast1 : (⟨(100 : ZMod cairoPrime) + ((1 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
      PiDictAccess exampleDictMem).newValue =
      (⟨(200 : ZMod cairoPrime) + ((1 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).newValue := by
    unfold PiDictAccess.newValue dictAccessSize exampleDictMem; decide
  have hlast2 : (⟨(100 : ZMod cairoPrime) + ((4 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
      PiDictAccess exampleDictMem).newValue =
      (⟨(200 : ZMod cairoPrime) + ((2 * dictAccessSize : ℕ) : ZMod cairoPrime)⟩ :
        PiDictAccess exampleDictMem).newValue := by
    unfold PiDictAccess.newValue dictAccessSize exampleDictMem; decide
  have : Fact cairoPrime.Prime := ⟨cairoPrime_prime⟩
  let idxs : Fin 3 → List ℕ
    | ⟨0, _⟩ => [3, 5, 6]
    | ⟨1, _⟩ => [1]
    | ⟨2, _⟩ => [0, 2, 4]
  let w : SquashDictCheck exampleDictMem 100 ⟨100⟩ ⟨121⟩ ⟨200⟩ ⟨209⟩ :=
    { n := 7
      m := 3
      hn := by decide
      hm := by decide
      hend := by unfold dictAccessSize; norm_num
      hρend := by unfold dictAccessSize; norm_num
      hsorted := ⟨[0, 5, 7], by decide, hlt_cairo, hkeys⟩
      idxs := idxs
      hidxs_ne := fun j ↦ by fin_cases j <;> decide
      hidxs_pw := fun j ↦ by fin_cases j <;> decide
      hidxs_lt := fun j i hi ↦ by
        fin_cases j
        · simp only [idxs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> decide
        · simp only [idxs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl
          decide
        · simp only [idxs, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> decide
      hidxs_key := fun j ↦ by
        fin_cases j
        · exact hkey0
        · exact hkey1
        · exact hkey2
      hidxs_chain := fun j ↦ by
        fin_cases j
        · exact hch0
        · exact List.isChain_singleton _
        · exact hch2
      hidxs_first := fun j ↦ by
        fin_cases j
        · exact hfirst0
        · exact hfirst1
        · exact hfirst2
      hidxs_last := fun j ↦ by
        fin_cases j
        · exact hlast0
        · exact hlast1
        · exact hlast2
      hsum_eq := by
        have : ∑ j : Fin 3, (idxs j).length = 7 := by decide
        rw [this] }
  exact ⟨exampleDictMem, hin_keys, hout_keys,
    squashDict_sound hchar exampleDictMem 100 0 0 ⟨100⟩ ⟨121⟩ ⟨200⟩ ⟨209⟩ w⟩

end Papers.arxiv_2501_15002

end
