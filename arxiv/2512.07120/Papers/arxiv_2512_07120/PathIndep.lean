module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Allagan, G. Morgan, S. Langley, R.
   Lopez-Bonilla, V. Deriglazov, "Chromatic Feature Vectors for 2-Trees: Exact Formulas for
   Partition Enumeration with Network Applications", arXiv:2512.07120,
   https://arxiv.org/abs/2512.07120. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07120.Combinatorics
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path Independent Sets and Complement Block Counting (`arXiv:2512.07120`, Section 5)

This module develops independent sets on paths $P_m$, their maximal contiguous complement blocks,
the Fibonacci count $F_{m+2}$, and Lemma 6 (`lem:binary_encoding`, `main.tex:260–266`) proving that
the number of independent sets on $P_m$ with `t` complement blocks equals `fanBlockCount m t`.

## Main definitions

* `IsPathIndepSet`: independent sets of `SimpleGraph.pathGraph m`.
* `sameComplBlock`, `complBlockSetoid`, `complBlockStarts`, `complBlockCount`, `blockStartOf`:
  maximal contiguous blocks in `Fin m \ S` and their canonical left endpoints.

## Main results

* `card_pathIndepSets`: a path $P_m$ has $F_{m + 2}$ independent sets.
* `card_complBlocks_eq_complBlockCount`: cardinality of `complBlockSetoid` classes equals
  `complBlockCount m S`.
* `card_pathIndepSets_of_card_eq`: $r$-element independent sets on $P_L$ number
  $\binom{L + 1 - r}{r}$.
* `card_pathIndepSets_complBlockCount_eq`: Lemma 6 (`lem:binary_encoding`, `main.tex:260–266`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_07120

private def finCastLeEmb {a b : ℕ} (h : a ≤ b) : Fin a ↪ Fin b :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq)⟩

@[simp]
private lemma finCastLeEmb_val {a b : ℕ} (h : a ≤ b) (i : Fin a) :
    (finCastLeEmb h i).1 = i.1 := rfl

private def finShiftOneEmb {a b : ℕ} (h : a + 1 ≤ b) : Fin a ↪ Fin b :=
  ⟨fun i ↦ ⟨i.1 + 1, by omega⟩,
    fun _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)⟩

@[simp]
private lemma finShiftOneEmb_val {a b : ℕ} (h : a + 1 ≤ b) (i : Fin a) :
    (finShiftOneEmb h i).1 = i.1 + 1 := rfl

/-! ### 1. Independent Sets on Paths $P_m$ -/

section PathIndepSets

/-- Predicate asserting that `S : Finset (Fin m)` is an independent set of `pathGraph m`. -/
def IsPathIndepSet (m : ℕ) (S : Finset (Fin m)) : Prop :=
  (SimpleGraph.pathGraph m).IsIndepSet (S : Set (Fin m))

/-- Consecutive-vertex characterization of `IsPathIndepSet`. -/
theorem isPathIndepSet_iff {m : ℕ} {S : Finset (Fin m)} :
    IsPathIndepSet m S ↔
      ∀ i : Fin m, i ∈ S → ∀ h : i.1 + 1 < m, (⟨i.1 + 1, h⟩ : Fin m) ∉ S := by
  unfold IsPathIndepSet
  constructor
  · intro hS i hi hlt hnext
    exact hS hi hnext (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)
      (by simp [pathGraph_adj])
  · intro h i hi j hj _ hadj
    rw [pathGraph_adj] at hadj
    rcases hadj with h1 | h2
    · have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
      exact h i hi (by omega) (hj_eq ▸ hj)
    · have hi_eq : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h2.symm
      exact h j hj (by omega) (hi_eq ▸ hi)

/-- Computable decidability of `IsPathIndepSet`. -/
instance instDecidablePredIsPathIndepSet (m : ℕ) : DecidablePred (IsPathIndepSet m) :=
  fun _ ↦ decidable_of_iff' _ isPathIndepSet_iff

/-- A path $P_m$ has exactly $F_{m + 2}$ independent sets (`main.tex:253`). -/
theorem card_pathIndepSets (m : ℕ) :
    #{S : Finset (Fin m) | IsPathIndepSet m S} = Nat.fib (m + 2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      have hEq : (Finset.univ : Finset (Finset (Fin 0))).filter (IsPathIndepSet 0) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext x; exact Fin.elim0 x
        · rintro rfl; rw [isPathIndepSet_iff]; intro i; exact Fin.elim0 i
      rw [hEq, Finset.card_singleton]
      decide
    | 1 =>
      have hEq : (Finset.univ : Finset (Finset (Fin 1))).filter (IsPathIndepSet 1) =
          {∅, {0}} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro _
          by_cases h0 : (0 : Fin 1) ∈ S
          · right; ext x; fin_cases x; simp [h0]
          · left; ext x; fin_cases x; simp [h0]
        · rintro (rfl | rfl) <;> (rw [isPathIndepSet_iff]; intro i _ hlt; omega)
      rw [hEq, Finset.card_pair (by decide)]
      decide
    | k + 2 =>
      let All := (Finset.univ : Finset (Finset (Fin (k + 2)))).filter (IsPathIndepSet (k + 2))
      let last : Fin (k + 2) := ⟨k + 1, by omega⟩
      let WithLast := All.filter (fun S ↦ last ∈ S)
      let NoLast := All.filter (fun S ↦ last ∉ S)
      have hsplit : All.card = WithLast.card + NoLast.card := by
        simpa [WithLast, NoLast] using
          (Finset.card_filter_add_card_filter_not (s := All) (p := fun S ↦ last ∈ S)).symm
      have hNoLast : NoLast.card = #{T : Finset (Fin (k + 1)) | IsPathIndepSet (k + 1) T} := by
        let emb := finCastLeEmb (a := k + 1) (b := k + 2) (by omega)
        symm
        refine Finset.card_bij (fun T _ ↦ T.map emb) ?_ ?_ ?_
        · intro T hT
          have hTi := isPathIndepSet_iff.mp (Finset.mem_filter.mp hT).2
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, isPathIndepSet_iff.mpr fun i hi hlt hnext ↦ ?_⟩, ?_⟩
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
            obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hnext
            have hba : b.1 = a.1 + 1 := by
              have := congrArg Fin.val hbeq
              simpa [emb] using this
            exact hTi a ha (by omega)
              ((Fin.ext hba : b = (⟨a.1 + 1, by omega⟩ : Fin (k + 1))) ▸ hb)
          · intro hmem
            obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
            have := congrArg Fin.val ha
            simp only [emb, finCastLeEmb_val, last] at this
            omega
        · intro T₁ _ T₂ _ heq
          ext a
          simpa [emb] using Finset.ext_iff.mp heq (emb a)
        · intro S hS
          obtain ⟨hSA, hnot⟩ := Finset.mem_filter.mp hS
          have hSi := isPathIndepSet_iff.mp (Finset.mem_filter.mp hSA).2
          let T : Finset (Fin (k + 1)) := Finset.univ.filter fun a ↦ emb a ∈ S
          refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPathIndepSet_iff.mpr
            fun a ha hlt hnext ↦ ?_⟩, ?_⟩
          · have haS : emb a ∈ S := (Finset.mem_filter.mp ha).2
            have hnS : emb ⟨a.1 + 1, hlt⟩ ∈ S := (Finset.mem_filter.mp hnext).2
            exact hSi (emb a) haS (by simp only [emb, finCastLeEmb_val]; omega) hnS
          · ext x
            simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hx
              have hxne : x ≠ last := fun h ↦ hnot (h ▸ hx)
              have hxlt : x.1 < k + 1 := by
                have hne : x.1 ≠ k + 1 := fun h ↦ hxne (Fin.ext h)
                omega
              have heq : emb ⟨x.1, hxlt⟩ = x := Fin.ext rfl
              exact ⟨⟨x.1, hxlt⟩, heq.symm ▸ hx, heq⟩
      have hWithLast : WithLast.card = #{T : Finset (Fin k) | IsPathIndepSet k T} := by
        let emb := finCastLeEmb (a := k) (b := k + 2) (by omega)
        symm
        refine Finset.card_bij (fun T _ ↦ insert last (T.map emb)) ?_ ?_ ?_
        · intro T hT
          have hTi := isPathIndepSet_iff.mp (Finset.mem_filter.mp hT).2
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, isPathIndepSet_iff.mpr fun i hi hlt hnext ↦ ?_⟩,
            Finset.mem_insert_self _ _⟩
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp [last] at hlt
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi'
            rcases Finset.mem_insert.mp hnext with hEq | hnext'
            · have := congrArg Fin.val hEq
              simp only [emb, finCastLeEmb_val, last] at this
              omega
            · obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hnext'
              have hba : b.1 = a.1 + 1 := by
                have := congrArg Fin.val hbeq
                simpa [emb] using this
              exact hTi a ha (by omega)
                ((Fin.ext hba : b = (⟨a.1 + 1, by omega⟩ : Fin k)) ▸ hb)
        · intro T₁ _ T₂ _ heq
          ext a
          have ha := Finset.ext_iff.mp heq (emb a)
          have hne : emb a ≠ last := by
            intro h
            have := congrArg Fin.val h
            simp only [emb, finCastLeEmb_val, last] at this
            omega
          simpa [hne, emb] using ha
        · intro S hS
          obtain ⟨hSA, hmem⟩ := Finset.mem_filter.mp hS
          have hSi := isPathIndepSet_iff.mp (Finset.mem_filter.mp hSA).2
          have hprev : (⟨k, by omega⟩ : Fin (k + 2)) ∉ S := fun hk ↦
            hSi ⟨k, by omega⟩ hk (by dsimp only; omega) hmem
          let T : Finset (Fin k) := Finset.univ.filter fun a ↦ emb a ∈ S
          refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPathIndepSet_iff.mpr
            fun a ha hlt hnext ↦ ?_⟩, ?_⟩
          · have haS : emb a ∈ S := (Finset.mem_filter.mp ha).2
            have hnS : emb ⟨a.1 + 1, hlt⟩ ∈ S := (Finset.mem_filter.mp hnext).2
            exact hSi (emb a) haS (by simp only [emb, finCastLeEmb_val]; omega) hnS
          · ext x
            simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨a, ha, rfl⟩)
              · exact hmem
              · exact ha
            · intro hx
              by_cases hxl : x = last
              · exact Or.inl hxl
              · right
                have hxne1 : x.1 ≠ k + 1 := fun h ↦ hxl (Fin.ext h)
                have hxne2 : x.1 ≠ k := fun h ↦ hprev ((Fin.ext h : x = ⟨k, by omega⟩) ▸ hx)
                have heq : emb ⟨x.1, by omega⟩ = x := Fin.ext rfl
                exact ⟨⟨x.1, by omega⟩, heq.symm ▸ hx, heq⟩
      change All.card = Nat.fib (k + 4)
      rw [hsplit, hWithLast, hNoLast, ih k (by omega), ih (k + 1) (by omega)]
      conv_rhs => rw [show k + 4 = (k + 2) + 2 from rfl, Nat.fib_add_two]

end PathIndepSets

/-! ### 2. Maximal Contiguous Blocks in the Complement of an Independent Set -/

section ComplementBlocks

/-- Two path vertices `i, j : Fin m` lie in the same maximal contiguous block of the complement
`Fin m \ S` iff neither is in `S` and no index between them belongs to `S`. -/
def sameComplBlock (m : ℕ) (S : Finset (Fin m)) (i j : Fin m) : Prop :=
  i ∉ S ∧ j ∉ S ∧ ∀ k : Fin m, min i.1 j.1 ≤ k.1 → k.1 ≤ max i.1 j.1 → k ∉ S

/-- Characterization of `sameComplBlock`. -/
theorem sameComplBlock_iff {m : ℕ} {S : Finset (Fin m)} {i j : Fin m} :
    sameComplBlock m S i j ↔
      i ∉ S ∧ j ∉ S ∧ ∀ k : Fin m, min i.1 j.1 ≤ k.1 → k.1 ≤ max i.1 j.1 → k ∉ S := by rfl

/-- Computable decidability of `sameComplBlock`. -/
instance instDecidableSameComplBlock (m : ℕ) (S : Finset (Fin m)) (i j : Fin m) :
    Decidable (sameComplBlock m S i j) :=
  decidable_of_iff' _ sameComplBlock_iff

/-- Symmetry of `sameComplBlock`. -/
theorem sameComplBlock_symm {m : ℕ} {S : Finset (Fin m)} {i j : Fin m}
    (hij : sameComplBlock m S i j) : sameComplBlock m S j i := by
  rw [sameComplBlock_iff] at hij ⊢
  exact ⟨hij.2.1, hij.1, fun k hk1 hk2 ↦ hij.2.2 k (by omega) (by omega)⟩

/-- Transitivity of `sameComplBlock`. -/
theorem sameComplBlock_trans {m : ℕ} {S : Finset (Fin m)} {i j l : Fin m}
    (hij : sameComplBlock m S i j) (hjl : sameComplBlock m S j l) :
    sameComplBlock m S i l := by
  rw [sameComplBlock_iff] at hij hjl ⊢
  refine ⟨hij.1, hjl.2.1, fun k hk1 hk2 ↦ ?_⟩
  have hcase : (min i.1 j.1 ≤ k.1 ∧ k.1 ≤ max i.1 j.1) ∨
      (min j.1 l.1 ≤ k.1 ∧ k.1 ≤ max j.1 l.1) := by omega
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hij.2.2 k h1 h2
  · exact hjl.2.2 k h1 h2

/-- The equivalence relation partitioning `{i : Fin m // i ∉ S}` into maximal contiguous blocks
of the complement of `S`. -/
def complBlockSetoid (m : ℕ) (S : Finset (Fin m)) : Setoid {i : Fin m // i ∉ S} where
  r a b := sameComplBlock m S a.1 b.1
  iseqv :=
    { refl := fun a ↦ sameComplBlock_iff.mpr ⟨a.2, a.2, fun k h1 h2 ↦ by
        have hka : k = a.1 := Fin.ext (by omega)
        exact hka ▸ a.2⟩
      symm := fun h ↦ sameComplBlock_symm h
      trans := fun h1 h2 ↦ sameComplBlock_trans h1 h2 }

/-- Relation characterization of `complBlockSetoid`. -/
theorem complBlockSetoid_r_iff {m : ℕ} {S : Finset (Fin m)} {a b : {i : Fin m // i ∉ S}} :
    (complBlockSetoid m S).r a b ↔ sameComplBlock m S a.1 b.1 := by rfl

/-- Computable decidability of the complement-block equivalence relation. -/
instance instDecidableRelComplBlockSetoid (m : ℕ) (S : Finset (Fin m)) :
    DecidableRel (complBlockSetoid m S).r :=
  fun _ _ ↦ decidable_of_iff' _ complBlockSetoid_r_iff

/-- The canonical left endpoints (start indices) of maximal contiguous blocks in `Fin m \ S`:
indices `i ∉ S` such that either `i = 0` or `i - 1 ∈ S`. -/
def complBlockStarts (m : ℕ) (S : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦
    i ∉ S ∧ (i.1 = 0 ∨ ∃ h : 0 < i.1, (⟨i.1 - 1, by omega⟩ : Fin m) ∈ S)

/-- Membership characterization of `complBlockStarts`. -/
theorem mem_complBlockStarts_iff {m : ℕ} {S : Finset (Fin m)} {i : Fin m} :
    i ∈ complBlockStarts m S ↔
      i ∉ S ∧ (i.1 = 0 ∨ ∃ h : 0 < i.1, (⟨i.1 - 1, by omega⟩ : Fin m) ∈ S) := by
  simp only [complBlockStarts, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The number $t(S)$ of maximal contiguous blocks in the complement of `S` (`main.tex:247`). -/
def complBlockCount (m : ℕ) (S : Finset (Fin m)) : ℕ :=
  (complBlockStarts m S).card

/-- `complBlockCount m S` equals the cardinality of `complBlockStarts m S`. -/
theorem complBlockCount_eq_card_starts (m : ℕ) (S : Finset (Fin m)) :
    complBlockCount m S = (complBlockStarts m S).card := by rfl

/-- The block containing `i ∉ S` as a `Finset (Fin m)`. -/
def complBlockOf (m : ℕ) (S : Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ sameComplBlock m S i j

private lemma mem_complBlockOf_self {m : ℕ} {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S) :
    i ∈ complBlockOf m S i := by
  rw [complBlockOf, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, sameComplBlock_iff.mpr ⟨hi, hi, fun k h1 h2 ↦ ?_⟩⟩
  have hk : k = i := Fin.ext (by omega)
  exact hk ▸ hi

/-- The left endpoint (minimum index) of the maximal contiguous block containing `i ∉ S`. -/
def blockStartOf (m : ℕ) (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) : Fin m :=
  (complBlockOf m S i).min' ⟨i, mem_complBlockOf_self hi⟩

/-- `blockStartOf m S i hi` lies in the same maximal contiguous block as `i`. -/
theorem blockStartOf_mem_block {m : ℕ} {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S) :
    sameComplBlock m S i (blockStartOf m S i hi) :=
  (Finset.mem_filter.mp (Finset.min'_mem (complBlockOf m S i) ⟨i, mem_complBlockOf_self hi⟩)).2

private lemma blockStartOf_le {m : ℕ} {S : Finset (Fin m)} {i j : Fin m} (hi : i ∉ S)
    (hij : sameComplBlock m S i j) : blockStartOf m S i hi ≤ j :=
  Finset.min'_le (complBlockOf m S i) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)

/-- `blockStartOf m S i hi` always belongs to `complBlockStarts m S`. -/
theorem blockStartOf_mem_complBlockStarts {m : ℕ} {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S) :
    blockStartOf m S i hi ∈ complBlockStarts m S := by
  set s := blockStartOf m S i hi
  have hs_same : sameComplBlock m S i s := blockStartOf_mem_block hi
  have hs_not : s ∉ S := (sameComplBlock_iff.mp hs_same).2.1
  rw [mem_complBlockStarts_iff]
  refine ⟨hs_not, ?_⟩
  by_cases hs0 : s.1 = 0
  · exact Or.inl hs0
  · right
    refine ⟨by omega, ?_⟩
    by_contra hprev
    let p : Fin m := ⟨s.1 - 1, by omega⟩
    have hps_le : s ≤ p := by
      refine blockStartOf_le hi (sameComplBlock_iff.mpr ⟨hi, hprev, fun k hk1 hk2 ↦ ?_⟩)
      by_cases hkp : k = p
      · exact hkp ▸ hprev
      · have hs_le_i : s.1 ≤ i.1 := blockStartOf_le hi
          (Finset.mem_filter.mp (mem_complBlockOf_self hi)).2
        have hkp' : k.1 ≠ s.1 - 1 := fun h ↦ hkp (Fin.ext h)
        dsimp only [p] at hk1 hk2
        exact (sameComplBlock_iff.mp hs_same).2.2 k (by omega) (by omega)
    have hle_val : s.1 ≤ p.1 := hps_le
    dsimp only [p] at hle_val
    omega

/-- `blockStartOf m S l hl = l` for every `l ∈ complBlockStarts m S`. -/
theorem blockStartOf_eq_self {m : ℕ} {S : Finset (Fin m)} {l : Fin m}
    (hl : l ∈ complBlockStarts m S) :
    blockStartOf m S l (mem_complBlockStarts_iff.mp hl).1 = l := by
  have hl_not : l ∉ S := (mem_complBlockStarts_iff.mp hl).1
  have hl_start := (mem_complBlockStarts_iff.mp hl).2
  have hle : blockStartOf m S l hl_not ≤ l :=
    blockStartOf_le hl_not (Finset.mem_filter.mp (mem_complBlockOf_self hl_not)).2
  by_contra hne
  have hlt : (blockStartOf m S l hl_not).1 < l.1 := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
  rcases hl_start with hl0 | ⟨hpos, hprev⟩
  · omega
  · have hsame := sameComplBlock_iff.mp (blockStartOf_mem_block hl_not)
    exact hsame.2.2 ⟨l.1 - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hprev

/-- Two complement vertices have the same `blockStartOf` iff they lie in the same maximal
contiguous block. -/
theorem blockStartOf_eq_iff {m : ℕ} {S : Finset (Fin m)} {i j : Fin m}
    (hi : i ∉ S) (hj : j ∉ S) :
    blockStartOf m S i hi = blockStartOf m S j hj ↔ sameComplBlock m S i j := by
  constructor
  · intro heq
    have h1 := blockStartOf_mem_block hi
    have h2 := blockStartOf_mem_block hj
    rw [← heq] at h2
    exact sameComplBlock_trans h1 (sameComplBlock_symm h2)
  · intro hij
    have hBlockEq : complBlockOf m S i = complBlockOf m S j := by
      ext k
      simp only [complBlockOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hik
        exact sameComplBlock_trans (sameComplBlock_symm hij) hik
      · intro hjk
        exact sameComplBlock_trans hij hjk
    unfold blockStartOf
    simp only [hBlockEq]

/-- The number of maximal contiguous complement blocks (parts of
`Finpartition.ofSetoid (complBlockSetoid m S)`) equals `complBlockCount m S`. -/
theorem card_complBlocks_eq_complBlockCount (m : ℕ) (S : Finset (Fin m)) :
    (Finpartition.ofSetoid (complBlockSetoid m S)).parts.card = complBlockCount m S := by
  rw [complBlockCount_eq_card_starts]
  let P := Finpartition.ofSetoid (complBlockSetoid m S)
  symm
  refine Finset.card_bij
    (fun l hl ↦ P.part ⟨l, (mem_complBlockStarts_iff.mp hl).1⟩) ?_ ?_ ?_
  · intro l hl
    exact P.part_mem.mpr (Finset.mem_univ _)
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1 : l₁ ∉ S := (mem_complBlockStarts_iff.mp hl₁).1
    have h2 : l₂ ∉ S := (mem_complBlockStarts_iff.mp hl₂).1
    have hmem : (⟨l₁, h1⟩ : {i : Fin m // i ∉ S}) ∈ P.part ⟨l₂, h2⟩ :=
      heq ▸ P.mem_part (Finset.mem_univ _)
    have hrel : sameComplBlock m S l₂ l₁ :=
      complBlockSetoid_r_iff.mp (Finpartition.mem_part_ofSetoid_iff_rel.mp hmem)
    have hst := (blockStartOf_eq_iff h2 h1).mpr hrel
    rw [blockStartOf_eq_self hl₂, blockStartOf_eq_self hl₁] at hst
    exact hst.symm
  · intro B hB
    obtain ⟨⟨i, hi⟩, hmem⟩ := P.nonempty_of_mem_parts hB
    let l := blockStartOf m S i hi
    have hl : l ∈ complBlockStarts m S := blockStartOf_mem_complBlockStarts hi
    have hl_not : l ∉ S := (mem_complBlockStarts_iff.mp hl).1
    refine ⟨l, hl, ?_⟩
    have hsame : sameComplBlock m S i l := blockStartOf_mem_block hi
    have hmem_l : (⟨l, hl_not⟩ : {x : Fin m // x ∉ S}) ∈ P.part ⟨i, hi⟩ :=
      Finpartition.mem_part_ofSetoid_iff_rel.mpr (complBlockSetoid_r_iff.mpr hsame)
    rw [P.part_eq_of_mem hB hmem] at hmem_l
    exact P.part_eq_of_mem hB hmem_l

/-- For `2 ≤ m` and any independent set `S` on $P_m$, the complement has at least one block. -/
theorem one_le_complBlockCount_of_isPathIndepSet {m : ℕ} (hm : 2 ≤ m) {S : Finset (Fin m)}
    (hS : IsPathIndepSet m S) : 1 ≤ complBlockCount m S := by
  by_cases h0 : (⟨0, by omega⟩ : Fin m) ∈ S
  · have h1 : (⟨1, by omega⟩ : Fin m) ∉ S :=
      isPathIndepSet_iff.mp hS ⟨0, by omega⟩ h0 (by dsimp only; omega)
    have hmem : (⟨1, by omega⟩ : Fin m) ∈ complBlockStarts m S := by
      rw [mem_complBlockStarts_iff]
      exact ⟨h1, Or.inr ⟨by dsimp only; omega, h0⟩⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  · have hmem : (⟨0, by omega⟩ : Fin m) ∈ complBlockStarts m S := by
      rw [mem_complBlockStarts_iff]
      exact ⟨h0, Or.inl rfl⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩

end ComplementBlocks

/-! ### 3. Lemma (`lem:binary_encoding`) and Fixed-Cardinality Independent Sets -/

section FanRefined

/-- The number of `r`-element independent sets on a path $P_L$ equals
$\binom{L + 1 - r}{r}$ (under the signed-top binomial convention). -/
theorem card_pathIndepSets_of_card_eq (L r : ℕ) :
    #{S : Finset (Fin L) | IsPathIndepSet L S ∧ S.card = r} =
      intChoose ((L : ℤ) + 1 - r) r := by
  induction L using Nat.strong_induction_on generalizing r with
  | ind L ih =>
    match L with
    | 0 =>
      cases r with
      | zero =>
        have hEq : (Finset.univ : Finset (Finset (Fin 0))).filter
            (fun S ↦ IsPathIndepSet 0 S ∧ S.card = 0) = {∅} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact Finset.card_eq_zero.mp h.2
          · rintro rfl; exact ⟨isPathIndepSet_iff.mpr fun i ↦ Fin.elim0 i, rfl⟩
        rw [hEq, Finset.card_singleton]
        rw [show ((0 : ℕ) : ℤ) + 1 - (0 : ℕ) = ((1 : ℕ) : ℤ) by ring, intChoose_natCast]
        decide
      | succ r =>
        have hEq : (Finset.univ : Finset (Finset (Fin 0))).filter
            (fun S ↦ IsPathIndepSet 0 S ∧ S.card = r + 1) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h
          have h0 : S = ∅ := by ext x; exact Fin.elim0 x
          rw [h0] at h
          simp at h
        rw [hEq, Finset.card_empty, intChoose_eq_zero_of_lt (by omega)]
    | 1 =>
      match r with
      | 0 =>
        have hEq : (Finset.univ : Finset (Finset (Fin 1))).filter
            (fun S ↦ IsPathIndepSet 1 S ∧ S.card = 0) = {∅} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact Finset.card_eq_zero.mp h.2
          · rintro rfl; exact ⟨isPathIndepSet_iff.mpr fun i _ hlt ↦ by omega, rfl⟩
        rw [hEq, Finset.card_singleton]
        rw [show ((1 : ℕ) : ℤ) + 1 - (0 : ℕ) = ((2 : ℕ) : ℤ) by ring, intChoose_natCast]
        decide
      | 1 =>
        have hEq : (Finset.univ : Finset (Finset (Fin 1))).filter
            (fun S ↦ IsPathIndepSet 1 S ∧ S.card = 1) = {{0}} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h.2
            fin_cases x; rfl
          · rintro rfl; exact ⟨isPathIndepSet_iff.mpr fun i _ hlt ↦ by omega, rfl⟩
        rw [hEq, Finset.card_singleton]
        rw [show ((1 : ℕ) : ℤ) + 1 - (1 : ℕ) = ((1 : ℕ) : ℤ) by ring, intChoose_natCast]
        decide
      | r + 2 =>
        have hEq : (Finset.univ : Finset (Finset (Fin 1))).filter
            (fun S ↦ IsPathIndepSet 1 S ∧ S.card = r + 2) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h
          have hle : S.card ≤ 1 := by simpa using Finset.card_le_univ S
          omega
        rw [hEq, Finset.card_empty, intChoose_eq_zero_of_lt (by omega)]
    | k + 2 =>
      cases r with
      | zero =>
        have hEq : (Finset.univ : Finset (Finset (Fin (k + 2)))).filter
            (fun S ↦ IsPathIndepSet (k + 2) S ∧ S.card = 0) = {∅} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact Finset.card_eq_zero.mp h.2
          · rintro rfl; exact ⟨isPathIndepSet_iff.mpr fun i hi ↦ by simp at hi, rfl⟩
        rw [hEq, Finset.card_singleton]
        have h1 : ((k + 2 : ℕ) : ℤ) + 1 - (0 : ℕ) = ((k + 3 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, intChoose_natCast, Nat.choose_zero_right]
      | succ r =>
        let All := (Finset.univ : Finset (Finset (Fin (k + 2)))).filter
          fun S ↦ IsPathIndepSet (k + 2) S ∧ S.card = r + 1
        let last : Fin (k + 2) := ⟨k + 1, by omega⟩
        let WithLast := All.filter (fun S ↦ last ∈ S)
        let NoLast := All.filter (fun S ↦ last ∉ S)
        have hsplit : All.card = WithLast.card + NoLast.card := by
          simpa [WithLast, NoLast] using
            (Finset.card_filter_add_card_filter_not (s := All) (p := fun S ↦ last ∈ S)).symm
        have hNoLast : NoLast.card =
            #{T : Finset (Fin (k + 1)) | IsPathIndepSet (k + 1) T ∧ T.card = r + 1} := by
          let emb := finCastLeEmb (a := k + 1) (b := k + 2) (by omega)
          symm
          refine Finset.card_bij (fun T _ ↦ T.map emb) ?_ ?_ ?_
          · intro T hT
            have hTi := isPathIndepSet_iff.mp (Finset.mem_filter.mp hT).2.1
            have hTc := (Finset.mem_filter.mp hT).2.2
            rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, isPathIndepSet_iff.mpr fun i hi hlt hnext ↦ ?_,
              by rw [Finset.card_map, hTc]⟩, ?_⟩
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
              obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hnext
              have hba : b.1 = a.1 + 1 := by
                have := congrArg Fin.val hbeq
                simpa [emb] using this
              exact hTi a ha (by omega)
                ((Fin.ext hba : b = (⟨a.1 + 1, by omega⟩ : Fin (k + 1))) ▸ hb)
            · intro hmem
              obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
              have := congrArg Fin.val ha
              simp only [emb, finCastLeEmb_val, last] at this
              omega
          · intro T₁ _ T₂ _ heq
            ext a; simpa [emb] using Finset.ext_iff.mp heq (emb a)
          · intro S hS
            obtain ⟨hSA, hnot⟩ := Finset.mem_filter.mp hS
            have hSi := isPathIndepSet_iff.mp (Finset.mem_filter.mp hSA).2.1
            have hSc := (Finset.mem_filter.mp hSA).2.2
            let T : Finset (Fin (k + 1)) := Finset.univ.filter fun a ↦ emb a ∈ S
            have hmap : T.map emb = S := by
              ext x
              simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ha
              · intro hx
                have hxne : x ≠ last := fun h ↦ hnot (h ▸ hx)
                have hxlt : x.1 < k + 1 := by
                  have hne : x.1 ≠ k + 1 := fun h ↦ hxne (Fin.ext h)
                  omega
                have heq : emb ⟨x.1, hxlt⟩ = x := Fin.ext rfl
                exact ⟨⟨x.1, hxlt⟩, heq.symm ▸ hx, heq⟩
            refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPathIndepSet_iff.mpr
              fun a ha hlt hnext ↦ ?_, by rw [← Finset.card_map emb, hmap, hSc]⟩, hmap⟩
            exact hSi (emb a) (Finset.mem_filter.mp ha).2
              (by simp only [emb, finCastLeEmb_val]; omega) (Finset.mem_filter.mp hnext).2
        have hWithLast : WithLast.card =
            #{T : Finset (Fin k) | IsPathIndepSet k T ∧ T.card = r} := by
          let emb := finCastLeEmb (a := k) (b := k + 2) (by omega)
          symm
          refine Finset.card_bij (fun T _ ↦ insert last (T.map emb)) ?_ ?_ ?_
          · intro T hT
            have hTi := isPathIndepSet_iff.mp (Finset.mem_filter.mp hT).2.1
            have hTc := (Finset.mem_filter.mp hT).2.2
            have hnot : last ∉ T.map emb := by
              intro hmem
              obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
              have := congrArg Fin.val ha
              simp only [emb, finCastLeEmb_val, last] at this
              omega
            rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, isPathIndepSet_iff.mpr fun i hi hlt hnext ↦ ?_,
              by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hTc]⟩,
              Finset.mem_insert_self _ _⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · simp [last] at hlt
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi'
              rcases Finset.mem_insert.mp hnext with hEq | hnext'
              · have := congrArg Fin.val hEq
                simp only [emb, finCastLeEmb_val, last] at this
                omega
              · obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hnext'
                have hba : b.1 = a.1 + 1 := by
                  have := congrArg Fin.val hbeq
                  simpa [emb] using this
                exact hTi a ha (by omega)
                  ((Fin.ext hba : b = (⟨a.1 + 1, by omega⟩ : Fin k)) ▸ hb)
          · intro T₁ _ T₂ _ heq
            ext a
            have hne : emb a ≠ last := by
              intro h
              have := congrArg Fin.val h
              simp only [emb, finCastLeEmb_val, last] at this
              omega
            simpa [hne, emb] using Finset.ext_iff.mp heq (emb a)
          · intro S hS
            obtain ⟨hSA, hmem⟩ := Finset.mem_filter.mp hS
            have hSi := isPathIndepSet_iff.mp (Finset.mem_filter.mp hSA).2.1
            have hSc := (Finset.mem_filter.mp hSA).2.2
            have hprev : (⟨k, by omega⟩ : Fin (k + 2)) ∉ S := fun hk ↦
              hSi ⟨k, by omega⟩ hk (by dsimp only; omega) hmem
            let T : Finset (Fin k) := Finset.univ.filter fun a ↦ emb a ∈ S
            have hmap : insert last (T.map emb) = S := by
              ext x
              simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · rintro (rfl | ⟨a, ha, rfl⟩)
                · exact hmem
                · exact ha
              · intro hx
                by_cases hxl : x = last
                · exact Or.inl hxl
                · right
                  have hxne1 : x.1 ≠ k + 1 := fun h ↦ hxl (Fin.ext h)
                  have hxne2 : x.1 ≠ k := fun h ↦ hprev ((Fin.ext h : x = ⟨k, by omega⟩) ▸ hx)
                  have heq : emb ⟨x.1, by omega⟩ = x := Fin.ext rfl
                  exact ⟨⟨x.1, by omega⟩, heq.symm ▸ hx, heq⟩
            have hnot : last ∉ T.map emb := by
              intro hm
              obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hm
              have := congrArg Fin.val ha
              simp only [emb, finCastLeEmb_val, last] at this
              omega
            have hTc : T.card = r := by
              have hcard_eq : (insert last (T.map emb)).card = r + 1 := hmap ▸ hSc
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hcard_eq
              omega
            refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPathIndepSet_iff.mpr
              fun a ha hlt hnext ↦ ?_, hTc⟩, hmap⟩
            exact hSi (emb a) (Finset.mem_filter.mp ha).2
              (by simp only [emb, finCastLeEmb_val]; omega) (Finset.mem_filter.mp hnext).2
        change All.card = intChoose (((k + 2 : ℕ) : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ)
        rw [hsplit, hWithLast, hNoLast, ih k (by omega) r, ih (k + 1) (by omega) (r + 1)]
        have hu1 : ((k + 1 : ℕ) : ℤ) + 1 - ((r + 1 : ℕ) : ℤ) = (k : ℤ) + 1 - (r : ℤ) := by
          push_cast; ring
        have hu2 : ((k + 2 : ℕ) : ℤ) + 1 - ((r + 1 : ℕ) : ℤ) = ((k : ℤ) + 1 - (r : ℤ)) + 1 := by
          push_cast; ring
        rw [hu1, hu2]
        exact intChoose_pascal

/-- When an independent set `S` on $P_m$ ($m \ge 1$) contains neither endpoint `0` nor `m - 1`,
the complement has exactly `S.card + 1` maximal contiguous blocks. -/
private lemma complBlockCount_eq_card_add_one_of_zero_zero {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin m)} (hS : IsPathIndepSet m S)
    (h0 : (⟨0, by omega⟩ : Fin m) ∉ S) (hlast : (⟨m - 1, by omega⟩ : Fin m) ∉ S) :
    complBlockCount m S = S.card + 1 := by
  rw [complBlockCount_eq_card_starts]
  have hS_lt : ∀ j ∈ S, j.1 + 1 < m := by
    intro j hj
    have hne : j.1 ≠ m - 1 := fun h ↦ hlast ((Fin.ext h : j = ⟨m - 1, by omega⟩) ▸ hj)
    omega
  let f : Fin m → Fin m := fun j ↦ if h : j.1 + 1 < m then ⟨j.1 + 1, h⟩ else j
  have hEq : complBlockStarts m S = insert ⟨0, by omega⟩ (S.image f) := by
    ext i
    simp only [mem_complBlockStarts_iff, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hi, hi0 | ⟨hpos, hprev⟩⟩
      · exact Or.inl (Fin.ext hi0)
      · right
        refine ⟨⟨i.1 - 1, by omega⟩, hprev, ?_⟩
        have hlt : (⟨i.1 - 1, by omega⟩ : Fin m).1 + 1 < m := by dsimp only; omega
        simp only [f, hlt, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨h0, Or.inl rfl⟩
      · have hlt := hS_lt j hj
        simp only [f, hlt, ↓reduceDIte]
        refine ⟨isPathIndepSet_iff.mp hS j hj hlt, Or.inr ⟨by omega, ?_⟩⟩
        convert hj using 1
        exact Fin.ext (by dsimp only; omega)
  have hnot0 : (⟨0, by omega⟩ : Fin m) ∉ S.image f := by
    intro hmem
    obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp hmem
    have hlt := hS_lt j hj
    simp only [f, hlt, ↓reduceDIte, Fin.ext_iff] at hfj
    omega
  have hf_inj : Set.InjOn f (S : Set (Fin m)) := by
    intro a ha b hb hab
    have ha' := hS_lt a ha
    have hb' := hS_lt b hb
    simp only [f, ha', hb', ↓reduceDIte, Fin.ext_iff] at hab
    exact Fin.ext (by omega)
  rw [hEq, Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injOn hf_inj]

/-- Count of `(0, 0)`-endpoint independent sets on $P_m$ with `t` complement blocks. -/
private lemma card_zero_zero_indep {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) :
    #{S : Finset (Fin m) | IsPathIndepSet m S ∧ complBlockCount m S = t ∧
        (⟨0, by omega⟩ : Fin m) ∉ S ∧ (⟨m - 1, by omega⟩ : Fin m) ∉ S} =
      intChoose ((m : ℤ) - t) ((t : ℤ) - 1) := by
  by_cases hm2 : m ≤ 2
  · have hEq : (Finset.univ : Finset (Finset (Fin m))).filter
        (fun S ↦ IsPathIndepSet m S ∧ complBlockCount m S = t ∧
          (⟨0, by omega⟩ : Fin m) ∉ S ∧ (⟨m - 1, by omega⟩ : Fin m) ∉ S) =
        if t = 1 then {∅} else ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hSempty : ∀ S : Finset (Fin m),
          (⟨0, by omega⟩ : Fin m) ∉ S → (⟨m - 1, by omega⟩ : Fin m) ∉ S → S = ∅ := by
        intro S h0 hlast
        ext x
        simp only [Finset.notMem_empty, iff_false]
        have hx : x.1 = 0 ∨ x.1 = m - 1 := by omega
        rcases hx with hx0 | hxm
        · exact (Fin.ext hx0 : x = ⟨0, by omega⟩) ▸ h0
        · exact (Fin.ext hxm : x = ⟨m - 1, by omega⟩) ▸ hlast
      split_ifs with ht1
      · subst ht1
        simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨_, _, h0, hlast⟩; exact hSempty S h0 hlast
        · rintro rfl
          have hI : IsPathIndepSet m ∅ := isPathIndepSet_iff.mpr fun _ hi ↦ by simp at hi
          refine ⟨hI, ?_, by simp, by simp⟩
          rw [complBlockCount_eq_card_add_one_of_zero_zero hm hI (by simp) (by simp)]
          simp
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨hI, hcnt, h0, hlast⟩
        have hE := hSempty S h0 hlast
        subst hE
        rw [complBlockCount_eq_card_add_one_of_zero_zero hm hI (by simp) (by simp)] at hcnt
        simp at hcnt
        exact ht1 hcnt.symm
    rw [hEq]
    split_ifs with ht1
    · subst ht1
      rw [Finset.card_singleton]
      have h1 : (m : ℤ) - (1 : ℕ) = ((m - 1 : ℕ) : ℤ) := by omega
      have h2 : ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) := by omega
      rw [h1, h2, intChoose_natCast, Nat.choose_zero_right]
    · rw [Finset.card_empty, intChoose_eq_zero_of_lt (by omega)]
  · have hm3 : 3 ≤ m := by omega
    have hst := card_pathIndepSets_of_card_eq (m - 2) (t - 1)
    have hcast1 : ((m - 2 : ℕ) : ℤ) + 1 - ((t - 1 : ℕ) : ℤ) = (m : ℤ) - t := by omega
    have hcast2 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    rw [hcast1, hcast2] at hst
    rw [← hst]
    let emb := finShiftOneEmb (a := m - 2) (b := m) (by omega)
    symm
    refine Finset.card_bij (fun T _ ↦ T.map emb) ?_ ?_ ?_
    · intro T hT
      have hTi := isPathIndepSet_iff.mp (Finset.mem_filter.mp hT).2.1
      have hTc := (Finset.mem_filter.mp hT).2.2
      have h0 : (⟨0, by omega⟩ : Fin m) ∉ T.map emb := by
        intro hmem; obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
        have := congrArg Fin.val ha; simp only [emb, finShiftOneEmb_val] at this; omega
      have hlast : (⟨m - 1, by omega⟩ : Fin m) ∉ T.map emb := by
        intro hmem; obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
        have := congrArg Fin.val ha; simp only [emb, finShiftOneEmb_val] at this; omega
      have hInd : IsPathIndepSet m (T.map emb) := by
        rw [isPathIndepSet_iff]
        intro i hi hlt hnext
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hnext
        have hba : b.1 = a.1 + 1 := by
          have := congrArg Fin.val hbeq; simp only [emb, finShiftOneEmb_val] at this; omega
        exact hTi a ha (by omega)
          ((Fin.ext hba : b = (⟨a.1 + 1, by omega⟩ : Fin (m - 2))) ▸ hb)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hInd, ?_, h0, hlast⟩
      rw [complBlockCount_eq_card_add_one_of_zero_zero hm hInd h0 hlast, Finset.card_map, hTc]
      omega
    · intro T₁ _ T₂ _ heq
      ext a; simpa [emb] using Finset.ext_iff.mp heq (emb a)
    · intro S hS
      obtain ⟨_, hInd, hcnt, h0, hlast⟩ := Finset.mem_filter.mp hS
      let T : Finset (Fin (m - 2)) := Finset.univ.filter fun a ↦ emb a ∈ S
      have hmap : T.map emb = S := by
        ext x
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hx
          have hx0 : x.1 ≠ 0 := fun h ↦ h0 ((Fin.ext h : x = ⟨0, by omega⟩) ▸ hx)
          have hxm : x.1 ≠ m - 1 := fun h ↦ hlast ((Fin.ext h : x = ⟨m - 1, by omega⟩) ▸ hx)
          have heq : emb ⟨x.1 - 1, by omega⟩ = x := Fin.ext (by simp [emb]; omega)
          exact ⟨⟨x.1 - 1, by omega⟩, heq.symm ▸ hx, heq⟩
      have hTc : T.card = t - 1 := by
        have h1 := complBlockCount_eq_card_add_one_of_zero_zero hm hInd h0 hlast
        have hScard : S.card = T.card := by rw [← hmap, Finset.card_map]
        omega
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPathIndepSet_iff.mpr
        fun a ha hlt hnext ↦ ?_, hTc⟩, hmap⟩
      exact isPathIndepSet_iff.mp hInd (emb a) (Finset.mem_filter.mp ha).2
        (by simp [emb]; omega) (Finset.mem_filter.mp hnext).2

/-- Deleting the initial vertex `0 ∈ S` preserves `complBlockCount`. -/
private lemma complBlockCount_shift_left {m : ℕ} (hm : 2 ≤ m) (T : Finset (Fin (m - 1))) :
    complBlockCount m
        (insert ⟨0, by omega⟩ (T.map (finShiftOneEmb (a := m - 1) (b := m) (by omega)))) =
      complBlockCount (m - 1) T := by
  let emb := finShiftOneEmb (a := m - 1) (b := m) (by omega)
  rw [complBlockCount_eq_card_starts, complBlockCount_eq_card_starts]
  symm
  refine Finset.card_bij (fun a _ ↦ emb a) ?_ (fun _ _ _ _ h ↦ emb.injective h) ?_
  · intro a ha
    obtain ⟨haT, haStart⟩ := mem_complBlockStarts_iff.mp ha
    rw [mem_complBlockStarts_iff]
    refine ⟨?_, Or.inr ⟨by simp only [emb, finShiftOneEmb_val]; omega, ?_⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
      refine ⟨fun h ↦ by
          have := congrArg Fin.val h
          simp only [emb, finShiftOneEmb_val] at this
          omega,
        fun b hb heq ↦ haT (emb.injective heq ▸ hb)⟩
    · rw [Finset.mem_insert]
      rcases haStart with ha0 | ⟨hpos, hprev⟩
      · left
        exact Fin.ext (by simp only [emb, finShiftOneEmb_val]; omega)
      · right
        exact Finset.mem_map.mpr ⟨⟨a.1 - 1, by omega⟩, hprev,
          Fin.ext (by simp only [emb, finShiftOneEmb_val]; omega)⟩
  · intro i hi
    obtain ⟨hiS, hiStart⟩ := mem_complBlockStarts_iff.mp hi
    have hi0 : i.1 ≠ 0 := fun h ↦
      hiS ((Fin.ext h : i = ⟨0, by omega⟩) ▸ Finset.mem_insert_self _ _)
    let a : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
    have ha_eq : emb a = i := Fin.ext (by simp only [emb, finShiftOneEmb_val, a]; omega)
    have haT : a ∉ T := fun ha ↦ hiS (Finset.mem_insert_of_mem
      (Finset.mem_map.mpr ⟨a, ha, ha_eq⟩))
    refine ⟨a, mem_complBlockStarts_iff.mpr ⟨haT, ?_⟩, ha_eq⟩
    by_cases ha0 : a.1 = 0
    · exact Or.inl ha0
    · right
      rcases hiStart with h0' | ⟨_, hprev⟩
      · omega
      · refine ⟨by omega, ?_⟩
        rcases Finset.mem_insert.mp hprev with hEq | hmap
        · have := congrArg Fin.val hEq; dsimp only [a] at ha0 this; omega
        · obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hmap
          have hba : b = ⟨a.1 - 1, by omega⟩ := Fin.ext (by
            have := congrArg Fin.val hbeq
            simp only [finShiftOneEmb_val, a] at this ⊢
            omega)
          exact hba ▸ hb

/-- Deleting the final vertex `m - 1 ∈ S` preserves `complBlockCount`. -/
private lemma complBlockCount_shift_right {m : ℕ} (hm : 2 ≤ m) (T : Finset (Fin (m - 1))) :
    complBlockCount m
        (insert ⟨m - 1, by omega⟩ (T.map (finCastLeEmb (a := m - 1) (b := m) (by omega)))) =
      complBlockCount (m - 1) T := by
  let emb := finCastLeEmb (a := m - 1) (b := m) (by omega)
  rw [complBlockCount_eq_card_starts, complBlockCount_eq_card_starts]
  symm
  refine Finset.card_bij (fun a _ ↦ emb a) ?_ (fun _ _ _ _ h ↦ emb.injective h) ?_
  · intro a ha
    obtain ⟨haT, haStart⟩ := mem_complBlockStarts_iff.mp ha
    rw [mem_complBlockStarts_iff]
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
      refine ⟨fun h ↦ by
          have := congrArg Fin.val h
          simp only [emb, finCastLeEmb_val] at this
          omega,
        fun b hb heq ↦ haT (emb.injective heq ▸ hb)⟩
    · rcases haStart with ha0 | ⟨hpos, hprev⟩
      · exact Or.inl ha0
      · exact Or.inr ⟨hpos, Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨⟨a.1 - 1, by omega⟩, hprev,
            Fin.ext (by simp only [emb, finCastLeEmb_val])⟩)⟩
  · intro i hi
    obtain ⟨hiS, hiStart⟩ := mem_complBlockStarts_iff.mp hi
    have him : i.1 ≠ m - 1 := fun h ↦
      hiS ((Fin.ext h : i = ⟨m - 1, by omega⟩) ▸ Finset.mem_insert_self _ _)
    let a : Fin (m - 1) := ⟨i.1, by omega⟩
    have ha_eq : emb a = i := Fin.ext rfl
    have haT : a ∉ T := fun ha ↦ hiS (Finset.mem_insert_of_mem
      (Finset.mem_map.mpr ⟨a, ha, ha_eq⟩))
    refine ⟨a, mem_complBlockStarts_iff.mpr ⟨haT, ?_⟩, ha_eq⟩
    rcases hiStart with h0 | ⟨hpos, hprev⟩
    · exact Or.inl h0
    · right
      refine ⟨hpos, ?_⟩
      rcases Finset.mem_insert.mp hprev with hEq | hmap
      · have := congrArg Fin.val hEq; dsimp only at this; omega
      · obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hmap
        have hba : b = ⟨a.1 - 1, by omega⟩ := Fin.ext (by
          have := congrArg Fin.val hbeq
          simp only [finCastLeEmb_val, a] at this ⊢
          omega)
        exact hba ▸ hb

/-- **Lemma 6 (Independent Set Block Counting)** (`lem:binary_encoding`, `main.tex:260–266`):
for integers `1 ≤ m` and `1 ≤ t ≤ m`, the number of independent sets on $P_m$ whose complement
has exactly `t` maximal contiguous blocks equals $a_{m,t}$ (`fanBlockCount m t`). -/
theorem card_pathIndepSets_complBlockCount_eq {m t : ℕ} (hm : 1 ≤ m) (ht1 : 1 ≤ t) :
    #{S : Finset (Fin m) | IsPathIndepSet m S ∧ complBlockCount m S = t} = fanBlockCount m t := by
  let All := (Finset.univ : Finset (Finset (Fin m))).filter
    fun S ↦ IsPathIndepSet m S ∧ complBlockCount m S = t
  let v0 : Fin m := ⟨0, by omega⟩
  let vL : Fin m := ⟨m - 1, by omega⟩
  let C00 := All.filter fun S ↦ v0 ∉ S ∧ vL ∉ S
  let C01 := All.filter fun S ↦ v0 ∉ S ∧ vL ∈ S
  let C10 := All.filter fun S ↦ v0 ∈ S ∧ vL ∉ S
  let C11 := All.filter fun S ↦ v0 ∈ S ∧ vL ∈ S
  have hsplit : All.card = C00.card + C01.card + C10.card + C11.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := All) (p := fun S ↦ v0 ∈ S)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := All.filter fun S ↦ v0 ∉ S) (p := fun S ↦ vL ∈ S)
    have h3 := Finset.card_filter_add_card_filter_not
      (s := All.filter fun S ↦ v0 ∈ S) (p := fun S ↦ vL ∈ S)
    have e00 : (All.filter fun S ↦ v0 ∉ S).filter (fun S ↦ vL ∉ S) = C00 := by
      ext S; simp [C00, and_assoc]
    have e01 : (All.filter fun S ↦ v0 ∉ S).filter (fun S ↦ vL ∈ S) = C01 := by
      ext S; simp [C01, and_assoc]
    have e10 : (All.filter fun S ↦ v0 ∈ S).filter (fun S ↦ vL ∉ S) = C10 := by
      ext S; simp [C10, and_assoc]
    have e11 : (All.filter fun S ↦ v0 ∈ S).filter (fun S ↦ vL ∈ S) = C11 := by
      ext S; simp [C11, and_assoc]
    rw [e01, e00] at h2
    rw [e11, e10] at h3
    omega
  have hC00 : C00.card = intChoose ((m : ℤ) - t) ((t : ℤ) - 1) := by
    have hEq : C00 = (Finset.univ : Finset (Finset (Fin m))).filter
        (fun S ↦ IsPathIndepSet m S ∧ complBlockCount m S = t ∧ v0 ∉ S ∧ vL ∉ S) := by
      ext S; simp [C00, All, and_assoc]
    rw [hEq]
    exact card_zero_zero_indep hm ht1
  have hC01 : C01.card = intChoose ((m : ℤ) - t - 1) ((t : ℤ) - 1) := by
    by_cases hm2 : m < 2
    · have hempty : C01 = ∅ := by
        ext S
        simp only [C01, All, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨_, h0, hL⟩
        have hEq : v0 = vL := Fin.ext (by simp [v0, vL]; omega)
        exact h0 (hEq ▸ hL)
      rw [hempty, Finset.card_empty, intChoose_eq_zero_of_lt (by omega)]
    · have hm2' : 2 ≤ m := by omega
      have htarget := card_zero_zero_indep (m := m - 1) (t := t) (by omega) ht1
      have hcast : ((m - 1 : ℕ) : ℤ) - t = (m : ℤ) - t - 1 := by omega
      rw [hcast] at htarget
      rw [← htarget]
      let emb := finCastLeEmb (a := m - 1) (b := m) (by omega)
      symm
      refine Finset.card_bij (fun T _ ↦ insert vL (T.map emb)) ?_ ?_ ?_
      · intro T hT
        obtain ⟨_, hTi, hTc, h0T, hLT⟩ := Finset.mem_filter.mp hT
        have hInd : IsPathIndepSet m (insert vL (T.map emb)) := by
          rw [isPathIndepSet_iff]
          intro i hi hlt hnext
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · dsimp only [vL] at hlt; omega
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi'
            rcases Finset.mem_insert.mp hnext with hEq | hnext'
            · have ha_last : a = ⟨m - 2, by omega⟩ := Fin.ext (by
                have := congrArg Fin.val hEq
                simp only [emb, finCastLeEmb_val, vL] at this ⊢
                omega)
              exact hLT (ha_last ▸ ha)
            · obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hnext'
              have hba_val : b.1 = a.1 + 1 := by
                have := congrArg Fin.val hbeq
                simp only [emb, finCastLeEmb_val] at this
                omega
              have hba : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hba_val
              exact isPathIndepSet_iff.mp hTi a ha (by omega) (hba ▸ hb)
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hInd, ?_⟩, ?_, Finset.mem_insert_self _ _⟩
        · exact (complBlockCount_shift_right hm2' T).trans hTc
        · simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
          refine ⟨by intro h; have := congrArg Fin.val h; dsimp only [v0, vL] at this; omega,
            fun a ha hEq ↦ by
              have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by
                have := congrArg Fin.val hEq
                simp only [emb, finCastLeEmb_val, v0] at this
                exact this)
              exact h0T (ha0 ▸ ha)⟩
      · intro T₁ _ T₂ _ heq
        ext a
        have hne : emb a ≠ vL := by
          intro h; have := congrArg Fin.val h; simp only [emb, finCastLeEmb_val, vL] at this; omega
        simpa [hne, emb] using Finset.ext_iff.mp heq (emb a)
      · intro S hS
        obtain ⟨hSAll, h0S, hLS⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, hSi, hSc⟩ := Finset.mem_filter.mp hSAll
        have hprev : (⟨m - 2, by omega⟩ : Fin m) ∉ S := fun hp ↦
          isPathIndepSet_iff.mp hSi ⟨m - 2, by omega⟩ hp (by dsimp only; omega)
            ((Fin.ext (by dsimp only [vL]; omega) :
              (⟨(⟨m - 2, by omega⟩ : Fin m).1 + 1, by dsimp only; omega⟩ : Fin m) = vL) ▸ hLS)
        let T : Finset (Fin (m - 1)) := Finset.univ.filter fun a ↦ emb a ∈ S
        have hmap : insert vL (T.map emb) = S := by
          ext x
          simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨a, ha, rfl⟩)
            · exact hLS
            · exact ha
          · intro hx
            by_cases hxl : x = vL
            · exact Or.inl hxl
            · right
              have hxne : x.1 ≠ m - 1 := fun h ↦ hxl (Fin.ext h)
              have heq : emb ⟨x.1, by omega⟩ = x := Fin.ext rfl
              exact ⟨⟨x.1, by omega⟩, heq.symm ▸ hx, heq⟩
        have hLT : (⟨m - 2, by omega⟩ : Fin (m - 1)) ∉ T := by
          intro hmem
          have hSmem : emb ⟨m - 2, by omega⟩ ∈ S := (Finset.mem_filter.mp hmem).2
          have heq : emb ⟨m - 2, by omega⟩ = ⟨m - 2, by omega⟩ := Fin.ext rfl
          exact hprev (heq ▸ hSmem)
        have h0T : (⟨0, by omega⟩ : Fin (m - 1)) ∉ T := by
          intro hmem
          have hSmem : emb ⟨0, by omega⟩ ∈ S := (Finset.mem_filter.mp hmem).2
          have heq : emb ⟨0, by omega⟩ = v0 := Fin.ext rfl
          exact h0S (heq ▸ hSmem)
        have hTc : complBlockCount (m - 1) T = t := by
          have hsh := complBlockCount_shift_right hm2' T
          rw [show insert (⟨m - 1, by omega⟩ : Fin m)
              (T.map (finCastLeEmb (a := m - 1) (b := m) (by omega))) = S from hmap, hSc] at hsh
          exact hsh.symm
        refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPathIndepSet_iff.mpr
          fun a ha hlt hnext ↦ ?_, hTc, h0T, hLT⟩, hmap⟩
        exact isPathIndepSet_iff.mp hSi (emb a) (Finset.mem_filter.mp ha).2
          (by simp [emb]; omega) (Finset.mem_filter.mp hnext).2
  have hC10 : C10.card = intChoose ((m : ℤ) - t - 1) ((t : ℤ) - 1) := by
    by_cases hm2 : m < 2
    · have hempty : C10 = ∅ := by
        ext S
        simp only [C10, All, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨_, h0, hL⟩
        have hEq : v0 = vL := Fin.ext (by simp [v0, vL]; omega)
        exact hL (hEq ▸ h0)
      rw [hempty, Finset.card_empty, intChoose_eq_zero_of_lt (by omega)]
    · have hm2' : 2 ≤ m := by omega
      have htarget := card_zero_zero_indep (m := m - 1) (t := t) (by omega) ht1
      have hcast : ((m - 1 : ℕ) : ℤ) - t = (m : ℤ) - t - 1 := by omega
      rw [hcast] at htarget
      rw [← htarget]
      let emb := finShiftOneEmb (a := m - 1) (b := m) (by omega)
      symm
      refine Finset.card_bij (fun T _ ↦ insert v0 (T.map emb)) ?_ ?_ ?_
      · intro T hT
        obtain ⟨_, hTi, hTc, h0T, hLT⟩ := Finset.mem_filter.mp hT
        have hInd : IsPathIndepSet m (insert v0 (T.map emb)) := by
          rw [isPathIndepSet_iff]
          intro i hi hlt hnext
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · rcases Finset.mem_insert.mp hnext with hEq | hnext'
            · have := congrArg Fin.val hEq; dsimp only [v0] at this; omega
            · obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hnext'
              have hb0 : b = ⟨0, by omega⟩ := Fin.ext (by
                have := congrArg Fin.val hbeq
                simp only [emb, finShiftOneEmb_val, v0] at this ⊢
                omega)
              exact h0T (hb0 ▸ hb)
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi'
            rcases Finset.mem_insert.mp hnext with hEq | hnext'
            · have := congrArg Fin.val hEq
              simp only [emb, finShiftOneEmb_val, v0] at this
              omega
            · obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hnext'
              have hba_val : b.1 = a.1 + 1 := by
                have := congrArg Fin.val hbeq
                simp only [emb, finShiftOneEmb_val] at this
                omega
              have hba : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hba_val
              exact isPathIndepSet_iff.mp hTi a ha (by omega) (hba ▸ hb)
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hInd, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
        · exact (complBlockCount_shift_left hm2' T).trans hTc
        · simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
          refine ⟨by intro h; have := congrArg Fin.val h; dsimp only [v0, vL] at this; omega,
            fun a ha hEq ↦ by
              have haL : a = ⟨m - 2, by omega⟩ := Fin.ext (by
                have := congrArg Fin.val hEq
                simp only [emb, finShiftOneEmb_val, vL] at this ⊢
                omega)
              exact hLT (haL ▸ ha)⟩
      · intro T₁ _ T₂ _ heq
        ext a
        have hne : emb a ≠ v0 := by
          intro h; have := congrArg Fin.val h
          simp only [emb, finShiftOneEmb_val, v0] at this; omega
        simpa [hne, emb] using Finset.ext_iff.mp heq (emb a)
      · intro S hS
        obtain ⟨hSAll, h0S, hLS⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, hSi, hSc⟩ := Finset.mem_filter.mp hSAll
        have hnext0 : (⟨1, by omega⟩ : Fin m) ∉ S :=
          isPathIndepSet_iff.mp hSi v0 h0S (by dsimp only [v0]; omega)
        let T : Finset (Fin (m - 1)) := Finset.univ.filter fun a ↦ emb a ∈ S
        have hmap : insert v0 (T.map emb) = S := by
          ext x
          simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨a, ha, rfl⟩)
            · exact h0S
            · exact ha
          · intro hx
            by_cases hx0 : x = v0
            · exact Or.inl hx0
            · right
              have hxne : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
              have heq : emb ⟨x.1 - 1, by omega⟩ = x := Fin.ext (by simp [emb]; omega)
              exact ⟨⟨x.1 - 1, by omega⟩, heq.symm ▸ hx, heq⟩
        have h0T : (⟨0, by omega⟩ : Fin (m - 1)) ∉ T := by
          intro hmem
          have hSmem : emb ⟨0, by omega⟩ ∈ S := (Finset.mem_filter.mp hmem).2
          have heq : emb ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [emb])
          exact hnext0 (heq ▸ hSmem)
        have hLT : (⟨m - 2, by omega⟩ : Fin (m - 1)) ∉ T := by
          intro hm'
          have hmem : emb ⟨m - 2, by omega⟩ ∈ S := (Finset.mem_filter.mp hm').2
          have hEq : emb ⟨m - 2, by omega⟩ = vL := Fin.ext (by simp [emb, vL]; omega)
          exact hLS (hEq ▸ hmem)
        have hTc : complBlockCount (m - 1) T = t := by
          have hsh := complBlockCount_shift_left hm2' T
          rw [show insert (⟨0, by omega⟩ : Fin m)
              (T.map (finShiftOneEmb (a := m - 1) (b := m) (by omega))) = S from hmap, hSc] at hsh
          exact hsh.symm
        refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPathIndepSet_iff.mpr
          fun a ha hlt hnext ↦ ?_, hTc, h0T, hLT⟩, hmap⟩
        exact isPathIndepSet_iff.mp hSi (emb a) (Finset.mem_filter.mp ha).2
          (by simp [emb]; omega) (Finset.mem_filter.mp hnext).2
  have hC11 : C11.card = intChoose ((m : ℤ) - t - 2) ((t : ℤ) - 1) := by
    by_cases hm3 : m < 3
    · have hempty : C11 = ∅ := by
        ext S
        simp only [C11, All, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨⟨hSi, hSc⟩, h0S, hLS⟩
        have hpos : 0 < (complBlockStarts m S).card := by
          rw [← complBlockCount_eq_card_starts, hSc]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hxnot : x ∉ S := (mem_complBlockStarts_iff.mp hx).1
        have : x.1 = 0 ∨ x.1 = m - 1 := by omega
        rcases this with h0 | hL
        · exact hxnot ((Fin.ext h0 : x = v0) ▸ h0S)
        · exact hxnot ((Fin.ext hL : x = vL) ▸ hLS)
      rw [hempty, Finset.card_empty, intChoose_eq_zero_of_lt (by omega)]
    · have hm3' : 3 ≤ m := by omega
      have htarget := card_zero_zero_indep (m := m - 2) (t := t) (by omega) ht1
      have hcast : ((m - 2 : ℕ) : ℤ) - t = (m : ℤ) - t - 2 := by omega
      rw [hcast] at htarget
      rw [← htarget]
      let emb := finShiftOneEmb (a := m - 2) (b := m) (by omega)
      let embL := finShiftOneEmb (a := m - 2) (b := m - 1) (by omega)
      let embR := finCastLeEmb (a := m - 1) (b := m) (by omega)
      have hcomp : ∀ T : Finset (Fin (m - 2)),
          insert vL ((insert (⟨0, by omega⟩ : Fin (m - 1)) (T.map embL)).map embR) =
            insert v0 (insert vL (T.map emb)) := by
        intro T
        ext x
        simp only [Finset.mem_insert, Finset.mem_map]
        constructor
        · rintro (rfl | ⟨y, rfl | ⟨a, ha, rfl⟩, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Fin.ext rfl)
          · exact Or.inr (Or.inr ⟨a, ha, Fin.ext rfl⟩)
        · rintro (rfl | rfl | ⟨a, ha, rfl⟩)
          · exact Or.inr ⟨⟨0, by omega⟩, Or.inl rfl, Fin.ext rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨embL a, Or.inr ⟨a, ha, rfl⟩, Fin.ext rfl⟩
      symm
      refine Finset.card_bij (fun T _ ↦ insert v0 (insert vL (T.map emb))) ?_ ?_ ?_
      · intro T hT
        obtain ⟨_, hTi, hTc, h0T, hLT⟩ := Finset.mem_filter.mp hT
        have hInd : IsPathIndepSet m (insert v0 (insert vL (T.map emb))) := by
          rw [isPathIndepSet_iff]
          intro i hi hlt hnext
          rcases Finset.mem_insert.mp hi with rfl | hi1
          · rcases Finset.mem_insert.mp hnext with h1 | h2
            · have := congrArg Fin.val h1; dsimp only [v0] at this; omega
            · rcases Finset.mem_insert.mp h2 with h3 | h4
              · have := congrArg Fin.val h3; dsimp only [v0, vL] at this; omega
              · obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp h4
                have hb0 : b = ⟨0, by omega⟩ := Fin.ext (by
                  have := congrArg Fin.val hbeq
                  simp only [emb, finShiftOneEmb_val, v0] at this ⊢
                  omega)
                exact h0T (hb0 ▸ hb)
          · rcases Finset.mem_insert.mp hi1 with rfl | hi2
            · dsimp only [vL] at hlt; omega
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi2
              rcases Finset.mem_insert.mp hnext with h1 | h2
              · have := congrArg Fin.val h1
                simp only [emb, finShiftOneEmb_val, v0] at this
                omega
              · rcases Finset.mem_insert.mp h2 with h3 | h4
                · have haL : a = ⟨m - 3, by omega⟩ := Fin.ext (by
                    have := congrArg Fin.val h3
                    simp only [emb, finShiftOneEmb_val, vL] at this ⊢
                    omega)
                  exact hLT (haL ▸ ha)
                · obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp h4
                  have hba_val : b.1 = a.1 + 1 := by
                    have := congrArg Fin.val hbeq
                    simp only [emb, finShiftOneEmb_val] at this
                    omega
                  have hba : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hba_val
                  exact isPathIndepSet_iff.mp hTi a ha (by omega) (hba ▸ hb)
        have hstep1 : complBlockCount (m - 1)
            (insert (⟨0, by omega⟩ : Fin (m - 1)) (T.map embL)) = t :=
          (complBlockCount_shift_left (m := m - 1) (by omega) T).trans hTc
        have hstep2 : complBlockCount m (insert v0 (insert vL (T.map emb))) = t := by
          rw [← hcomp T]
          exact (complBlockCount_shift_right (m := m) (by omega) _).trans hstep1
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hInd, hstep2⟩, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · intro T₁ _ T₂ _ heq
        ext a
        have hne0 : emb a ≠ v0 := by
          intro h; have := congrArg Fin.val h
          simp only [emb, finShiftOneEmb_val, v0] at this; omega
        have hneL : emb a ≠ vL := by
          intro h; have := congrArg Fin.val h
          simp only [emb, finShiftOneEmb_val, vL] at this; omega
        simpa [hne0, hneL, emb] using Finset.ext_iff.mp heq (emb a)
      · intro S hS
        obtain ⟨hSAll, h0S, hLS⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, hSi, hSc⟩ := Finset.mem_filter.mp hSAll
        have hnext0 : (⟨1, by omega⟩ : Fin m) ∉ S :=
          isPathIndepSet_iff.mp hSi v0 h0S (by dsimp only [v0]; omega)
        have hprevL : (⟨m - 2, by omega⟩ : Fin m) ∉ S := fun hp ↦
          isPathIndepSet_iff.mp hSi ⟨m - 2, by omega⟩ hp (by dsimp only; omega)
            ((Fin.ext (by dsimp only [vL]; omega) :
              (⟨(⟨m - 2, by omega⟩ : Fin m).1 + 1, by dsimp only; omega⟩ : Fin m) = vL) ▸ hLS)
        let T : Finset (Fin (m - 2)) := Finset.univ.filter fun a ↦ emb a ∈ S
        have hmap : insert v0 (insert vL (T.map emb)) = S := by
          ext x
          simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | rfl | ⟨a, ha, rfl⟩)
            · exact h0S
            · exact hLS
            · exact ha
          · intro hx
            by_cases hx0 : x = v0
            · exact Or.inl hx0
            · by_cases hxL : x = vL
              · exact Or.inr (Or.inl hxL)
              · right; right
                have hxne0 : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
                have hxneL : x.1 ≠ m - 1 := fun h ↦ hxL (Fin.ext h)
                have heq : emb ⟨x.1 - 1, by omega⟩ = x := Fin.ext (by simp [emb]; omega)
                exact ⟨⟨x.1 - 1, by omega⟩, heq.symm ▸ hx, heq⟩
        have h0T : (⟨0, by omega⟩ : Fin (m - 2)) ∉ T := by
          intro hmem
          have hSmem : emb ⟨0, by omega⟩ ∈ S := (Finset.mem_filter.mp hmem).2
          have heq : emb ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [emb])
          exact hnext0 (heq ▸ hSmem)
        have hLT : (⟨m - 3, by omega⟩ : Fin (m - 2)) ∉ T := by
          intro hm'
          have hmem : emb ⟨m - 3, by omega⟩ ∈ S := (Finset.mem_filter.mp hm').2
          have hEq : emb ⟨m - 3, by omega⟩ = ⟨m - 2, by omega⟩ := Fin.ext (by simp [emb]; omega)
          exact hprevL (hEq ▸ hmem)
        have hTc : complBlockCount (m - 2) T = t := by
          have h1 := complBlockCount_shift_right (m := m) (by omega)
            (insert (⟨0, by omega⟩ : Fin (m - 1)) (T.map embL))
          rw [show insert (⟨m - 1, by omega⟩ : Fin m)
              ((insert (⟨0, by omega⟩ : Fin (m - 1)) (T.map embL)).map
                (finCastLeEmb (a := m - 1) (b := m) (by omega))) = S from
              (hcomp T).trans hmap, hSc] at h1
          have h2 : complBlockCount (m - 1)
              (insert (⟨0, by omega⟩ : Fin (m - 1)) (T.map embL)) =
              complBlockCount (m - 2) T :=
            complBlockCount_shift_left (m := m - 1) (by omega) T
          omega
        refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPathIndepSet_iff.mpr
          fun a ha hlt hnext ↦ ?_, hTc, h0T, hLT⟩, hmap⟩
        exact isPathIndepSet_iff.mp hSi (emb a) (Finset.mem_filter.mp ha).2
          (by simp [emb]; omega) (Finset.mem_filter.mp hnext).2
  change All.card = fanBlockCount m t
  rw [fanBlockCount_eq_sum_intChoose, hsplit, hC00, hC01, hC10, hC11]
  ring

end FanRefined

end Papers.arxiv_2512_07120
