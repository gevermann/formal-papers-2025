module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.ColumnInsertion
public import PaperLib.Combinatorics.Young.MatrixRSK
public import Papers.arxiv_2510_16278.Defs
public import TauCeti.Combinatorics.Young.Partitions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Word Insertion, Canonical Tableaux, and Matrix RSK Criteria

This module formalizes Sections 3 and 10 of *On the computation of Kronecker coefficients I:
column-row polytopes* (`arXiv:2510.16278`) under standard Lean axioms, characterizing when RSK
tableaux of words and nonnegative integer matrices are canonical highest-weight tableaux.

## Main declarations

* `Papers.arxiv_2510_16278.insertionTableau_eq_canonicalRows_iff_of_partVec`,
  `Papers.arxiv_2510_16278.wordRSKEquiv_toRows_eq_highestWeight_iff_of_partVec`,
  `Papers.arxiv_2510_16278.wordRSKEquiv_eq_highestWeight_iff_of_partVec`: canonical insertion
  tableau characterizations for words via reverse lattice words.
* `Papers.arxiv_2510_16278.isLatticeWord_reverse_map_snd_toTwoLineArray_iff`: matrix reverse
  lattice word criterion for `Matrix.toTwoLineArray B`.
* `Papers.arxiv_2510_16278.rskRowsEquiv_fst_eq_canonicalRows_iff`,
  `Papers.arxiv_2510_16278.rskRowsEquiv_snd_eq_canonicalRows_iff`,
  `Papers.arxiv_2510_16278.rskRowsEquiv_canonicalRows_iff_parts`: canonical RSK tableau
  criteria via `SatisfiesMatrixColCond` and `SatisfiesMatrixRowCond`.
* `Papers.arxiv_2510_16278.satisfiesMatrixColCond_and_rowCond_iff_isAntiDiagConstMatrix`,
  `Papers.arxiv_2510_16278.rskRowsEquiv_eq_canonicalRows_iff`: generic ordered-monoid
  anti-diagonal equivalence and joint canonical RSK criterion via `IsAntiDiagConstMatrix B`.
* `Papers.arxiv_2510_16278.coro_cano_cano_antidiag_nonzero_false`,
  `Papers.arxiv_2510_16278.not_antidiag_nonzero_of_canonical_rsk`: counterexample refuting the
  prose parenthetical claiming nonzero entries on the first $m$ anti-diagonals.

## Source correspondence

`computing_kronecker_2.tex` (`arXiv:2510.16278`):
* `\label{sec:insertion of words}`, `\label{sec:proofs}`:
  `insertionTableau_eq_canonicalRows_iff_of_partVec`,
  `wordRSKEquiv_toRows_eq_highestWeight_iff_of_partVec`,
  `wordRSKEquiv_eq_highestWeight_iff_of_partVec`.
* `\label{lema:cano-cano}`: `isLatticeWord_reverse_map_snd_toTwoLineArray_iff`,
  `rskRowsEquiv_fst_eq_canonicalRows_iff`, `rskRowsEquiv_snd_eq_canonicalRows_iff`,
  `rskRowsEquiv_canonicalRows_iff_parts`.
* `\label{coro:cano-cano}`: `satisfiesMatrixColCond_and_rowCond_iff_isAntiDiagConstMatrix`,
  `rskRowsEquiv_eq_canonicalRows_iff`.

## Formalization Notes

* Line 553 prose parenthetical after `\label{coro:cano-cano}` claims nonzero entries on the
  first $m$ diagonals; for $n = 2$, $\lambda = \mu = (1, 1)$, and
  $B = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, both RSK tableaux are canonical while
  $b_{1,1} = 0$ (`coro_cano_cano_antidiag_nonzero_false`,
  `not_antidiag_nonzero_of_canonical_rsk`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_16278

/-! ### Canonical insertion tableaux and reverse lattice words -/

section CanonicalWord

private lemma heq_ssyt_iff_toRows_eq {μ ν : YoungDiagram} (T : SemistandardYoungTableau μ)
    (U : SemistandardYoungTableau ν) : (μ = ν ∧ HEq T U) ↔ T.toRows = U.toRows :=
  ⟨fun ⟨h1, h2⟩ ↦ by subst h1; cases eq_of_heq h2; rfl, fun hr ↦ by
    have hsh := SemistandardYoungTableau.eq_of_toRows_eq hr; subst hsh
    exact ⟨rfl, heq_of_eq (SemistandardYoungTableau.toRows_injective hr)⟩⟩

/-- A word `w : List ℕ` has letter multiplicities equal to `(YoungDiagram.ofPartition lam).rowLen`
at every natural number if and only if its counts on `Fin lam.parts.card` match `partVec lam` and
every letter of `w` is strictly less than `lam.parts.card`. -/
theorem count_eq_rowLen_ofPartition_iff {n : ℕ} {lam : n.Partition} {w : List ℕ} :
    (∀ a, w.count a = (YoungDiagram.ofPartition lam).rowLen a) ↔
      (∀ i : Fin lam.parts.card, w.count i.1 = partVec lam i) ∧
        ∀ a ∈ w, a < lam.parts.card := by
  constructor
  · refine fun h ↦ ⟨fun i ↦ by rw [h i.1, partVec_apply], fun a ha ↦ by_contra fun hge ↦ ?_⟩
    have hzero := (YoungDiagram.ofPartition lam).rowLen_eq_zero_of_colLen_le
      ((YoungDiagram.colLen_zero_ofPartition lam).trans_le (not_lt.mp hge))
    have hpos := List.count_pos_iff.mpr ha; have ha_eq := h a; omega
  · rintro ⟨hfin, hbdd⟩ a
    by_cases ha : a < lam.parts.card
    · exact (hfin ⟨a, ha⟩).trans (partVec_apply lam ⟨a, ha⟩)
    · rw [List.count_eq_zero.mpr fun hmem ↦ ha (hbdd a hmem)]
      exact ((YoungDiagram.ofPartition lam).rowLen_eq_zero_of_colLen_le
        ((YoungDiagram.colLen_zero_ofPartition lam).trans_le (not_lt.mp ha))).symm

/-- If `w.length = n` and the counts of `i.1` in `w` equal `partVec lam i` for all
`i : Fin lam.parts.card`, then `w.count a = (YoungDiagram.ofPartition lam).rowLen a` for every
`a : ℕ`. -/
theorem count_eq_rowLen_ofPartition_of_length_eq {n : ℕ} {lam : n.Partition} {w : List ℕ}
    (hlen : w.length = n) (hfin : ∀ i : Fin lam.parts.card, w.count i.1 = partVec lam i) :
    ∀ a, w.count a = (YoungDiagram.ofPartition lam).rowLen a := by
  rw [count_eq_rowLen_ofPartition_iff]; refine ⟨hfin, fun a ha ↦ by_contra fun hge ↦ ?_⟩
  have hsum : ∑ i : Fin lam.parts.card, w.count i.1 = n := by
    simpa only [hfin] using sum_partVec lam
  have hsplit : ∀ l : List ℕ, (∑ i : Fin lam.parts.card, l.count i.1) + l.count a ≤ l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, List.length_cons]
      have hind : (∑ i : Fin lam.parts.card, if x = i.1 then 1 else 0) +
          (if x = a then 1 else 0) ≤ 1 := by
        by_cases hx : x < lam.parts.card
        · have hxa : x ≠ a := fun h ↦ hge (h ▸ hx)
          rw [Finset.sum_eq_single ⟨x, hx⟩]
          · simp [hxa]
          · exact fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hi
          · simp
        · simp [fun i : Fin lam.parts.card ↦ show x ≠ i.1 from fun h ↦ hx (h ▸ i.isLt)]
          split_ifs <;> omega
      omega
  have hle := hsplit w; have hpos := List.count_pos_iff.mpr ha; omega

/-- Characterization of words of content `lam` whose insertion tableau is the canonical tableau
`C(lam)` via reverse lattice words. -/
theorem insertionTableau_eq_canonicalRows_iff_of_partVec {n : ℕ} {lam : n.Partition}
    {w : List ℕ} (hcount : ∀ a, w.count a = (YoungDiagram.ofPartition lam).rowLen a) :
    Plactic.insertionTableau w = (YoungDiagram.ofPartition lam).canonicalRows ↔
      w.reverse.IsLatticeWord :=
  YoungDiagram.insertionTableau_eq_canonicalRows_iff_of_count hcount

/-- Variant of `insertionTableau_eq_canonicalRows_iff_of_partVec` assuming counts on
`Fin lam.parts.card` and letter boundedness. -/
theorem insertionTableau_eq_canonicalRows_iff_of_partVec_fin {n : ℕ} {lam : n.Partition}
    {w : List ℕ} (hfin : ∀ i : Fin lam.parts.card, w.count i.1 = partVec lam i)
    (hbdd : ∀ a ∈ w, a < lam.parts.card) :
    Plactic.insertionTableau w = (YoungDiagram.ofPartition lam).canonicalRows ↔
      w.reverse.IsLatticeWord :=
  insertionTableau_eq_canonicalRows_iff_of_partVec
    (count_eq_rowLen_ofPartition_iff.mpr ⟨hfin, hbdd⟩)

/-- Row-representation `SemistandardYoungTableau.highestWeight` characterization for
`Plactic.wordRSKEquiv`. -/
theorem wordRSKEquiv_toRows_eq_highestWeight_iff_of_partVec {n : ℕ} {lam : n.Partition}
    {w : List ℕ} (hcount : ∀ a, w.count a = (YoungDiagram.ofPartition lam).rowLen a) :
    (Plactic.wordRSKEquiv w).2.1.toRows =
        (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition lam)).toRows ↔
      w.reverse.IsLatticeWord := by
  rw [Plactic.toRows_wordRSKEquiv_snd_fst, ← Plactic.insertionTableau_def,
    SemistandardYoungTableau.toRows_highestWeight,
    insertionTableau_eq_canonicalRows_iff_of_partVec hcount]

/-- Dependent `SemistandardYoungTableau.highestWeight` characterization for
`Plactic.wordRSKEquiv`. -/
theorem wordRSKEquiv_eq_highestWeight_iff_of_partVec {n : ℕ} {lam : n.Partition}
    {w : List ℕ} (hcount : ∀ a, w.count a = (YoungDiagram.ofPartition lam).rowLen a) :
    ((Plactic.wordRSKEquiv w).1 = YoungDiagram.ofPartition lam ∧
        HEq (Plactic.wordRSKEquiv w).2.1
          (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition lam))) ↔
      w.reverse.IsLatticeWord := by
  rw [heq_ssyt_iff_toRows_eq, wordRSKEquiv_toRows_eq_highestWeight_iff_of_partVec hcount]

/-- Dependent `SemistandardYoungTableau.highestWeight` characterization for
`Plactic.wordRSKLengthEquiv` given `w.length = n` and content `partVec lam`. -/
theorem wordRSKLengthEquiv_eq_highestWeight_iff_of_partVec {n : ℕ} {lam : n.Partition}
    {w : List ℕ} (hw : w.length = n)
    (hfin : ∀ i : Fin lam.parts.card, w.count i.1 = partVec lam i) :
    ((Plactic.wordRSKLengthEquiv n ⟨w, hw⟩).1 = lam ∧
        HEq (Plactic.wordRSKLengthEquiv n ⟨w, hw⟩).2.1
          (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition lam))) ↔
      w.reverse.IsLatticeWord := by
  have hcount := count_eq_rowLen_ofPartition_of_length_eq hw hfin
  rw [← wordRSKEquiv_toRows_eq_highestWeight_iff_of_partVec hcount,
    ← YoungDiagram.ofPartition_injective.eq_iff]
  have h2 : (Plactic.wordRSKLengthEquiv n ⟨w, hw⟩).2.1.toRows =
      (Plactic.wordRSKEquiv w).2.1.toRows := by
    rw [Plactic.toRows_wordRSKEquiv_snd_fst]
    exact Plactic.toRows_wordRSKLengthEquiv_snd_fst ⟨w, hw⟩
  rw [← h2]
  exact ⟨fun ⟨hsh, hheq⟩ ↦ (heq_ssyt_iff_toRows_eq _ _).mp ⟨hsh, hheq⟩,
    fun hrows ↦ (heq_ssyt_iff_toRows_eq _ _).mpr hrows⟩

end CanonicalWord

private lemma sum_filter_eq_of_zero {n : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin n → R)
    (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ k, P k → Q k) (hz : ∀ k, Q k → ¬P k → f k = 0) :
    ∑ k ∈ Finset.univ.filter P, f k = ∑ k ∈ Finset.univ.filter Q, f k :=
  Finset.sum_subset
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hPQ k (Finset.mem_filter.mp hk).2⟩)
    (fun k hk1 hk2 ↦ hz k (Finset.mem_filter.mp hk1).2
      fun hp ↦ hk2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩))

/-! ### Matrix reverse lattice word criterion and Main Lemma -/

section MatrixLatticeWord

private lemma flatMap_congr_mem {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private lemma map_snd_toTwoLineArray_reverse {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    (B.toTwoLineArray.map Prod.snd).reverse =
      (List.finRange p).reverse.flatMap fun i ↦
        (List.finRange q).reverse.flatMap fun j ↦ List.replicate (B i j) j.1 := by
  rw [Matrix.toTwoLineArray_def, List.map_flatMap, List.reverse_flatMap]
  refine flatMap_congr_mem fun i _ ↦ ?_
  simp only [Function.comp_def, List.map_flatMap, List.reverse_flatMap, List.map_replicate,
    List.reverse_replicate]

private lemma prefix_flatMap {α β : Type*} {l : List α} {f : α → List β} {pref : List β}
    (hp : pref <+: l.flatMap f) :
    pref = l.flatMap f ∨
      ∃ l₁ a l₂ p', l = l₁ ++ a :: l₂ ∧ p' <+: f a ∧ pref = l₁.flatMap f ++ p' := by
  induction l generalizing pref with
  | nil => simpa using hp
  | cons a as ih =>
    rw [List.flatMap_cons] at hp; obtain ⟨s, hs⟩ := hp
    rcases List.append_eq_append_iff.mp hs with ⟨c, hfa, _⟩ | ⟨c, hpref, hrest⟩
    · exact Or.inr ⟨[], a, as, pref, rfl, ⟨c, hfa.symm⟩, rfl⟩
    · rcases ih ⟨s, hrest.symm⟩ with rfl | ⟨l₁, b, l₂, p', rfl, hp', rfl⟩
      · exact Or.inl hpref
      · exact Or.inr ⟨a :: l₁, b, l₂, p', rfl, hp', by simp [hpref, List.append_assoc]⟩

private lemma prefix_replicate_iff {α : Type*} {n : ℕ} {a : α} {pref : List α} :
    pref <+: List.replicate n a ↔ ∃ c ≤ n, pref = List.replicate c a := by
  constructor
  · intro hp; have ⟨s, hs⟩ := hp
    have hlen : pref.length ≤ n := by
      have := congrArg List.length hs
      simp only [List.length_append, List.length_replicate] at this; omega
    exact ⟨pref.length, hlen, List.eq_replicate_iff.mpr
      ⟨rfl, fun b hb ↦ (List.mem_replicate.mp (List.IsPrefix.subset hp hb)).2⟩⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨List.replicate (n - c) a, by rw [← List.replicate_add, Nat.add_sub_cancel' hc]⟩

private lemma toFinset_eq_filter_of_reverse_finRange_eq_append {m : ℕ} {l₁ l₂ : List (Fin m)}
    {x₀ : Fin m} (h : (List.finRange m).reverse = l₁ ++ x₀ :: l₂) :
    l₁.Nodup ∧ l₁.toFinset = Finset.univ.filter (fun k : Fin m ↦ x₀.1 < k.1) := by
  have hnodup : (List.finRange m).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange m)
  have hpw : (List.finRange m).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (List.pairwise_lt_finRange m)
  rw [h] at hnodup hpw; refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  ext k; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem : k ∈ l₁ ++ x₀ :: l₂ := by rw [← h, List.mem_reverse]; exact List.mem_finRange k
  constructor
  · exact fun hk ↦ (List.pairwise_append.mp hpw).2.2 k hk x₀ List.mem_cons_self
  · intro hlt
    rcases List.mem_append.mp hmem with hk1 | hk2
    · exact hk1
    · rcases List.mem_cons.mp hk2 with rfl | hk2'
      · exact False.elim (Nat.lt_irrefl _ hlt)
      · exact False.elim (Nat.lt_asymm hlt
          ((List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 k hk2'))

private lemma count_rowBlock {q : ℕ} (f : Fin q → ℕ) (j : Fin q) :
    ((List.finRange q).reverse.flatMap fun l ↦ List.replicate (f l) l.1).count j.1 = f j := by
  rw [List.count_flatMap, ← List.sum_toFinset _ (List.nodup_reverse.mpr (List.nodup_finRange q))]
  simp only [List.toFinset_reverse, List.toFinset_finRange, Function.comp_def,
    List.count_replicate, beq_iff_eq]
  rw [Finset.sum_eq_single j]
  · simp
  · exact fun l _ hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hl
  · simp

private lemma count_rowBlock_eq_zero_of_ge {q : ℕ} (f : Fin q → ℕ) {x : ℕ} (hx : q ≤ x) :
    ((List.finRange q).reverse.flatMap fun l ↦ List.replicate (f l) l.1).count x = 0 := by
  rw [List.count_eq_zero]; intro hmem
  obtain ⟨l, -, hl⟩ := List.mem_flatMap.mp hmem
  have hxl := (List.mem_replicate.mp hl).2; omega

private lemma count_flatMap_prefix {q : ℕ} (f : Fin q → ℕ) {m₁ m₂ : List (Fin q)} {l₀ j : Fin q}
    (hm : (List.finRange q).reverse = m₁ ++ l₀ :: m₂) :
    (m₁.flatMap fun l ↦ List.replicate (f l) l.1).count j.1 =
      if l₀.1 < j.1 then f j else 0 := by
  obtain ⟨hnodup, hfin⟩ := toFinset_eq_filter_of_reverse_finRange_eq_append hm
  rw [List.count_flatMap, ← List.sum_toFinset _ hnodup, hfin]
  simp only [Function.comp_def, List.count_replicate, beq_iff_eq]
  split_ifs with hlt
  · rw [Finset.sum_eq_single j]
    · simp
    · exact fun l _ hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hl
    · intro hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact False.elim (hnot hlt)
  · exact Finset.sum_eq_zero fun l hl ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (hlt (h ▸ (Finset.mem_filter.mp hl).2))

private lemma count_flatMap_rowWord_prefix {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ)
    {l₁ l₂ : List (Fin p)} {i₀ : Fin p} (hl : (List.finRange p).reverse = l₁ ++ i₀ :: l₂)
    (x : Fin q) :
    (l₁.flatMap fun i ↦ (List.finRange q).reverse.flatMap
        fun l ↦ List.replicate (B i l) l.1).count x.1 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i₀.1 < k.1), B k x := by
  obtain ⟨hnodup_l, hl_fin⟩ := toFinset_eq_filter_of_reverse_finRange_eq_append hl
  rw [List.count_flatMap, ← List.sum_toFinset _ hnodup_l, hl_fin]
  exact Finset.sum_congr rfl fun k _ ↦ count_rowBlock (B k) x

private def MatrixColCheckpoints {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) : Prop :=
  ∀ (i₀ : Fin p) (j : ℕ) (hj : j + 1 < q),
    (∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i₀.1 ≤ k.1), B k ⟨j + 1, hj⟩) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i₀.1 < k.1), B k ⟨j, Nat.lt_of_succ_lt hj⟩

private lemma isLatticeWord_reverse_map_snd_iff_checkpoints {p q : ℕ}
    (B : Matrix (Fin p) (Fin q) ℕ) :
    (B.toTwoLineArray.map Prod.snd).reverse.IsLatticeWord ↔ MatrixColCheckpoints B := by
  let rowWord : Fin p → List ℕ := fun i ↦
    (List.finRange q).reverse.flatMap fun l ↦ List.replicate (B i l) l.1
  have hw_eq : (B.toTwoLineArray.map Prod.snd).reverse =
      (List.finRange p).reverse.flatMap rowWord := map_snd_toTwoLineArray_reverse B
  have hsplit_ge : ∀ (i₀ : Fin p) (x : Fin q),
      (∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i₀.1 ≤ k.1), B k x) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i₀.1 < k.1), B k x) + B i₀ x := fun i₀ x ↦ by
    have hsub : Finset.univ.filter (fun k : Fin p ↦ i₀.1 ≤ k.1) =
        insert i₀ (Finset.univ.filter (fun k : Fin p ↦ i₀.1 < k.1)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsub, Finset.sum_insert (by simp), add_comm]
  constructor
  · intro hlat i₀ j hj
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_reverse.mpr (List.mem_finRange i₀))
    let j₁ : Fin q := ⟨j + 1, hj⟩; let j₀ : Fin q := ⟨j, Nat.lt_of_succ_lt hj⟩
    obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem (List.mem_reverse.mpr (List.mem_finRange j₁))
    let pref : List ℕ := l₁.flatMap rowWord ++
      m₁.flatMap (fun l ↦ List.replicate (B i₀ l) l.1) ++ List.replicate (B i₀ j₁) j₁.1
    have hpref : pref <+: (List.finRange p).reverse.flatMap rowWord := by
      obtain ⟨s, hs⟩ : m₁.flatMap (fun l ↦ List.replicate (B i₀ l) l.1) ++
          List.replicate (B i₀ j₁) j₁.1 <+: rowWord i₀ := by
        dsimp only [rowWord]; rw [hm, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
        exact List.prefix_append _ _
      refine ⟨s ++ l₂.flatMap rowWord, ?_⟩
      rw [hl, List.flatMap_append, List.flatMap_cons]; dsimp only [pref]
      rw [List.append_assoc, List.append_assoc, ← List.append_assoc (m₁.flatMap _),
        ← List.append_assoc _ s, hs]
    have hcnt := List.isLatticeWord_iff.mp hlat pref (hw_eq ▸ hpref) j
    simp only [pref, List.count_append, List.count_replicate, beq_iff_eq] at hcnt
    rw [show j + 1 = j₁.1 from rfl, show j = j₀.1 from rfl,
      count_flatMap_rowWord_prefix B hl j₁, count_flatMap_rowWord_prefix B hl j₀,
      count_flatMap_prefix (B i₀) hm, count_flatMap_prefix (B i₀) hm] at hcnt
    simp only [j₀, j₁, Nat.lt_irrefl, ↓reduceIte, show ¬ j + 1 < j by omega,
      show j + 1 ≠ j by omega, add_zero] at hcnt
    rw [hsplit_ge i₀ j₁]; exact hcnt
  · intro hcp; rw [hw_eq]
    refine List.isLatticeWord_iff.mpr fun pref hp j ↦ ?_
    by_cases hj : j + 1 < q
    · let j₁ : Fin q := ⟨j + 1, hj⟩; let j₀ : Fin q := ⟨j, Nat.lt_of_succ_lt hj⟩
      rcases prefix_flatMap hp with rfl | ⟨l₁, i₀, l₂, rpref, hl, hrpref, rfl⟩
      · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
        · simp
        · have hflat : ∀ x : Fin q, ((List.finRange p).reverse.flatMap rowWord).count x.1 =
              ∑ k : Fin p, B k x := fun x ↦ by
            rw [List.count_flatMap, ← List.sum_toFinset _
              (List.nodup_reverse.mpr (List.nodup_finRange p))]
            simp only [List.toFinset_reverse, List.toFinset_finRange, Function.comp_def]
            exact Finset.sum_congr rfl fun k _ ↦ count_rowBlock (B k) x
          rw [show j + 1 = j₁.1 from rfl, show j = j₀.1 from rfl, hflat j₁, hflat j₀]
          have hcp0 := hcp ⟨0, hp_pos⟩ j hj
          rw [show Finset.univ.filter (fun k : Fin p ↦ (⟨0, hp_pos⟩ : Fin p).1 ≤ k.1) =
            Finset.univ from by ext k; simp] at hcp0
          exact hcp0.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      · rcases prefix_flatMap hrpref with rfl | ⟨m₁, l₀, m₂, lpref, hm, hlpref, rfl⟩
        · rw [show j + 1 = j₁.1 from rfl, show j = j₀.1 from rfl, List.count_append,
            List.count_append, count_flatMap_rowWord_prefix B hl j₁,
            count_flatMap_rowWord_prefix B hl j₀, count_rowBlock (B i₀) j₁,
            count_rowBlock (B i₀) j₀, ← hsplit_ge i₀ j₁]
          exact (hcp i₀ j hj).trans (Nat.le_add_right _ _)
        · obtain ⟨c, hc, rfl⟩ := prefix_replicate_iff.mp hlpref
          simp only [List.count_append, List.count_replicate, beq_iff_eq]
          rw [show j + 1 = j₁.1 from rfl, show j = j₀.1 from rfl,
            count_flatMap_rowWord_prefix B hl j₁, count_flatMap_rowWord_prefix B hl j₀,
            count_flatMap_prefix (B i₀) hm, count_flatMap_prefix (B i₀) hm]
          have hcp_i₀ := hcp i₀ j hj; rw [hsplit_ge i₀ j₁] at hcp_i₀
          rcases lt_trichotomy l₀.1 j₁.1 with hl₀_lt | hl₀_eq | hl₀_gt
          · by_cases hl₀j : l₀.1 = j <;> · split_ifs <;> dsimp only [j₀, j₁] at * <;> omega
          · obtain rfl : l₀ = j₁ := Fin.ext hl₀_eq
            split_ifs <;> dsimp only [j₀, j₁] at * <;> omega
          · split_ifs <;> dsimp only [j₀, j₁] at * <;> omega
    · have hzero : ((List.finRange p).reverse.flatMap rowWord).count (j + 1) = 0 := by
        rw [List.count_flatMap, List.sum_eq_zero_iff]
        rintro a ha; obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
        exact count_rowBlock_eq_zero_of_ge (B i) (not_lt.mp hj)
      have hp0 : pref.count (j + 1) = 0 := by
        by_contra hne
        exact (List.count_pos_iff.mpr (List.IsPrefix.subset hp
          (List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)))).ne' hzero
      rw [hp0]; exact Nat.zero_le _

private lemma checkpoints_iff_satisfiesMatrixColCond {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    MatrixColCheckpoints B ↔ SatisfiesMatrixColCond B := by
  rw [satisfiesMatrixColCond_iff, matrixColVanish_iff, matrixColIneq_iff]
  constructor
  · intro hcp
    have hvan : ∀ (i : Fin p) (j : Fin q), p < i.1 + j.1 + 1 → B i j = 0 := by
      have hind : ∀ d : ℕ, ∀ (i : Fin p) (j : Fin q),
          p - 1 - i.1 = d → p < i.1 + j.1 + 1 → B i j = 0 := by
        intro d; induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro i j hd hij
          have hi_lt := i.isLt; have hj_lt := j.isLt; have hjm : j.1 - 1 + 1 < q := by omega
          have hle := hcp i (j.1 - 1) hjm
          have hrhs : (∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i.1 < k.1),
              B k ⟨j.1 - 1, Nat.lt_of_succ_lt hjm⟩) = 0 := Finset.sum_eq_zero fun k hk ↦ by
            have hk_lt := k.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ih (p - 1 - k.1) (by omega) k ⟨j.1 - 1, Nat.lt_of_succ_lt hjm⟩ rfl
              (by dsimp; omega)
          have hlhs : B i ⟨j.1 - 1 + 1, hjm⟩ ≤
              ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i.1 ≤ k.1), B k ⟨j.1 - 1 + 1, hjm⟩ :=
            Finset.single_le_sum (fun k _ ↦ Nat.zero_le (B k ⟨j.1 - 1 + 1, hjm⟩))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.le_refl i.1⟩)
          rw [hrhs] at hle
          rw [show j = ⟨j.1 - 1 + 1, hjm⟩ from Fin.ext (by dsimp; omega)]; omega
      exact fun i j hij ↦ hind (p - 1 - i.1) i j rfl hij
    refine ⟨hvan, fun j hj i hi1 hij ↦ ?_⟩
    let i₀ : Fin p := ⟨i - 1, by omega⟩
    have hj_q : j + 1 < q := lt_of_lt_of_le hj (Nat.min_le_right p q)
    have hlhs := sum_filter_eq_of_zero (fun k : Fin p ↦ B k ⟨j + 1, hj_q⟩)
      (fun k ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p) (fun k ↦ i₀.1 ≤ k.1)
      (fun k hk ↦ by dsimp only [i₀]; omega)
      (fun k hk1 hk2 ↦ hvan k _ (by dsimp only [i₀] at hk1; dsimp; omega))
    have hrhs := sum_filter_eq_of_zero (fun k : Fin p ↦ B k ⟨j, Nat.lt_of_succ_lt hj_q⟩)
      (fun k ↦ i ≤ k.1 ∧ k.1 + j < p) (fun k ↦ i₀.1 < k.1)
      (fun k hk ↦ by dsimp only [i₀]; omega)
      (fun k hk1 hk2 ↦ hvan k _ (by dsimp only [i₀] at hk1; dsimp; omega))
    rw [hlhs, hrhs]; exact hcp i₀ j hj_q
  · rintro ⟨hvan, hineq⟩ i₀ j hj
    by_cases hbound : i₀.1 + j + 1 < p
    · have hlhs := (sum_filter_eq_of_zero (fun k : Fin p ↦ B k ⟨j + 1, hj⟩)
        (fun k ↦ i₀.1 + 1 ≤ k.1 + 1 ∧ k.1 + j + 1 < p) (fun k ↦ i₀.1 ≤ k.1)
        (fun k hk ↦ by omega) (fun k hk1 hk2 ↦ hvan k _ (by dsimp; omega))).symm
      have hrhs := (sum_filter_eq_of_zero (fun k : Fin p ↦ B k ⟨j, Nat.lt_of_succ_lt hj⟩)
        (fun k ↦ i₀.1 + 1 ≤ k.1 ∧ k.1 + j < p) (fun k ↦ i₀.1 < k.1)
        (fun k hk ↦ by omega) (fun k hk1 hk2 ↦ hvan k _ (by dsimp; omega))).symm
      rw [hlhs, hrhs]; exact hineq j (lt_min (by omega) hj) (i₀.1 + 1) (by omega) (by omega)
    · rw [Finset.sum_eq_zero fun k hk ↦
        hvan k ⟨j + 1, hj⟩ (by have := (Finset.mem_filter.mp hk).2; dsimp; omega)]
      exact Nat.zero_le _

/-- For any nonnegative integer matrix `B : Matrix (Fin p) (Fin q) ℕ`, the reversed bottom word
`(B.toTwoLineArray.map Prod.snd).reverse` is a lattice word if and only if `B` satisfies the
column conditions `SatisfiesMatrixColCond B`. -/
theorem isLatticeWord_reverse_map_snd_toTwoLineArray_iff {p q : ℕ}
    (B : Matrix (Fin p) (Fin q) ℕ) :
    (B.toTwoLineArray.map Prod.snd).reverse.IsLatticeWord ↔ SatisfiesMatrixColCond B :=
  (isLatticeWord_reverse_map_snd_iff_checkpoints B).trans
    (checkpoints_iff_satisfiesMatrixColCond B)

private lemma count_map_snd_toTwoLineArray_eq_rowLen {n p : ℕ} {mu : n.Partition}
    {B : Matrix (Fin p) (Fin mu.parts.card) ℕ}
    (hcol : ∀ j : Fin mu.parts.card, ∑ i : Fin p, B i j = partVec mu j) :
    ∀ a, (B.toTwoLineArray.map Prod.snd).count a = (YoungDiagram.ofPartition mu).rowLen a := by
  intro a
  rw [Matrix.count_map_snd_toTwoLineArray]
  split_ifs with ha
  · rw [hcol ⟨a, ha⟩, partVec_apply]
  · exact ((YoungDiagram.ofPartition mu).rowLen_eq_zero_of_colLen_le
      ((YoungDiagram.colLen_zero_ofPartition mu).trans_le (not_lt.mp ha))).symm

/-- **Main Lemma, Part (1)**: for a matrix `B` of size `p × q` with column sums `partVec mu`, the
insertion tableau of `Matrix.rskRowsEquiv p mu.parts.card B` equals `(ofPartition mu).canonicalRows`
if and only if `SatisfiesMatrixColCond B`. -/
theorem rskRowsEquiv_fst_eq_canonicalRows_iff {n p : ℕ} {mu : n.Partition}
    {B : Matrix (Fin p) (Fin mu.parts.card) ℕ}
    (hcol : ∀ j : Fin mu.parts.card, ∑ i : Fin p, B i j = partVec mu j) :
    (Matrix.rskRowsEquiv p mu.parts.card B).1.1 = (YoungDiagram.ofPartition mu).canonicalRows ↔
      SatisfiesMatrixColCond B := by
  rw [Matrix.rskRowsEquiv_apply_coe, List.robinsonSchenstedKnuth_fst_eq_robinsonSchensted_fst,
    ← Plactic.insertionTableau_def,
    insertionTableau_eq_canonicalRows_iff_of_partVec (count_map_snd_toTwoLineArray_eq_rowLen hcol),
    isLatticeWord_reverse_map_snd_toTwoLineArray_iff]

/-- `SemistandardYoungTableau.highestWeight` row-list form of Main Lemma, Part (1). -/
theorem rskRowsEquiv_fst_eq_toRows_highestWeight_iff {n p : ℕ} {mu : n.Partition}
    {B : Matrix (Fin p) (Fin mu.parts.card) ℕ}
    (hcol : ∀ j : Fin mu.parts.card, ∑ i : Fin p, B i j = partVec mu j) :
    (Matrix.rskRowsEquiv p mu.parts.card B).1.1 =
        (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition mu)).toRows ↔
      SatisfiesMatrixColCond B := by
  rw [SemistandardYoungTableau.toRows_highestWeight, rskRowsEquiv_fst_eq_canonicalRows_iff hcol]

/-- Dependent `SemistandardYoungTableau.highestWeight` form of Main Lemma, Part (1). -/
theorem rskRowsEquiv_fst_ofRows_eq_highestWeight_iff {n p : ℕ} {mu : n.Partition}
    {B : Matrix (Fin p) (Fin mu.parts.card) ℕ}
    (hcol : ∀ j : Fin mu.parts.card, ∑ i : Fin p, B i j = partVec mu j) :
    let res := Matrix.rskRowsEquiv p mu.parts.card B
    (res.1.1.tableauShape res.2.1 = YoungDiagram.ofPartition mu ∧
        HEq (SemistandardYoungTableau.ofRows res.1.1 res.2.1)
          (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition mu))) ↔
      SatisfiesMatrixColCond B := by
  intro res
  rw [heq_ssyt_iff_toRows_eq, SemistandardYoungTableau.toRows_ofRows]
  exact rskRowsEquiv_fst_eq_toRows_highestWeight_iff hcol

/-- `Plactic.wordRSKEquiv` form of Main Lemma, Part (1). -/
theorem wordRSKEquiv_map_snd_toTwoLineArray_eq_highestWeight_iff {n p : ℕ} {mu : n.Partition}
    {B : Matrix (Fin p) (Fin mu.parts.card) ℕ}
    (hcol : ∀ j : Fin mu.parts.card, ∑ i : Fin p, B i j = partVec mu j) :
    ((Plactic.wordRSKEquiv (B.toTwoLineArray.map Prod.snd)).1 = YoungDiagram.ofPartition mu ∧
        HEq (Plactic.wordRSKEquiv (B.toTwoLineArray.map Prod.snd)).2.1
          (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition mu))) ↔
      SatisfiesMatrixColCond B := by
  rw [wordRSKEquiv_eq_highestWeight_iff_of_partVec (count_map_snd_toTwoLineArray_eq_rowLen hcol),
    isLatticeWord_reverse_map_snd_toTwoLineArray_iff]

/-- **Main Lemma, Part (2)**: for a matrix `B` of size `p × q` with row sums `partVec lam`, the
recording tableau of `Matrix.rskRowsEquiv lam.parts.card q B` equals
`(ofPartition lam).canonicalRows` if and only if `SatisfiesMatrixRowCond B`. -/
theorem rskRowsEquiv_snd_eq_canonicalRows_iff {n q : ℕ} {lam : n.Partition}
    {B : Matrix (Fin lam.parts.card) (Fin q) ℕ}
    (hrow : ∀ i : Fin lam.parts.card, ∑ j : Fin q, B i j = partVec lam i) :
    (Matrix.rskRowsEquiv lam.parts.card q B).1.2 = (YoungDiagram.ofPartition lam).canonicalRows ↔
      SatisfiesMatrixRowCond B := by
  have hcol_T : ∀ j : Fin lam.parts.card, ∑ i : Fin q, Bᵀ i j = partVec lam j :=
    fun j ↦ by simp only [Matrix.transpose_apply]; exact hrow j
  have hswap : (Matrix.rskRowsEquiv lam.parts.card q B).1.2 =
      (Matrix.rskRowsEquiv q lam.parts.card Bᵀ).1.1 := by
    simpa only [Prod.fst_swap] using congrArg Prod.fst (Matrix.rskRowsEquiv_transpose_coe B).symm
  rw [hswap, rskRowsEquiv_fst_eq_canonicalRows_iff hcol_T,
    ← satisfiesMatrixRowCond_iff_colCond_transpose]

/-- `SemistandardYoungTableau.highestWeight` row-list form of Main Lemma, Part (2). -/
theorem rskRowsEquiv_snd_eq_toRows_highestWeight_iff {n q : ℕ} {lam : n.Partition}
    {B : Matrix (Fin lam.parts.card) (Fin q) ℕ}
    (hrow : ∀ i : Fin lam.parts.card, ∑ j : Fin q, B i j = partVec lam i) :
    (Matrix.rskRowsEquiv lam.parts.card q B).1.2 =
        (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition lam)).toRows ↔
      SatisfiesMatrixRowCond B := by
  rw [SemistandardYoungTableau.toRows_highestWeight, rskRowsEquiv_snd_eq_canonicalRows_iff hrow]

/-- Dependent `SemistandardYoungTableau.highestWeight` form of Main Lemma, Part (2). -/
theorem rskRowsEquiv_snd_ofRows_eq_highestWeight_iff {n q : ℕ} {lam : n.Partition}
    {B : Matrix (Fin lam.parts.card) (Fin q) ℕ}
    (hrow : ∀ i : Fin lam.parts.card, ∑ j : Fin q, B i j = partVec lam i) :
    let res := Matrix.rskRowsEquiv lam.parts.card q B
    (res.1.2.tableauShape res.2.2.1 = YoungDiagram.ofPartition lam ∧
        HEq (SemistandardYoungTableau.ofRows res.1.2 res.2.2.1)
          (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition lam))) ↔
      SatisfiesMatrixRowCond B := by
  intro res
  rw [heq_ssyt_iff_toRows_eq, SemistandardYoungTableau.toRows_ofRows]
  exact rskRowsEquiv_snd_eq_toRows_highestWeight_iff hrow

/-- Joint statement of the Main Lemma for a `p × q` matrix `B` with row sums `partVec lam` and
column sums `partVec mu`. -/
theorem rskRowsEquiv_canonicalRows_iff_parts {n : ℕ} {lam mu : n.Partition}
    {B : Matrix (Fin lam.parts.card) (Fin mu.parts.card) ℕ}
    (hrow : ∀ i : Fin lam.parts.card, ∑ j : Fin mu.parts.card, B i j = partVec lam i)
    (hcol : ∀ j : Fin mu.parts.card, ∑ i : Fin lam.parts.card, B i j = partVec mu j) :
    ((Matrix.rskRowsEquiv lam.parts.card mu.parts.card B).1.1 =
        (YoungDiagram.ofPartition mu).canonicalRows ↔ SatisfiesMatrixColCond B) ∧
      ((Matrix.rskRowsEquiv lam.parts.card mu.parts.card B).1.2 =
        (YoungDiagram.ofPartition lam).canonicalRows ↔ SatisfiesMatrixRowCond B) :=
  ⟨rskRowsEquiv_fst_eq_canonicalRows_iff hcol, rskRowsEquiv_snd_eq_canonicalRows_iff hrow⟩

end MatrixLatticeWord

/-! ### Anti-diagonal constancy, Corollary, and counterexample -/

section AntiDiagConst

private lemma sum_filter_split_left {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a b m : ℕ) (hm : m ≤ n) (ham : a + b < m) (f : Fin n → R) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a ≤ k.1 ∧ k.1 + b < m), f k) =
      f ⟨a, by omega⟩ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a + 1 ≤ k.1 ∧ k.1 + b < m), f k := by
  let s := Finset.univ.filter (fun k : Fin n ↦ a ≤ k.1 ∧ k.1 + b < m)
  let a₀ : Fin n := ⟨a, by omega⟩
  have ha₀ : a₀ ∈ s := by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, a₀]; omega
  rw [← Finset.add_sum_erase s f ha₀]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k
  simp only [s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    Fin.ext_iff, a₀]; omega

private lemma sum_filter_shift_eq {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a b m : ℕ) (hm : m ≤ n) (hb : 1 ≤ b) (f g : Fin n → R)
    (hfg : ∀ (k : Fin n) (_ : a ≤ k.1) (hkb : k.1 + b < m), f k = g ⟨k.1 + 1, by omega⟩) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a ≤ k.1 ∧ k.1 + b < m), f k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a + 1 ≤ k.1 ∧ k.1 + (b - 1) < m), g k :=
  Finset.sum_bij (fun k hk ↦ (⟨k.1 + 1, by have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin n))
    (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega)
    (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega))
    (fun k' hk' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
      exact ⟨⟨k'.1 - 1, by have := k'.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp only; omega)⟩)
    (fun k hk ↦ have hk' := (Finset.mem_filter.mp hk).2; hfg k hk'.1 hk'.2)

private lemma isAntiDiagConstMatrix_imp_colCond {p q : ℕ} {R : Type*} [AddCommMonoid R]
    [PartialOrder R] {B : Matrix (Fin p) (Fin q) R} (hB : IsAntiDiagConstMatrix B) :
    SatisfiesMatrixColCond B := by
  rw [satisfiesMatrixColCond_iff, matrixColVanish_iff, matrixColIneq_iff]
  refine ⟨fun i j hij ↦ (isAntiDiagConstMatrix_iff.mp hB).1 i j (by omega),
    fun j hj i hi1 hij ↦ le_of_eq ?_⟩
  have hfil₁ : Finset.univ.filter (fun k : Fin p ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p) =
      Finset.univ.filter (fun k : Fin p ↦ i - 1 ≤ k.1 ∧ k.1 + (j + 1) < p) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hfil₂ : Finset.univ.filter (fun k : Fin p ↦ i ≤ k.1 ∧ k.1 + j < p) =
      Finset.univ.filter (fun k : Fin p ↦ (i - 1) + 1 ≤ k.1 ∧ k.1 + (j + 1 - 1) < p) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfil₁, hfil₂]
  exact sum_filter_shift_eq (i - 1) (j + 1) p le_rfl (by omega) _ _
    fun k _ _ ↦ hB.eq_of_add_eq (by dsimp only; omega)

private lemma colCond_and_rowCond_imp_isAntiDiagConstMatrix_of_le {p q : ℕ} {R : Type*}
    [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
    {B : Matrix (Fin p) (Fin q) R} (hpq : p ≤ q)
    (hcol : SatisfiesMatrixColCond B) (hrow : SatisfiesMatrixRowCond B) :
    IsAntiDiagConstMatrix B := by
  rw [satisfiesMatrixColCond_iff, matrixColVanish_iff, matrixColIneq_iff] at hcol
  rw [satisfiesMatrixRowCond_iff, matrixRowVanish_iff, matrixRowIneq_iff] at hrow
  rw [isAntiDiagConstMatrix_iff]
  refine ⟨fun i j hij ↦ hcol.1 i j (by omega), ?_⟩
  have hind : ∀ m : ℕ, ∀ (i₁ i₂ : Fin p) (j₁ j₂ : Fin q),
      p - m ≤ i₁.1 + j₁.1 → i₁.1 + j₁.1 = i₂.1 + j₂.1 → B i₁ j₁ = B i₂ j₂ := by
    intro m; induction m with
    | zero => intro i₁ i₂ j₁ j₂ hle hsum; rw [Nat.sub_zero] at hle
              rw [hcol.1 i₁ j₁ (by omega), hcol.1 i₂ j₂ (by omega)]
    | succ m ih =>
      have hadj : ∀ (i j : ℕ), p - (m + 1) < p → i + j + 1 = p - (m + 1) →
          ∀ (hi₀ : i < p) (hi₁ : i + 1 < p) (hj₀ : j < q) (hj₁ : j + 1 < q),
            B ⟨i, hi₀⟩ ⟨j + 1, hj₁⟩ = B ⟨i + 1, hi₁⟩ ⟨j, hj₀⟩ := by
        intro i j hd hij hi₀ hi₁ hj₀ hj₁
        have hle1 : B ⟨i, hi₀⟩ ⟨j + 1, hj₁⟩ ≤ B ⟨i + 1, hi₁⟩ ⟨j, hj₀⟩ := by
          have hci := hcol.2 j (lt_min (by omega) hj₁) (i + 1) (by omega) (by omega)
          have hfil : Finset.univ.filter (fun k : Fin p ↦ i + 1 ≤ k.1 + 1 ∧ k.1 + j + 1 < p) =
              Finset.univ.filter (fun k : Fin p ↦ i ≤ k.1 ∧ k.1 + (j + 1) < p) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfil, sum_filter_split_left i (j + 1) p le_rfl (by omega),
            sum_filter_split_left (i + 1) j p le_rfl (by omega),
            sum_filter_shift_eq (i + 1) (j + 1) p le_rfl (by omega) (fun k ↦ B k ⟨j + 1, hj₁⟩)
              (fun k ↦ B k ⟨j, hj₀⟩) fun k hk _ ↦
                ih k _ ⟨j + 1, hj₁⟩ ⟨j, hj₀⟩ (by dsimp; omega) (by dsimp; omega)] at hci
          exact le_of_add_le_add_right hci
        have hle2 : B ⟨i + 1, hi₁⟩ ⟨j, hj₀⟩ ≤ B ⟨i, hi₀⟩ ⟨j + 1, hj₁⟩ := by
          have hri := hrow.2 i (lt_min hi₁ (by omega)) (j + 1) (by omega) (by omega)
          have hsub1 := sum_filter_eq_of_zero (B ⟨i + 1, hi₁⟩)
            (fun l ↦ j ≤ l.1 ∧ l.1 + (i + 1) < p) (fun l ↦ j + 1 ≤ l.1 + 1 ∧ l.1 + i + 1 < q)
            (fun l hl ↦ ⟨by omega, by omega⟩)
            (fun l hl1 hl2 ↦ hcol.1 ⟨i + 1, hi₁⟩ l (by dsimp; omega))
          have hsub2 := sum_filter_eq_of_zero (B ⟨i, hi₀⟩)
            (fun l ↦ j + 1 ≤ l.1 ∧ l.1 + i < p) (fun l ↦ j + 1 ≤ l.1 ∧ l.1 + i < q)
            (fun l hl ↦ ⟨hl.1, by omega⟩) (fun l hl1 hl2 ↦ hcol.1 ⟨i, hi₀⟩ l (by dsimp; omega))
          rw [← hsub1, ← hsub2, sum_filter_split_left j (i + 1) p hpq (by omega),
            sum_filter_split_left (j + 1) i p hpq (by omega),
            sum_filter_shift_eq (j + 1) (i + 1) p hpq (by omega) (fun l ↦ B ⟨i + 1, hi₁⟩ l)
              (fun l ↦ B ⟨i, hi₀⟩ l) fun l hl _ ↦
                ih ⟨i + 1, hi₁⟩ ⟨i, hi₀⟩ l _ (by dsimp; omega) (by dsimp; omega)] at hri
          exact le_of_add_le_add_right hri
        exact le_antisymm hle1 hle2
      have hdiag : ∀ k : ℕ, p - (m + 1) < p → k ≤ p - (m + 1) →
          ∀ (hk : k < p) (hdk : p - (m + 1) - k < q),
            B ⟨k, hk⟩ ⟨p - (m + 1) - k, hdk⟩ = B ⟨0, by omega⟩ ⟨p - (m + 1), by omega⟩ := by
        intro k hd hkd hk hdk; induction k with
        | zero => rfl
        | succ k ihk =>
          rw [← hadj k (p - (m + 1) - (k + 1)) hd (by omega) (by omega) hk (by omega) (by omega),
            show (⟨p - (m + 1) - (k + 1) + 1, by omega⟩ : Fin q) =
              ⟨p - (m + 1) - k, by omega⟩ from Fin.ext (by dsimp only; omega)]
          exact ihk (by omega) (by omega) (by omega)
      intro i₁ i₂ j₁ j₂ hle hsum
      by_cases hge : p - m ≤ i₁.1 + j₁.1
      · exact ih i₁ i₂ j₁ j₂ hge hsum
      · have hd : p - (m + 1) < p := by omega
        exact ((congrArg (B i₁) (Fin.ext (by dsimp only; omega))).trans
          (hdiag i₁.1 hd (by omega) i₁.isLt (by omega))).trans
          (((congrArg (B i₂) (Fin.ext (by dsimp only; omega))).trans
            (hdiag i₂.1 hd (by omega) i₂.isLt (by omega))).symm)
  exact fun i₁ i₂ j₁ j₂ hsum _ ↦ hind p i₁ i₂ j₁ j₂ (by simp) hsum

/-- **Standalone matrix anti-diagonal equivalence**: over any cancellative ordered commutative
monoid `R` (in particular `ℕ` and `ℝ`), a `p × q` matrix `B` satisfies both
`SatisfiesMatrixColCond B` and `SatisfiesMatrixRowCond B` if and only if `B` is anti-diagonal
constant (`IsAntiDiagConstMatrix B`). -/
theorem satisfiesMatrixColCond_and_rowCond_iff_isAntiDiagConstMatrix {p q : ℕ} {R : Type*}
    [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
    (B : Matrix (Fin p) (Fin q) R) :
    SatisfiesMatrixColCond B ∧ SatisfiesMatrixRowCond B ↔ IsAntiDiagConstMatrix B := by
  constructor
  · rintro ⟨hcol, hrow⟩
    by_cases hpq : p ≤ q
    · exact colCond_and_rowCond_imp_isAntiDiagConstMatrix_of_le hpq hcol hrow
    · have hqp : q ≤ p := Nat.le_of_not_ge hpq
      rw [← isAntiDiagConstMatrix_transpose_iff]
      exact colCond_and_rowCond_imp_isAntiDiagConstMatrix_of_le hqp
        (satisfiesMatrixRowCond_iff_colCond_transpose.mp hrow)
        (satisfiesMatrixRowCond_iff_colCond_transpose.mpr (by simpa using hcol))
  · intro hB
    exact ⟨isAntiDiagConstMatrix_imp_colCond hB,
      satisfiesMatrixRowCond_iff_colCond_transpose.mpr
        (isAntiDiagConstMatrix_imp_colCond (isAntiDiagConstMatrix_transpose_iff.mpr hB))⟩

/-- **Corollary `coro:cano-cano`**: for a `p × q` nonnegative integer matrix `B` with row sums
`partVec lam` and column sums `partVec mu`, the RSK pair `(Matrix.rskRowsEquiv p q B).1` equals
`(C(mu), C(lam))` if and only if `IsAntiDiagConstMatrix B`. -/
theorem rskRowsEquiv_eq_canonicalRows_iff {n : ℕ} {lam mu : n.Partition}
    {B : Matrix (Fin lam.parts.card) (Fin mu.parts.card) ℕ}
    (hrow : ∀ i : Fin lam.parts.card, ∑ j : Fin mu.parts.card, B i j = partVec lam i)
    (hcol : ∀ j : Fin mu.parts.card, ∑ i : Fin lam.parts.card, B i j = partVec mu j) :
    (Matrix.rskRowsEquiv lam.parts.card mu.parts.card B).1 =
        ((YoungDiagram.ofPartition mu).canonicalRows,
          (YoungDiagram.ofPartition lam).canonicalRows) ↔
      IsAntiDiagConstMatrix B := by
  rw [Prod.ext_iff, rskRowsEquiv_fst_eq_canonicalRows_iff hcol,
    rskRowsEquiv_snd_eq_canonicalRows_iff hrow,
    satisfiesMatrixColCond_and_rowCond_iff_isAntiDiagConstMatrix]

/-- `SemistandardYoungTableau.highestWeight` row-list form of Corollary `coro:cano-cano`. -/
theorem rskRowsEquiv_eq_toRows_highestWeight_iff {n : ℕ} {lam mu : n.Partition}
    {B : Matrix (Fin lam.parts.card) (Fin mu.parts.card) ℕ}
    (hrow : ∀ i : Fin lam.parts.card, ∑ j : Fin mu.parts.card, B i j = partVec lam i)
    (hcol : ∀ j : Fin mu.parts.card, ∑ i : Fin lam.parts.card, B i j = partVec mu j) :
    (Matrix.rskRowsEquiv lam.parts.card mu.parts.card B).1 =
        ((SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition mu)).toRows,
          (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition lam)).toRows) ↔
      IsAntiDiagConstMatrix B := by
  rw [SemistandardYoungTableau.toRows_highestWeight,
    SemistandardYoungTableau.toRows_highestWeight, rskRowsEquiv_eq_canonicalRows_iff hrow hcol]

/-- Dependent `SemistandardYoungTableau.highestWeight` form of Corollary `coro:cano-cano`. -/
theorem rskRowsEquiv_ofRows_eq_highestWeight_iff {n : ℕ} {lam mu : n.Partition}
    {B : Matrix (Fin lam.parts.card) (Fin mu.parts.card) ℕ}
    (hrow : ∀ i : Fin lam.parts.card, ∑ j : Fin mu.parts.card, B i j = partVec lam i)
    (hcol : ∀ j : Fin mu.parts.card, ∑ i : Fin lam.parts.card, B i j = partVec mu j) :
    let res := Matrix.rskRowsEquiv lam.parts.card mu.parts.card B
    ((res.1.1.tableauShape res.2.1 = YoungDiagram.ofPartition mu ∧
          HEq (SemistandardYoungTableau.ofRows res.1.1 res.2.1)
            (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition mu))) ∧
        (res.1.2.tableauShape res.2.2.1 = YoungDiagram.ofPartition lam ∧
          HEq (SemistandardYoungTableau.ofRows res.1.2 res.2.2.1)
            (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition lam)))) ↔
      IsAntiDiagConstMatrix B := by
  intro res
  have h1 := rskRowsEquiv_fst_ofRows_eq_highestWeight_iff hcol
  have h2 := rskRowsEquiv_snd_ofRows_eq_highestWeight_iff hrow
  dsimp only at h1 h2
  dsimp only [res]
  rw [h1, h2, satisfiesMatrixColCond_and_rowCond_iff_isAntiDiagConstMatrix]

private lemma sort_replicate_ge (k a : ℕ) :
    (Multiset.replicate k a).sort (· ≥ ·) = List.replicate k a :=
  List.eq_replicate_iff.mpr ⟨by simp, fun _ hb ↦
    (Multiset.mem_replicate.mp ((Multiset.mem_sort _).mp hb)).2⟩

private lemma ones_two_parts_card : (TauCeti.Nat.Partition.ones 2).parts.card = 2 := by
  rw [TauCeti.Nat.Partition.ones_parts 2, Multiset.card_replicate]

private lemma ones_two_rowLen (i : Fin 2) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).rowLen i.1 = 1 := by
  rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts 2, sort_replicate_ge]
  fin_cases i <;> rfl

private lemma ones_two_canonicalRows :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).canonicalRows = [[0], [1]] := by
  rw [YoungDiagram.canonicalRows_def, YoungDiagram.colLen_zero_ofPartition, ones_two_parts_card]
  have hr0 := ones_two_rowLen 0
  have hr1 := ones_two_rowLen 1
  simp only [Fin.val_zero, Fin.val_one] at hr0 hr1
  rw [show List.range 2 = [0, 1] by rfl, List.map_cons, List.map_cons, List.map_nil, hr0, hr1]
  rfl

/-- Explicit counterexample refuting the prose parenthetical claiming nonzero entries on the first
$m$ anti-diagonals of a canonical-RSK matrix: for $n = 2$, $\lambda = \mu = (1, 1)$, and
$B = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, `B` has row and column sums equal to
`partVec (ones 2)`, produces the canonical RSK pair `(C(lam), C(lam))`, and satisfies
`IsAntiDiagConstMatrix B`, yet `B 0 0 = 0` on the first anti-diagonal (`0 + 0 < min 2 2`). -/
theorem coro_cano_cano_antidiag_nonzero_false :
    let lam : (2 : ℕ).Partition := TauCeti.Nat.Partition.ones 2
    let B : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![0, 1], ![1, 0]]
    lam.parts.card = 2 ∧
      (∀ i : Fin 2, ∑ j : Fin 2, B i j = (YoungDiagram.ofPartition lam).rowLen i.1) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, B i j = (YoungDiagram.ofPartition lam).rowLen j.1) ∧
      (Matrix.rskRowsEquiv 2 2 B).1 =
        ((YoungDiagram.ofPartition lam).canonicalRows,
          (YoungDiagram.ofPartition lam).canonicalRows) ∧
      IsAntiDiagConstMatrix B ∧
      B 0 0 = 0 := by
  intro lam B
  have hcard : lam.parts.card = 2 := ones_two_parts_card
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, B i j = (YoungDiagram.ofPartition lam).rowLen i.1 :=
    fun i ↦ by rw [ones_two_rowLen i]; fin_cases i <;> simp [B]
  have hcol : ∀ j : Fin 2, ∑ i : Fin 2, B i j = (YoungDiagram.ofPartition lam).rowLen j.1 :=
    fun j ↦ by rw [ones_two_rowLen j]; fin_cases j <;> simp [B]
  have had : IsAntiDiagConstMatrix B := by
    rw [isAntiDiagConstMatrix_iff]
    refine ⟨fun i j hij ↦ ?_, fun i₁ i₂ j₁ j₂ hsum hlt ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢; rfl
    · fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
      all_goals simp [B] at hsum hlt ⊢
  have hrsk : (Matrix.rskRowsEquiv 2 2 B).1 =
      ((YoungDiagram.ofPartition lam).canonicalRows,
        (YoungDiagram.ofPartition lam).canonicalRows) := by
    have harr : B.toTwoLineArray = [(0, 1), (1, 0)] := by
      rw [Matrix.toTwoLineArray_def]; simp [B, List.finRange_succ]
    rw [Matrix.rskRowsEquiv_apply_coe, harr, ones_two_canonicalRows,
      show ([(0, 1), (1, 0)] : List (ℕ × ℕ)) = ([] ++ [(0, 1)]) ++ [(1, 0)] by rfl,
      TauCeti.robinsonSchenstedKnuth_append_singleton,
      TauCeti.robinsonSchenstedKnuth_append_singleton, TauCeti.robinsonSchenstedKnuth_nil]
    simp [TauCeti.rowInsert_cons_of_eq_some, TauCeti.rowInsertIndex_cons_of_eq_some]
  exact ⟨hcard, hrow, hcol, hrsk, had, rfl⟩

/-- Negation of the universal prose claim that any matrix yielding canonical RSK tableaux has all
entries on the first `min p q` anti-diagonals nonzero. -/
theorem not_antidiag_nonzero_of_canonical_rsk :
    ¬ ∀ {n : ℕ} (lam mu : n.Partition)
        (B : Matrix (Fin lam.parts.card) (Fin mu.parts.card) ℕ),
        (∀ i, ∑ j, B i j = partVec lam i) →
        (∀ j, ∑ i, B i j = partVec mu j) →
        (Matrix.rskRowsEquiv lam.parts.card mu.parts.card B).1 =
          ((YoungDiagram.ofPartition mu).canonicalRows,
            (YoungDiagram.ofPartition lam).canonicalRows) →
        ∀ (i : Fin lam.parts.card) (j : Fin mu.parts.card),
          i.1 + j.1 < min lam.parts.card mu.parts.card → B i j ≠ 0 := by
  intro hall
  let lam : (2 : ℕ).Partition := TauCeti.Nat.Partition.ones 2
  have hcard : lam.parts.card = 2 := ones_two_parts_card
  let e : Fin 2 ≃ Fin lam.parts.card := finCongr hcard.symm
  let B₀ : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![0, 1], ![1, 0]]
  let B : Matrix (Fin lam.parts.card) (Fin lam.parts.card) ℕ := B₀.reindex e e
  have hrow : ∀ i : Fin lam.parts.card, ∑ j : Fin lam.parts.card, B i j = partVec lam i := by
    intro i; simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, partVec_apply]
    rw [Equiv.sum_comp e.symm]; exact coro_cano_cano_antidiag_nonzero_false.2.1 (e.symm i)
  have hcol : ∀ j : Fin lam.parts.card, ∑ i : Fin lam.parts.card, B i j = partVec lam j := by
    intro j; simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, partVec_apply]
    rw [Equiv.sum_comp e.symm (fun k ↦ B₀ k (e.symm j))]
    exact coro_cano_cano_antidiag_nonzero_false.2.2.1 (e.symm j)
  have had : IsAntiDiagConstMatrix B := by
    have had₀ := isAntiDiagConstMatrix_iff.mp coro_cano_cano_antidiag_nonzero_false.2.2.2.2.1
    rw [isAntiDiagConstMatrix_iff]
    refine ⟨fun i j hij ↦ had₀.1 (e.symm i) (e.symm j) (by simpa [e, hcard] using hij),
      fun i₁ i₂ j₁ j₂ hsum hlt ↦ had₀.2 (e.symm i₁) (e.symm i₂) (e.symm j₁) (e.symm j₂)
        (by simpa [e] using hsum) (by simpa [e, hcard] using hlt)⟩
  exact hall lam lam B hrow hcol ((rskRowsEquiv_eq_canonicalRows_iff hrow hcol).mpr had)
    (e 0) (e 0) (by simp [e, hcard]) (by simp [B, B₀])

end AntiDiagConst

end Papers.arxiv_2510_16278
