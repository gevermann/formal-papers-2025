module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Hiroto Fujimaru, Shunsuke
   Inenaga, "Constant sensitivity on the CDAWGs", arXiv:2502.05915,
   https://arxiv.org/abs/2502.05915. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import Papers.arxiv_2502_05915.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto

/-!
# Single-Character Edits, Crossing Occurrences, and Maximal-Repeat Partition

This module formalizes Section 3 of Rikuya Hamai, Hiroto Fujimaru, and Shunsuke Inenaga,
*Constant sensitivity on the CDAWGs* (`arXiv:2502.05915`, `main.tex`), bridging single-character
edits directly to `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`.

## Main definitions

* `SingleEditKind`, `SingleEdit`, `SingleEdit.src`, `SingleEdit.tgt`, `SingleEdit.leftCut`,
  `SingleEdit.rightCut`: unified parameterization of single-character insertion, deletion, and
  substitution.
* `paperCrossOccs`, `cutCrossOccs`, `rightCutOccs`, `leftCutOccs`: crossing occurrences
  (Definition 1) and cut-aligned crossing occurrences.
* `CrossingType`, `classifyCrossingType`: Types (i)–(v) of crossing occurrences (Definition 2).
* `newMaxRepeats`, `newN1`, `newN2`, `newN3`, `newN3B`, `newN3A`, `existingMaxRepeats`,
  `existingQ1`, `existingQ2`: the partition of $\mathsf{M}(T') \setminus \{T'\}$
  (`def:new_maximal_repeats`, `def:existing_maximal_repeats`).

## Main results

* `editDist_unit_eq_one_iff`: unit-cost Levenshtein edit distance equals `1` iff the two strings
  are related by a `SingleEdit`.
* `cdawgSize_tgt_eq_sum_three_parts`: decomposition of $\mathsf{e}(T')$ into the sums over
  $\mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$, $\mathsf{N}_2 \cup \mathsf{Q}$, and
  $\mathsf{N}_{3\mathrm{B}}$.
-/

public section

namespace Papers.arxiv_2502_05915

open Cslib.Algorithms.Lean.EditDistance

/-! ### Single-character edits -/

/-- The kind of single-character edit operation transforming `T` into `T'`. -/
inductive SingleEditKind (α : Type*) where
  /-- Insert character `b`. -/
  | ins (b : α)
  /-- Delete character `a`. -/
  | del (a : α)
  /-- Substitute distinct character `a` with `b`. -/
  | sub (a b : α) (hne : a ≠ b)

/-- A single-character edit at position `left.length` (0-indexed) between `src` ($T$) and
`tgt` ($T'$). -/
@[ext]
structure SingleEdit (α : Type*) where
  /-- Unchanged prefix before the edit position. -/
  left : List α
  /-- Unchanged suffix after the edit position. -/
  right : List α
  /-- The edit operation performed between `left` and `right`. -/
  kind : SingleEditKind α

namespace SingleEdit

variable {α : Type*}

/-- The original string $T$ before the edit. -/
def src (E : SingleEdit α) : List α :=
  match E.kind with
  | .ins _ => E.left ++ E.right
  | .del a => E.left ++ [a] ++ E.right
  | .sub a _ _ => E.left ++ [a] ++ E.right

/-- Evaluating `SingleEdit.src` on an insertion edit. -/
theorem src_ins (l r : List α) (b : α) :
    (SingleEdit.mk l r (.ins b)).src = l ++ r := by rfl

/-- Evaluating `SingleEdit.src` on a deletion edit. -/
theorem src_del (l r : List α) (a : α) :
    (SingleEdit.mk l r (.del a)).src = l ++ [a] ++ r := by rfl

/-- Evaluating `SingleEdit.src` on a substitution edit. -/
theorem src_sub (l r : List α) (a b : α) (hne : a ≠ b) :
    (SingleEdit.mk l r (.sub a b hne)).src = l ++ [a] ++ r := by rfl

/-- The edited string $T'$ after the edit. -/
def tgt (E : SingleEdit α) : List α :=
  match E.kind with
  | .ins b => E.left ++ [b] ++ E.right
  | .del _ => E.left ++ E.right
  | .sub _ b _ => E.left ++ [b] ++ E.right

/-- Evaluating `SingleEdit.tgt` on an insertion edit. -/
theorem tgt_ins (l r : List α) (b : α) :
    (SingleEdit.mk l r (.ins b)).tgt = l ++ [b] ++ r := by rfl

/-- Evaluating `SingleEdit.tgt` on a deletion edit. -/
theorem tgt_del (l r : List α) (a : α) :
    (SingleEdit.mk l r (.del a)).tgt = l ++ r := by rfl

/-- Evaluating `SingleEdit.tgt` on a substitution edit. -/
theorem tgt_sub (l r : List α) (a b : α) (hne : a ≠ b) :
    (SingleEdit.mk l r (.sub a b hne)).tgt = l ++ [b] ++ r := by rfl

/-- The 0-indexed left boundary of the edit in `E.tgt` (equals `E.left.length`, i.e. $i - 1$ in
the paper's 1-indexed notation). -/
def leftCut (E : SingleEdit α) : ℕ :=
  E.left.length

theorem leftCut_eq (E : SingleEdit α) : E.leftCut = E.left.length := by rfl

/-- The 0-indexed right boundary of the edit in `E.tgt` (`E.left.length` for deletion,
`E.left.length + 1` for insertion and substitution). -/
def rightCut (E : SingleEdit α) : ℕ :=
  match E.kind with
  | .del _ => E.left.length
  | .ins _ => E.left.length + 1
  | .sub _ _ _ => E.left.length + 1

/-- Evaluating `SingleEdit.rightCut` on an insertion edit. -/
theorem rightCut_ins (l r : List α) (b : α) :
    (SingleEdit.mk l r (.ins b)).rightCut = l.length + 1 := by rfl

/-- Evaluating `SingleEdit.rightCut` on a deletion edit. -/
theorem rightCut_del (l r : List α) (a : α) :
    (SingleEdit.mk l r (.del a)).rightCut = l.length := by rfl

/-- Evaluating `SingleEdit.rightCut` on a substitution edit. -/
theorem rightCut_sub (l r : List α) (a b : α) (hne : a ≠ b) :
    (SingleEdit.mk l r (.sub a b hne)).rightCut = l.length + 1 := by rfl

theorem leftCut_le_rightCut (E : SingleEdit α) : E.leftCut ≤ E.rightCut := by
  cases h : E.kind <;> simp [leftCut, rightCut, h]

theorem rightCut_le_leftCut_add_one (E : SingleEdit α) : E.rightCut ≤ E.leftCut + 1 := by
  cases h : E.kind <;> simp [leftCut, rightCut, h]

theorem rightCut_le_tgt_length (E : SingleEdit α) : E.rightCut ≤ E.tgt.length := by
  cases h : E.kind <;> simp [rightCut, tgt, h]

theorem leftCut_le_tgt_length (E : SingleEdit α) : E.leftCut ≤ E.tgt.length :=
  E.leftCut_le_rightCut.trans E.rightCut_le_tgt_length

theorem left_isPrefix_src (E : SingleEdit α) : E.left <+: E.src := by
  cases h : E.kind <;> simp [src, h, List.append_assoc]

theorem right_isSuffix_src (E : SingleEdit α) : E.right <:+ E.src := by
  cases h : E.kind <;> simp only [src, h]
  · exact List.suffix_append E.left E.right
  · exact List.suffix_append _ E.right
  · exact List.suffix_append _ E.right

theorem left_isPrefix_tgt (E : SingleEdit α) : E.left <+: E.tgt := by
  cases h : E.kind <;> simp [tgt, h, List.append_assoc]

theorem right_isSuffix_tgt (E : SingleEdit α) : E.right <:+ E.tgt := by
  cases h : E.kind <;> simp only [tgt, h]
  · exact List.suffix_append _ E.right
  · exact List.suffix_append E.left E.right
  · exact List.suffix_append _ E.right

theorem take_leftCut_tgt (E : SingleEdit α) : E.tgt.take E.leftCut = E.left := by
  cases h : E.kind <;> simp [tgt, leftCut, h, List.append_assoc]

theorem drop_rightCut_tgt (E : SingleEdit α) : E.tgt.drop E.rightCut = E.right := by
  cases h : E.kind <;> simp [tgt, rightCut, h]

theorem tgt_length_eq (E : SingleEdit α) : E.tgt.length = E.rightCut + E.right.length := by
  cases h : E.kind <;> simp [tgt, rightCut, h] <;> omega

theorem tgt_length_le_src_add_one (E : SingleEdit α) : E.tgt.length ≤ E.src.length + 1 := by
  cases h : E.kind <;> simp [src, tgt, h] <;> omega

theorem left_add_right_le_src_length (E : SingleEdit α) :
    E.left.length + E.right.length ≤ E.src.length := by
  cases h : E.kind <;> simp [src, h]

/-- Reverse a single-character edit (swapping `src` and `tgt`). -/
def symm (E : SingleEdit α) : SingleEdit α where
  left := E.left
  right := E.right
  kind := match E.kind with
    | .ins b => .del b
    | .del a => .ins a
    | .sub a b hne => .sub b a hne.symm

theorem symm_src (E : SingleEdit α) : E.symm.src = E.tgt := by
  cases h : E.kind <;> simp [symm, src, tgt, h]

theorem symm_tgt (E : SingleEdit α) : E.symm.tgt = E.src := by
  cases h : E.kind <;> simp [symm, src, tgt, h]

theorem extract_le_leftCut_eq_left (E : SingleEdit α) {a b : ℕ} (hb : b ≤ E.leftCut) :
    E.tgt.extract a b = E.left.extract a b := by
  have h1 : E.tgt = E.left ++ E.tgt.drop E.leftCut := by
    rw [← E.take_leftCut_tgt, List.take_append_drop]
  conv_lhs => rw [h1]
  exact List.extract_append_right E.left _ hb

theorem extract_ge_rightCut_eq_right (E : SingleEdit α) {a b : ℕ} (ha : E.rightCut ≤ a) :
    E.tgt.extract a b = E.right.extract (a - E.rightCut) (b - E.rightCut) := by
  have h1 : E.tgt = E.tgt.take E.rightCut ++ E.right := by
    rw [← E.drop_rightCut_tgt, List.take_append_drop]
  have hlen : (E.tgt.take E.rightCut).length = E.rightCut :=
    List.length_take_of_le E.rightCut_le_tgt_length
  conv_lhs => rw [h1]
  by_cases hab : a ≤ b
  · conv_lhs =>
      rw [show a = (E.tgt.take E.rightCut).length + (a - E.rightCut) by omega,
        show b = (E.tgt.take E.rightCut).length + (b - E.rightCut) by omega]
    exact List.extract_append_left _ E.right _ _
  · simp only [List.extract_eq_take_drop]
    rw [show b - a = 0 by omega, show b - E.rightCut - (a - E.rightCut) = 0 by omega,
      List.take_zero, List.take_zero]

theorem src_ne_tgt (E : SingleEdit α) : E.src ≠ E.tgt := by
  cases h : E.kind with
  | ins b =>
    intro heq
    have := congrArg List.length heq
    simp [src, tgt, h] at this
  | del a =>
    intro heq
    have := congrArg List.length heq
    simp [src, tgt, h] at this
  | sub a b hne =>
    intro heq
    simp only [src, tgt, h, List.append_assoc, List.append_cancel_left_eq,
      List.cons_append, List.nil_append, List.cons.injEq] at heq
    exact hne heq.1

end SingleEdit

/-! ### Equivalence with `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit` -/

private def idScript {α : Type*} (x : List α) : EditScript α :=
  x.map fun a ↦ .sub a a

private theorem idScript_src {α : Type*} (x : List α) : EditScript.src (idScript x) = x := by
  induction x with
  | nil => simp [idScript]
  | cons a x ih =>
    rw [idScript, List.map_cons, EditScript.src_cons, EditOp.src, List.singleton_append]
    exact congrArg (a :: ·) ih

private theorem idScript_tgt {α : Type*} (x : List α) : EditScript.tgt (idScript x) = x := by
  induction x with
  | nil => simp [idScript]
  | cons a x ih =>
    rw [idScript, List.map_cons, EditScript.tgt_cons, EditOp.tgt, List.singleton_append]
    exact congrArg (a :: ·) ih

section EditDistBridge

variable {α : Type*} [DecidableEq α]

private theorem editScript_src_eq_tgt_of_cost_zero {s : EditScript α}
    (h : EditScript.cost Costs.unit s = 0) : EditScript.src s = EditScript.tgt s := by
  induction s with
  | nil => simp
  | cons o s ih =>
    cases o with
    | del a =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_del] at h
      omega
    | ins b =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_ins] at h
      omega
    | sub a b =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_sub] at h
      split_ifs at h with hab
      · subst hab
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt,
          List.singleton_append]
        exact congrArg (a :: ·) (ih (by omega))
      · omega

private theorem idScript_cost (x : List α) : EditScript.cost Costs.unit (idScript x) = 0 := by
  induction x with
  | nil => simp [idScript]
  | cons a x ih =>
    rw [idScript, List.map_cons, EditScript.cost_cons, EditOp.cost, Costs.unit_sub_self,
      Nat.zero_add]
    exact ih

theorem editDist_unit_eq_zero_iff {T T' : List α} :
    editDist Costs.unit T T' = 0 ↔ T = T' := by
  constructor
  · intro h
    have hspec := optScript_spec (Costs.unit (α := α)) T T'
    rw [h] at hspec
    have heq := editScript_src_eq_tgt_of_cost_zero hspec.2.2
    rw [hspec.1, hspec.2.1] at heq
    exact heq
  · rintro rfl
    have hle := editDist_le_cost (Costs.unit (α := α)) (idScript T)
    rw [idScript_src, idScript_tgt, idScript_cost] at hle
    exact Nat.le_zero.mp hle

private theorem singleEdit_of_editScript_cost_one {s : EditScript α}
    (h : EditScript.cost Costs.unit s = 1) :
    ∃ E : SingleEdit α, E.src = EditScript.src s ∧ E.tgt = EditScript.tgt s := by
  induction s with
  | nil => simp at h
  | cons o s ih =>
    cases o with
    | del a =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_del] at h
      have h0 : EditScript.cost Costs.unit s = 0 := by omega
      have heq := editScript_src_eq_tgt_of_cost_zero h0
      refine ⟨⟨[], EditScript.src s, .del a⟩, ?_, ?_⟩
      · simp [SingleEdit.src, EditOp.src]
      · simp [SingleEdit.tgt, EditOp.tgt, heq]
    | ins b =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_ins] at h
      have h0 : EditScript.cost Costs.unit s = 0 := by omega
      have heq := editScript_src_eq_tgt_of_cost_zero h0
      refine ⟨⟨[], EditScript.src s, .ins b⟩, ?_, ?_⟩
      · simp [SingleEdit.src, EditOp.src]
      · simp [SingleEdit.tgt, EditOp.tgt, heq]
    | sub a b =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_sub] at h
      split_ifs at h with hab
      · subst hab
        obtain ⟨E, hsrc, htgt⟩ := ih (by omega)
        refine ⟨⟨a :: E.left, E.right, E.kind⟩, ?_, ?_⟩
        · cases hk : E.kind <;>
            simp [SingleEdit.src, hk] at hsrc ⊢ <;>
            simp [EditOp.src, hsrc]
        · cases hk : E.kind <;>
            simp [SingleEdit.tgt, hk] at htgt ⊢ <;>
            simp [EditOp.tgt, htgt]
      · have h0 : EditScript.cost Costs.unit s = 0 := by omega
        have heq := editScript_src_eq_tgt_of_cost_zero h0
        refine ⟨⟨[], EditScript.src s, .sub a b hab⟩, ?_, ?_⟩
        · simp [SingleEdit.src, EditOp.src]
        · simp [SingleEdit.tgt, EditOp.tgt, heq]

/-- Two strings have unit-cost Levenshtein edit distance `1` if and only if one is obtained from
the other by a single insertion, deletion, or substitution (`SingleEdit`). -/
theorem editDist_unit_eq_one_iff {T T' : List α} :
    editDist Costs.unit T T' = 1 ↔ ∃ E : SingleEdit α, E.src = T ∧ E.tgt = T' := by
  constructor
  · intro h
    have hspec := optScript_spec (Costs.unit (α := α)) T T'
    rw [h] at hspec
    obtain ⟨E, hsrc, htgt⟩ := singleEdit_of_editScript_cost_one hspec.2.2
    exact ⟨E, hsrc.trans hspec.1, htgt.trans hspec.2.1⟩
  · rintro ⟨E, rfl, rfl⟩
    have hne : editDist Costs.unit E.src E.tgt ≠ 0 := by
      rw [ne_eq, editDist_unit_eq_zero_iff]
      exact E.src_ne_tgt
    let op : EditOp α := match E.kind with
      | .ins b => .ins b
      | .del a => .del a
      | .sub a b _ => .sub a b
    let s : EditScript α := idScript E.left ++ [op] ++ idScript E.right
    have hsrc : s.src = E.src := by
      cases h : E.kind <;>
        simp [s, op, h, SingleEdit.src, EditScript.src_append, idScript_src, EditOp.src]
    have htgt : s.tgt = E.tgt := by
      cases h : E.kind <;>
        simp [s, op, h, SingleEdit.tgt, EditScript.tgt_append, idScript_tgt, EditOp.tgt]
    have hcost : s.cost Costs.unit = 1 := by
      cases h : E.kind with
      | ins b =>
        simp [s, op, h, EditScript.cost_append, idScript_cost, EditOp.cost, Costs.unit_ins]
      | del a =>
        simp [s, op, h, EditScript.cost_append, idScript_cost, EditOp.cost, Costs.unit_del]
      | sub a b hab =>
        simp [s, op, h, EditScript.cost_append, idScript_cost, EditOp.cost, Costs.unit_sub, hab]
    have hle : editDist Costs.unit E.src E.tgt ≤ 1 := by
      rw [← hsrc, ← htgt, ← hcost]
      exact editDist_le_cost Costs.unit s
    omega

/-! ### Crossing occurrences and the five crossing types (Definitions 1 and 2) -/

/-- The paper's crossing occurrences of `x` in `E.tgt` (Definition 1): starting positions `l` where
`x` occurs in `E.tgt` and touches or contains the edited position
(`l ≤ E.rightCut ∧ E.leftCut ≤ l + x.length`). -/
def paperCrossOccs (E : SingleEdit α) (x : List α) : Finset ℕ :=
  (occPositions E.tgt x).filter fun l ↦ l ≤ E.rightCut ∧ E.leftCut ≤ l + x.length

/-- Cut-crossing occurrences of `x` in `T'` with respect to a cut position `c`:
starting positions `l` with `l ≤ c ∧ c ≤ l + x.length`. -/
def cutCrossOccs (T' : List α) (c : ℕ) (x : List α) : Finset ℕ :=
  (occPositions T' x).filter fun l ↦ l ≤ c ∧ c ≤ l + x.length

/-- Right-cut crossing occurrences of `x` in `E.tgt` (at `E.rightCut`). -/
def rightCutOccs (E : SingleEdit α) (x : List α) : Finset ℕ :=
  cutCrossOccs E.tgt E.rightCut x

/-- Left-cut crossing occurrences of `x` in `E.tgt` (at `E.leftCut`). -/
def leftCutOccs (E : SingleEdit α) (x : List α) : Finset ℕ :=
  cutCrossOccs E.tgt E.leftCut x

theorem mem_paperCrossOccs {E : SingleEdit α} {x : List α} {l : ℕ} :
    l ∈ paperCrossOccs E x ↔
      l ∈ occPositions E.tgt x ∧ l ≤ E.rightCut ∧ E.leftCut ≤ l + x.length := by
  simp [paperCrossOccs]

theorem mem_cutCrossOccs {T' x : List α} {c l : ℕ} :
    l ∈ cutCrossOccs T' c x ↔
      l ∈ occPositions T' x ∧ l ≤ c ∧ c ≤ l + x.length := by
  simp [cutCrossOccs]

theorem mem_rightCutOccs {E : SingleEdit α} {x : List α} {l : ℕ} :
    l ∈ rightCutOccs E x ↔
      l ∈ occPositions E.tgt x ∧ l ≤ E.rightCut ∧ E.rightCut ≤ l + x.length :=
  mem_cutCrossOccs

theorem mem_leftCutOccs {E : SingleEdit α} {x : List α} {l : ℕ} :
    l ∈ leftCutOccs E x ↔
      l ∈ occPositions E.tgt x ∧ l ≤ E.leftCut ∧ E.leftCut ≤ l + x.length :=
  mem_cutCrossOccs

theorem rightCutOccs_subset_paperCrossOccs (E : SingleEdit α) (x : List α) :
    rightCutOccs E x ⊆ paperCrossOccs E x := by
  intro l hl
  rw [mem_rightCutOccs] at hl
  rw [mem_paperCrossOccs]
  exact ⟨hl.1, hl.2.1, E.leftCut_le_rightCut.trans hl.2.2⟩

theorem leftCutOccs_subset_paperCrossOccs (E : SingleEdit α) (x : List α) :
    leftCutOccs E x ⊆ paperCrossOccs E x := by
  intro l hl
  rw [mem_leftCutOccs] at hl
  rw [mem_paperCrossOccs]
  exact ⟨hl.1, hl.2.1.trans E.leftCut_le_rightCut, hl.2.2⟩

/-- The set of left-extension characters realized by occurrences in `S`. -/
def leftExtsOf (T' : List α) (S : Finset ℕ) : Finset α :=
  S.biUnion fun l ↦
    if 0 < l then
      match T'[l - 1]? with
      | some a => {a}
      | none => ∅
    else ∅

/-- The set of right-extension characters of `x` realized by occurrences in `S`. -/
def rightExtsOf (T' x : List α) (S : Finset ℕ) : Finset α :=
  S.biUnion fun l ↦
    match T'[l + x.length]? with
    | some a => {a}
    | none => ∅

theorem mem_leftExtsOf {T' : List α} {S : Finset ℕ} {a : α} :
    a ∈ leftExtsOf T' S ↔ ∃ l ∈ S, 0 < l ∧ T'[l - 1]? = some a := by
  rw [leftExtsOf, Finset.mem_biUnion]
  constructor
  · rintro ⟨l, hl, ha⟩
    split_ifs at ha with hpos
    · cases hget : T'[l - 1]? with
      | none => simp [hget] at ha
      | some c =>
        simp only [hget, Finset.mem_singleton] at ha
        subst ha
        exact ⟨l, hl, hpos, hget⟩
    · simp at ha
  · rintro ⟨l, hl, hpos, hget⟩
    exact ⟨l, hl, by simp [hpos, hget]⟩

theorem mem_rightExtsOf {T' x : List α} {S : Finset ℕ} {a : α} :
    a ∈ rightExtsOf T' x S ↔ ∃ l ∈ S, T'[l + x.length]? = some a := by
  rw [rightExtsOf, Finset.mem_biUnion]
  constructor
  · rintro ⟨l, hl, ha⟩
    cases hget : T'[l + x.length]? with
    | none => simp [hget] at ha
    | some c =>
      simp only [hget, Finset.mem_singleton] at ha
      subst ha
      exact ⟨l, hl, hget⟩
  · rintro ⟨l, hl, hget⟩
    exact ⟨l, hl, by simp [hget]⟩

theorem leftExtsOf_subset_leftExtFinset {T' x : List α} {S : Finset ℕ}
    (hS : S ⊆ occPositions T' x) : leftExtsOf T' S ⊆ leftExtFinset T' x := by
  intro a ha
  obtain ⟨l, hl, hpos, hget⟩ := mem_leftExtsOf.mp ha
  rw [mem_leftExtFinset, isInfix_iff_occPositions_nonempty]
  have hocc := hS hl
  have hle := occPositions_le hocc
  refine ⟨l - 1, occPositions_cons.mpr ⟨by omega, hget, ?_⟩⟩
  rwa [Nat.sub_add_cancel hpos]

theorem rightExtsOf_subset_rightExtFinset {T' x : List α} {S : Finset ℕ}
    (hS : S ⊆ occPositions T' x) : rightExtsOf T' x S ⊆ rightExtFinset T' x := by
  intro a ha
  obtain ⟨l, hl, hget⟩ := mem_rightExtsOf.mp ha
  rw [mem_rightExtFinset, isInfix_iff_occPositions_nonempty]
  exact ⟨l, occPositions_concat.mpr ⟨hS hl, hget⟩⟩

@[simp] theorem rightExtsOf_empty (T' x : List α) : rightExtsOf T' x ∅ = ∅ := by
  simp [rightExtsOf]

theorem rightExtsOf_singleton_card_le (T' x : List α) (l : ℕ) :
    (rightExtsOf T' x {l}).card ≤ 1 := by
  cases h : T'[l + x.length]? <;> simp [rightExtsOf, h]

/-- Left-maximality restricted to an occurrence set `S`: either `0 ∈ S` or `S` yields at least two
distinct preceding characters in `T'`. -/
@[expose] def isLeftMaxOn (T' : List α) (S : Finset ℕ) : Prop :=
  0 ∈ S ∨ 2 ≤ (leftExtsOf T' S).card

/-- Right-maximality restricted to an occurrence set `S`: either some `l ∈ S` reaches `T'.length`
or `S` yields at least two distinct following characters in `T'`. -/
@[expose] def isRightMaxOn (T' x : List α) (S : Finset ℕ) : Prop :=
  (∃ l ∈ S, l + x.length = T'.length) ∨ 2 ≤ (rightExtsOf T' x S).card

instance instDecidableIsLeftMaxOn (T' : List α) (S : Finset ℕ) :
    Decidable (isLeftMaxOn T' S) := by
  unfold isLeftMaxOn; infer_instance

instance instDecidableIsRightMaxOn (T' x : List α) (S : Finset ℕ) :
    Decidable (isRightMaxOn T' x S) := by
  unfold isRightMaxOn; infer_instance

/-- The five crossing types from Definition 2 of the paper. -/
inductive CrossingType where
  /-- Type (i): at most one crossing occurrence. -/
  | type1
  /-- Type (ii): ≥ 2 crossing occurrences, neither left- nor right-maximal on them. -/
  | type2
  /-- Type (iii): ≥ 2 crossing occurrences, right-maximal but not left-maximal on them. -/
  | type3
  /-- Type (iv): ≥ 2 crossing occurrences, left-maximal but not right-maximal on them. -/
  | type4
  /-- Type (v): ≥ 2 crossing occurrences, both left- and right-maximal on them. -/
  | type5
  deriving DecidableEq, Repr

/-- Classify a crossing-occurrence set `S` into Types (i)–(v) (Definition 2). -/
def classifyCrossingType (T' x : List α) (S : Finset ℕ) : CrossingType :=
  if S.card ≤ 1 then .type1
  else
    match decide (isLeftMaxOn T' S), decide (isRightMaxOn T' x S) with
    | false, false => .type2
    | false, true => .type3
    | true, false => .type4
    | true, true => .type5

theorem classifyCrossingType_eq_type5_iff {T' x : List α} {S : Finset ℕ} :
    classifyCrossingType T' x S = .type5 ↔
      2 ≤ S.card ∧ isLeftMaxOn T' S ∧ isRightMaxOn T' x S := by
  unfold classifyCrossingType
  by_cases h1 : S.card ≤ 1
  · simp [h1]; omega
  · have h2 : 2 ≤ S.card := by omega
    by_cases hL : isLeftMaxOn T' S <;> by_cases hR : isRightMaxOn T' x S <;>
      simp [h1, h2, hL, hR]

theorem classifyCrossingType_type123_iff {T' x : List α} {S : Finset ℕ} :
    (classifyCrossingType T' x S = .type1 ∨ classifyCrossingType T' x S = .type2 ∨
      classifyCrossingType T' x S = .type3) ↔
      S.card ≤ 1 ∨ ¬ isLeftMaxOn T' S := by
  unfold classifyCrossingType
  by_cases h1 : S.card ≤ 1
  · simp [h1]
  · by_cases hL : isLeftMaxOn T' S <;> by_cases hR : isRightMaxOn T' x S <;>
      simp [h1, hL, hR]

theorem classifyCrossingType_type45_iff {T' x : List α} {S : Finset ℕ} :
    (classifyCrossingType T' x S = .type4 ∨ classifyCrossingType T' x S = .type5) ↔
      2 ≤ S.card ∧ isLeftMaxOn T' S := by
  unfold classifyCrossingType
  by_cases h1 : S.card ≤ 1
  · simp [h1]; omega
  · have h2 : 2 ≤ S.card := by omega
    by_cases hL : isLeftMaxOn T' S <;> by_cases hR : isRightMaxOn T' x S <;>
      simp [h1, h2, hL, hR]

theorem classifyCrossingType_type124_iff {T' x : List α} {S : Finset ℕ} :
    (classifyCrossingType T' x S = .type1 ∨ classifyCrossingType T' x S = .type2 ∨
      classifyCrossingType T' x S = .type4) ↔
      S.card ≤ 1 ∨ ¬ isRightMaxOn T' x S := by
  unfold classifyCrossingType
  by_cases h1 : S.card ≤ 1
  · simp [h1]
  · by_cases hL : isLeftMaxOn T' S <;> by_cases hR : isRightMaxOn T' x S <;>
      simp [h1, hL, hR]

theorem classifyCrossingType_type35_iff {T' x : List α} {S : Finset ℕ} :
    (classifyCrossingType T' x S = .type3 ∨ classifyCrossingType T' x S = .type5) ↔
      2 ≤ S.card ∧ isRightMaxOn T' x S := by
  unfold classifyCrossingType
  by_cases h1 : S.card ≤ 1
  · simp [h1]; omega
  · have h2 : 2 ≤ S.card := by omega
    by_cases hL : isLeftMaxOn T' S <;> by_cases hR : isRightMaxOn T' x S <;>
      simp [h1, h2, hL, hR]

theorem classifyCrossingType_eq_type1_iff {T' x : List α} {S : Finset ℕ} :
    classifyCrossingType T' x S = .type1 ↔ S.card ≤ 1 := by
  unfold classifyCrossingType
  by_cases h1 : S.card ≤ 1
  · simp [h1]
  · by_cases hL : isLeftMaxOn T' S <;> by_cases hR : isRightMaxOn T' x S <;>
      simp [h1, hL, hR]

theorem not_isRightMaxOn_of_classifyCrossingType_eq_type4 {T' x : List α} {S : Finset ℕ}
    (h : classifyCrossingType T' x S = .type4) : ¬ isRightMaxOn T' x S := by
  unfold classifyCrossingType at h
  by_cases h1 : S.card ≤ 1
  · simp [h1] at h
  · by_cases hL : isLeftMaxOn T' S <;> by_cases hR : isRightMaxOn T' x S <;>
      simp [h1, hL, hR] at h
    exact hR

/-! ### Partition of maximal repeats in `T'` (Definitions 3 and 4) -/

/-- $\mathsf{N} = (\mathsf{M}(T') \setminus \mathsf{M}(T)) \setminus \{T'\}$:
the set of new maximal repeats in $T'$ (`def:new_maximal_repeats`). -/
def newMaxRepeats (E : SingleEdit α) : Finset (List α) :=
  (maxSubstrFinset E.tgt \ maxSubstrFinset E.src).erase E.tgt

/-- $\mathsf{N}_1 = \mathsf{N} \cap \mathsf{RightM}(T)$. -/
def newN1 (E : SingleEdit α) : Finset (List α) :=
  newMaxRepeats E ∩ rightMaxFinset E.src

/-- $\mathsf{N}_2 = \mathsf{N} \cap \mathsf{LeftM}(T)$. -/
def newN2 (E : SingleEdit α) : Finset (List α) :=
  newMaxRepeats E ∩ leftMaxFinset E.src

/-- $\mathsf{N}_3 = \mathsf{N} \setminus (\mathsf{N}_1 \cup \mathsf{N}_2)$. -/
def newN3 (E : SingleEdit α) : Finset (List α) :=
  newMaxRepeats E \ (newN1 E ∪ newN2 E)

/-- $\mathsf{N}_{3\mathrm{B}}$: strings $x \in \mathsf{N}_3$ that are of Type (v) with respect to
the paper's crossing occurrences and have no right-extension in $T'$ outside those crossing
occurrences (`def:new_maximal_repeats`). -/
def newN3B (E : SingleEdit α) : Finset (List α) :=
  (newN3 E).filter fun x ↦
    classifyCrossingType E.tgt x (paperCrossOccs E x) = .type5 ∧
      rightExtFinset E.tgt x ⊆ rightExtsOf E.tgt x (paperCrossOccs E x)

/-- $\mathsf{N}_{3\mathrm{A}} = \mathsf{N}_3 \setminus \mathsf{N}_{3\mathrm{B}}$. -/
def newN3A (E : SingleEdit α) : Finset (List α) :=
  newN3 E \ newN3B E

/-- $\mathsf{Q} = (\mathsf{M}(T') \cap \mathsf{M}(T)) \setminus \{T'\}$:
the set of existing maximal repeats in $T'$ (`def:existing_maximal_repeats`). -/
def existingMaxRepeats (E : SingleEdit α) : Finset (List α) :=
  (maxSubstrFinset E.tgt ∩ maxSubstrFinset E.src).erase E.tgt

/-- $\mathsf{Q}_1 = \{x \in \mathsf{Q} \mid \mathsf{d}_{T'}(x) > \mathsf{d}_T(x)\}$. -/
def existingQ1 (E : SingleEdit α) : Finset (List α) :=
  (existingMaxRepeats E).filter fun x ↦ outDeg E.src x < outDeg E.tgt x

/-- $\mathsf{Q}_2 = \{x \in \mathsf{Q} \mid \mathsf{d}_{T'}(x) \le \mathsf{d}_T(x)\}$. -/
def existingQ2 (E : SingleEdit α) : Finset (List α) :=
  (existingMaxRepeats E).filter fun x ↦ outDeg E.tgt x ≤ outDeg E.src x

theorem mem_newMaxRepeats {E : SingleEdit α} {x : List α} :
    x ∈ newMaxRepeats E ↔
      IsMaximalSubstring E.tgt x ∧ ¬ IsMaximalSubstring E.src x ∧ x ≠ E.tgt := by
  simp only [newMaxRepeats, Finset.mem_erase, Finset.mem_sdiff, mem_maxSubstrFinset]
  tauto

theorem mem_newN1 {E : SingleEdit α} {x : List α} :
    x ∈ newN1 E ↔ x ∈ newMaxRepeats E ∧ IsRightMaximal E.src x := by
  simp [newN1, mem_rightMaxFinset]

theorem mem_newN2 {E : SingleEdit α} {x : List α} :
    x ∈ newN2 E ↔ x ∈ newMaxRepeats E ∧ IsLeftMaximal E.src x := by
  simp [newN2, mem_leftMaxFinset]

theorem not_isLeftMaximal_of_mem_newN1 {E : SingleEdit α} {x : List α} (hx : x ∈ newN1 E) :
    ¬ IsLeftMaximal E.src x := by
  obtain ⟨hN, hR⟩ := mem_newN1.mp hx
  intro hL
  exact (mem_newMaxRepeats.mp hN).2.1 ⟨hL, hR⟩

theorem not_isRightMaximal_of_mem_newN2 {E : SingleEdit α} {x : List α} (hx : x ∈ newN2 E) :
    ¬ IsRightMaximal E.src x := by
  obtain ⟨hN, hL⟩ := mem_newN2.mp hx
  intro hR
  exact (mem_newMaxRepeats.mp hN).2.1 ⟨hL, hR⟩

theorem mem_newN3 {E : SingleEdit α} {x : List α} :
    x ∈ newN3 E ↔
      x ∈ newMaxRepeats E ∧ ¬ IsRightMaximal E.src x ∧ ¬ IsLeftMaximal E.src x := by
  simp only [newN3, Finset.mem_sdiff, Finset.mem_union, mem_newN1, mem_newN2]
  tauto

theorem mem_newN3B {E : SingleEdit α} {x : List α} :
    x ∈ newN3B E ↔
      x ∈ newN3 E ∧
        classifyCrossingType E.tgt x (paperCrossOccs E x) = .type5 ∧
        rightExtFinset E.tgt x ⊆ rightExtsOf E.tgt x (paperCrossOccs E x) := by
  simp [newN3B]

theorem mem_newN3A {E : SingleEdit α} {x : List α} :
    x ∈ newN3A E ↔ x ∈ newN3 E ∧ x ∉ newN3B E := by
  simp [newN3A]

theorem mem_existingMaxRepeats {E : SingleEdit α} {x : List α} :
    x ∈ existingMaxRepeats E ↔
      IsMaximalSubstring E.tgt x ∧ IsMaximalSubstring E.src x ∧ x ≠ E.tgt := by
  simp only [existingMaxRepeats, Finset.mem_erase, Finset.mem_inter, mem_maxSubstrFinset]
  tauto

theorem mem_existingQ1 {E : SingleEdit α} {x : List α} :
    x ∈ existingQ1 E ↔ x ∈ existingMaxRepeats E ∧ outDeg E.src x < outDeg E.tgt x := by
  simp [existingQ1]

theorem mem_existingQ2 {E : SingleEdit α} {x : List α} :
    x ∈ existingQ2 E ↔ x ∈ existingMaxRepeats E ∧ outDeg E.tgt x ≤ outDeg E.src x := by
  simp [existingQ2]

theorem disjoint_newN1_newN2 (E : SingleEdit α) : Disjoint (newN1 E) (newN2 E) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact not_isLeftMaximal_of_mem_newN1 h1 (mem_newN2.mp h2).2

theorem disjoint_newN3A_newN3B (E : SingleEdit α) : Disjoint (newN3A E) (newN3B E) :=
  Finset.sdiff_disjoint

theorem disjoint_newN1_union_newN3A_newN2_union_Q (E : SingleEdit α) :
    Disjoint (newN1 E ∪ newN3A E) (newN2 E ∪ existingMaxRepeats E) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_union.mp hx1 with h1 | h3a
  · rcases Finset.mem_union.mp hx2 with h2 | hq
    · exact not_isLeftMaximal_of_mem_newN1 h1 (mem_newN2.mp h2).2
    · exact (mem_newMaxRepeats.mp (mem_newN1.mp h1).1).2.1 (mem_existingMaxRepeats.mp hq).2.1
  · have h3 := (mem_newN3A.mp h3a).1
    rcases Finset.mem_union.mp hx2 with h2 | hq
    · exact (mem_newN3.mp h3).2.2 (mem_newN2.mp h2).2
    · exact (mem_newMaxRepeats.mp (mem_newN3.mp h3).1).2.1 (mem_existingMaxRepeats.mp hq).2.1

theorem disjoint_newN1_union_newN3A_newN3B (E : SingleEdit α) :
    Disjoint (newN1 E ∪ newN3A E) (newN3B E) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx3b
  rcases Finset.mem_union.mp hx1 with h1 | h3a
  · exact (mem_newN3.mp (mem_newN3B.mp hx3b).1).2.1 (mem_newN1.mp h1).2
  · exact (mem_newN3A.mp h3a).2 hx3b

theorem disjoint_newN2_union_Q_newN3B (E : SingleEdit α) :
    Disjoint (newN2 E ∪ existingMaxRepeats E) (newN3B E) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx3b
  have h3 := (mem_newN3B.mp hx3b).1
  rcases Finset.mem_union.mp hx1 with h2 | hq
  · exact (mem_newN3.mp h3).2.2 (mem_newN2.mp h2).2
  · exact (mem_newMaxRepeats.mp (mem_newN3.mp h3).1).2.1 (mem_existingMaxRepeats.mp hq).2.1

theorem partition_maxSubstr_tgt (E : SingleEdit α) :
    (maxSubstrFinset E.tgt).erase E.tgt =
      (newN1 E ∪ newN3A E) ∪ (newN2 E ∪ existingMaxRepeats E) ∪ newN3B E := by
  ext x
  simp only [Finset.mem_erase, mem_maxSubstrFinset, Finset.mem_union, mem_newN1, mem_newN3A,
    mem_newN3, mem_newN2, mem_newN3B, mem_existingMaxRepeats, mem_newMaxRepeats]
  by_cases hne : x = E.tgt
  · simp [hne]
  by_cases htgt : IsMaximalSubstring E.tgt x
  · by_cases hsrc : IsMaximalSubstring E.src x
    · simp [hne, htgt, hsrc]
    · by_cases hR : IsRightMaximal E.src x
      · simp [hne, htgt, hsrc, hR]
      · by_cases hL : IsLeftMaximal E.src x
        · simp [hne, htgt, hsrc, hR, hL]
        · by_cases hB :
            classifyCrossingType E.tgt x (paperCrossOccs E x) = .type5 ∧
              rightExtFinset E.tgt x ⊆ rightExtsOf E.tgt x (paperCrossOccs E x)
          · simp [hne, htgt, hsrc, hR, hL, hB]
          · simp [hne, htgt, hsrc, hR, hL, hB]
  · simp [hne, htgt]

/-- The CDAWG size of `E.tgt` decomposes as the sum of out-degrees over the three disjoint
families $\mathsf{N}_1 \cup \mathsf{N}_{3\mathrm{A}}$, $\mathsf{N}_2 \cup \mathsf{Q}$, and
$\mathsf{N}_{3\mathrm{B}}$. -/
theorem cdawgSize_tgt_eq_sum_three_parts (E : SingleEdit α) :
    cdawgSize E.tgt =
      (∑ x ∈ newN1 E ∪ newN3A E, outDeg E.tgt x) +
      (∑ x ∈ newN2 E ∪ existingMaxRepeats E, outDeg E.tgt x) +
      (∑ x ∈ newN3B E, outDeg E.tgt x) := by
  rw [cdawgSize_eq_sum_erase, partition_maxSubstr_tgt]
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr
    ⟨disjoint_newN1_union_newN3A_newN3B E, disjoint_newN2_union_Q_newN3B E⟩)]
  rw [Finset.sum_union (disjoint_newN1_union_newN3A_newN2_union_Q E)]

end EditDistBridge

end Papers.arxiv_2502_05915
