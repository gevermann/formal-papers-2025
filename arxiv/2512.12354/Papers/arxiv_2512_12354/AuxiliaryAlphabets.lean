module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354 (v1), https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-!
# Auxiliary Alphabets for Generalized Carlitz--Arndt Compositions

Core definitions, finite enumerations, `Fintype`/`Decidable` instances, and basic `@[simp]` API
for run-length encoding and the two restricted composition alphabets in Sections 3 and 4 of Brian
Hopkins and Aram Tangboonduangjit, *Arndt and Carlitz Compositions*
(`ArndtCarlitz.tex`, `arXiv:2512.12354`):

- **Run-length encoding (`Papers.arxiv_2512_12354.runLengthEncode`)**: collapses contiguous equal
  elements into `(a, c)` runs (`c ≥ 1`).
- **Restricted Pell compositions (`PellPart`, `PellComposition`, `IsLowerPell`,
  `LowerPellComposition`)**: `{1, 1', 2}` compositions satisfying `(Pa)`–`(Pd)`, computable
  enumeration `pellCompositionLists`, finset `lowerPellFinset`, and count `lowerPellCount`.
- **Restricted `{1, 1', 2, 4, 6, ...}` compositions (`EvenOnePart`, `EvenOneComposition`,
  `IsUpperQ`, `UpperQComposition`)**: `{1, 1', 2, 4, 6, ...}` compositions satisfying `(Qa)`–`(Qc)`,
  computable enumeration `evenOneCompositionLists`, finset `upperQFinset`, count `upperQCount`, and
  last-part subtypes `UpperQLastOne`, `UpperQLastEven`.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

/-! ### Run-length encoding on lists -/

section RunLengthEncode

variable {α : Type*} [DecidableEq α]

/-- Run-length encoding of `l`, collapsing maximal contiguous runs into `(a, c)` (`c ≥ 1`). -/
def runLengthEncode : List α → List (α × ℕ)
  | [] => []
  | a :: t => match runLengthEncode t with
    | [] => [(a, 1)]
    | (b, c) :: rest => if a = b then (a, c + 1) :: rest else (a, 1) :: (b, c) :: rest

lemma runLengthEncode_def (l : List α) : runLengthEncode l = match l with
    | [] => []
    | a :: t => match runLengthEncode t with
      | [] => [(a, 1)]
      | (b, c) :: rest => if a = b then (a, c + 1) :: rest else (a, 1) :: (b, c) :: rest := by
  cases l <;> rfl

@[simp, grind =] lemma runLengthEncode_nil : runLengthEncode ([] : List α) = [] := rfl

@[simp, grind =] lemma runLengthEncode_singleton (a : α) : runLengthEncode [a] = [(a, 1)] := rfl

lemma runLengthEncode_cons_nil {a : α} {t : List α} (h : runLengthEncode t = []) :
    runLengthEncode (a :: t) = [(a, 1)] := by rw [runLengthEncode, h]

lemma runLengthEncode_cons_cons {a b : α} {c : ℕ} {t : List α} {rest : List (α × ℕ)}
    (h : runLengthEncode t = (b, c) :: rest) : runLengthEncode (a :: t) =
      if a = b then (a, c + 1) :: rest else (a, 1) :: (b, c) :: rest := by rw [runLengthEncode, h]

@[simp] lemma runLengthEncode_eq_nil_iff {l : List α} : runLengthEncode l = [] ↔ l = [] := by
  cases l with
  | nil => simp
  | cons _ t => cases h : runLengthEncode t with
    | nil => simp [runLengthEncode_cons_nil h]
    | cons p _ => rcases p with ⟨b, c⟩; rw [runLengthEncode_cons_cons h]; split_ifs <;> simp

lemma runLengthEncode_ne_nil_of_ne_nil {l : List α} (hl : l ≠ []) :
    runLengthEncode l ≠ [] := by simpa using hl

end RunLengthEncode

/-! ### Restricted Pell compositions `P_{\ge k}(n)` (Section 3) -/

section PellCompositions

/-- The three-letter alphabet `{1, 1', 2}` of restricted Pell compositions. -/
inductive PellPart : Type
  | /-- Unprimed part of value `1`. -/ one
  | /-- Primed part of value `1`. -/ onePrime
  | /-- Part of value `2`. -/ two
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `PellPart`. -/
instance instFintypePellPart : Fintype PellPart where
  elems := {PellPart.one, PellPart.onePrime, PellPart.two}
  complete x := by cases x <;> simp

/-- Numerical value of a `PellPart` (`1`, `1'`, and `2` map to `1`, `1`, and `2`). -/
def PellPart.val : PellPart → ℕ
  | .one => 1 | .onePrime => 1 | .two => 2

lemma PellPart.val_def (x : PellPart) :
    x.val = match x with | .one => 1 | .onePrime => 1 | .two => 2 := by cases x <;> rfl

@[simp, grind =] lemma PellPart.val_one : PellPart.one.val = 1 := rfl
@[simp, grind =] lemma PellPart.val_onePrime : PellPart.onePrime.val = 1 := rfl
@[simp, grind =] lemma PellPart.val_two : PellPart.two.val = 2 := rfl
lemma PellPart.one_le_val (x : PellPart) : 1 ≤ x.val := by cases x <;> decide
lemma PellPart.val_pos (x : PellPart) : 0 < x.val := x.one_le_val
lemma PellPart.val_le_two (x : PellPart) : x.val ≤ 2 := by cases x <;> decide

/-- A composition of `n` using parts from `{1, 1', 2}`. -/
@[ext] structure PellComposition (n : ℕ) where
  /-- List of `{1, 1', 2}` parts in the composition. -/
  blocks : List PellPart
  /-- The sum of part values equals `n`. -/
  blocks_sum : (blocks.map PellPart.val).sum = n
  deriving DecidableEq

@[simp] theorem PellComposition.blocks_sum_simp {n : ℕ} (p : PellComposition n) :
    (p.blocks.map PellPart.val).sum = n := p.blocks_sum

/-- Auxiliary structural recursion enumerating `{1, 1', 2}` lists of sum `n` with fuel `fuel`. -/
def pellCompositionListsAux : ℕ → ℕ → Finset (List PellPart)
  | _, 0 => {[]}
  | 0, _ + 1 => ∅
  | _ + 1, 1 => {[.one], [.onePrime]}
  | fuel + 1, m + 2 =>
    (pellCompositionListsAux fuel (m + 1)).map ⟨(.one :: ·), List.cons_injective⟩ ∪
      (pellCompositionListsAux fuel (m + 1)).map ⟨(.onePrime :: ·), List.cons_injective⟩ ∪
      (pellCompositionListsAux fuel m).map ⟨(.two :: ·), List.cons_injective⟩

@[simp] lemma pellCompositionListsAux_zero_right (fuel : ℕ) :
    pellCompositionListsAux fuel 0 = {[]} := by cases fuel <;> rfl

@[simp] lemma pellCompositionListsAux_zero_succ (n : ℕ) :
    pellCompositionListsAux 0 (n + 1) = ∅ := rfl

lemma pellCompositionListsAux_succ_zero (fuel : ℕ) :
    pellCompositionListsAux (fuel + 1) 0 = {[]} := rfl

@[simp] lemma pellCompositionListsAux_succ_one (fuel : ℕ) :
    pellCompositionListsAux (fuel + 1) 1 = {[.one], [.onePrime]} := rfl

@[simp] lemma pellCompositionListsAux_succ_add_two (fuel m : ℕ) :
    pellCompositionListsAux (fuel + 1) (m + 2) =
      (pellCompositionListsAux fuel (m + 1)).map ⟨(.one :: ·), List.cons_injective⟩ ∪
        (pellCompositionListsAux fuel (m + 1)).map ⟨(.onePrime :: ·), List.cons_injective⟩ ∪
        (pellCompositionListsAux fuel m).map ⟨(.two :: ·), List.cons_injective⟩ := rfl

/-- The finite set of `{1, 1', 2}` lists whose part values sum to `n`. -/
def pellCompositionLists (n : ℕ) : Finset (List PellPart) := pellCompositionListsAux n n

lemma pellCompositionLists_def (n : ℕ) : pellCompositionLists n = pellCompositionListsAux n n := rfl

private lemma pellPart_sum_eq_zero_iff {l : List PellPart} :
    (l.map PellPart.val).sum = 0 ↔ l = [] := by
  cases l with | nil => simp | cons x _ => cases x <;> simp

lemma mem_pellCompositionListsAux {fuel n : ℕ} (hn : n ≤ fuel) {l : List PellPart} :
    l ∈ pellCompositionListsAux fuel n ↔ (l.map PellPart.val).sum = n := by
  induction fuel generalizing n l with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [pellPart_sum_eq_zero_iff]
  | succ fuel ih =>
    rcases n with _ | _ | m
    · simp [pellPart_sum_eq_zero_iff]
    · simp only [Nat.zero_add, pellCompositionListsAux_succ_one, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨by rintro (rfl | rfl) <;> rfl, fun h ↦ ?_⟩
      cases l with
      | nil => simp at h
      | cons x t => cases x with
        | one | onePrime =>
          simp only [List.map_cons, PellPart.val_one, PellPart.val_onePrime, List.sum_cons] at h
          obtain rfl : t = [] := pellPart_sum_eq_zero_iff.mp (by omega); simp
        | two => simp only [List.map_cons, PellPart.val_two, List.sum_cons] at h; omega
    · simp only [pellCompositionListsAux_succ_add_two, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) <;>
          (rw [ih (by omega)] at ht; simp [ht]; omega)
      · cases l with
        | nil => simp at h
        | cons x t => simp only [List.map_cons, List.sum_cons] at h; cases x with
          | one => left; left; exact ⟨t, (ih (by omega)).mpr (by simp at h; omega), rfl⟩
          | onePrime => left; right; exact ⟨t, (ih (by omega)).mpr (by simp at h; omega), rfl⟩
          | two => right; exact ⟨t, (ih (by omega)).mpr (by simp at h; omega), rfl⟩

/-- Computable `Fintype` instance on `PellComposition n`. -/
instance instFintypePellComposition (n : ℕ) : Fintype (PellComposition n) where
  elems := (pellCompositionLists n).attach.map
    ⟨fun s ↦ ⟨s.1, (mem_pellCompositionListsAux le_rfl).mp s.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg PellComposition.blocks h)⟩
  complete p := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨p.blocks, (mem_pellCompositionListsAux le_rfl).mpr p.blocks_sum, rfl⟩

/-- Condition `(Pa)`: the first part of a restricted Pell composition is not `2`. -/
def pellCondA (l : List PellPart) : Prop := l.head? ≠ some .two

lemma pellCondA_def (l : List PellPart) : pellCondA l ↔ l.head? ≠ some .two := Iff.rfl
@[simp] lemma pellCondA_nil : pellCondA [] := by simp [pellCondA]
@[simp, grind =] lemma pellCondA_cons (a : PellPart) (t : List PellPart) :
    pellCondA (a :: t) ↔ a ≠ .two := by simp [pellCondA]

/-- Decidability of condition `(Pa)`. -/
instance instDecidablePredPellCondA : DecidablePred pellCondA :=
  fun l ↦ inferInstanceAs (Decidable (l.head? ≠ some .two))

/-- Condition `(Pb)`: neither `(1, 1')` nor `(1', 1)` occurs as adjacent elements. -/
def pellCondB : List PellPart → Prop
  | [] => True | [_] => True
  | a :: b :: t => ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one)) ∧ pellCondB (b :: t)

lemma pellCondB_def (l : List PellPart) : pellCondB l ↔ match l with
    | [] => True | [_] => True
    | a :: b :: t => ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one)) ∧
        pellCondB (b :: t) := by cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] lemma pellCondB_nil : pellCondB [] := trivial
@[simp] lemma pellCondB_singleton (a : PellPart) : pellCondB [a] := trivial
@[simp] lemma pellCondB_cons_cons (a b : PellPart) (t : List PellPart) : pellCondB (a :: b :: t) ↔
    ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one)) ∧ pellCondB (b :: t) := Iff.rfl

/-- Decidability of condition `(Pb)`. -/
instance instDecidablePredPellCondB : DecidablePred pellCondB
  | [] => isTrue trivial | [_] => isTrue trivial
  | a :: b :: t => match instDecidablePredPellCondB (b :: t) with
    | isTrue ht => if h : ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one)) then
        isTrue ⟨h, ht⟩ else isFalse fun h' ↦ h h'.1
    | isFalse ht => isFalse fun h' ↦ ht h'.2

/-- Condition `(Pc)`: except possibly at the end, every run of `1` or `1'` has length `≥ k`. -/
def pellCondC (k : ℕ) (l : List PellPart) : Prop :=
  ∀ p ∈ (runLengthEncode l).dropLast, (p.1 = .one ∨ p.1 = .onePrime) → k ≤ p.2

lemma pellCondC_def (k : ℕ) (l : List PellPart) : pellCondC k l ↔
    ∀ p ∈ (runLengthEncode l).dropLast, (p.1 = .one ∨ p.1 = .onePrime) → k ≤ p.2 := Iff.rfl

@[simp] lemma pellCondC_nil (k : ℕ) : pellCondC k [] := by simp [pellCondC]
@[simp] lemma pellCondC_singleton (k : ℕ) (a : PellPart) : pellCondC k [a] := by simp [pellCondC]

/-- Decidability of condition `(Pc)`. -/
instance instDecidablePredPellCondC (k : ℕ) : DecidablePred (pellCondC k) :=
  fun l ↦ inferInstanceAs (Decidable
    (∀ p ∈ (runLengthEncode l).dropLast, (p.1 = .one ∨ p.1 = .onePrime) → k ≤ p.2))

/-- Condition `(Pd)`: the last part is not `1'`. -/
def pellCondD (l : List PellPart) : Prop := l.getLast? ≠ some .onePrime

lemma pellCondD_def (l : List PellPart) : pellCondD l ↔ l.getLast? ≠ some .onePrime := Iff.rfl
@[simp] lemma pellCondD_nil : pellCondD [] := by simp [pellCondD]
@[simp] lemma pellCondD_singleton_iff (a : PellPart) : pellCondD [a] ↔ a ≠ .onePrime := by
  simp [pellCondD]

/-- Decidability of condition `(Pd)`. -/
instance instDecidablePredPellCondD : DecidablePred pellCondD :=
  fun l ↦ inferInstanceAs (Decidable (l.getLast? ≠ some .onePrime))

/-- Membership predicate defining `P_{\ge k}(n)` via conditions `(Pa)`–`(Pd)`. -/
def IsLowerPell (k : ℕ) {n : ℕ} (p : PellComposition n) : Prop :=
  pellCondA p.blocks ∧ pellCondB p.blocks ∧ pellCondC k p.blocks ∧ pellCondD p.blocks

lemma isLowerPell_def (k : ℕ) {n : ℕ} (p : PellComposition n) : IsLowerPell k p ↔
    pellCondA p.blocks ∧ pellCondB p.blocks ∧ pellCondC k p.blocks ∧ pellCondD p.blocks := Iff.rfl

@[simp, grind =] lemma isLowerPell_iff (k : ℕ) {n : ℕ} (p : PellComposition n) : IsLowerPell k p ↔
    pellCondA p.blocks ∧ pellCondB p.blocks ∧ pellCondC k p.blocks ∧ pellCondD p.blocks := Iff.rfl

/-- Decidability of `IsLowerPell k`. -/
instance instDecidablePredIsLowerPell (k n : ℕ) : DecidablePred (IsLowerPell k (n := n)) :=
  fun p ↦ inferInstanceAs (Decidable
    (pellCondA p.blocks ∧ pellCondB p.blocks ∧ pellCondC k p.blocks ∧ pellCondD p.blocks))

/-- The subtype of restricted Pell compositions `P_{\ge k}(n)`. -/
abbrev LowerPellComposition (k n : ℕ) : Type := { p : PellComposition n // IsLowerPell k p }

/-- Finite set of restricted Pell compositions in `P_{\ge k}(n)`. -/
def lowerPellFinset (k n : ℕ) : Finset (PellComposition n) := Finset.univ.filter (IsLowerPell k)

lemma lowerPellFinset_def (k n : ℕ) :
    lowerPellFinset k n = Finset.univ.filter (IsLowerPell k) := rfl

@[simp, grind =] lemma mem_lowerPellFinset_iff {k n : ℕ} {p : PellComposition n} :
    p ∈ lowerPellFinset k n ↔ IsLowerPell k p := by simp [lowerPellFinset]

/-- Cardinality `p_{\ge k}(n) = |P_{\ge k}(n)|`. -/
def lowerPellCount (k n : ℕ) : ℕ := Fintype.card (LowerPellComposition k n)

lemma lowerPellCount_def (k n : ℕ) :
    lowerPellCount k n = Fintype.card (LowerPellComposition k n) := rfl

end PellCompositions

/-! ### Restricted `{1, 1', 2, 4, 6, ...}` compositions `Q_{\le k}(n)` (Section 4) -/

section EvenOneCompositions

/-- The infinite alphabet `{1, 1', 2, 4, 6, ...}` of Section 4, where `evenSucc m` has value
`2 * (m + 1)`. -/
inductive EvenOnePart : Type
  | /-- Unprimed part of value `1`. -/ one
  | /-- Primed part of value `1`. -/ onePrime
  | /-- Positive even part of value `2 * (m + 1)`. -/ evenSucc (m : ℕ)
  deriving DecidableEq, Repr

/-- Numerical value of an `EvenOnePart`. -/
def EvenOnePart.val : EvenOnePart → ℕ
  | .one => 1 | .onePrime => 1 | .evenSucc m => 2 * (m + 1)

lemma EvenOnePart.val_def (x : EvenOnePart) :
    x.val = match x with | .one => 1 | .onePrime => 1 | .evenSucc m => 2 * (m + 1) := by
  cases x <;> rfl

@[simp, grind =] lemma EvenOnePart.val_one : EvenOnePart.one.val = 1 := rfl
@[simp, grind =] lemma EvenOnePart.val_onePrime : EvenOnePart.onePrime.val = 1 := rfl
@[simp, grind =] lemma EvenOnePart.val_evenSucc (m : ℕ) :
    (EvenOnePart.evenSucc m).val = 2 * (m + 1) := rfl
lemma EvenOnePart.one_le_val (x : EvenOnePart) : 1 ≤ x.val := by
  cases x with | one | onePrime => decide | evenSucc m => simp only [val_evenSucc]; omega
lemma EvenOnePart.val_pos (x : EvenOnePart) : 0 < x.val := x.one_le_val

/-- Boolean predicate testing whether an `EvenOnePart` is an even part `.evenSucc m`. -/
def EvenOnePart.isEven : EvenOnePart → Bool
  | .one => false | .onePrime => false | .evenSucc _ => true

lemma EvenOnePart.isEven_def (x : EvenOnePart) :
    x.isEven = match x with | .one => false | .onePrime => false | .evenSucc _ => true := by
  cases x <;> rfl

@[simp, grind =] lemma EvenOnePart.isEven_one : EvenOnePart.one.isEven = false := rfl
@[simp, grind =] lemma EvenOnePart.isEven_onePrime : EvenOnePart.onePrime.isEven = false := rfl
@[simp, grind =] lemma EvenOnePart.isEven_evenSucc (m : ℕ) :
    (EvenOnePart.evenSucc m).isEven = true := rfl
lemma EvenOnePart.isEven_eq_true_iff (x : EvenOnePart) :
    x.isEven = true ↔ ∃ m, x = .evenSucc m := by cases x <;> simp
lemma EvenOnePart.isEven_eq_false_iff (x : EvenOnePart) :
    x.isEven = false ↔ x = .one ∨ x = .onePrime := by cases x <;> simp

/-- A composition of `n` using parts from `{1, 1', 2, 4, 6, ...}`. -/
@[ext] structure EvenOneComposition (n : ℕ) where
  /-- List of `{1, 1', 2, 4, 6, ...}` parts in the composition. -/
  blocks : List EvenOnePart
  /-- The sum of part values equals `n`. -/
  blocks_sum : (blocks.map EvenOnePart.val).sum = n
  deriving DecidableEq

@[simp] theorem EvenOneComposition.blocks_sum_simp {n : ℕ} (q : EvenOneComposition n) :
    (q.blocks.map EvenOnePart.val).sum = n := q.blocks_sum

/-- Auxiliary structural recursion enumerating `{1, 1', 2, 4, 6, ...}` lists of sum `n`. -/
def evenOneCompositionListsAux : ℕ → ℕ → Finset (List EvenOnePart)
  | _, 0 => {[]}
  | 0, _ + 1 => ∅
  | fuel + 1, n + 1 =>
    (evenOneCompositionListsAux fuel n).map ⟨(.one :: ·), List.cons_injective⟩ ∪
      (evenOneCompositionListsAux fuel n).map ⟨(.onePrime :: ·), List.cons_injective⟩ ∪
      (Finset.range ((n + 1) / 2)).biUnion fun m ↦
        (evenOneCompositionListsAux fuel (n + 1 - 2 * (m + 1))).map
          ⟨(.evenSucc m :: ·), List.cons_injective⟩

@[simp] lemma evenOneCompositionListsAux_zero_right (fuel : ℕ) :
    evenOneCompositionListsAux fuel 0 = {[]} := by cases fuel <;> rfl

@[simp] lemma evenOneCompositionListsAux_zero_succ (n : ℕ) :
    evenOneCompositionListsAux 0 (n + 1) = ∅ := rfl

lemma evenOneCompositionListsAux_succ_zero (fuel : ℕ) :
    evenOneCompositionListsAux (fuel + 1) 0 = {[]} := rfl

@[simp] lemma evenOneCompositionListsAux_succ_succ (fuel n : ℕ) :
    evenOneCompositionListsAux (fuel + 1) (n + 1) =
      (evenOneCompositionListsAux fuel n).map ⟨(.one :: ·), List.cons_injective⟩ ∪
        (evenOneCompositionListsAux fuel n).map ⟨(.onePrime :: ·), List.cons_injective⟩ ∪
        (Finset.range ((n + 1) / 2)).biUnion fun m ↦
          (evenOneCompositionListsAux fuel (n + 1 - 2 * (m + 1))).map
            ⟨(.evenSucc m :: ·), List.cons_injective⟩ := rfl

/-- The finite set of `{1, 1', 2, 4, 6, ...}` lists whose part values sum to `n`. -/
def evenOneCompositionLists (n : ℕ) : Finset (List EvenOnePart) :=
  evenOneCompositionListsAux n n

lemma evenOneCompositionLists_def (n : ℕ) :
    evenOneCompositionLists n = evenOneCompositionListsAux n n := rfl

private lemma evenOnePart_sum_eq_zero_iff {l : List EvenOnePart} :
    (l.map EvenOnePart.val).sum = 0 ↔ l = [] := by
  cases l with | nil => simp | cons x _ => cases x <;> simp

lemma mem_evenOneCompositionListsAux {fuel n : ℕ} (hn : n ≤ fuel)
    {l : List EvenOnePart} :
    l ∈ evenOneCompositionListsAux fuel n ↔ (l.map EvenOnePart.val).sum = n := by
  induction fuel generalizing n l with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [evenOnePart_sum_eq_zero_iff]
  | succ fuel ih =>
    rcases n with _ | n
    · simp [evenOnePart_sum_eq_zero_iff]
    · simp only [evenOneCompositionListsAux_succ_succ, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨m, hm, t, ht, rfl⟩) <;>
          (rw [ih (by omega)] at ht; simp [ht]; omega)
      · cases l with
        | nil => simp at h
        | cons x t => simp only [List.map_cons, List.sum_cons] at h; cases x with
          | one => left; left; exact ⟨t, (ih (by omega)).mpr (by simp at h; omega), rfl⟩
          | onePrime => left; right; exact ⟨t, (ih (by omega)).mpr (by simp at h; omega), rfl⟩
          | evenSucc m =>
            right; rw [EvenOnePart.val_evenSucc] at h
            exact ⟨m, by omega, t, (ih (by omega)).mpr (by omega), rfl⟩

/-- Computable `Fintype` instance on `EvenOneComposition n`. -/
instance instFintypeEvenOneComposition (n : ℕ) : Fintype (EvenOneComposition n) where
  elems := (evenOneCompositionLists n).attach.map
    ⟨fun s ↦ ⟨s.1, (mem_evenOneCompositionListsAux le_rfl).mp s.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg EvenOneComposition.blocks h)⟩
  complete q := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨q.blocks, (mem_evenOneCompositionListsAux le_rfl).mpr q.blocks_sum, rfl⟩

/-- Condition `(Qa)`: neither `(1, 1')` nor `(1', 1)` occurs as adjacent elements. -/
def upperQCondA : List EvenOnePart → Prop
  | [] => True | [_] => True
  | a :: b :: t => ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one)) ∧
      upperQCondA (b :: t)

lemma upperQCondA_def (l : List EvenOnePart) : upperQCondA l ↔ match l with
    | [] => True | [_] => True
    | a :: b :: t => ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one)) ∧
        upperQCondA (b :: t) := by cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] lemma upperQCondA_nil : upperQCondA [] := trivial
@[simp] lemma upperQCondA_singleton (a : EvenOnePart) : upperQCondA [a] := trivial
@[simp] lemma upperQCondA_cons_cons (a b : EvenOnePart) (t : List EvenOnePart) :
    upperQCondA (a :: b :: t) ↔
      ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one)) ∧ upperQCondA (b :: t) := Iff.rfl

/-- Decidability of condition `(Qa)`. -/
instance instDecidablePredUpperQCondA : DecidablePred upperQCondA
  | [] => isTrue trivial | [_] => isTrue trivial
  | a :: b :: t => match instDecidablePredUpperQCondA (b :: t) with
    | isTrue ht => if h : ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one)) then
        isTrue ⟨h, ht⟩ else isFalse fun h' ↦ h h'.1
    | isFalse ht => isFalse fun h' ↦ ht h'.2

/-- Condition `(Qb)`: except possibly at the end, every run of `1` or `1'` has length `≤ k`. -/
def upperQCondB (k : ℕ) (l : List EvenOnePart) : Prop :=
  ∀ p ∈ (runLengthEncode l).dropLast, (p.1 = .one ∨ p.1 = .onePrime) → p.2 ≤ k

lemma upperQCondB_def (k : ℕ) (l : List EvenOnePart) : upperQCondB k l ↔
    ∀ p ∈ (runLengthEncode l).dropLast, (p.1 = .one ∨ p.1 = .onePrime) → p.2 ≤ k := Iff.rfl

@[simp] lemma upperQCondB_nil (k : ℕ) : upperQCondB k [] := by simp [upperQCondB]
@[simp] lemma upperQCondB_singleton (k : ℕ) (a : EvenOnePart) : upperQCondB k [a] := by
  simp [upperQCondB]

/-- Decidability of condition `(Qb)`. -/
instance instDecidablePredUpperQCondB (k : ℕ) : DecidablePred (upperQCondB k) :=
  fun l ↦ inferInstanceAs (Decidable
    (∀ p ∈ (runLengthEncode l).dropLast, (p.1 = .one ∨ p.1 = .onePrime) → p.2 ≤ k))

/-- Condition `(Qc)`: the last part is either `1` or an even number (not `1'`). -/
def upperQCondC (l : List EvenOnePart) : Prop := l.getLast? ≠ some .onePrime

lemma upperQCondC_def (l : List EvenOnePart) :
    upperQCondC l ↔ l.getLast? ≠ some .onePrime := Iff.rfl
@[simp] lemma upperQCondC_nil : upperQCondC [] := by simp [upperQCondC]
@[simp] lemma upperQCondC_singleton_iff (a : EvenOnePart) :
    upperQCondC [a] ↔ a ≠ .onePrime := by simp [upperQCondC]

/-- Decidability of condition `(Qc)`. -/
instance instDecidablePredUpperQCondC : DecidablePred upperQCondC :=
  fun l ↦ inferInstanceAs (Decidable (l.getLast? ≠ some .onePrime))

/-- Membership predicate defining `Q_{\le k}(n)` via conditions `(Qa)`–`(Qc)`. -/
def IsUpperQ (k : ℕ) {n : ℕ} (q : EvenOneComposition n) : Prop :=
  upperQCondA q.blocks ∧ upperQCondB k q.blocks ∧ upperQCondC q.blocks

lemma isUpperQ_def (k : ℕ) {n : ℕ} (q : EvenOneComposition n) : IsUpperQ k q ↔
    upperQCondA q.blocks ∧ upperQCondB k q.blocks ∧ upperQCondC q.blocks := Iff.rfl

@[simp, grind =] lemma isUpperQ_iff (k : ℕ) {n : ℕ} (q : EvenOneComposition n) : IsUpperQ k q ↔
    upperQCondA q.blocks ∧ upperQCondB k q.blocks ∧ upperQCondC q.blocks := Iff.rfl

/-- Decidability of `IsUpperQ k`. -/
instance instDecidablePredIsUpperQ (k n : ℕ) : DecidablePred (IsUpperQ k (n := n)) :=
  fun q ↦ inferInstanceAs (Decidable
    (upperQCondA q.blocks ∧ upperQCondB k q.blocks ∧ upperQCondC q.blocks))

/-- The subtype of restricted compositions `Q_{\le k}(n)`. -/
abbrev UpperQComposition (k n : ℕ) : Type := { q : EvenOneComposition n // IsUpperQ k q }

/-- Finite set of restricted compositions in `Q_{\le k}(n)`. -/
def upperQFinset (k n : ℕ) : Finset (EvenOneComposition n) := Finset.univ.filter (IsUpperQ k)

lemma upperQFinset_def (k n : ℕ) :
    upperQFinset k n = Finset.univ.filter (IsUpperQ k) := rfl

@[simp, grind =] lemma mem_upperQFinset_iff {k n : ℕ} {q : EvenOneComposition n} :
    q ∈ upperQFinset k n ↔ IsUpperQ k q := by simp [upperQFinset]

/-- Cardinality `q_{\le k}(n) = |Q_{\le k}(n)|`. -/
def upperQCount (k n : ℕ) : ℕ := Fintype.card (UpperQComposition k n)

lemma upperQCount_def (k n : ℕ) :
    upperQCount k n = Fintype.card (UpperQComposition k n) := rfl

/-- Compositions in `Q_{\le k}(n)` whose last part is `1`. -/
abbrev UpperQLastOne (k n : ℕ) : Type :=
  { q : UpperQComposition k n // q.1.blocks.getLast? = some .one }

/-- Cardinality `|Q^1_{\le k}(n)|`. -/
def upperQLastOneCount (k n : ℕ) : ℕ := Fintype.card (UpperQLastOne k n)

lemma upperQLastOneCount_def (k n : ℕ) :
    upperQLastOneCount k n = Fintype.card (UpperQLastOne k n) := rfl

lemma getLast?_exists_evenSucc_iff (l : List EvenOnePart) :
    (∃ m, l.getLast? = some (.evenSucc m)) ↔ l.getLast?.any EvenOnePart.isEven = true := by
  cases l.getLast? with | none => simp | some _ => simp [EvenOnePart.isEven_eq_true_iff]

/-- Decidability via `EvenOnePart.isEven` for lists ending in an even part. -/
instance instDecidablePredGetLastEvenSucc :
    DecidablePred (fun l : List EvenOnePart ↦ ∃ m, l.getLast? = some (.evenSucc m)) :=
  fun l ↦ decidable_of_iff (l.getLast?.any EvenOnePart.isEven = true)
    (getLast?_exists_evenSucc_iff l).symm

/-- Decidability via `EvenOnePart.isEven` for `UpperQComposition k n` ending in an even part. -/
instance instDecidablePredUpperQLastEven (k n : ℕ) :
    DecidablePred (fun q : UpperQComposition k n ↦ ∃ m, q.1.blocks.getLast? = some (.evenSucc m)) :=
  fun q ↦ instDecidablePredGetLastEvenSucc q.1.blocks

/-- Compositions in `Q_{\le k}(n)` whose last part is even (`2, 4, 6, ...`). -/
abbrev UpperQLastEven (k n : ℕ) : Type :=
  { q : UpperQComposition k n // ∃ m, q.1.blocks.getLast? = some (.evenSucc m) }

/-- Cardinality `|Q^e_{\le k}(n)|`. -/
def upperQLastEvenCount (k n : ℕ) : ℕ := Fintype.card (UpperQLastEven k n)

lemma upperQLastEvenCount_def (k n : ℕ) :
    upperQLastEvenCount k n = Fintype.card (UpperQLastEven k n) := rfl

end EvenOneCompositions

end Papers.arxiv_2512_12354
