module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Lacina, Grace Stadnyk,
   "Equivalences and Distinctions in Lexicographic Shellability of Posets", arXiv:2503.22110
   (v1), https://arxiv.org/abs/2503.22110v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22110.ExamplesBasic
public import Mathlib.Order.Sum.Order

import Mathlib.Tactic.FinCases

/-!
# Examples of Shellable Posets: `Q_nongrad`, Ordinal Sums, and `thm:cc but not cl posets`

Formalization of the nongraded 12-element poset `Q_nongrad` (`nongradedccnotclex`, `L443-610`),
the ordinal sum construction (`L629`) using Mathlib's `P ⊕ₗ Q` (`Sum.Lex`), and the main separation
theorems (`thm:cc but not cl posets`, `L613-615`) from Lacina and Stadnyk, *Equivalences and
Distinctions in Lexicographic Shellability of Posets* (`arXiv:2503.22110v1`):

- `QNongrad` (`nongradedccnotclex`): a nongraded 12-element poset (maximal chains of lengths `5`
  and `7`) that is EC-shellable (hence CC- and TCL-shellable) via `qNongradEC` and dual
  EL-shellable via `qNongradDualEL`, yet fails atom-ordering condition (2) and hence is not
  CL-shellable and admits no RAO or GRAO.
- Ordinal sum `P ⊕ₗ Q` (`Sum.Lex`): preserves `GradeOrder ℕ`, `IsECLabeling`
  (`ordinalSum_isECLabeling`), and failure of atom-ordering condition (2), yielding both graded
  (`PGrad ⊕ₗ PGradᵒᵈ`) and nongraded (`QNongrad ⊕ₗ QNongradᵒᵈ`) EC/CC/TCL-shellable posets that
  are neither CL-shellable nor dual CL-shellable.
- Headline theorems `exists_graded_ccShellable_not_clShellable`,
  `exists_nongraded_ccShellable_not_clShellable`, and `thm_cc_but_not_cl_posets`.

## Source correspondence

- `ct-hershstadnyk.tex`:
  - Section 3 (`nongradedccnotclex`, L443-610; `thm:cc but not cl posets`, L613-635):
    `QNongrad`, `not_graded_qNongrad`, `isEmpty_gradeOrder_qNongrad`, `qNongradEC`,
    `qNongradDualEL`, `isECLabeling_qNongradEC`, `not_satisfiesAtomOrderCond2_qNongrad`,
    `not_isCLShellable_qNongrad`, `isELLabeling_qNongradDualEL`, `ordinalSumEdge`,
    `ordinalSum_isECLabeling`, `exists_graded_ec_neither_cl_nor_dual_cl`,
    `exists_nongraded_ec_neither_cl_nor_dual_cl`, `exists_graded_ccShellable_not_clShellable`,
    `exists_nongraded_ccShellable_not_clShellable`, `thm_cc_but_not_cl_posets`.
-/

public section

namespace Papers.arxiv_2503_22110

open Order

/-! ### 4. Nongraded 12-element poset `Q_nongrad` (`nongradedccnotclex`, `L443-610`) -/

section QNongradSection

/-- Nongraded 12-element poset `Q_nongrad` (`0=bot`, `1=c`, `2=d`, `3=x33`, `4=y'`, `5=x74`,
`6=x36`, `7=y`, `8=x76`, `9=x38`, `10=x78`, `11=top`). -/
structure QNongrad where
  /-- Underlying `Fin 12` index. -/
  val : Fin 12
  deriving DecidableEq

instance : Fintype QNongrad :=
  Fintype.ofEquiv (Fin 12) ⟨QNongrad.mk, QNongrad.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- Bitmask helper for upward closures in `QNongrad`. -/
@[expose] def maskOf (l : List (Fin 12)) : BitVec 12 :=
  l.foldl (fun acc i ↦ acc ||| BitVec.ofNat 12 (1 <<< i.1)) 0

/-- Upward-closure bitmask on `QNongrad`. -/
@[expose] def qNongradMask (x : QNongrad) : BitVec 12 :=
  match x.val.1 with
  | 0 => maskOf [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | 1 => maskOf [1, 3, 4, 6, 7, 9, 10, 11]
  | 2 => maskOf [2, 4, 5, 6, 7, 8, 9, 10, 11]
  | 3 => maskOf [3, 4, 6, 9, 11]
  | 4 => maskOf [4, 6, 9, 11]
  | 5 => maskOf [5, 6, 7, 8, 9, 10, 11]
  | 6 => maskOf [6, 9, 11]
  | 7 => maskOf [7, 9, 10, 11]
  | 8 => maskOf [8, 9, 10, 11]
  | 9 => maskOf [9, 11]
  | 10 => maskOf [10, 11]
  | _ => maskOf [11]

instance : PartialOrder QNongrad where
  le x y := (qNongradMask x &&& qNongradMask y) = qNongradMask y
  le_refl x := BitVec.and_self (x := qNongradMask x)
  le_trans x y z h₁ h₂ := by
    rw [← h₂, ← BitVec.and_assoc, h₁, h₂]
  le_antisymm x y h₁ h₂ := by
    have heq : qNongradMask x = qNongradMask y := by rw [← h₂, BitVec.and_comm, h₁]
    have hinj : ∀ i j : Fin 12, qNongradMask ⟨i⟩ = qNongradMask ⟨j⟩ → i = j := by decide
    exact congrArg QNongrad.mk (hinj x.val y.val heq)

instance : DecidableRel ((· ≤ ·) : QNongrad → QNongrad → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable ((qNongradMask x &&& qNongradMask y) = qNongradMask y))

instance : DecidableLT QNongrad :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

instance : BoundedOrder QNongrad where
  bot := ⟨0⟩
  top := ⟨11⟩
  bot_le x := by rcases x with ⟨x⟩; fin_cases x <;> decide
  le_top x := by rcases x with ⟨x⟩; fin_cases x <;> decide

private def qNongradLevel (x : QNongrad) : ℕ :=
  match x.val.1 with
  | 0 => 0
  | 1 | 2 => 1
  | 3 => 2
  | 4 | 5 => 3
  | 6 | 7 | 8 => 4
  | 9 | 10 => 5
  | _ => 6

private def qNongradCov (x : QNongrad) : List QNongrad :=
  match x.val.1 with
  | 0 => [⟨1⟩, ⟨2⟩]
  | 1 => [⟨3⟩, ⟨7⟩]
  | 2 => [⟨4⟩, ⟨5⟩]
  | 3 => [⟨4⟩]
  | 4 => [⟨6⟩]
  | 5 => [⟨6⟩, ⟨7⟩, ⟨8⟩]
  | 6 => [⟨9⟩]
  | 7 => [⟨9⟩, ⟨10⟩]
  | 8 => [⟨9⟩, ⟨10⟩]
  | 9 | 10 => [⟨11⟩]
  | _ => []

private lemma qNongrad_covBy_iff (x y : QNongrad) : x ⋖ y ↔ y ∈ qNongradCov x := by
  refine covBy_iff_of_covList qNongradCov ?_ ?_ ?_ x y
  · have : ∀ i j : Fin 12, (⟨j⟩ : QNongrad) ∈ qNongradCov ⟨i⟩ →
        (⟨i⟩ : QNongrad) < ⟨j⟩ := by decide
    intro a b hab; exact this a.val b.val hab
  · have : ∀ i j : Fin 12, (⟨i⟩ : QNongrad) < ⟨j⟩ →
        ∃ z ∈ qNongradCov ⟨i⟩, z ≤ (⟨j⟩ : QNongrad) := by decide
    intro a b hab; exact this a.val b.val hab
  · have : ∀ i j k : Fin 12, (⟨j⟩ : QNongrad) ∈ qNongradCov ⟨i⟩ →
        (⟨k⟩ : QNongrad) ∈ qNongradCov ⟨i⟩ → ¬ ((⟨k⟩ : QNongrad) < ⟨j⟩) := by decide
    intro a b c hb hc; exact this a.val b.val c.val hb hc

private lemma qNongrad_lvl_cov (x y : QNongrad) (hy : y ∈ qNongradCov x) :
    qNongradLevel x < qNongradLevel y := by
  have : ∀ i j : Fin 12, (⟨j⟩ : QNongrad) ∈ qNongradCov ⟨i⟩ →
      qNongradLevel ⟨i⟩ < qNongradLevel ⟨j⟩ := by decide
  exact this x.val y.val hy

private lemma qNongrad_lvl_mono (x y : QNongrad) (hxy : x ≤ y) :
    qNongradLevel x ≤ qNongradLevel y := by
  have : ∀ i j : Fin 12, (⟨i⟩ : QNongrad) ≤ ⟨j⟩ →
      qNongradLevel ⟨i⟩ ≤ qNongradLevel ⟨j⟩ := by decide
  exact this x.val y.val hxy

/-- `QNongrad` has maximal chains of lengths `5` and `7`. -/
theorem not_graded_qNongrad :
    ∃ c₁ c₂ : List QNongrad, IsMaximalChain c₁ ∧ IsMaximalChain c₂ ∧ c₁.length ≠ c₂.length := by
  refine ⟨[⟨0⟩, ⟨1⟩, ⟨7⟩, ⟨9⟩, ⟨11⟩], [⟨0⟩, ⟨1⟩, ⟨3⟩, ⟨4⟩, ⟨6⟩, ⟨9⟩, ⟨11⟩], ?_, ?_, by decide⟩
  · exact isMaximalChain_def.mpr <|
      (mem_satChains_iff qNongradCov qNongradLevel qNongrad_covBy_iff qNongrad_lvl_cov
        qNongrad_lvl_mono ⊥ ⊤ _).mp (by decide)
  · exact isMaximalChain_def.mpr <|
      (mem_satChains_iff qNongradCov qNongradLevel qNongrad_covBy_iff qNongrad_lvl_cov
        qNongrad_lvl_mono ⊥ ⊤ _).mp (by decide)

/-- `QNongrad` admits no `GradeOrder ℕ` grading. -/
theorem isEmpty_gradeOrder_qNongrad : IsEmpty (GradeOrder ℕ QNongrad) := by
  refine ⟨fun inst ↦ ?_⟩
  obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := not_graded_qNongrad
  have e₁ := (length_eq_of_isSaturatedChain_of_gradeOrder (isMaximalChain_def.mp h₁)).2
  have e₂ := (length_eq_of_isSaturatedChain_of_gradeOrder (isMaximalChain_def.mp h₂)).2
  exact hne (by omega)

/-- EC-labeling of `QNongrad` (left diagram of `nongradedccnotclex`, `L485-523`). -/
def qNongradEC : EdgeLabeling QNongrad ℕ := fun x y ↦
  match x.val.1, y.val.1 with
  | 0, 1 => 1 | 0, 2 => 1
  | 1, 3 => 1 | 1, 7 => 5
  | 2, 4 => 2 | 2, 5 => 3
  | 3, 4 => 1
  | 4, 6 => 1
  | 5, 6 => 2 | 5, 7 => 4 | 5, 8 => 3
  | 6, 9 => 1
  | 7, 9 => 4 | 7, 10 => 5
  | 8, 9 => 2 | 8, 10 => 3
  | 9, 11 => 1
  | 10, 11 => 2
  | _, _ => 0

/-- Definitional characterization of `qNongradEC`. -/
theorem qNongradEC_apply (x y : QNongrad) :
    qNongradEC x y = match x.val.1, y.val.1 with
      | 0, 1 => 1 | 0, 2 => 1
      | 1, 3 => 1 | 1, 7 => 5
      | 2, 4 => 2 | 2, 5 => 3
      | 3, 4 => 1 | 4, 6 => 1
      | 5, 6 => 2 | 5, 7 => 4 | 5, 8 => 3
      | 6, 9 => 1 | 7, 9 => 4 | 7, 10 => 5
      | 8, 9 => 2 | 8, 10 => 3
      | 9, 11 => 1 | 10, 11 => 2
      | _, _ => 0 := by rfl

/-- Dual EL-labeling of `QNongradᵒᵈ` (right diagram of `nongradedccnotclex`, `L563-601`). -/
def qNongradDualEL : EdgeLabeling QNongradᵒᵈ ℕ := fun x y ↦
  match (OrderDual.ofDual y).val.1, (OrderDual.ofDual x).val.1 with
  | 0, 1 => 6 | 0, 2 => 4
  | 1, 3 => 5 | 1, 7 => 7
  | 2, 4 => 5 | 2, 5 => 3
  | 3, 4 => 4
  | 4, 6 => 3
  | 5, 6 => 5 | 5, 7 => 2 | 5, 8 => 2
  | 6, 9 => 2
  | 7, 9 => 8 | 7, 10 => 3
  | 8, 9 => 5 | 8, 10 => 1
  | 9, 11 => 1
  | 10, 11 => 4
  | _, _ => 0

/-- Definitional characterization of `qNongradDualEL`. -/
theorem qNongradDualEL_apply (x y : QNongradᵒᵈ) :
    qNongradDualEL x y =
      match (OrderDual.ofDual y).val.1, (OrderDual.ofDual x).val.1 with
      | 0, 1 => 6 | 0, 2 => 4
      | 1, 3 => 5 | 1, 7 => 7
      | 2, 4 => 5 | 2, 5 => 3
      | 3, 4 => 4 | 4, 6 => 3
      | 5, 6 => 5 | 5, 7 => 2 | 5, 8 => 2
      | 6, 9 => 2 | 7, 9 => 8 | 7, 10 => 3
      | 8, 9 => 5 | 8, 10 => 1
      | 9, 11 => 1 | 10, 11 => 4
      | _, _ => 0 := by rfl

/-- `qNongradEC` is an EC-labeling of `QNongrad`. -/
theorem isECLabeling_qNongradEC : IsECLabeling qNongradEC := by
  refine isECLabeling_of_isECIntervalB qNongradCov qNongradLevel qNongrad_covBy_iff
    qNongrad_lvl_cov qNongrad_lvl_mono qNongradEC ?_
  have h : ∀ i j : Fin 12, (⟨i⟩ : QNongrad) < ⟨j⟩ →
      isECIntervalB qNongradCov qNongradLevel qNongradEC ⟨i⟩ ⟨j⟩ = true := by decide
  intro x y hxy; exact h x.val y.val hxy

/-- `QNongrad` is CC-shellable. -/
theorem isCCShellable_qNongrad : IsCCShellable QNongrad :=
  ((isECShellable_def QNongrad).mpr
    ⟨ℕ, inferInstance, qNongradEC, isECLabeling_qNongradEC⟩).isCCShellable

/-- `QNongrad` is TCL-shellable. -/
theorem isTCLShellable_qNongrad : IsTCLShellable QNongrad :=
  isCCShellable_qNongrad.isTCLShellable

/-- No atom ordering of `QNongrad` satisfies atom-ordering condition (2). -/
theorem not_satisfiesAtomOrderCond2_qNongrad :
    ∀ ord : List QNongrad, ¬ SatisfiesAtomOrderCond2 QNongrad ord := by
  refine not_cond2_of_two_atoms ⟨1⟩ ⟨2⟩ ((qNongrad_covBy_iff ⊥ ⟨1⟩).mpr (by decide))
    ((qNongrad_covBy_iff ⊥ ⟨2⟩).mpr (by decide)) (by decide) ?_
  intro u v hi hj hne
  let y : QNongrad := if u = ⟨1⟩ ∧ v = ⟨2⟩ then ⟨7⟩ else ⟨4⟩
  refine ⟨y, ?_⟩
  have hfail : ∀ a b : Fin 12, (⊥ : QNongrad) ⋖ ⟨a⟩ → (⊥ : QNongrad) ⋖ ⟨b⟩ →
      (⟨a⟩ : QNongrad) ≠ ⟨b⟩ →
      let y' : QNongrad := if ⟨a⟩ = (⟨1⟩ : QNongrad) ∧ ⟨b⟩ = (⟨2⟩ : QNongrad) then ⟨7⟩ else ⟨4⟩
      (⟨a⟩ : QNongrad) < y' ∧ (⟨b⟩ : QNongrad) < y' ∧
        ∀ z : Fin 12,
          ¬ ((⟨b⟩ : QNongrad) ⋖ ⟨z⟩ ∧ (⟨z⟩ : QNongrad) ≤ y' ∧ (⟨a⟩ : QNongrad) < ⟨z⟩) := by
    intro a b ha hb hneq; rw [qNongrad_covBy_iff] at ha hb
    have hcov_r : ∀ z : Fin 12, (⟨b⟩ : QNongrad) ⋖ ⟨z⟩ ↔ (⟨z⟩ : QNongrad) ∈ qNongradCov ⟨b⟩ :=
      fun z ↦ qNongrad_covBy_iff ⟨b⟩ ⟨z⟩
    simp only [hcov_r]
    revert a b ha hb hneq; decide
  obtain ⟨h1, h2, h3⟩ := hfail u.val v.val hi hj hne
  exact ⟨h1, h2, fun z ↦ h3 z.val⟩

/-- `QNongrad` is not CL-shellable. -/
theorem not_isCLShellable_qNongrad : ¬ IsCLShellable QNongrad := fun h ↦
  let ⟨ord, hord⟩ := isCLShellable_implies_exists_cond2 h
  not_satisfiesAtomOrderCond2_qNongrad ord hord

/-- `QNongrad` does not admit a recursive atom ordering. -/
theorem not_isRAO_qNongrad : ¬ IsRAO QNongrad := fun h ↦
  let ⟨ord, hord⟩ := h.satisfiesAtomOrderCond2
  not_satisfiesAtomOrderCond2_qNongrad ord hord

/-- `QNongrad` does not admit a generalized recursive atom ordering. -/
theorem not_isGRAO_qNongrad : ¬ IsGRAO QNongrad := fun h ↦
  let ⟨ord, hord⟩ := h.satisfiesAtomOrderCond2
  not_satisfiesAtomOrderCond2_qNongrad ord hord

private def qNongradDualCov (x : QNongradᵒᵈ) : List QNongradᵒᵈ :=
  match (OrderDual.ofDual x).val.1 with
  | 1 | 2 => [OrderDual.toDual ⟨0⟩]
  | 3 => [OrderDual.toDual ⟨1⟩]
  | 4 => [OrderDual.toDual ⟨2⟩, OrderDual.toDual ⟨3⟩]
  | 5 => [OrderDual.toDual ⟨2⟩]
  | 6 => [OrderDual.toDual ⟨4⟩, OrderDual.toDual ⟨5⟩]
  | 7 => [OrderDual.toDual ⟨1⟩, OrderDual.toDual ⟨5⟩]
  | 8 => [OrderDual.toDual ⟨5⟩]
  | 9 => [OrderDual.toDual ⟨6⟩, OrderDual.toDual ⟨7⟩, OrderDual.toDual ⟨8⟩]
  | 10 => [OrderDual.toDual ⟨7⟩, OrderDual.toDual ⟨8⟩]
  | 11 => [OrderDual.toDual ⟨9⟩, OrderDual.toDual ⟨10⟩]
  | _ => []

private def qNongradDualLevel (x : QNongradᵒᵈ) : ℕ := 6 - qNongradLevel (OrderDual.ofDual x)

private lemma qNongradDual_covBy_iff (x y : QNongradᵒᵈ) : x ⋖ y ↔ y ∈ qNongradDualCov x := by
  rw [← ofDual_covBy_ofDual_iff, qNongrad_covBy_iff]
  have h : ∀ i j : Fin 12, ((⟨i⟩ : QNongrad) ∈ qNongradCov ⟨j⟩) ↔
      (OrderDual.toDual (⟨j⟩ : QNongrad) ∈ qNongradDualCov (OrderDual.toDual ⟨i⟩)) := by decide
  exact h (OrderDual.ofDual x).val (OrderDual.ofDual y).val

private lemma qNongradDual_lvl_cov (x y : QNongradᵒᵈ) (hy : y ∈ qNongradDualCov x) :
    qNongradDualLevel x < qNongradDualLevel y := by
  have hcov : OrderDual.ofDual y ⋖ OrderDual.ofDual x :=
    ofDual_covBy_ofDual_iff.mpr ((qNongradDual_covBy_iff x y).mpr hy)
  have hlt := qNongrad_lvl_cov _ _ ((qNongrad_covBy_iff _ _).mp hcov)
  have hle : qNongradLevel (OrderDual.ofDual x) ≤ 6 := by
    have : ∀ i : Fin 12, qNongradLevel ⟨i⟩ ≤ 6 := by decide
    exact this (OrderDual.ofDual x).val
  dsimp only [qNongradDualLevel]; omega

private lemma qNongradDual_lvl_mono (x y : QNongradᵒᵈ) (hxy : x ≤ y) :
    qNongradDualLevel x ≤ qNongradDualLevel y := by
  have hle := qNongrad_lvl_mono _ _ (OrderDual.ofDual_le_ofDual.mpr hxy)
  dsimp only [qNongradDualLevel]; omega

/-- `qNongradDualEL` is an EL-labeling of `QNongradᵒᵈ`. -/
theorem isELLabeling_qNongradDualEL : IsELLabeling qNongradDualEL := by
  refine isELLabeling_of_isELIntervalB qNongradDualCov qNongradDualLevel qNongradDual_covBy_iff
    qNongradDual_lvl_cov qNongradDual_lvl_mono qNongradDualEL ?_
  have h : ∀ i j : Fin 12, OrderDual.toDual (⟨i⟩ : QNongrad) < OrderDual.toDual (⟨j⟩ : QNongrad) →
      isELIntervalB qNongradDualCov qNongradDualLevel qNongradDualEL
        (OrderDual.toDual (⟨i⟩ : QNongrad)) (OrderDual.toDual (⟨j⟩ : QNongrad)) = true := by
    decide
  intro x y hxy; exact h (OrderDual.ofDual x).val (OrderDual.ofDual y).val hxy

/-- `qNongradDualEL` is also an EC-labeling of `QNongradᵒᵈ`. -/
theorem isECLabeling_qNongradDualEL : IsECLabeling qNongradDualEL := by
  refine isECLabeling_of_isECIntervalB qNongradDualCov qNongradDualLevel qNongradDual_covBy_iff
    qNongradDual_lvl_cov qNongradDual_lvl_mono qNongradDualEL ?_
  have h : ∀ i j : Fin 12, OrderDual.toDual (⟨i⟩ : QNongrad) < OrderDual.toDual (⟨j⟩ : QNongrad) →
      isECIntervalB qNongradDualCov qNongradDualLevel qNongradDualEL
        (OrderDual.toDual (⟨i⟩ : QNongrad)) (OrderDual.toDual (⟨j⟩ : QNongrad)) = true := by
    decide
  intro x y hxy; exact h (OrderDual.ofDual x).val (OrderDual.ofDual y).val hxy

/-- `QNongradᵒᵈ` is EL-shellable. -/
theorem isELShellable_qNongradDual : IsELShellable QNongradᵒᵈ :=
  (isELShellable_def QNongradᵒᵈ).mpr ⟨ℕ, inferInstance, qNongradDualEL, isELLabeling_qNongradDualEL⟩

/-- `QNongradᵒᵈ` is CL-shellable. -/
theorem isCLShellable_qNongradDual : IsCLShellable QNongradᵒᵈ :=
  isELShellable_qNongradDual.isCLShellable

end QNongradSection

/-! ### 5. Ordinal sum construction and headline theorems (`ct-hershstadnyk.tex:613-629`) -/

section OrdinalSumSection

private local instance instDecidableLESumLex {P Q : Type*} [LE P] [LE Q]
    [DecidableRel ((· ≤ ·) : P → P → Prop)] [DecidableRel ((· ≤ ·) : Q → Q → Prop)] :
    DecidableRel ((· ≤ ·) : P ⊕ₗ Q → P ⊕ₗ Q → Prop) :=
  fun x y ↦ decidable_of_iff (Sum.Lex (· ≤ ·) (· ≤ ·) (ofLex x) (ofLex y)) Sum.Lex.le_def.symm

private local instance instDecidableLTSumLex {P Q : Type*} [LT P] [LT Q]
    [DecidableRel ((· < ·) : P → P → Prop)] [DecidableRel ((· < ·) : Q → Q → Prop)] :
    DecidableRel ((· < ·) : P ⊕ₗ Q → P ⊕ₗ Q → Prop) :=
  fun x y ↦ decidable_of_iff (Sum.Lex (· < ·) (· < ·) (ofLex x) (ofLex y)) Sum.Lex.lt_def.symm

private lemma sumLex_inl_injective {P Q : Type*} :
    Function.Injective (toLex ∘ Sum.inl : P → P ⊕ₗ Q) :=
  toLex.injective.comp Sum.inl_injective

private lemma sumLex_inr_injective {P Q : Type*} :
    Function.Injective (toLex ∘ Sum.inr : Q → P ⊕ₗ Q) :=
  toLex.injective.comp Sum.inr_injective

private lemma sumLex_covBy_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] (x y : P ⊕ₗ Q) :
    x ⋖ y ↔
      (∃ p₁ p₂, x = toLex (Sum.inl p₁) ∧ y = toLex (Sum.inl p₂) ∧ p₁ ⋖ p₂) ∨
      (x = toLex (Sum.inl ⊤) ∧ y = toLex (Sum.inr ⊥)) ∨
      (∃ q₁ q₂, x = toLex (Sum.inr q₁) ∧ y = toLex (Sum.inr q₂) ∧ q₁ ⋖ q₂) := by
  obtain ⟨x', rfl⟩ := toLex.surjective x
  obtain ⟨y', rfl⟩ := toLex.surjective y
  cases x' with
  | inl p₁ =>
    cases y' with
    | inl p₂ =>
      constructor
      · rintro ⟨hlt, hmid⟩
        refine Or.inl ⟨p₁, p₂, rfl, rfl, Sum.Lex.inl_lt_inl_iff.mp hlt, fun p h₁ h₂ ↦ ?_⟩
        exact hmid (c := toLex (Sum.inl p))
          (Sum.Lex.inl_lt_inl_iff.mpr h₁) (Sum.Lex.inl_lt_inl_iff.mpr h₂)
      · rintro (⟨a, b, ha, hb, hab⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩)
        · obtain rfl := sumLex_inl_injective ha
          obtain rfl := sumLex_inl_injective hb
          refine ⟨Sum.Lex.inl_lt_inl_iff.mpr hab.1, fun z hz₁ hz₂ ↦ ?_⟩
          obtain ⟨z', rfl⟩ := toLex.surjective z
          cases z' with
          | inl p =>
            exact hab.2 (Sum.Lex.inl_lt_inl_iff.mp hz₁) (Sum.Lex.inl_lt_inl_iff.mp hz₂)
          | inr q => exact Sum.Lex.not_inr_lt_inl hz₂
        · cases toLex.injective h
        · cases toLex.injective h
    | inr q₂ =>
      constructor
      · rintro ⟨_, hmid⟩
        refine Or.inr (Or.inl ⟨congrArg (toLex ∘ Sum.inl) ?_, congrArg (toLex ∘ Sum.inr) ?_⟩)
        · exact eq_top_iff.mpr (by_contra fun hnot ↦
            hmid (c := toLex (Sum.inl ⊤)) (Sum.Lex.inl_lt_inl_iff.mpr
              (lt_top_iff_ne_top.mpr (fun heq ↦ hnot (heq ▸ le_rfl))))
              (Sum.Lex.inl_lt_inr ⊤ q₂))
        · exact eq_bot_iff.mpr (by_contra fun hnot ↦
            hmid (c := toLex (Sum.inr ⊥)) (Sum.Lex.inl_lt_inr p₁ ⊥) (Sum.Lex.inr_lt_inr_iff.mpr
              (bot_lt_iff_ne_bot.mpr (fun heq ↦ hnot (heq ▸ le_rfl)))))
      · rintro (⟨_, _, _, h, _⟩ | ⟨h₁, h₂⟩ | ⟨_, _, h, _⟩)
        · cases toLex.injective h
        · obtain rfl := sumLex_inl_injective h₁
          obtain rfl := sumLex_inr_injective h₂
          refine ⟨Sum.Lex.inl_lt_inr ⊤ ⊥, fun z hz₁ hz₂ ↦ ?_⟩
          obtain ⟨z', rfl⟩ := toLex.surjective z
          cases z' with
          | inl p => exact not_top_lt (Sum.Lex.inl_lt_inl_iff.mp hz₁)
          | inr q => exact not_lt_bot (Sum.Lex.inr_lt_inr_iff.mp hz₂)
        · cases toLex.injective h
  | inr q₁ =>
    cases y' with
    | inl p₂ =>
      constructor
      · intro h; exact absurd h.1 Sum.Lex.not_inr_lt_inl
      · rintro (⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩) <;> cases toLex.injective h
    | inr q₂ =>
      constructor
      · rintro ⟨hlt, hmid⟩
        refine Or.inr (Or.inr ⟨q₁, q₂, rfl, rfl, Sum.Lex.inr_lt_inr_iff.mp hlt,
          fun q h₁ h₂ ↦ ?_⟩)
        exact hmid (c := toLex (Sum.inr q))
          (Sum.Lex.inr_lt_inr_iff.mpr h₁) (Sum.Lex.inr_lt_inr_iff.mpr h₂)
      · rintro (⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨a, b, ha, hb, hab⟩)
        · cases toLex.injective h
        · cases toLex.injective h
        · obtain rfl := sumLex_inr_injective ha
          obtain rfl := sumLex_inr_injective hb
          refine ⟨Sum.Lex.inr_lt_inr_iff.mpr hab.1, fun z hz₁ hz₂ ↦ ?_⟩
          obtain ⟨z', rfl⟩ := toLex.surjective z
          cases z' with
          | inl p => exact Sum.Lex.not_inr_lt_inl hz₁
          | inr q =>
            exact hab.2 (Sum.Lex.inr_lt_inr_iff.mp hz₁) (Sum.Lex.inr_lt_inr_iff.mp hz₂)

@[instance_reducible]
private def sumLexGradeOrder {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] [GradeOrder ℕ P] [GradeOrder ℕ Q] :
    GradeOrder ℕ (P ⊕ₗ Q) where
  grade x := match ofLex x with
    | Sum.inl p => grade ℕ p
    | Sum.inr q => grade ℕ (⊤ : P) + 1 + (grade ℕ q - grade ℕ (⊥ : Q))
  grade_strictMono x y hxy := by
    obtain ⟨x', rfl⟩ := toLex.surjective x
    obtain ⟨y', rfl⟩ := toLex.surjective y
    rcases x' with p₁ | q₁ <;> rcases y' with p₂ | q₂
    · exact grade_strictMono (Sum.Lex.inl_lt_inl_iff.mp hxy)
    · have hp : grade ℕ p₁ ≤ grade ℕ (⊤ : P) := grade_mono le_top
      change grade ℕ p₁ < grade ℕ (⊤ : P) + 1 + (grade ℕ q₂ - grade ℕ (⊥ : Q))
      omega
    · exact absurd hxy Sum.Lex.not_inr_lt_inl
    · have hbot : grade ℕ (⊥ : Q) ≤ grade ℕ q₁ := grade_mono bot_le
      have hq : grade ℕ q₁ < grade ℕ q₂ := grade_strictMono (Sum.Lex.inr_lt_inr_iff.mp hxy)
      change grade ℕ (⊤ : P) + 1 + (grade ℕ q₁ - grade ℕ (⊥ : Q)) <
        grade ℕ (⊤ : P) + 1 + (grade ℕ q₂ - grade ℕ (⊥ : Q))
      omega
  covBy_grade x y hxy := by
    rcases (sumLex_covBy_iff x y).mp hxy with
      ⟨p₁, p₂, rfl, rfl, hcov⟩ | ⟨rfl, rfl⟩ | ⟨q₁, q₂, rfl, rfl, hcov⟩
    · exact hcov.grade ℕ
    · simp only [ofLex_toLex, Nat.sub_self, Nat.add_zero]
      exact Nat.covBy_iff_add_one_eq.mpr rfl
    · have hbot : grade ℕ (⊥ : Q) ≤ grade ℕ q₁ := grade_mono bot_le
      have hq : grade ℕ q₂ = grade ℕ q₁ + 1 := (Nat.covBy_iff_add_one_eq.mp (hcov.grade ℕ)).symm
      change (grade ℕ (⊤ : P) + 1 + (grade ℕ q₁ - grade ℕ (⊥ : Q))) ⋖
        (grade ℕ (⊤ : P) + 1 + (grade ℕ q₂ - grade ℕ (⊥ : Q)))
      exact Nat.covBy_iff_add_one_eq.mpr (by omega)

/-- Edge labeling on `P ⊕ₗ Q` combining edge labelings on `P` and `Q` with a bridge
label on `(toLex (Sum.inl ⊤), toLex (Sum.inr ⊥))`. -/
def ordinalSumEdge {P Q Λ : Type*} (lamP : EdgeLabeling P Λ) (lamQ : EdgeLabeling Q Λ)
    (bridge : Λ) : EdgeLabeling (P ⊕ₗ Q) Λ := fun x y ↦
  match ofLex x, ofLex y with
  | Sum.inl p₁, Sum.inl p₂ => lamP p₁ p₂
  | Sum.inl _, Sum.inr _ => bridge
  | Sum.inr q₁, Sum.inr q₂ => lamQ q₁ q₂
  | Sum.inr _, Sum.inl _ => bridge

@[simp]
theorem ordinalSumEdge_inl_inl {P Q Λ : Type*} (lamP : EdgeLabeling P Λ)
    (lamQ : EdgeLabeling Q Λ) (bridge : Λ) (p₁ p₂ : P) :
    ordinalSumEdge lamP lamQ bridge (toLex (Sum.inl p₁)) (toLex (Sum.inl p₂)) = lamP p₁ p₂ := by
  rfl

@[simp]
theorem ordinalSumEdge_inl_inr {P Q Λ : Type*} (lamP : EdgeLabeling P Λ)
    (lamQ : EdgeLabeling Q Λ) (bridge : Λ) (p : P) (q : Q) :
    ordinalSumEdge lamP lamQ bridge (toLex (Sum.inl p)) (toLex (Sum.inr q)) = bridge := by
  rfl

@[simp]
theorem ordinalSumEdge_inr_inr {P Q Λ : Type*} (lamP : EdgeLabeling P Λ)
    (lamQ : EdgeLabeling Q Λ) (bridge : Λ) (q₁ q₂ : Q) :
    ordinalSumEdge lamP lamQ bridge (toLex (Sum.inr q₁)) (toLex (Sum.inr q₂)) = lamQ q₁ q₂ := by
  rfl

private lemma isSaturatedChain_cons_covBy {P : Type*} [PartialOrder P] {a b c : P} {cs : List P}
    (hab : a ⋖ b) (hbc : IsSaturatedChain b c cs) : IsSaturatedChain a c (a :: cs) := by
  cases cs with
  | nil => exact absurd rfl hbc.ne_nil
  | cons u us =>
    have hu : u = b := by simpa using hbc.2.1
    subst hu
    exact isSaturatedChain_cons_cons.mpr ⟨hab, hbc⟩

private lemma isSaturatedChain_ordinalSum_inl_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] {p₁ p₂ : P} {c : List (P ⊕ₗ Q)} :
    IsSaturatedChain (toLex (Sum.inl p₁) : P ⊕ₗ Q) (toLex (Sum.inl p₂)) c ↔
      ∃ cP : List P, IsSaturatedChain p₁ p₂ cP ∧ c = cP.map (toLex ∘ Sum.inl) := by
  constructor
  · intro hc
    induction c generalizing p₁ with
    | nil => exact absurd rfl hc.ne_nil
    | cons x xs ih =>
      cases xs with
      | nil =>
        have h1 : x = toLex (Sum.inl p₁) := by simpa using hc.2.1
        have h2 : x = toLex (Sum.inl p₂) := by simpa using hc.2.2
        subst h1
        obtain rfl : p₁ = p₂ := sumLex_inl_injective h2
        exact ⟨[p₁], isSaturatedChain_singleton.mpr rfl, rfl⟩
      | cons y ys =>
        have h1 : x = toLex (Sum.inl p₁) := by simpa using hc.2.1
        subst h1
        have hs := isSaturatedChain_cons_cons.mp hc
        rcases (sumLex_covBy_iff _ _).mp hs.1 with
          ⟨a, b, ha, rfl, hcov⟩ | ⟨_, rfl⟩ | ⟨_, _, h, _⟩
        · have hpa : p₁ = a := sumLex_inl_injective ha
          subst hpa
          obtain ⟨cP, hcP, hmap⟩ := ih hs.2
          exact ⟨p₁ :: cP, isSaturatedChain_cons_covBy hcov hcP, by simp [hmap]⟩
        · exact absurd hs.2.le Sum.Lex.not_inr_le_inl
        · cases toLex.injective h
  · rintro ⟨cP, hcP, rfl⟩
    induction cP generalizing p₁ with
    | nil => exact absurd rfl hcP.ne_nil
    | cons a as ih =>
      have ha : a = p₁ := by simpa using hcP.2.1
      subst a
      cases as with
      | nil =>
        have h2 : p₁ = p₂ := by simpa using hcP.2.2
        subst h2
        exact isSaturatedChain_singleton.mpr rfl
      | cons b bs =>
        have hs := isSaturatedChain_cons_cons.mp hcP
        exact isSaturatedChain_cons_cons.mpr
          ⟨(sumLex_covBy_iff _ _).mpr (Or.inl ⟨p₁, b, rfl, rfl, hs.1⟩), ih hs.2⟩

private lemma isSaturatedChain_ordinalSum_inr_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] {q₁ q₂ : Q} {c : List (P ⊕ₗ Q)} :
    IsSaturatedChain (toLex (Sum.inr q₁) : P ⊕ₗ Q) (toLex (Sum.inr q₂)) c ↔
      ∃ cQ : List Q, IsSaturatedChain q₁ q₂ cQ ∧ c = cQ.map (toLex ∘ Sum.inr) := by
  constructor
  · intro hc
    induction c generalizing q₁ with
    | nil => exact absurd rfl hc.ne_nil
    | cons x xs ih =>
      cases xs with
      | nil =>
        have h1 : x = toLex (Sum.inr q₁) := by simpa using hc.2.1
        have h2 : x = toLex (Sum.inr q₂) := by simpa using hc.2.2
        subst h1
        obtain rfl : q₁ = q₂ := sumLex_inr_injective h2
        exact ⟨[q₁], isSaturatedChain_singleton.mpr rfl, rfl⟩
      | cons y ys =>
        have h1 : x = toLex (Sum.inr q₁) := by simpa using hc.2.1
        subst h1
        have hs := isSaturatedChain_cons_cons.mp hc
        rcases (sumLex_covBy_iff _ _).mp hs.1 with
          ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨a, b, ha, rfl, hcov⟩
        · cases toLex.injective h
        · cases toLex.injective h
        · have hqa : q₁ = a := sumLex_inr_injective ha
          subst hqa
          obtain ⟨cQ, hcQ, hmap⟩ := ih hs.2
          exact ⟨q₁ :: cQ, isSaturatedChain_cons_covBy hcov hcQ, by simp [hmap]⟩
  · rintro ⟨cQ, hcQ, rfl⟩
    induction cQ generalizing q₁ with
    | nil => exact absurd rfl hcQ.ne_nil
    | cons a as ih =>
      have ha : a = q₁ := by simpa using hcQ.2.1
      subst a
      cases as with
      | nil =>
        have h2 : q₁ = q₂ := by simpa using hcQ.2.2
        subst h2
        exact isSaturatedChain_singleton.mpr rfl
      | cons b bs =>
        have hs := isSaturatedChain_cons_cons.mp hcQ
        exact isSaturatedChain_cons_cons.mpr
          ⟨(sumLex_covBy_iff _ _).mpr (Or.inr (Or.inr ⟨q₁, b, rfl, rfl, hs.1⟩)), ih hs.2⟩

private lemma isSaturatedChain_ordinalSum_inl_inr_iff {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] [BoundedOrder P] [BoundedOrder Q] {p : P} {q : Q}
    {c : List (P ⊕ₗ Q)} :
    IsSaturatedChain (toLex (Sum.inl p) : P ⊕ₗ Q) (toLex (Sum.inr q)) c ↔
      ∃ cP : List P, ∃ cQ : List Q,
        IsSaturatedChain p ⊤ cP ∧ IsSaturatedChain ⊥ q cQ ∧
        c = cP.map (toLex ∘ Sum.inl) ++ cQ.map (toLex ∘ Sum.inr) := by
  constructor
  · intro hc
    induction c generalizing p with
    | nil => exact absurd rfl hc.ne_nil
    | cons x xs ih =>
      cases xs with
      | nil =>
        have h1 : x = toLex (Sum.inl p) := by simpa using hc.2.1
        have h2 : x = toLex (Sum.inr q) := by simpa using hc.2.2
        cases toLex.injective (h1.symm.trans h2)
      | cons y ys =>
        have h1 : x = toLex (Sum.inl p) := by simpa using hc.2.1
        subst h1
        have hs := isSaturatedChain_cons_cons.mp hc
        rcases (sumLex_covBy_iff _ _).mp hs.1 with
          ⟨a, b, ha, rfl, hcov⟩ | ⟨ha, rfl⟩ | ⟨_, _, h, _⟩
        · have hpa : p = a := sumLex_inl_injective ha
          subst hpa
          obtain ⟨cP, cQ, hcP, hcQ, hmap⟩ := ih hs.2
          exact ⟨p :: cP, cQ, isSaturatedChain_cons_covBy hcov hcP, hcQ, by simp [hmap]⟩
        · have hpt : p = ⊤ := sumLex_inl_injective ha
          subst hpt
          obtain ⟨cQ, hcQ, hmap⟩ := isSaturatedChain_ordinalSum_inr_iff.mp hs.2
          exact ⟨[⊤], cQ, isSaturatedChain_singleton.mpr rfl, hcQ, by simp [hmap]⟩
        · cases toLex.injective h
  · rintro ⟨cP, cQ, hcP, hcQ, rfl⟩
    have h1 : IsSaturatedChain (toLex (Sum.inl p) : P ⊕ₗ Q) (toLex (Sum.inl ⊤))
        (cP.map (toLex ∘ Sum.inl)) :=
      isSaturatedChain_ordinalSum_inl_iff.mpr ⟨cP, hcP, rfl⟩
    have hbridge : (toLex (Sum.inl ⊤) : P ⊕ₗ Q) ⋖ toLex (Sum.inr ⊥) :=
      (sumLex_covBy_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h2 : IsSaturatedChain (toLex (Sum.inr ⊥) : P ⊕ₗ Q) (toLex (Sum.inr q))
        (cQ.map (toLex ∘ Sum.inr)) :=
      isSaturatedChain_ordinalSum_inr_iff.mpr ⟨cQ, hcQ, rfl⟩
    have hsp := isSaturatedChain_splice (isSaturatedChain_append_covBy h1 hbridge) h2
    cases cQ with
    | nil => exact absurd rfl hcQ.ne_nil
    | cons u us =>
      have hu : u = ⊥ := by simpa using hcQ.2.1
      subst u
      rw [chainSplice_def] at hsp
      simpa only [List.map_cons, Function.comp_apply, List.tail_cons, List.append_assoc,
        List.singleton_append] using hsp

private lemma edgeLabelSeq_ordinalSum_inl {P Q Λ : Type*} (lamP : EdgeLabeling P Λ)
    (lamQ : EdgeLabeling Q Λ) (bridge : Λ) :
    ∀ cP : List P,
      edgeLabelSeq (ordinalSumEdge lamP lamQ bridge) (cP.map (toLex ∘ Sum.inl)) =
        edgeLabelSeq lamP cP
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [List.map_cons, Function.comp_apply, edgeLabelSeq, ordinalSumEdge_inl_inl]
    exact congrArg (lamP a b :: ·) (edgeLabelSeq_ordinalSum_inl lamP lamQ bridge (b :: rest))

private lemma edgeLabelSeq_ordinalSum_inr {P Q Λ : Type*} (lamP : EdgeLabeling P Λ)
    (lamQ : EdgeLabeling Q Λ) (bridge : Λ) :
    ∀ cQ : List Q,
      edgeLabelSeq (ordinalSumEdge lamP lamQ bridge) (cQ.map (toLex ∘ Sum.inr)) =
        edgeLabelSeq lamQ cQ
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [List.map_cons, Function.comp_apply, edgeLabelSeq, ordinalSumEdge_inr_inr]
    exact congrArg (lamQ a b :: ·) (edgeLabelSeq_ordinalSum_inr lamP lamQ bridge (b :: rest))

private lemma edgeLabelSeq_ordinalSum_inl_inr {P Q Λ : Type*} (lamP : EdgeLabeling P Λ)
    (lamQ : EdgeLabeling Q Λ) (bridge : Λ) :
    ∀ (cP : List P) (cQ : List Q), cP ≠ [] → cQ ≠ [] →
      edgeLabelSeq (ordinalSumEdge lamP lamQ bridge)
          (cP.map (toLex ∘ Sum.inl) ++ cQ.map (toLex ∘ Sum.inr)) =
        edgeLabelSeq lamP cP ++ bridge :: edgeLabelSeq lamQ cQ
  | [], _, hP, _ => absurd rfl hP
  | _, [], _, hQ => absurd rfl hQ
  | [p], q :: qs, _, _ => by
    simp only [List.map_cons, Function.comp_apply, edgeLabelSeq, List.nil_append]
    exact congrArg (bridge :: ·) (edgeLabelSeq_ordinalSum_inr lamP lamQ bridge (q :: qs))
  | p₁ :: p₂ :: ps, q :: qs, _, hQ => by
    simp only [List.map_cons, Function.comp_apply, List.cons_append, edgeLabelSeq,
      ordinalSumEdge_inl_inl]
    exact congrArg (lamP p₁ p₂ :: ·)
      (edgeLabelSeq_ordinalSum_inl_inr lamP lamQ bridge (p₂ :: ps) (q :: qs)
        (List.cons_ne_nil p₂ ps) hQ)

private lemma isTopAsc_ordinalSum_inl {P Q Λ : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] [PartialOrder Λ]
    (lamP : EdgeLabeling P Λ) (lamQ : EdgeLabeling Q Λ) (bridge : Λ)
    {rS : List (P ⊕ₗ Q)} {rP : List P} {p₁ p₂ p₃ : P}
    (hrS : IsSaturatedChain ⊥ (toLex (Sum.inl p₁)) rS) (hrP : IsSaturatedChain ⊥ p₁ rP) :
    IsTopologicalAscent (edgeToCE (ordinalSumEdge lamP lamQ bridge))
        rS (toLex (Sum.inl p₁)) (toLex (Sum.inl p₂)) (toLex (Sum.inl p₃)) ↔
      IsTopologicalAscent (edgeToCE lamP) rP p₁ p₂ p₃ := by
  rw [isTopologicalAscent_def, isTopologicalAscent_def]
  simp only [hrS, hrP, true_and, sumLex_covBy_iff, exists_and_left]
  constructor
  · rintro ⟨h12, h23, hlex⟩
    have hp12 : p₁ ⋖ p₂ := by
      rcases h12 with ⟨a, ha, b, hb, hab⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
      · obtain rfl := sumLex_inl_injective ha
        obtain rfl := sumLex_inl_injective hb
        exact hab
      · cases toLex.injective h
      · cases toLex.injective h
    have hp23 : p₂ ⋖ p₃ := by
      rcases h23 with ⟨a, ha, b, hb, hab⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
      · obtain rfl := sumLex_inl_injective ha
        obtain rfl := sumLex_inl_injective hb
        exact hab
      · cases toLex.injective h
      · cases toLex.injective h
    refine ⟨hp12, hp23, fun cP hcP hne ↦ ?_⟩
    have hcS : IsSaturatedChain (toLex (Sum.inl p₁) : P ⊕ₗ Q) (toLex (Sum.inl p₃))
        (cP.map (toLex ∘ Sum.inl)) :=
      isSaturatedChain_ordinalSum_inl_iff.mpr ⟨cP, hcP, rfl⟩
    have hneS : cP.map (toLex ∘ Sum.inl : P → P ⊕ₗ Q) ≠
        [toLex (Sum.inl p₁), toLex (Sum.inl p₂), toLex (Sum.inl p₃)] :=
      fun h ↦ by
        have h' : cP.map (toLex ∘ Sum.inl : P → P ⊕ₗ Q) = [p₁, p₂, p₃].map (toLex ∘ Sum.inl) := h
        exact hne ((List.map_injective_iff.mpr sumLex_inl_injective) h')
    have h1 := hlex (cP.map (toLex ∘ Sum.inl)) hcS hneS
    simpa [edgeToCE_apply, labelSeq_edgeToCE_eq, edgeLabelSeq_ordinalSum_inl] using h1
  · rintro ⟨hp12, hp23, hlex⟩
    refine ⟨Or.inl ⟨p₁, rfl, p₂, rfl, hp12⟩, Or.inl ⟨p₂, rfl, p₃, rfl, hp23⟩,
      fun cS hcS hne ↦ ?_⟩
    obtain ⟨cP, hcP, rfl⟩ := isSaturatedChain_ordinalSum_inl_iff.mp hcS
    have hneP : cP ≠ [p₁, p₂, p₃] := fun h ↦ hne (by simp [h])
    have h1 := hlex cP hcP hneP
    simpa [edgeToCE_apply, labelSeq_edgeToCE_eq, edgeLabelSeq_ordinalSum_inl] using h1

private lemma isTopAsc_ordinalSum_inr {P Q Λ : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] [PartialOrder Λ]
    (lamP : EdgeLabeling P Λ) (lamQ : EdgeLabeling Q Λ) (bridge : Λ)
    {rS : List (P ⊕ₗ Q)} {rQ : List Q} {q₁ q₂ q₃ : Q}
    (hrS : IsSaturatedChain ⊥ (toLex (Sum.inr q₁)) rS) (hrQ : IsSaturatedChain ⊥ q₁ rQ) :
    IsTopologicalAscent (edgeToCE (ordinalSumEdge lamP lamQ bridge))
        rS (toLex (Sum.inr q₁)) (toLex (Sum.inr q₂)) (toLex (Sum.inr q₃)) ↔
      IsTopologicalAscent (edgeToCE lamQ) rQ q₁ q₂ q₃ := by
  rw [isTopologicalAscent_def, isTopologicalAscent_def]
  simp only [hrS, hrQ, true_and, sumLex_covBy_iff, exists_and_left]
  constructor
  · rintro ⟨h12, h23, hlex⟩
    have hq12 : q₁ ⋖ q₂ := by
      rcases h12 with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨a, ha, b, hb, hab⟩
      · cases toLex.injective h
      · cases toLex.injective h
      · obtain rfl := sumLex_inr_injective ha
        obtain rfl := sumLex_inr_injective hb
        exact hab
    have hq23 : q₂ ⋖ q₃ := by
      rcases h23 with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨a, ha, b, hb, hab⟩
      · cases toLex.injective h
      · cases toLex.injective h
      · obtain rfl := sumLex_inr_injective ha
        obtain rfl := sumLex_inr_injective hb
        exact hab
    refine ⟨hq12, hq23, fun cQ hcQ hne ↦ ?_⟩
    have hcS : IsSaturatedChain (toLex (Sum.inr q₁) : P ⊕ₗ Q) (toLex (Sum.inr q₃))
        (cQ.map (toLex ∘ Sum.inr)) :=
      isSaturatedChain_ordinalSum_inr_iff.mpr ⟨cQ, hcQ, rfl⟩
    have hneS : cQ.map (toLex ∘ Sum.inr : Q → P ⊕ₗ Q) ≠
        [toLex (Sum.inr q₁), toLex (Sum.inr q₂), toLex (Sum.inr q₃)] :=
      fun h ↦ by
        have h' : cQ.map (toLex ∘ Sum.inr : Q → P ⊕ₗ Q) = [q₁, q₂, q₃].map (toLex ∘ Sum.inr) := h
        exact hne ((List.map_injective_iff.mpr sumLex_inr_injective) h')
    have h1 := hlex (cQ.map (toLex ∘ Sum.inr)) hcS hneS
    simpa [edgeToCE_apply, labelSeq_edgeToCE_eq, edgeLabelSeq_ordinalSum_inr] using h1
  · rintro ⟨hq12, hq23, hlex⟩
    refine ⟨Or.inr (Or.inr ⟨q₁, rfl, q₂, rfl, hq12⟩),
      Or.inr (Or.inr ⟨q₂, rfl, q₃, rfl, hq23⟩), fun cS hcS hne ↦ ?_⟩
    obtain ⟨cQ, hcQ, rfl⟩ := isSaturatedChain_ordinalSum_inr_iff.mp hcS
    have hneQ : cQ ≠ [q₁, q₂, q₃] := fun h ↦ hne (by simp [h])
    have h1 := hlex cQ hcQ hneQ
    simpa [edgeToCE_apply, labelSeq_edgeToCE_eq, edgeLabelSeq_ordinalSum_inr] using h1

private lemma eq_pair_of_covBy_sat {P : Type*} [PartialOrder P] {x y : P} (h : x ⋖ y)
    {c : List P} (hc : IsSaturatedChain x y c) : c = [x, y] := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons a as =>
    have ha : a = x := by simpa using hc.2.1
    subst a
    cases as with
    | nil => exact absurd (by simpa using hc.2.2) h.ne
    | cons b bs =>
      have h1 := isSaturatedChain_cons_cons.mp hc
      cases bs with
      | nil =>
        have hb : b = y := by simpa using h1.2.2
        subst b; rfl
      | cons d ds =>
        have h2 := isSaturatedChain_cons_cons.mp h1.2
        exact absurd (h2.1.lt.trans_le h2.2.le) (h.2 h1.1.lt)

private lemma eq_singleton_of_sat_self {P : Type*} [PartialOrder P] {x : P} {c : List P}
    (hc : IsSaturatedChain x x c) : c = [x] := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons a as =>
    have ha : a = x := by simpa using hc.2.1
    subst a
    cases as with
    | nil => rfl
    | cons b bs =>
      have h1 := isSaturatedChain_cons_cons.mp hc
      exact absurd (h1.1.lt.trans_le h1.2.le) (lt_irrefl _)

private lemma isTopAsc_ordinalSum_bridge_left {P Q Λ : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] [PartialOrder Λ]
    (lamP : EdgeLabeling P Λ) (lamQ : EdgeLabeling Q Λ) (bridge : Λ)
    {rS : List (P ⊕ₗ Q)} {p : P} (hrS : IsSaturatedChain ⊥ (toLex (Sum.inl p)) rS)
    (hp : p ⋖ ⊤) :
    IsTopologicalAscent (edgeToCE (ordinalSumEdge lamP lamQ bridge))
      rS (toLex (Sum.inl p)) (toLex (Sum.inl ⊤)) (toLex (Sum.inr ⊥)) := by
  refine (isTopologicalAscent_def _ _ _ _ _).mpr ⟨hrS,
    (sumLex_covBy_iff _ _).mpr (Or.inl ⟨p, ⊤, rfl, rfl, hp⟩),
    (sumLex_covBy_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun c hc hne ↦ ?_⟩
  obtain ⟨cP, cQ, hcP, hcQ, rfl⟩ := isSaturatedChain_ordinalSum_inl_inr_iff.mp hc
  rw [eq_pair_of_covBy_sat hp hcP, eq_singleton_of_sat_self hcQ] at hne
  exact absurd rfl hne

private lemma isTopAsc_ordinalSum_bridge_right {P Q Λ : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] [PartialOrder Λ]
    (lamP : EdgeLabeling P Λ) (lamQ : EdgeLabeling Q Λ) (bridge : Λ)
    {rS : List (P ⊕ₗ Q)} {q : Q} (hrS : IsSaturatedChain ⊥ (toLex (Sum.inl ⊤)) rS)
    (hq : ⊥ ⋖ q) :
    IsTopologicalAscent (edgeToCE (ordinalSumEdge lamP lamQ bridge))
      rS (toLex (Sum.inl ⊤)) (toLex (Sum.inr ⊥)) (toLex (Sum.inr q)) := by
  refine (isTopologicalAscent_def _ _ _ _ _).mpr ⟨hrS,
    (sumLex_covBy_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    (sumLex_covBy_iff _ _).mpr (Or.inr (Or.inr ⟨⊥, q, rfl, rfl, hq⟩)), fun c hc hne ↦ ?_⟩
  obtain ⟨cP, cQ, hcP, hcQ, rfl⟩ := isSaturatedChain_ordinalSum_inl_inr_iff.mp hc
  rw [eq_singleton_of_sat_self hcP, eq_pair_of_covBy_sat hq hcQ] at hne
  exact absurd rfl hne

private lemma isTopAscChain_ordinalSum_inl_iff {P Q Λ : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] [PartialOrder Λ]
    (lamP : EdgeLabeling P Λ) (lamQ : EdgeLabeling Q Λ) (bridge : Λ) :
    ∀ {p₁ p₂ : P} {rS : List (P ⊕ₗ Q)} {rP cP : List P},
      IsSaturatedChain ⊥ (toLex (Sum.inl p₁)) rS →
      IsSaturatedChain ⊥ p₁ rP → IsSaturatedChain p₁ p₂ cP →
      (IsTopologicallyAscending (edgeToCE (ordinalSumEdge lamP lamQ bridge))
          rS (cP.map (toLex ∘ Sum.inl)) ↔
        IsTopologicallyAscending (edgeToCE lamP) rP cP)
  | _, _, _, _, [], _, _, hcP => absurd rfl hcP.ne_nil
  | _, _, _, _, [a], _, _, _ => by simp
  | p₁, _, rS, rP, [a, b], hrS, hrP, hcP => by
    have ha : a = p₁ := by simpa using hcP.2.1
    subst a
    have hp := (isSaturatedChain_cons_cons.mp hcP).1
    simp [sumLex_covBy_iff, hp]
  | p₁, p₂, rS, rP, a :: b :: d :: rest, hrS, hrP, hcP => by
    have ha : a = p₁ := by simpa using hcP.2.1
    subst a
    have h1 := isSaturatedChain_cons_cons.mp hcP
    have hrS' := isSaturatedChain_append_covBy hrS
      ((sumLex_covBy_iff (toLex (Sum.inl p₁)) (toLex (Sum.inl b))).mpr
        (Or.inl ⟨p₁, b, rfl, rfl, h1.1⟩))
    have hrP' := isSaturatedChain_append_covBy hrP h1.1
    simp only [List.map_cons, Function.comp_apply, isTopologicallyAscending_cons_cons_cons]
    exact and_congr (isTopAsc_ordinalSum_inl lamP lamQ bridge hrS hrP)
      (isTopAscChain_ordinalSum_inl_iff lamP lamQ bridge hrS' hrP' h1.2)

private lemma isTopAscChain_ordinalSum_inr_iff {P Q Λ : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] [PartialOrder Λ]
    (lamP : EdgeLabeling P Λ) (lamQ : EdgeLabeling Q Λ) (bridge : Λ) :
    ∀ {q₁ q₂ : Q} {rS : List (P ⊕ₗ Q)} {rQ cQ : List Q},
      IsSaturatedChain ⊥ (toLex (Sum.inr q₁)) rS →
      IsSaturatedChain ⊥ q₁ rQ → IsSaturatedChain q₁ q₂ cQ →
      (IsTopologicallyAscending (edgeToCE (ordinalSumEdge lamP lamQ bridge))
          rS (cQ.map (toLex ∘ Sum.inr)) ↔
        IsTopologicallyAscending (edgeToCE lamQ) rQ cQ)
  | _, _, _, _, [], _, _, hcQ => absurd rfl hcQ.ne_nil
  | _, _, _, _, [a], _, _, _ => by simp
  | q₁, _, rS, rQ, [a, b], hrS, hrQ, hcQ => by
    have ha : a = q₁ := by simpa using hcQ.2.1
    subst a
    have hq := (isSaturatedChain_cons_cons.mp hcQ).1
    simp [sumLex_covBy_iff, hq]
  | q₁, q₂, rS, rQ, a :: b :: d :: rest, hrS, hrQ, hcQ => by
    have ha : a = q₁ := by simpa using hcQ.2.1
    subst a
    have h1 := isSaturatedChain_cons_cons.mp hcQ
    have hrS' := isSaturatedChain_append_covBy hrS
      ((sumLex_covBy_iff (toLex (Sum.inr q₁)) (toLex (Sum.inr b))).mpr
        (Or.inr (Or.inr ⟨q₁, b, rfl, rfl, h1.1⟩)))
    have hrQ' := isSaturatedChain_append_covBy hrQ h1.1
    simp only [List.map_cons, Function.comp_apply, isTopologicallyAscending_cons_cons_cons]
    exact and_congr (isTopAsc_ordinalSum_inr lamP lamQ bridge hrS hrQ)
      (isTopAscChain_ordinalSum_inr_iff lamP lamQ bridge hrS' hrQ' h1.2)

private lemma isTopAscChain_ordinalSum_mixed_iff {P Q Λ : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] [PartialOrder Λ]
    (lamP : EdgeLabeling P Λ) (lamQ : EdgeLabeling Q Λ) (bridge : Λ) :
    ∀ {p : P} {q : Q} {rS : List (P ⊕ₗ Q)} {rP cP : List P} {cQ : List Q},
      IsSaturatedChain ⊥ (toLex (Sum.inl p)) rS → IsSaturatedChain ⊥ p rP →
      IsSaturatedChain p ⊤ cP → IsSaturatedChain ⊥ q cQ →
      (IsTopologicallyAscending (edgeToCE (ordinalSumEdge lamP lamQ bridge))
          rS (cP.map (toLex ∘ Sum.inl) ++ cQ.map (toLex ∘ Sum.inr)) ↔
        IsTopologicallyAscending (edgeToCE lamP) rP cP ∧
          IsTopologicallyAscending (edgeToCE lamQ) [⊥] cQ)
  | _, _, _, _, [], _, _, _, hcP, _ => absurd rfl hcP.ne_nil
  | p, q, rS, rP, [a], cQ, hrS, hrP, hcP, hcQ => by
    have ha : a = p := by simpa using hcP.2.1
    have hat : a = ⊤ := by simpa using hcP.2.2
    subst a p
    have htop : IsTopologicallyAscending (edgeToCE lamP) rP [⊤] :=
      isTopologicallyAscending_singleton _ _ _
    simp only [htop, true_and, List.map_singleton, Function.comp_apply, List.singleton_append]
    cases cQ with
    | nil => exact absurd rfl hcQ.ne_nil
    | cons u us =>
      have hu : u = ⊥ := by simpa using hcQ.2.1
      subst u
      cases us with
      | nil =>
        have hbr : (toLex (Sum.inl ⊤) : P ⊕ₗ Q) ⋖ toLex (Sum.inr ⊥) :=
          (sumLex_covBy_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        simp [hbr]
      | cons v vs =>
        have hq1 := isSaturatedChain_cons_cons.mp hcQ
        have hbr : (toLex (Sum.inl ⊤) : P ⊕ₗ Q) ⋖ toLex (Sum.inr ⊥) :=
          (sumLex_covBy_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hrS' := isSaturatedChain_append_covBy hrS hbr
        have hrQ0 : IsSaturatedChain (⊥ : Q) ⊥ [⊥] := isSaturatedChain_singleton.mpr rfl
        have hrQ' := isSaturatedChain_append_covBy hrQ0 hq1.1
        simp only [List.map_cons, Function.comp_apply, isTopologicallyAscending_cons_cons_cons]
        have hbrAsc := isTopAsc_ordinalSum_bridge_right lamP lamQ bridge hrS hq1.1
        simp only [hbrAsc, true_and]
        cases vs with
        | nil =>
          simp only [List.map_nil, isTopologicallyAscending_pair, sumLex_covBy_iff,
            exists_and_left]
          constructor
          · rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨a, ha, b, hb, hq⟩)
            · cases toLex.injective h
            · cases toLex.injective h
            · obtain rfl := sumLex_inr_injective ha
              obtain rfl := sumLex_inr_injective hb
              exact hq
          · intro hq; exact Or.inr (Or.inr ⟨⊥, rfl, v, rfl, hq⟩)
        | cons w ws =>
          have hcovS : (toLex (Sum.inr ⊥) : P ⊕ₗ Q) ⋖ toLex (Sum.inr v) :=
            (sumLex_covBy_iff _ _).mpr (Or.inr (Or.inr ⟨⊥, v, rfl, rfl, hq1.1⟩))
          have hrS'' := isSaturatedChain_append_covBy hrS' hcovS
          simp only [List.map_cons, Function.comp_apply, isTopologicallyAscending_cons_cons_cons]
          exact and_congr (isTopAsc_ordinalSum_inr lamP lamQ bridge hrS' hrQ0)
            (isTopAscChain_ordinalSum_inr_iff lamP lamQ bridge hrS'' hrQ' hq1.2)
  | p, q, rS, rP, a :: b :: rest, cQ, hrS, hrP, hcP, hcQ => by
    have ha : a = p := by simpa using hcP.2.1
    subst a
    have h1 := isSaturatedChain_cons_cons.mp hcP
    have hrS' := isSaturatedChain_append_covBy hrS
      ((sumLex_covBy_iff (toLex (Sum.inl p)) (toLex (Sum.inl b))).mpr
        (Or.inl ⟨p, b, rfl, rfl, h1.1⟩))
    have hrP' := isSaturatedChain_append_covBy hrP h1.1
    cases rest with
    | nil =>
      have hbt : b = ⊤ := by simpa using h1.2.2
      subst b
      cases cQ with
      | nil => exact absurd rfl hcQ.ne_nil
      | cons u us =>
        have hu : u = ⊥ := by simpa using hcQ.2.1
        subst u
        simp only [List.map_cons, List.map_nil, Function.comp_apply, List.cons_append,
          List.nil_append, isTopologicallyAscending_cons_cons_cons, isTopologicallyAscending_pair,
          h1.1, true_and]
        have hbrAsc := isTopAsc_ordinalSum_bridge_left lamP lamQ bridge hrS h1.1
        simp only [hbrAsc, true_and]
        have ih := isTopAscChain_ordinalSum_mixed_iff lamP lamQ bridge hrS' hrP' h1.2 hcQ
        simp only [List.map_singleton, Function.comp_apply, List.singleton_append,
          isTopologicallyAscending_singleton, true_and] at ih
        exact ih
    | cons d ds =>
      simp only [List.map_cons, Function.comp_apply, List.cons_append,
        isTopologicallyAscending_cons_cons_cons]
      rw [and_assoc]
      exact and_congr (isTopAsc_ordinalSum_inl lamP lamQ bridge hrS hrP)
        (isTopAscChain_ordinalSum_mixed_iff lamP lamQ bridge hrS' hrP' h1.2 hcQ)

private lemma not_prefix_append_of_incomp {α : Type*} :
    ∀ {l₁ l₂ : List α}, ¬ (l₁ <+: l₂) → ¬ (l₂ <+: l₁) →
      ∀ s₁ s₂ : List α, ¬ (l₁ ++ s₁ <+: l₂ ++ s₂)
  | [], _, h1, _, _, _ => absurd List.nil_prefix h1
  | _ :: _, [], _, h2, _, _ => absurd List.nil_prefix h2
  | a :: as, b :: bs, h1, h2, s₁, s₂ => by
    rintro ⟨t, ht⟩
    simp only [List.cons_append, List.cons.injEq] at ht
    obtain rfl := ht.1
    exact not_prefix_append_of_incomp
      (fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      (fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)) s₁ s₂ ⟨t, ht.2⟩

/-- The ordinal sum `P ⊕ₗ Q` of two EC-labeled bounded posets, with any label on the bridge
`toLex (Sum.inl ⊤) ⋖ toLex (Sum.inr ⊥)`, is EC-labeled (`ct-hershstadnyk.tex:629`). -/
theorem ordinalSum_isECLabeling {P Q Λ : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] [PartialOrder Λ]
    {lamP : EdgeLabeling P Λ} {lamQ : EdgeLabeling Q Λ} (bridge : Λ)
    (hP : IsECLabeling lamP) (hQ : IsECLabeling lamQ) :
    IsECLabeling (ordinalSumEdge lamP lamQ bridge) := by
  rw [isECLabeling_def, isCCLabeling_def] at hP hQ ⊢
  obtain ⟨hPTCL, hPnp⟩ := hP
  obtain ⟨hQTCL, hQnp⟩ := hQ
  rw [isTCLLabeling_def] at hPTCL hQTCL
  refine ⟨(isTCLLabeling_def _).mpr fun x y rS hxy hrS ↦ ?_,
    fun x y rS hxy hrS c₁ c₂ hc₁ hc₂ hne ↦ ?_⟩
  · obtain ⟨x', rfl⟩ := toLex.surjective x
    obtain ⟨y', rfl⟩ := toLex.surjective y
    cases x' with
    | inl p₁ =>
      cases y' with
      | inl p₂ =>
        have hp : p₁ < p₂ := Sum.Lex.inl_lt_inl_iff.mp hxy
        rw [← Sum.Lex.inl_bot] at hrS
        obtain ⟨rP, hrP, _⟩ := isSaturatedChain_ordinalSum_inl_iff.mp hrS
        obtain ⟨cP, hcP, htaP, huniqP, hlexP⟩ := hPTCL hp hrP
        refine ⟨cP.map (toLex ∘ Sum.inl), isSaturatedChain_ordinalSum_inl_iff.mpr ⟨cP, hcP, rfl⟩,
          (isTopAscChain_ordinalSum_inl_iff lamP lamQ bridge hrS hrP hcP).mpr htaP,
          fun c' hc' hta' ↦ ?_, fun c' hc' hne' ↦ ?_⟩
        · obtain ⟨cP', hcP', rfl⟩ := isSaturatedChain_ordinalSum_inl_iff.mp hc'
          have htaP' :=
            (isTopAscChain_ordinalSum_inl_iff lamP lamQ bridge hrS hrP hcP').mp hta'
          exact congrArg (List.map (toLex ∘ Sum.inl)) (huniqP cP' hcP' htaP')
        · obtain ⟨cP', hcP', rfl⟩ := isSaturatedChain_ordinalSum_inl_iff.mp hc'
          have hneP : cP' ≠ cP := fun h ↦ hne' (by simp [h])
          simpa [labelSeq_edgeToCE_eq, edgeLabelSeq_ordinalSum_inl] using hlexP cP' hcP' hneP
      | inr q =>
        rw [← Sum.Lex.inl_bot] at hrS
        obtain ⟨rP, hrP, _⟩ := isSaturatedChain_ordinalSum_inl_iff.mp hrS
        have hrQ0 : IsSaturatedChain (⊥ : Q) ⊥ [⊥] := isSaturatedChain_singleton.mpr rfl
        obtain ⟨cP, hcP, htaP, huniqP, hlexP⟩ :
            ∃ cP : List P, IsSaturatedChain p₁ ⊤ cP ∧
              IsTopologicallyAscending (edgeToCE lamP) rP cP ∧
              (∀ c', IsSaturatedChain p₁ ⊤ c' →
                IsTopologicallyAscending (edgeToCE lamP) rP c' → c' = cP) ∧
              (∀ c', IsSaturatedChain p₁ ⊤ c' → c' ≠ cP →
                List.Lex (· < ·) (labelSeq (edgeToCE lamP) rP cP)
                  (labelSeq (edgeToCE lamP) rP c')) := by
          rcases (le_top : p₁ ≤ ⊤).eq_or_lt with rfl | hp
          · exact ⟨[⊤], isSaturatedChain_singleton.mpr rfl,
              isTopologicallyAscending_singleton _ _ _,
              fun c' hc' _ ↦ eq_singleton_of_sat_self hc',
              fun c' hc' hne' ↦ absurd (eq_singleton_of_sat_self hc') hne'⟩
          · exact hPTCL hp hrP
        obtain ⟨cQ, hcQ, htaQ, huniqQ, hlexQ⟩ :
            ∃ cQ : List Q, IsSaturatedChain ⊥ q cQ ∧
              IsTopologicallyAscending (edgeToCE lamQ) [⊥] cQ ∧
              (∀ c', IsSaturatedChain ⊥ q c' →
                IsTopologicallyAscending (edgeToCE lamQ) [⊥] c' → c' = cQ) ∧
              (∀ c', IsSaturatedChain ⊥ q c' → c' ≠ cQ →
                List.Lex (· < ·) (labelSeq (edgeToCE lamQ) [⊥] cQ)
                  (labelSeq (edgeToCE lamQ) [⊥] c')) := by
          rcases (bot_le : ⊥ ≤ q).eq_or_lt with rfl | hq
          · exact ⟨[⊥], isSaturatedChain_singleton.mpr rfl,
              isTopologicallyAscending_singleton _ _ _,
              fun c' hc' _ ↦ eq_singleton_of_sat_self hc',
              fun c' hc' hne' ↦ absurd (eq_singleton_of_sat_self hc') hne'⟩
          · exact hQTCL hq hrQ0
        refine ⟨cP.map (toLex ∘ Sum.inl) ++ cQ.map (toLex ∘ Sum.inr),
          isSaturatedChain_ordinalSum_inl_inr_iff.mpr ⟨cP, cQ, hcP, hcQ, rfl⟩,
          (isTopAscChain_ordinalSum_mixed_iff lamP lamQ bridge hrS hrP hcP hcQ).mpr ⟨htaP, htaQ⟩,
          fun c' hc' hta' ↦ ?_, fun c' hc' hne' ↦ ?_⟩
        · obtain ⟨cP', cQ', hcP', hcQ', rfl⟩ := isSaturatedChain_ordinalSum_inl_inr_iff.mp hc'
          obtain ⟨htaP', htaQ'⟩ :=
            (isTopAscChain_ordinalSum_mixed_iff lamP lamQ bridge hrS hrP hcP' hcQ').mp hta'
          rw [huniqP cP' hcP' htaP', huniqQ cQ' hcQ' htaQ']
        · obtain ⟨cP', cQ', hcP', hcQ', rfl⟩ := isSaturatedChain_ordinalSum_inl_inr_iff.mp hc'
          rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq,
            edgeLabelSeq_ordinalSum_inl_inr _ _ _ cP cQ hcP.ne_nil hcQ.ne_nil,
            edgeLabelSeq_ordinalSum_inl_inr _ _ _ cP' cQ' hcP'.ne_nil hcQ'.ne_nil]
          by_cases hPeq : cP' = cP
          · subst cP'
            have hQne : cQ' ≠ cQ := fun h ↦ hne' (by simp [h])
            have hlx := hlexQ cQ' hcQ' hQne
            rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq] at hlx
            exact list_lex_append_left (edgeLabelSeq lamP cP) (List.Lex.cons hlx)
          · have hp_lt : p₁ < ⊤ := (hcP.le).lt_of_ne fun heq ↦ hPeq <| by
              subst heq; rw [eq_singleton_of_sat_self hcP, eq_singleton_of_sat_self hcP']
            have hlx := hlexP cP' hcP' hPeq
            have hnp := (hPnp hp_lt hrP cP cP' hcP hcP' (Ne.symm hPeq)).2
            rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq] at hlx hnp
            exact list_lex_append_right_of_not_prefix hlx hnp _ _
    | inr q₁ =>
      cases y' with
      | inl p₂ => exact absurd hxy Sum.Lex.not_inr_lt_inl
      | inr q₂ =>
        have hq : q₁ < q₂ := Sum.Lex.inr_lt_inr_iff.mp hxy
        have hrS_mixed := hrS
        rw [← Sum.Lex.inl_bot] at hrS_mixed
        obtain ⟨_, _, _, hrQ, _⟩ := isSaturatedChain_ordinalSum_inl_inr_iff.mp hrS_mixed
        obtain ⟨cQ, hcQ, htaQ, huniqQ, hlexQ⟩ := hQTCL hq hrQ
        refine ⟨cQ.map (toLex ∘ Sum.inr), isSaturatedChain_ordinalSum_inr_iff.mpr ⟨cQ, hcQ, rfl⟩,
          (isTopAscChain_ordinalSum_inr_iff lamP lamQ bridge hrS hrQ hcQ).mpr htaQ,
          fun c' hc' hta' ↦ ?_, fun c' hc' hne' ↦ ?_⟩
        · obtain ⟨cQ', hcQ', rfl⟩ := isSaturatedChain_ordinalSum_inr_iff.mp hc'
          have htaQ' :=
            (isTopAscChain_ordinalSum_inr_iff lamP lamQ bridge hrS hrQ hcQ').mp hta'
          exact congrArg (List.map (toLex ∘ Sum.inr)) (huniqQ cQ' hcQ' htaQ')
        · obtain ⟨cQ', hcQ', rfl⟩ := isSaturatedChain_ordinalSum_inr_iff.mp hc'
          have hneQ : cQ' ≠ cQ := fun h ↦ hne' (by simp [h])
          simpa [labelSeq_edgeToCE_eq, edgeLabelSeq_ordinalSum_inr] using hlexQ cQ' hcQ' hneQ
  · obtain ⟨x', rfl⟩ := toLex.surjective x
    obtain ⟨y', rfl⟩ := toLex.surjective y
    cases x' with
    | inl p₁ =>
      cases y' with
      | inl p₂ =>
        rw [← Sum.Lex.inl_bot] at hrS
        obtain ⟨rP, hrP, _⟩ := isSaturatedChain_ordinalSum_inl_iff.mp hrS
        obtain ⟨cP₁, hcP₁, rfl⟩ := isSaturatedChain_ordinalSum_inl_iff.mp hc₁
        obtain ⟨cP₂, hcP₂, rfl⟩ := isSaturatedChain_ordinalSum_inl_iff.mp hc₂
        have hneP : cP₁ ≠ cP₂ := fun h ↦ hne (by simp [h])
        simpa [labelSeq_edgeToCE_eq, edgeLabelSeq_ordinalSum_inl] using
          hPnp (Sum.Lex.inl_lt_inl_iff.mp hxy) hrP cP₁ cP₂ hcP₁ hcP₂ hneP
      | inr q =>
        rw [← Sum.Lex.inl_bot] at hrS
        obtain ⟨rP, hrP, _⟩ := isSaturatedChain_ordinalSum_inl_iff.mp hrS
        have hrQ0 : IsSaturatedChain (⊥ : Q) ⊥ [⊥] := isSaturatedChain_singleton.mpr rfl
        obtain ⟨cP₁, cQ₁, hcP₁, hcQ₁, rfl⟩ := isSaturatedChain_ordinalSum_inl_inr_iff.mp hc₁
        obtain ⟨cP₂, cQ₂, hcP₂, hcQ₂, rfl⟩ := isSaturatedChain_ordinalSum_inl_inr_iff.mp hc₂
        rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq,
          edgeLabelSeq_ordinalSum_inl_inr _ _ _ cP₁ cQ₁ hcP₁.ne_nil hcQ₁.ne_nil,
          edgeLabelSeq_ordinalSum_inl_inr _ _ _ cP₂ cQ₂ hcP₂.ne_nil hcQ₂.ne_nil]
        by_cases hPeq : cP₁ = cP₂
        · subst cP₁
          have hQne : cQ₁ ≠ cQ₂ := fun h ↦ hne (by simp [h])
          have hq : ⊥ < q := (hcQ₁.le).lt_of_ne fun heq ↦ hQne <| by
            subst heq; rw [eq_singleton_of_sat_self hcQ₁, eq_singleton_of_sat_self hcQ₂]
          obtain ⟨hneq, hnp⟩ := hQnp hq hrQ0 cQ₁ cQ₂ hcQ₁ hcQ₂ hQne
          rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq] at hneq hnp
          refine ⟨fun heq ↦ hneq ?_, fun hp ↦ hnp ?_⟩
          · exact (List.cons.inj (List.append_cancel_left heq)).2
          · obtain ⟨t, ht⟩ := hp
            simp only [List.append_assoc, List.cons_append] at ht
            exact ⟨t, (List.cons.inj (List.append_cancel_left ht)).2⟩
        · have hp : p₁ < ⊤ := (hcP₁.le).lt_of_ne fun heq ↦ hPeq <| by
            subst heq; rw [eq_singleton_of_sat_self hcP₁, eq_singleton_of_sat_self hcP₂]
          have hnp1 := (hPnp hp hrP cP₁ cP₂ hcP₁ hcP₂ hPeq).2
          have hnp2 := (hPnp hp hrP cP₂ cP₁ hcP₂ hcP₁ (Ne.symm hPeq)).2
          rw [labelSeq_edgeToCE_eq, labelSeq_edgeToCE_eq] at hnp1 hnp2
          have hnp := not_prefix_append_of_incomp hnp1 hnp2
            (bridge :: edgeLabelSeq lamQ cQ₁) (bridge :: edgeLabelSeq lamQ cQ₂)
          exact ⟨fun heq ↦ hnp (heq ▸ List.prefix_refl _), hnp⟩
    | inr q₁ =>
      cases y' with
      | inl p₂ => exact absurd hxy Sum.Lex.not_inr_lt_inl
      | inr q₂ =>
        rw [← Sum.Lex.inl_bot] at hrS
        obtain ⟨_, _, _, hrQ, _⟩ := isSaturatedChain_ordinalSum_inl_inr_iff.mp hrS
        obtain ⟨cQ₁, hcQ₁, rfl⟩ := isSaturatedChain_ordinalSum_inr_iff.mp hc₁
        obtain ⟨cQ₂, hcQ₂, rfl⟩ := isSaturatedChain_ordinalSum_inr_iff.mp hc₂
        have hneQ : cQ₁ ≠ cQ₂ := fun h ↦ hne (by simp [h])
        simpa [labelSeq_edgeToCE_eq, edgeLabelSeq_ordinalSum_inr] using
          hQnp (Sum.Lex.inr_lt_inr_iff.mp hxy) hrQ cQ₁ cQ₂ hcQ₁ hcQ₂ hneQ

/-- Transporting `SatisfiesAtomOrderCond2` along an order isomorphism `e : A ≃o B`. -/
theorem satisfiesAtomOrderCond2_map_orderIso {A B : Type*} [PartialOrder A] [PartialOrder B]
    [BoundedOrder A] [BoundedOrder B] (e : A ≃o B) {ord : List A}
    (h : SatisfiesAtomOrderCond2 A ord) :
    SatisfiesAtomOrderCond2 B (ord.map e) := by
  obtain ⟨hnodup, hmem, hcond⟩ := (satisfiesAtomOrderCond2_def A ord).mp h
  refine (satisfiesAtomOrderCond2_def B (ord.map e)).mpr ⟨hnodup.map e.injective, ?_, ?_⟩
  · intro b
    simp only [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← map_bot e, apply_covBy_apply_iff]
      exact (hmem a).mp ha
    · intro hb
      refine ⟨e.symm b, (hmem _).mpr ?_, e.apply_symm_apply b⟩
      rw [← apply_covBy_apply_iff e.symm, map_bot e.symm] at hb
      exact hb
  · intro i j hij y hiy hjy
    have hi_lt : i.1 < ord.length := i.isLt.trans_eq (List.length_map _)
    have hj_lt : j.1 < ord.length := j.isLt.trans_eq (List.length_map _)
    have hiy' : ord[i.1] < e.symm y := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      simpa only [Fin.getElem_fin, List.getElem_map] using hiy
    have hjy' : ord[j.1] < e.symm y := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      simpa only [Fin.getElem_fin, List.getElem_map] using hjy
    obtain ⟨k, z, hkj, hcov, hzy, hkz⟩ :=
      hcond (i := ⟨i.1, hi_lt⟩) (j := ⟨j.1, hj_lt⟩) hij (e.symm y) hiy' hjy'
    refine ⟨⟨k.1, k.isLt.trans_eq (List.length_map _).symm⟩, e z, hkj, ?_, ?_, ?_⟩
    · simpa only [Fin.getElem_fin, List.getElem_map] using (apply_covBy_apply_iff e).mpr hcov
    · exact e.le_symm_apply.mp hzy
    · simpa only [Fin.getElem_fin, List.getElem_map] using e.lt_iff_lt.mpr hkz

private lemma filterMap_inl_map_eq {P Q : Type*} :
    ∀ (l : List (P ⊕ₗ Q)), (∀ x ∈ l, ∃ p : P, x = toLex (Sum.inl p)) →
      (l.filterMap fun x ↦ match ofLex x with
        | Sum.inl p => some p
        | Sum.inr _ => none).map (toLex ∘ Sum.inl) = l
  | [], _ => rfl
  | x :: xs, hall => by
    obtain ⟨p, rfl⟩ := hall x List.mem_cons_self
    simp only [List.filterMap_cons, ofLex_toLex, List.map_cons, Function.comp_apply]
    exact congrArg (toLex (Sum.inl p) :: ·)
      (filterMap_inl_map_eq xs fun y hy ↦ hall y (List.mem_cons_of_mem _ hy))

/-- If `(⊥ : P) < ⊤`, any atom ordering of `P ⊕ₗ Q` satisfying condition (2) restricts to
an atom ordering of `P` satisfying condition (2). -/
theorem satisfiesAtomOrderCond2_left_of_ordinalSum {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [BoundedOrder P] [BoundedOrder Q] (hnt : (⊥ : P) < ⊤) {ord : List (P ⊕ₗ Q)}
    (h : SatisfiesAtomOrderCond2 (P ⊕ₗ Q) ord) :
    ∃ ordP : List P, SatisfiesAtomOrderCond2 P ordP := by
  obtain ⟨hnodup, hmem, hcond⟩ := (satisfiesAtomOrderCond2_def _ ord).mp h
  have hcov_inl : ∀ x : P ⊕ₗ Q, (⊥ : P ⊕ₗ Q) ⋖ x → ∃ p : P, x = toLex (Sum.inl p) := by
    intro x hx
    rw [← Sum.Lex.inl_bot, sumLex_covBy_iff] at hx
    rcases hx with ⟨a, b, _, rfl, _⟩ | ⟨ha, _⟩ | ⟨_, _, h0, _⟩
    · exact ⟨b, rfl⟩
    · exact absurd (sumLex_inl_injective ha) hnt.ne
    · cases toLex.injective h0
  let ordP : List P := ord.filterMap fun x ↦ match ofLex x with
    | Sum.inl p => some p
    | Sum.inr _ => none
  have hmap : ordP.map (toLex ∘ Sum.inl) = ord :=
    filterMap_inl_map_eq ord fun x hx ↦ hcov_inl x ((hmem x).mp hx)
  have hlen : ordP.length = ord.length := by rw [← hmap, List.length_map]
  have hget : ∀ (m : ℕ) (hm₁ : m < ord.length) (hm₂ : m < ordP.length),
      ord[m] = toLex (Sum.inl ordP[m]) := fun m hm₁ hm₂ ↦ by
    have := congrArg (fun l : List (P ⊕ₗ Q) ↦ l[m]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hm₁,
      List.getElem?_eq_getElem hm₂, Option.map_some, Option.some.injEq] at this
    exact this.symm
  refine ⟨ordP, (satisfiesAtomOrderCond2_def P ordP).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [← hmap] at hnodup
    exact List.Nodup.of_map (toLex ∘ Sum.inl) hnodup
  · intro a
    constructor
    · intro ha
      have ha' : (toLex (Sum.inl a) : P ⊕ₗ Q) ∈ ord := hmap ▸ List.mem_map_of_mem ha
      have hcov := (hmem (toLex (Sum.inl a))).mp ha'
      rw [← Sum.Lex.inl_bot, sumLex_covBy_iff] at hcov
      rcases hcov with ⟨u, v, hu, hv, huv⟩ | ⟨_, h0⟩ | ⟨_, _, h0, _⟩
      · have hbu : ⊥ = u := sumLex_inl_injective hu
        have hav : a = v := sumLex_inl_injective hv
        subst u v
        exact huv
      · cases toLex.injective h0
      · cases toLex.injective h0
    · intro ha
      have hcov : (⊥ : P ⊕ₗ Q) ⋖ toLex (Sum.inl a) :=
        (sumLex_covBy_iff _ _).mpr (Or.inl ⟨⊥, a, rfl, rfl, ha⟩)
      have ha' : (toLex (Sum.inl a) : P ⊕ₗ Q) ∈ ord := (hmem (toLex (Sum.inl a))).mpr hcov
      rw [← hmap, List.mem_map] at ha'
      rcases ha' with ⟨b, hb, heq⟩
      exact sumLex_inl_injective heq ▸ hb
  · intro i j hij y hiy hjy
    have hiy' : ord[i.1]'(hlen ▸ i.2) < (toLex (Sum.inl y) : P ⊕ₗ Q) := by
      rw [hget i.1 (hlen ▸ i.2) i.2, Sum.Lex.inl_lt_inl_iff]
      exact hiy
    have hjy' : ord[j.1]'(hlen ▸ j.2) < (toLex (Sum.inl y) : P ⊕ₗ Q) := by
      rw [hget j.1 (hlen ▸ j.2) j.2, Sum.Lex.inl_lt_inl_iff]
      exact hjy
    obtain ⟨k, z, hkj, hvz, hzy, hkz⟩ :=
      hcond (i := ⟨i.1, hlen ▸ i.2⟩) (j := ⟨j.1, hlen ▸ j.2⟩) hij (toLex (Sum.inl y)) hiy' hjy'
    have hzk : ∃ zP : P, z = toLex (Sum.inl zP) := by
      obtain ⟨z', rfl⟩ := toLex.surjective z
      cases z' with
      | inl zP => exact ⟨zP, rfl⟩
      | inr zQ => exact absurd hzy Sum.Lex.not_inr_le_inl
    obtain ⟨zP, rfl⟩ := hzk
    have hvz' : ordP[j] ⋖ zP := by
      change ord[j.1]'(hlen ▸ j.2) ⋖ toLex (Sum.inl zP) at hvz
      rw [hget j.1 (hlen ▸ j.2) j.2, sumLex_covBy_iff] at hvz
      rcases hvz with ⟨u, v, hu, hv, huv⟩ | ⟨_, h0⟩ | ⟨_, _, h0, _⟩
      · have hju := (sumLex_inl_injective hu).symm
        have hzv := (sumLex_inl_injective hv).symm
        rw [hju, hzv] at huv
        exact huv
      · cases toLex.injective h0
      · cases toLex.injective h0
    have hkz' : ordP[k.1]'(hlen.symm ▸ k.2) < zP := by
      change ord[k.1]'k.2 < toLex (Sum.inl zP) at hkz
      rw [hget k.1 k.2 (hlen.symm ▸ k.2), Sum.Lex.inl_lt_inl_iff] at hkz
      exact hkz
    exact ⟨⟨k.1, hlen.symm ▸ k.2⟩, zP, hkj, hvz', Sum.Lex.inl_le_inl_iff.mp hzy, hkz'⟩

/-- Graded EC-shellable poset `PGrad ⊕ₗ PGradᵒᵈ` that is neither CL-shellable nor dual
CL-shellable (`ct-hershstadnyk.tex:629`). -/
theorem exists_graded_ec_neither_cl_nor_dual_cl :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P) (_ : GradeOrder ℕ P),
      IsECShellable P ∧ IsCCShellable P ∧ IsTCLShellable P ∧
        ¬ IsCLShellable P ∧ ¬ IsCLShellable Pᵒᵈ := by
  let _instGD : GradeOrder ℕ PGradᵒᵈ := Order.gradeOrderDual
  have hEC : IsECShellable (PGrad ⊕ₗ PGradᵒᵈ) :=
    (isECShellable_def _).mpr ⟨ℕ, inferInstance, ordinalSumEdge pGradEC pGradDualEL 0,
      ordinalSum_isECLabeling 0 isECLabeling_pGradEC isECLabeling_pGradDualEL⟩
  refine ⟨PGrad ⊕ₗ PGradᵒᵈ, inferInstance, inferInstance, inferInstance, sumLexGradeOrder,
    hEC, hEC.isCCShellable, hEC.isCCShellable.isTCLShellable, ?_, ?_⟩
  · intro hCL
    obtain ⟨ord, hord⟩ := isCLShellable_implies_exists_cond2 hCL
    have _ : Nontrivial PGrad := ⟨⟨⟨0⟩, ⟨14⟩, fun h ↦ by
      have h' : (0 : ℕ) = 14 := congrArg (fun x : PGrad ↦ x.val.1) h
      omega⟩⟩
    obtain ⟨ordP, hordP⟩ := satisfiesAtomOrderCond2_left_of_ordinalSum bot_lt_top hord
    exact not_satisfiesAtomOrderCond2_pGrad ordP hordP
  · intro hCL
    obtain ⟨ord, hord⟩ := isCLShellable_implies_exists_cond2 hCL
    have hord' :=
      satisfiesAtomOrderCond2_map_orderIso (OrderIso.sumLexDualAntidistrib PGrad PGradᵒᵈ) hord
    have _ : Nontrivial (PGradᵒᵈ)ᵒᵈ :=
      ⟨⟨OrderDual.toDual (OrderDual.toDual ⟨0⟩), OrderDual.toDual (OrderDual.toDual ⟨14⟩),
        fun h ↦ by
          have h' : (0 : ℕ) = 14 :=
            congrArg (fun x ↦ (OrderDual.ofDual (OrderDual.ofDual x)).val.1) h
          omega⟩⟩
    obtain ⟨ordQ, hordQ⟩ := satisfiesAtomOrderCond2_left_of_ordinalSum bot_lt_top hord'
    have hordP := satisfiesAtomOrderCond2_map_orderIso (OrderIso.dualDual PGrad).symm hordQ
    exact not_satisfiesAtomOrderCond2_pGrad _ hordP

/-- Nongraded EC-shellable poset `QNongrad ⊕ₗ QNongradᵒᵈ` that is neither CL-shellable nor
dual CL-shellable (`ct-hershstadnyk.tex:629`). -/
theorem exists_nongraded_ec_neither_cl_nor_dual_cl :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P),
      IsEmpty (GradeOrder ℕ P) ∧
      IsECShellable P ∧ IsCCShellable P ∧ IsTCLShellable P ∧
        ¬ IsCLShellable P ∧ ¬ IsCLShellable Pᵒᵈ := by
  have hEC : IsECShellable (QNongrad ⊕ₗ QNongradᵒᵈ) :=
    (isECShellable_def _).mpr ⟨ℕ, inferInstance, ordinalSumEdge qNongradEC qNongradDualEL 0,
      ordinalSum_isECLabeling 0 isECLabeling_qNongradEC isECLabeling_qNongradDualEL⟩
  refine ⟨QNongrad ⊕ₗ QNongradᵒᵈ, inferInstance, inferInstance, inferInstance,
    ⟨fun inst ↦ ?_⟩, hEC, hEC.isCCShellable, hEC.isCCShellable.isTCLShellable, ?_, ?_⟩
  · obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := not_graded_qNongrad
    let cQ : List QNongradᵒᵈ :=
      [OrderDual.toDual ⟨11⟩, OrderDual.toDual ⟨9⟩, OrderDual.toDual ⟨7⟩,
        OrderDual.toDual ⟨1⟩, OrderDual.toDual ⟨0⟩]
    have hcQ : IsSaturatedChain (⊥ : QNongradᵒᵈ) ⊤ cQ :=
      (mem_satChains_iff qNongradDualCov qNongradDualLevel qNongradDual_covBy_iff
        qNongradDual_lvl_cov qNongradDual_lvl_mono ⊥ ⊤ cQ).mp (by decide)
    have hm₁ :
        IsMaximalChain (c₁.map (toLex ∘ Sum.inl) ++ cQ.map (toLex ∘ Sum.inr) :
          List (QNongrad ⊕ₗ QNongradᵒᵈ)) :=
      isMaximalChain_def.mpr <|
        isSaturatedChain_ordinalSum_inl_inr_iff.mpr ⟨c₁, cQ, isMaximalChain_def.mp h₁, hcQ, rfl⟩
    have hm₂ :
        IsMaximalChain (c₂.map (toLex ∘ Sum.inl) ++ cQ.map (toLex ∘ Sum.inr) :
          List (QNongrad ⊕ₗ QNongradᵒᵈ)) :=
      isMaximalChain_def.mpr <|
        isSaturatedChain_ordinalSum_inl_inr_iff.mpr ⟨c₂, cQ, isMaximalChain_def.mp h₂, hcQ, rfl⟩
    have e₁ := (length_eq_of_isSaturatedChain_of_gradeOrder (isMaximalChain_def.mp hm₁)).2
    have e₂ := (length_eq_of_isSaturatedChain_of_gradeOrder (isMaximalChain_def.mp hm₂)).2
    simp only [List.length_append, List.length_map] at e₁ e₂
    exact hne (by omega)
  · intro hCL
    obtain ⟨ord, hord⟩ := isCLShellable_implies_exists_cond2 hCL
    obtain ⟨ordQ, hordQ⟩ :=
      satisfiesAtomOrderCond2_left_of_ordinalSum (by decide : (⊥ : QNongrad) < ⊤) hord
    exact not_satisfiesAtomOrderCond2_qNongrad ordQ hordQ
  · intro hCL
    obtain ⟨ord, hord⟩ := isCLShellable_implies_exists_cond2 hCL
    have hord' := satisfiesAtomOrderCond2_map_orderIso
      (OrderIso.sumLexDualAntidistrib QNongrad QNongradᵒᵈ) hord
    have _ : Nontrivial (QNongradᵒᵈ)ᵒᵈ :=
      ⟨⟨OrderDual.toDual (OrderDual.toDual ⟨0⟩),
        OrderDual.toDual (OrderDual.toDual ⟨11⟩), by decide⟩⟩
    obtain ⟨ordQ, hordQ⟩ := satisfiesAtomOrderCond2_left_of_ordinalSum bot_lt_top hord'
    have hordP := satisfiesAtomOrderCond2_map_orderIso (OrderIso.dualDual QNongrad).symm hordQ
    exact not_satisfiesAtomOrderCond2_qNongrad _ hordP

/-- Graded poset existence: there exists a finite bounded `ℕ`-graded poset that is CC-shellable
but not CL-shellable (`thm:cc but not cl posets`, graded case). -/
theorem exists_graded_ccShellable_not_clShellable :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P) (_ : GradeOrder ℕ P),
      IsCCShellable P ∧ ¬ IsCLShellable P :=
  ⟨PGrad, inferInstance, inferInstance, inferInstance, inferInstance,
    isCCShellable_pGrad, not_isCLShellable_pGrad⟩

/-- Nongraded poset existence: there exists a finite bounded poset admitting no `GradeOrder ℕ`
grading that is CC-shellable but not CL-shellable (`thm:cc but not cl posets`, nongraded case). -/
theorem exists_nongraded_ccShellable_not_clShellable :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P),
      IsEmpty (GradeOrder ℕ P) ∧ IsCCShellable P ∧ ¬ IsCLShellable P :=
  ⟨QNongrad, inferInstance, inferInstance, inferInstance,
    isEmpty_gradeOrder_qNongrad, isCCShellable_qNongrad, not_isCLShellable_qNongrad⟩

/-- Theorem `thm:cc but not cl posets` (`ct-hershstadnyk.tex:613-615,629`): there exist both
graded and nongraded posets that are CC-shellable (in fact EC- and TCL-shellable) but not
CL-shellable, as well as graded and nongraded CC-shellable posets that are neither CL-shellable
nor dual CL-shellable. -/
theorem thm_cc_but_not_cl_posets :
    (∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P) (_ : GradeOrder ℕ P),
      IsCCShellable P ∧ ¬ IsCLShellable P) ∧
    (∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P),
      IsEmpty (GradeOrder ℕ P) ∧ IsCCShellable P ∧ ¬ IsCLShellable P) ∧
    (∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P) (_ : GradeOrder ℕ P),
      IsCCShellable P ∧ ¬ IsCLShellable P ∧ ¬ IsCLShellable Pᵒᵈ) ∧
    (∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Fintype P),
      IsEmpty (GradeOrder ℕ P) ∧ IsCCShellable P ∧ ¬ IsCLShellable P ∧ ¬ IsCLShellable Pᵒᵈ) := by
  obtain ⟨P₁, _, _, _, _, _, hCC₁, _, hnCL₁, hndCL₁⟩ := exists_graded_ec_neither_cl_nor_dual_cl
  obtain ⟨P₂, _, _, _, hng₂, _, hCC₂, _, hnCL₂, hndCL₂⟩ :=
    exists_nongraded_ec_neither_cl_nor_dual_cl
  exact ⟨exists_graded_ccShellable_not_clShellable,
    exists_nongraded_ccShellable_not_clShellable,
    ⟨P₁, inferInstance, inferInstance, inferInstance, inferInstance, hCC₁, hnCL₁, hndCL₁⟩,
    ⟨P₂, inferInstance, inferInstance, inferInstance, hng₂, hCC₂, hnCL₂, hndCL₂⟩⟩

end OrdinalSumSection

end Papers.arxiv_2503_22110
