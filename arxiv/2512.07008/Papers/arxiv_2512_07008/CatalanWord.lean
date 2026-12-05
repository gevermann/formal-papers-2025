module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Combinatorial proofs of
   totals of some statistics on Catalan words", arXiv:2512.07008,
   https://arxiv.org/abs/2512.07008v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck,
"Combinatorial proofs of totals of some statistics on Catalan words",
arXiv:2512.07008 (v1), https://arxiv.org/abs/2512.07008v1.
Original paper copyright (c) 2025 Mark Shattuck, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2512_07008/README.md.
-/

public import PaperLib.Combinatorics.LatticePath.BalancedPath
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.DropRight

/-!
# Catalan Words, Shattuck's Bijection `ι`, and Marked Dyck Paths

Foundational objects and bijections of Mark Shattuck, *"Combinatorial proofs of totals of some
statistics on Catalan words"* (`arXiv:2512.07008v1`, Section 1 and Section 2.1):

- **Catalan words (`CatalanWord`)**: positive sequences `w : Fin n → ℕ` with `w 0 = 1` and
  `w (i + 1) ≤ w i + 1`, growth bound `w i ≤ i + 1`, decidable equality, and `Fintype`.
- **Shattuck's bijection `ι : C_n ≃ D_n` (`catalanWordEquivDyck`)**: maps `w` to the unique Dyck
  word of semilength `n` whose `i`-th `U` step from the left ends at height `w i`, proving
  `|C_n| = catalan n`, `|C_4| = 14`, and the `n = 6` benchmark `123321 ↦ u^3 d u d^2 u d^2 u d`.
- **Factors, marked paths, and units (`factorCount`, `MarkedDyckPath`,
  `markedHeightOneUpEquivMultiUnit`, `MarkedUpHeightGeTwo`)**: contiguous factor occurrences,
  `|D_m(u)| = m C_m`, height-one `U` bijection with multi-unit paths in `D_{m+1}`, and
  `|E_m| = m C_m - (C_{m+1} - C_m)`.

## Main declarations

- `Papers.arxiv_2512_07008.CatalanWord`, `CatalanWord.le_index_add_one`, `CatalanWord.le_length`,
  `downRunAfter`, `catalanWordToSteps`, `upStepFinalHeights`, `dyckToCatalanWord`,
  `catalanWordEquivDyck`, `card_catalanWord`, `card_catalanWord_four`,
  `exampleCatalanWordSix`, `toList_catalanWordEquivDyck_exampleSix`.
- `Papers.arxiv_2512_07008.factorCount`, `factorSplitEquiv`, `MarkedDyckPath`,
  `markedDyckPathEquivSigma`, `card_markedDyckPath_eq_sum`, `card_markedDyckPath_U`,
  `markedHeightOneUpEquivMultiUnit`, `card_markedDyckPath_U_height_one`, `MarkedUpHeightGeTwo`,
  `card_markedUpHeightGeTwo`.

## Source correspondence (`arXiv:2512.07008v1`, `Comb_proofs.tex`)

- Section 1 (lines 66–119): `CatalanWord`, `catalanWordEquivDyck`, `card_catalanWord`,
  `card_catalanWord_four`, `exampleCatalanWordSix`, `toList_catalanWordEquivDyck_exampleSix`,
  `factorCount`, `MarkedDyckPath`, `card_markedDyckPath_eq_sum`.
- Section 2.1 (lines 128–131): `card_markedDyckPath_U`, `markedHeightOneUpEquivMultiUnit`,
  `card_markedDyckPath_U_height_one`, `MarkedUpHeightGeTwo`, `card_markedUpHeightGeTwo`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset
open Combinatorics
open DyckStep (U D)

namespace Papers.arxiv_2512_07008

/-! ### Catalan Words `C_n` -/

/-- A Catalan word of length `n`: a sequence `w : Fin n → ℕ` of positive integers starting with `1`
(whenever `0 < n`) such that each entry exceeds its predecessor by at most `1`. -/
@[ext] structure CatalanWord (n : ℕ) where
  /-- Underlying sequence of letters `w_0, …, w_{n-1}` (shifted to `0`-based indexing). -/
  letter : Fin n → ℕ
  /-- Every letter is positive (`1 ≤ w i`). -/
  one_le : ∀ i : Fin n, 1 ≤ letter i
  /-- When `0 < n`, the initial letter equals `1`. -/
  first_eq_one : ∀ h : 0 < n, letter ⟨0, h⟩ = 1
  /-- Each subsequent letter is at most `1` greater than its predecessor. -/
  step_le : ∀ (i : ℕ) (hi : i + 1 < n),
    letter ⟨i + 1, hi⟩ ≤ letter ⟨i, Nat.lt_of_succ_lt hi⟩ + 1
  deriving DecidableEq

namespace CatalanWord

/-- Coercion of a `CatalanWord n` to its letter function `Fin n → ℕ`. -/
instance instCoeFun (n : ℕ) : CoeFun (CatalanWord n) (fun _ ↦ Fin n → ℕ) := ⟨CatalanWord.letter⟩

@[simp] theorem coe_mk {n : ℕ} (letter : Fin n → ℕ) (h1 h2 h3) (i : Fin n) :
    (⟨letter, h1, h2, h3⟩ : CatalanWord n) i = letter i := rfl

@[simp, grind =] theorem apply_zero {n : ℕ} (w : CatalanWord n) (h : 0 < n) :
    w ⟨0, h⟩ = 1 := w.first_eq_one h

/-- Every letter `w i` of a Catalan word satisfies `w i ≤ i + 1`. -/
theorem le_index_add_one {n : ℕ} (w : CatalanWord n) (i : Fin n) : w i ≤ i.1 + 1 := by
  rcases i with ⟨j, hj⟩; induction j with
  | zero => simp [w.first_eq_one hj]
  | succ j ih =>
    have hstep : w ⟨j + 1, hj⟩ ≤ w ⟨j, Nat.lt_of_succ_lt hj⟩ + 1 := w.step_le j hj
    have hprev : w ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ j + 1 := ih (Nat.lt_of_succ_lt hj)
    change w ⟨j + 1, hj⟩ ≤ j + 1 + 1; omega

/-- Every letter `w i` of `w : CatalanWord n` is at most `n`. -/
theorem le_length {n : ℕ} (w : CatalanWord n) (i : Fin n) : w i ≤ n := by
  have := w.le_index_add_one i; omega

/-- Equivalence between `CatalanWord n` and bounded functions `Fin n → Fin (n + 1)` satisfying
positivity, initial value `1`, and unit-step growth. -/
def boundedWordEquiv (n : ℕ) : CatalanWord n ≃
    {f : Fin n → Fin (n + 1) // (∀ i : Fin n, 1 ≤ (f i).1) ∧ (∀ h : 0 < n, (f ⟨0, h⟩).1 = 1) ∧
      (∀ i : Fin n, ∀ hi : i.1 + 1 < n, (f ⟨i.1 + 1, hi⟩).1 ≤ (f i).1 + 1)} :=
  ⟨fun w ↦ ⟨fun i ↦ ⟨w i, Nat.lt_succ_of_le (w.le_length i)⟩,
      w.one_le, w.first_eq_one, fun i hi ↦ w.step_le i.1 hi⟩,
    fun f ↦ ⟨fun i ↦ (f.1 i).1, f.2.1, f.2.2.1, fun i hi ↦ f.2.2.2 ⟨i, by omega⟩ hi⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Computable `Fintype` instance on `CatalanWord n` via bounded sequences `Fin n → Fin (n + 1)`. -/
instance instFintype (n : ℕ) : Fintype (CatalanWord n) :=
  Fintype.ofEquiv _ (boundedWordEquiv n).symm

end CatalanWord

/-! ### Shattuck's Bijection `ι : C_n ≃ D_n` -/

/-- Number of contiguous `D` steps immediately following the `i`-th `U` step in the Dyck word
associated to `w : CatalanWord n`. -/
def downRunAfter {n : ℕ} (w : CatalanWord n) (i : Fin n) : ℕ :=
  if h : i.1 + 1 < n then w i + 1 - w ⟨i.1 + 1, h⟩ else w i

/-- Definitional characterization of `downRunAfter`. -/
theorem downRunAfter_def {n : ℕ} (w : CatalanWord n) (i : Fin n) :
    downRunAfter w i = if h : i.1 + 1 < n then w i + 1 - w ⟨i.1 + 1, h⟩ else w i := rfl

/-- Underlying `List DyckStep` associated to `w : CatalanWord n`, concatenating `U D^{r_i}` over
`i : Fin n` with `r_i = downRunAfter w i`. -/
def catalanWordToSteps {n : ℕ} (w : CatalanWord n) : List DyckStep :=
  ((List.finRange n).map fun i ↦ U :: List.replicate (downRunAfter w i) D).flatten

/-- Definitional characterization of `catalanWordToSteps`. -/
theorem catalanWordToSteps_def {n : ℕ} (w : CatalanWord n) :
    catalanWordToSteps w =
      ((List.finRange n).map fun i ↦ U :: List.replicate (downRunAfter w i) D).flatten := rfl

/-- Sequence of final heights of all `U` steps encountered along a `List DyckStep` starting from
current height `h : ℕ` (with `ℕ`-truncated `h - 1` on `D`, matching signed height on Dyck paths). -/
def upStepFinalHeights : List DyckStep → ℕ → List ℕ
  | [], _ => []
  | U :: t, h => (h + 1) :: upStepFinalHeights t (h + 1)
  | D :: t, h => upStepFinalHeights t (h - 1)

/-- Definitional characterization of `upStepFinalHeights`. -/
theorem upStepFinalHeights_def (l : List DyckStep) (h : ℕ) :
    upStepFinalHeights l h = match l with
      | [] => [] | U :: t => (h + 1) :: upStepFinalHeights t (h + 1)
      | D :: t => upStepFinalHeights t (h - 1) := by
  cases l with | nil => rfl | cons s _ => cases s <;> rfl

@[simp, grind =] theorem upStepFinalHeights_nil (h : ℕ) : upStepFinalHeights [] h = [] := rfl

@[simp, grind =] theorem upStepFinalHeights_cons_U (t : List DyckStep) (h : ℕ) :
    upStepFinalHeights (U :: t) h = (h + 1) :: upStepFinalHeights t (h + 1) := rfl

@[simp, grind =] theorem upStepFinalHeights_cons_D (t : List DyckStep) (h : ℕ) :
    upStepFinalHeights (D :: t) h = upStepFinalHeights t (h - 1) := rfl

/-- Length of `upStepFinalHeights l h` equals `l.count U`. -/
@[simp, grind =] theorem length_upStepFinalHeights (l : List DyckStep) (h : ℕ) :
    (upStepFinalHeights l h).length = l.count U := by
  induction l generalizing h with | nil => rfl | cons s t ih => cases s <;> simp [ih]

private def blocksToSteps (rs : List ℕ) : List DyckStep :=
  (rs.map fun r ↦ U :: List.replicate r D).flatten

private theorem blocksToSteps_nil : blocksToSteps [] = [] := rfl

private theorem blocksToSteps_cons (r : ℕ) (rs : List ℕ) :
    blocksToSteps (r :: rs) = U :: (List.replicate r D ++ blocksToSteps rs) := rfl

private theorem catalanWordToSteps_eq_blocksToSteps {n : ℕ} (w : CatalanWord n) :
    catalanWordToSteps w = blocksToSteps (List.ofFn (downRunAfter w)) := by
  rw [catalanWordToSteps_def, blocksToSteps, List.ofFn_eq_map, List.map_map]; rfl

private theorem dyckHeight_replicate_D (r : ℕ) :
    dyckHeight (List.replicate r D) = -(r : ℤ) := by
  rw [dyckHeight_def, List.count_replicate, List.count_replicate]; simp

private theorem negDownCount_replicate_D {h r : ℕ} (hr : r ≤ h) :
    negDownCount (h : ℤ) (List.replicate r D) = 0 := by
  induction r generalizing h with | zero => simp | succ r ih =>
    rw [List.replicate_succ, negDownCount_cons_D, ite_eq_right_iff.mpr (by omega), zero_add,
      show (h : ℤ) - 1 = ((h - 1 : ℕ) : ℤ) by omega]; exact ih (by omega)

private theorem upStepFinalHeights_replicate_D (r h : ℕ) :
    upStepFinalHeights (List.replicate r D) h = [] := by
  induction r generalizing h with | zero => rfl | succ _ ih => simp [List.replicate_succ, ih]

private theorem upStepFinalHeights_append_of_negDownCount_eq_zero {l₁ : List DyckStep}
    (l₂ : List DyckStep) {h : ℕ} (hneg : negDownCount (h : ℤ) l₁ = 0) :
    upStepFinalHeights (l₁ ++ l₂) h =
      upStepFinalHeights l₁ h ++ upStepFinalHeights l₂ ((h : ℤ) + dyckHeight l₁).toNat := by
  induction l₁ generalizing h with | nil => simp | cons s t ih => cases s with
    | U =>
      rw [negDownCount_cons_U, show (h : ℤ) + 1 = ((h + 1 : ℕ) : ℤ) by omega] at hneg
      simp only [List.cons_append, upStepFinalHeights_cons_U, dyckHeight_cons_U]
      rw [ih hneg]; congr 3; omega
    | D =>
      rw [negDownCount_cons_D] at hneg; split_ifs at hneg
      · omega
      · rw [zero_add, show (h : ℤ) - 1 = ((h - 1 : ℕ) : ℤ) by omega] at hneg
        simp only [List.cons_append, upStepFinalHeights_cons_D, dyckHeight_cons_D]
        rw [ih hneg]; congr 2; omega

private def targetHeightAfter {n : ℕ} (w : CatalanWord n) (k : ℕ) : ℕ :=
  if h : k < n then w ⟨k, h⟩ - 1 else 0

private theorem targetHeightAfter_zero {n : ℕ} (w : CatalanWord n) :
    targetHeightAfter w 0 = 0 := by
  simp only [targetHeightAfter]; split_ifs with h <;> [rw [w.first_eq_one h]; rfl]

private theorem suffixBlocks_props {n : ℕ} (w : CatalanWord n) :
    ∀ k : ℕ, k ≤ n → let l := blocksToSteps ((List.ofFn (downRunAfter w)).drop k)
      dyckHeight l = -(targetHeightAfter w k : ℤ) ∧
      negDownCount (targetHeightAfter w k : ℤ) l = 0 ∧
      upStepFinalHeights l (targetHeightAfter w k) = (List.ofFn w).drop k := by
  intro k hk; induction hd : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn; dsimp only; rw [List.drop_of_length_le (by simp), List.drop_of_length_le (by simp),
      blocksToSteps_nil]; simp [targetHeightAfter]
  | succ m ih =>
    have hlt : k < n := by omega
    let i : Fin n := ⟨k, hlt⟩
    have hdrop1 : (List.ofFn (downRunAfter w)).drop k =
        downRunAfter w i :: (List.ofFn (downRunAfter w)).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_ofFn]
    have hdrop2 : (List.ofFn w).drop k = w i :: (List.ofFn w).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_ofFn]
    obtain ⟨ihH, ihN, ihU⟩ := ih (k + 1) (by omega) (by omega)
    have hEq1 : targetHeightAfter w k + 1 = w i := by
      simp only [targetHeightAfter, hlt, ↓reduceDIte]
      have : 1 ≤ w ⟨k, hlt⟩ := w.one_le i; change w ⟨k, hlt⟩ - 1 + 1 = w ⟨k, hlt⟩; omega
    have hEq2 : downRunAfter w i + targetHeightAfter w (k + 1) = w i := by
      simp only [downRunAfter, targetHeightAfter]; split_ifs with h
      · have : 1 ≤ w ⟨k + 1, h⟩ := w.one_le ⟨k + 1, h⟩
        have : w ⟨k + 1, h⟩ ≤ w ⟨k, hlt⟩ + 1 := w.step_le k h
        change (w ⟨k, hlt⟩ + 1 - w ⟨k + 1, h⟩) + (w ⟨k + 1, h⟩ - 1) = w ⟨k, hlt⟩; omega
      · omega
    have hblkH : dyckHeight (U :: List.replicate (downRunAfter w i) D) =
        (targetHeightAfter w (k + 1) : ℤ) - (targetHeightAfter w k : ℤ) := by
      rw [dyckHeight_cons_U, dyckHeight_replicate_D]; omega
    have hblkN : negDownCount (targetHeightAfter w k : ℤ)
        (U :: List.replicate (downRunAfter w i) D) = 0 := by
      rw [negDownCount_cons_U, show (targetHeightAfter w k : ℤ) + 1 = (w i : ℤ) by omega]
      exact negDownCount_replicate_D (by omega)
    dsimp only; rw [hdrop1, blocksToSteps_cons, ← List.cons_append]
    refine ⟨by rw [dyckHeight_append, hblkH, ihH]; omega, ?_, ?_⟩
    · rw [negDownCount_append, hblkN, zero_add, hblkH, show (targetHeightAfter w k : ℤ) +
        ((targetHeightAfter w (k + 1) : ℤ) - (targetHeightAfter w k : ℤ)) =
        (targetHeightAfter w (k + 1) : ℤ) by omega]; exact ihN
    · rw [upStepFinalHeights_append_of_negDownCount_eq_zero _ hblkN, hdrop2,
        upStepFinalHeights_cons_U, upStepFinalHeights_replicate_D, List.singleton_append, hEq1,
        hblkH, show ((targetHeightAfter w k : ℤ) + ((targetHeightAfter w (k + 1) : ℤ) -
          (targetHeightAfter w k : ℤ))).toNat = targetHeightAfter w (k + 1) by omega, ihU]

/-- `catalanWordToSteps w` is a Dyck list. -/
theorem isDyckList_catalanWordToSteps {n : ℕ} (w : CatalanWord n) :
    IsDyckList (catalanWordToSteps w) := by
  obtain ⟨hH, hN, _⟩ := suffixBlocks_props w 0 (Nat.zero_le n)
  simp only [List.drop_zero, targetHeightAfter_zero, Nat.cast_zero, neg_zero] at hH hN
  exact (isDyckList_iff_negDownCount_eq_zero _).mpr
    (catalanWordToSteps_eq_blocksToSteps w ▸ ⟨hH, hN⟩)

/-- Starting at height `0`, the final heights of the `U` steps of `catalanWordToSteps w` are
precisely `List.ofFn w`. -/
@[simp, grind =] theorem upStepFinalHeights_catalanWordToSteps {n : ℕ} (w : CatalanWord n) :
    upStepFinalHeights (catalanWordToSteps w) 0 = List.ofFn w := by
  obtain ⟨_, _, hU⟩ := suffixBlocks_props w 0 (Nat.zero_le n)
  simpa [List.drop_zero, targetHeightAfter_zero, ← catalanWordToSteps_eq_blocksToSteps] using hU

/-- `catalanWordToSteps w` contains exactly `n` `U` steps. -/
@[simp, grind =] theorem count_U_catalanWordToSteps {n : ℕ} (w : CatalanWord n) :
    (catalanWordToSteps w).count U = n := by
  have hlen := congrArg List.length (upStepFinalHeights_catalanWordToSteps w)
  rwa [length_upStepFinalHeights, List.length_ofFn] at hlen

/-- `catalanWordToSteps w` contains exactly `n` `D` steps. -/
@[simp, grind =] theorem count_D_catalanWordToSteps {n : ℕ} (w : CatalanWord n) :
    (catalanWordToSteps w).count D = n := by
  have hdy := ((isDyckList_def _).mp (isDyckList_catalanWordToSteps w)).1
  rw [dyckHeight_def, count_U_catalanWordToSteps] at hdy; omega

/-- Every prefix of `catalanWordToSteps w` has at least as many `U` steps as `D` steps. -/
theorem count_D_take_le_count_U_catalanWordToSteps {n : ℕ} (w : CatalanWord n) (i : ℕ) :
    ((catalanWordToSteps w).take i).count D ≤ ((catalanWordToSteps w).take i).count U := by
  have hpre := ((isDyckList_def _).mp (isDyckList_catalanWordToSteps w)).2 i
  rw [dyckHeight_def] at hpre; omega

private theorem one_le_mem_upStepFinalHeights (l : List DyckStep) (h : ℕ) :
    ∀ a ∈ upStepFinalHeights l h, 1 ≤ a := by
  induction l generalizing h with | nil => simp | cons s t ih => cases s with
    | U => intro a ha; rcases List.mem_cons.mp ha with rfl | ha <;> [omega; exact ih (h + 1) a ha]
    | D => exact ih (h - 1)

private theorem head_upStepFinalHeights_le (l : List DyckStep) (h : ℕ) :
    ∀ a : ℕ, (upStepFinalHeights l h)[0]? = some a → a ≤ h + 1 := by
  induction l generalizing h with | nil => simp | cons s t ih =>
    cases s with | U => simp | D => intro a ha; have := ih (h - 1) a ha; omega

private theorem step_le_upStepFinalHeights (l : List DyckStep) (h : ℕ) :
    ∀ (i : ℕ) (hi : i + 1 < (upStepFinalHeights l h).length),
      (upStepFinalHeights l h)[i + 1] ≤ (upStepFinalHeights l h)[i]'(Nat.lt_of_succ_lt hi) + 1 := by
  induction l generalizing h with | nil => simp | cons s t ih => cases s with
    | D => exact ih (h - 1)
    | U => intro i hi; cases i with
      | zero =>
        simp only [upStepFinalHeights_cons_U, List.length_cons, Nat.add_lt_add_iff_right] at hi ⊢
        exact head_upStepFinalHeights_le t (h + 1) _ (List.getElem?_eq_getElem hi)
      | succ j => exact ih (h + 1) j (Nat.lt_of_succ_lt_succ hi)

private theorem first_upStepFinalHeights_eq_one_of_negDownCount {l : List DyckStep}
    (hneg : negDownCount 0 l = 0) (hl : 0 < (upStepFinalHeights l 0).length) :
    (upStepFinalHeights l 0)[0] = 1 := by
  cases l with | nil => simp at hl | cons s _ => cases s with
    | U => rfl | D => simp only [negDownCount_cons_D, le_refl, ↓reduceIte] at hneg; omega

private theorem eq_of_upStepFinalHeights_eq {l₁ l₂ : List DyckStep} {h : ℕ}
    (h₁ : negDownCount (h : ℤ) l₁ = 0) (h₂ : negDownCount (h : ℤ) l₂ = 0)
    (hd : dyckHeight l₁ = dyckHeight l₂)
    (hu : upStepFinalHeights l₁ h = upStepFinalHeights l₂ h) : l₁ = l₂ := by
  induction l₁ generalizing l₂ h with
  | nil => cases l₂ with | nil => rfl | cons s t₂ => cases s with
    | U => simp at hu
    | D =>
      have hlen := congrArg List.length hu
      simp only [upStepFinalHeights_nil, List.length_nil, upStepFinalHeights_cons_D,
        length_upStepFinalHeights] at hlen
      rw [dyckHeight_nil, dyckHeight_cons_D, dyckHeight_def, ← hlen] at hd; omega
  | cons s₁ t₁ ih => cases s₁ with
    | U => cases l₂ with | nil => simp at hu | cons s₂ t₂ => cases s₂ with
      | U =>
        simp only [upStepFinalHeights_cons_U, List.cons.injEq, true_and] at hu
        simp only [dyckHeight_cons_U] at hd
        rw [negDownCount_cons_U, show (h : ℤ) + 1 = ((h + 1 : ℕ) : ℤ) by omega] at h₁ h₂
        exact congrArg (U :: ·) (ih h₁ h₂ (by omega) hu)
      | D =>
        rw [negDownCount_cons_D] at h₂; split_ifs at h₂
        · omega
        · have := head_upStepFinalHeights_le t₂ (h - 1) (h + 1)
            (by rw [← upStepFinalHeights_cons_D, ← hu]; rfl); omega
    | D =>
      rw [negDownCount_cons_D] at h₁; split_ifs at h₁
      · omega
      · rename_i hh₁; rw [zero_add, show (h : ℤ) - 1 = ((h - 1 : ℕ) : ℤ) by omega] at h₁
        cases l₂ with
        | nil =>
          have hlen := congrArg List.length hu
          simp only [upStepFinalHeights_cons_D, length_upStepFinalHeights, upStepFinalHeights_nil,
            List.length_nil] at hlen
          rw [dyckHeight_cons_D, dyckHeight_nil, dyckHeight_def, hlen] at hd; omega
        | cons s₂ t₂ => cases s₂ with
          | U =>
            have := head_upStepFinalHeights_le t₁ (h - 1) (h + 1)
              (by rw [← upStepFinalHeights_cons_D, hu]; rfl); omega
          | D =>
            rw [negDownCount_cons_D, ite_eq_right_iff.mpr (fun hle ↦ False.elim (hh₁ hle)),
              zero_add, show (h : ℤ) - 1 = ((h - 1 : ℕ) : ℤ) by omega] at h₂
            simp only [dyckHeight_cons_D] at hd; simp only [upStepFinalHeights_cons_D] at hu
            exact congrArg (D :: ·) (ih h₁ h₂ (by omega) hu)

/-- Inverse of `catalanWordEquivDyck`, reading off the `U`-step final heights of a Dyck word of
semilength `n`. -/
def dyckToCatalanWord {n : ℕ} (p : {p : DyckWord // p.semilength = n}) : CatalanWord n where
  letter i := (upStepFinalHeights p.1.toList 0)[i.1]'(by
    rw [length_upStepFinalHeights]; have : p.1.toList.count U = n := p.2; omega)
  one_le i := by exact one_le_mem_upStepFinalHeights p.1.toList 0 _ (List.getElem_mem _)
  first_eq_one _ := by
    exact first_upStepFinalHeights_eq_one_of_negDownCount
      ((isDyckList_iff_negDownCount_eq_zero _).mp (isDyckList_toList p.1)).2
      (by rw [length_upStepFinalHeights]; have : p.1.toList.count U = n := p.2; omega)
  step_le i hi := by
    exact step_le_upStepFinalHeights p.1.toList 0 i
      (by rw [length_upStepFinalHeights]; have : p.1.toList.count U = n := p.2; omega)

/-- Bijection `ι : CatalanWord n ≃ {p : DyckWord // p.semilength = n}` sending each `w` to the
unique Dyck word of semilength `n` whose `i`-th `U` step from the left ends at height `w i`. -/
def catalanWordEquivDyck (n : ℕ) : CatalanWord n ≃ {p : DyckWord // p.semilength = n} where
  toFun w := ⟨⟨catalanWordToSteps w,
    by rw [count_U_catalanWordToSteps, count_D_catalanWordToSteps],
    count_D_take_le_count_U_catalanWordToSteps w⟩, count_U_catalanWordToSteps w⟩
  invFun := dyckToCatalanWord
  left_inv w := by
    ext i; change (upStepFinalHeights (catalanWordToSteps w) 0)[i.1]'_ = w i
    simp [upStepFinalHeights_catalanWordToSteps]
  right_inv p := by
    apply Subtype.ext; apply DyckWord.ext
    have h₁ := ((isDyckList_iff_negDownCount_eq_zero _).mp
      (isDyckList_catalanWordToSteps (dyckToCatalanWord p))).2
    have h₂ := ((isDyckList_iff_negDownCount_eq_zero _).mp (isDyckList_toList p.1)).2
    have hd₁ := ((isDyckList_def _).mp (isDyckList_catalanWordToSteps (dyckToCatalanWord p))).1
    have hd₂ := ((isDyckList_def _).mp (isDyckList_toList p.1)).1
    refine eq_of_upStepFinalHeights_eq h₁ h₂ (hd₁.trans hd₂.symm) ?_
    rw [upStepFinalHeights_catalanWordToSteps]; have hsem : p.1.toList.count U = n := p.2
    exact List.ext_getElem (by rw [List.length_ofFn, length_upStepFinalHeights, hsem])
      fun i _ _ ↦ by simp [dyckToCatalanWord]

@[simp, grind =] theorem toList_catalanWordEquivDyck (n : ℕ) (w : CatalanWord n) :
    (catalanWordEquivDyck n w).1.toList = catalanWordToSteps w := rfl

/-- Under `catalanWordEquivDyck n w`, the `U`-step final heights recover `List.ofFn w`. -/
theorem upStepFinalHeights_catalanWordEquivDyck (n : ℕ) (w : CatalanWord n) :
    upStepFinalHeights (catalanWordEquivDyck n w).1.toList 0 = List.ofFn w :=
  upStepFinalHeights_catalanWordToSteps w

@[simp, grind =] theorem ofFn_catalanWordEquivDyck_symm (n : ℕ)
    (p : {p : DyckWord // p.semilength = n}) :
    List.ofFn ((catalanWordEquivDyck n).symm p) = upStepFinalHeights p.1.toList 0 := by
  have h := upStepFinalHeights_catalanWordEquivDyck n ((catalanWordEquivDyck n).symm p)
  rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- The number of Catalan words of length `n` equals the `n`-th Catalan number `catalan n`. -/
theorem card_catalanWord (n : ℕ) : Fintype.card (CatalanWord n) = catalan n := by
  rw [Fintype.card_congr (catalanWordEquivDyck n), DyckWord.card_dyckWord_semilength_eq_catalan]

/-- There are `14` Catalan words of length `4` (`|C_4| = C_4 = 14`). -/
theorem card_catalanWord_four : Fintype.card (CatalanWord 4) = 14 := by
  rw [card_catalanWord, catalan_eq_centralBinom_div]; decide

/-- The benchmark Catalan word `123321` of length `6`. -/
def exampleCatalanWordSix : CatalanWord 6 :=
  ⟨![1, 2, 3, 3, 2, 1], fun i ↦ by fin_cases i <;> decide, fun _ ↦ rfl,
    fun i _ ↦ by match i with | 0 | 1 | 2 | 3 | 4 => simp⟩

/-- Under `catalanWordEquivDyck 6`, `π = 123321` maps to `u^3 d u d^2 u d^2 u d`. -/
theorem toList_catalanWordEquivDyck_exampleSix :
    (catalanWordEquivDyck 6 exampleCatalanWordSix).1.toList =
      [U, U, U, D, U, D, D, U, D, D, U, D] := by decide

/-! ### Contiguous Factor Occurrences and Marked Dyck Paths `D_n(τ)` -/

/-- Number of contiguous occurrences of the factor `τ` inside the list `l`. -/
def factorCount {α : Type*} [DecidableEq α] (τ l : List α) : ℕ :=
  #{i : Fin (l.length + 1) | τ <+: l.drop i.1}

/-- Definitional characterization of `factorCount`. -/
theorem factorCount_def {α : Type*} [DecidableEq α] (τ l : List α) :
    factorCount τ l = #{i : Fin (l.length + 1) | τ <+: l.drop i.1} := rfl

/-- Equivalence between starting indices `i : Fin (l.length + 1)` with `τ <+: l.drop i` and
three-part decompositions `(left, right)` satisfying `left ++ τ ++ right = l`. -/
def factorSplitEquiv {α : Type*} (τ l : List α) :
    {i : Fin (l.length + 1) // τ <+: l.drop i.1} ≃
      {p : List α × List α // p.1 ++ τ ++ p.2 = l} where
  toFun i := ⟨(l.take i.1.1, l.drop (i.1.1 + τ.length)), by
    rcases i.2 with ⟨r, hr⟩
    rw [List.append_assoc, ← List.drop_drop, ← hr, List.drop_left, hr, List.take_append_drop]⟩
  invFun p := ⟨⟨p.1.1.length, by
      have := congrArg List.length p.2; simp only [List.length_append] at this; omega⟩, by
    rcases p with ⟨⟨a, b⟩, hp⟩; refine ⟨b, ?_⟩; dsimp only
    rw [← hp, List.append_assoc, List.drop_left]⟩
  left_inv i := Subtype.ext (Fin.ext (by simp [Nat.le_of_lt_succ i.1.isLt]))
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hp⟩
    exact Subtype.ext (Prod.ext (by dsimp only; rw [← hp, List.append_assoc, List.take_left])
      (by dsimp only; rw [← hp, ← List.length_append, List.drop_left]))

/-- A marked Dyck path in `D_n(τ)`: a Dyck path of semilength `n` decomposed at a distinguished
contiguous occurrence of `τ` as `left ++ τ ++ right`. -/
@[ext] structure MarkedDyckPath (n : ℕ) (τ : List DyckStep) where
  /-- Prefix of steps preceding the marked occurrence of `τ`. -/
  left : List DyckStep
  /-- Suffix of steps following the marked occurrence of `τ`. -/
  right : List DyckStep
  /-- The full path `left ++ τ ++ right` is a Dyck list. -/
  isDyck : IsDyckList (left ++ τ ++ right)
  /-- The full path `left ++ τ ++ right` has length `2 * n`. -/
  length_eq : (left ++ τ ++ right).length = 2 * n
  deriving DecidableEq

/-- Underlying Dyck word of semilength `n` obtained by forgetting the mark in
`x : MarkedDyckPath n τ`. -/
def MarkedDyckPath.toDyckWord {n : ℕ} {τ : List DyckStep} (x : MarkedDyckPath n τ) :
    {p : DyckWord // p.semilength = n} :=
  ⟨⟨x.left ++ τ ++ x.right,
    by have h := ((isDyckList_def _).mp x.isDyck).1; rw [dyckHeight_def] at h; omega,
    fun i ↦ by have h := ((isDyckList_def _).mp x.isDyck).2 i; rw [dyckHeight_def] at h; omega⟩,
    by
      change (x.left ++ τ ++ x.right).count U = n
      have hdy := ((isDyckList_def _).mp x.isDyck).1
      have htot := count_U_add_count_D (x.left ++ τ ++ x.right)
      rw [dyckHeight_def] at hdy; rw [x.length_eq] at htot; omega⟩

@[simp, grind =] theorem MarkedDyckPath.toList_toDyckWord {n : ℕ} {τ : List DyckStep}
    (x : MarkedDyckPath n τ) : (x.toDyckWord.1 : DyckWord).toList = x.left ++ τ ++ x.right := rfl

/-- Prefix `x.left` of any `x : MarkedDyckPath n τ` has nonnegative signed height. -/
theorem MarkedDyckPath.dyckHeight_left_nonneg {n : ℕ} {τ : List DyckStep}
    (x : MarkedDyckPath n τ) : 0 ≤ dyckHeight x.left := by
  have h := ((isDyckList_def _).mp x.isDyck).2 x.left.length
  rwa [List.append_assoc, List.take_left] at h

private theorem markedDyckPathSigma_ext {n : ℕ} {τ : List DyckStep}
    {s₁ s₂ : Σ p : {p : DyckWord // p.semilength = n},
      {i : Fin (p.1.toList.length + 1) // τ <+: p.1.toList.drop i.1}}
    (hp : s₁.1 = s₂.1) (hi : s₁.2.1.1 = s₂.2.1.1) : s₁ = s₂ := by
  rcases s₁ with ⟨p₁, ⟨_, _⟩⟩; rcases s₂ with ⟨p₂, ⟨_, _⟩⟩
  dsimp only at hp hi; subst hp; exact congrArg (Sigma.mk p₁) (Subtype.ext (Fin.ext hi))

/-- Equivalence fibered over `{p : DyckWord // p.semilength = n}` between `MarkedDyckPath n τ`
and factor occurrence indices in `p.1.toList`. -/
def markedDyckPathEquivSigma (n : ℕ) (τ : List DyckStep) :
    MarkedDyckPath n τ ≃
      Σ p : {p : DyckWord // p.semilength = n},
        {i : Fin (p.1.toList.length + 1) // τ <+: p.1.toList.drop i.1} where
  toFun x :=
    ⟨x.toDyckWord, (factorSplitEquiv τ x.toDyckWord.1.toList).symm ⟨(x.left, x.right), rfl⟩⟩
  invFun s :=
    let q := factorSplitEquiv τ s.1.1.toList s.2
    ⟨q.1.1, q.1.2, by rw [q.2]; exact isDyckList_toList s.1.1,
      by rw [q.2, ← s.1.1.two_mul_semilength_eq_length, s.1.2]⟩
  left_inv x := by
    have hq := Equiv.apply_symm_apply (factorSplitEquiv τ (x.left ++ τ ++ x.right))
      ⟨(x.left, x.right), rfl⟩
    ext1 <;> [exact congrArg (fun u ↦ u.1.1) hq; exact congrArg (fun u ↦ u.1.2) hq]
  right_inv s := by
    rcases s with ⟨p, i⟩
    exact markedDyckPathSigma_ext (Subtype.ext (DyckWord.ext (factorSplitEquiv τ p.1.toList i).2))
      (by change (p.1.toList.take i.1.1).length = i.1.1; simp [Nat.le_of_lt_succ i.1.isLt])

/-- Left-prefix formula for `(markedDyckPathEquivSigma n τ).symm`. -/
@[simp, grind =] theorem markedDyckPathEquivSigma_symm_apply_left (n : ℕ) (τ : List DyckStep)
    (s : Σ p : {p : DyckWord // p.semilength = n},
      {i : Fin (p.1.toList.length + 1) // τ <+: p.1.toList.drop i.1}) :
    ((markedDyckPathEquivSigma n τ).symm s).left = s.1.1.toList.take s.2.1.1 := rfl

/-- Computable `Fintype` instance on `MarkedDyckPath n τ`. -/
instance instFintypeMarkedDyckPath (n : ℕ) (τ : List DyckStep) : Fintype (MarkedDyckPath n τ) :=
  Fintype.ofEquiv _ (markedDyckPathEquivSigma n τ).symm

/-- The cardinality of `MarkedDyckPath n τ` equals the sum of `factorCount τ p.toList` over all
Dyck words `p` of semilength `n`. -/
theorem card_markedDyckPath_eq_sum (n : ℕ) (τ : List DyckStep) :
    Fintype.card (MarkedDyckPath n τ) =
      ∑ p : {p : DyckWord // p.semilength = n}, factorCount τ p.1.toList := by
  rw [Fintype.card_congr (markedDyckPathEquivSigma n τ), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun p _ ↦ (Fintype.card_subtype _).trans rfl

@[simp, grind =] theorem factorCount_nil_right {α : Type*} [DecidableEq α] (τ : List α) :
    factorCount τ [] = if τ = [] then 1 else 0 := by
  rw [factorCount_def, Finset.card_filter]
  change (∑ i : Fin 1, if τ <+: ([] : List α).drop i.1 then 1 else 0) = _
  rw [Fin.sum_univ_one]; simp

theorem factorCount_cons {α : Type*} [DecidableEq α] (τ : List α) (s : α) (l : List α) :
    factorCount τ (s :: l) = (if τ <+: s :: l then 1 else 0) + factorCount τ l := by
  rw [factorCount_def, factorCount_def, Finset.card_filter, Finset.card_filter]
  simp only [List.length_cons]; rw [Fin.sum_univ_succ]; simp [Fin.val_succ]

@[simp, grind =] theorem factorCount_singleton {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    factorCount [a] l = l.count a := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [factorCount_cons, ih]
    simp only [List.cons_prefix_cons, List.nil_prefix, and_true, List.count_cons, beq_iff_eq]
    by_cases h : a = b <;> [ (subst h; simp [Nat.add_comm]); simp [h, Ne.symm h] ]

/-- The number of Dyck paths of semilength `m` with a single marked `U` step equals
`m * catalan m`. -/
theorem card_markedDyckPath_U (m : ℕ) :
    Fintype.card (MarkedDyckPath m [U]) = m * catalan m := by
  rw [card_markedDyckPath_eq_sum]
  have hterm : ∀ p : {p : DyckWord // p.semilength = m}, factorCount [U] p.1.toList = m :=
    fun p ↦ (factorCount_singleton U p.1.toList).trans p.2
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    DyckWord.card_dyckWord_semilength_eq_catalan, Nat.mul_comm]

/-! ### Dyck Units and Shattuck's Unit-Counting Bijection -/

/-- The marked `U` step in `x : MarkedDyckPath m [U]` has final height `1` iff
`dyckHeight x.left = 0`. -/
theorem MarkedDyckPath.finalHeight_marked_U_eq_one_iff {m : ℕ} (x : MarkedDyckPath m [U]) :
    dyckHeight (x.left ++ [U]) = 1 ↔ dyckHeight x.left = 0 := by
  rw [dyckHeight_append, dyckHeight_cons_U, dyckHeight_nil]; omega

/-- Bijection (`α π' β ↦ u α d π' β`) between marked `U` steps of final height `1` in
`DyckWord` of semilength `m` and Dyck words of semilength `m + 1` with `outsidePart ≠ 0`. -/
def markedHeightOneUpEquivMultiUnit (m : ℕ) :
    {x : MarkedDyckPath m [U] // dyckHeight x.left = 0} ≃
      {q : DyckWord // q.semilength = m + 1 ∧ q.outsidePart ≠ 0} where
  toFun x :=
    let p : DyckWord := x.1.toDyckWord.1
    have hp_eq : p.toList = x.1.left ++ (U :: x.1.right) := by simp [p]
    have hbal : (p.toList.take x.1.left.length).count U =
        (p.toList.take x.1.left.length).count D := by
      rw [hp_eq, List.take_left]; have h0 := x.2; rw [dyckHeight_def] at h0; omega
    let α : DyckWord := p.take x.1.left.length hbal
    let r : DyckWord := p.drop x.1.left.length hbal
    have hadd : α + r = p := DyckWord.ext (List.take_append_drop _ _)
    have hr_ne : r ≠ 0 := by
      rw [← DyckWord.toList_ne_nil]; change p.toList.drop x.1.left.length ≠ []
      rw [hp_eq, List.drop_left]; simp
    ⟨α.nest + r, by
        have hs : α.semilength + r.semilength = m := by
          rw [← DyckWord.semilength_add, hadd]; exact x.1.toDyckWord.2
        rw [DyckWord.semilength_add, DyckWord.semilength_nest]; omega, by
        rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]
        exact hr_ne⟩
  invFun q :=
    let α := q.1.insidePart; let r := q.1.outsidePart
    have hq_ne : q.1 ≠ 0 := fun h0 ↦ by
      have := q.2.1; rw [h0, DyckWord.semilength_zero] at this; omega
    have hr_nil : r.toList ≠ [] := DyckWord.toList_ne_nil.mpr q.2.2
    have hr_cons : U :: r.toList.tail = r.toList := by
      rw [← DyckWord.head_eq_U r hr_nil]; exact List.cons_head_tail hr_nil
    have hconcat : α.toList ++ [U] ++ r.toList.tail = (α + r).toList := by
      rw [List.append_assoc, List.singleton_append, hr_cons]; rfl
    have hsemi : (α + r).semilength = m := by
      have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hq_ne
      rw [q.2.1] at hsum; rw [DyckWord.semilength_add]; dsimp only [α, r]; omega
    ⟨⟨α.toList, r.toList.tail, by rw [hconcat]; exact isDyckList_toList (α + r),
      by rw [hconcat, ← DyckWord.two_mul_semilength_eq_length, hsemi]⟩,
      ((isDyckList_def _).mp (isDyckList_toList α)).1⟩
  left_inv x := by
    apply Subtype.ext; ext1
    · dsimp only; rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest]
      change (x.1.left ++ [U] ++ x.1.right).take x.1.left.length = x.1.left
      rw [List.append_assoc, List.take_left]
    · dsimp only
      rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]
      change ((x.1.left ++ [U] ++ x.1.right).drop x.1.left.length).tail = x.1.right
      rw [List.append_assoc, List.drop_left]; rfl
  right_inv q := by
    apply Subtype.ext; have hr_nil : q.1.outsidePart.toList ≠ [] := DyckWord.toList_ne_nil.mpr q.2.2
    have hr_cons : [U] ++ q.1.outsidePart.toList.tail = q.1.outsidePart.toList := by
      change U :: q.1.outsidePart.toList.tail = q.1.outsidePart.toList
      rw [← DyckWord.head_eq_U q.1.outsidePart hr_nil]; exact List.cons_head_tail hr_nil
    have hq_ne : q.1 ≠ 0 := fun h0 ↦ by
      have := q.2.1; rw [h0, DyckWord.semilength_zero] at this; omega
    apply DyckWord.ext
    change [U] ++ (q.1.insidePart.toList ++ [U] ++ q.1.outsidePart.toList.tail).take
      q.1.insidePart.toList.length ++ [D] ++ (q.1.insidePart.toList ++ [U] ++
      q.1.outsidePart.toList.tail).drop q.1.insidePart.toList.length = q.1.toList
    rw [List.append_assoc q.1.insidePart.toList, List.take_left, List.drop_left, hr_cons]
    exact congrArg DyckWord.toList (DyckWord.nest_insidePart_add_outsidePart hq_ne)

private def singleUnitEquiv (m : ℕ) :
    {q : DyckWord // q.semilength = m + 1 ∧ q.outsidePart = 0} ≃
      {α : DyckWord // α.semilength = m} where
  toFun q := ⟨q.1.insidePart, by
    have hq_ne : q.1 ≠ 0 := fun h0 ↦ by
      have := q.2.1; rw [h0, DyckWord.semilength_zero] at this; omega
    have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hq_ne
    rw [q.2.2, DyckWord.semilength_zero, q.2.1] at hsum; omega⟩
  invFun α := ⟨α.1.nest, by rw [DyckWord.semilength_nest, α.2], DyckWord.outsidePart_nest⟩
  left_inv q := by
    apply Subtype.ext; dsimp only
    have hq_ne : q.1 ≠ 0 := fun h0 ↦ by
      have := q.2.1; rw [h0, DyckWord.semilength_zero] at this; omega
    have := DyckWord.nest_insidePart_add_outsidePart hq_ne; rwa [q.2.2, add_zero] at this
  right_inv _ := Subtype.ext DyckWord.insidePart_nest

/-- Total number of `U` steps of final height `1` (equivalently, total number of units) across all
Dyck words of semilength `m` equals `catalan (m + 1) - catalan m`. -/
theorem card_markedDyckPath_U_height_one (m : ℕ) :
    Fintype.card {x : MarkedDyckPath m [U] // dyckHeight x.left = 0} =
      catalan (m + 1) - catalan m := by
  let S := {q : DyckWord // q.semilength = m + 1}
  let eMulti : {q : DyckWord // q.semilength = m + 1 ∧ q.outsidePart ≠ 0} ≃
      {q : S // q.1.outsidePart ≠ 0} :=
    ⟨fun q ↦ ⟨⟨q.1, q.2.1⟩, q.2.2⟩, fun q ↦ ⟨q.1.1, q.1.2, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eSingle : {q : DyckWord // q.semilength = m + 1 ∧ q.outsidePart = 0} ≃
      {q : S // q.1.outsidePart = 0} :=
    ⟨fun q ↦ ⟨⟨q.1, q.2.1⟩, q.2.2⟩, fun q ↦ ⟨q.1.1, q.1.2, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr ((markedHeightOneUpEquivMultiUnit m).trans eMulti)]
  have hpart := Fintype.card_subtype_compl (fun q : S ↦ q.1.outsidePart = 0)
  have hSingle : Fintype.card {q : S // q.1.outsidePart = 0} = catalan m := by
    rw [Fintype.card_congr (eSingle.symm.trans (singleUnitEquiv m)),
      DyckWord.card_dyckWord_semilength_eq_catalan]
  have hTotal : Fintype.card S = catalan (m + 1) :=
    DyckWord.card_dyckWord_semilength_eq_catalan (m + 1)
  change Fintype.card {q : S // ¬ q.1.outsidePart = 0} = catalan (m + 1) - catalan m; omega

/-- Marked Dyck paths `E_m` of semilength `m` with a distinguished `U` step of final height at
least `2` (`1 ≤ dyckHeight x.left`). -/
abbrev MarkedUpHeightGeTwo (m : ℕ) : Type :=
  {x : MarkedDyckPath m [U] // 1 ≤ dyckHeight x.left}

/-- Combinatorial inequality `catalan (m + 1) - catalan m ≤ m * catalan m`, since height-one `U`
steps form a subset of all `m * catalan m` marked `U` steps in `D_m`. -/
theorem catalan_succ_sub_le_mul_catalan (m : ℕ) :
    catalan (m + 1) - catalan m ≤ m * catalan m := by
  have h1 := card_markedDyckPath_U_height_one m
  have h2 := card_markedDyckPath_U m
  have hle : Fintype.card {x : MarkedDyckPath m [U] // dyckHeight x.left = 0} ≤
      Fintype.card (MarkedDyckPath m [U]) := Fintype.card_subtype_le _
  omega

/-- Cardinality of `MarkedUpHeightGeTwo m` (`|E_m| = m C_m - (C_{m+1} - C_m)`). -/
theorem card_markedUpHeightGeTwo (m : ℕ) :
    Fintype.card (MarkedUpHeightGeTwo m) =
      m * catalan m - (catalan (m + 1) - catalan m) := by
  have heq : Fintype.card (MarkedUpHeightGeTwo m) =
      Fintype.card {x : MarkedDyckPath m [U] // ¬ dyckHeight x.left = 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by have := x.dyckHeight_left_nonneg; omega)
  have hpart := Fintype.card_subtype_compl (fun x : MarkedDyckPath m [U] ↦ dyckHeight x.left = 0)
  rw [heq]; have := card_markedDyckPath_U_height_one m; have := card_markedDyckPath_U m; omega

end Papers.arxiv_2512_07008
