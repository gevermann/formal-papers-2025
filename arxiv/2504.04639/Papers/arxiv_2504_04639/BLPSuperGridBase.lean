module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.AIPWarmup
public import Papers.arxiv_2504_04639.SuperGridCoords
public import Papers.arxiv_2504_04639.SourcesHardnessSuperGrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3.1: BLP Super-Grid Interpretation and `TFNP`-Hardness (`th:BLP_main` (1))

This module formalizes Section 6.3.1 of Larrauri (`arXiv:2504.04639`, `main.tex:1700-2014`):

- `blpSuperInterp`: 5-ary super-grid interpretation `I` over `M_BLP` whose global structure
  `S_I` is finitely equivalent to `Γ^+` (`blpSuperInterp_finitelyEquivalent`, **Claim 1**).
- `blpSuperDesc`: finite description `D = {D_p, D_<, U^I}` of arities `≤ 5`
  (`blpSuperInterp_isDescStable`, **Claim 2**).
- `blpSuperBlockSpec`, `blpSuperPatternInst`, `blpSuperPattern`: 6-ary polynomial-time pattern
  over `K_5^6` with `4 * N + 7` halving steps and binary super-grid climb.
- `tfnpHard_sPCSP_blp` (**Theorem `th:BLP_main` (1)**, `main.tex:483-484, 1983-2014`):
  `TFNP`-hardness of `sPCSP_BLP(K_5^6, B)` over finite templates solved by `BLP`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section BLPSuperGrid

/-- Sum identity for `BLPElem 2`. -/
theorem blp_sum_2 (x : BLPElem 2) : x.val 0 + x.val 1 = 1 :=
  (Fin.sum_univ_two (f := fun i : Fin 2 => x.val ⟨i.val, i.isLt⟩)).symm.trans x.sum_eq

/-- Sum identity for `BLPElem 3`. -/
theorem blp_sum_3 (x : BLPElem 3) : x.val 0 + x.val 1 + x.val 2 = 1 :=
  (Fin.sum_univ_three (f := fun i : Fin 3 => x.val ⟨i.val, i.isLt⟩)).symm.trans x.sum_eq

/-- Sum identity for `BLPElem 4`. -/
theorem blp_sum_4 (x : BLPElem 4) : x.val 0 + x.val 1 + x.val 2 + x.val 3 = 1 :=
  (Fin.sum_univ_four (f := fun i : Fin 4 => x.val ⟨i.val, i.isLt⟩)).symm.trans x.sum_eq

/-- Sum identity for `BLPElem 5`. -/
theorem blp_sum_5 (x : BLPElem 5) : x.val 0 + x.val 1 + x.val 2 + x.val 3 + x.val 4 = 1 :=
  (Fin.sum_univ_five (f := fun i : Fin 5 => x.val ⟨i.val, i.isLt⟩)).symm.trans x.sum_eq

/-- Sum identity for `BLPElem 6`. -/
theorem blp_sum_6 (x : BLPElem 6) :
    x.val 0 + x.val 1 + x.val 2 + x.val 3 + x.val 4 + x.val 5 = 1 :=
  (Fin.sum_univ_six (f := fun i : Fin 6 => x.val ⟨i.val, i.isLt⟩)).symm.trans x.sum_eq

/-- Coordinate formula for `blpMinion.minor`. -/
theorem blpMinion_minor_val {n m : ℕ+} (f : BLPElem n) (π : Fin n → Fin m) (i : Fin m) :
    (blpMinion.minor f π).val i = ∑ j ∈ Finset.univ.filter (fun j : Fin n => π j = i), f.val j :=
  BLPElem.minor_val f π i

/-- Construct `(a, 1 - a) ∈ M_BLP(2)`. -/
@[expose] def blpElem2 (a : ℚ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : BLPElem 2 where
  val := ![a, 1 - a]
  nonneg i := by fin_cases i <;> [exact h0; (change 0 ≤ 1 - a; linarith)]
  sum_eq := by change ∑ i : Fin 2, ![a, 1 - a] i = 1; rw [Fin.sum_univ_two]; dsimp; ring

@[simp] theorem blpElem2_val_zero (a : ℚ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (blpElem2 a h0 h1).val 0 = a := rfl
@[simp] theorem blpElem2_val_one (a : ℚ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (blpElem2 a h0 h1).val 1 = 1 - a := rfl

/-- Construct `(a, b, 1 - a - b) ∈ M_BLP(3)`. -/
@[expose] def blpElem3 (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    BLPElem 3 where
  val := ![a, b, 1 - a - b]
  nonneg i := by fin_cases i <;> [exact ha; exact hb; (change 0 ≤ 1 - a - b; linarith)]
  sum_eq := by change ∑ i : Fin 3, ![a, b, 1 - a - b] i = 1; rw [Fin.sum_univ_three]; dsimp; ring

@[simp] theorem blpElem3_val_zero (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    (blpElem3 a b ha hb hab).val 0 = a := rfl
@[simp] theorem blpElem3_val_one (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    (blpElem3 a b ha hb hab).val 1 = b := rfl
@[simp] theorem blpElem3_val_two (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    (blpElem3 a b ha hb hab).val 2 = 1 - a - b := rfl

/-- Construct `(a, b, c, d, 1 - a - b - c - d) ∈ M_BLP(5)`. -/
@[expose] def blpElem5 (a b c d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d ≤ 1) : BLPElem 5 where
  val := ![a, b, c, d, 1 - a - b - c - d]
  nonneg i := by
    fin_cases i <;> [exact ha; exact hb; exact hc; exact hd;
      (change 0 ≤ 1 - a - b - c - d; linarith)]
  sum_eq := by
    change ∑ i : Fin 5, ![a, b, c, d, 1 - a - b - c - d] i = 1
    rw [Fin.sum_univ_five]; dsimp; ring

@[simp] theorem blpElem5_val_zero (a b c d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d ≤ 1) : (blpElem5 a b c d ha hb hc hd hsum).val 0 = a := rfl
@[simp] theorem blpElem5_val_one (a b c d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d ≤ 1) : (blpElem5 a b c d ha hb hc hd hsum).val 1 = b := rfl
@[simp] theorem blpElem5_val_two (a b c d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d ≤ 1) : (blpElem5 a b c d ha hb hc hd hsum).val 2 = c := rfl
@[simp] theorem blpElem5_val_three (a b c d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d ≤ 1) : (blpElem5 a b c d ha hb hc hd hsum).val 3 = d := rfl
@[simp] theorem blpElem5_val_four (a b c d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hsum : a + b + c + d ≤ 1) :
    (blpElem5 a b c d ha hb hc hd hsum).val 4 = 1 - a - b - c - d := rfl

/-- Construct `(a, b, c, d, e, 1 - a - b - c - d - e) ∈ M_BLP(6)`. -/
@[expose] def blpElem6 (a b c d e : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d)
    (he : 0 ≤ e) (hsum : a + b + c + d + e ≤ 1) : BLPElem 6 where
  val := ![a, b, c, d, e, 1 - a - b - c - d - e]
  nonneg i := by
    fin_cases i <;> [exact ha; exact hb; exact hc; exact hd; exact he;
      (change 0 ≤ 1 - a - b - c - d - e; linarith)]
  sum_eq := by
    change ∑ i : Fin 6, ![a, b, c, d, e, 1 - a - b - c - d - e] i = 1
    rw [Fin.sum_univ_six]; dsimp; ring

@[simp] theorem blpElem6_val_zero (a b c d e : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hsum : a + b + c + d + e ≤ 1) :
    (blpElem6 a b c d e ha hb hc hd he hsum).val 0 = a := rfl
@[simp] theorem blpElem6_val_one (a b c d e : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hsum : a + b + c + d + e ≤ 1) :
    (blpElem6 a b c d e ha hb hc hd he hsum).val 1 = b := rfl
@[simp] theorem blpElem6_val_two (a b c d e : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hsum : a + b + c + d + e ≤ 1) :
    (blpElem6 a b c d e ha hb hc hd he hsum).val 2 = c := rfl
@[simp] theorem blpElem6_val_three (a b c d e : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hsum : a + b + c + d + e ≤ 1) :
    (blpElem6 a b c d e ha hb hc hd he hsum).val 3 = d := rfl
@[simp] theorem blpElem6_val_four (a b c d e : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hsum : a + b + c + d + e ≤ 1) :
    (blpElem6 a b c d e ha hb hc hd he hsum).val 4 = e := rfl
@[simp] theorem blpElem6_val_five (a b c d e : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hsum : a + b + c + d + e ≤ 1) :
    (blpElem6 a b c d e ha hb hc hd he hsum).val 5 = 1 - a - b - c - d - e := rfl

/-- Canonical element `(1, 0) ∈ M_BLP(2)`. -/
@[expose] def blpOne2 : BLPElem 2 := blpElem2 1 (by norm_num) le_rfl

@[simp] theorem blpOne2_val_zero : blpOne2.val 0 = 1 := rfl
@[simp] theorem blpOne2_val_one : blpOne2.val 1 = 0 := by simp [blpOne2]

/-- Extensionality for `BLPElem 2` via coordinate `0`. -/
theorem blpElem2_eq_of_val0 {x y : BLPElem 2} (h : x.val 0 = y.val 0) : x = y := by
  apply BLPElem.ext; funext k
  have hsx := blp_sum_2 x; have hsy := blp_sum_2 y
  fin_cases k <;> [exact h; (change x.val 1 = y.val 1; linarith)]

/-- Extensionality for `BLPElem 3` via coordinates `0, 1`. -/
theorem blpElem3_eq_of_coords {x y : BLPElem 3}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) : x = y := by
  apply BLPElem.ext; funext k
  have hsx := blp_sum_3 x; have hsy := blp_sum_3 y
  fin_cases k <;> [exact h0; exact h1; (change x.val 2 = y.val 2; linarith)]

/-- Extensionality for `BLPElem 5` via coordinates `0, 1, 2, 3`. -/
theorem blpElem5_eq_of_coords {x y : BLPElem 5}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1)
    (h2 : x.val 2 = y.val 2) (h3 : x.val 3 = y.val 3) : x = y := by
  apply BLPElem.ext; funext k
  have hsx := blp_sum_5 x; have hsy := blp_sum_5 y
  fin_cases k <;> [exact h0; exact h1; exact h2; exact h3; (change x.val 4 = y.val 4; linarith)]

/-- Value of `blpMinion.minor f (projCoord2 i)` at coordinate `0`. -/
theorem blp_minor_projCoord2_val0 {n : ℕ+} (f : BLPElem n) (i : Fin n) :
    (blpMinion.minor f (projCoord2 i)).val 0 = f.val i := by
  rw [blpMinion_minor_val]
  have hf : Finset.univ.filter (fun j : Fin n => projCoord2 i j = 0) = {i} := by
    ext j; rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, projCoord2_eq_zero_iff]
  rw [hf, Finset.sum_singleton]

/-- Coordinate-pair projection `Fin n → Fin (3 : ℕ+)` sending `i ↦ 0`, `j ↦ 1`, others `↦ 2`. -/
@[expose] def blpProjPair3 {n : ℕ+} (i j : Fin n) : Fin n → Fin (3 : ℕ+) :=
  fun k => if k = i then 0 else if k = j then 1 else 2

theorem blpProjPair3_filter_zero {n : ℕ+} (i j : Fin n) :
    Finset.univ.filter (fun k : Fin n => blpProjPair3 i j k = 0) = {i} := by
  ext k; rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, blpProjPair3]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (h1 h).elim⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (h1 h).elim⟩

theorem blpProjPair3_filter_one {n : ℕ+} {i j : Fin n} (hij : i ≠ j) :
    Finset.univ.filter (fun k : Fin n => blpProjPair3 i j k = 1) = {j} := by
  ext k; rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, blpProjPair3]
  split_ifs with h1 h2
  · exact ⟨fun h => absurd h (by decide), fun h => (hij (h1.symm.trans h)).elim⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => (h2 h).elim⟩

/-- Coordinates `0, 1` of `blpMinion.minor f (blpProjPair3 i j)` when `i ≠ j`. -/
theorem blp_minor_projPair3 {n : ℕ+} (f : BLPElem n) {i j : Fin n} (hij : i ≠ j) :
    (blpMinion.minor f (blpProjPair3 i j)).val 0 = f.val i ∧
    (blpMinion.minor f (blpProjPair3 i j)).val 1 = f.val j :=
  ⟨by rw [blpMinion_minor_val, blpProjPair3_filter_zero, Finset.sum_singleton],
   by rw [blpMinion_minor_val, blpProjPair3_filter_one hij, Finset.sum_singleton]⟩

private def blpProjPos3 {n : ℕ+} (i : Fin n) : Fin n → Fin (3 : ℕ+) :=
  fun j => if j = i then 1 else 2

private theorem blp_minor_projPos3 {n : ℕ+} (f : BLPElem n) (i : Fin n) :
    (blpMinion.minor f (blpProjPos3 i)).val 0 = 0 ∧
    (blpMinion.minor f (blpProjPos3 i)).val 1 = f.val i := by
  have h0 : Finset.univ.filter (fun j : Fin n => blpProjPos3 i j = 0) = ∅ := by
    ext j; rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, blpProjPos3]
    split_ifs <;> decide
  have h1 : Finset.univ.filter (fun j : Fin n => blpProjPos3 i j = 1) = {i} := by
    ext j; rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, blpProjPos3]
    split_ifs with hj
    · exact ⟨fun _ => hj, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => (hj h).elim⟩
  exact ⟨by rw [blpMinion_minor_val, h0, Finset.sum_empty],
         by rw [blpMinion_minor_val, h1, Finset.sum_singleton]⟩

/-- Base projection `Fin 6 → Fin 5` merging the last two coordinates. -/
@[expose] def bsgMapBase : Fin (6 : ℕ+) → Fin (5 : ℕ+) := ![0, 1, 2, 3, 4, 4]
/-- Coordinate-0 increment projection `Fin 6 → Fin 5`. -/
@[expose] def bsgMapAdd0 : Fin (6 : ℕ+) → Fin (5 : ℕ+) := ![0, 1, 2, 3, 0, 4]
/-- Coordinate-1 increment projection `Fin 6 → Fin 5`. -/
@[expose] def bsgMapAdd1 : Fin (6 : ℕ+) → Fin (5 : ℕ+) := ![0, 1, 2, 3, 1, 4]
/-- Coordinate-2 increment projection `Fin 6 → Fin 5`. -/
@[expose] def bsgMapAdd2 : Fin (6 : ℕ+) → Fin (5 : ℕ+) := ![0, 1, 2, 3, 2, 4]

/-- Coordinate values of `g.minor bsgMapBase`. -/
theorem blpSuper_minor_base (g : BLPElem 6) :
    (blpMinion.minor g bsgMapBase).val 0 = g.val 0 ∧
    (blpMinion.minor g bsgMapBase).val 1 = g.val 1 ∧
    (blpMinion.minor g bsgMapBase).val 2 = g.val 2 ∧
    (blpMinion.minor g bsgMapBase).val 3 = g.val 3 := by
  have h0 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapBase j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapBase j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapBase j = 2) = {2} := by
    ext j; fin_cases j <;> decide
  have h3 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapBase j = 3) = {3} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [blpMinion_minor_val]
            rw [h0, Finset.sum_singleton],
         by rw [blpMinion_minor_val]
            rw [h1, Finset.sum_singleton],
         by rw [blpMinion_minor_val]
            rw [h2, Finset.sum_singleton],
         by rw [blpMinion_minor_val]
            rw [h3, Finset.sum_singleton]⟩

/-- Coordinate values of `g.minor bsgMapAdd0`. -/
theorem blpSuper_minor_add0 (g : BLPElem 6) :
    (blpMinion.minor g bsgMapAdd0).val 0 = g.val 0 + g.val 4 ∧
    (blpMinion.minor g bsgMapAdd0).val 1 = g.val 1 ∧
    (blpMinion.minor g bsgMapAdd0).val 2 = g.val 2 ∧
    (blpMinion.minor g bsgMapAdd0).val 3 = g.val 3 := by
  have h0 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd0 j = 0) = {0, 4} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd0 j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd0 j = 2) = {2} := by
    ext j; fin_cases j <;> decide
  have h3 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd0 j = 3) = {3} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [blpMinion_minor_val]
            rw [h0, Finset.sum_pair (by decide)],
         by rw [blpMinion_minor_val]
            rw [h1, Finset.sum_singleton],
         by rw [blpMinion_minor_val]
            rw [h2, Finset.sum_singleton],
         by rw [blpMinion_minor_val]
            rw [h3, Finset.sum_singleton]⟩

/-- Coordinate values of `g.minor bsgMapAdd1`. -/
theorem blpSuper_minor_add1 (g : BLPElem 6) :
    (blpMinion.minor g bsgMapAdd1).val 0 = g.val 0 ∧
    (blpMinion.minor g bsgMapAdd1).val 1 = g.val 1 + g.val 4 ∧
    (blpMinion.minor g bsgMapAdd1).val 2 = g.val 2 ∧
    (blpMinion.minor g bsgMapAdd1).val 3 = g.val 3 := by
  have h0 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd1 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd1 j = 1) = {1, 4} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd1 j = 2) = {2} := by
    ext j; fin_cases j <;> decide
  have h3 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd1 j = 3) = {3} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [blpMinion_minor_val]
            rw [h0, Finset.sum_singleton],
         by rw [blpMinion_minor_val]
            rw [h1, Finset.sum_pair (by decide)],
         by rw [blpMinion_minor_val]
            rw [h2, Finset.sum_singleton],
         by rw [blpMinion_minor_val]
            rw [h3, Finset.sum_singleton]⟩

/-- Coordinate values of `g.minor bsgMapAdd2`. -/
theorem blpSuper_minor_add2 (g : BLPElem 6) :
    (blpMinion.minor g bsgMapAdd2).val 0 = g.val 0 ∧
    (blpMinion.minor g bsgMapAdd2).val 1 = g.val 1 ∧
    (blpMinion.minor g bsgMapAdd2).val 2 = g.val 2 + g.val 4 ∧
    (blpMinion.minor g bsgMapAdd2).val 3 = g.val 3 := by
  have h0 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd2 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  have h1 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd2 j = 1) = {1} := by
    ext j; fin_cases j <;> decide
  have h2 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd2 j = 2) = {2, 4} := by
    ext j; fin_cases j <;> decide
  have h3 : Finset.univ.filter (fun j : Fin (6 : ℕ+) => bsgMapAdd2 j = 3) = {3} := by
    ext j; fin_cases j <;> decide
  exact ⟨by rw [blpMinion_minor_val]
            rw [h0, Finset.sum_singleton],
         by rw [blpMinion_minor_val]
            rw [h1, Finset.sum_singleton],
         by rw [blpMinion_minor_val]
            rw [h2, Finset.sum_pair (by decide)],
         by rw [blpMinion_minor_val]
            rw [h3, Finset.sum_singleton]⟩

/-- 5-ary super-grid interpretation `I` over `M_BLP` (`main.tex:1710-1735, 1873-1900`). -/
@[expose] def blpSuperInterp : Interpretation superGridSig blpMinion where
  dom := ⟨5, {f | ∃ (j m n o : ℕ+),
    f.val 0 = (m.val : ℚ) / 2 ^ j.val ∧ f.val 1 = (n.val : ℚ) / 2 ^ j.val ∧
    f.val 2 = (o.val : ℚ) / 2 ^ j.val ∧ f.val 3 = 1 / 2 ^ j.val}⟩
  rel
    | .O => ⟨5, {f | ∃ j : ℕ+,
        f.val 0 = 1 / 2 ^ j.val ∧ f.val 1 = 1 / 2 ^ j.val ∧
        f.val 2 = 1 / 2 ^ j.val ∧ f.val 3 = 1 / 2 ^ j.val}⟩
    | .E1 => ⟨6, {g | g.val 3 = g.val 4}⟩
    | .E2 => ⟨6, {g | g.val 3 = g.val 4}⟩
    | .E3 => ⟨6, {g | g.val 3 = g.val 4}⟩
    | .Ebb1 => ⟨6, {g | g.val 0 = g.val 4}⟩
    | .Ebb2 => ⟨6, {g | g.val 1 = g.val 4}⟩
    | .Ebb3 => ⟨6, {g | g.val 2 = g.val 4}⟩
  proj
    | .O, _ => id
    | .E1, i => if i.val = 0 then ![0, 1, 2, 3, 4, 4] else ![0, 1, 2, 3, 0, 4]
    | .E2, i => if i.val = 0 then ![0, 1, 2, 3, 4, 4] else ![0, 1, 2, 3, 1, 4]
    | .E3, i => if i.val = 0 then ![0, 1, 2, 3, 4, 4] else ![0, 1, 2, 3, 2, 4]
    | .Ebb1, i => if i.val = 0 then ![0, 1, 2, 3, 4, 4] else ![0, 1, 2, 3, 0, 4]
    | .Ebb2, i => if i.val = 0 then ![0, 1, 2, 3, 4, 4] else ![0, 1, 2, 3, 1, 4]
    | .Ebb3, i => if i.val = 0 then ![0, 1, 2, 3, 4, 4] else ![0, 1, 2, 3, 2, 4]

/-- Finite description `D = {D_p, D_<, U^I}` over `M_BLP` (`main.tex:1780-1790`). -/
@[expose] def blpSuperDesc : Description blpMinion where
  Idx := Fin 3
  prop
    | ⟨0, _⟩ => ⟨2, {f | ∃ i : ℕ, f.val 0 = 1 / (2 : ℚ) ^ i}⟩
    | ⟨1, _⟩ => ⟨3, {f | f.val 0 < f.val 1}⟩
    | ⟨2, _⟩ => blpSuperInterp.dom

/-- `blpSuperDesc` is finite. -/
theorem blpSuperDesc_isFinite : blpSuperDesc.IsFinite := inferInstanceAs (Finite (Fin 3))

private theorem descEquiv_blpSuper_facts {n : ℕ+} {f g : BLPElem n}
    (h : descEquiv blpSuperDesc f g) :
    (∀ i : Fin n, (∃ k : ℕ, f.val i = 1 / (2 : ℚ) ^ k) ↔ (∃ k : ℕ, g.val i = 1 / (2 : ℚ) ^ k)) ∧
    (∀ i : Fin n, 0 < f.val i ↔ 0 < g.val i) ∧
    (∀ i j : Fin n, i ≠ j → (f.val i < f.val j ↔ g.val i < g.val j)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have h0 := h ⟨0, by decide⟩ (projCoord2 i)
    change (∃ k : ℕ, (blpMinion.minor f (projCoord2 i)).val 0 = 1 / (2 : ℚ) ^ k) ↔
      (∃ k : ℕ, (blpMinion.minor g (projCoord2 i)).val 0 = 1 / (2 : ℚ) ^ k) at h0
    rwa [blp_minor_projCoord2_val0, blp_minor_projCoord2_val0] at h0
  · have h1 := h ⟨1, by decide⟩ (blpProjPos3 i)
    change (blpMinion.minor f (blpProjPos3 i)).val 0 < (blpMinion.minor f (blpProjPos3 i)).val 1 ↔
      (blpMinion.minor g (blpProjPos3 i)).val 0 < (blpMinion.minor g (blpProjPos3 i)).val 1 at h1
    rwa [(blp_minor_projPos3 f i).1, (blp_minor_projPos3 f i).2,
      (blp_minor_projPos3 g i).1, (blp_minor_projPos3 g i).2] at h1
  · have h1 := h ⟨1, by decide⟩ (blpProjPair3 i j)
    change (blpMinion.minor f (blpProjPair3 i j)).val 0 <
        (blpMinion.minor f (blpProjPair3 i j)).val 1 ↔
      (blpMinion.minor g (blpProjPair3 i j)).val 0 <
        (blpMinion.minor g (blpProjPair3 i j)).val 1 at h1
    rwa [(blp_minor_projPair3 f hij).1, (blp_minor_projPair3 f hij).2,
      (blp_minor_projPair3 g hij).1, (blp_minor_projPair3 g hij).2] at h1

/-- Integral ratio `m ∈ ℕ+` when `4` divides a power-of-2 coordinate. -/
theorem blpSuper_pnat_of_four_inv_pow {f : BLPElem 5} {i : ℕ}
    (h0 : f.val 0 = 1 / (2 : ℚ) ^ i) (h1 : f.val 1 = 1 / (2 : ℚ) ^ i)
    (h2 : f.val 2 = 1 / (2 : ℚ) ^ i) (h3 : f.val 3 = 1 / (2 : ℚ) ^ i) : 0 < i := by
  by_contra hi
  have hi0 : i = 0 := by omega
  subst hi0
  have hs := blp_sum_5 f
  have h4 := f.nonneg 4
  norm_num [h0, h1, h2, h3] at hs
  linarith

/-- **Claim 2 (`main.tex:1792`)**: `blpSuperInterp` is `blpSuperDesc`-stable. -/
theorem blpSuperInterp_isDescStable : blpSuperInterp.IsDescStable blpSuperDesc := by
  refine ⟨isDescStable_of_mem_desc blpSuperDesc ⟨2, by decide⟩, fun R f g hfg hf => ?_⟩
  have h := descEquiv_blpSuper_facts hfg
  have heqPair : ∀ {n : ℕ+} {x y : BLPElem n} (_ : descEquiv blpSuperDesc x y)
      (i j : Fin n) (_ : i ≠ j), x.val i = x.val j → y.val i = y.val j := by
    intro n x y hxy i j hij he
    have hf' := (descEquiv_blpSuper_facts hxy).2.2
    have hlt1' := (hf' i j hij).mpr; have hlt2' := (hf' j i hij.symm).mpr
    rcases lt_trichotomy (y.val i) (y.val j) with hlt | hEq | hgt
    · exact (lt_irrefl _ (he ▸ hlt1' hlt)).elim
    · exact hEq
    · exact (lt_irrefl _ (he ▸ hlt2' hgt)).elim
  cases R with
  | O =>
    obtain ⟨j, hj0, hj1, hj2, hj3⟩ := hf
    obtain ⟨k, hk⟩ := (h.1 0).mp ⟨j.val, hj0⟩
    have h01 := heqPair hfg 0 1 (by decide) (hj0.trans hj1.symm)
    have h02 := heqPair hfg 0 2 (by decide) (hj0.trans hj2.symm)
    have h03 := heqPair hfg 0 3 (by decide) (hj0.trans hj3.symm)
    have hkPos := blpSuper_pnat_of_four_inv_pow hk (h01.symm.trans hk)
      (h02.symm.trans hk) (h03.symm.trans hk)
    exact ⟨⟨k, hkPos⟩, hk, h01.symm.trans hk, h02.symm.trans hk, h03.symm.trans hk⟩
  | E1 | E2 | E3 => exact heqPair hfg 3 4 (by decide) hf
  | Ebb1 => exact heqPair hfg 0 4 (by decide) hf
  | Ebb2 => exact heqPair hfg 1 4 (by decide) hf
  | Ebb3 => exact heqPair hfg 2 4 (by decide) hf

private theorem blpSuper_div_pow_eq_iff {a b : ℕ} {j : ℕ}
    (h : (a : ℚ) / (2 : ℚ) ^ j = (b : ℚ) / (2 : ℚ) ^ j) : a = b := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
  have hq : (a : ℚ) = (b : ℚ) := (div_left_inj₀ (ne_of_gt hpos)).mp h
  exact Nat.cast_injective hq

private theorem blpSuper_pow2_eq_of_inv {j₁ j₂ : ℕ}
    (h : (1 : ℚ) / (2 : ℚ) ^ j₁ = 1 / (2 : ℚ) ^ j₂) : j₁ = j₂ := by
  have h1 : (0 : ℚ) < (2 : ℚ) ^ j₁ := by positivity
  have h2 : (0 : ℚ) < (2 : ℚ) ^ j₂ := by positivity
  have heq : ((2 ^ j₁ : ℕ) : ℚ) = ((2 ^ j₂ : ℕ) : ℚ) := by
    push_cast; field_simp at h; linarith
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.cast_injective heq)

/-- Projection homomorphism `S_I → Γ^+` from the BLP super-grid global structure. -/
noncomputable def blpSuperGlobalProj : RelHom (globalStruct blpSuperInterp) superGridStruct where
  toFun x :=
    let m := x.2.choose_spec.choose
    let n := x.2.choose_spec.choose_spec.choose
    let o := x.2.choose_spec.choose_spec.choose_spec.choose
    ⟨m, n, o⟩
  map_rel R t ht := by
    let jOf (x : (globalStruct blpSuperInterp).Dom) : ℕ+ := x.2.choose
    let mOf (x : (globalStruct blpSuperInterp).Dom) : ℕ+ := x.2.choose_spec.choose
    let nOf (x : (globalStruct blpSuperInterp).Dom) : ℕ+ := x.2.choose_spec.choose_spec.choose
    let oOf (x : (globalStruct blpSuperInterp).Dom) : ℕ+ :=
      x.2.choose_spec.choose_spec.choose_spec.choose
    have hsp : ∀ x : (globalStruct blpSuperInterp).Dom,
        x.val.val 0 = ((mOf x).val : ℚ) / (2 : ℚ) ^ (jOf x).val ∧
        x.val.val 1 = ((nOf x).val : ℚ) / (2 : ℚ) ^ (jOf x).val ∧
        x.val.val 2 = ((oOf x).val : ℚ) / (2 : ℚ) ^ (jOf x).val ∧
        x.val.val 3 = 1 / (2 : ℚ) ^ (jOf x).val :=
      fun x => x.2.choose_spec.choose_spec.choose_spec.choose_spec
    have hSameJ : ∀ (x y : (globalStruct blpSuperInterp).Dom),
        x.val.val 3 = y.val.val 3 → (jOf x).val = (jOf y).val := fun x y h3 =>
      blpSuper_pow2_eq_of_inv ((hsp x).2.2.2.symm.trans (h3.trans (hsp y).2.2.2))
    cases R with
    | O =>
      obtain ⟨g, ⟨j, hj0, hj1, hj2, hj3⟩, hgt⟩ := ht
      have h0 := hgt 0; erw [blpMinion.minor_id] at h0
      have s0 := hsp (t 0)
      have c3 : (1 : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val = 1 / (2 : ℚ) ^ j.val :=
        s0.2.2.2.symm.trans ((congrArg (fun x : BLPElem 5 => x.val 3) h0).trans hj3)
      have hjEq := blpSuper_pow2_eq_of_inv c3
      have c0 := s0.1.symm.trans ((congrArg (fun x : BLPElem 5 => x.val 0) h0).trans hj0)
      have c1 := s0.2.1.symm.trans ((congrArg (fun x : BLPElem 5 => x.val 1) h0).trans hj1)
      have c2 := s0.2.2.1.symm.trans ((congrArg (fun x : BLPElem 5 => x.val 2) h0).trans hj2)
      rw [hjEq] at c0 c1 c2
      refine SuperGridPt.ext
        (PNat.eq (by change (mOf (t 0)).val = 1
                     exact blpSuper_div_pow_eq_iff (b := 1) (by simpa using c0)))
        (PNat.eq (by change (nOf (t 0)).val = 1
                     exact blpSuper_div_pow_eq_iff (b := 1) (by simpa using c1)))
        (PNat.eq (by change (oOf (t 0)).val = 1
                     exact blpSuper_div_pow_eq_iff (b := 1) (by simpa using c2)))
    | E1 =>
      obtain ⟨g, hg, hgt⟩ := ht
      have mb := blpSuper_minor_base g; have ma := blpSuper_minor_add0 g
      have s0 := hsp (t 0); have s1 := hsp (t 1)
      have a0 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 0)).trans mb.1
      have b0 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 0)).trans mb.2.1
      have c0 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 0)).trans mb.2.2.1
      have d0 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 0)).trans mb.2.2.2
      have a1 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 1)).trans ma.1
      have b1 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 1)).trans ma.2.1
      have c1 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 1)).trans ma.2.2.1
      have d1 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 1)).trans ma.2.2.2
      have hj := hSameJ (t 1) (t 0) (d1.trans d0.symm)
      have hg34 : g.val 3 = g.val 4 := hg
      have hm1 : ((mOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          (((mOf (t 0)).val + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.1, a1, ← hg34, ← a0, ← d0, s0.1, s0.2.2.2, ← add_div]; push_cast; rfl
      rw [hj] at hm1
      have hn1 : ((nOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((nOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.1, b1, ← b0, s0.2.1]
      rw [hj] at hn1
      have ho1 : ((oOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((oOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.2.1, c1, ← c0, s0.2.2.1]
      rw [hj] at ho1
      refine SuperGridPt.ext (PNat.eq ?_) (PNat.eq (blpSuper_div_pow_eq_iff hn1))
        (PNat.eq (blpSuper_div_pow_eq_iff ho1))
      change (mOf (t 1)).val = ((mOf (t 0)) + 1 : ℕ+).val
      rw [PNat.add_coe, PNat.val_ofNat]; exact blpSuper_div_pow_eq_iff hm1
    | E2 =>
      obtain ⟨g, hg, hgt⟩ := ht
      have mb := blpSuper_minor_base g; have ma := blpSuper_minor_add1 g
      have s0 := hsp (t 0); have s1 := hsp (t 1)
      have a0 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 0)).trans mb.1
      have b0 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 0)).trans mb.2.1
      have c0 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 0)).trans mb.2.2.1
      have d0 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 0)).trans mb.2.2.2
      have a1 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 1)).trans ma.1
      have b1 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 1)).trans ma.2.1
      have c1 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 1)).trans ma.2.2.1
      have d1 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 1)).trans ma.2.2.2
      have hj := hSameJ (t 1) (t 0) (d1.trans d0.symm)
      have hg34 : g.val 3 = g.val 4 := hg
      have hm1 : ((mOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((mOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.1, a1, ← a0, s0.1]
      rw [hj] at hm1
      have hn1 : ((nOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          (((nOf (t 0)).val + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.1, b1, ← hg34, ← b0, ← d0, s0.2.1, s0.2.2.2, ← add_div]; push_cast; rfl
      rw [hj] at hn1
      have ho1 : ((oOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((oOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.2.1, c1, ← c0, s0.2.2.1]
      rw [hj] at ho1
      refine SuperGridPt.ext (PNat.eq (blpSuper_div_pow_eq_iff hm1)) (PNat.eq ?_)
        (PNat.eq (blpSuper_div_pow_eq_iff ho1))
      change (nOf (t 1)).val = ((nOf (t 0)) + 1 : ℕ+).val
      rw [PNat.add_coe, PNat.val_ofNat]; exact blpSuper_div_pow_eq_iff hn1
    | E3 =>
      obtain ⟨g, hg, hgt⟩ := ht
      have mb := blpSuper_minor_base g; have ma := blpSuper_minor_add2 g
      have s0 := hsp (t 0); have s1 := hsp (t 1)
      have a0 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 0)).trans mb.1
      have b0 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 0)).trans mb.2.1
      have c0 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 0)).trans mb.2.2.1
      have d0 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 0)).trans mb.2.2.2
      have a1 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 1)).trans ma.1
      have b1 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 1)).trans ma.2.1
      have c1 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 1)).trans ma.2.2.1
      have d1 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 1)).trans ma.2.2.2
      have hj := hSameJ (t 1) (t 0) (d1.trans d0.symm)
      have hg34 : g.val 3 = g.val 4 := hg
      have hm1 : ((mOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((mOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.1, a1, ← a0, s0.1]
      rw [hj] at hm1
      have hn1 : ((nOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((nOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.1, b1, ← b0, s0.2.1]
      rw [hj] at hn1
      have ho1 : ((oOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          (((oOf (t 0)).val + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.2.1, c1, ← hg34, ← c0, ← d0, s0.2.2.1, s0.2.2.2, ← add_div]
        push_cast; rfl
      rw [hj] at ho1
      refine SuperGridPt.ext (PNat.eq (blpSuper_div_pow_eq_iff hm1))
        (PNat.eq (blpSuper_div_pow_eq_iff hn1)) (PNat.eq ?_)
      change (oOf (t 1)).val = ((oOf (t 0)) + 1 : ℕ+).val
      rw [PNat.add_coe, PNat.val_ofNat]; exact blpSuper_div_pow_eq_iff ho1
    | Ebb1 =>
      obtain ⟨g, hg, hgt⟩ := ht
      have mb := blpSuper_minor_base g; have ma := blpSuper_minor_add0 g
      have s0 := hsp (t 0); have s1 := hsp (t 1)
      have a0 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 0)).trans mb.1
      have b0 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 0)).trans mb.2.1
      have c0 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 0)).trans mb.2.2.1
      have d0 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 0)).trans mb.2.2.2
      have a1 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 1)).trans ma.1
      have b1 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 1)).trans ma.2.1
      have c1 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 1)).trans ma.2.2.1
      have d1 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 1)).trans ma.2.2.2
      have hj := hSameJ (t 1) (t 0) (d1.trans d0.symm)
      have hg04 : g.val 0 = g.val 4 := hg
      have hm1 : ((mOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((2 * (mOf (t 0)).val : ℕ) : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.1, a1, ← hg04, ← a0, s0.1, ← add_div]; push_cast; ring
      rw [hj] at hm1
      have hn1 : ((nOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((nOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.1, b1, ← b0, s0.2.1]
      rw [hj] at hn1
      have ho1 : ((oOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((oOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.2.1, c1, ← c0, s0.2.2.1]
      rw [hj] at ho1
      refine SuperGridPt.ext (PNat.eq ?_) (PNat.eq (blpSuper_div_pow_eq_iff hn1))
        (PNat.eq (blpSuper_div_pow_eq_iff ho1))
      change (mOf (t 1)).val = (2 * (mOf (t 0)) : ℕ+).val
      rw [PNat.mul_coe, PNat.val_ofNat]; exact blpSuper_div_pow_eq_iff hm1
    | Ebb2 =>
      obtain ⟨g, hg, hgt⟩ := ht
      have mb := blpSuper_minor_base g; have ma := blpSuper_minor_add1 g
      have s0 := hsp (t 0); have s1 := hsp (t 1)
      have a0 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 0)).trans mb.1
      have b0 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 0)).trans mb.2.1
      have c0 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 0)).trans mb.2.2.1
      have d0 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 0)).trans mb.2.2.2
      have a1 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 1)).trans ma.1
      have b1 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 1)).trans ma.2.1
      have c1 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 1)).trans ma.2.2.1
      have d1 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 1)).trans ma.2.2.2
      have hj := hSameJ (t 1) (t 0) (d1.trans d0.symm)
      have hg14 : g.val 1 = g.val 4 := hg
      have hm1 : ((mOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((mOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.1, a1, ← a0, s0.1]
      rw [hj] at hm1
      have hn1 : ((nOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((2 * (nOf (t 0)).val : ℕ) : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.1, b1, ← hg14, ← b0, s0.2.1, ← add_div]; push_cast; ring
      rw [hj] at hn1
      have ho1 : ((oOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((oOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.2.1, c1, ← c0, s0.2.2.1]
      rw [hj] at ho1
      refine SuperGridPt.ext (PNat.eq (blpSuper_div_pow_eq_iff hm1)) (PNat.eq ?_)
        (PNat.eq (blpSuper_div_pow_eq_iff ho1))
      change (nOf (t 1)).val = (2 * (nOf (t 0)) : ℕ+).val
      rw [PNat.mul_coe, PNat.val_ofNat]; exact blpSuper_div_pow_eq_iff hn1
    | Ebb3 =>
      obtain ⟨g, hg, hgt⟩ := ht
      have mb := blpSuper_minor_base g; have ma := blpSuper_minor_add2 g
      have s0 := hsp (t 0); have s1 := hsp (t 1)
      have a0 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 0)).trans mb.1
      have b0 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 0)).trans mb.2.1
      have c0 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 0)).trans mb.2.2.1
      have d0 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 0)).trans mb.2.2.2
      have a1 := (congrArg (fun x : BLPElem 5 => x.val 0) (hgt 1)).trans ma.1
      have b1 := (congrArg (fun x : BLPElem 5 => x.val 1) (hgt 1)).trans ma.2.1
      have c1 := (congrArg (fun x : BLPElem 5 => x.val 2) (hgt 1)).trans ma.2.2.1
      have d1 := (congrArg (fun x : BLPElem 5 => x.val 3) (hgt 1)).trans ma.2.2.2
      have hj := hSameJ (t 1) (t 0) (d1.trans d0.symm)
      have hg24 : g.val 2 = g.val 4 := hg
      have hm1 : ((mOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((mOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.1, a1, ← a0, s0.1]
      rw [hj] at hm1
      have hn1 : ((nOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((nOf (t 0)).val : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.1, b1, ← b0, s0.2.1]
      rw [hj] at hn1
      have ho1 : ((oOf (t 1)).val : ℚ) / (2 : ℚ) ^ (jOf (t 1)).val =
          ((2 * (oOf (t 0)).val : ℕ) : ℚ) / (2 : ℚ) ^ (jOf (t 0)).val := by
        erw [← s1.2.2.1, c1, ← hg24, ← c0, s0.2.2.1, ← add_div]; push_cast; ring
      rw [hj] at ho1
      refine SuperGridPt.ext (PNat.eq (blpSuper_div_pow_eq_iff hm1))
        (PNat.eq (blpSuper_div_pow_eq_iff hn1)) (PNat.eq ?_)
      change (oOf (t 1)).val = (2 * (oOf (t 0)) : ℕ+).val
      rw [PNat.mul_coe, PNat.val_ofNat]; exact blpSuper_div_pow_eq_iff ho1

/-- Sum of four dyadic fractions bounded by `1`. -/
theorem nat_div_pow2_sum_le_one {a b c d j : ℕ} (h : a + b + c + d ≤ 2 ^ j) :
    (a : ℚ) / (2 : ℚ) ^ j + (b : ℚ) / (2 : ℚ) ^ j + (c : ℚ) / (2 : ℚ) ^ j +
      (d : ℚ) / (2 : ℚ) ^ j ≤ 1 := by
  have hp : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
  rw [← add_div, ← add_div, ← add_div, div_le_one hp]
  exact_mod_cast h

/-- Sum of five dyadic fractions bounded by `1`. -/
theorem nat_div_pow2_sum5_le_one {a b c d e j : ℕ} (h : a + b + c + d + e ≤ 2 ^ j) :
    (a : ℚ) / (2 : ℚ) ^ j + (b : ℚ) / (2 : ℚ) ^ j + (c : ℚ) / (2 : ℚ) ^ j +
      (d : ℚ) / (2 : ℚ) ^ j + (e : ℚ) / (2 : ℚ) ^ j ≤ 1 := by
  have hp : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
  rw [← add_div, ← add_div, ← add_div, ← add_div, div_le_one hp]
  exact_mod_cast h

/-- **Claim 1 (`main.tex:1744-1778`)**: `globalStruct blpSuperInterp` is finitely equivalent to
`superGridStruct`. -/
theorem blpSuperInterp_finitelyEquivalent :
    FinitelyEquivalent (globalStruct blpSuperInterp) superGridStruct := by
  intro J
  constructor
  · rintro ⟨H⟩; exact ⟨blpSuperGlobalProj.comp H⟩
  · rintro ⟨H⟩
    let j : ℕ+ := ⟨2 + ∑ v : Fin J.size,
      ((H v).fst.val + (H v).snd.val + (H v).thd.val + 1), by omega⟩
    have hvLe : ∀ v : Fin J.size,
        (H v).fst.val + (H v).snd.val + (H v).thd.val + 1 ≤ 2 ^ j.val := fun v => by
      have h1 : (H v).fst.val + (H v).snd.val + (H v).thd.val + 1 ≤ j.val := by
        have hle := Finset.single_le_sum (f := fun w : Fin J.size =>
            (H w).fst.val + (H w).snd.val + (H w).thd.val + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        change (H v).fst.val + (H v).snd.val + (H v).thd.val + 1 ≤
          2 + ∑ w : Fin J.size, ((H w).fst.val + (H w).snd.val + (H w).thd.val + 1)
        omega
      exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)
    let toF (v : Fin J.size) : (globalStruct blpSuperInterp).Dom :=
      ⟨blpElem5 ((H v).fst.val / (2 : ℚ) ^ j.val) ((H v).snd.val / (2 : ℚ) ^ j.val)
        ((H v).thd.val / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by simpa using nat_div_pow2_sum_le_one (hvLe v)),
       ⟨j, (H v).fst, (H v).snd, (H v).thd, rfl, rfl, rfl, rfl⟩⟩
    refine ⟨⟨toF, fun R t ht => ?_⟩⟩
    have hH := H.map_rel R t ht
    cases R with
    | O =>
      have h0 : H (t 0) = ⟨1, 1, 1⟩ := hH
      have h4 : 1 + 1 + 1 + 1 ≤ 2 ^ j.val := by
        have := hvLe (t 0); rw [h0] at this; exact this
      refine ⟨blpElem5 (1 / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val)
          (1 / (2 : ℚ) ^ j.val) (by positivity) (by positivity) (by positivity) (by positivity)
          (by simpa using nat_div_pow2_sum_le_one h4), ⟨j, rfl, rfl, rfl, rfl⟩, fun i => ?_⟩
      fin_cases i; erw [blpMinion.minor_id]
      exact blpElem5_eq_of_coords
        (by change ((H (t 0)).fst.val : ℚ) / (2 : ℚ) ^ j.val = 1 / (2 : ℚ) ^ j.val; rw [h0]; rfl)
        (by change ((H (t 0)).snd.val : ℚ) / (2 : ℚ) ^ j.val = 1 / (2 : ℚ) ^ j.val; rw [h0]; rfl)
        (by change ((H (t 0)).thd.val : ℚ) / (2 : ℚ) ^ j.val = 1 / (2 : ℚ) ^ j.val; rw [h0]; rfl)
        rfl
    | E1 =>
      have ht1 : H (t 1) = ⟨(H (t 0)).fst + 1, (H (t 0)).snd, (H (t 0)).thd⟩ := hH
      have hsum : (H (t 0)).fst.val + (H (t 0)).snd.val + (H (t 0)).thd.val + 1 + 1 ≤
        2 ^ j.val := by
        have := hvLe (t 1); rw [ht1] at this; simp only [PNat.add_coe,
          PNat.val_ofNat] at this; omega
      let g := blpElem6 ((H (t 0)).fst.val / (2 : ℚ) ^ j.val) ((H (t 0)).snd.val / (2 : ℚ) ^ j.val)
        ((H (t 0)).thd.val / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by simpa using nat_div_pow2_sum5_le_one hsum)
      refine ⟨g, rfl, fun i => ?_⟩
      fin_cases i
      · have m := blpSuper_minor_base g
        exact blpElem5_eq_of_coords m.1.symm m.2.1.symm m.2.2.1.symm m.2.2.2.symm
      · have m := blpSuper_minor_add0 g
        exact blpElem5_eq_of_coords
          (by erw [m.1]
              change ((H (t 1)).fst.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).fst.val : ℚ) / (2 : ℚ) ^ j.val + 1 / (2 : ℚ) ^ j.val
              rw [ht1]; simp only [PNat.add_coe, PNat.val_ofNat]; push_cast; rw [add_div])
          (by erw [m.2.1]
              change ((H (t 1)).snd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).snd.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1])
          (by erw [m.2.2.1]
              change ((H (t 1)).thd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).thd.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1]) m.2.2.2.symm
    | E2 =>
      have ht1 : H (t 1) = ⟨(H (t 0)).fst, (H (t 0)).snd + 1, (H (t 0)).thd⟩ := hH
      have hsum : (H (t 0)).fst.val + (H (t 0)).snd.val + (H (t 0)).thd.val + 1 + 1 ≤
        2 ^ j.val := by
        have := hvLe (t 1); rw [ht1] at this; simp only [PNat.add_coe,
          PNat.val_ofNat] at this; omega
      let g := blpElem6 ((H (t 0)).fst.val / (2 : ℚ) ^ j.val) ((H (t 0)).snd.val / (2 : ℚ) ^ j.val)
        ((H (t 0)).thd.val / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by simpa using nat_div_pow2_sum5_le_one hsum)
      refine ⟨g, rfl, fun i => ?_⟩
      fin_cases i
      · have m := blpSuper_minor_base g
        exact blpElem5_eq_of_coords m.1.symm m.2.1.symm m.2.2.1.symm m.2.2.2.symm
      · have m := blpSuper_minor_add1 g
        exact blpElem5_eq_of_coords
          (by erw [m.1]
              change ((H (t 1)).fst.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).fst.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1])
          (by erw [m.2.1]
              change ((H (t 1)).snd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).snd.val : ℚ) / (2 : ℚ) ^ j.val + 1 / (2 : ℚ) ^ j.val
              rw [ht1]; simp only [PNat.add_coe, PNat.val_ofNat]; push_cast; rw [add_div])
          (by erw [m.2.2.1]
              change ((H (t 1)).thd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).thd.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1]) m.2.2.2.symm
    | E3 =>
      have ht1 : H (t 1) = ⟨(H (t 0)).fst, (H (t 0)).snd, (H (t 0)).thd + 1⟩ := hH
      have hsum : (H (t 0)).fst.val + (H (t 0)).snd.val + (H (t 0)).thd.val + 1 + 1 ≤
        2 ^ j.val := by
        have := hvLe (t 1); rw [ht1] at this; simp only [PNat.add_coe,
          PNat.val_ofNat] at this; omega
      let g := blpElem6 ((H (t 0)).fst.val / (2 : ℚ) ^ j.val) ((H (t 0)).snd.val / (2 : ℚ) ^ j.val)
        ((H (t 0)).thd.val / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by simpa using nat_div_pow2_sum5_le_one hsum)
      refine ⟨g, rfl, fun i => ?_⟩
      fin_cases i
      · have m := blpSuper_minor_base g
        exact blpElem5_eq_of_coords m.1.symm m.2.1.symm m.2.2.1.symm m.2.2.2.symm
      · have m := blpSuper_minor_add2 g
        exact blpElem5_eq_of_coords
          (by erw [m.1]
              change ((H (t 1)).fst.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).fst.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1])
          (by erw [m.2.1]
              change ((H (t 1)).snd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).snd.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1])
          (by erw [m.2.2.1]
              change ((H (t 1)).thd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).thd.val : ℚ) / (2 : ℚ) ^ j.val + 1 / (2 : ℚ) ^ j.val
              rw [ht1]; simp only [PNat.add_coe, PNat.val_ofNat]; push_cast; rw [add_div])
          m.2.2.2.symm
    | Ebb1 =>
      have ht1 : H (t 1) = ⟨2 * (H (t 0)).fst, (H (t 0)).snd, (H (t 0)).thd⟩ := hH
      have hsum : (H (t 0)).fst.val + (H (t 0)).snd.val + (H (t 0)).thd.val + 1 +
          (H (t 0)).fst.val ≤ 2 ^ j.val := by
        have := hvLe (t 1); rw [ht1] at this; simp only [PNat.mul_coe,
          PNat.val_ofNat] at this; omega
      let g := blpElem6 ((H (t 0)).fst.val / (2 : ℚ) ^ j.val) ((H (t 0)).snd.val / (2 : ℚ) ^ j.val)
        ((H (t 0)).thd.val / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val)
        ((H (t 0)).fst.val / (2 : ℚ) ^ j.val)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by simpa using nat_div_pow2_sum5_le_one hsum)
      refine ⟨g, rfl, fun i => ?_⟩
      fin_cases i
      · have m := blpSuper_minor_base g
        exact blpElem5_eq_of_coords m.1.symm m.2.1.symm m.2.2.1.symm m.2.2.2.symm
      · have m := blpSuper_minor_add0 g
        exact blpElem5_eq_of_coords
          (by erw [m.1]
              change ((H (t 1)).fst.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).fst.val : ℚ) / (2 : ℚ) ^ j.val +
                  ((H (t 0)).fst.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1]; simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring)
          (by erw [m.2.1]
              change ((H (t 1)).snd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).snd.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1])
          (by erw [m.2.2.1]
              change ((H (t 1)).thd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).thd.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1]) m.2.2.2.symm
    | Ebb2 =>
      have ht1 : H (t 1) = ⟨(H (t 0)).fst, 2 * (H (t 0)).snd, (H (t 0)).thd⟩ := hH
      have hsum : (H (t 0)).fst.val + (H (t 0)).snd.val + (H (t 0)).thd.val + 1 +
          (H (t 0)).snd.val ≤ 2 ^ j.val := by
        have := hvLe (t 1); rw [ht1] at this; simp only [PNat.mul_coe,
          PNat.val_ofNat] at this; omega
      let g := blpElem6 ((H (t 0)).fst.val / (2 : ℚ) ^ j.val) ((H (t 0)).snd.val / (2 : ℚ) ^ j.val)
        ((H (t 0)).thd.val / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val)
        ((H (t 0)).snd.val / (2 : ℚ) ^ j.val)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by simpa using nat_div_pow2_sum5_le_one hsum)
      refine ⟨g, rfl, fun i => ?_⟩
      fin_cases i
      · have m := blpSuper_minor_base g
        exact blpElem5_eq_of_coords m.1.symm m.2.1.symm m.2.2.1.symm m.2.2.2.symm
      · have m := blpSuper_minor_add1 g
        exact blpElem5_eq_of_coords
          (by erw [m.1]
              change ((H (t 1)).fst.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).fst.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1])
          (by erw [m.2.1]
              change ((H (t 1)).snd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).snd.val : ℚ) / (2 : ℚ) ^ j.val +
                  ((H (t 0)).snd.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1]; simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring)
          (by erw [m.2.2.1]
              change ((H (t 1)).thd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).thd.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1]) m.2.2.2.symm
    | Ebb3 =>
      have ht1 : H (t 1) = ⟨(H (t 0)).fst, (H (t 0)).snd, 2 * (H (t 0)).thd⟩ := hH
      have hsum : (H (t 0)).fst.val + (H (t 0)).snd.val + (H (t 0)).thd.val + 1 +
          (H (t 0)).thd.val ≤ 2 ^ j.val := by
        have := hvLe (t 1); rw [ht1] at this; simp only [PNat.mul_coe,
          PNat.val_ofNat] at this; omega
      let g := blpElem6 ((H (t 0)).fst.val / (2 : ℚ) ^ j.val) ((H (t 0)).snd.val / (2 : ℚ) ^ j.val)
        ((H (t 0)).thd.val / (2 : ℚ) ^ j.val) (1 / (2 : ℚ) ^ j.val)
        ((H (t 0)).thd.val / (2 : ℚ) ^ j.val)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by simpa using nat_div_pow2_sum5_le_one hsum)
      refine ⟨g, rfl, fun i => ?_⟩
      fin_cases i
      · have m := blpSuper_minor_base g
        exact blpElem5_eq_of_coords m.1.symm m.2.1.symm m.2.2.1.symm m.2.2.2.symm
      · have m := blpSuper_minor_add2 g
        exact blpElem5_eq_of_coords
          (by erw [m.1]
              change ((H (t 1)).fst.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).fst.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1])
          (by erw [m.2.1]
              change ((H (t 1)).snd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).snd.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1])
          (by erw [m.2.2.1]
              change ((H (t 1)).thd.val : ℚ) / (2 : ℚ) ^ j.val =
                ((H (t 0)).thd.val : ℚ) / (2 : ℚ) ^ j.val +
                  ((H (t 0)).thd.val : ℚ) / (2 : ℚ) ^ j.val
              rw [ht1]; simp only [PNat.mul_coe, PNat.val_ofNat]; push_cast; ring) m.2.2.2.symm

/-! ### 6-Ary Pattern over `M_BLP` (`K_5^6`, `main.tex:1983-2014`) -/

private theorem blpSuper_quot_one_of_fix {q : (quotMinion blpSuperDesc).Elem 2}
    (hq : q = (quotMinion blpSuperDesc).minor q (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+))) :
    ∀ f : BLPElem 2, (quotMk blpSuperDesc).toFun f = q → f.val 0 = 1 := by
  intro f hf; subst hf
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
  have heq : descEquiv blpSuperDesc f (blpMinion.minor f π00) := (quotMk_eq_iff blpSuperDesc).mp hq
  have h1 : (blpMinion.minor f π00).val 1 = 0 := by
    rw [blpMinion_minor_val]
    have hf0 : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 1) = ∅ := by
      ext j; fin_cases j <;> decide
    rw [hf0, Finset.sum_empty]
  have hpos := (descEquiv_blpSuper_facts heq).2.1 1
  have hnot : ¬ (0 < f.val 1) := by rw [hpos, h1]; exact lt_irrefl 0
  have hf1 : f.val 1 = 0 := le_antisymm (not_lt.mp hnot) (f.nonneg 1)
  have hs := blp_sum_2 f
  linarith

/-- Quotient equality under transposition implies equal BLP coordinates. -/
theorem blpSuper_quot_eq_of_swap {n : ℕ+} {i j : Fin n} (hij : i ≠ j) {f : BLPElem n}
    (hq : (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun f) (blpProjPair3 i j) =
      (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun f) (blpProjPair3 j i)) :
    f.val i = f.val j := by
  have heq : descEquiv blpSuperDesc (blpMinion.minor f (blpProjPair3 i j))
      (blpMinion.minor f (blpProjPair3 j i)) := (quotMk_eq_iff blpSuperDesc).mp hq
  have hlt := (descEquiv_blpSuper_facts heq).2.2 0 1 (by decide)
  rw [(blp_minor_projPair3 f hij).1, (blp_minor_projPair3 f hij).2,
    (blp_minor_projPair3 f hij.symm).1, (blp_minor_projPair3 f hij.symm).2] at hlt
  rcases lt_trichotomy (f.val i) (f.val j) with h1 | h2 | h3
  · exact (lt_asymm h1 (hlt.mp h1)).elim
  · exact h2
  · exact (lt_asymm h3 (hlt.mpr h3)).elim

/-- Global arity list for the `4 * N + 7`-step halving chain. -/
@[expose] def blpHalveArs (N : ℕ) : List ℕ :=
  (List.range (4 * N + 7)).flatMap (fun _ => [2, 3]) ++ [2]

/-- Global minor equation list for the `4 * N + 7`-step halving chain. -/
@[expose] def blpHalveEqs (N : ℕ) : List RawMinorEq :=
  [((0, 0), [0, 0])] ++ (List.range (4 * N + 7)).flatMap fun k =>
    [((2 * k + 1, 2 * k + 1), [1, 0, 2]),
     ((2 * k, 2 * k + 1), [0, 0, 1]),
     ((2 * k + 2, 2 * k + 1), [0, 1, 1])]

theorem blpHalveArs_eq (N : ℕ) :
    blpHalveArs N = (List.range (4 * N + 7)).flatMap (fun _ => [2, 3]) ++ [2] := rfl

theorem mem_blpHalveEqs_iff (N : ℕ) (e : RawMinorEq) :
    e ∈ blpHalveEqs N ↔
      e = ((0, 0), [0, 0]) ∨
        ∃ k < 4 * N + 7,
          e = ((2 * k + 1, 2 * k + 1), [1, 0, 2]) ∨
          e = ((2 * k, 2 * k + 1), [0, 0, 1]) ∨
          e = ((2 * k + 2, 2 * k + 1), [0, 1, 1]) := by
  simp only [blpHalveEqs, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]

/-- Length of `blpHalveArs N`. -/
theorem blpHalveArs_len (N : ℕ) : (blpHalveArs N).length = 2 * (4 * N + 7) + 1 := by
  have hfm : ∀ n : ℕ, ((List.range n).flatMap fun _ => ([2, 3] : List ℕ)).length = 2 * n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, List.flatMap_append, ih]; omega
  simp [blpHalveArs, hfm]

private theorem blpHalveArs_getD (N : ℕ) :
    (∀ k ≤ 4 * N + 7, (blpHalveArs N).getD (2 * k) 0 = 2) ∧
    (∀ k < 4 * N + 7, (blpHalveArs N).getD (2 * k + 1) 0 = 3) := by
  have hfm : ∀ n : ℕ,
      (∀ k < n,
        ((List.range n).flatMap fun _ => ([2, 3] : List ℕ)).getD (2 * k) 0 = 2 ∧
        ((List.range n).flatMap fun _ => ([2, 3] : List ℕ)).getD (2 * k + 1) 0 = 3) ∧
      ((List.range n).flatMap fun _ => ([2, 3] : List ℕ)).length = 2 * n := by
    intro n; induction n with
    | zero => exact ⟨fun _ h => by omega, rfl⟩
    | succ n ih =>
      have hlen :
          ((List.range (n + 1)).flatMap fun _ => ([2, 3] : List ℕ)).length = 2 * (n + 1) := by
        simp [List.range_succ, List.flatMap_append, ih.2]; omega
      refine ⟨fun k hk => ?_, hlen⟩
      have hsp : (List.range (n + 1)).flatMap (fun _ => ([2, 3] : List ℕ)) =
          ((List.range n).flatMap fun _ => ([2, 3] : List ℕ)) ++ [2, 3] := by
        simp [List.range_succ, List.flatMap_append]
      rw [hsp]
      by_cases hkn : k < n
      · constructor
        · rw [List.getD_eq_getElem _ _ (by simp [ih.2]; omega),
            List.getElem_append_left (by rw [ih.2]; omega),
            ← List.getD_eq_getElem _ _ (by rw [ih.2]; omega)]
          exact (ih.1 k hkn).1
        · rw [List.getD_eq_getElem _ _ (by simp [ih.2]; omega),
            List.getElem_append_left (by rw [ih.2]; omega),
            ← List.getD_eq_getElem _ _ (by rw [ih.2]; omega)]
          exact (ih.1 k hkn).2
      · have hkeq : k = n := by omega
        subst hkeq
        constructor
        · rw [List.getD_eq_getElem _ _ (by simp [ih.2]),
            List.getElem_append_right (by rw [ih.2])]
          simp [ih.2]
        · rw [List.getD_eq_getElem _ _ (by simp [ih.2]),
            List.getElem_append_right (by rw [ih.2]; omega)]
          simp [ih.2]
  have hf := hfm (4 * N + 7)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [blpHalveArs]
    by_cases hlt : k < 4 * N + 7
    · rw [List.getD_eq_getElem _ _ (by simp [hf.2]; omega),
        List.getElem_append_left (by rw [hf.2]; omega),
        ← List.getD_eq_getElem _ _ (by rw [hf.2]; omega)]
      exact (hf.1 k hlt).1
    · have hkeq : k = 4 * N + 7 := by omega
      subst hkeq
      rw [List.getD_eq_getElem _ _ (by simp [hf.2]),
        List.getElem_append_right (by rw [hf.2])]
      simp [hf.2]
  · dsimp only [blpHalveArs]
    rw [List.getD_eq_getElem _ _ (by simp [hf.2]; omega),
      List.getElem_append_left (by rw [hf.2]; omega),
      ← List.getD_eq_getElem _ _ (by rw [hf.2]; omega)]
    exact (hf.1 k hk).2

/-- 6-ary `PatternBlockSpec` for the BLP super-grid interpretation (`main.tex:1983-2014`). -/
@[expose] def blpSuperBlockSpec : PatternBlockSpec superGridSig 6 where
  domAr := 5
  domAr_le := by decide
  relAr
    | .O => 5
    | _ => 6
  relAr_le R := by cases R <;> decide
  projMap
    | .O, _ => [0, 1, 2, 3, 4]
    | .E1, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 0, 4]
    | .E2, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 1, 4]
    | .E3, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 2, 4]
    | .Ebb1, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 0, 4]
    | .Ebb2, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 1, 4]
    | .Ebb3, i => if i.val = 0 then [0, 1, 2, 3, 4, 4] else [0, 1, 2, 3, 2, 4]
  projMap_len R i := by cases R <;> fin_cases i <;> decide
  projMap_lt R i y hy := by
    cases R <;> fin_cases i <;> (change y < 5; simp at hy; omega)
  globArs := blpHalveArs
  globEqs := blpHalveEqs
  refIdx N := 2 * (4 * N + 7)
  refIdx_lt N := by rw [blpHalveArs_len]; omega
  refAr := 2
  refAr_eq N := by exact (blpHalveArs_getD N).1 (4 * N + 7) le_rfl
  globValid N := by
    have hlen := blpHalveArs_len N
    have hget := blpHalveArs_getD N
    refine ⟨fun a ha => ?_, fun e he => ?_⟩
    · simp only [blpHalveArs, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ⟨_, _, rfl | rfl⟩ | rfl <;> (change 1 ≤ _ ∧ _ ≤ 6; omega)
    · simp only [blpHalveEqs, List.mem_append, List.mem_flatMap,
        List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | ⟨k, hk, rfl | rfl | rfl⟩
      · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · have := hget.1 0 (Nat.zero_le _); simpa using this.symm
        · intro y hy; have h0 := hget.1 0 (Nat.zero_le _); simp at hy h0 ⊢; omega
      · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · rw [hget.2 k hk]; rfl
        · intro y hy; rw [hget.2 k hk]; simp at hy; omega
      · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · rw [hget.2 k hk]; rfl
        · intro y hy; rw [hget.1 k (le_of_lt hk)]; simp at hy; omega
      · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · rw [hget.2 k hk]; rfl
        · intro y hy
          have hk1 : 2 * k + 2 = 2 * (k + 1) := by omega
          rw [hk1, hget.1 (k + 1) hk]; simp at hy; omega
  relGadget
    | .O => ⟨[3, 3, 3],
        [⟨.ref, .prev, [0, 1, 1, 1, 1]⟩,
         ⟨.aux 0, .prev, [0, 1, 2, 2, 2]⟩, ⟨.aux 0, .prev, [1, 0, 2, 2, 2]⟩,
         ⟨.aux 1, .prev, [0, 2, 1, 2, 2]⟩, ⟨.aux 1, .prev, [1, 2, 0, 2, 2]⟩,
         ⟨.aux 2, .prev, [0, 2, 2, 1, 2]⟩, ⟨.aux 2, .prev, [1, 2, 2, 0, 2]⟩]⟩
    | .E1 | .E2 | .E3 => ⟨[3], [⟨.aux 0, .prev, [2, 2, 2, 0, 1, 2]⟩,
                                ⟨.aux 0, .prev, [2, 2, 2, 1, 0, 2]⟩]⟩
    | .Ebb1 => ⟨[3], [⟨.aux 0, .prev, [0, 2, 2, 2, 1, 2]⟩, ⟨.aux 0, .prev, [1, 2, 2, 2, 0, 2]⟩]⟩
    | .Ebb2 => ⟨[3], [⟨.aux 0, .prev, [2, 0, 2, 2, 1, 2]⟩, ⟨.aux 0, .prev, [2, 1, 2, 2, 0, 2]⟩]⟩
    | .Ebb3 => ⟨[3], [⟨.aux 0, .prev, [2, 2, 0, 2, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 1, 2, 0, 2]⟩]⟩
  relGadget_valid _ R := by
    cases R <;> refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 6; simp at ha; omega, fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl <;>
        exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  originGadget := ⟨[3, 3, 3],
    [⟨.ref, .prev, [0, 1, 1, 1, 1]⟩,
     ⟨.aux 0, .prev, [0, 1, 2, 2, 2]⟩, ⟨.aux 0, .prev, [1, 0, 2, 2, 2]⟩,
     ⟨.aux 1, .prev, [0, 2, 1, 2, 2]⟩, ⟨.aux 1, .prev, [1, 2, 0, 2, 2]⟩,
     ⟨.aux 2, .prev, [0, 2, 2, 1, 2]⟩, ⟨.aux 2, .prev, [1, 2, 2, 0, 2]⟩]⟩
  originGadget_valid _ := by
    refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 6; simp at ha; omega, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  stepGadgets :=
    [ ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩]⟩,
      ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩]⟩,
      ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩]⟩,
      ⟨[6, 3], [⟨.aux 1, .aux 0, [0, 2, 2, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [1, 2, 2, 2, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩]⟩,
      ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 0, 2, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 1, 2, 2, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩]⟩,
      ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 0, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 1, 2, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩]⟩ ]
  defaultStep :=
    ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩]⟩
  stepAuxLen := 2
  stepAuxLen_eq g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  stepGadget_valid _ g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 6; simp at ha; omega, fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩
  steps J := (superGridCoordsPoly J).map superGridClimbTags
  globArs_poly := by
    have h47 : ComputableInPolyTime (fun N : ℕ => 4 * N + 7) encUnary encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) ComputableInPolyTime.id')
        (ComputableInPolyTime.const 7)
    have hfm : ComputableInPolyTime
        (fun N : ℕ => (List.range (4 * N + 7)).flatMap fun _ => ([2, 3] : List ℕ))
        encUnary (encList encUnary) :=
      ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp h47)
        (ComputableInPolyTime.const [2, 3])
    exact (ComputableInPolyTime.listAppend encUnary).comp
      (hfm.prod (ComputableInPolyTime.const [2]))
  globEqs_poly := by
    let encEq := encPair (encPair encNat encNat) (encList encUnary)
    have h47 : ComputableInPolyTime (fun N : ℕ => 4 * N + 7) encUnary encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) ComputableInPolyTime.id')
        (ComputableInPolyTime.const 7)
    have hfm : ComputableInPolyTime
        (fun N : ℕ => (List.range (4 * N + 7)).flatMap fun k =>
          [((2 * k + 1, 2 * k + 1), [1, 0, 2]),
           ((2 * k, 2 * k + 1), [0, 0, 1]),
           ((2 * k + 2, 2 * k + 1), [0, 1, 1])])
        encUnary (encList encEq) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp h47) ?_
      have hk := ComputableInPolyTime.snd encUnary encUnary
      have h2k : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2)
        (encPair encUnary encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
      have h2k1 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2 + 1)
          (encPair encUnary encUnary) encNat :=
        ComputableInPolyTime.binary_add' h2k (ComputableInPolyTime.const 1)
      have h2k2 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2 + 2)
          (encPair encUnary encUnary) encNat :=
        ComputableInPolyTime.binary_add' h2k (ComputableInPolyTime.const 2)
      have e1 : ComputableInPolyTime (fun p : ℕ × ℕ => ((2 * p.2 + 1, 2 * p.2 + 1), [1, 0, 2]))
          (encPair encUnary encUnary) encEq :=
        (h2k1.prod h2k1).prod (ComputableInPolyTime.const [1, 0, 2])
      have e2 : ComputableInPolyTime (fun p : ℕ × ℕ => ((2 * p.2, 2 * p.2 + 1), [0, 0, 1]))
          (encPair encUnary encUnary) encEq :=
        (h2k.prod h2k1).prod (ComputableInPolyTime.const [0, 0, 1])
      have e3 : ComputableInPolyTime (fun p : ℕ × ℕ => ((2 * p.2 + 2, 2 * p.2 + 1), [0, 1, 1]))
          (encPair encUnary encUnary) encEq :=
        (h2k2.prod h2k1).prod (ComputableInPolyTime.const [0, 1, 1])
      exact ComputableInPolyTime.cons' e1
        (ComputableInPolyTime.cons' e2 (ComputableInPolyTime.cons' e3
          (ComputableInPolyTime.const [])))
    exact (ComputableInPolyTime.listAppend encEq).comp
      ((ComputableInPolyTime.const [((0, 0), [0, 0])]).prod hfm)
  refIdx_poly := by
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) ComputableInPolyTime.id')
          (ComputableInPolyTime.const 7)))
  steps_poly := computableInPolyTime_superGridClimbTags

@[simp] theorem blpSuperBlockSpec_domAr : blpSuperBlockSpec.domAr = 5 := rfl
@[simp] theorem blpSuperBlockSpec_relAr_O : blpSuperBlockSpec.relAr .O = 5 := rfl
@[simp] theorem blpSuperBlockSpec_relAr_E1 : blpSuperBlockSpec.relAr .E1 = 6 := rfl
@[simp] theorem blpSuperBlockSpec_relAr_E2 : blpSuperBlockSpec.relAr .E2 = 6 := rfl
@[simp] theorem blpSuperBlockSpec_relAr_E3 : blpSuperBlockSpec.relAr .E3 = 6 := rfl
@[simp] theorem blpSuperBlockSpec_relAr_Ebb1 : blpSuperBlockSpec.relAr .Ebb1 = 6 := rfl
@[simp] theorem blpSuperBlockSpec_relAr_Ebb2 : blpSuperBlockSpec.relAr .Ebb2 = 6 := rfl
@[simp] theorem blpSuperBlockSpec_relAr_Ebb3 : blpSuperBlockSpec.relAr .Ebb3 = 6 := rfl
@[simp] theorem blpSuperBlockSpec_globArs (N : ℕ) :
    blpSuperBlockSpec.globArs N = blpHalveArs N := rfl
@[simp] theorem blpSuperBlockSpec_globEqs (N : ℕ) :
    blpSuperBlockSpec.globEqs N = blpHalveEqs N := rfl
@[simp] theorem blpSuperBlockSpec_refIdx (N : ℕ) :
    blpSuperBlockSpec.refIdx N = 2 * (4 * N + 7) := rfl
@[simp] theorem blpSuperBlockSpec_refAr : blpSuperBlockSpec.refAr = 2 := rfl
@[simp] theorem blpSuperBlockSpec_stepAuxLen : blpSuperBlockSpec.stepAuxLen = 2 := rfl
@[simp] theorem blpSuperBlockSpec_steps (J : FinRelStruct superGridSig) :
    blpSuperBlockSpec.steps J = (superGridCoordsPoly J).map superGridClimbTags := rfl
@[simp] theorem blpSuperBlockSpec_relGadget_O : blpSuperBlockSpec.relGadget .O =
    ⟨[3, 3, 3],
      [⟨.ref, .prev, [0, 1, 1, 1, 1]⟩,
       ⟨.aux 0, .prev, [0, 1, 2, 2, 2]⟩, ⟨.aux 0, .prev, [1, 0, 2, 2, 2]⟩,
       ⟨.aux 1, .prev, [0, 2, 1, 2, 2]⟩, ⟨.aux 1, .prev, [1, 2, 0, 2, 2]⟩,
       ⟨.aux 2, .prev, [0, 2, 2, 1, 2]⟩, ⟨.aux 2, .prev, [1, 2, 2, 0, 2]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_relGadget_E1 : blpSuperBlockSpec.relGadget .E1 =
    ⟨[3], [⟨.aux 0, .prev, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 2, 1, 0, 2]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_relGadget_E2 : blpSuperBlockSpec.relGadget .E2 =
    ⟨[3], [⟨.aux 0, .prev, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 2, 1, 0, 2]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_relGadget_E3 : blpSuperBlockSpec.relGadget .E3 =
    ⟨[3], [⟨.aux 0, .prev, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 2, 1, 0, 2]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_relGadget_Ebb1 : blpSuperBlockSpec.relGadget .Ebb1 =
    ⟨[3], [⟨.aux 0, .prev, [0, 2, 2, 2, 1, 2]⟩, ⟨.aux 0, .prev, [1, 2, 2, 2, 0, 2]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_relGadget_Ebb2 : blpSuperBlockSpec.relGadget .Ebb2 =
    ⟨[3], [⟨.aux 0, .prev, [2, 0, 2, 2, 1, 2]⟩, ⟨.aux 0, .prev, [2, 1, 2, 2, 0, 2]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_relGadget_Ebb3 : blpSuperBlockSpec.relGadget .Ebb3 =
    ⟨[3], [⟨.aux 0, .prev, [2, 2, 0, 2, 1, 2]⟩, ⟨.aux 0, .prev, [2, 2, 1, 2, 0, 2]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_originGadget : blpSuperBlockSpec.originGadget =
    ⟨[3, 3, 3],
      [⟨.ref, .prev, [0, 1, 1, 1, 1]⟩,
       ⟨.aux 0, .prev, [0, 1, 2, 2, 2]⟩, ⟨.aux 0, .prev, [1, 0, 2, 2, 2]⟩,
       ⟨.aux 1, .prev, [0, 2, 1, 2, 2]⟩, ⟨.aux 1, .prev, [1, 2, 0, 2, 2]⟩,
       ⟨.aux 2, .prev, [0, 2, 2, 1, 2]⟩, ⟨.aux 2, .prev, [1, 2, 2, 0, 2]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_defaultStep : blpSuperBlockSpec.defaultStep =
    ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_stepGadgets : blpSuperBlockSpec.stepGadgets =
    [ ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩]⟩,
      ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩]⟩,
      ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩]⟩,
      ⟨[6, 3], [⟨.aux 1, .aux 0, [0, 2, 2, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [1, 2, 2, 2, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩]⟩,
      ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 0, 2, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 1, 2, 2, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩]⟩,
      ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 0, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 1, 2, 0, 2]⟩,
                ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩]⟩ ] := rfl
@[simp] theorem blpSuperBlockSpec_stepAt_0 : blpSuperBlockSpec.stepAt 0 =
    ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_stepAt_1 : blpSuperBlockSpec.stepAt 1 =
    ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_stepAt_2 : blpSuperBlockSpec.stepAt 2 =
    ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_stepAt_3 : blpSuperBlockSpec.stepAt 3 =
    ⟨[6, 3], [⟨.aux 1, .aux 0, [0, 2, 2, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [1, 2, 2, 2, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_stepAt_4 : blpSuperBlockSpec.stepAt 4 =
    ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 0, 2, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 1, 2, 2, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 1, 4]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_stepAt_5 : blpSuperBlockSpec.stepAt 5 =
    ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 0, 2, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 1, 2, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 2, 4]⟩]⟩ := rfl
@[simp] theorem blpSuperBlockSpec_stepAt_add6 (k : ℕ) : blpSuperBlockSpec.stepAt (k + 6) =
    ⟨[6, 3], [⟨.aux 1, .aux 0, [2, 2, 2, 0, 1, 2]⟩, ⟨.aux 1, .aux 0, [2, 2, 2, 1, 0, 2]⟩,
              ⟨.prev, .aux 0, [0, 1, 2, 3, 4, 4]⟩, ⟨.next, .aux 0, [0, 1, 2, 3, 0, 4]⟩]⟩ :=
  blpSuperBlockSpec.stepAt_of_ge (by change 6 ≤ k + 6; omega)

/-- First auxiliary arity of `blpSuperBlockSpec.stepAt t` is `6`. -/
theorem blpSuper_stepAt_aux0 (t : ℕ) : (blpSuperBlockSpec.stepAt t).auxArs.getD 0 0 = 6 := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k + 6 => rw [blpSuperBlockSpec_stepAt_add6]; rfl

/-- Second auxiliary arity of `blpSuperBlockSpec.stepAt t` is `3`. -/
theorem blpSuper_stepAt_aux1 (t : ℕ) : (blpSuperBlockSpec.stepAt t).auxArs.getD 1 0 = 3 := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k + 6 => rw [blpSuperBlockSpec_stepAt_add6]; rfl

/-- The global halving chain forces the reference variable into `D_p`. -/
theorem blpSuper_ref_mem_Dp (J : FinRelStruct superGridSig)
    (a : MinorAssignment (blpSuperBlockSpec.blockCond J) (quotMinion blpSuperDesc)) :
    ∀ r : BLPElem 2,
      (quotMk blpSuperDesc).toFun r =
        blpSuperBlockSpec.valAt J a (blpSuperBlockSpec.refIdx J.size)
          (blpSuperBlockSpec.glob_lt J (blpSuperBlockSpec.refIdx_lt J.size)) (n := 2)
          ((blpSuperBlockSpec.blockArs_getD_glob J (blpSuperBlockSpec.refIdx_lt J.size)).trans
            (blpSuperBlockSpec.refAr_eq J.size)) →
      ∃ i : ℕ, r.val 0 = 1 / (2 : ℚ) ^ i := by
  have hlen := blpHalveArs_len J.size
  have hget := blpHalveArs_getD J.size
  have hWk : ∀ k (hk : k ≤ 4 * J.size + 7), ∀ r : BLPElem 2,
      (quotMk blpSuperDesc).toFun r =
        blpSuperBlockSpec.valAt J a (2 * k)
          (blpSuperBlockSpec.glob_lt J (by change 2 * k < (blpHalveArs J.size).length; omega))
          (n := 2)
          ((blpSuperBlockSpec.blockArs_getD_glob J
              (by change 2 * k < (blpHalveArs J.size).length; omega)).trans (hget.1 k hk)) →
      ∃ i : ℕ, r.val 0 = 1 / (2 : ℚ) ^ i := by
    intro k
    induction k with
    | zero =>
      intro hk0 r hr
      have hEq := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, 0), [0, 0]))
        (blpSuperBlockSpec.mem_blockEqs_glob J (by simp [blpSuperBlockSpec, blpHalveEqs]))
        (n₁ := 2) (n₂ := 2)
        ((blpSuperBlockSpec.blockArs_getD_glob J
          (by change 0 < (blpHalveArs J.size).length; omega)).trans (hget.1 0 hk0))
        ((blpSuperBlockSpec.blockArs_getD_glob J
          (by change 0 < (blpHalveArs J.size).length; omega)).trans (hget.1 0 hk0))
      have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext j; fin_cases j <;> rfl
      dsimp only at hEq; rw [hm] at hEq
      exact ⟨0, by rw [blpSuper_quot_one_of_fix hEq r hr]; norm_num⟩
    | succ k ih =>
      intro hk1 r hr
      have hk : k < 4 * J.size + 7 := by omega
      have hzk_lt : 2 * k + 1 < (blpHalveArs J.size).length := by omega
      have hzk_ar : (blpSuperBlockSpec.blockArs J).getD (2 * k + 1) 0 = (3 : ℕ+).val :=
        (blpSuperBlockSpec.blockArs_getD_glob J hzk_lt).trans (hget.2 k hk)
      have hwk_lt : 2 * k < (blpHalveArs J.size).length := by omega
      have hwk_ar : (blpSuperBlockSpec.blockArs J).getD (2 * k) 0 = (2 : ℕ+).val :=
        (blpSuperBlockSpec.blockArs_getD_glob J hwk_lt).trans (hget.1 k (le_of_lt hk))
      have hwk1_lt : 2 * (k + 1) < (blpHalveArs J.size).length := by omega
      have hwk1_ar : (blpSuperBlockSpec.blockArs J).getD (2 * (k + 1)) 0 = (2 : ℕ+).val :=
        (blpSuperBlockSpec.blockArs_getD_glob J hwk1_lt).trans (hget.1 (k + 1) hk1)
      obtain ⟨rwk, hrwk⟩ := Quotient.exists_rep
        (blpSuperBlockSpec.valAt J a (2 * k) (blpSuperBlockSpec.glob_lt J hwk_lt) (n := 2) hwk_ar)
      obtain ⟨i, hi⟩ := ih (le_of_lt hk) rwk hrwk
      obtain ⟨rz, hrz⟩ := Quotient.exists_rep
        (blpSuperBlockSpec.valAt J a (2 * k + 1) (blpSuperBlockSpec.glob_lt J hzk_lt) (n :=
          3) hzk_ar)
      have hEqSw := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((2 * k + 1, 2 * k + 1), [1, 0, 2]))
        (blpSuperBlockSpec.mem_blockEqs_glob J (by
          simp only [blpSuperBlockSpec, blpHalveEqs, List.mem_append, List.mem_flatMap,
            List.mem_range, List.mem_cons]
          exact Or.inr ⟨k, hk, Or.inl rfl⟩)) (n₁ := 3) (n₂ := 3) hzk_ar hzk_ar
      have hEqSum := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((2 * k, 2 * k + 1), [0, 0, 1]))
        (blpSuperBlockSpec.mem_blockEqs_glob J (by
          simp only [blpSuperBlockSpec, blpHalveEqs, List.mem_append, List.mem_flatMap,
            List.mem_range, List.mem_cons]
          exact Or.inr ⟨k, hk, Or.inr (Or.inl rfl)⟩)) (n₁ := 2) (n₂ := 3) hwk_ar hzk_ar
      have hEqHalf := blpSuperBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((2 * k + 2, 2 * k + 1), [0, 1, 1]))
        (blpSuperBlockSpec.mem_blockEqs_glob J (by
          simp only [blpSuperBlockSpec, blpHalveEqs, List.mem_append, List.mem_flatMap,
            List.mem_range, List.mem_cons]
          exact Or.inr ⟨k, hk, Or.inr (Or.inr (Or.inl rfl))⟩)) (n₁ := 2) (n₂ := 3)
        (by simpa [show 2 * k + 2 = 2 * (k + 1) by omega] using hwk1_ar) hzk_ar
      -- Symmetry of rz: rz.val 0 = rz.val 1
      have hrz01 : rz.val 0 = rz.val 1 := by
        let πsw : Fin (3 : ℕ+) → Fin (3 : ℕ+) := ![1, 0, 2]
        have hm : rawMinorMap (n₁ := 3) (n₂ := 3) [1, 0, 2] (by decide)
            (fun y hy => by change y < 3; simp at hy; omega) = πsw := by
          funext j; fin_cases j <;> rfl
        dsimp only at hEqSw; rw [hm, ← hrz] at hEqSw
        have hdeq : descEquiv blpSuperDesc rz (blpMinion.minor rz πsw) :=
          (quotMk_eq_iff blpSuperDesc).mp hEqSw
        have hlt := (descEquiv_blpSuper_facts hdeq).2.2 0 1 (by decide)
        have h0 : (blpMinion.minor rz πsw).val 0 = rz.val 1 := by
          erw [blpMinion_minor_val]
          have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => πsw j = 0) = {1} := by
            ext j; fin_cases j <;> decide
          rw [hf, Finset.sum_singleton]
        have h1 : (blpMinion.minor rz πsw).val 1 = rz.val 0 := by
          erw [blpMinion_minor_val]
          have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => πsw j = 1) = {0} := by
            ext j; fin_cases j <;> decide
          rw [hf, Finset.sum_singleton]
        rw [h0, h1] at hlt
        rcases lt_trichotomy (rz.val 0) (rz.val 1) with ha | hb | hc
        · exact (lt_asymm ha (hlt.mp ha)).elim
        · exact hb
        · exact (lt_asymm hc (hlt.mpr hc)).elim
      -- Sum: rz.val 0 + rz.val 1 = 1 / 2^m for some m
      let π001 : Fin (3 : ℕ+) → Fin (2 : ℕ+) := ![0, 0, 1]
      have hmS : rawMinorMap (n₁ := 2) (n₂ := 3) [0, 0, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) = π001 := by
        funext j; fin_cases j <;> rfl
      dsimp only at hEqSum; rw [hmS, ← hrwk, ← hrz] at hEqSum
      have hdeqS : descEquiv blpSuperDesc rwk (blpMinion.minor rz π001) :=
        (quotMk_eq_iff blpSuperDesc).mp hEqSum
      obtain ⟨m, hm⟩ := ((descEquiv_blpSuper_facts hdeqS).1 0).mp ⟨i, hi⟩
      have hsumZ : (blpMinion.minor rz π001).val 0 = rz.val 0 + rz.val 1 := by
        erw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => π001 j = 0) = {0, 1} := by
          ext j; fin_cases j <;> decide
        rw [hf, Finset.sum_pair (by decide)]
      rw [hsumZ, ← hrz01] at hm
      have hrz0 : rz.val 0 = 1 / (2 : ℚ) ^ (m + 1) := by
        rw [pow_succ]; linarith [show (1 : ℚ) / ((2 : ℚ) ^ m * 2) = (1 / (2 : ℚ) ^ m) / 2 by ring]
      -- Transfer to w_{k+1} via [0, 1, 1]
      have hmH : rawMinorMap (n₁ := 2) (n₂ := 3) [0, 1, 1] (by decide)
          (fun y hy => by change y < 2; simp at hy; omega) =
          projCoord2 0 := by funext j; fin_cases j <;> rfl
      have hEqHalf' : blpSuperBlockSpec.valAt J a (2 * (k + 1))
          (blpSuperBlockSpec.glob_lt J hwk1_lt) (n := 2) hwk1_ar =
          (quotMinion blpSuperDesc).minor ((quotMk blpSuperDesc).toFun rz) (projCoord2 0) := by
        dsimp only at hEqHalf; rw [hmH, ← hrz] at hEqHalf
        have hidx : 2 * k + 2 = 2 * (k + 1) := by omega
        have hveq : ∀ {i₁ i₂ : ℕ} (hi : i₁ = i₂) (h1 : i₁ < (blpSuperBlockSpec.blockArs J).length)
            (h2 : i₂ < (blpSuperBlockSpec.blockArs J).length)
            (ha1 : (blpSuperBlockSpec.blockArs J).getD i₁ 0 = 2)
            (ha2 : (blpSuperBlockSpec.blockArs J).getD i₂ 0 = 2),
            blpSuperBlockSpec.valAt J a i₁ h1 (n := 2) ha1 =
              blpSuperBlockSpec.valAt J a i₂ h2 (n := 2) ha2 := fun hi _ _ _ _ => by subst hi; rfl
        exact (hveq hidx.symm _ _ _ _).trans hEqHalf
      have hdeqH : descEquiv blpSuperDesc r (blpMinion.minor rz (projCoord2 0)) :=
        (quotMk_eq_iff blpSuperDesc).mp (hr.trans hEqHalf')
      exact ((descEquiv_blpSuper_facts hdeqH).1 0).mpr
        ⟨m + 1, (blp_minor_projCoord2_val0 rz 0).trans hrz0⟩
  exact hWk (4 * J.size + 7) le_rfl

end BLPSuperGrid

end Papers.arxiv_2504_04639
