module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Kumar Gupta, Sourav Sarkar, Samir
   Shukla, "On the Vietoris-Rips Complexes of Integer Lattices", arXiv:2511.04238 (v1),
   https://arxiv.org/abs/2511.04238v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Grid Boxes, Anti-Lexicographic Order, and Coordinate Shift Operators

Foundational integer-lattice carriers, order structures, and coordinate operators for
`arXiv:2511.04238 (v1)` (*On the Vietoris-Rips Complexes of Integer Lattices*), proved under
standard Lean axioms:
- Finite grid boxes `gridBoxSet` / `gridBoxFinset`, unit hypercube `cubeSet`, coordinatewise box
  clamping `clampIcc`, integer sign `intSgn`, and coordinate shrink operator `shrinkTowardZero`
  ($\lambda^{[x; S]}$).
- Anti-lexicographic order `antiLexLt`, `antiLexLe`, and `LinearOrder` wrapper `AntiLex`.
- Half-scale functions `halfFloor` ($\lfloor r / 2 \rfloor$) and `halfCeil`
  ($\lceil r / 2 \rceil$), signed coordinates `SignedCoord` ($[n]^{\pm}$), shifts `shiftOne`,
  `shiftPair`, `shiftSignedSet`, `shiftStep`, and unit neighborhoods `openGridNbhd` /
  `closedGridNbhd`.

## Main declarations
- `Papers.arxiv_2511_04238.gridBoxSet`, `Papers.arxiv_2511_04238.gridBoxFinset`,
  `Papers.arxiv_2511_04238.cubeSet`, `Papers.arxiv_2511_04238.clampIcc`.
- `Papers.arxiv_2511_04238.intSgn`, `Papers.arxiv_2511_04238.shrinkTowardZero`.
- `Papers.arxiv_2511_04238.antiLexLt`, `Papers.arxiv_2511_04238.antiLexLe`,
  `Papers.arxiv_2511_04238.AntiLex`, `Papers.arxiv_2511_04238.instLinearOrderAntiLex`.
- `Papers.arxiv_2511_04238.halfFloor`, `Papers.arxiv_2511_04238.halfCeil`,
  `Papers.arxiv_2511_04238.SignedCoord`, `Papers.arxiv_2511_04238.shiftOne`,
  `Papers.arxiv_2511_04238.shiftPair`, `Papers.arxiv_2511_04238.shiftSignedSet`,
  `Papers.arxiv_2511_04238.shiftStep`, `Papers.arxiv_2511_04238.openGridNbhd`,
  `Papers.arxiv_2511_04238.closedGridNbhd`.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  `\label{Preliminaries}` (L299–301), `\label{sec:vr1}` (L333–366), `\label{sec:vr2}`
  (L1064–1115), `\label{prop:retract}` (L1581–1589).
-/

public section

namespace Papers.arxiv_2511_04238

open Set Combinatorics.Grid SimpleGraph

/-! ### 1. Finite Boxes, Clamping, Sign Function, and Coordinate Shrink Operator -/

/-- Coordinatewise finite integer box $\{0, \dots, m\}^n \subseteq \mathbb{Z}^n$. -/
def gridBoxSet (n m : ℕ) : Set (Fin n → ℤ) := Set.Icc 0 (fun _ ↦ (m : ℤ))
lemma gridBoxSet_def (n m : ℕ) : gridBoxSet n m = Set.Icc 0 (fun _ ↦ (m : ℤ)) := by rfl
@[simp, grind =] theorem mem_gridBoxSet_iff {n m : ℕ} {x : Fin n → ℤ} :
    x ∈ gridBoxSet n m ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ (m : ℤ) := by
  rw [gridBoxSet_def, Set.mem_Icc]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- The origin belongs to `gridBoxSet n m`. -/
theorem zero_mem_gridBoxSet (n m : ℕ) : (0 : Fin n → ℤ) ∈ gridBoxSet n m :=
  mem_gridBoxSet_iff.mpr fun _ ↦ ⟨le_rfl, Nat.cast_nonneg m⟩

/-- The all-`m` corner belongs to `gridBoxSet n m`. -/
theorem top_mem_gridBoxSet (n m : ℕ) : (fun _ : Fin n ↦ (m : ℤ)) ∈ gridBoxSet n m :=
  mem_gridBoxSet_iff.mpr fun _ ↦ ⟨Nat.cast_nonneg m, le_rfl⟩

/-- Explicit `Finset` enumerating `{0, \dots, m}^n`. -/
def gridBoxFinset (n m : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (0 : ℤ) (m : ℤ)
lemma gridBoxFinset_def (n m : ℕ) :
    gridBoxFinset n m = Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (0 : ℤ) (m : ℤ) := by rfl
@[simp, grind =] theorem mem_gridBoxFinset_iff {n m : ℕ} {x : Fin n → ℤ} :
    x ∈ gridBoxFinset n m ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ (m : ℤ) := by simp [gridBoxFinset_def]
@[simp] theorem coe_gridBoxFinset (n m : ℕ) :
    (gridBoxFinset n m : Set (Fin n → ℤ)) = gridBoxSet n m := by ext x; simp
@[simp] theorem card_gridBoxFinset (n m : ℕ) : (gridBoxFinset n m).card = (m + 1) ^ n := by
  rw [gridBoxFinset_def, Fintype.card_piFinset_const, Int.card_Icc]; simp

/-- Finiteness of `gridBoxSet n m`. -/
theorem finite_gridBoxSet (n m : ℕ) : (gridBoxSet n m).Finite := by
  rw [← coe_gridBoxFinset]; exact Finset.finite_toSet _

/-- Canonical `Fintype` instance on `gridBoxSet n m`. -/
instance instFintypeGridBoxSet (n m : ℕ) : Fintype (gridBoxSet n m) :=
  Fintype.ofFinset (gridBoxFinset n m) fun x ↦ by rw [mem_gridBoxFinset_iff, mem_gridBoxSet_iff]

/-- Cardinality of `gridBoxSet n m`. -/
theorem card_gridBoxSet (n m : ℕ) : Fintype.card (gridBoxSet n m) = (m + 1) ^ n := by
  rw [Fintype.card_ofFinset, card_gridBoxFinset]

/-- The unit hypercube $\{0, 1\}^n \subseteq \mathbb{Z}^n$. -/
abbrev cubeSet (n : ℕ) : Set (Fin n → ℤ) := gridBoxSet n 1
lemma cubeSet_def (n : ℕ) : cubeSet n = gridBoxSet n 1 := by rfl

/-- Coordinatewise `{0, 1}` characterization of `cubeSet n`. -/
theorem mem_cubeSet_iff_eq_zero_or_one {n : ℕ} {x : Fin n → ℤ} :
    x ∈ cubeSet n ↔ ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  rw [mem_gridBoxSet_iff]; exact forall_congr' fun _ ↦ by omega

/-- Coordinatewise clamping of $x \in \mathbb{Z}^n$ into the integer box $[a, b]$. -/
def clampIcc {n : ℕ} (a b x : Fin n → ℤ) : Fin n → ℤ := fun i ↦ min (b i) (max (a i) (x i))
theorem clampIcc_def {n : ℕ} (a b x : Fin n → ℤ) :
    clampIcc a b x = fun i ↦ min (b i) (max (a i) (x i)) := by rfl
@[simp, grind =] theorem clampIcc_apply {n : ℕ} (a b x : Fin n → ℤ) (i : Fin n) :
    clampIcc a b x i = min (b i) (max (a i) (x i)) := by rfl

/-- Whenever `a ≤ b`, `clampIcc a b x` lies in `Set.Icc a b`. -/
theorem clampIcc_mem_Icc {n : ℕ} {a b : Fin n → ℤ} (hab : a ≤ b) (x : Fin n → ℤ) :
    clampIcc a b x ∈ Set.Icc a b := by
  refine ⟨fun i ↦ ?_, fun i ↦ min_le_left _ _⟩
  have := hab i; simp only [clampIcc_apply, min_def, max_def]; split_ifs <;> omega

/-- `clampIcc a b` fixes every point of `Set.Icc a b`. -/
theorem clampIcc_eq_self_of_mem_Icc {n : ℕ} {a b x : Fin n → ℤ} (hx : x ∈ Set.Icc a b) :
    clampIcc a b x = x := by
  ext i; rw [clampIcc_apply, max_eq_right (hx.1 i), min_eq_right (hx.2 i)]

/-- Clamping into `[a₂, b₂]` followed by `[a₁, b₁] ⊆ [a₂, b₂]` equals clamping into `[a₁, b₁]`. -/
theorem clampIcc_idem_of_subset {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n → ℤ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    (hab₁ : a₁ ≤ b₁) (x : Fin n → ℤ) :
    clampIcc a₁ b₁ (clampIcc a₂ b₂ x) = clampIcc a₁ b₁ x := by
  ext i; simp only [clampIcc_apply, max_min_distrib_left, max_eq_right ((hab₁ i).trans (hb i)),
    ← max_assoc, max_eq_left (ha i), ← min_assoc, min_eq_left (hb i)]

/-- Coordinatewise clamping `clampIcc a b` is `1`-Lipschitz with respect to `intL1Dist`. -/
theorem intL1Dist_clampIcc_le {n : ℕ} (a b x y : Fin n → ℤ) :
    intL1Dist (clampIcc a b x) (clampIcc a b y) ≤ intL1Dist x y := by
  rw [intL1Dist_def, intL1Dist_def, intL1Norm_def, intL1Norm_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply, clampIcc_apply, min_def, max_def]; split_ifs <;> omega

/-- Integer sign function (`1` for `a > 0`, `-1` for `a < 0`, `0` for `a = 0`). -/
def intSgn (a : ℤ) : ℤ := if 0 < a then 1 else if a < 0 then -1 else 0
lemma intSgn_def (a : ℤ) : intSgn a = if 0 < a then 1 else if a < 0 then -1 else 0 := by rfl
@[simp] theorem intSgn_zero : intSgn 0 = 0 := by rw [intSgn_def]; simp

/-- `intSgn a = 1` for `0 < a`. -/
theorem intSgn_of_pos {a : ℤ} (ha : 0 < a) : intSgn a = 1 := by rw [intSgn_def]; simp [ha]

/-- `intSgn a = -1` for `a < 0`. -/
theorem intSgn_of_neg {a : ℤ} (ha : a < 0) : intSgn a = -1 := by
  rw [intSgn_def]; split_ifs <;> omega

@[simp, grind =] theorem intSgn_eq_zero_iff {a : ℤ} : intSgn a = 0 ↔ a = 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [intSgn_of_neg ha]; omega
  · simp
  · rw [intSgn_of_pos ha]; omega
@[simp, grind =] theorem intSgn_eq_one_iff {a : ℤ} : intSgn a = 1 ↔ 0 < a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [intSgn_of_neg ha]; omega
  · simp
  · rw [intSgn_of_pos ha]; omega
@[simp, grind =] theorem intSgn_eq_neg_one_iff {a : ℤ} : intSgn a = -1 ↔ a < 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [intSgn_of_neg ha]; omega
  · simp
  · rw [intSgn_of_pos ha]; omega

/-- Oddness of `intSgn`. -/
theorem intSgn_neg (a : ℤ) : intSgn (-a) = -intSgn a := by
  rw [intSgn_def, intSgn_def]; split_ifs <;> omega

/-- Multiplicativity of `intSgn`. -/
theorem intSgn_mul (a b : ℤ) : intSgn (a * b) = intSgn a * intSgn b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [intSgn_of_pos (mul_pos_of_neg_of_neg ha hb), intSgn_of_neg ha, intSgn_of_neg hb]; norm_num
  · simp
  · rw [intSgn_of_neg (mul_neg_of_neg_of_pos ha hb), intSgn_of_neg ha, intSgn_of_pos hb]; norm_num
  · simp
  · simp
  · simp
  · rw [intSgn_of_neg (mul_neg_of_pos_of_neg ha hb), intSgn_of_pos ha, intSgn_of_neg hb]; norm_num
  · simp
  · rw [intSgn_of_pos (mul_pos ha hb), intSgn_of_pos ha, intSgn_of_pos hb]; norm_num

/-- Two integers with positive product have equal sign. -/
theorem intSgn_eq_of_mul_pos {a b : ℤ} (h : 0 < a * b) : intSgn a = intSgn b := by
  rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [intSgn_of_pos ha, intSgn_of_pos hb]
  · rw [intSgn_of_neg ha, intSgn_of_neg hb]

/-- Characterization of `intSgn (a * b) = 1`. -/
theorem intSgn_mul_eq_one_iff {a b : ℤ} :
    intSgn (a * b) = 1 ↔ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
  rw [intSgn_eq_one_iff, mul_pos_iff]

/-- Characterization of `intSgn (a * b) = -1`. -/
theorem intSgn_mul_eq_neg_one_iff {a b : ℤ} :
    intSgn (a * b) = -1 ↔ (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
  rw [intSgn_eq_neg_one_iff, mul_neg_iff]

/-- Coordinate shrink operator $\lambda^{[x; S]}$ moving each coordinate $j \in S$ of
$x \in \mathbb{Z}^n$ one unit toward $0$. -/
def shrinkTowardZero {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) : Fin n → ℤ :=
  fun j ↦ if j ∈ S then (if 0 < x j then x j - 1 else if x j < 0 then x j + 1 else x j) else x j
lemma shrinkTowardZero_def {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) :
    shrinkTowardZero x S = fun j ↦
      if j ∈ S then (if 0 < x j then x j - 1 else if x j < 0 then x j + 1 else x j) else x j := by
  rfl
@[simp, grind =] theorem shrinkTowardZero_apply {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n))
    (j : Fin n) : shrinkTowardZero x S j =
      if j ∈ S then (if 0 < x j then x j - 1 else if x j < 0 then x j + 1 else x j) else x j := by
  rfl

/-- Representation of `shrinkTowardZero` via `intSgn`. -/
theorem shrinkTowardZero_apply_eq_sub_intSgn {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n))
    (j : Fin n) : shrinkTowardZero x S j = if j ∈ S then x j - intSgn (x j) else x j := by
  rw [shrinkTowardZero_apply, intSgn_def]; split_ifs <;> omega

/-- Outside `S`, `shrinkTowardZero x S` agrees with `x`. -/
theorem shrinkTowardZero_apply_of_notMem {n : ℕ} (x : Fin n → ℤ) {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ S) : shrinkTowardZero x S j = x j := by simp [hj]

/-- At `j ∈ S` with `0 < x j`, `shrinkTowardZero x S j = x j - 1`. -/
theorem shrinkTowardZero_apply_of_mem_pos {n : ℕ} {x : Fin n → ℤ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ S) (hx : 0 < x j) : shrinkTowardZero x S j = x j - 1 := by simp [hj, hx]

/-- At `j ∈ S` with `x j < 0`, `shrinkTowardZero x S j = x j + 1`. -/
theorem shrinkTowardZero_apply_of_mem_neg {n : ℕ} {x : Fin n → ℤ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ S) (hx : x j < 0) : shrinkTowardZero x S j = x j + 1 := by
  rw [shrinkTowardZero_apply]; split_ifs <;> omega

/-- At `j` with `x j = 0`, `shrinkTowardZero x S j = 0`. -/
theorem shrinkTowardZero_apply_of_eq_zero {n : ℕ} {x : Fin n → ℤ} (S : Finset (Fin n)) {j : Fin n}
    (hx : x j = 0) : shrinkTowardZero x S j = 0 := by simp [hx]

@[simp] theorem shrinkTowardZero_empty {n : ℕ} (x : Fin n → ℤ) :
    shrinkTowardZero x ∅ = x := by ext j; simp
@[simp] theorem shrinkTowardZero_zero {n : ℕ} (S : Finset (Fin n)) :
    shrinkTowardZero (0 : Fin n → ℤ) S = 0 := by ext j; simp

/-- `natAbs` coordinate formula for `shrinkTowardZero`. -/
theorem natAbs_shrinkTowardZero_apply {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) (j : Fin n) :
    (shrinkTowardZero x S j).natAbs =
      if j ∈ S ∧ x j ≠ 0 then (x j).natAbs - 1 else (x j).natAbs := by
  by_cases hj : j ∈ S <;> rcases lt_trichotomy (x j) 0 with hx | hx | hx
  · simp [hj, hx, not_lt_of_gt hx, hx.ne]; omega
  · simp [hx]
  · simp [hj, hx, hx.ne']; omega
  · simp [hj]
  · simp [hj]
  · simp [hj]

/-- Absolute-value coordinate formula for `shrinkTowardZero`. -/
theorem abs_shrinkTowardZero_apply {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) (j : Fin n) :
    |shrinkTowardZero x S j| = if j ∈ S ∧ x j ≠ 0 then |x j| - 1 else |x j| := by
  simp only [← Int.natCast_natAbs, natAbs_shrinkTowardZero_apply]; split_ifs with h
  · have := Int.natAbs_pos.mpr h.2; omega
  · rfl

/-- `shrinkTowardZero` never increases coordinate `natAbs`. -/
theorem natAbs_shrinkTowardZero_le {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) (j : Fin n) :
    (shrinkTowardZero x S j).natAbs ≤ (x j).natAbs := by
  rw [natAbs_shrinkTowardZero_apply]; split_ifs <;> omega

/-- `shrinkTowardZero` never increases coordinate absolute values. -/
theorem abs_shrinkTowardZero_le {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) (j : Fin n) :
    |shrinkTowardZero x S j| ≤ |x j| := by
  simp only [← Int.natCast_natAbs]; exact_mod_cast natAbs_shrinkTowardZero_le x S j

/-- Manhattan distance between `x` and `shrinkTowardZero x S`. -/
theorem intL1Dist_shrinkTowardZero_self {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) :
    intL1Dist x (shrinkTowardZero x S) = (S.filter fun j ↦ x j ≠ 0).card := by
  rw [intL1Dist_def, intL1Norm_def]; simp only [Pi.sub_apply]
  have hterm : ∀ j : Fin n, (x j - shrinkTowardZero x S j).natAbs =
      if j ∈ S.filter (fun i ↦ x i ≠ 0) then 1 else 0 := fun j ↦ by
    by_cases hj : j ∈ S <;> rcases lt_trichotomy (x j) 0 with hx | hx | hx
    · simp [hj, hx, not_lt_of_gt hx, hx.ne]
    · simp [hx]
    · simp [hj, hx, hx.ne']
    · simp [hj]
    · simp [hj]
    · simp [hj]
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

/-- Additive $\ell_1$-norm decomposition for `shrinkTowardZero`. -/
theorem intL1Norm_shrinkTowardZero_add_card {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) :
    intL1Norm (shrinkTowardZero x S) + (S.filter fun j ↦ x j ≠ 0).card = intL1Norm x := by
  have hcard :
      (S.filter fun j ↦ x j ≠ 0).card = ∑ j : Fin n, if j ∈ S ∧ x j ≠ 0 then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext j; simp
  rw [intL1Norm_def, intL1Norm_def, hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [natAbs_shrinkTowardZero_apply]; split_ifs with h
  · have := Int.natAbs_pos.mpr h.2; omega
  · omega

/-- $\ell_1$-norm formula for `shrinkTowardZero x S`. -/
theorem intL1Norm_shrinkTowardZero {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) :
    intL1Norm (shrinkTowardZero x S) = intL1Norm x - (S.filter fun j ↦ x j ≠ 0).card := by
  have := intL1Norm_shrinkTowardZero_add_card x S; omega

/-- `shrinkTowardZero` never increases `intL1Norm`. -/
theorem intL1Norm_shrinkTowardZero_le {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) :
    intL1Norm (shrinkTowardZero x S) ≤ intL1Norm x := by
  have := intL1Norm_shrinkTowardZero_add_card x S; omega

/-- Shifted-box convexity preservation for `shrinkTowardZero`. -/
theorem shrinkTowardZero_add_mem_gridBoxSet {n m : ℕ} {x δ : Fin n → ℤ} (S : Finset (Fin n))
    (hδ : δ ∈ gridBoxSet n m) (hxδ : x + δ ∈ gridBoxSet n m) :
    shrinkTowardZero x S + δ ∈ gridBoxSet n m := by
  rw [mem_gridBoxSet_iff] at hδ hxδ ⊢
  intro j; have := hδ j; have hxδj := hxδ j
  simp only [Pi.add_apply, shrinkTowardZero_apply] at hxδj ⊢; split_ifs <;> omega

/-! ### 2. Anti-Lexicographic Order and `AntiLex` Linear Order -/

/-- Strict anti-lexicographic order $x \prec y$ on $\mathbb{Z}^n$. -/
def antiLexLt {n : ℕ} (x y : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, x i < y i ∧ ∀ j : Fin n, i < j → x j = y j

lemma antiLexLt_def {n : ℕ} (x y : Fin n → ℤ) :
    antiLexLt x y = (∃ i : Fin n, x i < y i ∧ ∀ j : Fin n, i < j → x j = y j) := by rfl

theorem antiLexLt_iff {n : ℕ} {x y : Fin n → ℤ} :
    antiLexLt x y ↔ ∃ i : Fin n, x i < y i ∧ ∀ j : Fin n, i < j → x j = y j := by rfl

/-- Reflexive anti-lexicographic order $x \preceq y$ on $\mathbb{Z}^n$. -/
def antiLexLe {n : ℕ} (x y : Fin n → ℤ) : Prop := x = y ∨ antiLexLt x y

lemma antiLexLe_def {n : ℕ} (x y : Fin n → ℤ) : antiLexLe x y = (x = y ∨ antiLexLt x y) := by rfl

theorem antiLexLe_iff {n : ℕ} {x y : Fin n → ℤ} : antiLexLe x y ↔ x = y ∨ antiLexLt x y := by rfl

@[simp] theorem antiLexLt_irrefl {n : ℕ} (x : Fin n → ℤ) : ¬ antiLexLt x x := by
  rw [antiLexLt_iff]; rintro ⟨i, hi, _⟩; exact lt_irrefl (x i) hi

@[simp] theorem antiLexLe_refl {n : ℕ} (x : Fin n → ℤ) : antiLexLe x x :=
  antiLexLe_iff.mpr (Or.inl rfl)

/-- Strict anti-lexicographic inequality implies inequality. -/
theorem antiLexLt.ne {n : ℕ} {x y : Fin n → ℤ} (h : antiLexLt x y) : x ≠ y := by
  rintro rfl; exact antiLexLt_irrefl x h

/-- Asymmetry of `antiLexLt`. -/
theorem antiLexLt.asymm {n : ℕ} {x y : Fin n → ℤ} (h : antiLexLt x y) : ¬ antiLexLt y x := by
  obtain ⟨i, hi, hgt⟩ := antiLexLt_iff.mp h; intro hyx
  obtain ⟨k, hk, hgtk⟩ := antiLexLt_iff.mp hyx
  rcases lt_trichotomy i k with hik | rfl | hki
  · have := hgt k hik; omega
  · omega
  · have := hgtk i hki; omega

/-- Transitivity of `antiLexLt`. -/
theorem antiLexLt.trans {n : ℕ} {x y z : Fin n → ℤ} (hxy : antiLexLt x y) (hyz : antiLexLt y z) :
    antiLexLt x z := by
  obtain ⟨i₁, hi₁, hgt₁⟩ := antiLexLt_iff.mp hxy; obtain ⟨i₂, hi₂, hgt₂⟩ := antiLexLt_iff.mp hyz
  rw [antiLexLt_iff]; rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact ⟨i₂, (hgt₁ i₂ hlt).symm ▸ hi₂, fun j hj ↦ (hgt₁ j (hlt.trans hj)).trans (hgt₂ j hj)⟩
  · exact ⟨i₁, hi₁.trans hi₂, fun j hj ↦ (hgt₁ j hj).trans (hgt₂ j hj)⟩
  · exact ⟨i₁, (hgt₂ i₁ hgt) ▸ hi₁, fun j hj ↦ (hgt₁ j hj).trans (hgt₂ j (hgt.trans hj))⟩

/-- Trichotomy of `antiLexLt`. -/
theorem antiLexLt_trichotomy {n : ℕ} (x y : Fin n → ℤ) :
    antiLexLt x y ∨ x = y ∨ antiLexLt y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · let D : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ y i
    have hDne : D.Nonempty := by
      by_contra hEmpty; apply hxy; ext i; by_contra hne
      exact hEmpty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
    let m : Fin n := D.max' hDne
    have hm_ne : x m ≠ y m := (Finset.mem_filter.mp (Finset.max'_mem D hDne)).2
    have hgt : ∀ j : Fin n, m < j → x j = y j := fun j hj ↦ by
      by_contra hne
      exact hj.not_ge (Finset.le_max' D j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
    exact (lt_or_gt_of_ne hm_ne).elim (fun h ↦ Or.inl (antiLexLt_iff.mpr ⟨m, h, hgt⟩))
      fun h ↦ Or.inr (Or.inr (antiLexLt_iff.mpr ⟨m, h, fun j hj ↦ (hgt j hj).symm⟩))

/-- Transitivity of `antiLexLe`. -/
theorem antiLexLe.trans {n : ℕ} {x y z : Fin n → ℤ} (hxy : antiLexLe x y) (hyz : antiLexLe y z) :
    antiLexLe x z := by
  rw [antiLexLe_iff] at hxy hyz ⊢
  exact hxy.elim (fun h ↦ h ▸ hyz) fun h₁ ↦ hyz.elim (fun h ↦ Or.inr (h ▸ h₁))
    fun h₂ ↦ Or.inr (h₁.trans h₂)

/-- Antisymmetry of `antiLexLe`. -/
theorem antiLexLe.antisymm {n : ℕ} {x y : Fin n → ℤ} (hxy : antiLexLe x y) (hyx : antiLexLe y x) :
    x = y := by
  rw [antiLexLe_iff] at hxy hyx
  exact hxy.elim id fun h₁ ↦ hyx.elim Eq.symm fun h₂ ↦ (h₁.asymm h₂).elim

/-- Totality of `antiLexLe`. -/
theorem antiLexLe_total {n : ℕ} (x y : Fin n → ℤ) : antiLexLe x y ∨ antiLexLe y x :=
  (antiLexLt_trichotomy x y).elim (fun h ↦ Or.inl (antiLexLe_iff.mpr (Or.inr h)))
    fun h ↦ h.elim (fun hEq ↦ Or.inl (hEq ▸ antiLexLe_refl x))
      fun hgt ↦ Or.inr (antiLexLe_iff.mpr (Or.inr hgt))

/-- `antiLexLe x y ∧ x ≠ y` holds iff `antiLexLt x y`. -/
theorem antiLexLe_and_ne_iff {n : ℕ} {x y : Fin n → ℤ} :
    antiLexLe x y ∧ x ≠ y ↔ antiLexLt x y := by
  rw [antiLexLe_iff]; exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h.ne⟩⟩

/-- Decidability of `antiLexLt`. -/
instance instDecidableRelAntiLexLt (n : ℕ) : DecidableRel (@antiLexLt n) :=
  fun _ _ ↦ decidable_of_iff _ antiLexLt_iff.symm

/-- Decidability of `antiLexLe`. -/
instance instDecidableRelAntiLexLe (n : ℕ) : DecidableRel (@antiLexLe n) :=
  fun _ _ ↦ decidable_of_iff _ antiLexLe_iff.symm

@[simp, grind =] theorem antiLexLt_add_right {n : ℕ} (x y δ : Fin n → ℤ) :
    antiLexLt (x + δ) (y + δ) ↔ antiLexLt x y := by
  simp only [antiLexLt_iff, Pi.add_apply, add_lt_add_iff_right, add_left_inj]

@[simp, grind =] theorem antiLexLt_add_left {n : ℕ} (δ x y : Fin n → ℤ) :
    antiLexLt (δ + x) (δ + y) ↔ antiLexLt x y := by
  simp only [antiLexLt_iff, Pi.add_apply, add_lt_add_iff_left, add_right_inj]

@[simp, grind =] theorem antiLexLt_sub_right {n : ℕ} (x y δ : Fin n → ℤ) :
    antiLexLt (x - δ) (y - δ) ↔ antiLexLt x y := by
  simp only [antiLexLt_iff, Pi.sub_apply, sub_lt_sub_iff_right, sub_left_inj]

@[simp, grind =] theorem antiLexLe_add_right {n : ℕ} (x y δ : Fin n → ℤ) :
    antiLexLe (x + δ) (y + δ) ↔ antiLexLe x y := by
  rw [antiLexLe_iff, antiLexLe_iff, add_left_inj, antiLexLt_add_right]

@[simp, grind =] theorem antiLexLe_sub_right {n : ℕ} (x y δ : Fin n → ℤ) :
    antiLexLe (x - δ) (y - δ) ↔ antiLexLe x y := by
  rw [antiLexLe_iff, antiLexLe_iff, sub_left_inj, antiLexLt_sub_right]

/-- `antiLexLt 0 (x - δ)` holds iff `antiLexLt δ x`. -/
theorem antiLexLt_zero_sub_iff {n : ℕ} {x δ : Fin n → ℤ} :
    antiLexLt 0 (x - δ) ↔ antiLexLt δ x := by
  rw [← antiLexLt_add_right _ _ δ, zero_add, sub_add_cancel]

/-- `antiLexLe 0 (x - δ)` holds iff `antiLexLe δ x`. -/
theorem antiLexLe_zero_sub_iff {n : ℕ} {x δ : Fin n → ℤ} :
    antiLexLe 0 (x - δ) ↔ antiLexLe δ x := by
  rw [← antiLexLe_add_right _ _ δ, zero_add, sub_add_cancel]

/-- Characterization of `antiLexLt 0 x`. -/
theorem antiLexLt_zero_iff {n : ℕ} {x : Fin n → ℤ} :
    antiLexLt 0 x ↔ ∃ i : Fin n, 0 < x i ∧ ∀ j : Fin n, i < j → x j = 0 := by
  simp only [antiLexLt_iff, Pi.zero_apply]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ eq_comm

/-- If `0 ≺ x` and `n > 0`, the top coordinate `x (n - 1)` is nonnegative. -/
theorem last_coord_nonneg_of_antiLexLt_zero {n : ℕ} {x : Fin n → ℤ} (hx : antiLexLt 0 x)
    (hn : 0 < n) : 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  obtain ⟨i, hi, hgt⟩ := antiLexLt_zero_iff.mp hx
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  rcases lt_or_eq_of_le (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2) : i ≤ last) with hlt | rfl
  · rw [hgt last hlt]
  · exact hi.le

/-- If `0 ≺ x`, `x i ≠ 0`, and `x j = 0` for all `j > i`, then `0 < x i`. -/
theorem pos_of_antiLexLt_zero_of_forall_gt_eq_zero {n : ℕ} {x : Fin n → ℤ} (hx : antiLexLt 0 x)
    {i : Fin n} (hi : x i ≠ 0) (hgt : ∀ j : Fin n, i < j → x j = 0) : 0 < x i := by
  obtain ⟨k, hk, hgtk⟩ := antiLexLt_zero_iff.mp hx
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact absurd (hgt k hik) hk.ne'
  · exact hk
  · exact absurd (hgtk i hki) hi

/-- If `0 ≺ x` and coordinate `i` carries all of `intL1Norm x`, then `0 < x i` and `x j = 0` for
`j ≠ i`. -/
theorem pos_and_eq_zero_of_antiLexLt_zero_of_natAbs_eq_intL1Norm {n : ℕ} {x : Fin n → ℤ}
    (hx : antiLexLt 0 x) {i : Fin n} (hi : (x i).natAbs = intL1Norm x) :
    0 < x i ∧ ∀ j : Fin n, j ≠ i → x j = 0 := by
  have hzero : ∀ j : Fin n, j ≠ i → x j = 0 := fun j hji ↦ by
    have hsum := intL1Norm_def x
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (x k).natAbs) (Finset.mem_univ i),
      ← hi] at hsum
    have hrest : ∑ k ∈ Finset.univ.erase i, (x k).natAbs = 0 := by omega
    exact Int.natAbs_eq_zero.mp
      (Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
  have hne : x i ≠ 0 := fun h0 ↦ hx.ne.symm <| funext fun j ↦
    if hji : j = i then hji ▸ h0 else hzero j hji
  exact ⟨pos_of_antiLexLt_zero_of_forall_gt_eq_zero hx hne fun j hj ↦ hzero j hj.ne', hzero⟩

/-- If `2 ≤ x i` and `x j = 0` for all `j > i`, then `0 ≺ shrinkTowardZero x S`. -/
theorem antiLexLt_zero_shrinkTowardZero_of_two_le {n : ℕ} {x : Fin n → ℤ} (S : Finset (Fin n))
    {i : Fin n} (hi : 2 ≤ x i) (hgt : ∀ j : Fin n, i < j → x j = 0) :
    antiLexLt 0 (shrinkTowardZero x S) := by
  refine antiLexLt_zero_iff.mpr ⟨i, ?_, fun j hj ↦ shrinkTowardZero_apply_of_eq_zero S (hgt j hj)⟩
  rw [shrinkTowardZero_apply]; split_ifs <;> omega

/-- If `0 < x i`, `i ∉ S`, and `x j = 0` for all `j > i`, then `0 ≺ shrinkTowardZero x S`. -/
theorem antiLexLt_zero_shrinkTowardZero_of_notMem {n : ℕ} {x : Fin n → ℤ} {S : Finset (Fin n)}
    {i : Fin n} (hi : 0 < x i) (hnot : i ∉ S) (hgt : ∀ j : Fin n, i < j → x j = 0) :
    antiLexLt 0 (shrinkTowardZero x S) :=
  antiLexLt_zero_iff.mpr ⟨i, by rwa [shrinkTowardZero_apply_of_notMem x hnot],
    fun j hj ↦ shrinkTowardZero_apply_of_eq_zero S (hgt j hj)⟩

/-- Type wrapper around `Fin n → ℤ` equipped with the anti-lexicographic `LinearOrder`. -/
@[ext]
structure AntiLex (n : ℕ) : Type where
  /-- Underlying integer vector of an `AntiLex n` element. -/
  toVec : Fin n → ℤ
  deriving DecidableEq

/-- Canonical equivalence between `Fin n → ℤ` and `AntiLex n`. -/
def AntiLex.ofVec {n : ℕ} : (Fin n → ℤ) ≃ AntiLex n where
  toFun := AntiLex.mk
  invFun := AntiLex.toVec
  left_inv _ := rfl
  right_inv _ := rfl

theorem AntiLex.ofVec_apply {n : ℕ} (x : Fin n → ℤ) : AntiLex.ofVec x = ⟨x⟩ := by rfl

@[simp] theorem AntiLex.toVec_ofVec {n : ℕ} (x : Fin n → ℤ) :
    (AntiLex.ofVec x).toVec = x := by rfl

@[simp] theorem AntiLex.ofVec_toVec {n : ℕ} (a : AntiLex n) :
    AntiLex.ofVec a.toVec = a := by rfl

@[simp] theorem AntiLex.ofVec_symm_apply {n : ℕ} (a : AntiLex n) :
    AntiLex.ofVec.symm a = a.toVec := by rfl

/-- `Inhabited` instance on `AntiLex n`. -/
instance instInhabitedAntiLex (n : ℕ) : Inhabited (AntiLex n) := ⟨⟨0⟩⟩

/-- Anti-lexicographic `LinearOrder` on `AntiLex n`. -/
instance instLinearOrderAntiLex (n : ℕ) : LinearOrder (AntiLex n) where
  le a b := antiLexLe a.toVec b.toVec
  lt a b := antiLexLt a.toVec b.toVec
  le_refl a := antiLexLe_refl a.toVec
  le_trans _ _ _ := antiLexLe.trans
  lt_iff_le_not_ge a b :=
    ⟨fun h ↦ ⟨antiLexLe_iff.mpr (Or.inr h),
        fun hba ↦ (antiLexLe_iff.mp hba).elim (fun heq ↦ h.ne heq.symm) h.asymm⟩,
      fun ⟨hab, hnba⟩ ↦ (antiLexLe_iff.mp hab).resolve_left
        fun heq ↦ hnba (antiLexLe_iff.mpr (Or.inl heq.symm))⟩
  le_antisymm _ _ hab hba := AntiLex.ext (hab.antisymm hba)
  le_total a b := antiLexLe_total a.toVec b.toVec
  toDecidableLE a b := instDecidableRelAntiLexLe n a.toVec b.toVec
  toDecidableEq := inferInstance
  toDecidableLT a b := instDecidableRelAntiLexLt n a.toVec b.toVec

@[simp, grind =] theorem AntiLex.lt_iff {n : ℕ} {a b : AntiLex n} :
    a < b ↔ antiLexLt a.toVec b.toVec := by rfl

@[simp, grind =] theorem AntiLex.le_iff {n : ℕ} {a b : AntiLex n} :
    a ≤ b ↔ antiLexLe a.toVec b.toVec := by rfl

/-! ### 3. Half-Scale Arithmetic and Signed Coordinate Shifts -/

/-- Lower half-scale $\lfloor r / 2 \rfloor$. -/
def halfFloor (r : ℕ) : ℕ := r / 2

/-- Upper half-scale $\lceil r / 2 \rceil$. -/
def halfCeil (r : ℕ) : ℕ := (r + 1) / 2

lemma halfFloor_def (r : ℕ) : halfFloor r = r / 2 := by rfl
lemma halfCeil_def (r : ℕ) : halfCeil r = (r + 1) / 2 := by rfl

@[simp] theorem halfFloor_add_halfCeil (r : ℕ) : halfFloor r + halfCeil r = r := by
  rw [halfFloor_def, halfCeil_def]; omega

/-- Inequality `halfFloor r ≤ halfCeil r`. -/
theorem halfFloor_le_halfCeil (r : ℕ) : halfFloor r ≤ halfCeil r := by
  rw [halfFloor_def, halfCeil_def]; omega

/-- Lower bound `2 * halfFloor r ≤ r`. -/
theorem two_mul_halfFloor_le (r : ℕ) : 2 * halfFloor r ≤ r := by rw [halfFloor_def]; omega

/-- Upper bound `r ≤ 2 * halfCeil r`. -/
theorem le_two_mul_halfCeil (r : ℕ) : r ≤ 2 * halfCeil r := by rw [halfCeil_def]; omega

/-- Upper bound `2 * halfCeil r ≤ r + 1`. -/
theorem two_mul_halfCeil_le (r : ℕ) : 2 * halfCeil r ≤ r + 1 := by rw [halfCeil_def]; omega

/-- Signed coordinate set $[n]^{\pm} \cong \mathrm{Fin}\,n \times \mathrm{Bool}$. -/
abbrev SignedCoord (n : ℕ) : Type := Fin n × Bool

/-- Unsigned coordinate index of `u : SignedCoord n`. -/
def SignedCoord.idx {n : ℕ} (u : SignedCoord n) : Fin n := u.1

/-- Signed unit step `+1` or `-1` of `u : SignedCoord n`. -/
def SignedCoord.signVal {n : ℕ} (u : SignedCoord n) : ℤ := if u.2 then 1 else -1

/-- Opposite signed coordinate `(i, !b)` on the same axis. -/
def SignedCoord.neg {n : ℕ} (u : SignedCoord n) : SignedCoord n := (u.1, !u.2)

lemma SignedCoord.idx_def {n : ℕ} (u : SignedCoord n) : SignedCoord.idx u = u.1 := by rfl
lemma SignedCoord.signVal_def {n : ℕ} (u : SignedCoord n) :
    SignedCoord.signVal u = if u.2 then 1 else -1 := by rfl
lemma SignedCoord.neg_def {n : ℕ} (u : SignedCoord n) : SignedCoord.neg u = (u.1, !u.2) := by rfl

@[simp] theorem SignedCoord.idx_apply {n : ℕ} (u : SignedCoord n) :
    SignedCoord.idx u = u.1 := by rfl

@[simp] theorem SignedCoord.signVal_mk_true {n : ℕ} (i : Fin n) :
    SignedCoord.signVal (i, true) = 1 := by rfl

@[simp] theorem SignedCoord.signVal_mk_false {n : ℕ} (i : Fin n) :
    SignedCoord.signVal (i, false) = -1 := by rfl

@[simp] theorem SignedCoord.natAbs_signVal {n : ℕ} (u : SignedCoord n) :
    (SignedCoord.signVal u).natAbs = 1 := by rw [SignedCoord.signVal_def]; cases u.2 <;> rfl

@[simp] theorem SignedCoord.abs_signVal {n : ℕ} (u : SignedCoord n) :
    |SignedCoord.signVal u| = 1 := by rw [SignedCoord.signVal_def]; cases u.2 <;> rfl

/-- `SignedCoord.signVal u` is nonzero. -/
theorem SignedCoord.signVal_ne_zero {n : ℕ} (u : SignedCoord n) : SignedCoord.signVal u ≠ 0 := by
  rw [SignedCoord.signVal_def]; cases u.2 <;> decide

@[simp] theorem SignedCoord.neg_mk {n : ℕ} (i : Fin n) (b : Bool) :
    SignedCoord.neg (i, b) = (i, !b) := by rfl

@[simp] theorem SignedCoord.neg_neg {n : ℕ} (u : SignedCoord n) :
    SignedCoord.neg (SignedCoord.neg u) = u := by rcases u with ⟨i, b⟩; simp

@[simp] theorem SignedCoord.signVal_neg {n : ℕ} (u : SignedCoord n) :
    SignedCoord.signVal (SignedCoord.neg u) = -SignedCoord.signVal u := by
  rcases u with ⟨i, b⟩; cases b <;> simp

/-- Two signed coordinates on the same axis are either equal or opposite. -/
theorem SignedCoord.eq_or_eq_neg_of_fst_eq {n : ℕ} {u v : SignedCoord n} (h : u.1 = v.1) :
    u = v ∨ u = SignedCoord.neg v := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩; dsimp only at h; subst h
  cases b₁ <;> cases b₂ <;> simp

/-- Single signed coordinate shift $x^u$. -/
def shiftOne {n : ℕ} (x : Fin n → ℤ) (u : SignedCoord n) : Fin n → ℤ :=
  Function.update x u.1 (x u.1 + SignedCoord.signVal u)

lemma shiftOne_def {n : ℕ} (x : Fin n → ℤ) (u : SignedCoord n) :
    shiftOne x u = Function.update x u.1 (x u.1 + SignedCoord.signVal u) := by rfl

@[simp, grind =] theorem shiftOne_apply {n : ℕ} (x : Fin n → ℤ) (u : SignedCoord n) (j : Fin n) :
    shiftOne x u j = if j = u.1 then x u.1 + SignedCoord.signVal u else x j := by
  rw [shiftOne_def, Function.update_apply]

/-- Additive representation `shiftOne x u = x + intAxisPoint n u.1 u.signVal`. -/
theorem shiftOne_eq_add_intAxisPoint {n : ℕ} (x : Fin n → ℤ) (u : SignedCoord n) :
    shiftOne x u = x + intAxisPoint n u.1 (SignedCoord.signVal u) := by
  ext j; simp only [shiftOne_apply, Pi.add_apply, intAxisPoint_apply]
  by_cases hj : j = u.1 <;> simp [hj]

@[simp] theorem shiftOne_neg_cancel {n : ℕ} (x : Fin n → ℤ) (u : SignedCoord n) :
    shiftOne (shiftOne x u) (SignedCoord.neg u) = x := by
  ext j; rcases u with ⟨i, b⟩; by_cases hj : j = i <;> cases b <;> simp [hj]

/-- Injectivity of `shiftOne x` in `u`. -/
theorem shiftOne_injective_right {n : ℕ} (x : Fin n → ℤ) : Function.Injective (shiftOne x) := by
  intro u v huv; have hu := congrFun huv u.1; simp only [shiftOne_apply, ↓reduceIte] at hu
  have hfst : u.1 = v.1 := by
    by_contra hne; simp only [hne, ↓reduceIte] at hu
    exact SignedCoord.signVal_ne_zero u (by omega)
  rcases SignedCoord.eq_or_eq_neg_of_fst_eq hfst with rfl | rfl
  · rfl
  · rcases v with ⟨i, b⟩; cases b <;> simp at hu

@[simp] theorem intL1Dist_self_shiftOne {n : ℕ} (x : Fin n → ℤ) (u : SignedCoord n) :
    intL1Dist x (shiftOne x u) = 1 := by
  rw [shiftOne_eq_add_intAxisPoint, intL1Dist_def, sub_add_eq_sub_sub, sub_self, zero_sub,
    intL1Norm_neg, intL1Norm_intAxisPoint, SignedCoord.natAbs_signVal]

@[simp] theorem intL1Dist_shiftOne_self {n : ℕ} (x : Fin n → ℤ) (u : SignedCoord n) :
    intL1Dist (shiftOne x u) x = 1 := by rw [intL1Dist_comm, intL1Dist_self_shiftOne]

/-- Distance between `shiftOne x u` and `shiftOne x v`. -/
theorem intL1Dist_shiftOne_shiftOne {n : ℕ} (x : Fin n → ℤ) (u v : SignedCoord n) :
    intL1Dist (shiftOne x u) (shiftOne x v) = if u = v then 0 else 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    rw [shiftOne_eq_add_intAxisPoint, shiftOne_eq_add_intAxisPoint,
      intL1Dist_add_left, intL1Dist_def, intL1Norm_def]
    simp only [Pi.sub_apply]
    rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
    by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i]
      · cases b₁ <;> cases b₂ <;> first | exact (huv rfl).elim | simp
      · intro k _ hk; simp [hk]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          (intAxisPoint n i (SignedCoord.signVal (i, b₁)) k -
            intAxisPoint n j (SignedCoord.signVal (j, b₂)) k).natAbs = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
      dsimp only at hrest ⊢; rw [hrest, add_zero]; simp [hij, Ne.symm hij]

@[simp] theorem antiLexLt_shiftOne_false {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    antiLexLt (shiftOne x (i, false)) x :=
  antiLexLt_iff.mpr ⟨i, by simp, fun j hj ↦ by simp [hj.ne']⟩

@[simp] theorem antiLexLt_self_shiftOne_true {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    antiLexLt x (shiftOne x (i, true)) :=
  antiLexLt_iff.mpr ⟨i, by simp, fun j hj ↦ by simp [hj.ne']⟩

/-- Two-step signed coordinate shift $x^{u, v}$. -/
def shiftPair {n : ℕ} (x : Fin n → ℤ) (u v : SignedCoord n) : Fin n → ℤ :=
  shiftOne (shiftOne x u) v

lemma shiftPair_def {n : ℕ} (x : Fin n → ℤ) (u v : SignedCoord n) :
    shiftPair x u v = shiftOne (shiftOne x u) v := by rfl

/-- Additive expansion of `shiftPair`. -/
theorem shiftPair_eq_add_intAxisPoint {n : ℕ} (x : Fin n → ℤ) (u v : SignedCoord n) :
    shiftPair x u v = x + intAxisPoint n u.1 (SignedCoord.signVal u) +
      intAxisPoint n v.1 (SignedCoord.signVal v) := by
  rw [shiftPair_def, shiftOne_eq_add_intAxisPoint, shiftOne_eq_add_intAxisPoint]

/-- Symmetry of `shiftPair x u v` in `u` and `v`. -/
theorem shiftPair_comm {n : ℕ} (x : Fin n → ℤ) (u v : SignedCoord n) :
    shiftPair x u v = shiftPair x v u := by
  rw [shiftPair_eq_add_intAxisPoint, shiftPair_eq_add_intAxisPoint, add_right_comm]

/-- Coordinate evaluation of `shiftPair` on distinct axes `u.1 ≠ v.1`. -/
theorem shiftPair_apply_of_ne {n : ℕ} (x : Fin n → ℤ) {u v : SignedCoord n} (h : u.1 ≠ v.1)
    (j : Fin n) :
    shiftPair x u v j = if j = u.1 then x u.1 + SignedCoord.signVal u
      else if j = v.1 then x v.1 + SignedCoord.signVal v else x j := by
  rw [shiftPair_def, shiftOne_apply, shiftOne_apply]
  by_cases hju : j = u.1
  · subst hju; simp [h]
  · by_cases hjv : j = v.1
    · subst hjv; simp [h.symm]
    · simp [hju, hjv]

/-- For distinct axes `u.1 ≠ v.1`, `intL1Dist x (shiftPair x u v) = 2`. -/
theorem intL1Dist_self_shiftPair_of_ne {n : ℕ} (x : Fin n → ℤ) {u v : SignedCoord n}
    (h : u.1 ≠ v.1) : intL1Dist x (shiftPair x u v) = 2 := by
  rw [intL1Dist_def, intL1Norm_def]; simp only [Pi.sub_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u.1),
    ← Finset.add_sum_erase (Finset.univ.erase u.1) _
      (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ v.1⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase u.1).erase v.1, (x j - shiftPair x u v j).natAbs = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [shiftPair_apply_of_ne x h j]
      simp [(Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
  rw [hrest, add_zero, shiftPair_apply_of_ne x h u.1, shiftPair_apply_of_ne x h v.1]
  simp [h.symm]

@[simp] theorem intL1Dist_shiftOne_shiftPair {n : ℕ} (x : Fin n → ℤ) (u v : SignedCoord n) :
    intL1Dist (shiftOne x u) (shiftPair x u v) = 1 := by
  rw [shiftPair_def, intL1Dist_self_shiftOne]

/-- Distance between `shiftPair x u v` and `shiftPair x u w`. -/
theorem intL1Dist_shiftPair_shiftPair_left {n : ℕ} (x : Fin n → ℤ) (u v w : SignedCoord n) :
    intL1Dist (shiftPair x u v) (shiftPair x u w) = if v = w then 0 else 2 := by
  rw [shiftPair_def, shiftPair_def, intL1Dist_shiftOne_shiftOne]

/-- Anti-lexicographic comparison `shiftPair x u (i, false) ≺ x` when `u.1 < i`. -/
theorem antiLexLt_shiftPair_false_of_lt {n : ℕ} (x : Fin n → ℤ) {u : SignedCoord n} {i : Fin n}
    (h : u.1 < i) : antiLexLt (shiftPair x u (i, false)) x := by
  refine antiLexLt_iff.mpr ⟨i, ?_, fun j hj ↦ ?_⟩
  · rw [shiftPair_apply_of_ne x h.ne i]; simp [h.ne']
  · rw [shiftPair_apply_of_ne x h.ne j]; simp [(h.trans hj).ne', hj.ne']

/-- Anti-lexicographic comparison `x ≺ shiftPair x u (i, true)` when `u.1 < i`. -/
theorem antiLexLt_self_shiftPair_true_of_lt {n : ℕ} (x : Fin n → ℤ) {u : SignedCoord n}
    {i : Fin n} (h : u.1 < i) : antiLexLt x (shiftPair x u (i, true)) := by
  refine antiLexLt_iff.mpr ⟨i, ?_, fun j hj ↦ ?_⟩
  · rw [shiftPair_apply_of_ne x h.ne i]; simp [h.ne']
  · rw [shiftPair_apply_of_ne x h.ne j]; simp [(h.trans hj).ne', hj.ne']

/-- Multi-coordinate signed shift $x^{i_1, \dots, i_k}$ for `S : Finset (SignedCoord n)`. -/
def shiftSignedSet {n : ℕ} (x : Fin n → ℤ) (S : Finset (SignedCoord n)) : Fin n → ℤ :=
  fun j ↦ x j + ∑ u ∈ S.filter (fun u ↦ u.1 = j), SignedCoord.signVal u
lemma shiftSignedSet_def {n : ℕ} (x : Fin n → ℤ) (S : Finset (SignedCoord n)) :
    shiftSignedSet x S =
      fun j ↦ x j + ∑ u ∈ S.filter (fun u ↦ u.1 = j), SignedCoord.signVal u := by rfl
@[simp, grind =] theorem shiftSignedSet_apply {n : ℕ} (x : Fin n → ℤ) (S : Finset (SignedCoord n))
    (j : Fin n) :
    shiftSignedSet x S j = x j + ∑ u ∈ S.filter (fun u ↦ u.1 = j), SignedCoord.signVal u := by rfl
@[simp] theorem shiftSignedSet_empty {n : ℕ} (x : Fin n → ℤ) :
    shiftSignedSet x ∅ = x := by ext j; simp

@[simp] theorem shiftSignedSet_singleton {n : ℕ} (x : Fin n → ℤ) (u : SignedCoord n) :
    shiftSignedSet x {u} = shiftOne x u := by
  ext j; rw [shiftSignedSet_apply, Finset.filter_singleton, shiftOne_apply]
  by_cases hj : j = u.1
  · subst hj; simp
  · simp [hj, Ne.symm hj]

/-- On distinct axes `u.1 ≠ v.1`, `shiftSignedSet x {u, v}` equals `shiftPair x u v`. -/
theorem shiftSignedSet_pair_of_ne {n : ℕ} (x : Fin n → ℤ) {u v : SignedCoord n} (h : u.1 ≠ v.1) :
    shiftSignedSet x {u, v} = shiftPair x u v := by
  ext j; rw [shiftSignedSet_apply, Finset.filter_insert, Finset.filter_singleton,
    shiftPair_apply_of_ne x h j]
  by_cases hju : j = u.1
  · subst hju; simp [h.symm]
  · by_cases hjv : j = v.1
    · subst hjv; simp [h, hju]
    · simp [hju, Ne.symm hju, hjv, Ne.symm hjv]

/-- When `S` has pairwise distinct axes, `intL1Dist x (shiftSignedSet x S) = S.card`. -/
theorem intL1Dist_self_shiftSignedSet_of_pairwise {n : ℕ} (x : Fin n → ℤ)
    {S : Finset (SignedCoord n)} (hS : (S : Set (SignedCoord n)).Pairwise fun u v ↦ u.1 ≠ v.1) :
    intL1Dist x (shiftSignedSet x S) = S.card := by
  rw [intL1Dist_def, intL1Norm_def]; simp only [Pi.sub_apply]
  have hterm : ∀ j : Fin n,
      (x j - shiftSignedSet x S j).natAbs = (S.filter fun u ↦ u.1 = j).card := fun j ↦ by
    rw [shiftSignedSet_apply, sub_add_cancel_left, Int.natAbs_neg]
    rcases (S.filter fun u ↦ u.1 = j).eq_empty_or_nonempty with hEmpty | ⟨u, hu⟩
    · rw [hEmpty]; simp
    · have hsub : S.filter (fun v ↦ v.1 = j) = {u} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hv ↦ by_contra fun hne ↦ hS hv.1 (Finset.mem_filter.mp hu).1 hne
          (hv.2.trans (Finset.mem_filter.mp hu).2.symm), fun hvu ↦ hvu ▸ Finset.mem_filter.mp hu⟩
      rw [hsub, Finset.sum_singleton, Finset.card_singleton, SignedCoord.natAbs_signVal]
  simp_rw [hterm]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    fun u _ ↦ Finset.mem_univ u.1).symm

/-- Integer step shift $x^{[i; k^+]}$ adding $k \in \mathbb{Z}$ to coordinate $i$. -/
def shiftStep {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (k : ℤ) : Fin n → ℤ :=
  Function.update x i (x i + k)
lemma shiftStep_def {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (k : ℤ) :
    shiftStep x i k = Function.update x i (x i + k) := by rfl
@[simp, grind =] theorem shiftStep_apply {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (k : ℤ) (j : Fin n) :
    shiftStep x i k j = if j = i then x i + k else x j := by
  rw [shiftStep_def, Function.update_apply]

/-- Additive representation `shiftStep x i k = x + intAxisPoint n i k`. -/
theorem shiftStep_eq_add_intAxisPoint {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (k : ℤ) :
    shiftStep x i k = x + intAxisPoint n i k := by
  ext j; simp only [shiftStep_apply, Pi.add_apply, intAxisPoint_apply]
  by_cases hj : j = i <;> simp [hj]

@[simp] theorem shiftStep_zero {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    shiftStep x i 0 = x := by ext j; by_cases hj : j = i <;> simp [hj]
@[simp] theorem intL1Dist_self_shiftStep {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (k : ℤ) :
    intL1Dist x (shiftStep x i k) = k.natAbs := by
  rw [shiftStep_eq_add_intAxisPoint, intL1Dist_def, sub_add_eq_sub_sub, sub_self, zero_sub,
    intL1Norm_neg, intL1Norm_intAxisPoint]
@[simp] theorem intL1Dist_shiftStep_self {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (k : ℤ) :
    intL1Dist (shiftStep x i k) x = k.natAbs := by rw [intL1Dist_comm, intL1Dist_self_shiftStep]

/-- Open unit lattice neighborhood
$N(x, \mathbb{Z}^n) = \{y \in \mathbb{Z}^n \mid d(x, y) = 1\}$. -/
def openGridNbhd {n : ℕ} (x : Fin n → ℤ) : Finset (Fin n → ℤ) := intL1Sphere x 1

/-- Closed unit lattice neighborhood
$N[x, \mathbb{Z}^n] = \{y \in \mathbb{Z}^n \mid d(x, y) \le 1\}$. -/
def closedGridNbhd {n : ℕ} (x : Fin n → ℤ) : Finset (Fin n → ℤ) := intL1Ball x 1
lemma openGridNbhd_def {n : ℕ} (x : Fin n → ℤ) : openGridNbhd x = intL1Sphere x 1 := by rfl
lemma closedGridNbhd_def {n : ℕ} (x : Fin n → ℤ) : closedGridNbhd x = intL1Ball x 1 := by rfl
@[simp, grind =] theorem mem_openGridNbhd_iff {n : ℕ} {x y : Fin n → ℤ} :
    y ∈ openGridNbhd x ↔ intL1Dist x y = 1 := by rw [openGridNbhd_def, mem_intL1Sphere]
@[simp, grind =] theorem mem_closedGridNbhd_iff {n : ℕ} {x y : Fin n → ℤ} :
    y ∈ closedGridNbhd x ↔ intL1Dist x y ≤ 1 := by rw [closedGridNbhd_def, mem_intL1Ball]

/-- `openGridNbhd x` coincides with `SimpleGraph.intLatticeNeighbors x`. -/
theorem openGridNbhd_eq_intLatticeNeighbors {n : ℕ} (x : Fin n → ℤ) :
    openGridNbhd x = intLatticeNeighbors x := by
  ext y; rw [mem_openGridNbhd_iff, mem_intLatticeNeighbors,
    intLatticeGraph_adj_iff_intL1Dist_eq_one]

/-- `openGridNbhd x` is the image of `Finset.univ` under `shiftOne x`. -/
theorem openGridNbhd_eq_image_shiftOne {n : ℕ} (x : Fin n → ℤ) :
    openGridNbhd x = Finset.univ.image (shiftOne x) := by
  ext y; rw [openGridNbhd_eq_intLatticeNeighbors, mem_intLatticeNeighbors,
    intLatticeGraph_adj_iff_exists_unique_coord, Finset.mem_image]
  refine ⟨fun ⟨i, hrest, habs⟩ ↦ ?_, fun ⟨u, _, hy⟩ ↦ ?_⟩
  · rw [← Int.natCast_natAbs] at habs
    rcases (show y i = x i + 1 ∨ y i = x i - 1 by omega) with hpos | hneg
    · exact ⟨(i, true), Finset.mem_univ _, funext fun j ↦
        if hj : j = i then by subst hj; simp [hpos] else by simp [hj, hrest j hj]⟩
    · exact ⟨(i, false), Finset.mem_univ _, funext fun j ↦
        if hj : j = i then by subst hj; simp [hneg]; omega else by simp [hj, hrest j hj]⟩
  · subst hy; exact ⟨u.1, fun j hj ↦ by simp [hj], by rw [← Int.natCast_natAbs]; simp⟩

/-- `closedGridNbhd x` equals `insert x (openGridNbhd x)`. -/
theorem closedGridNbhd_eq_insert_openGridNbhd {n : ℕ} (x : Fin n → ℤ) :
    closedGridNbhd x = insert x (openGridNbhd x) := by
  ext y; simp only [mem_closedGridNbhd_iff, Finset.mem_insert, mem_openGridNbhd_iff]
  refine ⟨fun h ↦ (eq_or_lt_of_le h).elim Or.inr fun h0 ↦
    Or.inl (intL1Dist_eq_zero_iff.mp (Nat.lt_one_iff.mp h0)).symm, ?_⟩
  rintro (rfl | h1) <;> simp [*]

/-- Characterization of `closedGridNbhd x` via `x` and `shiftOne x u`. -/
theorem mem_closedGridNbhd_iff_eq_or_exists_shiftOne {n : ℕ} {x y : Fin n → ℤ} :
    y ∈ closedGridNbhd x ↔ y = x ∨ ∃ u : SignedCoord n, y = shiftOne x u := by
  rw [closedGridNbhd_eq_insert_openGridNbhd, openGridNbhd_eq_image_shiftOne, Finset.mem_insert,
    Finset.mem_image]
  exact or_congr_right
    ⟨fun ⟨u, _, hy⟩ ↦ ⟨u, hy.symm⟩, fun ⟨u, hy⟩ ↦ ⟨u, Finset.mem_univ u, hy.symm⟩⟩

@[simp] theorem card_openGridNbhd {n : ℕ} (x : Fin n → ℤ) : (openGridNbhd x).card = 2 * n := by
  rw [openGridNbhd_eq_intLatticeNeighbors, card_intLatticeNeighbors]

@[simp] theorem card_closedGridNbhd {n : ℕ} (x : Fin n → ℤ) :
    (closedGridNbhd x).card = 2 * n + 1 := by
  rw [closedGridNbhd_eq_insert_openGridNbhd, Finset.card_insert_of_notMem (by simp),
    card_openGridNbhd]

end Papers.arxiv_2511_04238
