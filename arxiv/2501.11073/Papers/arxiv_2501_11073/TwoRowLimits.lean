module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albin Jaldevik, Jan Snellman, "Poset
   probability in two-row partition posets", arXiv:2501.11073 (v5),
   https://arxiv.org/abs/2501.11073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Real
public import Papers.arxiv_2501_11073.Defs
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.HookLength.Formula

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Two-Row Hook Lengths, Tableau Counts, and Asymptotic Ratios

This module formalizes the two-row hook-length calculations, standard Young tableau counts,
reduction identities, and asymptotic limits from Sections 4.3 and 4.4 of Albin Jaldevik and
Jan Snellman, "Poset probability in two-row partition posets" (`arXiv:2501.11073v5`):

* **Section 4.4.2 (`H_λ(S)` at `blocking_ideals.tex:1651, 1668`)**: Hook-length product `hookProd`
  over finite cell sets.
* **Section 4.3 (`lemma-fl-tworows` at `blocking_ideals.tex:1303-1316`)**: Exact hook lengths of
  `twoRowDiagram`, the hook product identity `hookProd_twoRow_mul`, the two-row tableau count
  formulas `standardCount_twoRow_mul` and `standardCount_twoRow_cast`, and one-row and Catalan
  specializations (`standardCount_oneRow`, `standardCount_twoRow_diag`,
  `standardCount_twoRow_pred`).
* **Section 4.4.2 (`lemma-tworow-reduce` at `blocking_ideals.tex:1644-1661`)**: Row-reduction
  ratios `standardCount_twoRow_reduce_ratio_hookProd` and `standardCount_twoRow_reduce_ratio`,
  and the `2 ^ (-2 * μ₂)` limit `tendsto_twoRow_reduce_ratio` along `boundedDiffFilter r`.
* **Section 4.3 (`lemma-flm-tworows` at `blocking_ideals.tex:1326-1400`) & Section 4.4.1
  (fixed-`λ₂` limits at `blocking_ideals.tex:1589-1590`)**: The two-row skew ratio formula
  `twoRowSkewRatioFormula`, its telescoping average representation
  `twoRowSkewRatioFormula_eq_avg`, its `(μ₁ + 1) / 2 ^ μ₁` limit `tendsto_twoRowSkewRatioFormula`
  along `boundedDiffFilter r`, and its fixed-`λ₂` limit `1` as `λ₁ → ∞`
  (`tendsto_twoRowSkewRatio_atTop_of_le`, `tendsto_twoRowSkewRatioFormula_atTop_of_lt`).

All declarations live inside `namespace Papers.arxiv_2501_11073` under standard Lean axioms.
-/

namespace Papers.arxiv_2501_11073

open scoped Nat Topology

public section

/-! ### Hook-length products (`H_λ(S)`, Section 4.4.2) -/

/-- The hook-length product `H_λ(S) = ∏_{c ∈ S} h_λ(c)` of a Young diagram `λ` over a finite set
of cells `S`. -/
def hookProd (lam : YoungDiagram) (S : Finset (ℕ × ℕ)) : ℕ :=
  ∏ c ∈ S, lam.hookLength c

lemma hookProd_def (lam : YoungDiagram) (S : Finset (ℕ × ℕ)) :
    hookProd lam S = ∏ c ∈ S, lam.hookLength c := by
  rw [hookProd]

@[simp] lemma hookProd_empty (lam : YoungDiagram) : hookProd lam ∅ = 1 := by
  simp [hookProd_def]

lemma hookProd_pos (lam : YoungDiagram) (S : Finset (ℕ × ℕ)) : 0 < hookProd lam S := by
  rw [hookProd_def]
  exact Finset.prod_pos fun c _ ↦ lam.hookLength_pos c

lemma hookProd_pos_of_subset {lam : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (_hS : S ⊆ lam.cells) : 0 < hookProd lam S :=
  hookProd_pos lam S

lemma hookProd_ne_zero_of_subset {lam : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ lam.cells) : hookProd lam S ≠ 0 :=
  (hookProd_pos_of_subset hS).ne'

lemma hookProd_sdiff_mul (lam : YoungDiagram) {S T : Finset (ℕ × ℕ)} (hST : S ⊆ T) :
    hookProd lam (T \ S) * hookProd lam S = hookProd lam T := by
  rw [hookProd_def, hookProd_def, hookProd_def, Finset.prod_sdiff hST]

/-! ### Two-row hook lengths and Lemma 4.2 (`lemma-fl-tworows`, Section 4.3) -/

private lemma colLen_twoRowDiagram_eq {lam₁ lam₂ j : ℕ} (h : lam₂ ≤ lam₁) :
    (twoRowDiagram lam₁ lam₂ h).colLen j =
      if j < lam₂ then 2 else if j < lam₁ then 1 else 0 := by
  have hle : (twoRowDiagram lam₁ lam₂ h).colLen j ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hmem : (2, j) ∈ twoRowDiagram lam₁ lam₂ h := (YoungDiagram.mem_iff_lt_colLen).mpr hgt
    simp at hmem
  split_ifs with hj2 hj1
  · have hmem : (1, j) ∈ twoRowDiagram lam₁ lam₂ h := by simp [hj2]
    have hlt : 1 < (twoRowDiagram lam₁ lam₂ h).colLen j :=
      (YoungDiagram.mem_iff_lt_colLen).mp hmem
    omega
  · have hnot1 : (1, j) ∉ twoRowDiagram lam₁ lam₂ h := by simp [hj2]
    have hle1 : (twoRowDiagram lam₁ lam₂ h).colLen j ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact hnot1 ((YoungDiagram.mem_iff_lt_colLen).mpr hgt)
    have hmem : (0, j) ∈ twoRowDiagram lam₁ lam₂ h := by simp [hj1]
    have hlt : 0 < (twoRowDiagram lam₁ lam₂ h).colLen j :=
      (YoungDiagram.mem_iff_lt_colLen).mp hmem
    omega
  · have hnot0 : (0, j) ∉ twoRowDiagram lam₁ lam₂ h := by simp [hj1]
    by_contra hne
    have hpos : 0 < (twoRowDiagram lam₁ lam₂ h).colLen j := Nat.pos_of_ne_zero hne
    exact hnot0 ((YoungDiagram.mem_iff_lt_colLen).mpr hpos)

/-- Hook length of a cell `(0, j)` in the first row of `twoRowDiagram lam₁ lam₂ h` with
`j < lam₂`. -/
theorem hookLength_twoRow_row0_lt {lam₁ lam₂ j : ℕ} (h : lam₂ ≤ lam₁) (hj : j < lam₂) :
    (twoRowDiagram lam₁ lam₂ h).hookLength (0, j) = lam₁ + 1 - j := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_twoRowDiagram_zero, colLen_twoRowDiagram_eq]
  simp only [hj, ↓reduceIte]
  omega

/-- Hook length of a cell `(0, j)` in the first row of `twoRowDiagram lam₁ lam₂ h` with
`lam₂ ≤ j < lam₁`. -/
theorem hookLength_twoRow_row0_ge {lam₁ lam₂ j : ℕ} (h : lam₂ ≤ lam₁)
    (hj1 : lam₂ ≤ j) (hj2 : j < lam₁) :
    (twoRowDiagram lam₁ lam₂ h).hookLength (0, j) = lam₁ - j := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_twoRowDiagram_zero, colLen_twoRowDiagram_eq]
  have hnot : ¬ j < lam₂ := not_lt.mpr hj1
  simp only [hnot, hj2, ↓reduceIte]
  omega

/-- Hook length of a cell `(1, j)` in the second row of `twoRowDiagram lam₁ lam₂ h` with
`j < lam₂`. -/
theorem hookLength_twoRow_row1 {lam₁ lam₂ j : ℕ} (h : lam₂ ≤ lam₁) (hj : j < lam₂) :
    (twoRowDiagram lam₁ lam₂ h).hookLength (1, j) = lam₂ - j := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_twoRowDiagram_one, colLen_twoRowDiagram_eq]
  simp only [hj, ↓reduceIte]
  omega

private lemma prod_range_sub_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.range n, (n - j) = n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih, Nat.factorial_succ, mul_comm]

private lemma prod_range_sub_mul_factorial {m k : ℕ} (hk : k ≤ m) :
    (∏ j ∈ Finset.range k, (m - j)) * (m - k)! = m ! := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    have hpred : (m - k) * (m - (k + 1))! = (m - k)! := by
      have hpos : m - k ≠ 0 := by omega
      rw [← Nat.mul_factorial_pred hpos, Nat.sub_sub]
    rw [hpred]
    exact ih (Nat.le_of_succ_le hk)

private lemma cells_twoRowDiagram_eq (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    (twoRowDiagram lam₁ lam₂ h).cells =
      (Finset.range lam₁).map ⟨fun j ↦ (0, j), fun _ _ hij ↦ (Prod.ext_iff.mp hij).2⟩ ∪
        (Finset.range lam₂).map ⟨fun j ↦ (1, j), fun _ _ hij ↦ (Prod.ext_iff.mp hij).2⟩ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_twoRowDiagram, Finset.mem_union, Finset.mem_map,
    Finset.mem_range]
  constructor
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (⟨k, hk, hkj⟩ | ⟨k, hk, hkj⟩)
    · rcases Prod.ext_iff.mp hkj with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, hk⟩
    · rcases Prod.ext_iff.mp hkj with ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, hk⟩

/-- Multiplicative form of the two-row hook-length product (`eq-fla-tworows` in Lemma 4.2,
Section 4.3): `H_λ(λ) * (1 + λ₁ - λ₂) = (λ₁ + 1)! * λ₂!`. -/
theorem hookProd_twoRow_mul (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    hookProd (twoRowDiagram lam₁ lam₂ h) (twoRowDiagram lam₁ lam₂ h).cells *
        (1 + lam₁ - lam₂) =
      (lam₁ + 1)! * lam₂ ! := by
  let lam := twoRowDiagram lam₁ lam₂ h
  have hdisj : Disjoint
      ((Finset.range lam₁).map ⟨fun j ↦ (0, j), fun _ _ hij ↦ (Prod.ext_iff.mp hij).2⟩)
      ((Finset.range lam₂).map ⟨fun j ↦ (1, j), fun _ _ hij ↦ (Prod.ext_iff.mp hij).2⟩) := by
    rw [Finset.disjoint_left]
    intro c hc0 hc1
    simp only [Finset.mem_map, Finset.mem_range] at hc0 hc1
    rcases hc0 with ⟨_, _, rfl⟩
    rcases hc1 with ⟨_, _, h01⟩
    have h10 : (1 : ℕ) = 0 := (Prod.ext_iff.mp h01).1
    exact absurd h10 (by decide)
  have hcells : hookProd lam lam.cells =
      (∏ j ∈ Finset.range lam₁, lam.hookLength (0, j)) *
        (∏ j ∈ Finset.range lam₂, lam.hookLength (1, j)) := by
    rw [hookProd_def, cells_twoRowDiagram_eq lam₁ lam₂ h, Finset.prod_union hdisj,
      Finset.prod_map, Finset.prod_map]
    rfl
  have hrow0 : ∏ j ∈ Finset.range lam₁, lam.hookLength (0, j) =
      (∏ j ∈ Finset.range lam₂, (lam₁ + 1 - j)) * (lam₁ - lam₂)! := by
    rw [← Finset.prod_range_mul_prod_Ico _ h]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      exact hookLength_twoRow_row0_lt h (Finset.mem_range.mp hj)
    · have hcongr : ∏ j ∈ Finset.Ico lam₂ lam₁, lam.hookLength (0, j) =
          ∏ j ∈ Finset.Ico lam₂ lam₁, (lam₁ - j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        exact hookLength_twoRow_row0_ge h hj1 hj2
      rw [hcongr, Finset.prod_Ico_eq_prod_range]
      have hsub : ∏ k ∈ Finset.range (lam₁ - lam₂), (lam₁ - (lam₂ + k)) =
          ∏ k ∈ Finset.range (lam₁ - lam₂), (lam₁ - lam₂ - k) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        omega
      rw [hsub, prod_range_sub_eq_factorial]
  have hrow1 : ∏ j ∈ Finset.range lam₂, lam.hookLength (1, j) = lam₂ ! := by
    have hcongr : ∏ j ∈ Finset.range lam₂, lam.hookLength (1, j) =
        ∏ j ∈ Finset.range lam₂, (lam₂ - j) :=
      Finset.prod_congr rfl fun j hj ↦ hookLength_twoRow_row1 h (Finset.mem_range.mp hj)
    rw [hcongr, prod_range_sub_eq_factorial]
  have hfac : (lam₁ - lam₂)! * (1 + lam₁ - lam₂) = (lam₁ + 1 - lam₂)! := by
    have heq : 1 + lam₁ - lam₂ = (lam₁ - lam₂) + 1 := by omega
    rw [heq, mul_comm, ← Nat.factorial_succ]
    congr 1
    omega
  rw [hcells, hrow0, hrow1]
  calc
    (∏ j ∈ Finset.range lam₂, (lam₁ + 1 - j)) * (lam₁ - lam₂)! * lam₂ ! * (1 + lam₁ - lam₂)
      = ((∏ j ∈ Finset.range lam₂, (lam₁ + 1 - j)) * ((lam₁ - lam₂)! * (1 + lam₁ - lam₂))) *
          lam₂ ! := by ring
    _ = ((∏ j ∈ Finset.range lam₂, (lam₁ + 1 - j)) * (lam₁ + 1 - lam₂)!) * lam₂ ! := by
          rw [hfac]
    _ = (lam₁ + 1)! * lam₂ ! := by
          rw [prod_range_sub_mul_factorial (by omega)]

/-- Field-cast form of the two-row hook-length product (`eq-fla-tworows` in Lemma 4.2,
Section 4.3): `H_λ(λ) = (λ₁ + 1)! / (1 + λ₁ - λ₂) * λ₂!`. -/
theorem hookProd_twoRow_cast {K : Type*} [Field K] [CharZero K] (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    (hookProd (twoRowDiagram lam₁ lam₂ h) (twoRowDiagram lam₁ lam₂ h).cells : K) =
      ((lam₁ + 1)! : K) / (1 + lam₁ - lam₂ : K) * (lam₂ ! : K) := by
  have hsub : ((1 + lam₁ - lam₂ : ℕ) : K) = (1 + lam₁ - lam₂ : K) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hne : (1 + lam₁ - lam₂ : K) ≠ 0 := by
    rw [← hsub]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hmul := congrArg (Nat.cast (R := K)) (hookProd_twoRow_mul lam₁ lam₂ h)
  push_cast at hmul
  rw [hsub] at hmul
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  exact hmul

/-- Multiplicative form of Lemma 4.2 (`lemma-fl-tworows`, Section 4.3):
`f^λ * ((λ₁ + 1)! * λ₂!) = (λ₁ + λ₂)! * (1 + λ₁ - λ₂)`. -/
theorem standardCount_twoRow_mul (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) * ((lam₁ + 1)! * lam₂ !) =
      (lam₁ + lam₂)! * (1 + lam₁ - lam₂) := by
  have hhl := TauCeti.standardCount_mul_prod_hookLength (twoRowDiagram lam₁ lam₂ h)
  rw [card_twoRowDiagram, ← hookProd_def] at hhl
  calc
    TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) * ((lam₁ + 1)! * lam₂ !)
      = TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) *
          (hookProd (twoRowDiagram lam₁ lam₂ h) (twoRowDiagram lam₁ lam₂ h).cells *
            (1 + lam₁ - lam₂)) := by rw [hookProd_twoRow_mul]
    _ = (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) *
          hookProd (twoRowDiagram lam₁ lam₂ h) (twoRowDiagram lam₁ lam₂ h).cells) *
          (1 + lam₁ - lam₂) := by ring
    _ = (lam₁ + lam₂)! * (1 + lam₁ - lam₂) := by rw [hhl]

/-- Closed-form standard Young tableau count for two-row partitions (Lemma 4.2, Section 4.3,
`eq-fla-tworows`): `f^λ = (λ₁ + λ₂)! * (1 + λ₁ - λ₂) / ((λ₁ + 1)! * λ₂!)`. -/
theorem standardCount_twoRow_cast {K : Type*} [Field K] [CharZero K]
    (lam₁ lam₂ : ℕ) (h : lam₂ ≤ lam₁) :
    (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : K) =
      ((lam₁ + lam₂)! : K) * (1 + lam₁ - lam₂ : K) / (((lam₁ + 1)! : K) * (lam₂ ! : K)) := by
  have hsub : ((1 + lam₁ - lam₂ : ℕ) : K) = (1 + lam₁ - lam₂ : K) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hne : (((lam₁ + 1)! : K) * (lam₂ ! : K)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hmul := congrArg (Nat.cast (R := K)) (standardCount_twoRow_mul lam₁ lam₂ h)
  push_cast at hmul
  rw [hsub] at hmul
  exact (eq_div_iff hne).mpr hmul

/-- A one-row diagram `(a)` has a unique standard Young tableau. -/
theorem standardCount_oneRow (a : ℕ) : TauCeti.standardCount (oneRowDiagram a) = 1 := by
  rw [oneRowDiagram_def]
  have hmul := standardCount_twoRow_mul a 0 (Nat.zero_le a)
  simp only [Nat.factorial_zero, add_zero, Nat.sub_zero] at hmul
  have hrhs : a ! * (1 + a) = 1 * (a + 1)! := by
    rw [one_mul, Nat.factorial_succ, mul_comm, add_comm 1 a]
  rw [mul_one, hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (a + 1)) hmul

/-- Diagonal two-row partitions `(n, n)` are counted by the Catalan numbers `C_n`. -/
theorem standardCount_twoRow_diag (n : ℕ) :
    TauCeti.standardCount (twoRowDiagram n n le_rfl) = catalan n := by
  have hmul := standardCount_twoRow_mul n n le_rfl
  have hsub : 1 + n - n = 1 := by omega
  have hadd : n + n = 2 * n := by omega
  rw [hsub, mul_one, hadd] at hmul
  have hcat : (2 * n)! = catalan n * ((n + 1)! * n !) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n Nat.zero_lt_two)
    have h2n : 2 * n - n = n := by omega
    rw [h2n, ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at hch
    calc
      (2 * n)! = (n + 1) * catalan n * n ! * n ! := hch.symm
      _ = catalan n * ((n + 1) * n ! * n !) := by ring
      _ = catalan n * ((n + 1)! * n !) := by rw [← Nat.factorial_succ]
  rw [hcat] at hmul
  exact Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul

/-- Subdiagonal two-row partitions `(b, b - 1)` for `b ≥ 1` are counted by `C_b`. -/
theorem standardCount_twoRow_pred (b : ℕ) (hb : 1 ≤ b) :
    TauCeti.standardCount (twoRowDiagram b (b - 1) (Nat.sub_le b 1)) = catalan b := by
  have hmul := standardCount_twoRow_mul b (b - 1) (Nat.sub_le b 1)
  have hmul_b := congrArg (· * b) hmul
  have hfac_b : (b - 1)! * b = b ! := by
    rw [mul_comm]
    exact Nat.mul_factorial_pred (by omega)
  have hfac_2b : (b + (b - 1))! * (1 + b - (b - 1)) * b = (2 * b)! := by
    have h1 : 1 + b - (b - 1) = 2 := by omega
    have h2 : 2 * b = (b + (b - 1)) + 1 := by omega
    rw [h1]
    calc
      (b + (b - 1))! * 2 * b = (b + (b - 1))! * (2 * b) := by ring
      _ = (b + (b - 1))! * ((b + (b - 1)) + 1) := by rw [h2]
      _ = ((b + (b - 1)) + 1)! := by rw [Nat.factorial_succ, mul_comm]
      _ = (2 * b)! := by rw [← h2]
  have hcat : (2 * b)! = catalan b * ((b + 1)! * b !) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left b Nat.zero_lt_two)
    have h2b : 2 * b - b = b := by omega
    rw [h2b, ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at hch
    calc
      (2 * b)! = (b + 1) * catalan b * b ! * b ! := hch.symm
      _ = catalan b * ((b + 1) * b ! * b !) := by ring
      _ = catalan b * ((b + 1)! * b !) := by rw [← Nat.factorial_succ]
  have hlhs : TauCeti.standardCount (twoRowDiagram b (b - 1) (Nat.sub_le b 1)) *
      ((b + 1)! * (b - 1)!) * b =
      TauCeti.standardCount (twoRowDiagram b (b - 1) (Nat.sub_le b 1)) * ((b + 1)! * b !) := by
    calc
      TauCeti.standardCount (twoRowDiagram b (b - 1) (Nat.sub_le b 1)) *
          ((b + 1)! * (b - 1)!) * b
        = TauCeti.standardCount (twoRowDiagram b (b - 1) (Nat.sub_le b 1)) *
            ((b + 1)! * ((b - 1)! * b)) := by ring
      _ = TauCeti.standardCount (twoRowDiagram b (b - 1) (Nat.sub_le b 1)) *
            ((b + 1)! * b !) := by rw [hfac_b]
  rw [hlhs, hfac_2b, hcat] at hmul_b
  exact Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul_b

/-! ### Shared factorial-ratio and limit helpers -/

private lemma prod_range_sub_real_eq_div {m k : ℕ} (hk : k ≤ m) :
    ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) = (m ! : ℝ) / ((m - k)! : ℝ) := by
  have hne : ((m - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hne]
  have hnat := congrArg (Nat.cast (R := ℝ)) (prod_range_sub_mul_factorial hk)
  push_cast at hnat
  have hcongr : ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) =
      ∏ x ∈ Finset.range k, (((m - x : ℕ) : ℝ)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := (Finset.mem_range.mp hj).le.trans hk
    rw [Nat.cast_sub hjm]
  rw [hcongr]
  exact hnat

private lemma tendsto_linear_ratio_atTop (a b c d : ℝ) (ha : a ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ (b * (n : ℝ) + c) / (a * (n : ℝ) + d))
      Filter.atTop (𝓝 (b / a)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hnum : Filter.Tendsto (fun n : ℕ ↦ b + c * (n : ℝ)⁻¹) Filter.atTop (𝓝 (b + c * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hden : Filter.Tendsto (fun n : ℕ ↦ a + d * (n : ℝ)⁻¹) Filter.atTop (𝓝 (a + d * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  simp only [mul_zero, add_zero] at hnum hden
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (b + c * (n : ℝ)⁻¹) / (a + d * (n : ℝ)⁻¹))
      Filter.atTop (𝓝 (b / a)) := hnum.div hden ha
  refine hdiv.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun n hn ↦ ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma tendsto_snd_boundedDiffFilter (r : ℕ) :
    Filter.Tendsto Prod.snd (boundedDiffFilter r) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  rw [eventually_boundedDiffFilter_iff]
  exact ⟨N, fun _ _ h2 _ _ ↦ h2⟩

private lemma tendsto_fst_add_div_boundedDiffFilter (r : ℕ) (c₁ c₂ : ℝ) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + c₁) / ((p.1 : ℝ) + (p.2 : ℝ) + c₂))
      (boundedDiffFilter r) (𝓝 (1 / 2)) := by
  have hlow : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ (1 * (p.2 : ℝ) + c₁) / (2 * (p.2 : ℝ) + ((r : ℝ) + c₂)))
      (boundedDiffFilter r) (𝓝 (1 / 2)) :=
    (tendsto_linear_ratio_atTop 2 1 c₁ ((r : ℝ) + c₂) (by norm_num)).comp
      (tendsto_snd_boundedDiffFilter r)
  have hhigh : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ (1 * (p.2 : ℝ) + ((r : ℝ) + c₁)) / (2 * (p.2 : ℝ) + c₂))
      (boundedDiffFilter r) (𝓝 (1 / 2)) :=
    (tendsto_linear_ratio_atTop 2 1 ((r : ℝ) + c₁) c₂ (by norm_num)).comp
      (tendsto_snd_boundedDiffFilter r)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (-c₁)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (-c₂ / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · rw [eventually_boundedDiffFilter_iff]
    refine ⟨max N₁ N₂, fun lam₁ lam₂ h2 hle hbd ↦ ?_⟩
    have hN1R : (N₁ : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) h2)
    have hN2R : (N₂ : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) h2)
    have h1R : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr hle
    have hbdR : (lam₁ : ℝ) ≤ (lam₂ : ℝ) + (r : ℝ) := by exact_mod_cast hbd
    have hden_pos : 0 < (lam₁ : ℝ) + (lam₂ : ℝ) + c₂ := by linarith
    have hden_le : (lam₁ : ℝ) + (lam₂ : ℝ) + c₂ ≤ 2 * (lam₂ : ℝ) + ((r : ℝ) + c₂) := by
      linarith
    change (1 * (lam₂ : ℝ) + c₁) / (2 * (lam₂ : ℝ) + ((r : ℝ) + c₂)) ≤
      ((lam₁ : ℝ) + c₁) / ((lam₁ : ℝ) + (lam₂ : ℝ) + c₂)
    exact div_le_div₀ (by linarith) (by linarith) hden_pos hden_le
  · rw [eventually_boundedDiffFilter_iff]
    refine ⟨max N₁ N₂, fun lam₁ lam₂ h2 hle hbd ↦ ?_⟩
    have hN1R : (N₁ : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) h2)
    have hN2R : (N₂ : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) h2)
    have h1R : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr hle
    have hbdR : (lam₁ : ℝ) ≤ (lam₂ : ℝ) + (r : ℝ) := by exact_mod_cast hbd
    have hden_pos : 0 < 2 * (lam₂ : ℝ) + c₂ := by linarith
    have hden_le : 2 * (lam₂ : ℝ) + c₂ ≤ (lam₁ : ℝ) + (lam₂ : ℝ) + c₂ := by linarith
    change ((lam₁ : ℝ) + c₁) / ((lam₁ : ℝ) + (lam₂ : ℝ) + c₂) ≤
      (1 * (lam₂ : ℝ) + ((r : ℝ) + c₁)) / (2 * (lam₂ : ℝ) + c₂)
    exact div_le_div₀ (by linarith) (by linarith) hden_pos hden_le

private lemma tendsto_snd_add_div_boundedDiffFilter (r : ℕ) (c₁ c₂ : ℝ) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ ((p.2 : ℝ) + c₁) / ((p.1 : ℝ) + (p.2 : ℝ) + c₂))
      (boundedDiffFilter r) (𝓝 (1 / 2)) := by
  have hlow : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ (1 * (p.2 : ℝ) + c₁) / (2 * (p.2 : ℝ) + ((r : ℝ) + c₂)))
      (boundedDiffFilter r) (𝓝 (1 / 2)) :=
    (tendsto_linear_ratio_atTop 2 1 c₁ ((r : ℝ) + c₂) (by norm_num)).comp
      (tendsto_snd_boundedDiffFilter r)
  have hhigh : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ (1 * (p.2 : ℝ) + c₁) / (2 * (p.2 : ℝ) + c₂))
      (boundedDiffFilter r) (𝓝 (1 / 2)) :=
    (tendsto_linear_ratio_atTop 2 1 c₁ c₂ (by norm_num)).comp
      (tendsto_snd_boundedDiffFilter r)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (-c₁)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (-c₂ / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · rw [eventually_boundedDiffFilter_iff]
    refine ⟨max N₁ N₂, fun lam₁ lam₂ h2 hle hbd ↦ ?_⟩
    have hN1R : (N₁ : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) h2)
    have hN2R : (N₂ : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) h2)
    have h1R : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr hle
    have hbdR : (lam₁ : ℝ) ≤ (lam₂ : ℝ) + (r : ℝ) := by exact_mod_cast hbd
    have hden_pos : 0 < (lam₁ : ℝ) + (lam₂ : ℝ) + c₂ := by linarith
    have hden_le : (lam₁ : ℝ) + (lam₂ : ℝ) + c₂ ≤ 2 * (lam₂ : ℝ) + ((r : ℝ) + c₂) := by
      linarith
    change (1 * (lam₂ : ℝ) + c₁) / (2 * (lam₂ : ℝ) + ((r : ℝ) + c₂)) ≤
      ((lam₂ : ℝ) + c₁) / ((lam₁ : ℝ) + (lam₂ : ℝ) + c₂)
    exact div_le_div₀ (by linarith) (by linarith) hden_pos hden_le
  · rw [eventually_boundedDiffFilter_iff]
    refine ⟨max N₁ N₂, fun lam₁ lam₂ h2 hle _ ↦ ?_⟩
    have hN1R : (N₁ : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) h2)
    have hN2R : (N₂ : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) h2)
    have h1R : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr hle
    have hden_pos : 0 < 2 * (lam₂ : ℝ) + c₂ := by linarith
    have hden_le : 2 * (lam₂ : ℝ) + c₂ ≤ (lam₁ : ℝ) + (lam₂ : ℝ) + c₂ := by linarith
    change ((lam₂ : ℝ) + c₁) / ((lam₁ : ℝ) + (lam₂ : ℝ) + c₂) ≤
      (1 * (lam₂ : ℝ) + c₁) / (2 * (lam₂ : ℝ) + c₂)
    exact div_le_div₀ (by linarith) (by linarith) hden_pos hden_le

/-! ### Lemma 4.9 (`lemma-tworow-reduce`, Section 4.4.2) -/

/-- Hook-product form of the row-reduction ratio (`eq-red-tworow`, middle equality in
Lemma 4.9, Section 4.4.2). -/
theorem standardCount_twoRow_reduce_ratio_hookProd {K : Type*} [Field K] [CharZero K]
    {lam₁ lam₂ μ₂ : ℕ} (h : lam₂ ≤ lam₁) (_hμ : μ₂ ≤ lam₂) :
    let lam := twoRowDiagram lam₁ lam₂ h
    let lamtilde := twoRowDiagram (lam₁ - μ₂) (lam₂ - μ₂) (Nat.sub_le_sub_right h μ₂)
    (TauCeti.standardCount lamtilde : K) / (TauCeti.standardCount lam : K) =
      ((lamtilde.card ! : K) / (lam.card ! : K)) *
        ((hookProd lam lam.cells : K) / (hookProd lamtilde lamtilde.cells : K)) := by
  intro lam lamtilde
  have hhl_lam := TauCeti.standardCount_mul_prod_hookLength lam
  have hhl_lamtilde := TauCeti.standardCount_mul_prod_hookLength lamtilde
  rw [← hookProd_def] at hhl_lam hhl_lamtilde
  have hlam_sc_pos : 0 < TauCeti.standardCount lam := by
    by_contra h0
    have h0' : TauCeti.standardCount lam = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hhl_lam
    exact Nat.factorial_ne_zero lam.card hhl_lam.symm
  have hlam_sc_ne : (TauCeti.standardCount lam : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr hlam_sc_pos.ne'
  have hlam_hp_ne : (hookProd lam lam.cells : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hookProd_pos lam lam.cells).ne'
  have hlamtilde_hp_ne : (hookProd lamtilde lamtilde.cells : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hookProd_pos lamtilde lamtilde.cells).ne'
  have h1 : (TauCeti.standardCount lam : K) * (hookProd lam lam.cells : K) = (lam.card ! : K) := by
    exact_mod_cast hhl_lam
  have h2 : (TauCeti.standardCount lamtilde : K) * (hookProd lamtilde lamtilde.cells : K) =
      (lamtilde.card ! : K) := by
    exact_mod_cast hhl_lamtilde
  rw [← h1, ← h2]
  field_simp

/-- Exact ratio of standard Young tableau counts under reducing both rows by `μ₂`
(`eq-red-tworow` in Lemma 4.9, Section 4.4.2). -/
theorem standardCount_twoRow_reduce_ratio {K : Type*} [Field K] [CharZero K]
    {lam₁ lam₂ μ₂ : ℕ} (h : lam₂ ≤ lam₁) (hμ : μ₂ ≤ lam₂) :
    (TauCeti.standardCount
        (twoRowDiagram (lam₁ - μ₂) (lam₂ - μ₂) (Nat.sub_le_sub_right h μ₂)) : K) /
      (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : K) =
    (((lam₁ + lam₂ - 2 * μ₂)! : K) / ((lam₁ + lam₂)! : K)) *
      ((((lam₁ + 1)! : K) * (lam₂ ! : K)) /
        ((((lam₁ + 1 - μ₂)! : K) * ((lam₂ - μ₂)! : K)))) := by
  rw [standardCount_twoRow_cast (lam₁ - μ₂) (lam₂ - μ₂) (Nat.sub_le_sub_right h μ₂),
    standardCount_twoRow_cast lam₁ lam₂ h]
  have hsum : lam₁ - μ₂ + (lam₂ - μ₂) = lam₁ + lam₂ - 2 * μ₂ := by omega
  have hsucc : lam₁ - μ₂ + 1 = lam₁ + 1 - μ₂ := by omega
  have hdiff : (1 + ((lam₁ - μ₂ : ℕ) : K) - ((lam₂ - μ₂ : ℕ) : K)) =
      (1 + (lam₁ : K) - (lam₂ : K)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hμ]
    ring
  have hdiff_ne : (1 + (lam₁ : K) - (lam₂ : K)) ≠ 0 := by
    have heq : (1 + (lam₁ : K) - (lam₂ : K)) = ((1 + lam₁ - lam₂ : ℕ) : K) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [heq]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, hsucc, hdiff]
  have hf1 : ((lam₁ + lam₂)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((lam₁ + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : (lam₂ ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : ((lam₁ + 1 - μ₂)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf5 : ((lam₂ - μ₂)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private lemma reduce_ratio_eq_prod {lam₁ lam₂ μ₂ : ℕ} (h : lam₂ ≤ lam₁) (hμ : μ₂ ≤ lam₂) :
    (TauCeti.standardCount
        (twoRowDiagram (lam₁ - μ₂) (lam₂ - μ₂) (Nat.sub_le_sub_right h μ₂)) : ℝ) /
      (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) : ℝ) =
    (∏ j ∈ Finset.range μ₂,
        (((lam₁ : ℝ) + (1 - (j : ℝ))) / ((lam₁ : ℝ) + (lam₂ : ℝ) + (-(j : ℝ))))) *
      (∏ j ∈ Finset.range μ₂,
        (((lam₂ : ℝ) + (-(j : ℝ))) / ((lam₁ : ℝ) + (lam₂ : ℝ) + (-(μ₂ : ℝ) - (j : ℝ))))) := by
  rw [standardCount_twoRow_reduce_ratio (K := ℝ) h hμ]
  have h1 : ((lam₁ + 1)! : ℝ) / ((lam₁ + 1 - μ₂)! : ℝ) =
      ∏ j ∈ Finset.range μ₂, (((lam₁ + 1 : ℕ) : ℝ) - (j : ℝ)) :=
    (prod_range_sub_real_eq_div (by omega)).symm
  have h2 : (lam₂ ! : ℝ) / ((lam₂ - μ₂)! : ℝ) =
      ∏ j ∈ Finset.range μ₂, ((lam₂ : ℝ) - (j : ℝ)) :=
    (prod_range_sub_real_eq_div hμ).symm
  have h3 : ((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - μ₂)! : ℝ) =
      ∏ j ∈ Finset.range μ₂, (((lam₁ + lam₂ : ℕ) : ℝ) - (j : ℝ)) :=
    (prod_range_sub_real_eq_div (by omega)).symm
  have h4 : ((lam₁ + lam₂ - μ₂)! : ℝ) / ((lam₁ + lam₂ - 2 * μ₂)! : ℝ) =
      ∏ j ∈ Finset.range μ₂, (((lam₁ + lam₂ - μ₂ : ℕ) : ℝ) - (j : ℝ)) := by
    have hsub : (lam₁ + lam₂ - μ₂) - μ₂ = lam₁ + lam₂ - 2 * μ₂ := by omega
    rw [← hsub]
    exact (prod_range_sub_real_eq_div (by omega)).symm
  have hsplit : (((lam₁ + lam₂ - 2 * μ₂)! : ℝ) / ((lam₁ + lam₂)! : ℝ)) =
      (((lam₁ + lam₂ - μ₂)! : ℝ) / ((lam₁ + lam₂ - 2 * μ₂)! : ℝ))⁻¹ *
        (((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - μ₂)! : ℝ))⁻¹ := by
    have ha : ((lam₁ + lam₂ - μ₂)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hb : ((lam₁ + lam₂ - 2 * μ₂)! : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc : ((lam₁ + lam₂)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  have hdiv : ((((lam₁ + 1)! : ℝ) * (lam₂ ! : ℝ)) /
      ((((lam₁ + 1 - μ₂)! : ℝ) * ((lam₂ - μ₂)! : ℝ)))) =
      (((lam₁ + 1)! : ℝ) / ((lam₁ + 1 - μ₂)! : ℝ)) * ((lam₂ ! : ℝ) / ((lam₂ - μ₂)! : ℝ)) := by
    ring
  rw [hsplit, hdiv, h1, h2, h3, h4, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  have hp1 : ∏ x ∈ Finset.range μ₂, (((lam₁ + 1 : ℕ) : ℝ) - (x : ℝ)) *
      (((lam₁ + lam₂ : ℕ) : ℝ) - (x : ℝ))⁻¹ =
      ∏ j ∈ Finset.range μ₂,
        (((lam₁ : ℝ) + (1 - (j : ℝ))) / ((lam₁ : ℝ) + (lam₂ : ℝ) + (-(j : ℝ)))) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    rw [div_eq_mul_inv]
    ring
  have hp2 : ∏ x ∈ Finset.range μ₂, ((lam₂ : ℝ) - (x : ℝ)) *
      (((lam₁ + lam₂ - μ₂ : ℕ) : ℝ) - (x : ℝ))⁻¹ =
      ∏ j ∈ Finset.range μ₂,
        (((lam₂ : ℝ) + (-(j : ℝ))) / ((lam₁ : ℝ) + (lam₂ : ℝ) + (-(μ₂ : ℝ) - (j : ℝ)))) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_sub (by omega), Nat.cast_add, div_eq_mul_inv]
    ring
  calc
    (∏ x ∈ Finset.range μ₂, (((lam₁ + lam₂ - μ₂ : ℕ) : ℝ) - (x : ℝ))⁻¹) *
        (∏ x ∈ Finset.range μ₂, (((lam₁ + lam₂ : ℕ) : ℝ) - (x : ℝ))⁻¹) *
        ((∏ x ∈ Finset.range μ₂, (((lam₁ + 1 : ℕ) : ℝ) - (x : ℝ))) *
          (∏ x ∈ Finset.range μ₂, ((lam₂ : ℝ) - (x : ℝ))))
      = (∏ x ∈ Finset.range μ₂, (((lam₁ + 1 : ℕ) : ℝ) - (x : ℝ)) *
            (((lam₁ + lam₂ : ℕ) : ℝ) - (x : ℝ))⁻¹) *
          (∏ x ∈ Finset.range μ₂, ((lam₂ : ℝ) - (x : ℝ)) *
            (((lam₁ + lam₂ - μ₂ : ℕ) : ℝ) - (x : ℝ))⁻¹) := by
          simp only [Finset.prod_mul_distrib]
          ring
    _ = _ := by rw [hp1, hp2]

/-- Asymptotic limit of the row-reduction ratio (`eq-red-tworow-lim` in Lemma 4.9, Section 4.4.2):
as `(λ₁, λ₂) → (∞, ∞)` with bounded difference `λ₁ - λ₂`,
`f^{(λ₁ - μ₂, λ₂ - μ₂)} / f^{(λ₁, λ₂)} → 2 ^ (-2 * μ₂)`. -/
theorem tendsto_twoRow_reduce_ratio (μ₂ r : ℕ) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        if h : p.2 ≤ p.1 ∧ μ₂ ≤ p.2 then
          (TauCeti.standardCount
              (twoRowDiagram (p.1 - μ₂) (p.2 - μ₂) (Nat.sub_le_sub_right h.1 μ₂)) : ℝ) /
            (TauCeti.standardCount (twoRowDiagram p.1 p.2 h.1) : ℝ)
        else 0)
      (boundedDiffFilter r)
      (𝓝 ((2 : ℝ) ^ (-(2 * (μ₂ : ℤ))))) := by
  have hp1 : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ∏ j ∈ Finset.range μ₂,
        (((p.1 : ℝ) + (1 - (j : ℝ))) / ((p.1 : ℝ) + (p.2 : ℝ) + (-(j : ℝ)))))
      (boundedDiffFilter r) (𝓝 (∏ _j ∈ Finset.range μ₂, (1 / 2 : ℝ))) :=
    tendsto_finsetProd (Finset.range μ₂) fun j _ ↦
      tendsto_fst_add_div_boundedDiffFilter r (1 - (j : ℝ)) (-(j : ℝ))
  have hp2 : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ ∏ j ∈ Finset.range μ₂,
        (((p.2 : ℝ) + (-(j : ℝ))) / ((p.1 : ℝ) + (p.2 : ℝ) + (-(μ₂ : ℝ) - (j : ℝ)))))
      (boundedDiffFilter r) (𝓝 (∏ _j ∈ Finset.range μ₂, (1 / 2 : ℝ))) :=
    tendsto_finsetProd (Finset.range μ₂) fun j _ ↦
      tendsto_snd_add_div_boundedDiffFilter r (-(j : ℝ)) (-(μ₂ : ℝ) - (j : ℝ))
  have hlim : (∏ _j ∈ Finset.range μ₂, (1 / 2 : ℝ)) *
      (∏ _j ∈ Finset.range μ₂, (1 / 2 : ℝ)) = (2 : ℝ) ^ (-(2 * (μ₂ : ℤ))) := by
    rw [Finset.prod_const, Finset.card_range, ← pow_add, ← two_mul, one_div, inv_pow,
      ← zpow_natCast, ← zpow_neg]
    congr 1
  have hprod : Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        (∏ j ∈ Finset.range μ₂,
            (((p.1 : ℝ) + (1 - (j : ℝ))) / ((p.1 : ℝ) + (p.2 : ℝ) + (-(j : ℝ))))) *
          (∏ j ∈ Finset.range μ₂,
            (((p.2 : ℝ) + (-(j : ℝ))) / ((p.1 : ℝ) + (p.2 : ℝ) + (-(μ₂ : ℝ) - (j : ℝ))))))
      (boundedDiffFilter r) (𝓝 ((2 : ℝ) ^ (-(2 * (μ₂ : ℤ))))) := by
    rw [← hlim]
    exact hp1.mul hp2
  refine hprod.congr' ?_
  rw [Filter.EventuallyEq, eventually_boundedDiffFilter_iff]
  refine ⟨μ₂, fun lam₁ lam₂ h2 hle _ ↦ ?_⟩
  change (∏ j ∈ Finset.range μ₂,
      (((lam₁ : ℝ) + (1 - (j : ℝ))) / ((lam₁ : ℝ) + (lam₂ : ℝ) + (-(j : ℝ))))) *
    (∏ j ∈ Finset.range μ₂,
      (((lam₂ : ℝ) + (-(j : ℝ))) / ((lam₁ : ℝ) + (lam₂ : ℝ) + (-(μ₂ : ℝ) - (j : ℝ))))) =
    if h : lam₂ ≤ lam₁ ∧ μ₂ ≤ lam₂ then
      (TauCeti.standardCount
          (twoRowDiagram (lam₁ - μ₂) (lam₂ - μ₂) (Nat.sub_le_sub_right h.1 μ₂)) : ℝ) /
        (TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h.1) : ℝ)
    else 0
  split_ifs with h'
  · exact (reduce_ratio_eq_prod hle h2).symm
  · exact (h' ⟨hle, h2⟩).elim

/-! ### Two-row skew ratio formula and asymptotic limits (Section 4.3 & Section 4.4.1) -/

/-- The algebraic ratio formula `eq-flq-sym` for `f^{(λ₁, λ₂)/(μ₁)} / f^{(λ₁, λ₂)}` when
`μ₁ < λ₂ ≤ λ₁`. -/
noncomputable def twoRowSkewRatioFormula (lam₁ lam₂ μ₁ : ℕ) : ℝ :=
  (((lam₁ + 1 : ℝ) * (lam₁ ! : ℝ) * ((lam₂ - μ₁ - 1)! : ℝ) -
      (lam₂ : ℝ) * ((lam₁ - μ₁)! : ℝ) * ((lam₂ - 1)! : ℝ)) *
    ((lam₁ + lam₂ - μ₁)! : ℝ)) /
  (((lam₁ : ℝ) - (lam₂ : ℝ) + 1) * ((lam₁ + lam₂)! : ℝ) *
    ((lam₁ - μ₁)! : ℝ) * ((lam₂ - μ₁ - 1)! : ℝ))

lemma twoRowSkewRatioFormula_def (lam₁ lam₂ μ₁ : ℕ) :
    twoRowSkewRatioFormula lam₁ lam₂ μ₁ =
      (((lam₁ + 1 : ℝ) * (lam₁ ! : ℝ) * ((lam₂ - μ₁ - 1)! : ℝ) -
          (lam₂ : ℝ) * ((lam₁ - μ₁)! : ℝ) * ((lam₂ - 1)! : ℝ)) *
        ((lam₁ + lam₂ - μ₁)! : ℝ)) /
      (((lam₁ : ℝ) - (lam₂ : ℝ) + 1) * ((lam₁ + lam₂)! : ℝ) *
        ((lam₁ - μ₁)! : ℝ) * ((lam₂ - μ₁ - 1)! : ℝ)) := by
  rw [twoRowSkewRatioFormula]

private noncomputable def descProd (μ₁ : ℕ) (y : ℝ) : ℝ :=
  ∏ k ∈ Finset.range (μ₁ + 1), (y - (k : ℝ))

private lemma descProd_succ_sub (μ₁ : ℕ) (y : ℝ) :
    descProd μ₁ (y + 1) - descProd μ₁ y =
      ((μ₁ : ℝ) + 1) * ∏ j ∈ Finset.range μ₁, (y - (j : ℝ)) := by
  have h1 : descProd μ₁ (y + 1) = (∏ j ∈ Finset.range μ₁, (y - (j : ℝ))) * (y + 1) := by
    rw [descProd, Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    have hcongr : ∏ k ∈ Finset.range μ₁, (y + 1 - ((k : ℝ) + 1)) =
        ∏ j ∈ Finset.range μ₁, (y - (j : ℝ)) :=
      Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hcongr]
  have h2 : descProd μ₁ y = (∏ j ∈ Finset.range μ₁, (y - (j : ℝ))) * (y - (μ₁ : ℝ)) := by
    rw [descProd, Finset.prod_range_succ]
  rw [h1, h2]
  ring

private lemma sum_Icc_descProd (lam₁ lam₂ μ₁ : ℕ) (h : lam₂ ≤ lam₁) :
    ((μ₁ : ℝ) + 1) * ∑ y ∈ Finset.Icc lam₂ lam₁, ∏ j ∈ Finset.range μ₁, ((y : ℝ) - (j : ℝ)) =
      descProd μ₁ ((lam₁ : ℝ) + 1) - descProd μ₁ (lam₂ : ℝ) := by
  rw [Finset.mul_sum]
  have hcongr : ∑ x ∈ Finset.Icc lam₂ lam₁,
      ((μ₁ : ℝ) + 1) * ∏ j ∈ Finset.range μ₁, ((x : ℝ) - (j : ℝ)) =
      ∑ x ∈ Finset.Icc lam₂ lam₁,
        (descProd μ₁ (((x + 1 : ℕ) : ℝ)) - descProd μ₁ (x : ℝ)) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, descProd_succ_sub]
  rw [hcongr, Finset.sum_Icc_sub h (fun y : ℕ ↦ descProd μ₁ (y : ℝ)), Nat.cast_add, Nat.cast_one]

/-- Telescoping average representation of `twoRowSkewRatioFormula` for `μ₁ < λ₂ ≤ λ₁`:
`twoRowSkewRatioFormula λ₁ λ₂ μ₁ =
  ((μ₁ + 1) / (λ₁ - λ₂ + 1)) * ∑_{y=λ₂}^{λ₁} ∏_{j < μ₁} (y - j) / (λ₁ + λ₂ - j)`. -/
theorem twoRowSkewRatioFormula_eq_avg {lam₁ lam₂ μ₁ : ℕ} (h : lam₂ ≤ lam₁) (hμ : μ₁ < lam₂) :
    twoRowSkewRatioFormula lam₁ lam₂ μ₁ =
      ((μ₁ : ℝ) + 1) / ((lam₁ - lam₂ + 1 : ℕ) : ℝ) *
        ∑ y ∈ Finset.Icc lam₂ lam₁,
          ∏ j ∈ Finset.range μ₁, (((y : ℝ) - (j : ℝ)) / ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ))) := by
  have hprod_div : ∀ y ∈ Finset.Icc lam₂ lam₁,
      (∏ j ∈ Finset.range μ₁, (((y : ℝ) - (j : ℝ)) / ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ)))) =
        (∏ j ∈ Finset.range μ₁, ((y : ℝ) - (j : ℝ))) /
          (∏ j ∈ Finset.range μ₁, ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ))) :=
    fun y _ ↦ Finset.prod_div_distrib (fun j : ℕ ↦ (y : ℝ) - (j : ℝ))
      (fun j : ℕ ↦ (lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ))
  rw [Finset.sum_congr rfl hprod_div, ← Finset.sum_div]
  have hsum := sum_Icc_descProd lam₁ lam₂ μ₁ h
  have hF1 : descProd μ₁ ((lam₁ : ℝ) + 1) =
      ((lam₁ + 1 : ℝ) * (lam₁ ! : ℝ)) / ((lam₁ - μ₁)! : ℝ) := by
    have hcongr : descProd μ₁ ((lam₁ : ℝ) + 1) =
        ∏ k ∈ Finset.range (μ₁ + 1), (((lam₁ + 1 : ℕ) : ℝ) - (k : ℝ)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      push_cast
      rfl
    rw [hcongr, prod_range_sub_real_eq_div (by omega)]
    have hsub : lam₁ + 1 - (μ₁ + 1) = lam₁ - μ₁ := by omega
    rw [hsub, Nat.factorial_succ]
    push_cast
    ring
  have hF2 : descProd μ₁ (lam₂ : ℝ) =
      ((lam₂ : ℝ) * ((lam₂ - 1)! : ℝ)) / ((lam₂ - μ₁ - 1)! : ℝ) := by
    rw [descProd, prod_range_sub_real_eq_div hμ]
    have hsub : lam₂ - (μ₁ + 1) = lam₂ - μ₁ - 1 := by omega
    have hfac : (lam₂ : ℝ) * ((lam₂ - 1)! : ℝ) = (lam₂ ! : ℝ) := by
      have hpos : lam₂ ≠ 0 := by omega
      have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred hpos)
      push_cast at hnat
      exact hnat
    rw [hsub, hfac]
  have hden : ∏ j ∈ Finset.range μ₁, ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ)) =
      ((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - μ₁)! : ℝ) := by
    have hcongr : ∏ j ∈ Finset.range μ₁, ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ)) =
        ∏ j ∈ Finset.range μ₁, (((lam₁ + lam₂ : ℕ) : ℝ) - (j : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      rfl
    rw [hcongr, prod_range_sub_real_eq_div (by omega)]
  have hdiff : ((lam₁ - lam₂ + 1 : ℕ) : ℝ) = (lam₁ : ℝ) - (lam₂ : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub h, Nat.cast_one]
  have hdiff_ne : (lam₁ : ℝ) - (lam₂ : ℝ) + 1 ≠ 0 := by
    rw [← hdiff]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hf1 : ((lam₁ - μ₁)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((lam₂ - μ₁ - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((lam₁ + lam₂)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : ((lam₁ + lam₂ - μ₁)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [twoRowSkewRatioFormula_def]
  calc
    (((lam₁ + 1 : ℝ) * (lam₁ ! : ℝ) * ((lam₂ - μ₁ - 1)! : ℝ) -
        (lam₂ : ℝ) * ((lam₁ - μ₁)! : ℝ) * ((lam₂ - 1)! : ℝ)) *
      ((lam₁ + lam₂ - μ₁)! : ℝ)) /
    (((lam₁ : ℝ) - (lam₂ : ℝ) + 1) * ((lam₁ + lam₂)! : ℝ) *
      ((lam₁ - μ₁)! : ℝ) * ((lam₂ - μ₁ - 1)! : ℝ))
      = ((((lam₁ + 1 : ℝ) * (lam₁ ! : ℝ)) / ((lam₁ - μ₁)! : ℝ) -
          ((lam₂ : ℝ) * ((lam₂ - 1)! : ℝ)) / ((lam₂ - μ₁ - 1)! : ℝ)) /
          (((lam₁ : ℝ) - (lam₂ : ℝ) + 1) *
            (((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - μ₁)! : ℝ)))) := by
          field_simp
    _ = ((μ₁ : ℝ) + 1) / ((lam₁ - lam₂ + 1 : ℕ) : ℝ) *
          ((∑ y ∈ Finset.Icc lam₂ lam₁, ∏ j ∈ Finset.range μ₁, ((y : ℝ) - (j : ℝ))) /
            ∏ j ∈ Finset.range μ₁, ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ))) := by
          rw [← hF1, ← hF2, ← hsum, ← hden, ← hdiff]
          ring

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih hs0 hsg) (Finset.prod_nonneg hs0) (ha0.trans hag)

/-- Limit of `twoRowSkewRatioFormula` (`eq-flq-eqlim` in Lemma 4.3, Section 4.3):
as `(λ₁, λ₂) → (∞, ∞)` with `λ₂ ≤ λ₁ ≤ λ₂ + r`,
`twoRowSkewRatioFormula λ₁ λ₂ μ₁ → (μ₁ + 1) / 2 ^ μ₁`. -/
theorem tendsto_twoRowSkewRatioFormula (μ₁ r : ℕ) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ twoRowSkewRatioFormula p.1 p.2 μ₁)
      (boundedDiffFilter r) (𝓝 (((μ₁ : ℝ) + 1) / (2 : ℝ) ^ μ₁)) := by
  let low : ℕ × ℕ → ℝ := fun p ↦ ((μ₁ : ℝ) + 1) *
    ∏ j ∈ Finset.range μ₁,
      ((1 * (p.2 : ℝ) + (-(j : ℝ))) / (2 * (p.2 : ℝ) + ((r : ℝ) - (j : ℝ))))
  let high : ℕ × ℕ → ℝ := fun p ↦ ((μ₁ : ℝ) + 1) *
    ∏ j ∈ Finset.range μ₁,
      ((1 * (p.2 : ℝ) + ((r : ℝ) - (j : ℝ))) / (2 * (p.2 : ℝ) + (-(j : ℝ))))
  have hhalf : ((μ₁ : ℝ) + 1) * ∏ _j ∈ Finset.range μ₁, (1 / 2 : ℝ) =
      ((μ₁ : ℝ) + 1) / (2 : ℝ) ^ μ₁ := by
    rw [Finset.prod_const, Finset.card_range, one_div, inv_pow, div_eq_mul_inv]
  have hlow_lim : Filter.Tendsto low (boundedDiffFilter r)
      (𝓝 (((μ₁ : ℝ) + 1) / (2 : ℝ) ^ μ₁)) := by
    rw [← hhalf]
    refine tendsto_const_nhds.mul (tendsto_finsetProd (Finset.range μ₁) fun j _ ↦ ?_)
    exact (tendsto_linear_ratio_atTop 2 1 (-(j : ℝ)) ((r : ℝ) - (j : ℝ)) (by norm_num)).comp
      (tendsto_snd_boundedDiffFilter r)
  have hhigh_lim : Filter.Tendsto high (boundedDiffFilter r)
      (𝓝 (((μ₁ : ℝ) + 1) / (2 : ℝ) ^ μ₁)) := by
    rw [← hhalf]
    refine tendsto_const_nhds.mul (tendsto_finsetProd (Finset.range μ₁) fun j _ ↦ ?_)
    exact (tendsto_linear_ratio_atTop 2 1 ((r : ℝ) - (j : ℝ)) (-(j : ℝ)) (by norm_num)).comp
      (tendsto_snd_boundedDiffFilter r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · rw [eventually_boundedDiffFilter_iff]
    refine ⟨μ₁ + 1, fun lam₁ lam₂ h2 hle hbd ↦ ?_⟩
    rw [twoRowSkewRatioFormula_eq_avg hle (by omega)]
    have hterm : ∀ y ∈ Finset.Icc lam₂ lam₁,
        ∏ j ∈ Finset.range μ₁,
            ((1 * (lam₂ : ℝ) + (-(j : ℝ))) / (2 * (lam₂ : ℝ) + ((r : ℝ) - (j : ℝ)))) ≤
          ∏ j ∈ Finset.range μ₁,
            (((y : ℝ) - (j : ℝ)) / ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ))) := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
      refine finset_prod_le_prod_real (Finset.range μ₁) _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · have hjlt : j < μ₁ := Finset.mem_range.mp hj
        have hlam₂_pos : (1 : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ lam₂)
        have h1 : (j : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (by omega)
        have h2' : 0 < 2 * (lam₂ : ℝ) + ((r : ℝ) - (j : ℝ)) := by
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          linarith
        exact div_nonneg (by linarith) h2'.le
      · have hjlt : j < μ₁ := Finset.mem_range.mp hj
        have hlam₂_pos : (1 : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ lam₂)
        have hjR : (j : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (by omega)
        have hyR : (lam₂ : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hy1
        have h1R : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr hle
        have hbdR : (lam₁ : ℝ) ≤ (lam₂ : ℝ) + (r : ℝ) := by exact_mod_cast hbd
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hden : 0 < (lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ) := by linarith
        exact div_le_div₀ (by linarith) (by linarith) hden (by linarith)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
    have hcard : ((lam₁ + 1 - lam₂ : ℕ) : ℝ) = ((lam₁ - lam₂ + 1 : ℕ) : ℝ) := by
      congr 1
      omega
    have hc_pos : 0 < ((lam₁ - lam₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hμ_nn : 0 ≤ ((μ₁ : ℝ) + 1) / ((lam₁ - lam₂ + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum hμ_nn
    rw [hcard] at hmul
    have hcancel : ((μ₁ : ℝ) + 1) / ((lam₁ - lam₂ + 1 : ℕ) : ℝ) *
        (((lam₁ - lam₂ + 1 : ℕ) : ℝ) *
          ∏ j ∈ Finset.range μ₁,
            ((1 * (lam₂ : ℝ) + (-(j : ℝ))) / (2 * (lam₂ : ℝ) + ((r : ℝ) - (j : ℝ))))) =
        low (lam₁, lam₂) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hc_pos.ne']
    rwa [hcancel] at hmul
  · rw [eventually_boundedDiffFilter_iff]
    refine ⟨μ₁ + 1, fun lam₁ lam₂ h2 hle hbd ↦ ?_⟩
    rw [twoRowSkewRatioFormula_eq_avg hle (by omega)]
    have hterm : ∀ y ∈ Finset.Icc lam₂ lam₁,
        ∏ j ∈ Finset.range μ₁,
            (((y : ℝ) - (j : ℝ)) / ((lam₁ : ℝ) + (lam₂ : ℝ) - (j : ℝ))) ≤
          ∏ j ∈ Finset.range μ₁,
            ((1 * (lam₂ : ℝ) + ((r : ℝ) - (j : ℝ))) / (2 * (lam₂ : ℝ) + (-(j : ℝ)))) := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
      refine finset_prod_le_prod_real (Finset.range μ₁) _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · have hjlt : j < μ₁ := Finset.mem_range.mp hj
        have hjR : (j : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (by omega)
        have hyR : (lam₂ : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hy1
        have h1R : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr hle
        exact div_nonneg (by linarith) (by linarith)
      · have hjlt : j < μ₁ := Finset.mem_range.mp hj
        have hlam₂_pos : (1 : ℝ) ≤ (lam₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ lam₂)
        have hjR : (j : ℝ) ≤ (lam₂ : ℝ) := Nat.cast_le.mpr (by omega)
        have hy1R : (y : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr hy2
        have h1R : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr hle
        have hbdR : (lam₁ : ℝ) ≤ (lam₂ : ℝ) + (r : ℝ) := by exact_mod_cast hbd
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hden : 0 < 2 * (lam₂ : ℝ) + (-(j : ℝ)) := by linarith
        exact div_le_div₀ (by linarith) (by linarith) hden (by linarith)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
    have hcard : ((lam₁ + 1 - lam₂ : ℕ) : ℝ) = ((lam₁ - lam₂ + 1 : ℕ) : ℝ) := by
      congr 1
      omega
    have hc_pos : 0 < ((lam₁ - lam₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hμ_nn : 0 ≤ ((μ₁ : ℝ) + 1) / ((lam₁ - lam₂ + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum hμ_nn
    rw [hcard] at hmul
    have hcancel : ((μ₁ : ℝ) + 1) / ((lam₁ - lam₂ + 1 : ℕ) : ℝ) *
        (((lam₁ - lam₂ + 1 : ℕ) : ℝ) *
          ∏ j ∈ Finset.range μ₁,
            ((1 * (lam₂ : ℝ) + ((r : ℝ) - (j : ℝ))) / (2 * (lam₂ : ℝ) + (-(j : ℝ))))) =
        high (lam₁, lam₂) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hc_pos.ne']
    rwa [hcancel] at hmul

/-- Fixed-`λ₂` limit of the two-row skew ratio when `λ₂ ≤ a` (Section 4.4.1): as `λ₁ → ∞`, the
ratio tends to `1`. -/
theorem tendsto_twoRowSkewRatio_atTop_of_le (lam₂ a : ℕ) :
    Filter.Tendsto
      (fun lam₁ : ℕ ↦
        (((lam₁ + lam₂ - a)! : ℝ) / ((lam₁ + lam₂)! : ℝ)) *
          (((lam₁ + 1)! : ℝ) / (((lam₁ - a)! : ℝ) * ((lam₁ : ℝ) - (lam₂ : ℝ) + 1))))
      Filter.atTop (𝓝 1) := by
  have hp : Filter.Tendsto
      (fun lam₁ : ℕ ↦
        (∏ j ∈ Finset.range a,
            ((1 * (lam₁ : ℝ) + (-(j : ℝ))) / (1 * (lam₁ : ℝ) + ((lam₂ : ℝ) - (j : ℝ))))) *
          ((1 * (lam₁ : ℝ) + 1) / (1 * (lam₁ : ℝ) + (1 - (lam₂ : ℝ)))))
      Filter.atTop (𝓝 ((∏ _j ∈ Finset.range a, (1 / 1 : ℝ)) * (1 / 1))) := by
    refine Filter.Tendsto.mul (tendsto_finsetProd (Finset.range a) fun j _ ↦ ?_) ?_
    · exact tendsto_linear_ratio_atTop 1 1 (-(j : ℝ)) ((lam₂ : ℝ) - (j : ℝ)) one_ne_zero
    · exact tendsto_linear_ratio_atTop 1 1 1 (1 - (lam₂ : ℝ)) one_ne_zero
  simp only [div_one, Finset.prod_const_one, mul_one] at hp
  refine hp.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨a + lam₂ + 1, fun lam₁ hlam ↦ ?_⟩
  have h1 : ((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - a)! : ℝ) =
      ∏ j ∈ Finset.range a, (((lam₁ + lam₂ : ℕ) : ℝ) - (j : ℝ)) :=
    (prod_range_sub_real_eq_div (by omega)).symm
  have h2 : ((lam₁ + 1)! : ℝ) / ((lam₁ - a)! : ℝ) =
      ((lam₁ : ℝ) + 1) * ∏ j ∈ Finset.range a, ((lam₁ : ℝ) - (j : ℝ)) := by
    have hcongr : ((lam₁ + 1)! : ℝ) / ((lam₁ - a)! : ℝ) =
        ∏ j ∈ Finset.range (a + 1), (((lam₁ + 1 : ℕ) : ℝ) - (j : ℝ)) := by
      have hsub : lam₁ + 1 - (a + 1) = lam₁ - a := by omega
      rw [← hsub]
      exact (prod_range_sub_real_eq_div (by omega)).symm
    rw [hcongr, Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    have hshift : ∏ k ∈ Finset.range a, ((lam₁ : ℝ) + 1 - ((k : ℝ) + 1)) =
        ∏ j ∈ Finset.range a, ((lam₁ : ℝ) - (j : ℝ)) :=
      Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hshift, mul_comm]
  have hf1 : ((lam₁ + lam₂)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((lam₁ + lam₂ - a)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((lam₁ - a)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiff : ((lam₁ : ℝ) - (lam₂ : ℝ) + 1) ≠ 0 := by
    have h12 : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have hprod_eq : (∏ j ∈ Finset.range a,
      ((1 * (lam₁ : ℝ) + (-(j : ℝ))) / (1 * (lam₁ : ℝ) + ((lam₂ : ℝ) - (j : ℝ))))) =
      (∏ j ∈ Finset.range a, ((lam₁ : ℝ) - (j : ℝ))) /
        (∏ j ∈ Finset.range a, (((lam₁ + lam₂ : ℕ) : ℝ) - (j : ℝ))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hprod_eq, ← h1]
  have hlin : (1 * (lam₁ : ℝ) + 1) / (1 * (lam₁ : ℝ) + (1 - (lam₂ : ℝ))) =
      ((lam₁ : ℝ) + 1) / ((lam₁ : ℝ) - (lam₂ : ℝ) + 1) := by ring
  rw [hlin]
  set P := ∏ j ∈ Finset.range a, ((lam₁ : ℝ) - (j : ℝ))
  have hnum : P * ((lam₁ : ℝ) + 1) = ((lam₁ + 1)! : ℝ) / ((lam₁ - a)! : ℝ) := by
    rw [h2]
    ring
  calc
    P / (((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - a)! : ℝ)) *
        (((lam₁ : ℝ) + 1) / ((lam₁ : ℝ) - (lam₂ : ℝ) + 1))
      = (P * ((lam₁ : ℝ) + 1)) /
          ((((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - a)! : ℝ)) *
            ((lam₁ : ℝ) - (lam₂ : ℝ) + 1)) := div_mul_div_comm _ _ _ _
    _ = (((lam₁ + 1)! : ℝ) / ((lam₁ - a)! : ℝ)) /
          ((((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - a)! : ℝ)) *
            ((lam₁ : ℝ) - (lam₂ : ℝ) + 1)) := by rw [hnum]
    _ = (((lam₁ + lam₂ - a)! : ℝ) / ((lam₁ + lam₂)! : ℝ)) *
          (((lam₁ + 1)! : ℝ) / (((lam₁ - a)! : ℝ) * ((lam₁ : ℝ) - (lam₂ : ℝ) + 1))) := by
          field_simp

/-- Fixed-`λ₂` limit of `twoRowSkewRatioFormula` when `a < λ₂` (Section 4.4.1): as `λ₁ → ∞`,
`twoRowSkewRatioFormula λ₁ λ₂ a → 1`. -/
theorem tendsto_twoRowSkewRatioFormula_atTop_of_lt (lam₂ a : ℕ) (h : a < lam₂) :
    Filter.Tendsto (fun lam₁ : ℕ ↦ twoRowSkewRatioFormula lam₁ lam₂ a)
      Filter.atTop (𝓝 1) := by
  let C : ℝ := ∏ j ∈ Finset.range (a + 1), ((lam₂ : ℝ) - (j : ℝ))
  have ht1 : Filter.Tendsto
      (fun lam₁ : ℕ ↦
        ((1 * (lam₁ : ℝ) + 1) / (1 * (lam₁ : ℝ) + (1 - (lam₂ : ℝ)))) *
          ∏ j ∈ Finset.range a,
            ((1 * (lam₁ : ℝ) + (-(j : ℝ))) / (1 * (lam₁ : ℝ) + ((lam₂ : ℝ) - (j : ℝ)))))
      Filter.atTop (𝓝 ((1 / 1) * ∏ _j ∈ Finset.range a, (1 / 1 : ℝ))) := by
    refine Filter.Tendsto.mul
      (tendsto_linear_ratio_atTop 1 1 1 (1 - (lam₂ : ℝ)) one_ne_zero)
      (tendsto_finsetProd (Finset.range a) fun j _ ↦
        tendsto_linear_ratio_atTop 1 1 (-(j : ℝ)) ((lam₂ : ℝ) - (j : ℝ)) one_ne_zero)
  have ht2 : Filter.Tendsto
      (fun lam₁ : ℕ ↦
        C * ((0 * (lam₁ : ℝ) + 1) / (1 * (lam₁ : ℝ) + (1 - (lam₂ : ℝ)))) *
          ∏ j ∈ Finset.range a,
            ((0 * (lam₁ : ℝ) + 1) / (1 * (lam₁ : ℝ) + ((lam₂ : ℝ) - (j : ℝ)))))
      Filter.atTop (𝓝 (C * (0 / 1) * ∏ _j ∈ Finset.range a, (0 / 1 : ℝ))) := by
    refine Filter.Tendsto.mul
      (tendsto_const_nhds.mul
        (tendsto_linear_ratio_atTop 1 0 1 (1 - (lam₂ : ℝ)) one_ne_zero))
      (tendsto_finsetProd (Finset.range a) fun j _ ↦
        tendsto_linear_ratio_atTop 1 0 1 ((lam₂ : ℝ) - (j : ℝ)) one_ne_zero)
  have hsub := ht1.sub ht2
  simp only [div_one, mul_zero, zero_mul, Finset.prod_const_one, mul_one, sub_zero]
    at hsub
  refine hsub.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨lam₂ + 1, fun lam₁ hlam ↦ ?_⟩
  have h1 : ((lam₁ + 1)! : ℝ) / ((lam₁ - a)! : ℝ) =
      ((lam₁ : ℝ) + 1) * ∏ j ∈ Finset.range a, ((lam₁ : ℝ) - (j : ℝ)) := by
    have hcongr : ((lam₁ + 1)! : ℝ) / ((lam₁ - a)! : ℝ) =
        ∏ j ∈ Finset.range (a + 1), (((lam₁ + 1 : ℕ) : ℝ) - (j : ℝ)) := by
      have hsub_eq : lam₁ + 1 - (a + 1) = lam₁ - a := by omega
      rw [← hsub_eq]
      exact (prod_range_sub_real_eq_div (by omega)).symm
    rw [hcongr, Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    have hshift : ∏ k ∈ Finset.range a, ((lam₁ : ℝ) + 1 - ((k : ℝ) + 1)) =
        ∏ j ∈ Finset.range a, ((lam₁ : ℝ) - (j : ℝ)) :=
      Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hshift, mul_comm]
  have h2 : C = (lam₂ ! : ℝ) / ((lam₂ - a - 1)! : ℝ) := by
    rw [show C = ∏ j ∈ Finset.range (a + 1), ((lam₂ : ℝ) - (j : ℝ)) from rfl,
      prod_range_sub_real_eq_div h]
    have hsub_eq : lam₂ - (a + 1) = lam₂ - a - 1 := by omega
    rw [hsub_eq]
  have h3 : ((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - a)! : ℝ) =
      ∏ j ∈ Finset.range a, (((lam₁ + lam₂ : ℕ) : ℝ) - (j : ℝ)) :=
    (prod_range_sub_real_eq_div (by omega)).symm
  have hf1 : ((lam₁ - a)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((lam₂ - a - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((lam₁ + lam₂)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : ((lam₁ + lam₂ - a)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_lam₂ : (lam₂ : ℝ) * ((lam₂ - 1)! : ℝ) = (lam₂ ! : ℝ) := by
    have hpos : lam₂ ≠ 0 := by omega
    have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.mul_factorial_pred hpos)
    push_cast at hnat
    exact hnat
  have hdiff : ((lam₁ : ℝ) - (lam₂ : ℝ) + 1) ≠ 0 := by
    have h12 : (lam₂ : ℝ) ≤ (lam₁ : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have hp1 : (∏ j ∈ Finset.range a,
      ((1 * (lam₁ : ℝ) + (-(j : ℝ))) / (1 * (lam₁ : ℝ) + ((lam₂ : ℝ) - (j : ℝ))))) =
      (∏ j ∈ Finset.range a, ((lam₁ : ℝ) - (j : ℝ))) /
        (∏ j ∈ Finset.range a, (((lam₁ + lam₂ : ℕ) : ℝ) - (j : ℝ))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have hp2 : (∏ j ∈ Finset.range a,
      ((0 + 1) / (1 * (lam₁ : ℝ) + ((lam₂ : ℝ) - (j : ℝ))))) =
      1 / (∏ j ∈ Finset.range a, (((lam₁ + lam₂ : ℕ) : ℝ) - (j : ℝ))) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    rw [inv_eq_one_div]
    ring
  have hden_prod : (∏ j ∈ Finset.range a, (((lam₁ + lam₂ : ℕ) : ℝ) - (j : ℝ))) ≠ 0 := by
    rw [← h3]
    exact div_ne_zero hf3 hf4
  rw [hp1, hp2]
  set P := ∏ j ∈ Finset.range a, ((lam₁ : ℝ) - (j : ℝ))
  set Q := ∏ j ∈ Finset.range a, (((lam₁ + lam₂ : ℕ) : ℝ) - (j : ℝ))
  have h1' : ((lam₁ : ℝ) + 1) * P = ((lam₁ + 1)! : ℝ) / ((lam₁ - a)! : ℝ) := h1.symm
  have h3' : Q = ((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - a)! : ℝ) := h3.symm
  have hlin1 : (1 * (lam₁ : ℝ) + 1) / (1 * (lam₁ : ℝ) + (1 - (lam₂ : ℝ))) =
      ((lam₁ : ℝ) + 1) / ((lam₁ : ℝ) - (lam₂ : ℝ) + 1) := by ring
  have hlin2 : (0 + 1) / (1 * (lam₁ : ℝ) + (1 - (lam₂ : ℝ))) =
      1 / ((lam₁ : ℝ) - (lam₂ : ℝ) + 1) := by ring
  rw [hlin1, hlin2]
  have h1lam : ((lam₁ + 1)! : ℝ) = ((lam₁ : ℝ) + 1) * (lam₁ ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  calc
    (((lam₁ : ℝ) + 1) / ((lam₁ : ℝ) - (lam₂ : ℝ) + 1)) * (P / Q) -
        C * (1 / ((lam₁ : ℝ) - (lam₂ : ℝ) + 1)) * (1 / Q)
      = ((((lam₁ : ℝ) + 1) * P) - C) / (((lam₁ : ℝ) - (lam₂ : ℝ) + 1) * Q) := by
          field_simp
    _ = ((((lam₁ + 1)! : ℝ) / ((lam₁ - a)! : ℝ)) -
          ((lam₂ ! : ℝ) / ((lam₂ - a - 1)! : ℝ))) /
          (((lam₁ : ℝ) - (lam₂ : ℝ) + 1) *
            (((lam₁ + lam₂)! : ℝ) / ((lam₁ + lam₂ - a)! : ℝ))) := by
          rw [h1', h2, h3']
    _ = twoRowSkewRatioFormula lam₁ lam₂ a := by
          rw [twoRowSkewRatioFormula_def, ← hfac_lam₂]
          field_simp
          rw [h1lam]
          ring

end

end Papers.arxiv_2501_11073
