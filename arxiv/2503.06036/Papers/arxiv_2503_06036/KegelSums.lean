module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyu Zhou, Qingguo Li, "Some Consistent
   Power Constructions", arXiv:2503.06036, https://arxiv.org/abs/2503.06036. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06036.Kegelspitze

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 4): Jones Linear Sums in Total Kegelspitzen (`arXiv:2503.06036`)

This module formalizes Jones's finitely linear sums in total dcpo kegelspitzen (`main.tex:709-726`):
Proposition `KegelEqua` (i)–(iv), merging, weight/point monotonicity, and syntactic term evaluation
(`kegelTotalSumTerm`).

## Main definitions
- `Papers.arxiv_2503_06036.kegelNormSum`, `Papers.arxiv_2503_06036.kegelTotalSum`,
  `Papers.arxiv_2503_06036.kegelFinSum`: Jones's finite linear sums in a total dcpo
  kegelspitze (`main.tex:709-711`).
- `Papers.arxiv_2503_06036.kegelTotalSumTerm`: syntactic `DTerm` realizing `kegelTotalSum`.

## Main results
- `Papers.arxiv_2503_06036.kegelTotalSum_bary`, `Papers.arxiv_2503_06036.kegelTotalSum_bind`,
  `Papers.arxiv_2503_06036.kegelTotalSum_perm`, `Papers.arxiv_2503_06036.kegelTotalSum_smul`:
  Proposition `KegelEqua` (i)–(iv) (`main.tex:713-726`).
- `Papers.arxiv_2503_06036.kegelTotalSum_merge`,
  `Papers.arxiv_2503_06036.kegelTotalSum_mono_pts`,
  `Papers.arxiv_2503_06036.kegelTotalSum_mono_head_weight`: merging and monotonicity laws.
- `Papers.arxiv_2503_06036.kegelTotalSum_eq_evalTotal`: syntactic term-evaluation bridge.
-/

public section

namespace Papers.arxiv_2503_06036

open Set

universe u

/-! ### 1. Jones Linear Sums in a Total Kegelspitze and Proposition `KegelEqua` -/

section TotalKegelSums

variable {M : Type u} [PartialOrder M] [IsDcpo M]

/-- Scale the real weights of a list `l : List (ℝ × M)` by `c : ℝ`. -/
@[expose] def scaleKegelList {α : Type*} (c : ℝ) (l : List (ℝ × α)) : List (ℝ × α) :=
  l.map fun p ↦ (c * p.1, p.2)

/-- Scaling the empty list gives the empty list. -/
@[simp] theorem scaleKegelList_nil {α : Type*} (c : ℝ) :
    scaleKegelList c ([] : List (ℝ × α)) = [] := rfl

/-- Scaling a cons list scales the head weight and the tail. -/
@[simp] theorem scaleKegelList_cons {α : Type*} (c : ℝ) (p : ℝ × α) (l : List (ℝ × α)) :
    scaleKegelList c (p :: l) = (c * p.1, p.2) :: scaleKegelList c l := rfl

/-- Length of a scaled list. -/
@[simp] theorem scaleKegelList_length {α : Type*} (c : ℝ) (l : List (ℝ × α)) :
    (scaleKegelList c l).length = l.length := List.length_map _

/-- Scaling commutes with mapping the second component. -/
theorem scaleKegelList_map_snd {α β : Type*} (c : ℝ) (l : List (ℝ × α)) (g : α → β) :
    scaleKegelList c (l.map fun p ↦ (p.1, g p.2)) =
      (scaleKegelList c l).map fun p ↦ (p.1, g p.2) := by
  simp [scaleKegelList]

/-- Scaling a list constructed by mapping pairs scales the weight function. -/
theorem scaleKegelList_map_pair {ι α : Type*} (c : ℝ) (l : List ι) (r : ι → ℝ) (x : ι → α) :
    scaleKegelList c (l.map fun i ↦ (r i, x i)) = l.map fun i ↦ (c * r i, x i) := by
  simp [scaleKegelList]

/-- Sum of weights in a scaled list. -/
theorem scaleKegelList_sum {α : Type*} (c : ℝ) (l : List (ℝ × α)) :
    ((scaleKegelList c l).map Prod.fst).sum = c * (l.map Prod.fst).sum := by
  induction l with
  | nil => simp [scaleKegelList]
  | cons p xs ih =>
    change c * p.1 + ((scaleKegelList c xs).map Prod.fst).sum =
      c * (p.1 + (xs.map Prod.fst).sum)
    rw [ih]; ring

/-- Nonnegativity of weights in a scaled list. -/
theorem scaleKegelList_nonneg {α : Type*} {c : ℝ} (hc : 0 ≤ c) {l : List (ℝ × α)}
    (hl : ∀ p ∈ l, 0 ≤ p.1) : ∀ p ∈ scaleKegelList c l, 0 ≤ p.1 := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  exact mul_nonneg hc (hl q hq)

/-- Composition of weight scalings. -/
theorem scaleKegelList_comp {α : Type*} (c₁ c₂ : ℝ) (l : List (ℝ × α)) :
    scaleKegelList c₁ (scaleKegelList c₂ l) = scaleKegelList (c₁ * c₂) l := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    change (c₁ * (c₂ * p.1), p.2) :: scaleKegelList c₁ (scaleKegelList c₂ xs) =
      (c₁ * c₂ * p.1, p.2) :: scaleKegelList (c₁ * c₂) xs
    rw [mul_assoc, ih]

/-- Scaling by `1` is the identity. -/
theorem scaleKegelList_one {α : Type*} (l : List (ℝ × α)) : scaleKegelList 1 l = l := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    change (1 * p.1, p.2) :: scaleKegelList 1 xs = p :: xs
    rw [one_mul, ih]

/-- Sum of nonnegative list weights is nonnegative. -/
theorem list_fst_sum_nonneg {α : Type*} {l : List (ℝ × α)} (hl : ∀ p ∈ l, 0 ≤ p.1) :
    0 ≤ (l.map Prod.fst).sum := by
  induction l with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hl p List.mem_cons_self) (ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq))

private theorem list_map_fst_snd {α β : Type*} (f : α → β) (l : List (ℝ × α)) :
    (l.map fun p ↦ (p.1, f p.2)).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons p xs ih => simp [ih]

private theorem list_map_sum_toList {ι α : Type*} [AddCommMonoid α] (s : Finset ι) (f : ι → α) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

/-- Jones's normalized finite linear sum `∑ r_i x_i` when `∑ r_i = 1` (`main.tex:710`). -/
noncomputable def kegelNormSum (B : DcpoAlgebra kegelTheory M) :
    (l : List (ℝ × M)) → (∀ p ∈ l, 0 ≤ p.1) → (l.map Prod.fst).sum = 1 → M
  | [], _, hsum => absurd hsum (by norm_num)
  | (r, x) :: xs, hnn, hsum =>
    have hr0 : 0 ≤ r := hnn (r, x) List.mem_cons_self
    have hxs_nn : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
    have hsum' : r + (xs.map Prod.fst).sum = 1 := by simpa using hsum
    have hr1 : r ≤ 1 := by linarith [list_fst_sum_nonneg hxs_nn]
    if hr : r = 1 then x
    else
      have h1r : 0 < 1 - r := by linarith [lt_of_le_of_ne hr1 hr]
      have hsc_sum : ((scaleKegelList (1 / (1 - r)) xs).map Prod.fst).sum = 1 := by
        rw [scaleKegelList_sum]
        have hxs_sum : (xs.map Prod.fst).sum = 1 - r := by linarith
        rw [hxs_sum]; field_simp [ne_of_gt h1r]
      tBary B ⟨r, hr0, hr1⟩ x
        (kegelNormSum B (scaleKegelList (1 / (1 - r)) xs)
          (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) hxs_nn) hsc_sum)
termination_by l => l.length
decreasing_by simp [scaleKegelList]

private theorem kegelNormSum_congr (B : DcpoAlgebra kegelTheory M) {l₁ l₂ : List (ℝ × M)}
    (hl : l₁ = l₂) (h₁ : ∀ p ∈ l₁, 0 ≤ p.1) (hs₁ : (l₁.map Prod.fst).sum = 1)
    (h₂ : ∀ p ∈ l₂, 0 ≤ p.1) (hs₂ : (l₂.map Prod.fst).sum = 1) :
    kegelNormSum B l₁ h₁ hs₁ = kegelNormSum B l₂ h₂ hs₂ := by
  subst hl; rfl

/-- Jones's sub-convex finite linear sum `∑ r_i x_i` when `∑ r_i ≤ 1` (`main.tex:709-711`). -/
noncomputable def kegelTotalSum (B : DcpoAlgebra kegelTheory M) (l : List (ℝ × M))
    (hnn : ∀ p ∈ l, 0 ≤ p.1) (hsum : (l.map Prod.fst).sum ≤ 1) : M :=
  let s := (l.map Prod.fst).sum
  if hs : s = 0 then tZero B
  else
    have hspos : 0 < s := lt_of_le_of_ne (list_fst_sum_nonneg hnn) (Ne.symm hs)
    have hsc : ((scaleKegelList (1 / s) l).map Prod.fst).sum = 1 := by
      rw [scaleKegelList_sum]; change 1 / s * s = 1; field_simp [ne_of_gt hspos]
    tSMul B ⟨s, le_of_lt hspos, hsum⟩
      (kegelNormSum B (scaleKegelList (1 / s) l)
        (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt hspos)) hnn) hsc)

/-- `kegelTotalSum` is proof-irrelevant and congruence-respecting. -/
theorem kegelTotalSum_congr (B : DcpoAlgebra kegelTheory M) {l₁ l₂ : List (ℝ × M)}
    (hl : l₁ = l₂) (h₁ : ∀ p ∈ l₁, 0 ≤ p.1) (hs₁ : (l₁.map Prod.fst).sum ≤ 1)
    (h₂ : ∀ p ∈ l₂, 0 ≤ p.1) (hs₂ : (l₂.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B l₁ h₁ hs₁ = kegelTotalSum B l₂ h₂ hs₂ := by
  subst hl; rfl

/-- `kegelTotalSum` of the empty list is `0`. -/
theorem kegelTotalSum_nil (B : DcpoAlgebra kegelTheory M) :
    kegelTotalSum B [] (by simp) (by simp) = tZero B := by
  simp [kegelTotalSum]

/-- `kegelTotalSum` when the total weight is `0` equals `0`. -/
theorem kegelTotalSum_of_sum_zero (B : DcpoAlgebra kegelTheory M) (l : List (ℝ × M))
    (hnn : ∀ p ∈ l, 0 ≤ p.1) (hsum : (l.map Prod.fst).sum = 0) :
    kegelTotalSum B l hnn (by linarith) = tZero B := by
  simp [kegelTotalSum, hsum]

/-- `kegelTotalSum` of a single entry `(r, x)` equals `r ⋆ x`. -/
theorem kegelTotalSum_singleton (B : DcpoAlgebra kegelTheory M) (r : unitInterval) (x : M) :
    kegelTotalSum B [(r.1, x)] (by simp [r.2.1]) (by simp [r.2.2]) = tSMul B r x := by
  unfold kegelTotalSum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split_ifs with hr
  · have hr0 : r = 0 := Subtype.ext hr
    rw [hr0, tSMul_zero]
  · have h1 : 1 / r.1 * r.1 = 1 := by field_simp [hr]
    have hsc_eq : scaleKegelList (1 / r.1) [(r.1, x)] = [(1, x)] := by
      change [(1 / r.1 * r.1, x)] = [(1, x)]; rw [h1]
    have hnorm : kegelNormSum B (scaleKegelList (1 / r.1) [(r.1, x)])
        (scaleKegelList_nonneg (div_nonneg zero_le_one r.2.1) (by simp [r.2.1]))
        (by rw [scaleKegelList_sum]; simp only [List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]; exact h1) = x := by
      rw [kegelNormSum_congr B hsc_eq _ _ (by simp) (by simp)]
      simp [kegelNormSum]
    rw [hnorm]

/-- Proposition `KegelEqua` (iv) (`main.tex:724`): `s ⋆ (∑ r_i x_i) = ∑ (s r_i) x_i`. -/
theorem kegelTotalSum_smul (B : DcpoAlgebra kegelTheory M) (s : unitInterval) (l : List (ℝ × M))
    (hnn : ∀ p ∈ l, 0 ≤ p.1) (hsum : (l.map Prod.fst).sum ≤ 1) :
    tSMul B s (kegelTotalSum B l hnn hsum) =
      kegelTotalSum B (scaleKegelList s.1 l) (scaleKegelList_nonneg s.2.1 hnn)
        (by rw [scaleKegelList_sum]; nlinarith [s.2.1, s.2.2, list_fst_sum_nonneg hnn, hsum]) := by
  set w := (l.map Prod.fst).sum
  have hw0 : 0 ≤ w := list_fst_sum_nonneg hnn
  by_cases hs0 : s.1 = 0
  · have hs : s = 0 := Subtype.ext hs0
    rw [hs, tSMul_zero, kegelTotalSum_of_sum_zero]
    simp [scaleKegelList_sum]
  · by_cases hw : w = 0
    · rw [kegelTotalSum_of_sum_zero B l hnn hw, tSMul_zero_right, kegelTotalSum_of_sum_zero]
      rw [scaleKegelList_sum]; change s.1 * w = 0; rw [hw, mul_zero]
    · have hsw : s.1 * w ≠ 0 := mul_ne_zero hs0 hw
      unfold kegelTotalSum
      simp only [scaleKegelList_sum, show (l.map Prod.fst).sum = w from rfl, hw, hsw, ↓reduceDIte]
      rw [← tSMul_mul]
      have hsc_eq : scaleKegelList (1 / (s.1 * w)) (scaleKegelList s.1 l) =
          scaleKegelList (1 / w) l := by
        rw [scaleKegelList_comp]; congr 1; field_simp [hs0, hw]
      exact congrArg₂ (tSMul B) (Subtype.ext rfl)
        (kegelNormSum_congr B hsc_eq.symm _ _ _ _)

/-- Recursive head-unfolding law for `kegelTotalSum` when the leading weight `r < 1`. -/
theorem kegelTotalSum_cons_lt_one (B : DcpoAlgebra kegelTheory M) (r : ℝ) (x : M)
    (xs : List (ℝ × M)) (hr0 : 0 ≤ r) (hr_lt : r < 1) (hxs_nn : ∀ p ∈ xs, 0 ≤ p.1)
    (hsum : r + (xs.map Prod.fst).sum ≤ 1) :
    let h1r : 0 < 1 - r := by linarith
    kegelTotalSum B ((r, x) :: xs)
      (by
        intro p hp; rcases List.mem_cons.mp hp with rfl | h
        · exact hr0
        · exact hxs_nn p h)
      (by simpa using hsum) =
      tBary B ⟨r, hr0, le_of_lt hr_lt⟩ x
        (kegelTotalSum B (scaleKegelList (1 / (1 - r)) xs)
          (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) hxs_nn)
          (by
            rw [scaleKegelList_sum, one_div_mul_eq_div]
            exact (div_le_one h1r).mpr (by linarith))) := by
  intro h1r
  set w := (xs.map Prod.fst).sum
  have hw0 : 0 ≤ w := list_fst_sum_nonneg hxs_nn
  by_cases hw : w = 0
  · have htail : kegelTotalSum B (scaleKegelList (1 / (1 - r)) xs)
        (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) hxs_nn)
        (by
          rw [scaleKegelList_sum, one_div_mul_eq_div]
          exact (div_le_one h1r).mpr (by linarith)) = tZero B := by
      apply kegelTotalSum_of_sum_zero
      rw [scaleKegelList_sum]; change 1 / (1 - r) * w = 0; rw [hw, mul_zero]
    rw [htail, ← tSMul_eq_bary_zero]
    by_cases hr : r = 0
    · have hr' : (⟨r, hr0, le_of_lt hr_lt⟩ : unitInterval) = 0 := Subtype.ext hr
      rw [hr', tSMul_zero, kegelTotalSum_of_sum_zero]
      change r + w = 0; linarith
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      unfold kegelTotalSum
      have htot : r + w ≠ 0 := by linarith
      simp only [List.map_cons, List.sum_cons, show (xs.map Prod.fst).sum = w from rfl, htot,
        ↓reduceDIte]
      have h1 : 1 / (r + w) * r = 1 := by rw [hw, add_zero]; field_simp [hr]
      have hnorm : kegelNormSum B (scaleKegelList (1 / (r + w)) ((r, x) :: xs))
          (scaleKegelList_nonneg (div_nonneg zero_le_one (by linarith))
            (by
              intro p hp; rcases List.mem_cons.mp hp with rfl | h
              · exact hr0
              · exact hxs_nn p h))
          (by
            rw [scaleKegelList_sum]; change 1 / (r + w) * (r + w) = 1; field_simp [htot]) = x := by
        simp only [scaleKegelList, List.map_cons, kegelNormSum, h1, ↓reduceDIte]
      rw [hnorm]
      exact congrArg (fun u ↦ tSMul B u x) (Subtype.ext (by simp [hw]))
  · have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
    have htotpos : 0 < r + w := by linarith
    have htotne : r + w ≠ 0 := ne_of_gt htotpos
    have hscw_ne : 1 / (1 - r) * w ≠ 0 := mul_ne_zero (one_div_ne_zero (ne_of_gt h1r)) hw
    have hscw_le : 1 / (1 - r) * w ≤ 1 := by
      rw [one_div_mul_eq_div]; exact (div_le_one h1r).mpr (by linarith)
    let tUI : unitInterval := ⟨r, hr0, le_of_lt hr_lt⟩
    let s2UI : unitInterval :=
      ⟨1 / (1 - r) * w, mul_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) hw0, hscw_le⟩
    have hcomb : tUI.1 * (1 : unitInterval).1 + (1 - tUI.1) * s2UI.1 = r + w := by
      dsimp [tUI, s2UI]; field_simp [ne_of_gt h1r]
    have hcomb_pos : 0 < tUI.1 * (1 : unitInterval).1 + (1 - tUI.1) * s2UI.1 := by
      rw [hcomb]; exact htotpos
    have hxs_norm_sum : ((scaleKegelList (1 / w) xs).map Prod.fst).sum = 1 := by
      rw [scaleKegelList_sum]; change 1 / w * w = 1; field_simp [hw]
    have hstep := tBary_smul_smul B tUI 1 s2UI hcomb_pos x
      (kegelNormSum B (scaleKegelList (1 / w) xs)
        (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt hwpos)) hxs_nn) hxs_norm_sum)
    rw [tSMul_one] at hstep
    have hrhs : kegelTotalSum B (scaleKegelList (1 / (1 - r)) xs)
        (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) hxs_nn)
        (by
          rw [scaleKegelList_sum, one_div_mul_eq_div]
          exact (div_le_one h1r).mpr (by linarith)) =
        tSMul B s2UI (kegelNormSum B (scaleKegelList (1 / w) xs)
          (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt hwpos)) hxs_nn)
          hxs_norm_sum) := by
      unfold kegelTotalSum
      simp only [scaleKegelList_sum, show (xs.map Prod.fst).sum = w from rfl, hscw_ne, ↓reduceDIte]
      have hsc_eq : scaleKegelList (1 / (1 / (1 - r) * w)) (scaleKegelList (1 / (1 - r)) xs) =
          scaleKegelList (1 / w) xs := by
        rw [scaleKegelList_comp]; congr 1; field_simp [ne_of_gt h1r, hw]
      exact congrArg₂ (tSMul B) (Subtype.ext rfl) (kegelNormSum_congr B hsc_eq _ _ _ _)
    rw [hrhs, hstep]
    unfold kegelTotalSum
    simp only [List.map_cons, List.sum_cons, show (xs.map Prod.fst).sum = w from rfl, htotne,
      ↓reduceDIte]
    have hrw_ne : 1 / (r + w) * r ≠ 1 := by
      intro heq
      have h2 := congrArg (fun z ↦ (r + w) * z) heq
      field_simp [htotne] at h2; linarith
    have hnorm_lhs : kegelNormSum B (scaleKegelList (1 / (r + w)) ((r, x) :: xs))
        (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt htotpos))
          (by
            intro p hp; rcases List.mem_cons.mp hp with rfl | h
            · exact hr0
            · exact hxs_nn p h))
        (by
          rw [scaleKegelList_sum]; change 1 / (r + w) * (r + w) = 1; field_simp [htotne]) =
        tBary B ⟨1 / (r + w) * r, mul_nonneg (div_nonneg zero_le_one (le_of_lt htotpos)) hr0,
          by rw [one_div_mul_eq_div]; exact (div_le_one htotpos).mpr (by linarith)⟩
          x (kegelNormSum B (scaleKegelList (1 / w) xs)
            (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt hwpos)) hxs_nn)
            hxs_norm_sum) := by
      simp only [scaleKegelList, List.map_cons, kegelNormSum, hrw_ne, ↓reduceDIte]
      congr 1
      have hsc_eq : scaleKegelList (1 / (1 - 1 / (r + w) * r))
          (xs.map fun p ↦ (1 / (r + w) * p.1, p.2)) = scaleKegelList (1 / w) xs := by
        change scaleKegelList (1 / (1 - 1 / (r + w) * r)) (scaleKegelList (1 / (r + w)) xs) = _
        rw [scaleKegelList_comp]; congr 1
        have h1 : 1 - 1 / (r + w) * r = w / (r + w) := by field_simp [htotne]; ring
        rw [h1]; field_simp [htotne, hw]
      exact kegelNormSum_congr B hsc_eq _ _ _ _
    rw [hnorm_lhs]
    refine congrArg₂ (tSMul B) (Subtype.ext hcomb.symm) ?_
    refine congrArg (fun u ↦ tBary B u x _) (Subtype.ext ?_)
    change 1 / (r + w) * r = tUI.1 * (1 : unitInterval).1 / (tUI.1 * 1 + (1 - tUI.1) * s2UI.1)
    rw [show tUI.1 * 1 + (1 - tUI.1) * s2UI.1 = r + w from hcomb]
    dsimp [tUI]; ring

/-- When the leading weight is `1`, `kegelTotalSum ((1, x) :: xs) = x`. -/
theorem kegelTotalSum_cons_one (B : DcpoAlgebra kegelTheory M) (x : M) (xs : List (ℝ × M))
    (hxs_nn : ∀ p ∈ xs, 0 ≤ p.1) (hsum : 1 + (xs.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B ((1, x) :: xs)
      (by
        intro p hp; rcases List.mem_cons.mp hp with rfl | h
        · exact zero_le_one
        · exact hxs_nn p h)
      (by simpa using hsum) = x := by
  have hw0 : (xs.map Prod.fst).sum = 0 := le_antisymm (by linarith) (list_fst_sum_nonneg hxs_nn)
  unfold kegelTotalSum
  simp only [List.map_cons, List.sum_cons, hw0, add_zero, one_ne_zero, ↓reduceDIte]
  have hnorm : kegelNormSum B (scaleKegelList (1 / 1) ((1, x) :: xs))
      (scaleKegelList_nonneg (by norm_num)
        (by
          intro p hp; rcases List.mem_cons.mp hp with rfl | h
          · exact zero_le_one
          · exact hxs_nn p h))
      (by rw [scaleKegelList_sum]; simp [hw0]) = x := by
    simp [scaleKegelList, kegelNormSum]
  rw [hnorm]
  exact tSMul_one B x

/-- Dropping a leading zero-weight entry does not change `kegelTotalSum`. -/
theorem kegelTotalSum_zero_head (B : DcpoAlgebra kegelTheory M) (x : M) (xs : List (ℝ × M))
    (hxs_nn : ∀ p ∈ xs, 0 ≤ p.1) (hsum : (xs.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B ((0, x) :: xs)
      (by
        intro p hp; rcases List.mem_cons.mp hp with rfl | h
        · exact le_rfl
        · exact hxs_nn p h)
      (by simpa using hsum) = kegelTotalSum B xs hxs_nn hsum := by
  rw [kegelTotalSum_cons_lt_one B 0 x xs le_rfl zero_lt_one hxs_nn (by linarith)]
  rw [show (⟨0, le_rfl, zero_le_one⟩ : unitInterval) = 0 from rfl, tBary_zero]
  exact kegelTotalSum_congr B (by norm_num [scaleKegelList_one]) _ _ _ _

/-- Dropping a leading zero-value entry `(r, 0)` does not change `kegelTotalSum`. -/
theorem kegelTotalSum_zero_val (B : DcpoAlgebra kegelTheory M) (r : ℝ) (xs : List (ℝ × M))
    (hr0 : 0 ≤ r) (hxs_nn : ∀ p ∈ xs, 0 ≤ p.1) (hsum : r + (xs.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B ((r, tZero B) :: xs)
      (by
        intro p hp; rcases List.mem_cons.mp hp with rfl | h
        · exact hr0
        · exact hxs_nn p h)
      (by simpa using hsum) = kegelTotalSum B xs hxs_nn (by linarith) := by
  by_cases hr1 : r = 1
  · subst hr1
    rw [kegelTotalSum_cons_one B (tZero B) xs hxs_nn hsum]
    have hw0 : (xs.map Prod.fst).sum = 0 := le_antisymm (by linarith) (list_fst_sum_nonneg hxs_nn)
    exact (kegelTotalSum_of_sum_zero B xs hxs_nn hw0).symm
  · have hr_lt : r < 1 := lt_of_le_of_ne (by linarith [list_fst_sum_nonneg hxs_nn]) hr1
    have h1r : 0 < 1 - r := by linarith
    rw [kegelTotalSum_cons_lt_one B r (tZero B) xs hr0 hr_lt hxs_nn hsum]
    rw [tBary_zero_left, kegelTotalSum_smul]
    refine kegelTotalSum_congr B ?_ _ _ _ _
    rw [scaleKegelList_comp]
    have hmul : (uiSymm ⟨r, hr0, le_of_lt hr_lt⟩).1 * (1 / (1 - r)) = 1 := by
      change (1 - r) * (1 / (1 - r)) = 1; field_simp [ne_of_gt h1r]
    rw [hmul, scaleKegelList_one]

private theorem kegelTotalSum_append_zero_left (B : DcpoAlgebra kegelTheory M)
    (l₁ l₂ : List (ℝ × M)) (h₁ : ∀ p ∈ l₁, 0 ≤ p.1) (h₂ : ∀ p ∈ l₂, 0 ≤ p.1)
    (hs₁ : (l₁.map Prod.fst).sum = 0) (hs₂ : (l₂.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B (l₁ ++ l₂)
      (fun p hp ↦ (List.mem_append.mp hp).elim (h₁ p) (h₂ p))
      (by simp [hs₁, hs₂]) = kegelTotalSum B l₂ h₂ hs₂ := by
  induction l₁ with
  | nil => exact kegelTotalSum_congr B rfl _ _ _ _
  | cons p xs ih =>
    rcases p with ⟨r, x⟩
    have hr0 : 0 ≤ r := h₁ (r, x) List.mem_cons_self
    have hxs : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ h₁ q (List.mem_cons_of_mem _ hq)
    have hsum' : r + (xs.map Prod.fst).sum = 0 := by simpa using hs₁
    have hr : r = 0 := by linarith [list_fst_sum_nonneg hxs]
    have hxs0 : (xs.map Prod.fst).sum = 0 := by linarith
    subst hr
    rw [kegelTotalSum_congr B (show ((0, x) :: xs) ++ l₂ = (0, x) :: (xs ++ l₂) from rfl) _ _
        (by
          intro p hp; rcases List.mem_cons.mp hp with rfl | h
          · exact le_rfl
          · exact (List.mem_append.mp h).elim (hxs p) (h₂ p))
        (by simp [hxs0, hs₂]),
      kegelTotalSum_zero_head B x (xs ++ l₂)
        (fun p hp ↦ (List.mem_append.mp hp).elim (hxs p) (h₂ p))
        (by simp only [List.map_append, List.sum_append, hxs0, zero_add]; exact hs₂)]
    exact ih hxs hxs0

private theorem kegelNormSum_append_zero_right (B : DcpoAlgebra kegelTheory M) (n : ℕ) :
    ∀ (l₁ l₂ : List (ℝ × M)), l₁.length = n →
      (h₁ : ∀ p ∈ l₁, 0 ≤ p.1) → (h₂ : ∀ p ∈ l₂, 0 ≤ p.1) →
      (hs₁ : (l₁.map Prod.fst).sum = 1) → (hs₂ : (l₂.map Prod.fst).sum = 0) →
      kegelNormSum B (l₁ ++ l₂)
        (fun p hp ↦ (List.mem_append.mp hp).elim (h₁ p) (h₂ p))
        (by simp [hs₁, hs₂]) = kegelNormSum B l₁ h₁ hs₁ := by
  induction n with
  | zero =>
    intro l₁ _ hlen _ _ hs₁ _
    cases l₁ with
    | nil => simp at hs₁
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l₁ l₂ hlen h₁ h₂ hs₁ hs₂
    cases l₁ with
    | nil => simp at hlen
    | cons p xs =>
      rcases p with ⟨r, x⟩
      have hxs : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ h₁ q (List.mem_cons_of_mem _ hq)
      have hsum' : r + (xs.map Prod.fst).sum = 1 := by simpa using hs₁
      simp only [List.cons_append, kegelNormSum]
      split_ifs with hr1
      · rfl
      · congr 1
        have h1r : 0 < 1 - r := by
          have : r ≤ 1 := by linarith [list_fst_sum_nonneg hxs]
          linarith [lt_of_le_of_ne this hr1]
        have hsc_app : scaleKegelList (1 / (1 - r)) (xs ++ l₂) =
            scaleKegelList (1 / (1 - r)) xs ++ scaleKegelList (1 / (1 - r)) l₂ := by
          simp [scaleKegelList]
        have hxs_sc : ((scaleKegelList (1 / (1 - r)) xs).map Prod.fst).sum = 1 := by
          rw [scaleKegelList_sum]
          have : (xs.map Prod.fst).sum = 1 - r := by linarith
          rw [this]; field_simp [ne_of_gt h1r]
        have hl₂_sc : ((scaleKegelList (1 / (1 - r)) l₂).map Prod.fst).sum = 0 := by
          rw [scaleKegelList_sum, hs₂, mul_zero]
        rw [kegelNormSum_congr B hsc_app _ _
          (fun p hp ↦ (List.mem_append.mp hp).elim
            (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) hxs p)
            (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) h₂ p))
          (by simp only [List.map_append, List.sum_append, hxs_sc, hl₂_sc, add_zero])]
        exact ih (scaleKegelList (1 / (1 - r)) xs) (scaleKegelList (1 / (1 - r)) l₂)
          (by simp only [scaleKegelList, List.length_map]; simp only [List.length_cons] at hlen
              omega)
          (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) hxs)
          (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) h₂) hxs_sc hl₂_sc

private theorem kegelTotalSum_append_zero_right (B : DcpoAlgebra kegelTheory M)
    (l₁ l₂ : List (ℝ × M)) (h₁ : ∀ p ∈ l₁, 0 ≤ p.1) (h₂ : ∀ p ∈ l₂, 0 ≤ p.1)
    (hs₁ : (l₁.map Prod.fst).sum ≤ 1) (hs₂ : (l₂.map Prod.fst).sum = 0) :
    kegelTotalSum B (l₁ ++ l₂)
      (fun p hp ↦ (List.mem_append.mp hp).elim (h₁ p) (h₂ p))
      (by simp [hs₁, hs₂]) = kegelTotalSum B l₁ h₁ hs₁ := by
  set wa := (l₁.map Prod.fst).sum
  by_cases hwa : wa = 0
  · rw [kegelTotalSum_of_sum_zero B (l₁ ++ l₂) _
        (by simp only [List.map_append, List.sum_append, hs₂, add_zero]; exact hwa),
      kegelTotalSum_of_sum_zero B l₁ h₁ hwa]
  · have hwa_pos : 0 < wa := lt_of_le_of_ne (list_fst_sum_nonneg h₁) (Ne.symm hwa)
    unfold kegelTotalSum
    simp only [List.map_append, List.sum_append, show (l₁.map Prod.fst).sum = wa from rfl, hs₂,
      add_zero, hwa, ↓reduceDIte]
    congr 1
    have hsc_app : scaleKegelList (1 / wa) (l₁ ++ l₂) =
        scaleKegelList (1 / wa) l₁ ++ scaleKegelList (1 / wa) l₂ := by simp [scaleKegelList]
    have ha_sc : ((scaleKegelList (1 / wa) l₁).map Prod.fst).sum = 1 := by
      rw [scaleKegelList_sum]; change 1 / wa * wa = 1; field_simp [hwa]
    have hb_sc : ((scaleKegelList (1 / wa) l₂).map Prod.fst).sum = 0 := by
      rw [scaleKegelList_sum, hs₂, mul_zero]
    rw [kegelNormSum_congr B hsc_app _ _
      (fun p hp ↦ (List.mem_append.mp hp).elim
        (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt hwa_pos)) h₁ p)
        (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt hwa_pos)) h₂ p))
      (by simp only [List.map_append, List.sum_append, ha_sc, hb_sc, add_zero])]
    exact kegelNormSum_append_zero_right B (scaleKegelList (1 / wa) l₁).length
      (scaleKegelList (1 / wa) l₁) (scaleKegelList (1 / wa) l₂) rfl
      (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt hwa_pos)) h₁)
      (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt hwa_pos)) h₂) ha_sc hb_sc

/-- Proposition `KegelEqua` (i) (`main.tex:718`):
`(∑ r_i x_i) +_t (∑ s_j y_j) = ∑ (t r_i) x_i + ∑ ((1 - t) s_j) y_j`. -/
theorem kegelTotalSum_bary (B : DcpoAlgebra kegelTheory M) (t : unitInterval)
    (l₁ l₂ : List (ℝ × M)) (h₁ : ∀ p ∈ l₁, 0 ≤ p.1) (hs₁ : (l₁.map Prod.fst).sum ≤ 1)
    (h₂ : ∀ p ∈ l₂, 0 ≤ p.1) (hs₂ : (l₂.map Prod.fst).sum ≤ 1) :
    tBary B t (kegelTotalSum B l₁ h₁ hs₁) (kegelTotalSum B l₂ h₂ hs₂) =
      kegelTotalSum B (scaleKegelList t.1 l₁ ++ scaleKegelList (1 - t.1) l₂)
        (fun p hp ↦ (List.mem_append.mp hp).elim
          (scaleKegelList_nonneg t.2.1 h₁ p)
          (scaleKegelList_nonneg (sub_nonneg.mpr t.2.2) h₂ p))
        (by
          simp only [List.map_append, List.sum_append, scaleKegelList_sum]
          nlinarith [t.2.1, t.2.2, hs₁, hs₂]) := by
  suffices hgen : ∀ (n : ℕ) (t : unitInterval) (l₁ l₂ : List (ℝ × M)), l₁.length = n →
      (h₁ : ∀ p ∈ l₁, 0 ≤ p.1) → (hs₁ : (l₁.map Prod.fst).sum ≤ 1) →
      (h₂ : ∀ p ∈ l₂, 0 ≤ p.1) → (hs₂ : (l₂.map Prod.fst).sum ≤ 1) →
      tBary B t (kegelTotalSum B l₁ h₁ hs₁) (kegelTotalSum B l₂ h₂ hs₂) =
        kegelTotalSum B (scaleKegelList t.1 l₁ ++ scaleKegelList (1 - t.1) l₂)
          (fun p hp ↦ (List.mem_append.mp hp).elim
            (scaleKegelList_nonneg t.2.1 h₁ p)
            (scaleKegelList_nonneg (sub_nonneg.mpr t.2.2) h₂ p))
          (by
            simp only [List.map_append, List.sum_append, scaleKegelList_sum]
            nlinarith [t.2.1, t.2.2, hs₁, hs₂]) by
    exact hgen l₁.length t l₁ l₂ rfl h₁ hs₁ h₂ hs₂
  intro n
  induction n with
  | zero =>
    intro t l₁ l₂ hlen h₁ hs₁ h₂ hs₂
    have hl₁ : l₁ = [] := List.length_eq_zero_iff.mp hlen
    subst hl₁
    rw [kegelTotalSum_nil, tBary_zero_left, kegelTotalSum_smul]
    exact kegelTotalSum_congr B (by simp [scaleKegelList, uiSymm_val]) _ _ _ _
  | succ k ih =>
    intro t l₁ l₂ hlen h₁ hs₁ h₂ hs₂
    by_cases ht0 : t.1 = 0
    · have ht : t = 0 := Subtype.ext ht0
      rw [ht, tBary_zero]
      symm
      rw [kegelTotalSum_append_zero_left B _ _
        (scaleKegelList_nonneg (show (0 : ℝ) ≤ (0 : unitInterval).1 from le_rfl) h₁)
        (scaleKegelList_nonneg (show (0 : ℝ) ≤ 1 - (0 : unitInterval).1 by norm_num) h₂)
        (by rw [scaleKegelList_sum]; change (0 : ℝ) * _ = 0; simp)
        (by rw [scaleKegelList_sum]; change (1 - (0 : ℝ)) * _ ≤ 1; linarith)]
      exact kegelTotalSum_congr B
        (by change scaleKegelList (1 - (0 : ℝ)) l₂ = l₂; norm_num [scaleKegelList_one]) _ _ _ _
    · by_cases ht1 : t.1 = 1
      · have ht : t = 1 := Subtype.ext ht1
        rw [ht, tBary_one]
        symm
        rw [kegelTotalSum_append_zero_right B _ _
          (scaleKegelList_nonneg (show (0 : ℝ) ≤ (1 : unitInterval).1 by norm_num) h₁)
          (scaleKegelList_nonneg (show (0 : ℝ) ≤ 1 - (1 : unitInterval).1 by norm_num) h₂)
          (by rw [scaleKegelList_sum]; change (1 : ℝ) * _ ≤ 1; linarith)
          (by rw [scaleKegelList_sum]; change (1 - (1 : ℝ)) * _ = 0; simp)]
        exact kegelTotalSum_congr B
          (by change scaleKegelList (1 : ℝ) l₁ = l₁; exact scaleKegelList_one l₁) _ _ _ _
      · have ht_lt : t.1 < 1 := lt_of_le_of_ne t.2.2 ht1
        cases l₁ with
        | nil => simp at hlen
        | cons p xs =>
          rcases p with ⟨r, x⟩
          have hr0 : 0 ≤ r := h₁ (r, x) List.mem_cons_self
          have hxs : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ h₁ q (List.mem_cons_of_mem _ hq)
          have hs1' : r + (xs.map Prod.fst).sum ≤ 1 := by simpa using hs₁
          by_cases hr1 : r = 1
          · subst hr1
            have hxs0 : (xs.map Prod.fst).sum = 0 :=
              le_antisymm (by linarith) (list_fst_sum_nonneg hxs)
            rw [kegelTotalSum_cons_one B x xs hxs hs1']
            have hrhs_list : scaleKegelList t.1 ((1, x) :: xs) ++ scaleKegelList (1 - t.1) l₂ =
                (t.1, x) :: (scaleKegelList t.1 xs ++ scaleKegelList (1 - t.1) l₂) := by
              simp [scaleKegelList]
            have htail_nn : ∀ q ∈ scaleKegelList t.1 xs ++ scaleKegelList (1 - t.1) l₂, 0 ≤ q.1 :=
              fun q hq ↦ (List.mem_append.mp hq).elim (scaleKegelList_nonneg t.2.1 hxs q)
                (scaleKegelList_nonneg (sub_nonneg.mpr t.2.2) h₂ q)
            have ht_sum : t.1 +
                ((scaleKegelList t.1 xs ++ scaleKegelList (1 - t.1) l₂).map Prod.fst).sum ≤ 1 := by
              simp only [List.map_append, List.sum_append, scaleKegelList_sum, hxs0, mul_zero,
                zero_add]
              nlinarith [t.2.1, t.2.2, hs₂]
            rw [kegelTotalSum_congr B hrhs_list _ _
              (by
                intro q hq; rcases List.mem_cons.mp hq with rfl | h
                · exact t.2.1
                · exact htail_nn q h)
              (by simpa using ht_sum)]
            rw [kegelTotalSum_cons_lt_one B t.1 x _ t.2.1 ht_lt htail_nn ht_sum]
            congr 1
            have h1t : 0 < 1 - t.1 := by linarith
            have hsc_app : scaleKegelList (1 / (1 - t.1))
                (scaleKegelList t.1 xs ++ scaleKegelList (1 - t.1) l₂) =
                scaleKegelList (1 / (1 - t.1) * t.1) xs ++ l₂ := by
              simp only [scaleKegelList, List.map_append, List.map_map]
              congr 1
              · refine List.map_congr_left fun ⟨a, y⟩ _ ↦ by simp [mul_assoc]
              · have hmul1 : 1 / (1 - t.1) * (1 - t.1) = 1 := by field_simp [ne_of_gt h1t]
                simpa [scaleKegelList, hmul1] using
                  (scaleKegelList_comp (1 / (1 - t.1)) (1 - t.1) l₂).trans
                    (by rw [hmul1, scaleKegelList_one])
            rw [kegelTotalSum_congr B hsc_app _ _
              (fun p hp ↦ (List.mem_append.mp hp).elim
                (scaleKegelList_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt h1t)) t.2.1)
                  hxs p) (h₂ p))
              (by simp [scaleKegelList_sum, hxs0, hs₂])]
            exact (kegelTotalSum_append_zero_left B (scaleKegelList (1 / (1 - t.1) * t.1) xs) l₂
              (scaleKegelList_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt h1t)) t.2.1)
                hxs) h₂ (by rw [scaleKegelList_sum, hxs0, mul_zero]) hs₂).symm
          · have hr_lt : r < 1 := lt_of_le_of_ne (by linarith [list_fst_sum_nonneg hxs]) hr1
            have h1r : 0 < 1 - r := by linarith
            let rUI : unitInterval := ⟨r, hr0, le_of_lt hr_lt⟩
            have hrt : rUI.1 * t.1 < 1 := by dsimp [rUI]; nlinarith [t.2.1]
            have h1rt : 0 < 1 - r * t.1 := by linarith
            let qUI := kegelAssocCoeff rUI t hrt
            rw [kegelTotalSum_cons_lt_one B r x xs hr0 hr_lt hxs hs1']
            rw [tBary_assoc B rUI t hrt]
            rw [ih qUI (scaleKegelList (1 / (1 - r)) xs) l₂
              (by simp only [scaleKegelList, List.length_map]; simp only [List.length_cons] at hlen
                  omega) _ _ h₂ hs₂]
            have hrhs_list : scaleKegelList t.1 ((r, x) :: xs) ++ scaleKegelList (1 - t.1) l₂ =
                (t.1 * r, x) :: (scaleKegelList t.1 xs ++ scaleKegelList (1 - t.1) l₂) := by
              simp [scaleKegelList]
            have htail_nn : ∀ q ∈ scaleKegelList t.1 xs ++ scaleKegelList (1 - t.1) l₂, 0 ≤ q.1 :=
              fun q hq ↦ (List.mem_append.mp hq).elim (scaleKegelList_nonneg t.2.1 hxs q)
                (scaleKegelList_nonneg (sub_nonneg.mpr t.2.2) h₂ q)
            have htr_sum : t.1 * r +
                ((scaleKegelList t.1 xs ++ scaleKegelList (1 - t.1) l₂).map Prod.fst).sum ≤ 1 := by
              simp only [List.map_append, List.sum_append, scaleKegelList_sum]
              nlinarith [t.2.1, t.2.2, hs1', hs₂]
            rw [kegelTotalSum_congr B hrhs_list _ _
              (by
                intro q hq; rcases List.mem_cons.mp hq with rfl | h
                · exact mul_nonneg t.2.1 hr0
                · exact htail_nn q h)
              (by simpa using htr_sum)]
            rw [kegelTotalSum_cons_lt_one B (t.1 * r) x _ (mul_nonneg t.2.1 hr0) (by linarith)
              htail_nn htr_sum]
            refine congrArg₂ (tBary B · x ·) (Subtype.ext (mul_comm r t.1)) ?_
            refine kegelTotalSum_congr B ?_ _ _ _ _
            have hq_sc : qUI.1 * (1 / (1 - r)) = 1 / (1 - t.1 * r) * t.1 := by
              change (t.1 - r * t.1) / (1 - r * t.1) * (1 / (1 - r)) = 1 / (1 - t.1 * r) * t.1
              have h1tr : 1 - t.1 * r ≠ 0 := by linarith
              field_simp [ne_of_gt h1r, ne_of_gt h1rt, h1tr]
            have h1q_sc : 1 - qUI.1 = 1 / (1 - t.1 * r) * (1 - t.1) := by
              change 1 - (t.1 - r * t.1) / (1 - r * t.1) = 1 / (1 - t.1 * r) * (1 - t.1)
              have h1tr : 1 - t.1 * r ≠ 0 := by linarith
              field_simp [ne_of_gt h1rt, h1tr]; ring
            rw [scaleKegelList_comp, hq_sc, h1q_sc]
            simp only [scaleKegelList, List.map_append, List.map_map]
            congr 1 <;> (refine List.map_congr_left fun ⟨a, y⟩ _ ↦ by simp [mul_assoc])

private theorem kegelTotalSum_pair_norm (B : DcpoAlgebra kegelTheory M) (a b : ℝ) (u v : M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    kegelTotalSum B [(a, u), (b, v)] (by simp [ha, hb]) (by simp [hab]) =
      tBary B ⟨a, ha, by linarith⟩ u v := by
  by_cases ha1 : a = 1
  · subst ha1
    rw [kegelTotalSum_cons_one B u [(b, v)] (by simp [hb]) (by simp [hab])]
    exact (tBary_one B u v).symm
  · have ha_lt : a < 1 := lt_of_le_of_ne (by linarith) ha1
    rw [kegelTotalSum_cons_lt_one B a u [(b, v)] ha ha_lt (by simp [hb]) (by simp [hab])]
    congr 1
    have hsc1 : 1 / (1 - a) * b = 1 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; field_simp [ne_of_gt (show 0 < 1 - a by linarith)]
    have hsing := kegelTotalSum_singleton B 1 v
    rw [tSMul_one] at hsing
    conv_rhs => rw [← hsing]
    exact kegelTotalSum_congr B (by change [(1 / (1 - a) * b, v)] = [(1, v)]; rw [hsc1]) _ _ _ _

/-- Helper reducing `((r₁, x₁) :: (r₂, x₂) :: xs)` to `tBary B w (x₁ +_{r₁/w} x₂) (xs / (1 - w))`
when `0 < w = r₁ + r₂ < 1`. -/
private theorem kegelTotalSum_split_two (B : DcpoAlgebra kegelTheory M) (r₁ r₂ : ℝ) (x₁ x₂ : M)
    (xs : List (ℝ × M)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hxs : ∀ p ∈ xs, 0 ≤ p.1)
    (hsum : r₁ + r₂ + (xs.map Prod.fst).sum ≤ 1) (hwpos : 0 < r₁ + r₂) (hwlt : r₁ + r₂ < 1) :
    let w := r₁ + r₂
    kegelTotalSum B ((r₁, x₁) :: (r₂, x₂) :: xs)
      (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact hr₁
        · rcases List.mem_cons.mp h with rfl | h'
          · exact hr₂
          · exact hxs p h')
      (by simpa [add_assoc] using hsum) =
      tBary B ⟨w, le_of_lt hwpos, le_of_lt hwlt⟩
        (tBary B ⟨r₁ / w, div_nonneg hr₁ (le_of_lt hwpos),
          (div_le_one hwpos).mpr (by linarith)⟩ x₁ x₂)
        (kegelTotalSum B (scaleKegelList (1 / (1 - w)) xs)
          (scaleKegelList_nonneg (div_nonneg zero_le_one (by linarith)) hxs)
          (by
            rw [scaleKegelList_sum, one_div_mul_eq_div]
            exact (div_le_one (by linarith)).mpr (by linarith))) := by
  intro w
  have hwne : w ≠ 0 := ne_of_gt hwpos
  have h1w : 0 < 1 - w := by linarith
  have h1wne : 1 - w ≠ 0 := ne_of_gt h1w
  have hab : r₁ / w + r₂ / w = 1 := by dsimp [w]; field_simp [show r₁ + r₂ ≠ 0 from hwne]
  rw [← kegelTotalSum_pair_norm B (r₁ / w) (r₂ / w) x₁ x₂
    (div_nonneg hr₁ (le_of_lt hwpos)) (div_nonneg hr₂ (le_of_lt hwpos)) hab]
  rw [kegelTotalSum_bary]
  refine kegelTotalSum_congr B ?_ _ _ _ _
  have hm1 : w * (r₁ / w) = r₁ := mul_div_cancel₀ r₁ hwne
  have hm2 : w * (r₂ / w) = r₂ := mul_div_cancel₀ r₂ hwne
  have hm3 : (1 - w) * (1 / (1 - w)) = 1 := by field_simp [h1wne]
  rw [scaleKegelList_comp, hm3, scaleKegelList_one]
  change (r₁, x₁) :: (r₂, x₂) :: xs = (w * (r₁ / w), x₁) :: (w * (r₂ / w), x₂) :: xs
  rw [hm1, hm2]

/-- Swapping the first two entries of a list preserves `kegelTotalSum`. -/
theorem kegelTotalSum_swap (B : DcpoAlgebra kegelTheory M) (r₁ r₂ : ℝ) (x₁ x₂ : M)
    (xs : List (ℝ × M)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hxs : ∀ p ∈ xs, 0 ≤ p.1)
    (hsum : r₁ + r₂ + (xs.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B ((r₁, x₁) :: (r₂, x₂) :: xs)
      (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact hr₁
        · rcases List.mem_cons.mp h with rfl | h'
          · exact hr₂
          · exact hxs p h')
      (by simpa [add_assoc] using hsum) =
      kegelTotalSum B ((r₂, x₂) :: (r₁, x₁) :: xs)
        (by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | h
          · exact hr₂
          · rcases List.mem_cons.mp h with rfl | h'
            · exact hr₁
            · exact hxs p h')
        (by simpa [add_assoc, add_left_comm] using hsum) := by
  set w := r₁ + r₂
  have hw0 : 0 ≤ w := add_nonneg hr₁ hr₂
  have hw1 : w ≤ 1 := by linarith [list_fst_sum_nonneg hxs]
  by_cases hw : w = 0
  · have h1 : r₁ = 0 := by linarith
    have h2 : r₂ = 0 := by linarith
    subst h1; subst h2
    have h0xs : ∀ p ∈ (0, x₂) :: xs, 0 ≤ p.1 := by
      intro p hp; rcases List.mem_cons.mp hp with rfl | h
      · exact le_rfl
      · exact hxs p h
    have h0xs' : ∀ p ∈ (0, x₁) :: xs, 0 ≤ p.1 := by
      intro p hp; rcases List.mem_cons.mp hp with rfl | h
      · exact le_rfl
      · exact hxs p h
    have hxs_s : (xs.map Prod.fst).sum ≤ 1 := by linarith
    rw [kegelTotalSum_zero_head B x₁ ((0, x₂) :: xs) h0xs (by simpa using hxs_s),
      kegelTotalSum_zero_head B x₂ xs hxs hxs_s,
      kegelTotalSum_zero_head B x₂ ((0, x₁) :: xs) h0xs' (by simpa using hxs_s),
      kegelTotalSum_zero_head B x₁ xs hxs hxs_s]
  · have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
    by_cases hw_one : w = 1
    · have hxs0 : (xs.map Prod.fst).sum = 0 :=
        le_antisymm (by linarith) (list_fst_sum_nonneg hxs)
      have hL : kegelTotalSum B ((r₁, x₁) :: (r₂, x₂) :: xs)
          (by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | h
            · exact hr₁
            · rcases List.mem_cons.mp h with rfl | h'
              · exact hr₂
              · exact hxs p h')
          (by simp only [List.map_cons, List.sum_cons]; linarith) =
          tBary B ⟨r₁, hr₁, by linarith⟩ x₁ x₂ := by
        rw [← kegelTotalSum_pair_norm B r₁ r₂ x₁ x₂ hr₁ hr₂ hw_one]
        exact kegelTotalSum_append_zero_right B [(r₁, x₁), (r₂, x₂)] xs
          (by simp [hr₁, hr₂]) hxs (by simp; linarith) hxs0
      have hR : kegelTotalSum B ((r₂, x₂) :: (r₁, x₁) :: xs)
          (by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | h
            · exact hr₂
            · rcases List.mem_cons.mp h with rfl | h'
              · exact hr₁
              · exact hxs p h')
          (by simp only [List.map_cons, List.sum_cons]; linarith) =
          tBary B ⟨r₂, hr₂, by linarith⟩ x₂ x₁ := by
        rw [← kegelTotalSum_pair_norm B r₂ r₁ x₂ x₁ hr₂ hr₁ (by linarith)]
        exact kegelTotalSum_append_zero_right B [(r₂, x₂), (r₁, x₁)] xs
          (by simp [hr₁, hr₂]) hxs (by simp; linarith) hxs0
      rw [hL, hR, tBary_comm]
      exact congrArg (fun u ↦ tBary B u x₂ x₁) (Subtype.ext (by change 1 - r₁ = r₂; linarith))
    · have hwlt : w < 1 := lt_of_le_of_ne hw1 hw_one
      rw [kegelTotalSum_split_two B r₁ r₂ x₁ x₂ xs hr₁ hr₂ hxs hsum hwpos hwlt,
        kegelTotalSum_split_two B r₂ r₁ x₂ x₁ xs hr₂ hr₁ hxs (by linarith) (by linarith)
          (by linarith)]
      have hcomm : tBary B ⟨r₁ / w, div_nonneg hr₁ (le_of_lt hwpos),
          (div_le_one hwpos).mpr (by linarith)⟩ x₁ x₂ =
          tBary B ⟨r₂ / (r₂ + r₁), div_nonneg hr₂ (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩ x₂ x₁ := by
        rw [tBary_comm]
        exact congrArg (fun u ↦ tBary B u x₂ x₁) (Subtype.ext (by
          change 1 - r₁ / (r₁ + r₂) = r₂ / (r₂ + r₁)
          field_simp [show r₁ + r₂ ≠ 0 from hw, show r₂ + r₁ ≠ 0 by linarith]; ring))
      rw [hcomm]
      refine congrArg₂ (fun u v ↦ tBary B u _ v)
        (Subtype.ext (by change r₁ + r₂ = r₂ + r₁; ring)) ?_
      exact kegelTotalSum_congr B (by congr 1; ring) _ _ _ _

/-- Proposition `KegelEqua` (iii) (`main.tex:720`): `kegelTotalSum` is permutation-invariant. -/
theorem kegelTotalSum_perm (B : DcpoAlgebra kegelTheory M) {l₁ l₂ : List (ℝ × M)}
    (hp : l₁.Perm l₂) (h₁ : ∀ p ∈ l₁, 0 ≤ p.1) (hs₁ : (l₁.map Prod.fst).sum ≤ 1)
    (h₂ : ∀ p ∈ l₂, 0 ≤ p.1) (hs₂ : (l₂.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B l₁ h₁ hs₁ = kegelTotalSum B l₂ h₂ hs₂ := by
  have hsum_eq : ∀ {a b : List (ℝ × M)}, a.Perm b → (a.map Prod.fst).sum = (b.map Prod.fst).sum :=
    fun h ↦ (h.map Prod.fst).sum_eq
  suffices hscaled : ∀ {a b : List (ℝ × M)}, a.Perm b →
      ∀ (c : ℝ) (hc : 0 ≤ c) (ha : ∀ p ∈ a, 0 ≤ p.1) (hb : ∀ p ∈ b, 0 ≤ p.1)
        (hsa : c * (a.map Prod.fst).sum ≤ 1) (hsb : c * (b.map Prod.fst).sum ≤ 1),
        kegelTotalSum B (scaleKegelList c a) (scaleKegelList_nonneg hc ha)
          (by rw [scaleKegelList_sum]; exact hsa) =
        kegelTotalSum B (scaleKegelList c b) (scaleKegelList_nonneg hc hb)
          (by rw [scaleKegelList_sum]; exact hsb) by
    have h1 := hscaled hp 1 zero_le_one h₁ h₂ (by linarith) (by linarith)
    simpa only [scaleKegelList_one] using h1
  intro a b hab
  induction hab with
  | nil => intro c _ _ _ _ _; rfl
  | @cons p a b hab ih =>
    intro c hc ha hb hsa hsb
    rcases p with ⟨r, x⟩
    have hr0 : 0 ≤ r := ha (r, x) List.mem_cons_self
    have ha' : ∀ q ∈ a, 0 ≤ q.1 := fun q hq ↦ ha q (List.mem_cons_of_mem _ hq)
    have hb' : ∀ q ∈ b, 0 ≤ q.1 := fun q hq ↦ hb q (List.mem_cons_of_mem _ hq)
    have hsa' : c * r + (scaleKegelList c a |>.map Prod.fst).sum ≤ 1 := by
      rw [scaleKegelList_sum]; simp only [List.map_cons, List.sum_cons] at hsa; linarith
    have hsb' : c * r + (scaleKegelList c b |>.map Prod.fst).sum ≤ 1 := by
      rw [scaleKegelList_sum]; simp only [List.map_cons, List.sum_cons] at hsb; linarith
    by_cases hcr1 : c * r = 1
    · have hL : kegelTotalSum B (scaleKegelList c ((r, x) :: a)) (scaleKegelList_nonneg hc ha)
          (by rw [scaleKegelList_sum]; exact hsa) = x := by
        rw [kegelTotalSum_congr B (show scaleKegelList c ((r, x) :: a) =
          (1, x) :: scaleKegelList c a by
            change (c * r, x) :: scaleKegelList c a = _; rw [hcr1]) _ _
          (by
            intro q hq; rcases List.mem_cons.mp hq with rfl | h
            · exact zero_le_one
            · exact scaleKegelList_nonneg hc ha' q h)
          (by simp; linarith)]
        exact kegelTotalSum_cons_one B x (scaleKegelList c a)
          (scaleKegelList_nonneg hc ha') (by linarith)
      have hR : kegelTotalSum B (scaleKegelList c ((r, x) :: b)) (scaleKegelList_nonneg hc hb)
          (by rw [scaleKegelList_sum]; exact hsb) = x := by
        rw [kegelTotalSum_congr B (show scaleKegelList c ((r, x) :: b) =
          (1, x) :: scaleKegelList c b by
            change (c * r, x) :: scaleKegelList c b = _; rw [hcr1]) _ _
          (by
            intro q hq; rcases List.mem_cons.mp hq with rfl | h
            · exact zero_le_one
            · exact scaleKegelList_nonneg hc hb' q h)
          (by simp; linarith)]
        exact kegelTotalSum_cons_one B x (scaleKegelList c b)
          (scaleKegelList_nonneg hc hb') (by linarith)
      rw [hL, hR]
    · have hcr_nn : 0 ≤ c * r := mul_nonneg hc hr0
      have hcr_lt : c * r < 1 :=
        lt_of_le_of_ne (by linarith [list_fst_sum_nonneg (scaleKegelList_nonneg hc ha')]) hcr1
      have h1cr : 0 < 1 - c * r := by linarith
      have hL : kegelTotalSum B (scaleKegelList c ((r, x) :: a)) (scaleKegelList_nonneg hc ha)
          (by rw [scaleKegelList_sum]; exact hsa) =
          tBary B ⟨c * r, hcr_nn, le_of_lt hcr_lt⟩ x
            (kegelTotalSum B (scaleKegelList (1 / (1 - c * r) * c) a)
              (scaleKegelList_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt h1cr)) hc) ha')
              (by
                rw [scaleKegelList_sum, mul_assoc, one_div_mul_eq_div]
                exact (div_le_one h1cr).mpr (by rw [scaleKegelList_sum] at hsa'; linarith))) := by
        rw [kegelTotalSum_congr B (show scaleKegelList c ((r, x) :: a) =
          (c * r, x) :: scaleKegelList c a by rfl) _ _
          (by
            intro q hq; rcases List.mem_cons.mp hq with rfl | h
            · exact hcr_nn
            · exact scaleKegelList_nonneg hc ha' q h)
          (by simpa using hsa')]
        rw [kegelTotalSum_cons_lt_one B (c * r) x (scaleKegelList c a) hcr_nn hcr_lt
          (scaleKegelList_nonneg hc ha') hsa']
        congr 1
        exact kegelTotalSum_congr B (scaleKegelList_comp _ _ _) _ _ _ _
      have hR : kegelTotalSum B (scaleKegelList c ((r, x) :: b)) (scaleKegelList_nonneg hc hb)
          (by rw [scaleKegelList_sum]; exact hsb) =
          tBary B ⟨c * r, hcr_nn, le_of_lt hcr_lt⟩ x
            (kegelTotalSum B (scaleKegelList (1 / (1 - c * r) * c) b)
              (scaleKegelList_nonneg (mul_nonneg (div_nonneg zero_le_one (le_of_lt h1cr)) hc) hb')
              (by
                rw [scaleKegelList_sum, mul_assoc, one_div_mul_eq_div]
                exact (div_le_one h1cr).mpr (by rw [scaleKegelList_sum] at hsb'; linarith))) := by
        rw [kegelTotalSum_congr B (show scaleKegelList c ((r, x) :: b) =
          (c * r, x) :: scaleKegelList c b by rfl) _ _
          (by
            intro q hq; rcases List.mem_cons.mp hq with rfl | h
            · exact hcr_nn
            · exact scaleKegelList_nonneg hc hb' q h)
          (by simpa using hsb')]
        rw [kegelTotalSum_cons_lt_one B (c * r) x (scaleKegelList c b) hcr_nn hcr_lt
          (scaleKegelList_nonneg hc hb') hsb']
        congr 1
        exact kegelTotalSum_congr B (scaleKegelList_comp _ _ _) _ _ _ _
      rw [hL, hR]
      congr 1
      exact ih (1 / (1 - c * r) * c) (mul_nonneg (div_nonneg zero_le_one (le_of_lt h1cr)) hc)
        ha' hb'
        (by
          rw [mul_assoc, one_div_mul_eq_div]
          exact (div_le_one h1cr).mpr (by rw [scaleKegelList_sum] at hsa'; linarith))
        (by
          rw [mul_assoc, one_div_mul_eq_div]
          exact (div_le_one h1cr).mpr (by rw [scaleKegelList_sum] at hsb'; linarith))
  | swap x y l =>
    intro c hc ha _ hsa _
    have hy : 0 ≤ c * y.1 := mul_nonneg hc (ha y List.mem_cons_self)
    have hx : 0 ≤ c * x.1 := mul_nonneg hc (ha x (List.mem_cons_of_mem _ List.mem_cons_self))
    have hl : ∀ q ∈ scaleKegelList c l, 0 ≤ q.1 :=
      scaleKegelList_nonneg hc fun q hq ↦ ha q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
    have hs : c * y.1 + c * x.1 + ((scaleKegelList c l).map Prod.fst).sum ≤ 1 := by
      rw [scaleKegelList_sum]; simp only [List.map_cons, List.sum_cons] at hsa; linarith
    exact kegelTotalSum_swap B (c * y.1) (c * x.1) y.2 x.2 (scaleKegelList c l) hy hx hl hs
  | @trans _ mid _ h12 h23 ih1 ih2 =>
    intro c hc h1 h3 hs1 hs3
    have h2 : ∀ p ∈ mid, 0 ≤ p.1 := fun p hp ↦ h1 p (h12.mem_iff.mpr hp)
    have hs2 : c * (mid.map Prod.fst).sum ≤ 1 := by rw [← hsum_eq h12]; exact hs1
    exact (ih1 c hc h1 h2 hs1 hs2).trans (ih2 c hc h2 h3 hs2 hs3)

/-- Proposition `KegelEqua` (ii) (`main.tex:719`): flattening nested Jones linear sums. -/
theorem kegelTotalSum_bind (B : DcpoAlgebra kegelTheory M)
    (l : List (ℝ × Σ' (inner : List (ℝ × M)),
      (∀ p ∈ inner, 0 ≤ p.1) ∧ (inner.map Prod.fst).sum ≤ 1))
    (hl_nn : ∀ p ∈ l, 0 ≤ p.1) (hl_sum : (l.map Prod.fst).sum ≤ 1) :
    let outer : List (ℝ × M) :=
      l.map fun p ↦ (p.1, kegelTotalSum B p.2.1 p.2.2.1 p.2.2.2)
    let flat : List (ℝ × M) :=
      l.flatMap fun p ↦ scaleKegelList p.1 p.2.1
    kegelTotalSum B outer
      (by
        intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hl_nn p hp)
      (by
        have heq : outer.map Prod.fst = l.map Prod.fst := by
          simp [outer]
        rw [heq]; exact hl_sum) =
      kegelTotalSum B flat
        (by
          intro q hq
          rcases List.mem_flatMap.mp hq with ⟨p, hp, hq'⟩
          exact scaleKegelList_nonneg (hl_nn p hp) p.2.2.1 q hq')
        (by
          have hle : (flat.map Prod.fst).sum ≤ (l.map Prod.fst).sum := by
            clear hl_sum
            induction l with
            | nil => simp [flat]
            | cons p xs ih =>
              simp only [flat, List.flatMap_cons, List.map_append, List.sum_append,
                scaleKegelList_sum, List.map_cons, List.sum_cons]
              have hp0 : 0 ≤ p.1 := hl_nn p List.mem_cons_self
              have h1 : p.1 * (p.2.1.map Prod.fst).sum ≤ p.1 := by
                nlinarith [p.2.2.2, list_fst_sum_nonneg p.2.2.1]
              have h2 := ih (fun q hq ↦ hl_nn q (List.mem_cons_of_mem _ hq))
              linarith
          exact hle.trans hl_sum) := by
  -- Prove by length induction so rescaling the tail preserves length.
  suffices hgen : ∀ (n : ℕ)
      (l : List (ℝ × Σ' (inner : List (ℝ × M)),
        (∀ p ∈ inner, 0 ≤ p.1) ∧ (inner.map Prod.fst).sum ≤ 1)),
      l.length = n → (hl_nn : ∀ p ∈ l, 0 ≤ p.1) → (hl_sum : (l.map Prod.fst).sum ≤ 1) →
      kegelTotalSum B (l.map fun p ↦ (p.1, kegelTotalSum B p.2.1 p.2.2.1 p.2.2.2))
        (by intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hl_nn p hp)
        (by
          have hf : (l.map fun p ↦ (p.1, kegelTotalSum B p.2.1 p.2.2.1 p.2.2.2)).map Prod.fst =
              l.map Prod.fst := by
            clear hl_sum hl_nn; induction l with | nil => rfl | cons _ _ ih => simp [ih]
          rw [hf]; exact hl_sum) =
      kegelTotalSum B (l.flatMap fun p ↦ scaleKegelList p.1 p.2.1)
        (by
          intro q hq
          rcases List.mem_flatMap.mp hq with ⟨p, hp, hq'⟩
          exact scaleKegelList_nonneg (hl_nn p hp) p.2.2.1 q hq')
        (by
          have hle : ((l.flatMap fun p ↦ scaleKegelList p.1 p.2.1).map Prod.fst).sum ≤
              (l.map Prod.fst).sum := by
            clear hl_sum
            induction l with
            | nil => simp
            | cons p xs ih =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append,
                scaleKegelList_sum, List.map_cons, List.sum_cons]
              have hp0 : 0 ≤ p.1 := hl_nn p List.mem_cons_self
              have h1 : p.1 * (p.2.1.map Prod.fst).sum ≤ p.1 := by
                nlinarith [p.2.2.2, list_fst_sum_nonneg p.2.2.1]
              have h2 := ih (fun q hq ↦ hl_nn q (List.mem_cons_of_mem _ hq))
              linarith
          exact hle.trans hl_sum) by
    exact hgen l.length l rfl hl_nn hl_sum
  intro n
  induction n with
  | zero =>
    intro l hlen _ _
    have hl : l = [] := List.length_eq_zero_iff.mp hlen
    subst hl; rfl
  | succ k ih =>
    intro l hlen hl_nn hl_sum
    cases l with
    | nil => simp at hlen
    | cons p xs =>
      rcases p with ⟨r, inner, hinner_nn, hinner_sum⟩
      have hr0 : 0 ≤ r := hl_nn ⟨r, ⟨inner, hinner_nn, hinner_sum⟩⟩ List.mem_cons_self
      have hxs_nn : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ hl_nn q (List.mem_cons_of_mem _ hq)
      have hsum' : r + (xs.map Prod.fst).sum ≤ 1 := by simpa using hl_sum
      by_cases hr1 : r = 1
      · subst hr1
        have hxs0 : (xs.map Prod.fst).sum = 0 :=
          le_antisymm (by linarith) (list_fst_sum_nonneg hxs_nn)
        have hflat_tail0 :
            ((xs.flatMap fun q ↦ scaleKegelList q.1 q.2.1).map Prod.fst).sum = 0 := by
          have hle : ((xs.flatMap fun q ↦ scaleKegelList q.1 q.2.1).map Prod.fst).sum ≤
              (xs.map Prod.fst).sum := by
            clear hxs0 hsum' hl_sum hlen hl_nn
            induction xs with
            | nil => simp
            | cons q ys ihy =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, scaleKegelList_sum,
                List.map_cons, List.sum_cons]
              have hq0 : 0 ≤ q.1 := hxs_nn q List.mem_cons_self
              have h1 : q.1 * (q.2.1.map Prod.fst).sum ≤ q.1 := by
                nlinarith [q.2.2.2, list_fst_sum_nonneg q.2.2.1]
              have h2 := ihy (fun z hz ↦ hxs_nn z (List.mem_cons_of_mem _ hz))
              linarith
          have hge : 0 ≤ ((xs.flatMap fun q ↦ scaleKegelList q.1 q.2.1).map Prod.fst).sum :=
            list_fst_sum_nonneg fun z hz ↦ by
              rcases List.mem_flatMap.mp hz with ⟨q, hq, hz'⟩
              exact scaleKegelList_nonneg (hxs_nn q hq) q.2.2.1 z hz'
          linarith
        have hL : kegelTotalSum B (((1, ⟨inner, hinner_nn, hinner_sum⟩) :: xs).map
            fun q ↦ (q.1, kegelTotalSum B q.2.1 q.2.2.1 q.2.2.2))
            (by intro z hz; rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩; exact hl_nn q hq)
            (by
              have hf : (((1, ⟨inner, hinner_nn, hinner_sum⟩) :: xs).map
                  fun q ↦ (q.1, kegelTotalSum B q.2.1 q.2.2.1 q.2.2.2)).map Prod.fst =
                  ((1, ⟨inner, hinner_nn, hinner_sum⟩) :: xs).map Prod.fst := by
                clear hsum' hl_sum hxs_nn hl_nn hlen hxs0 hflat_tail0 ih
                induction ((1, ⟨inner, hinner_nn, hinner_sum⟩) :: xs) with
                | nil => rfl
                | cons _ _ ih => simp [ih]
              rw [hf]; exact hl_sum) =
            kegelTotalSum B inner hinner_nn hinner_sum := by
          simp only [List.map_cons]
          exact kegelTotalSum_cons_one B _ _
            (by intro z hz; rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩; exact hxs_nn q hq)
            (by
              have hf : (xs.map fun q ↦ (q.1, kegelTotalSum B q.2.1 q.2.2.1 q.2.2.2)).map Prod.fst =
                  xs.map Prod.fst := by
                clear hsum' hl_sum hxs_nn hl_nn hlen hxs0 hflat_tail0 ih
                induction xs with | nil => rfl | cons _ _ ih => simp [ih]
              rw [hf]; exact hsum')
        rw [hL]
        have hR_eq : ((1, ⟨inner, hinner_nn, hinner_sum⟩) :: xs).flatMap
            (fun q ↦ scaleKegelList q.1 q.2.1) =
            inner ++ (xs.flatMap fun q ↦ scaleKegelList q.1 q.2.1) := by
          simp [List.flatMap_cons, scaleKegelList_one]
        rw [kegelTotalSum_congr B hR_eq _ _
          (fun z hz ↦ (List.mem_append.mp hz).elim (hinner_nn z) fun hz' ↦ by
            rcases List.mem_flatMap.mp hz' with ⟨q, hq, hz''⟩
            exact scaleKegelList_nonneg (hxs_nn q hq) q.2.2.1 z hz'')
          (by simp [hinner_sum, hflat_tail0])]
        exact (kegelTotalSum_append_zero_right B inner
          (xs.flatMap fun q ↦ scaleKegelList q.1 q.2.1) hinner_nn
          (fun z hz ↦ by
            rcases List.mem_flatMap.mp hz with ⟨q, hq, hz''⟩
            exact scaleKegelList_nonneg (hxs_nn q hq) q.2.2.1 z hz'')
          hinner_sum hflat_tail0).symm
      · have hr_lt : r < 1 := lt_of_le_of_ne (by linarith [list_fst_sum_nonneg hxs_nn]) hr1
        have h1r : 0 < 1 - r := by linarith
        have h1rne : 1 - r ≠ 0 := ne_of_gt h1r
        let xs' := xs.map fun q ↦ (1 / (1 - r) * q.1, q.2)
        have hxs'_nn : ∀ q ∈ xs', 0 ≤ q.1 := by
          intro q hq; rcases List.mem_map.mp hq with ⟨a, ha, rfl⟩
          exact mul_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) (hxs_nn a ha)
        have hxs'_sum : (xs'.map Prod.fst).sum ≤ 1 := by
          have heq : (xs'.map Prod.fst).sum = 1 / (1 - r) * (xs.map Prod.fst).sum :=
            scaleKegelList_sum (1 / (1 - r)) xs
          rw [heq, one_div_mul_eq_div]
          exact (div_le_one h1r).mpr (by linarith)
        have hxs'_fst :
            (xs'.map fun q ↦ (q.1, kegelTotalSum B q.2.1 q.2.2.1 q.2.2.2)).map Prod.fst =
              xs'.map Prod.fst := by
          clear hxs'_sum hxs'_nn hsum' hl_sum hlen hl_nn hxs_nn ih
          induction xs' with | nil => rfl | cons _ _ ih => simp [ih]
        have hxs_fst :
            (xs.map fun q ↦ (q.1, kegelTotalSum B q.2.1 q.2.2.1 q.2.2.2)).map Prod.fst =
              xs.map Prod.fst := by
          clear hxs'_sum hxs'_nn hsum' hl_sum hlen hl_nn hxs_nn ih hxs'_fst xs'
          induction xs with | nil => rfl | cons _ _ ih => simp [ih]
        have hL_step : kegelTotalSum B (((r, ⟨inner, hinner_nn, hinner_sum⟩) :: xs).map
            fun q ↦ (q.1, kegelTotalSum B q.2.1 q.2.2.1 q.2.2.2))
            (by intro z hz; rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩; exact hl_nn q hq)
            (by simp only [List.map_cons, List.sum_cons, hxs_fst]; exact hsum') =
            tBary B ⟨r, hr0, le_of_lt hr_lt⟩ (kegelTotalSum B inner hinner_nn hinner_sum)
              (kegelTotalSum B (xs'.map fun q ↦ (q.1, kegelTotalSum B q.2.1 q.2.2.1 q.2.2.2))
                (by intro z hz; rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩; exact hxs'_nn q hq)
                (by rw [hxs'_fst]; exact hxs'_sum)) := by
          simp only [List.map_cons]
          rw [kegelTotalSum_cons_lt_one B r _ _ hr0 hr_lt
            (by intro z hz; rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩; exact hxs_nn q hq)
            (by rw [hxs_fst]; exact hsum')]
          congr 1
          refine kegelTotalSum_congr B ?_ _ _ _ _
          simp [scaleKegelList, xs']
        rw [hL_step, ih xs'
          (by simp only [xs', List.length_map]; simp only [List.length_cons] at hlen; omega)
          hxs'_nn hxs'_sum, kegelTotalSum_bary]
        refine kegelTotalSum_congr B ?_ _ _ _ _
        simp only [List.flatMap_cons]
        congr 1
        have hsc_flat : scaleKegelList (1 - r) (xs'.flatMap fun q ↦ scaleKegelList q.1 q.2.1) =
            xs.flatMap fun q ↦ scaleKegelList q.1 q.2.1 := by
          have hgen : ∀ (ys : List (ℝ × Σ' (inner : List (ℝ × M)),
              (∀ p ∈ inner, 0 ≤ p.1) ∧ (inner.map Prod.fst).sum ≤ 1)),
              scaleKegelList (1 - r) ((ys.map fun q ↦ (1 / (1 - r) * q.1, q.2)).flatMap
                fun q ↦ scaleKegelList q.1 q.2.1) =
              ys.flatMap fun q ↦ scaleKegelList q.1 q.2.1 := by
            intro ys
            induction ys with
            | nil => simp [scaleKegelList]
            | cons a zs ihz =>
              simp only [List.map_cons, List.flatMap_cons, scaleKegelList, List.map_append]
              congr 1
              rw [List.map_map]
              refine List.map_congr_left fun z _ ↦ ?_
              simp only [Function.comp_apply, Prod.mk.injEq, and_true]
              field_simp [h1rne]
          exact hgen xs
        exact hsc_flat

/-- Merging two consecutive entries with the same element preserves `kegelTotalSum`. -/
theorem kegelTotalSum_merge (B : DcpoAlgebra kegelTheory M) (r₁ r₂ : ℝ) (x : M)
    (xs : List (ℝ × M)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hxs : ∀ p ∈ xs, 0 ≤ p.1)
    (hsum : r₁ + r₂ + (xs.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B ((r₁, x) :: (r₂, x) :: xs)
      (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact hr₁
        · rcases List.mem_cons.mp h with rfl | h'
          · exact hr₂
          · exact hxs p h')
      (by simpa [add_assoc] using hsum) =
      kegelTotalSum B ((r₁ + r₂, x) :: xs)
        (by
          intro p hp; rcases List.mem_cons.mp hp with rfl | h
          · exact add_nonneg hr₁ hr₂
          · exact hxs p h)
        (by simpa using hsum) := by
  set w := r₁ + r₂
  have hw0 : 0 ≤ w := add_nonneg hr₁ hr₂
  have hw1 : w ≤ 1 := by linarith [list_fst_sum_nonneg hxs]
  by_cases hw : w = 0
  · have h1 : r₁ = 0 := by linarith
    have h2 : r₂ = 0 := by linarith
    subst h1; subst h2
    have h0xs : ∀ p ∈ (0, x) :: xs, 0 ≤ p.1 := by
      intro p hp; rcases List.mem_cons.mp hp with rfl | h
      · exact le_rfl
      · exact hxs p h
    have hxs_s : (xs.map Prod.fst).sum ≤ 1 := by linarith
    rw [kegelTotalSum_zero_head B x ((0, x) :: xs) h0xs (by simpa using hxs_s),
      kegelTotalSum_zero_head B x xs hxs hxs_s]
    rw [kegelTotalSum_congr B (show ((0 + 0, x) :: xs) = (0, x) :: xs by norm_num) _ _ h0xs
      (by simpa using hxs_s),
      kegelTotalSum_zero_head B x xs hxs hxs_s]
  · have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
    by_cases hw_one : w = 1
    · have hxs0 : (xs.map Prod.fst).sum = 0 :=
        le_antisymm (by linarith) (list_fst_sum_nonneg hxs)
      have hL : kegelTotalSum B ((r₁, x) :: (r₂, x) :: xs)
          (by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | h
            · exact hr₁
            · rcases List.mem_cons.mp h with rfl | h'
              · exact hr₂
              · exact hxs p h')
          (by simp only [List.map_cons, List.sum_cons]; linarith) = x := by
        conv_rhs =>
          rw [← tBary_id B ⟨r₁, hr₁, by linarith⟩ x,
            ← kegelTotalSum_pair_norm B r₁ r₂ x x hr₁ hr₂ hw_one]
        exact kegelTotalSum_append_zero_right B [(r₁, x), (r₂, x)] xs
          (by simp [hr₁, hr₂]) hxs (by simp; linarith) hxs0
      have hR : kegelTotalSum B ((r₁ + r₂, x) :: xs)
          (by
            intro p hp; rcases List.mem_cons.mp hp with rfl | h
            · exact add_nonneg hr₁ hr₂
            · exact hxs p h)
          (by simp only [List.map_cons, List.sum_cons]; linarith) = x := by
        rw [kegelTotalSum_congr B
          (show ((r₁ + r₂, x) :: xs) = (1, x) :: xs by rw [show r₁ + r₂ = 1 from hw_one]) _ _
          (by
            intro p hp; rcases List.mem_cons.mp hp with rfl | h
            · exact zero_le_one
            · exact hxs p h)
          (by simp; linarith)]
        exact kegelTotalSum_cons_one B x xs hxs (by linarith)
      rw [hL, hR]
    · have hwlt : w < 1 := lt_of_le_of_ne hw1 hw_one
      rw [kegelTotalSum_split_two B r₁ r₂ x x xs hr₁ hr₂ hxs hsum hwpos hwlt, tBary_id,
        kegelTotalSum_cons_lt_one B w x xs hw0 hwlt hxs hsum]

/-- Monotonicity of `kegelTotalSum` in the carrier elements (fixed weights). -/
theorem kegelTotalSum_mono_pts (B : DcpoAlgebra kegelTheory M) :
    ∀ (n : ℕ) (l₁ l₂ : List (ℝ × M)), l₁.length = n → l₂.length = n →
      l₁.map Prod.fst = l₂.map Prod.fst →
      (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i].2 ≤ l₂[i].2) →
      (h₁ : ∀ p ∈ l₁, 0 ≤ p.1) → (hs₁ : (l₁.map Prod.fst).sum ≤ 1) →
      (h₂ : ∀ p ∈ l₂, 0 ≤ p.1) → (hs₂ : (l₂.map Prod.fst).sum ≤ 1) →
      kegelTotalSum B l₁ h₁ hs₁ ≤ kegelTotalSum B l₂ h₂ hs₂ := by
  intro n
  induction n with
  | zero =>
    intro l₁ l₂ hl₁ hl₂ _ _ _ _ _ _
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hl₂
    | cons _ _ => simp at hl₁
  | succ k ih =>
    intro l₁ l₂ hl₁ hl₂ hwt hpt h₁ hs₁ h₂ hs₂
    cases l₁ with
    | nil => simp at hl₁
    | cons p₁ xs₁ =>
      cases l₂ with
      | nil => simp at hl₂
      | cons p₂ xs₂ =>
        rcases p₁ with ⟨r₁, x₁⟩; rcases p₂ with ⟨r₂, x₂⟩
        simp only [List.map_cons, List.cons.injEq] at hwt
        rcases hwt with ⟨rfl, hwt'⟩
        have hx : x₁ ≤ x₂ := hpt 0 (by simp) (by simp)
        have hxs₁ : ∀ q ∈ xs₁, 0 ≤ q.1 := fun q hq ↦ h₁ q (List.mem_cons_of_mem _ hq)
        have hxs₂ : ∀ q ∈ xs₂, 0 ≤ q.1 := fun q hq ↦ h₂ q (List.mem_cons_of_mem _ hq)
        have hr0 : 0 ≤ r₁ := h₁ (r₁, x₁) List.mem_cons_self
        have hs1' : r₁ + (xs₁.map Prod.fst).sum ≤ 1 := by simpa using hs₁
        have hs2' : r₁ + (xs₂.map Prod.fst).sum ≤ 1 := by simpa using hs₂
        by_cases hr1 : r₁ = 1
        · subst hr1
          rw [kegelTotalSum_cons_one B x₁ xs₁ hxs₁ hs1', kegelTotalSum_cons_one B x₂ xs₂ hxs₂ hs2']
          exact hx
        · have hr_lt : r₁ < 1 := lt_of_le_of_ne (by linarith [list_fst_sum_nonneg hxs₁]) hr1
          have h1r : 0 < 1 - r₁ := by linarith
          rw [kegelTotalSum_cons_lt_one B r₁ x₁ xs₁ hr0 hr_lt hxs₁ hs1',
            kegelTotalSum_cons_lt_one B r₁ x₂ xs₂ hr0 hr_lt hxs₂ hs2']
          refine tBary_mono B _ hx (ih _ _
            (by simp only [scaleKegelList, List.length_map]; simp only [List.length_cons] at hl₁
                omega)
            (by simp only [scaleKegelList, List.length_map]; simp only [List.length_cons] at hl₂
                omega) ?_ ?_ _ _ _ _)
          · simp only [scaleKegelList, List.map_map]
            have : ∀ l : List (ℝ × M),
                (List.map (Prod.fst ∘ fun p ↦ (1 / (1 - r₁) * p.1, p.2)) l) =
                (l.map Prod.fst).map (fun a ↦ 1 / (1 - r₁) * a) := fun l ↦ by
              induction l with | nil => rfl | cons _ _ _ => simp
            rw [this, this, hwt']
          · intro i hi₁ hi₂
            simp only [scaleKegelList, List.length_map] at hi₁ hi₂
            simp only [scaleKegelList, List.getElem_map]
            exact hpt (i + 1) (by simp; omega) (by simp; omega)

/-- Monotonicity of `kegelTotalSum` in a leading weight `r ≤ s`. -/
theorem kegelTotalSum_mono_head_weight (B : DcpoAlgebra kegelTheory M) (r s : ℝ) (x : M)
    (xs : List (ℝ × M)) (hr : 0 ≤ r) (hrs : r ≤ s) (hxs : ∀ p ∈ xs, 0 ≤ p.1)
    (hsum : s + (xs.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B ((r, x) :: xs)
      (by
        intro p hp; rcases List.mem_cons.mp hp with rfl | h
        · exact hr
        · exact hxs p h)
      (by simp only [List.map_cons, List.sum_cons]; linarith) ≤
      kegelTotalSum B ((s, x) :: xs)
        (by
          intro p hp; rcases List.mem_cons.mp hp with rfl | h
          · linarith
          · exact hxs p h)
        (by simpa using hsum) := by
  have hdiff : 0 ≤ s - r := sub_nonneg.mpr hrs
  have hsum2 : (s - r) + r + (xs.map Prod.fst).sum ≤ 1 := by linarith
  calc kegelTotalSum B ((r, x) :: xs) _ _
      = kegelTotalSum B ((s - r, tZero B) :: (r, x) :: xs)
          (by
            intro p hp; rcases List.mem_cons.mp hp with rfl | h
            · exact hdiff
            · rcases List.mem_cons.mp h with rfl | h'
              · exact hr
              · exact hxs p h')
          (by simp only [List.map_cons, List.sum_cons]; linarith) :=
          (kegelTotalSum_zero_val B (s - r) ((r, x) :: xs) hdiff _ (by simp; linarith)).symm
    _ ≤ kegelTotalSum B ((s - r, x) :: (r, x) :: xs)
          (by
            intro p hp; rcases List.mem_cons.mp hp with rfl | h
            · exact hdiff
            · rcases List.mem_cons.mp h with rfl | h'
              · exact hr
              · exact hxs p h')
          (by simp only [List.map_cons, List.sum_cons]; linarith) := by
          refine kegelTotalSum_mono_pts B ((s - r, x) :: (r, x) :: xs).length
            ((s - r, tZero B) :: (r, x) :: xs) ((s - r, x) :: (r, x) :: xs)
            rfl rfl rfl (fun i hi₁ _ ↦ ?_) _ _ _ _
          cases i with
          | zero => exact tZero_le B x
          | succ j => exact le_rfl
    _ = kegelTotalSum B ((s - r + r, x) :: xs) _ _ :=
          kegelTotalSum_merge B (s - r) r x xs hdiff hr hxs hsum2
    _ = kegelTotalSum B ((s, x) :: xs) _ _ :=
          kegelTotalSum_congr B (by simp [sub_add_cancel]) _ _ _ _

/-- Syntactic `DTerm` computing `kegelNormSum`. -/
noncomputable def kegelNormSumTerm :
    (l : List (ℝ × ℕ)) → (∀ p ∈ l, 0 ≤ p.1) → (l.map Prod.fst).sum = 1 → DTerm kegelSignature
  | [], _, hsum => absurd hsum (by norm_num)
  | (r, idx) :: xs, hnn, hsum =>
    have hr0 : 0 ≤ r := hnn (r, idx) List.mem_cons_self
    have hxs_nn : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
    have hsum' : r + (xs.map Prod.fst).sum = 1 := by simpa using hsum
    have hr1 : r ≤ 1 := by linarith [list_fst_sum_nonneg hxs_nn]
    if hr : r = 1 then .var idx
    else
      have h1r : 0 < 1 - r := by linarith [lt_of_le_of_ne hr1 hr]
      have hsc_sum : ((scaleKegelList (1 / (1 - r)) xs).map Prod.fst).sum = 1 := by
        rw [scaleKegelList_sum]
        have hxs_sum : (xs.map Prod.fst).sum = 1 - r := by linarith
        rw [hxs_sum]; field_simp [ne_of_gt h1r]
      kegelBaryTerm ⟨r, hr0, hr1⟩ (.var idx)
        (kegelNormSumTerm (scaleKegelList (1 / (1 - r)) xs)
          (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) hxs_nn) hsc_sum)
termination_by l => l.length
decreasing_by simp [scaleKegelList]

/-- Syntactic `DTerm` computing `kegelTotalSum`. -/
noncomputable def kegelTotalSumTerm (l : List (ℝ × ℕ))
    (hnn : ∀ p ∈ l, 0 ≤ p.1) (hsum : (l.map Prod.fst).sum ≤ 1) : DTerm kegelSignature :=
  let s := (l.map Prod.fst).sum
  if hs : s = 0 then kegelZeroTerm
  else
    have hspos : 0 < s := lt_of_le_of_ne (list_fst_sum_nonneg hnn) (Ne.symm hs)
    have hsc : ((scaleKegelList (1 / s) l).map Prod.fst).sum = 1 := by
      rw [scaleKegelList_sum]; change 1 / s * s = 1; field_simp [ne_of_gt hspos]
    kegelSmulTerm ⟨s, le_of_lt hspos, hsum⟩
      (kegelNormSumTerm (scaleKegelList (1 / s) l)
        (scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt hspos)) hnn) hsc)

private theorem kegelNormSum_eq_evalTotal (B : DcpoAlgebra kegelTheory M) (ρ : ℕ → M) :
    ∀ (n : ℕ) (l : List (ℝ × ℕ)), l.length = n →
      (hnn : ∀ p ∈ l, 0 ≤ p.1) → (hsum : (l.map Prod.fst).sum = 1) →
      kegelNormSum B (l.map fun p ↦ (p.1, ρ p.2))
        (by intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hnn p hp)
        (by rw [list_map_fst_snd]; exact hsum) =
        evalTotal B.op0 B.op1 ρ (kegelNormSumTerm l hnn hsum) := by
  intro n
  induction n with
  | zero =>
    intro l hlen _ hsum
    cases l with
    | nil => simp at hsum
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hlen hnn hsum
    cases l with
    | nil => simp at hlen
    | cons p xs =>
      rcases p with ⟨r, idx⟩
      simp only [List.map_cons, kegelNormSum, kegelNormSumTerm]
      split_ifs with hr1
      · rfl
      · have hmap_sc : scaleKegelList (1 / (1 - r)) (xs.map fun q ↦ (q.1, ρ q.2)) =
            (scaleKegelList (1 / (1 - r)) xs).map fun q ↦ (q.1, ρ q.2) := by
          simp [scaleKegelList]
        rw [evalTotal_kegelBary]
        congr 1
        rw [kegelNormSum_congr B hmap_sc _ _
          (by
            intro q hq; rcases List.mem_map.mp hq with ⟨a, ha, rfl⟩
            exact scaleKegelList_nonneg (div_nonneg zero_le_one (by
              have hxs := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
              have hsum' : r + (xs.map Prod.fst).sum = 1 := by simpa using hsum
              linarith [list_fst_sum_nonneg hxs])) (fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq))
              a ha)
          (by
            have hxs := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
            have hsum' : r + (xs.map Prod.fst).sum = 1 := by simpa using hsum
            have h1r : 0 < 1 - r := by
              have : r ≤ 1 := by linarith [list_fst_sum_nonneg hxs]
              linarith [lt_of_le_of_ne this hr1]
            rw [list_map_fst_snd, scaleKegelList_sum]
            have hxs_s : (xs.map Prod.fst).sum = 1 - r := by linarith
            rw [hxs_s]; field_simp [ne_of_gt h1r])]
        exact ih (scaleKegelList (1 / (1 - r)) xs)
          (by simp only [scaleKegelList, List.length_map]; simp only [List.length_cons] at hlen
              omega) _ _

/-- Every `kegelTotalSum` equals `evalTotal` of the corresponding syntactic `kegelTotalSumTerm`. -/
theorem kegelTotalSum_eq_evalTotal (B : DcpoAlgebra kegelTheory M) (ρ : ℕ → M)
    (l : List (ℝ × ℕ)) (hnn : ∀ p ∈ l, 0 ≤ p.1) (hsum : (l.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B (l.map fun p ↦ (p.1, ρ p.2))
      (by intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hnn p hp)
      (by rw [list_map_fst_snd]; exact hsum) =
      evalTotal B.op0 B.op1 ρ (kegelTotalSumTerm l hnn hsum) := by
  unfold kegelTotalSum kegelTotalSumTerm
  have hsum_eq : ((l.map fun p ↦ (p.1, ρ p.2)).map Prod.fst).sum = (l.map Prod.fst).sum := by
    rw [list_map_fst_snd]
  simp only [hsum_eq]
  split_ifs with hs
  · exact (evalTotal_kegelZero B ρ).symm
  · have hsc : scaleKegelList (1 / (l.map Prod.fst).sum) (l.map fun p ↦ (p.1, ρ p.2)) =
        (scaleKegelList (1 / (l.map Prod.fst).sum) l).map fun p ↦ (p.1, ρ p.2) := by
      simp [scaleKegelList]
    have hspos : 0 < (l.map Prod.fst).sum :=
      lt_of_le_of_ne (list_fst_sum_nonneg hnn) (Ne.symm hs)
    have hsmul_eval : ∀ (r' : unitInterval) (t : DTerm kegelSignature),
        evalTotal B.op0 B.op1 ρ (kegelSmulTerm r' t) = tSMul B r' (evalTotal B.op0 B.op1 ρ t) :=
      fun _ _ ↦ rfl
    rw [hsmul_eval]
    congr 1
    rw [kegelNormSum_congr B hsc _ _
      (by
        intro q hq; rcases List.mem_map.mp hq with ⟨a, ha, rfl⟩
        exact scaleKegelList_nonneg (div_nonneg zero_le_one (le_of_lt hspos)) hnn a ha)
      (by
        rw [list_map_fst_snd, scaleKegelList_sum]; field_simp [ne_of_gt hspos])]
    exact kegelNormSum_eq_evalTotal B ρ _ _ rfl _ _

/-- Finset-indexed Jones linear sum `∑_{i ∈ s} r_i x_i` in a total dcpo kegelspitze. -/
noncomputable def kegelFinSum {ι : Type*} (B : DcpoAlgebra kegelTheory M) (s : Finset ι)
    (r : ι → ℝ) (x : ι → M) (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) : M :=
  kegelTotalSum B (s.toList.map fun i ↦ (r i, x i))
    (by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
      exact hr i (Finset.mem_toList.mp hi))
    (by
      have heq : ((s.toList.map fun i ↦ (r i, x i)).map Prod.fst).sum = ∑ i ∈ s, r i := by
        rw [List.map_map]; exact list_map_sum_toList s r
      rw [heq]; exact hsum)

/-- `kegelFinSum` agrees with `kegelTotalSum` on any nodup enumeration of `s`. -/
theorem kegelFinSum_eq_list {ι : Type*} (B : DcpoAlgebra kegelTheory M) (s : Finset ι)
    (l : List ι) (hl : l.Perm s.toList) (r : ι → ℝ) (x : ι → M)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) :
    kegelFinSum B s r x hr hsum =
      kegelTotalSum B (l.map fun i ↦ (r i, x i))
        (by
          intro p hp
          rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
          exact hr i (Finset.mem_toList.mp (hl.subset hi)))
        (by
          have heq : ((l.map fun i ↦ (r i, x i)).map Prod.fst).sum = ∑ i ∈ s, r i := by
            rw [List.map_map]
            have hpeq : (l.map (Prod.fst ∘ fun i ↦ (r i, x i))).sum =
                (s.toList.map r).sum := (hl.map r).sum_eq
            rw [hpeq, list_map_sum_toList]
          rw [heq]; exact hsum) :=
  kegelTotalSum_perm B (hl.symm.map _) _ _ _ _

end TotalKegelSums

end Papers.arxiv_2503_06036
