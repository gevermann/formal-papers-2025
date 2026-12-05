module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halina Wiśniewska, "Weierstrass functions
   and a generalization of the additive-multiplicative Weierstrass inequality",
   arXiv:2512.04650 (v1), https://arxiv.org/abs/2512.04650. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Weierstrass Functions: Definitions and Algebraic Inequalities

Foundational definitions and algebraic inequalities for Weierstrass functions on the intervals
`(0, 1]` and `[1, ∞)`, formalizing Section 1 of Halina Wiśniewska, *"Weierstrass functions and a
generalization of the additive-multiplicative Weierstrass inequality"* (`arXiv:2512.04650v1`).

## Main declarations

* `Papers.arxiv_2512_04650.IsWeierstrassInterval`,
  `Papers.arxiv_2512_04650.isWeierstrassInterval_def`,
  `Papers.arxiv_2512_04650.isWeierstrassInterval_iff`,
  `Papers.arxiv_2512_04650.isWeierstrassInterval_Ioc_zero_one`,
  `Papers.arxiv_2512_04650.isWeierstrassInterval_Ici_one`,
  `Papers.arxiv_2512_04650.IsWeierstrassInterval.one_mem`,
  `Papers.arxiv_2512_04650.IsWeierstrassInterval.pos_of_mem`,
  `Papers.arxiv_2512_04650.IsWeierstrassInterval.mul_mem`,
  `Papers.arxiv_2512_04650.IsWeierstrassInterval.prod_mem`,
  `Papers.arxiv_2512_04650.IsWeierstrassInterval.prod_fin_mem`:
  admissible Weierstrass domains `(0, 1]` and `[1, ∞)` and their multiplicative closure.
* `Papers.arxiv_2512_04650.classical_weierstrass_ineq`,
  `Papers.arxiv_2512_04650.classical_weierstrass_ineq_fin`,
  `Papers.arxiv_2512_04650.classical_weierstrass_subst_ineq`,
  `Papers.arxiv_2512_04650.classical_weierstrass_ineq_iff_subst`,
  `Papers.arxiv_2512_04650.classical_weierstrass_subst_iff_binary`,
  `Papers.arxiv_2512_04650.add_sub_one_le_mul_of_mem_Ioc`,
  `Papers.arxiv_2512_04650.add_sub_one_le_mul_of_mem_Ici`,
  `Papers.arxiv_2512_04650.add_sub_one_le_mul_of_isWeierstrassInterval`:
  the classical Weierstrass product inequality, its substituted form, and its binary cases.
* `Papers.arxiv_2512_04650.IsSubmultiplicativeOn`,
  `Papers.arxiv_2512_04650.isSubmultiplicativeOn_def`,
  `Papers.arxiv_2512_04650.isSubmultiplicativeOn_iff`,
  `Papers.arxiv_2512_04650.IsSubmultiplicativeOn.prod_le`:
  submultiplicativity on a subset of `ℝ` and its `n`-ary product inequality.
* `Papers.arxiv_2512_04650.IsLeftWeierstrass`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_def`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_iff`,
  `Papers.arxiv_2512_04650.IsLeftWeierstrass.pos`,
  `Papers.arxiv_2512_04650.IsLeftWeierstrass.map_one`,
  `Papers.arxiv_2512_04650.IsLeftWeierstrass.ineq`,
  `Papers.arxiv_2512_04650.IsLeftWeierstrass.sum_sub_le_map_prod`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_iff_forall_prod`:
  left-Weierstrass (`l`-Weierstrass) functions and equivalence with the `n`-ary lower bound.
* `Papers.arxiv_2512_04650.IsRightWeierstrass`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_def`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_iff`,
  `Papers.arxiv_2512_04650.IsRightWeierstrass.pos`,
  `Papers.arxiv_2512_04650.IsRightWeierstrass.map_one`,
  `Papers.arxiv_2512_04650.IsRightWeierstrass.ineq`,
  `Papers.arxiv_2512_04650.IsRightWeierstrass.map_prod_le_sum_sub`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_iff_forall_prod`,
  `Papers.arxiv_2512_04650.IsRightWeierstrass.isSubmultiplicativeOn`:
  right-Weierstrass (`r`-Weierstrass) functions and submultiplicativity for self-maps.
* `Papers.arxiv_2512_04650.IsWeierstrassFun`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_def`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_iff`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn`,
  `Papers.arxiv_2512_04650.IsWeierstrassFun.pos`,
  `Papers.arxiv_2512_04650.IsWeierstrassFun.map_one`,
  `Papers.arxiv_2512_04650.IsWeierstrassFun.isLeftWeierstrass`,
  `Papers.arxiv_2512_04650.IsWeierstrassFun.isSubmultiplicativeOn`,
  `Papers.arxiv_2512_04650.IsWeierstrassFun.add_sub_one_le`,
  `Papers.arxiv_2512_04650.IsWeierstrassFun.le_mul`,
  `Papers.arxiv_2512_04650.IsWeierstrassFun.sum_sub_le_map_prod`,
  `Papers.arxiv_2512_04650.IsWeierstrassFun.map_prod_le_prod`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_iff_forall_prod`,
  `Papers.arxiv_2512_04650.IsWeierstrassFun.mul_sub_one_nonneg`,
  `Papers.arxiv_2512_04650.IsWeierstrassFun.range_subset_Ioc_or_Ici`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_id`:
  Weierstrass functions, `n`-ary equivalence, range dichotomy, and the identity witness.
* `Papers.arxiv_2512_04650.weierstrass_inv_ineq`,
  `Papers.arxiv_2512_04650.weierstrass_inv_prod_ineq`,
  `Papers.arxiv_2512_04650.weierstrass_equiv_ineq`,
  `Papers.arxiv_2512_04650.weierstrass_equiv_prod_ineq`:
  generalized Weierstrass inequalities for right-inverse maps and equivalences on `J`.

## Source correspondence

* `WeierstrassaInequality.tex` (Section 1, `arXiv:2512.04650v1`):
  * `\label{klasycz}`: `Papers.arxiv_2512_04650.classical_weierstrass_ineq`,
    `Papers.arxiv_2512_04650.classical_weierstrass_ineq_fin`.
  * `\label{klasycz-po-podst}`: `Papers.arxiv_2512_04650.classical_weierstrass_subst_ineq`,
    `Papers.arxiv_2512_04650.classical_weierstrass_ineq_iff_subst`.
  * `\label{W}`, `\label{nr}`: `Papers.arxiv_2512_04650.add_sub_one_le_mul_of_mem_Ioc`,
    `Papers.arxiv_2512_04650.add_sub_one_le_mul_of_mem_Ici`,
    `Papers.arxiv_2512_04650.add_sub_one_le_mul_of_isWeierstrassInterval`.
  * `\label{klasycz-po-podst}`, `\label{W}`:
    `Papers.arxiv_2512_04650.classical_weierstrass_subst_iff_binary`.
  * Definition 1:
    `Papers.arxiv_2512_04650.IsWeierstrassInterval`,
    `Papers.arxiv_2512_04650.IsWeierstrassFun`,
    `Papers.arxiv_2512_04650.isWeierstrassFun_iff_forall_prod`,
    `Papers.arxiv_2512_04650.isWeierstrassFun_id`.
  * Definition 2:
    `Papers.arxiv_2512_04650.IsSubmultiplicativeOn`,
    `Papers.arxiv_2512_04650.IsLeftWeierstrass`,
    `Papers.arxiv_2512_04650.IsRightWeierstrass`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_iff_forall_prod`.
  * Remark 1:
    `Papers.arxiv_2512_04650.IsRightWeierstrass.isSubmultiplicativeOn`.
  * Theorem 1:
    `Papers.arxiv_2512_04650.weierstrass_inv_ineq`,
    `Papers.arxiv_2512_04650.weierstrass_inv_prod_ineq`,
    `Papers.arxiv_2512_04650.weierstrass_equiv_ineq`,
    `Papers.arxiv_2512_04650.weierstrass_equiv_prod_ineq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_04650

section Intervals

/-- A subset `J : Set ℝ` is an admissible **Weierstrass interval** when it equals either
`Set.Ioc 0 1` (`(0, 1]`) or `Set.Ici 1` (`[1, ∞)`). -/
@[expose] def IsWeierstrassInterval (J : Set ℝ) : Prop :=
  J = Set.Ioc (0 : ℝ) 1 ∨ J = Set.Ici (1 : ℝ)

/-- Definitional equality for `Papers.arxiv_2512_04650.IsWeierstrassInterval`. -/
theorem isWeierstrassInterval_def (J : Set ℝ) :
    IsWeierstrassInterval J = (J = Set.Ioc (0 : ℝ) 1 ∨ J = Set.Ici (1 : ℝ)) :=
  rfl

/-- Characterization of `Papers.arxiv_2512_04650.IsWeierstrassInterval`. -/
@[simp, grind =]
theorem isWeierstrassInterval_iff (J : Set ℝ) :
    IsWeierstrassInterval J ↔ J = Set.Ioc (0 : ℝ) 1 ∨ J = Set.Ici (1 : ℝ) :=
  Iff.rfl

/-- The half-open unit interval `(0, 1]` is a Weierstrass interval. -/
theorem isWeierstrassInterval_Ioc_zero_one : IsWeierstrassInterval (Set.Ioc (0 : ℝ) 1) :=
  Or.inl rfl

/-- The closed ray `[1, ∞)` is a Weierstrass interval. -/
theorem isWeierstrassInterval_Ici_one : IsWeierstrassInterval (Set.Ici (1 : ℝ)) :=
  Or.inr rfl

/-- Every Weierstrass interval contains `1`. -/
theorem IsWeierstrassInterval.one_mem {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    (1 : ℝ) ∈ J := by
  rcases hJ with rfl | rfl
  · exact ⟨zero_lt_one, le_rfl⟩
  · exact le_rfl

/-- Every element of a Weierstrass interval is strictly positive. -/
theorem IsWeierstrassInterval.pos_of_mem {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {x : ℝ} (hx : x ∈ J) : 0 < x := by
  rcases hJ with rfl | rfl
  · exact hx.1
  · exact lt_of_lt_of_le zero_lt_one hx

/-- Every Weierstrass interval is closed under multiplication. -/
theorem IsWeierstrassInterval.mul_mem {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) : x * y ∈ J := by
  rcases hJ with rfl | rfl
  · exact ⟨mul_pos hx.1 hy.1, by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩
  · have hx1 : (1 : ℝ) ≤ x := hx
    have hy1 : (1 : ℝ) ≤ y := hy
    change (1 : ℝ) ≤ x * y
    nlinarith

/-- Every Weierstrass interval is closed under finite `Finset` products. -/
theorem IsWeierstrassInterval.prod_mem {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, x i ∈ J) :
    (∏ i ∈ s, x i) ∈ J := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hJ.one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact hJ.mul_mem (hx i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))

/-- Every Weierstrass interval is closed under finite products indexed by `Fin n`. -/
theorem IsWeierstrassInterval.prod_fin_mem {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ J) :
    (∏ i, x i) ∈ J :=
  hJ.prod_mem Finset.univ fun i _ ↦ hx i

end Intervals

section ClassicalInequalities

/-- Binary Weierstrass inequality on `(0, 1]`: `x + y - 1 ≤ x * y` for `x, y ∈ (0, 1]`. -/
theorem add_sub_one_le_mul_of_mem_Ioc {x y : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    x + y - 1 ≤ x * y := by
  have h : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  linarith

/-- Binary Weierstrass inequality on `[1, ∞)`: `x + y - 1 ≤ x * y` for `x, y ∈ [1, ∞)`. -/
theorem add_sub_one_le_mul_of_mem_Ici {x y : ℝ}
    (hx : x ∈ Set.Ici (1 : ℝ)) (hy : y ∈ Set.Ici (1 : ℝ)) :
    x + y - 1 ≤ x * y := by
  have h : 0 ≤ (x - 1) * (y - 1) := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  linarith

/-- Binary Weierstrass inequality on any Weierstrass interval `J`:
`x + y - 1 ≤ x * y` for `x, y ∈ J`. -/
theorem add_sub_one_le_mul_of_isWeierstrassInterval {J : Set ℝ}
    (hJ : IsWeierstrassInterval J) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    x + y - 1 ≤ x * y := by
  rcases hJ with rfl | rfl
  · exact add_sub_one_le_mul_of_mem_Ioc hx hy
  · exact add_sub_one_le_mul_of_mem_Ici hx hy

/-- Classical Weierstrass product inequality over a `Finset`: for `a i ∈ (0, 1)` on `s`,
`1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`. -/
theorem classical_weierstrass_ineq {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, a i ∈ Set.Ioo (0 : ℝ) 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hai : a i ∈ Set.Ioo (0 : ℝ) 1 := ha i (Finset.mem_insert_self i s)
    have hih : 1 - ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 - a j) :=
      ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj ↦ (ha j (Finset.mem_insert_of_mem hj)).1.le
    nlinarith [hai.1, hai.2]

/-- Classical Weierstrass product inequality indexed by `Fin n` with `2 ≤ n`:
`1 - ∑ i, a i ≤ ∏ i, (1 - a i)` whenever `a i ∈ (0, 1)` for every `i`. -/
theorem classical_weierstrass_ineq_fin {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) :
    1 - ∑ i, a i ≤ ∏ i, (1 - a i) := by
  revert a ha
  induction n, hn using Nat.le_induction with
  | base =>
    intro a ha
    rw [Fin.sum_univ_two, Fin.prod_univ_two]
    nlinarith [(ha 0).1, (ha 1).1]
  | succ k _ ih =>
    intro a ha
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hih : 1 - ∑ i : Fin k, a i.castSucc ≤ ∏ i : Fin k, (1 - a i.castSucc) :=
      ih (fun i ↦ a i.castSucc) (fun i ↦ ha i.castSucc)
    have hsum : 0 ≤ ∑ i : Fin k, a i.castSucc :=
      Finset.sum_nonneg fun i _ ↦ (ha i.castSucc).1.le
    have hlast : a (Fin.last k) ∈ Set.Ioo (0 : ℝ) 1 := ha (Fin.last k)
    nlinarith [hlast.1, hlast.2]

/-- Substituted classical Weierstrass inequality: for `2 ≤ n` and `x i ∈ (0, 1]`,
`∑ i, x i - ((n : ℝ) - 1) ≤ ∏ i, x i`. -/
theorem classical_weierstrass_subst_ineq {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) :
    ∑ i, x i - ((n : ℝ) - 1) ≤ ∏ i, x i := by
  revert x hx
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx
    rw [Fin.sum_univ_two, Fin.prod_univ_two]
    have h2 := add_sub_one_le_mul_of_mem_Ioc (hx 0) (hx 1)
    push_cast
    linarith
  | succ k _ ih =>
    intro x hx
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hih : ∑ i : Fin k, x i.castSucc - ((k : ℝ) - 1) ≤ ∏ i : Fin k, x i.castSucc :=
      ih (fun i ↦ x i.castSucc) (fun i ↦ hx i.castSucc)
    have hprod : (∏ i : Fin k, x i.castSucc) ∈ Set.Ioc (0 : ℝ) 1 :=
      isWeierstrassInterval_Ioc_zero_one.prod_fin_mem fun i ↦ hx i.castSucc
    have h2 := add_sub_one_le_mul_of_mem_Ioc hprod (hx (Fin.last k))
    push_cast
    linarith

/-- Equivalence between the classical Weierstrass inequality and its substituted form under
`x i = 1 - a i` for `a i ∈ (0, 1)`. -/
theorem classical_weierstrass_ineq_iff_subst {n : ℕ} (a : Fin n → ℝ) :
    ((∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) ∧ 1 - ∑ i, a i ≤ ∏ i, (1 - a i)) ↔
      ((∀ i, 1 - a i ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∑ i, (1 - a i) - ((n : ℝ) - 1) ≤ ∏ i, (1 - a i)) := by
  have hmem : (∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) ↔ (∀ i, 1 - a i ∈ Set.Ioo (0 : ℝ) 1) := by
    refine forall_congr' fun i ↦ ?_
    constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
  have hsum : ∑ i : Fin n, (1 - a i) - ((n : ℝ) - 1) = 1 - ∑ i : Fin n, a i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    linarith
  rw [hmem, hsum]

/-- Equivalence between the substituted classical Weierstrass inequality
`(\ref{klasycz-po-podst})` for all `n ≥ 2` on `(0, 1]` and its binary case `(\ref{W})`. -/
theorem classical_weierstrass_subst_iff_binary :
    (∀ {n : ℕ}, 2 ≤ n → ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) →
        ∑ i, x i - ((n : ℝ) - 1) ≤ ∏ i, x i) ↔
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, x + y - 1 ≤ x * y) := by
  constructor
  · intro h x hx y hy
    have hv : ∀ i : Fin 2, ![x, y] i ∈ Set.Ioc (0 : ℝ) 1 := Fin.forall_fin_two.mpr ⟨hx, hy⟩
    have h2 := h le_rfl ![x, y] hv
    rw [Fin.sum_univ_two, Fin.prod_univ_two] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h2
    linarith
  · intro _ n hn x hx
    exact classical_weierstrass_subst_ineq hn x hx

end ClassicalInequalities

section Predicates

/-- A function `f : ℝ → ℝ` is **submultiplicative** on `J : Set ℝ` if
`f (x * y) ≤ f x * f y` for all `x, y ∈ J`. -/
@[expose] def IsSubmultiplicativeOn (f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, f (x * y) ≤ f x * f y

/-- Definitional equality for `Papers.arxiv_2512_04650.IsSubmultiplicativeOn`. -/
theorem isSubmultiplicativeOn_def (f : ℝ → ℝ) (J : Set ℝ) :
    IsSubmultiplicativeOn f J = (∀ x ∈ J, ∀ y ∈ J, f (x * y) ≤ f x * f y) :=
  rfl

/-- Characterization of `Papers.arxiv_2512_04650.IsSubmultiplicativeOn`. -/
@[simp, grind =]
theorem isSubmultiplicativeOn_iff (f : ℝ → ℝ) (J : Set ℝ) :
    IsSubmultiplicativeOn f J ↔ ∀ x ∈ J, ∀ y ∈ J, f (x * y) ≤ f x * f y :=
  Iff.rfl

/-- A nonnegative submultiplicative function on a Weierstrass interval `J` satisfies
`f (∏ i, x i) ≤ ∏ i, f (x i)` for every nonempty tuple `x : Fin n → ℝ` (`1 ≤ n`) in `J`. -/
theorem IsSubmultiplicativeOn.prod_le {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsSubmultiplicativeOn f J) (hJ : IsWeierstrassInterval J)
    (hnonneg : ∀ y ∈ J, 0 ≤ f y) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ J) :
    f (∏ i, x i) ≤ ∏ i, f (x i) := by
  revert x hx
  induction n, hn using Nat.le_induction with
  | base =>
    intro x _
    simp
  | succ k _ ih =>
    intro x hx
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hu : (∏ i : Fin k, x i.castSucc) ∈ J :=
      hJ.prod_fin_mem fun i ↦ hx i.castSucc
    have hmul : f ((∏ i : Fin k, x i.castSucc) * x (Fin.last k)) ≤
        f (∏ i : Fin k, x i.castSucc) * f (x (Fin.last k)) :=
      hf _ hu _ (hx (Fin.last k))
    have hih : f (∏ i : Fin k, x i.castSucc) ≤ ∏ i : Fin k, f (x i.castSucc) :=
      ih (fun i ↦ x i.castSucc) (fun i ↦ hx i.castSucc)
    have hlast : 0 ≤ f (x (Fin.last k)) := hnonneg _ (hx (Fin.last k))
    exact hmul.trans (mul_le_mul_of_nonneg_right hih hlast)

/-- A function `f : ℝ → ℝ` is **left-Weierstrass** (`l`-Weierstrass) on `J : Set ℝ` if `f` is
positive on `J`, satisfies `f 1 = 1`, and satisfies `f x + f y - 1 ≤ f (x * y)` for all
`x, y ∈ J`. -/
@[expose] def IsLeftWeierstrass (f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  (∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧ ∀ x ∈ J, ∀ y ∈ J, f x + f y - 1 ≤ f (x * y)

/-- Definitional equality for `Papers.arxiv_2512_04650.IsLeftWeierstrass`. -/
theorem isLeftWeierstrass_def (f : ℝ → ℝ) (J : Set ℝ) :
    IsLeftWeierstrass f J =
      ((∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧ ∀ x ∈ J, ∀ y ∈ J, f x + f y - 1 ≤ f (x * y)) :=
  rfl

/-- Characterization of `Papers.arxiv_2512_04650.IsLeftWeierstrass`. -/
@[simp, grind =]
theorem isLeftWeierstrass_iff (f : ℝ → ℝ) (J : Set ℝ) :
    IsLeftWeierstrass f J ↔
      (∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧ ∀ x ∈ J, ∀ y ∈ J, f x + f y - 1 ≤ f (x * y) :=
  Iff.rfl

/-- Positivity on `J` for a left-Weierstrass function. -/
theorem IsLeftWeierstrass.pos {f : ℝ → ℝ} {J : Set ℝ} (hf : IsLeftWeierstrass f J)
    {x : ℝ} (hx : x ∈ J) : 0 < f x :=
  hf.1 x hx

/-- Normalization at `1` for a left-Weierstrass function. -/
theorem IsLeftWeierstrass.map_one {f : ℝ → ℝ} {J : Set ℝ} (hf : IsLeftWeierstrass f J) :
    f 1 = 1 :=
  hf.2.1

/-- Binary superadditivity-type inequality for a left-Weierstrass function. -/
theorem IsLeftWeierstrass.ineq {f : ℝ → ℝ} {J : Set ℝ} (hf : IsLeftWeierstrass f J)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) : f x + f y - 1 ≤ f (x * y) :=
  hf.2.2 x hx y hy

/-- The `n`-ary left-Weierstrass inequality on a Weierstrass interval `J`:
`∑ i, f (x i) - ((n : ℝ) - 1) ≤ f (∏ i, x i)` for every `n : ℕ` and tuple `x : Fin n → ℝ`
in `J`. -/
theorem IsLeftWeierstrass.sum_sub_le_map_prod {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsLeftWeierstrass f J) (hJ : IsWeierstrassInterval J)
    {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ J) :
    ∑ i, f (x i) - ((n : ℝ) - 1) ≤ f (∏ i, x i) := by
  induction n with
  | zero =>
    simp [hf.map_one]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hu : (∏ i : Fin k, x i.castSucc) ∈ J :=
      hJ.prod_fin_mem fun i ↦ hx i.castSucc
    have hih := ih (fun i ↦ x i.castSucc) (fun i ↦ hx i.castSucc)
    have hstep := hf.ineq hu (hx (Fin.last k))
    push_cast
    linarith

/-- Equivalence between `IsLeftWeierstrass` and the `n`-ary lower bound for all `n ≥ 2` on a
Weierstrass interval `J`. -/
theorem isLeftWeierstrass_iff_forall_prod {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    (f : ℝ → ℝ) :
    IsLeftWeierstrass f J ↔
      (∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧
        ∀ {n : ℕ}, 2 ≤ n → ∀ x : Fin n → ℝ, (∀ i, x i ∈ J) →
          ∑ i, f (x i) - ((n : ℝ) - 1) ≤ f (∏ i, x i) := by
  constructor
  · intro hf
    exact ⟨hf.1, hf.2.1, fun {n} _ x hx ↦ hf.sum_sub_le_map_prod hJ x hx⟩
  · rintro ⟨hpos, h1, hprod⟩
    refine ⟨hpos, h1, fun x hx y hy ↦ ?_⟩
    have hv : ∀ i : Fin 2, ![x, y] i ∈ J := Fin.forall_fin_two.mpr ⟨hx, hy⟩
    have h2 := hprod le_rfl ![x, y] hv
    rw [Fin.sum_univ_two, Fin.prod_univ_two] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h2
    linarith

/-- A function `f : ℝ → ℝ` is **right-Weierstrass** (`r`-Weierstrass) on `J : Set ℝ` if `f` is
positive on `J`, satisfies `f 1 = 1`, and satisfies `f (x * y) ≤ f x + f y - 1` for all
`x, y ∈ J`. -/
@[expose] def IsRightWeierstrass (f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  (∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧ ∀ x ∈ J, ∀ y ∈ J, f (x * y) ≤ f x + f y - 1

/-- Definitional equality for `Papers.arxiv_2512_04650.IsRightWeierstrass`. -/
theorem isRightWeierstrass_def (f : ℝ → ℝ) (J : Set ℝ) :
    IsRightWeierstrass f J =
      ((∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧ ∀ x ∈ J, ∀ y ∈ J, f (x * y) ≤ f x + f y - 1) :=
  rfl

/-- Characterization of `Papers.arxiv_2512_04650.IsRightWeierstrass`. -/
@[simp, grind =]
theorem isRightWeierstrass_iff (f : ℝ → ℝ) (J : Set ℝ) :
    IsRightWeierstrass f J ↔
      (∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧ ∀ x ∈ J, ∀ y ∈ J, f (x * y) ≤ f x + f y - 1 :=
  Iff.rfl

/-- Positivity on `J` for a right-Weierstrass function. -/
theorem IsRightWeierstrass.pos {f : ℝ → ℝ} {J : Set ℝ} (hf : IsRightWeierstrass f J)
    {x : ℝ} (hx : x ∈ J) : 0 < f x :=
  hf.1 x hx

/-- Normalization at `1` for a right-Weierstrass function. -/
theorem IsRightWeierstrass.map_one {f : ℝ → ℝ} {J : Set ℝ} (hf : IsRightWeierstrass f J) :
    f 1 = 1 :=
  hf.2.1

/-- Binary upper inequality for a right-Weierstrass function. -/
theorem IsRightWeierstrass.ineq {f : ℝ → ℝ} {J : Set ℝ} (hf : IsRightWeierstrass f J)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) : f (x * y) ≤ f x + f y - 1 :=
  hf.2.2 x hx y hy

/-- The `n`-ary right-Weierstrass inequality on a Weierstrass interval `J`:
`f (∏ i, x i) ≤ ∑ i, f (x i) - ((n : ℝ) - 1)` for every `n : ℕ` and tuple `x : Fin n → ℝ`
in `J`. -/
theorem IsRightWeierstrass.map_prod_le_sum_sub {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsRightWeierstrass f J) (hJ : IsWeierstrassInterval J)
    {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ J) :
    f (∏ i, x i) ≤ ∑ i, f (x i) - ((n : ℝ) - 1) := by
  induction n with
  | zero =>
    simp [hf.map_one]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hu : (∏ i : Fin k, x i.castSucc) ∈ J :=
      hJ.prod_fin_mem fun i ↦ hx i.castSucc
    have hih := ih (fun i ↦ x i.castSucc) (fun i ↦ hx i.castSucc)
    have hstep := hf.ineq hu (hx (Fin.last k))
    push_cast
    linarith

/-- Equivalence between `IsRightWeierstrass` and the `n`-ary upper bound for all `n ≥ 2` on a
Weierstrass interval `J`. -/
theorem isRightWeierstrass_iff_forall_prod {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    (f : ℝ → ℝ) :
    IsRightWeierstrass f J ↔
      (∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧
        ∀ {n : ℕ}, 2 ≤ n → ∀ x : Fin n → ℝ, (∀ i, x i ∈ J) →
          f (∏ i, x i) ≤ ∑ i, f (x i) - ((n : ℝ) - 1) := by
  constructor
  · intro hf
    exact ⟨hf.1, hf.2.1, fun {n} _ x hx ↦ hf.map_prod_le_sum_sub hJ x hx⟩
  · rintro ⟨hpos, h1, hprod⟩
    refine ⟨hpos, h1, fun x hx y hy ↦ ?_⟩
    have hv : ∀ i : Fin 2, ![x, y] i ∈ J := Fin.forall_fin_two.mpr ⟨hx, hy⟩
    have h2 := hprod le_rfl ![x, y] hv
    rw [Fin.sum_univ_two, Fin.prod_univ_two] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h2
    linarith

/-- Every right-Weierstrass self-map `f : J → J` on a Weierstrass interval `J` is
submultiplicative on `J`. -/
theorem IsRightWeierstrass.isSubmultiplicativeOn {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsRightWeierstrass f J) (hJ : IsWeierstrassInterval J)
    (hmaps : Set.MapsTo f J J) :
    IsSubmultiplicativeOn f J :=
  fun _ hx _ hy ↦
    (hf.ineq hx hy).trans (add_sub_one_le_mul_of_isWeierstrassInterval hJ (hmaps hx) (hmaps hy))

/-- A function `f : ℝ → ℝ` is a **Weierstrass function** on `J : Set ℝ` if `f` is positive on
`J`, satisfies `f 1 = 1`, and satisfies `f x + f y - 1 ≤ f (x * y) ≤ f x * f y` for all
`x, y ∈ J`. -/
@[expose] def IsWeierstrassFun (f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  (∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧
    ∀ x ∈ J, ∀ y ∈ J, f x + f y - 1 ≤ f (x * y) ∧ f (x * y) ≤ f x * f y

/-- Definitional equality for `Papers.arxiv_2512_04650.IsWeierstrassFun`. -/
theorem isWeierstrassFun_def (f : ℝ → ℝ) (J : Set ℝ) :
    IsWeierstrassFun f J =
      ((∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧
        ∀ x ∈ J, ∀ y ∈ J, f x + f y - 1 ≤ f (x * y) ∧ f (x * y) ≤ f x * f y) :=
  rfl

/-- Characterization of `Papers.arxiv_2512_04650.IsWeierstrassFun`. -/
@[simp, grind =]
theorem isWeierstrassFun_iff (f : ℝ → ℝ) (J : Set ℝ) :
    IsWeierstrassFun f J ↔
      (∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧
        ∀ x ∈ J, ∀ y ∈ J, f x + f y - 1 ≤ f (x * y) ∧ f (x * y) ≤ f x * f y :=
  Iff.rfl

/-- A function is a Weierstrass function on `J` if and only if it is both left-Weierstrass
and submultiplicative on `J`. -/
theorem isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn
    (f : ℝ → ℝ) (J : Set ℝ) :
    IsWeierstrassFun f J ↔ IsLeftWeierstrass f J ∧ IsSubmultiplicativeOn f J := by
  constructor
  · rintro ⟨hpos, h1, hineq⟩
    exact ⟨⟨hpos, h1, fun x hx y hy ↦ (hineq x hx y hy).1⟩,
      fun x hx y hy ↦ (hineq x hx y hy).2⟩
  · rintro ⟨⟨hpos, h1, hl⟩, hr⟩
    exact ⟨hpos, h1, fun x hx y hy ↦ ⟨hl x hx y hy, hr x hx y hy⟩⟩

/-- Positivity on `J` for a Weierstrass function. -/
theorem IsWeierstrassFun.pos {f : ℝ → ℝ} {J : Set ℝ} (hf : IsWeierstrassFun f J)
    {x : ℝ} (hx : x ∈ J) : 0 < f x :=
  hf.1 x hx

/-- Normalization at `1` for a Weierstrass function. -/
theorem IsWeierstrassFun.map_one {f : ℝ → ℝ} {J : Set ℝ} (hf : IsWeierstrassFun f J) :
    f 1 = 1 :=
  hf.2.1

/-- Every Weierstrass function is left-Weierstrass. -/
theorem IsWeierstrassFun.isLeftWeierstrass {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsWeierstrassFun f J) : IsLeftWeierstrass f J :=
  (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn f J).mp hf |>.1

/-- Every Weierstrass function is submultiplicative on `J`. -/
theorem IsWeierstrassFun.isSubmultiplicativeOn {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsWeierstrassFun f J) : IsSubmultiplicativeOn f J :=
  (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn f J).mp hf |>.2

/-- Lower binary bound `f x + f y - 1 ≤ f (x * y)` for a Weierstrass function. -/
theorem IsWeierstrassFun.add_sub_one_le {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsWeierstrassFun f J) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    f x + f y - 1 ≤ f (x * y) :=
  (hf.2.2 x hx y hy).1

/-- Upper binary bound `f (x * y) ≤ f x * f y` for a Weierstrass function. -/
theorem IsWeierstrassFun.le_mul {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsWeierstrassFun f J) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    f (x * y) ≤ f x * f y :=
  (hf.2.2 x hx y hy).2

/-- The `n`-ary lower Weierstrass inequality `∑ i, f (x i) - ((n : ℝ) - 1) ≤ f (∏ i, x i)`
for a Weierstrass function on a Weierstrass interval `J`. -/
theorem IsWeierstrassFun.sum_sub_le_map_prod {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsWeierstrassFun f J) (hJ : IsWeierstrassInterval J)
    {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ J) :
    ∑ i, f (x i) - ((n : ℝ) - 1) ≤ f (∏ i, x i) :=
  hf.isLeftWeierstrass.sum_sub_le_map_prod hJ x hx

/-- The `n`-ary upper Weierstrass inequality `f (∏ i, x i) ≤ ∏ i, f (x i)` for a
Weierstrass function on a Weierstrass interval `J`. -/
theorem IsWeierstrassFun.map_prod_le_prod {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsWeierstrassFun f J) (hJ : IsWeierstrassInterval J)
    {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ J) :
    f (∏ i, x i) ≤ ∏ i, f (x i) := by
  cases n with
  | zero => simp [hf.map_one]
  | succ k =>
    exact hf.isSubmultiplicativeOn.prod_le hJ (fun y hy ↦ (hf.pos hy).le)
      (Nat.succ_pos k) x hx

/-- Equivalence between `IsWeierstrassFun` and the double `n`-ary inequality for all `n ≥ 2`
on a Weierstrass interval `J`. -/
theorem isWeierstrassFun_iff_forall_prod {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    (f : ℝ → ℝ) :
    IsWeierstrassFun f J ↔
      (∀ x ∈ J, 0 < f x) ∧ f 1 = 1 ∧
        ∀ {n : ℕ}, 2 ≤ n → ∀ x : Fin n → ℝ, (∀ i, x i ∈ J) →
          ∑ i, f (x i) - ((n : ℝ) - 1) ≤ f (∏ i, x i) ∧
            f (∏ i, x i) ≤ ∏ i, f (x i) := by
  constructor
  · intro hf
    exact ⟨hf.1, hf.2.1, fun {n} _ x hx ↦
      ⟨hf.sum_sub_le_map_prod hJ x hx, hf.map_prod_le_prod hJ x hx⟩⟩
  · rintro ⟨hpos, h1, hprod⟩
    refine ⟨hpos, h1, fun x hx y hy ↦ ?_⟩
    have hv : ∀ i : Fin 2, ![x, y] i ∈ J := Fin.forall_fin_two.mpr ⟨hx, hy⟩
    have h2 := hprod le_rfl ![x, y] hv
    rw [Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h2
    exact ⟨by linarith [h2.1], h2.2⟩

/-- For any Weierstrass function `f` on `J` and `x, y ∈ J`, `(f x - 1) * (f y - 1) ≥ 0`. -/
theorem IsWeierstrassFun.mul_sub_one_nonneg {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsWeierstrassFun f J) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    0 ≤ (f x - 1) * (f y - 1) := by
  have hl := hf.add_sub_one_le hx hy
  have hr := hf.le_mul hx hy
  linarith

/-- The image `f '' J` of any Weierstrass function `f` on `J` lies wholly inside `(0, 1]` or
wholly inside `[1, ∞)`. -/
theorem IsWeierstrassFun.range_subset_Ioc_or_Ici {f : ℝ → ℝ} {J : Set ℝ}
    (hf : IsWeierstrassFun f J) :
    f '' J ⊆ Set.Ioc (0 : ℝ) 1 ∨ f '' J ⊆ Set.Ici (1 : ℝ) := by
  by_cases h : ∀ x ∈ J, f x ≤ 1
  · left
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hf.pos hx, h x hx⟩
  · right
    push Not at h
    obtain ⟨x₀, hx₀, hx₀_gt⟩ := h
    rintro _ ⟨y, hy, rfl⟩
    have hmul : 0 ≤ (f x₀ - 1) * (f y - 1) := hf.mul_sub_one_nonneg hx₀ hy
    have hpos : 0 < f x₀ - 1 := sub_pos.mpr hx₀_gt
    have hnonneg : 0 ≤ f y - 1 := nonneg_of_mul_nonneg_right hmul hpos
    exact sub_nonneg.mp hnonneg

/-- The identity function `id : ℝ → ℝ` is a Weierstrass function on any Weierstrass interval
`J`. -/
theorem isWeierstrassFun_id {J : Set ℝ} (hJ : IsWeierstrassInterval J) :
    IsWeierstrassFun id J :=
  ⟨fun _ hx ↦ hJ.pos_of_mem hx, rfl,
    fun _ hx _ hy ↦ ⟨add_sub_one_le_mul_of_isWeierstrassInterval hJ hx hy, le_rfl⟩⟩

end Predicates

section InversionTheorem

/-- Binary generalized Weierstrass inequality for a Weierstrass function `f` on `J` and a
right-inverse self-map `Ψ` on `J`:
`x + y - 1 ≤ f (Ψ x * Ψ y) ≤ x * y` for all `x, y ∈ J`. -/
theorem weierstrass_inv_ineq {J : Set ℝ} {f Ψ : ℝ → ℝ}
    (hf : IsWeierstrassFun f J) (hΨ : Set.MapsTo Ψ J J)
    (hinv : Set.RightInvOn Ψ f J) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    x + y - 1 ≤ f (Ψ x * Ψ y) ∧ f (Ψ x * Ψ y) ≤ x * y := by
  have hl := hf.add_sub_one_le (hΨ hx) (hΨ hy)
  have hr := hf.le_mul (hΨ hx) (hΨ hy)
  rw [hinv hx, hinv hy] at hl hr
  exact ⟨hl, hr⟩

/-- `n`-ary generalized Weierstrass inequality (`2 ≤ n`) for a Weierstrass function `f` on a
Weierstrass interval `J` and a right-inverse self-map `Ψ` on `J`. -/
theorem weierstrass_inv_prod_ineq {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f Ψ : ℝ → ℝ} (hf : IsWeierstrassFun f J) (hΨ : Set.MapsTo Ψ J J)
    (hinv : Set.RightInvOn Ψ f J) {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ J) :
    ∑ i, x i - ((n : ℝ) - 1) ≤ f (∏ i, Ψ (x i)) ∧ f (∏ i, Ψ (x i)) ≤ ∏ i, x i := by
  revert x hx
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx
    rw [Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    have h2 := weierstrass_inv_ineq hf hΨ hinv (hx 0) (hx 1)
    push_cast
    exact ⟨by linarith [h2.1], h2.2⟩
  | succ k _ ih =>
    intro x hx
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hih := ih (fun i ↦ x i.castSucc) (fun i ↦ hx i.castSucc)
    have hu : (∏ i : Fin k, Ψ (x i.castSucc)) ∈ J :=
      hJ.prod_fin_mem fun i ↦ hΨ (hx i.castSucc)
    have hv : Ψ (x (Fin.last k)) ∈ J := hΨ (hx (Fin.last k))
    have hl := hf.add_sub_one_le hu hv
    have hr := hf.le_mul hu hv
    rw [hinv (hx (Fin.last k))] at hl hr
    have hlast_nonneg : 0 ≤ x (Fin.last k) := (hJ.pos_of_mem (hx (Fin.last k))).le
    refine ⟨?_, hr.trans (mul_le_mul_of_nonneg_right hih.2 hlast_nonneg)⟩
    push_cast
    linarith [hih.1]

/-- Binary generalized Weierstrass inequality for an equivalence `e : J ≃ J` agreeing with a
Weierstrass function `f` on `J`. -/
theorem weierstrass_equiv_ineq {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} (hf : IsWeierstrassFun f J) (e : J ≃ J)
    (he : ∀ x : J, (e x : ℝ) = f x) (x y : J) :
    (x : ℝ) + (y : ℝ) - 1 ≤
        (e ⟨(e.symm x : ℝ) * (e.symm y : ℝ),
          hJ.mul_mem (e.symm x).2 (e.symm y).2⟩ : ℝ) ∧
      (e ⟨(e.symm x : ℝ) * (e.symm y : ℝ),
        hJ.mul_mem (e.symm x).2 (e.symm y).2⟩ : ℝ) ≤ (x : ℝ) * (y : ℝ) := by
  rw [he]
  have hl := hf.add_sub_one_le (e.symm x).2 (e.symm y).2
  have hr := hf.le_mul (e.symm x).2 (e.symm y).2
  rw [← he (e.symm x), ← he (e.symm y), e.apply_symm_apply, e.apply_symm_apply] at hl hr
  exact ⟨hl, hr⟩

/-- `n`-ary generalized Weierstrass inequality (`2 ≤ n`) for an equivalence `e : J ≃ J` agreeing
with a Weierstrass function `f` on `J`. -/
theorem weierstrass_equiv_prod_ineq {J : Set ℝ} (hJ : IsWeierstrassInterval J)
    {f : ℝ → ℝ} (hf : IsWeierstrassFun f J) (e : J ≃ J)
    (he : ∀ x : J, (e x : ℝ) = f x) {n : ℕ} (hn : 2 ≤ n) (x : Fin n → J) :
    ∑ i, (x i : ℝ) - ((n : ℝ) - 1) ≤
        (e ⟨∏ i, (e.symm (x i) : ℝ),
          hJ.prod_fin_mem fun i ↦ (e.symm (x i)).2⟩ : ℝ) ∧
      (e ⟨∏ i, (e.symm (x i) : ℝ),
        hJ.prod_fin_mem fun i ↦ (e.symm (x i)).2⟩ : ℝ) ≤ ∏ i, (x i : ℝ) := by
  classical
  let Ψ : ℝ → ℝ := fun t ↦ if ht : t ∈ J then (e.symm ⟨t, ht⟩ : ℝ) else 0
  have hΨ : Set.MapsTo Ψ J J := by
    intro t ht
    dsimp only [Ψ]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact (e.symm ⟨t, ht⟩).2
  have hinv : Set.RightInvOn Ψ f J := by
    intro t ht
    dsimp only [Ψ]
    rw [dite_eq_left_of_eq_true (eq_true ht), ← he (e.symm ⟨t, ht⟩), e.apply_symm_apply]
  have hprod : (∏ i, (e.symm (x i) : ℝ)) = ∏ i, Ψ (x i : ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Ψ, (x i).2]
  simp only [he, hprod]
  exact weierstrass_inv_prod_ineq hJ hf hΨ hinv hn (fun i ↦ (x i : ℝ)) (fun i ↦ (x i).2)

end InversionTheorem

end Papers.arxiv_2512_04650
