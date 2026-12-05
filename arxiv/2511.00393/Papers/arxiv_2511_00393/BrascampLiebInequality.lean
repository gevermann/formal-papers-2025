module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi, Chengjie Yu, "Sharp
   Gagliardo-Nirenberg inequality and logarithmic Sobolev inequality on integer lattices",
   arXiv:2511.00393, https://arxiv.org/abs/2511.00393v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntCuboid

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Discrete Brascamp–Lieb Inequality on Integer Lattices

This module formalizes the discrete Brascamp–Lieb inequality on the integer lattice $\mathbb{Z}^n$
(`Fin n → ℤ`) for $n \ge 2$, together with the $n = 2$ base-case rigidity characterization and
slice-decomposition lemmas used in the inductive rigidity proof, from Yongjie Shi and Chengjie Yu,
*"Sharp Gagliardo-Nirenberg inequality and logarithmic Sobolev inequality on integer lattices"*
(`arXiv:2511.00393v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_00393.lpNorm_le_prod_coordMax_rpow`: discrete Brascamp–Lieb inequality
  $\|f\|_{n/(n-1)} \le (\prod_{i=1}^n \|f_i\|_1)^{1/n}$ for nonnegative finitely supported
  functions on $\mathbb{Z}^n$ ($n \ge 2$).
- `Papers.arxiv_2511_00393.lpNorm_le_prod_coordMax_rpow_two`: base case $n = 2$ of the discrete
  Brascamp–Lieb inequality.
- `Papers.arxiv_2511_00393.eq_smul_indicator_of_lpNorm_eq_two`: rigidity characterization for
  $n = 2$ showing equality forces $f = c \cdot \mathbf{1}_A$ with $c > 0$ and
  $A = \pi_1(A) \times \pi_2(A)$.
- `Papers.arxiv_2511_00393.coordInsert_last_eq_snoc`,
  `Papers.arxiv_2511_00393.support_snoc_slice_finite`,
  `Papers.arxiv_2511_00393.lpNorm_one_coordMax_last_eq_sum`,
  `Papers.arxiv_2511_00393.sum_snoc_slice_le_lpNorm_last`,
  `Papers.arxiv_2511_00393.sum_rpow_finSucc_eq`,
  `Papers.arxiv_2511_00393.slice_rpow_bound`,
  `Papers.arxiv_2511_00393.succ_sum_rpow_chain`: slice-decomposition identities and Hölder
  estimates for the inductive step $n \to n + 1$.
- `Papers.arxiv_2511_00393.prod_rpow_eq`,
  `Papers.arxiv_2511_00393.eq_of_le_of_mul_eq_of_pos`,
  `Papers.arxiv_2511_00393.empty_eq_pi_proj`,
  `Papers.arxiv_2511_00393.rpow_eq_iff_of_nonneg`: algebraic real-power and empty-projection
  helpers.

## Source correspondence

- `Sharp-Gagliardo-Nirenberg-2025-10-30.tex` (`arXiv:2511.00393v1`), Section 1
  (`\label{thm-BL}`, lines 180–188) and Section 3 (proof of `\label{thm-BL}`, lines 240–303):
  - Discrete Brascamp–Lieb inequality (`\label{thm-BL}`, lines 180–186 and
    267–303): `Papers.arxiv_2511_00393.lpNorm_le_prod_coordMax_rpow`.
  - Base case $n = 2$ inequality and rigidity (lines 241–266):
    `Papers.arxiv_2511_00393.lpNorm_le_prod_coordMax_rpow_two`,
    `Papers.arxiv_2511_00393.eq_smul_indicator_of_lpNorm_eq_two`.
  - Coordinate-slice Hölder decomposition for $n \to n + 1$ (lines 267–303):
    `Papers.arxiv_2511_00393.coordInsert_last_eq_snoc`,
    `Papers.arxiv_2511_00393.support_snoc_slice_finite`,
    `Papers.arxiv_2511_00393.lpNorm_one_coordMax_last_eq_sum`,
    `Papers.arxiv_2511_00393.sum_snoc_slice_le_lpNorm_last`,
    `Papers.arxiv_2511_00393.sum_rpow_finSucc_eq`,
    `Papers.arxiv_2511_00393.slice_rpow_bound`,
    `Papers.arxiv_2511_00393.succ_sum_rpow_chain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00393

open scoped ENNReal
open Combinatorics.Grid

/-! ### Finite-sum Hölder and algebraic helpers -/

section HolderHelpers

/-- Distribute a real power over a finite product of nonnegative real numbers. -/
lemma prod_rpow_eq {ι : Type*} (s : Finset ι) {g : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) (r : ℝ) :
    (∏ i ∈ s, g i) ^ r = ∏ i ∈ s, g i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hg a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private lemma sum_rpow_mul_rpow_le {α : Type*} (U : Finset α) {a b : α → ℝ}
    (ha : ∀ x ∈ U, 0 ≤ a x) (hb : ∀ x ∈ U, 0 ≤ b x) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hsum : θ₁ + θ₂ = 1) :
    ∑ x ∈ U, a x ^ θ₁ * b x ^ θ₂ ≤ (∑ x ∈ U, a x) ^ θ₁ * (∑ x ∈ U, b x) ^ θ₂ := by
  let A : ℝ := ∑ x ∈ U, a x
  let B : ℝ := ∑ x ∈ U, b x
  have hA0 : 0 ≤ A := Finset.sum_nonneg ha
  have hB0 : 0 ≤ B := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hA0 with hAz | hApos
  · have hall : ∀ x ∈ U, a x = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hAz.symm
    have hzero : ∑ x ∈ U, a x ^ θ₁ * b x ^ θ₂ = 0 := Finset.sum_eq_zero fun x hx ↦ by
      rw [hall x hx, Real.zero_rpow hθ₁.ne', zero_mul]
    rw [hzero]; positivity
  · rcases eq_or_lt_of_le hB0 with hBz | hBpos
    · have hall : ∀ x ∈ U, b x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hBz.symm
      have hzero : ∑ x ∈ U, a x ^ θ₁ * b x ^ θ₂ = 0 := Finset.sum_eq_zero fun x hx ↦ by
        rw [hall x hx, Real.zero_rpow hθ₂.ne', mul_zero]
      rw [hzero]; positivity
    · have hABpos : 0 < A ^ θ₁ * B ^ θ₂ :=
        mul_pos (Real.rpow_pos_of_pos hApos θ₁) (Real.rpow_pos_of_pos hBpos θ₂)
      refine (div_le_one hABpos).mp ?_
      calc
        (∑ x ∈ U, a x ^ θ₁ * b x ^ θ₂) / (A ^ θ₁ * B ^ θ₂)
          = ∑ x ∈ U, (a x / A) ^ θ₁ * (b x / B) ^ θ₂ := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [Real.div_rpow (ha x hx) hApos.le, Real.div_rpow (hb x hx) hBpos.le,
                mul_div_mul_comm]
        _ ≤ ∑ x ∈ U, (θ₁ * (a x / A) + θ₂ * (b x / B)) := Finset.sum_le_sum fun x hx ↦
              Real.geom_mean_le_arith_mean2_weighted hθ₁.le hθ₂.le
                (div_nonneg (ha x hx) hApos.le) (div_nonneg (hb x hx) hBpos.le) hsum
        _ = θ₁ * ((∑ x ∈ U, a x) / A) + θ₂ * ((∑ x ∈ U, b x) / B) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.sum_div, ← Finset.sum_div]
        _ = 1 := by rw [div_self hApos.ne', div_self hBpos.ne', mul_one, mul_one, hsum]

private lemma sum_prod_rpow_le {n : ℕ} (hn : 1 ≤ n) {α : Type*} (S : Finset α)
    {h : Fin n → α → ℝ} (hh : ∀ i, ∀ t ∈ S, 0 ≤ h i t) :
    ∑ t ∈ S, ∏ i : Fin n, h i t ^ (1 / (n : ℝ)) ≤
      ∏ i : Fin n, (∑ t ∈ S, h i t) ^ (1 / (n : ℝ)) := by
  let H : Fin n → ℝ := fun i ↦ ∑ t ∈ S, h i t
  have hH0 : ∀ i, 0 ≤ H i := fun i ↦ Finset.sum_nonneg (hh i)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv_ne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero hn0
  by_cases hex : ∃ i : Fin n, H i = 0
  · rcases hex with ⟨i₀, hi₀⟩
    have hall : ∀ t ∈ S, h i₀ t = 0 := (Finset.sum_eq_zero_iff_of_nonneg (hh i₀)).mp hi₀
    have hzero : ∑ t ∈ S, ∏ i : Fin n, h i t ^ (1 / (n : ℝ)) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
        rw [hall t ht, Real.zero_rpow hinv_ne]
    rw [hzero]
    exact Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hH0 i) _
  · push Not at hex
    have hHpos : ∀ i : Fin n, 0 < H i := fun i ↦ lt_of_le_of_ne (hH0 i) (hex i).symm
    have hPpos : 0 < ∏ i : Fin n, H i ^ (1 / (n : ℝ)) :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hHpos i) _
    refine (div_le_one hPpos).mp ?_
    have hw_nonneg : ∀ _i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ 1 / (n : ℝ) :=
      fun _ _ ↦ by positivity
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / (n : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hn0]
    calc
      (∑ t ∈ S, ∏ i : Fin n, h i t ^ (1 / (n : ℝ))) / ∏ i : Fin n, H i ^ (1 / (n : ℝ))
        = ∑ t ∈ S, ∏ i : Fin n, (h i t / H i) ^ (1 / (n : ℝ)) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [← Finset.prod_div_distrib]
            exact Finset.prod_congr rfl fun i _ ↦
              (Real.div_rpow (hh i t ht) (hHpos i).le _).symm
      _ ≤ ∑ t ∈ S, ∑ i : Fin n, (1 / (n : ℝ)) * (h i t / H i) := Finset.sum_le_sum fun t ht ↦
            Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / (n : ℝ))
              (fun i ↦ h i t / H i) hw_nonneg hw_sum
              (fun i _ ↦ div_nonneg (hh i t ht) (hHpos i).le)
      _ = ∑ i : Fin n, (1 / (n : ℝ)) * ((∑ t ∈ S, h i t) / H i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum, ← Finset.sum_div]
      _ = 1 := by
            have h1 : ∀ i : Fin n, (∑ t ∈ S, h i t) / H i = 1 := fun i ↦ div_self (hHpos i).ne'
            simp_rw [h1, mul_one]
            exact hw_sum

/-- If $0 \le a_1 \le b_1$, $0 \le a_2 \le b_2$, $a_1 a_2 = b_1 b_2$, and $a_1 a_2 > 0$, then
$a_1 = b_1$ and $a_2 = b_2$. -/
lemma eq_of_le_of_mul_eq_of_pos {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hle₁ : a₁ ≤ b₁) (hle₂ : a₂ ≤ b₂) (hmul : a₁ * a₂ = b₁ * b₂) (hpos : 0 < a₁ * a₂) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  have ha₁_pos : 0 < a₁ := by
    rcases eq_or_lt_of_le ha₁ with rfl | h; · simp at hpos
    exact h
  have ha₂_pos : 0 < a₂ := by
    rcases eq_or_lt_of_le ha₂ with rfl | h; · simp at hpos
    exact h
  refine ⟨le_antisymm hle₁ (le_of_not_gt fun hlt ↦ ?_),
    le_antisymm hle₂ (le_of_not_gt fun hlt ↦ ?_)⟩
  · have h1 : a₁ * a₂ < b₁ * a₂ := mul_lt_mul_of_pos_right hlt ha₂_pos
    have h2 : b₁ * a₂ ≤ b₁ * b₂ := mul_le_mul_of_nonneg_left hle₂ (ha₁.trans hle₁)
    linarith
  · have h1 : a₁ * a₂ < a₁ * b₂ := mul_lt_mul_of_pos_left hlt ha₁_pos
    have h2 : a₁ * b₂ ≤ b₁ * b₂ := mul_le_mul_of_nonneg_right hle₁ (ha₂.trans hle₂)
    linarith

/-- For $n \ge 1$, the empty subset of $\mathbb{Z}^n$ equals the Cartesian product of its
coordinate projections. -/
lemma empty_eq_pi_proj {n : ℕ} (hn : 1 ≤ n) :
    (∅ : Set (Fin n → ℤ)) = Set.pi Set.univ fun i : Fin n ↦ (· i) '' (∅ : Set (Fin n → ℤ)) := by
  ext z
  simp only [Set.mem_empty_iff_false, Set.image_empty, Set.mem_pi, Set.mem_univ, forall_const,
    false_iff, not_forall]
  exact ⟨⟨0, by omega⟩, id⟩

/-- For nonnegative real numbers $x, y$ and a nonzero exponent $p \ne 0$, $x^p = y^p$ holds if and
only if $x = y$. -/
lemma rpow_eq_iff_of_nonneg {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : p ≠ 0) :
    x ^ p = y ^ p ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h1 : (x ^ p) ^ (1 / p) = (y ^ p) ^ (1 / p) := by rw [h]
  rwa [← Real.rpow_mul hx, ← Real.rpow_mul hy, mul_one_div_cancel hp, Real.rpow_one,
    Real.rpow_one] at h1

end HolderHelpers

/-! ### Base case $n = 2$ -/

section BaseTwo

private def finTwoPair (t₁ t₂ : ℤ) : Fin 2 → ℤ :=
  fun k ↦ if k = 0 then t₁ else t₂

private def finTwoDropZeroEquiv : ℤ ≃ ({j : Fin 2 // j ≠ 0} → ℤ) where
  toFun t _ := t
  invFun w := w ⟨1, by decide⟩
  left_inv _ := rfl
  right_inv w := by ext ⟨j, hj⟩; fin_cases j <;> [exact False.elim (hj rfl); rfl]

private def finTwoDropOneEquiv : ℤ ≃ ({j : Fin 2 // j ≠ 1} → ℤ) where
  toFun t _ := t
  invFun w := w ⟨0, by decide⟩
  left_inv _ := rfl
  right_inv w := by ext ⟨j, hj⟩; fin_cases j <;> [rfl; exact False.elim (hj rfl)]

private lemma coordDrop_zero_finTwoPair (t₁ t₂ : ℤ) :
    coordDrop 0 (finTwoPair t₁ t₂) = finTwoDropZeroEquiv t₂ := by
  ext ⟨j, hj⟩; fin_cases j <;> [exact False.elim (hj rfl); rfl]

private lemma coordDrop_one_finTwoPair (t₁ t₂ : ℤ) :
    coordDrop 1 (finTwoPair t₁ t₂) = finTwoDropOneEquiv t₁ := by
  ext ⟨j, hj⟩; fin_cases j <;> [rfl; exact False.elim (hj rfl)]

private lemma finTwoPair_self (z : Fin 2 → ℤ) : finTwoPair (z 0) (z 1) = z := by
  ext j; fin_cases j <;> rfl

private lemma le_coordMax_zero_finTwo {f : (Fin 2 → ℤ) → ℝ} (hf : f.support.Finite)
    (t₁ t₂ : ℤ) :
    f (finTwoPair t₁ t₂) ≤ coordMax 0 f (finTwoDropZeroEquiv t₂) := by
  simpa only [coordDrop_zero_finTwoPair] using le_coordMax_coordDrop 0 hf (finTwoPair t₁ t₂)

private lemma le_coordMax_one_finTwo {f : (Fin 2 → ℤ) → ℝ} (hf : f.support.Finite)
    (t₁ t₂ : ℤ) :
    f (finTwoPair t₁ t₂) ≤ coordMax 1 f (finTwoDropOneEquiv t₁) := by
  simpa only [coordDrop_one_finTwoPair] using le_coordMax_coordDrop 1 hf (finTwoPair t₁ t₂)

private lemma sum_sq_finTwo_eq {f : (Fin 2 → ℤ) → ℝ} {S : Finset ℤ}
    (hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin 2 ↦ S)) (hf0 : 0 ≤ f) :
    MeasureTheory.lpNorm f (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)))
      MeasureTheory.Measure.count ^ (2 : ℝ) =
      ∑ p ∈ S ×ˢ S, f (finTwoPair p.1 p.2) ^ 2 := by
  have hp2 : ((2 : ℝ) / ((2 : ℝ) - 1)) = 2 := by norm_num
  rw [hp2, lpNorm_count_rpow_eq_sum two_pos hfS]
  let e : (ℤ × ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun p ↦ finTwoPair p.1 p.2
      invFun := fun z ↦ (z 0, z 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := finTwoPair_self }
  have hmap : (S ×ˢ S).map e.toEmbedding = Fintype.piFinset (fun _ : Fin 2 ↦ S) := by
    ext z
    simp only [Finset.mem_map, Finset.mem_product, Equiv.coe_toEmbedding, Fintype.mem_piFinset]
    exact ⟨by rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ k; fin_cases k <;> assumption,
      fun hz ↦ ⟨(z 0, z 1), ⟨hz 0, hz 1⟩, finTwoPair_self z⟩⟩
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [abs_of_nonneg (hf0 _), Real.rpow_two]; rfl

private lemma lpNorm_one_coordMax_zero_finTwo {f : (Fin 2 → ℤ) → ℝ} (hf : f.support.Finite)
    {S : Finset ℤ} (hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin 2 ↦ S)) :
    MeasureTheory.lpNorm (coordMax 0 f) 1 MeasureTheory.Measure.count =
      ∑ t₂ ∈ S, coordMax 0 f (finTwoDropZeroEquiv t₂) := by
  let V : Finset ({j : Fin 2 // j ≠ 0} → ℤ) := S.map finTwoDropZeroEquiv.toEmbedding
  have hsupp : (coordMax 0 f).support ⊆ ↑V := fun w hw ↦ by
    obtain ⟨t₁, ht₁⟩ := exists_coordInsert_eq_coordMax 0 hf w
    have hmem : coordInsert 0 w t₁ ∈ f.support :=
      Function.mem_support.mpr (ht₁.symm ▸ Function.mem_support.mp hw)
    have hSw := Fintype.mem_piFinset.mp (hfS hmem) 1
    rw [coordInsert_apply_ne 0 w t₁ (by decide)] at hSw
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨w ⟨1, by decide⟩, hSw,
      finTwoDropZeroEquiv.apply_symm_apply w⟩)
  rw [← ENNReal.ofReal_one, lpNorm_count_eq_sum_rpow_of_support_subset zero_lt_one hsupp]
  simp only [div_one, Real.rpow_one]; rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun t₂ _ ↦ abs_of_nonneg (coordMax_nonneg 0 hf _)

private lemma lpNorm_one_coordMax_one_finTwo {f : (Fin 2 → ℤ) → ℝ} (hf : f.support.Finite)
    {S : Finset ℤ} (hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin 2 ↦ S)) :
    MeasureTheory.lpNorm (coordMax 1 f) 1 MeasureTheory.Measure.count =
      ∑ t₁ ∈ S, coordMax 1 f (finTwoDropOneEquiv t₁) := by
  let V : Finset ({j : Fin 2 // j ≠ 1} → ℤ) := S.map finTwoDropOneEquiv.toEmbedding
  have hsupp : (coordMax 1 f).support ⊆ ↑V := fun w hw ↦ by
    obtain ⟨t₂, ht₂⟩ := exists_coordInsert_eq_coordMax 1 hf w
    have hmem : coordInsert 1 w t₂ ∈ f.support :=
      Function.mem_support.mpr (ht₂.symm ▸ Function.mem_support.mp hw)
    have hSw := Fintype.mem_piFinset.mp (hfS hmem) 0
    rw [coordInsert_apply_ne 1 w t₂ (by decide)] at hSw
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨w ⟨0, by decide⟩, hSw,
      finTwoDropOneEquiv.apply_symm_apply w⟩)
  rw [← ENNReal.ofReal_one, lpNorm_count_eq_sum_rpow_of_support_subset zero_lt_one hsupp]
  simp only [div_one, Real.rpow_one]; rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun t₁ _ ↦ abs_of_nonneg (coordMax_nonneg 1 hf _)

/-- Base case $n = 2$ of the discrete Brascamp–Lieb inequality on $\mathbb{Z}^2$: for any
nonnegative finitely supported function $f : \mathbb{Z}^2 \to \mathbb{R}$,
$\|f\|_2 \le (\|f_0\|_1 \|f_1\|_1)^{1/2}$. -/
theorem lpNorm_le_prod_coordMax_rpow_two {f : (Fin 2 → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : 0 ≤ f) :
    MeasureTheory.lpNorm f (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)))
      MeasureTheory.Measure.count ≤
      (∏ i : Fin 2,
        MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) ^
        (1 / (2 : ℝ)) := by
  classical
  let S : Finset ℤ := Finset.univ.biUnion fun i : Fin 2 ↦ hf.toFinset.image (· i)
  have hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin 2 ↦ S) := fun z hz ↦ by
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun i ↦ Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hz)⟩
  have hsq : MeasureTheory.lpNorm f (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)))
      MeasureTheory.Measure.count ^ (2 : ℝ) ≤
      ∏ i : Fin 2, MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count := by
    rw [sum_sq_finTwo_eq hfS hf0, Fin.prod_univ_two, lpNorm_one_coordMax_zero_finTwo hf hfS,
      lpNorm_one_coordMax_one_finTwo hf hfS, mul_comm, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [sq]
    exact mul_le_mul (le_coordMax_one_finTwo hf p.1 p.2) (le_coordMax_zero_finTwo hf p.1 p.2)
      (hf0 _) (coordMax_nonneg 1 hf _)
  calc
    MeasureTheory.lpNorm f (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)))
        MeasureTheory.Measure.count
      = (MeasureTheory.lpNorm f (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)))
          MeasureTheory.Measure.count ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_mul MeasureTheory.lpNorm_nonneg]; norm_num
    _ ≤ (∏ i : Fin 2,
          MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) ^
          (1 / (2 : ℝ)) := Real.rpow_le_rpow (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
            hsq (by positivity)

/-- Base case $n = 2$ rigidity for the discrete Brascamp–Lieb inequality: equality forces
$f = c \cdot \mathbf{1}_A$ with $c > 0$ and $A = \pi_0(A) \times \pi_1(A)$. -/
theorem eq_smul_indicator_of_lpNorm_eq_two {f : (Fin 2 → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : 0 ≤ f)
    (heq : MeasureTheory.lpNorm f (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)))
      MeasureTheory.Measure.count =
      (∏ i : Fin 2,
        MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) ^
        (1 / (2 : ℝ))) :
    ∃ (c : ℝ) (A : Set (Fin 2 → ℤ)),
      0 < c ∧ A = (Set.pi Set.univ fun i : Fin 2 ↦ (· i) '' A) ∧ f = c • A.indicator 1 := by
  classical
  by_cases hfzero : f = 0
  · refine ⟨1, ∅, zero_lt_one, empty_eq_pi_proj (by omega), ?_⟩
    rw [hfzero]; ext; simp
  let S : Finset ℤ := Finset.univ.biUnion fun i : Fin 2 ↦ hf.toFinset.image (· i)
  have hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin 2 ↦ S) := fun z hz ↦ by
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun i ↦ Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hz)⟩
  have hprod_nn : 0 ≤ ∏ i : Fin 2,
      MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count :=
    Finset.prod_nonneg fun _ _ ↦ MeasureTheory.lpNorm_nonneg
  have hsq_eq : MeasureTheory.lpNorm f (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)))
      MeasureTheory.Measure.count ^ (2 : ℝ) =
      ∏ i : Fin 2, MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count := by
    rw [heq, ← Real.rpow_mul hprod_nn]; norm_num
  rw [sum_sq_finTwo_eq hfS hf0, Fin.prod_univ_two, lpNorm_one_coordMax_zero_finTwo hf hfS,
    lpNorm_one_coordMax_one_finTwo hf hfS, mul_comm, Finset.sum_mul_sum,
    ← Finset.sum_product'] at hsq_eq
  have hpt_le : ∀ t₁ t₂ : ℤ,
      f (finTwoPair t₁ t₂) ^ 2 ≤
        coordMax 1 f (finTwoDropOneEquiv t₁) * coordMax 0 f (finTwoDropZeroEquiv t₂) :=
    fun t₁ t₂ ↦ by
      rw [sq]
      exact mul_le_mul (le_coordMax_one_finTwo hf t₁ t₂) (le_coordMax_zero_finTwo hf t₁ t₂)
        (hf0 _) (coordMax_nonneg 1 hf _)
  have hpt_eqS : ∀ p ∈ S ×ˢ S,
      f (finTwoPair p.1 p.2) ^ 2 =
        coordMax 1 f (finTwoDropOneEquiv p.1) * coordMax 0 f (finTwoDropZeroEquiv p.2) :=
    (Finset.sum_eq_sum_iff_of_le fun p _ ↦ hpt_le p.1 p.2).mp hsq_eq
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hfzero
  have hz₀_pos : 0 < f z₀ := lt_of_le_of_ne (hf0 z₀) (Ne.symm hz₀)
  let A : Set (Fin 2 → ℤ) := f.support
  have hrect : ∀ z ∈ A, ∀ w ∈ A, finTwoPair (z 0) (w 1) ∈ A ∧ f z = f w := by
    intro z hz w hw
    have hzS : z 0 ∈ S ∧ z 1 ∈ S :=
      ⟨Fintype.mem_piFinset.mp (hfS hz) 0, Fintype.mem_piFinset.mp (hfS hz) 1⟩
    have hwS : w 0 ∈ S ∧ w 1 ∈ S :=
      ⟨Fintype.mem_piFinset.mp (hfS hw) 0, Fintype.mem_piFinset.mp (hfS hw) 1⟩
    have hfz_pos : 0 < f (finTwoPair (z 0) (z 1)) := by
      rw [finTwoPair_self]; exact lt_of_le_of_ne (hf0 z) (Ne.symm hz)
    have hfw_pos : 0 < f (finTwoPair (w 0) (w 1)) := by
      rw [finTwoPair_self]; exact lt_of_le_of_ne (hf0 w) (Ne.symm hw)
    have hzz := hpt_eqS (z 0, z 1) (Finset.mem_product.mpr ⟨hzS.1, hzS.2⟩)
    have hww := hpt_eqS (w 0, w 1) (Finset.mem_product.mpr ⟨hwS.1, hwS.2⟩)
    have hzw := hpt_eqS (z 0, w 1) (Finset.mem_product.mpr ⟨hzS.1, hwS.2⟩)
    have hzeq := eq_of_le_of_mul_eq_of_pos hfz_pos.le hfz_pos.le
      (le_coordMax_one_finTwo hf (z 0) (z 1)) (le_coordMax_zero_finTwo hf (z 0) (z 1))
      (by simpa [sq] using hzz) (mul_pos hfz_pos hfz_pos)
    have hweq := eq_of_le_of_mul_eq_of_pos hfw_pos.le hfw_pos.le
      (le_coordMax_one_finTwo hf (w 0) (w 1)) (le_coordMax_zero_finTwo hf (w 0) (w 1))
      (by simpa [sq] using hww) (mul_pos hfw_pos hfw_pos)
    have hfzw_sq_pos : 0 < f (finTwoPair (z 0) (w 1)) ^ 2 := by
      rw [hzw, ← hzeq.1, ← hweq.2]; exact mul_pos hfz_pos hfw_pos
    have hfzw_ne : f (finTwoPair (z 0) (w 1)) ≠ 0 := fun h0 ↦ by simp [h0] at hfzw_sq_pos
    have hfzw_pos : 0 < f (finTwoPair (z 0) (w 1)) :=
      lt_of_le_of_ne (hf0 _) (Ne.symm hfzw_ne)
    have hzweq := eq_of_le_of_mul_eq_of_pos hfzw_pos.le hfzw_pos.le
      (le_coordMax_one_finTwo hf (z 0) (w 1)) (le_coordMax_zero_finTwo hf (z 0) (w 1))
      (by simpa [sq] using hzw) (mul_pos hfzw_pos hfzw_pos)
    refine ⟨hfzw_ne, ?_⟩
    have hcalc : f (finTwoPair (z 0) (z 1)) = f (finTwoPair (w 0) (w 1)) := by
      rw [hzeq.1, ← hzweq.1, hzweq.2, ← hweq.2]
    simpa [finTwoPair_self] using hcalc
  refine ⟨f z₀, A, hz₀_pos, ?_, ?_⟩
  · ext x
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_image, forall_const]
    refine ⟨fun hx i ↦ ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
    obtain ⟨z, hzA, hz0⟩ := hx 0
    obtain ⟨w, hwA, hw1⟩ := hx 1
    have hmem := (hrect z hzA w hwA).1
    rwa [hz0, hw1, finTwoPair_self] at hmem
  · ext x
    by_cases hx : x ∈ A
    · simp [hx, (hrect x hx z₀ hz₀).2]
    · simp [hx, Function.notMem_support.mp hx]

end BaseTwo

/-! ### Coordinate-slice decomposition for $n \to n + 1$ -/

section SuccSlices

/-- Inserting $t \in \mathbb{Z}$ at the last coordinate `Fin.last n` into the restriction
`fun j ↦ x (j.1.castPred j.2)` coincides with `Fin.snoc x t`. -/
lemma coordInsert_last_eq_snoc {n : ℕ} (x : Fin n → ℤ) (t : ℤ) :
    coordInsert (Fin.last n) (fun j ↦ x (j.1.castPred j.2)) t = Fin.snoc x t := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp
  · rw [coordInsert_apply_ne (Fin.last n) _ t (Fin.castSucc_ne_last i), Fin.snoc_castSucc]
    simp

private def sliceInsertEquiv {n : ℕ} (i : Fin n) :
    (({j : Fin n // j ≠ i} → ℤ) × ℤ) ≃ ({k : Fin (n + 1) // k ≠ Fin.castSucc i} → ℤ) where
  toFun p k :=
    if hk : k.1 = Fin.last n then p.2
    else p.1 ⟨k.1.castPred hk,
      fun hji ↦ k.2 (by ext; simpa [Fin.val_castSucc] using congrArg Fin.val hji)⟩
  invFun v :=
    (fun j ↦ v ⟨Fin.castSucc j.1, fun h ↦ j.2 (Fin.castSucc_inj.mp h)⟩,
     v ⟨Fin.last n, (Fin.castSucc_ne_last i).symm⟩)
  left_inv p := by
    rcases p with ⟨u, t⟩
    refine Prod.ext ?_ (by simp)
    ext j
    simp only [Fin.castSucc_ne_last, ↓reduceDIte]
    congr 1
  right_inv v := by
    ext ⟨k, hk⟩
    revert hk
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · intro _; simp
    · intro _
      simp only [Fin.castSucc_ne_last, ↓reduceDIte]
      congr 1

private lemma coordInsert_castSucc_sliceInsertEquiv {n : ℕ} (i : Fin n)
    (u : {j : Fin n // j ≠ i} → ℤ) (t s : ℤ) :
    coordInsert (Fin.castSucc i) (sliceInsertEquiv i (u, t)) s =
      Fin.snoc (coordInsert i u s) t := by
  ext m
  refine Fin.lastCases ?_ (fun j ↦ ?_) m
  · rw [coordInsert_apply_ne (Fin.castSucc i) _ s (Fin.castSucc_ne_last i).symm, Fin.snoc_last]
    simp [sliceInsertEquiv]
  · rw [Fin.snoc_castSucc]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : Fin.castSucc j ≠ Fin.castSucc i := fun h ↦ hji (Fin.castSucc_inj.mp h)
      rw [coordInsert_apply_ne (Fin.castSucc i) _ s hne, coordInsert_apply_ne i u s hji]
      simp only [sliceInsertEquiv, Equiv.coe_fn_mk, Fin.castSucc_ne_last, ↓reduceDIte]
      congr 1

/-- Every coordinate slice `fun x : Fin n → ℤ ↦ f (Fin.snoc x t)` of a finitely supported
function $f : \mathbb{Z}^{n+1} \to \mathbb{R}$ has finite support. -/
lemma support_snoc_slice_finite {n : ℕ} {f : (Fin (n + 1) → ℤ) → ℝ}
    (hf : f.support.Finite) (t : ℤ) :
    (fun x : Fin n → ℤ ↦ f (Fin.snoc x t)).support.Finite := by
  have hinj : Function.Injective (fun x : Fin n → ℤ ↦ (Fin.snoc x t : Fin (n + 1) → ℤ)) :=
    fun x₁ x₂ h ↦ by
      ext i
      simpa only [Fin.snoc_castSucc] using congr_fun h (Fin.castSucc i)
  exact hf.preimage hinj.injOn

private lemma coordMax_snoc_slice_eq {n : ℕ} (i : Fin n) {f : (Fin (n + 1) → ℤ) → ℝ}
    (hf : f.support.Finite) (t : ℤ) (u : {j : Fin n // j ≠ i} → ℤ) :
    coordMax i (fun x : Fin n → ℤ ↦ f (Fin.snoc x t)) u =
      coordMax (Fin.castSucc i) f (sliceInsertEquiv i (u, t)) := by
  have hg := support_snoc_slice_finite hf t
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_coordInsert_eq_coordMax i hg u
    rw [← hs, ← coordInsert_castSucc_sliceInsertEquiv]
    exact le_coordMax (Fin.castSucc i) hf (sliceInsertEquiv i (u, t)) s
  · obtain ⟨s, hs⟩ := exists_coordInsert_eq_coordMax (Fin.castSucc i) hf (sliceInsertEquiv i (u, t))
    rw [← hs, coordInsert_castSucc_sliceInsertEquiv]
    exact le_coordMax i hg u s

private lemma sum_lpNorm_one_coordMax_slice_eq {n : ℕ} (i : Fin n) {f : (Fin (n + 1) → ℤ) → ℝ}
    (hf : f.support.Finite) {S : Finset ℤ}
    (hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin (n + 1) ↦ S)) :
    ∑ t ∈ S,
      MeasureTheory.lpNorm (coordMax i (fun x : Fin n → ℤ ↦ f (Fin.snoc x t))) 1
        MeasureTheory.Measure.count =
      MeasureTheory.lpNorm (coordMax (Fin.castSucc i) f) 1 MeasureTheory.Measure.count := by
  classical
  let U : Finset ({j : Fin n // j ≠ i} → ℤ) := Fintype.piFinset fun _ ↦ S
  let W : Finset ({k : Fin (n + 1) // k ≠ Fin.castSucc i} → ℤ) := Fintype.piFinset fun _ ↦ S
  have hslice_eval : ∀ t : ℤ,
      MeasureTheory.lpNorm (coordMax i (fun x : Fin n → ℤ ↦ f (Fin.snoc x t))) 1
        MeasureTheory.Measure.count =
      ∑ u ∈ U, coordMax (Fin.castSucc i) f (sliceInsertEquiv i (u, t)) := by
    intro t
    have hg := support_snoc_slice_finite hf t
    have hsupp : (coordMax i (fun x : Fin n → ℤ ↦ f (Fin.snoc x t))).support ⊆ ↑U :=
      fun u hu ↦ by
        obtain ⟨s, hs⟩ := exists_coordInsert_eq_coordMax i hg u
        have hmem : Fin.snoc (coordInsert i u s) t ∈ f.support :=
          Function.mem_support.mpr (hs.symm ▸ Function.mem_support.mp hu)
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro j
        have hSj := Fintype.mem_piFinset.mp (hfS hmem) (Fin.castSucc j.1)
        simpa [Fin.snoc_castSucc, coordInsert_apply_ne i u s j.2] using hSj
    rw [← ENNReal.ofReal_one, lpNorm_count_eq_sum_rpow_of_support_subset zero_lt_one hsupp]
    simp only [div_one, Real.rpow_one]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [abs_of_nonneg (coordMax_nonneg i hg u), coordMax_snoc_slice_eq i hf t u]
  have hsuppW : (coordMax (Fin.castSucc i) f).support ⊆ ↑W := fun v hv ↦ by
    obtain ⟨s, hs⟩ := exists_coordInsert_eq_coordMax (Fin.castSucc i) hf v
    have hmem : coordInsert (Fin.castSucc i) v s ∈ f.support :=
      Function.mem_support.mpr (hs.symm ▸ Function.mem_support.mp hv)
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro k
    have hSk := Fintype.mem_piFinset.mp (hfS hmem) k.1
    simpa [coordInsert_apply_ne (Fin.castSucc i) v s k.2] using hSk
  have hmap : (U ×ˢ S).map (sliceInsertEquiv i).toEmbedding = W := by
    ext v
    simp only [U, W, Finset.mem_map, Finset.mem_product, Equiv.coe_toEmbedding,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ k
      simp only [sliceInsertEquiv, Equiv.coe_fn_mk]
      split_ifs
      · exact ht
      · exact hu _
    · intro hv
      exact ⟨(sliceInsertEquiv i).symm v,
        ⟨fun j ↦ hv ⟨Fin.castSucc j.1, fun h ↦ j.2 (Fin.castSucc_inj.mp h)⟩,
         hv ⟨Fin.last n, (Fin.castSucc_ne_last i).symm⟩⟩,
        (sliceInsertEquiv i).apply_symm_apply v⟩
  simp_rw [hslice_eval]
  rw [← ENNReal.ofReal_one, lpNorm_count_eq_sum_rpow_of_support_subset zero_lt_one hsuppW]
  simp only [div_one, Real.rpow_one]
  rw [← hmap, Finset.sum_map, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦
    (abs_of_nonneg (coordMax_nonneg (Fin.castSucc i) hf _)).symm

/-- Counting-measure $L^1$ norm of `coordMax (Fin.last n) f` expressed as a finite sum over
`Fintype.piFinset (fun _ : Fin n ↦ S)`. -/
lemma lpNorm_one_coordMax_last_eq_sum {n : ℕ} {f : (Fin (n + 1) → ℤ) → ℝ}
    (hf : f.support.Finite) {S : Finset ℤ}
    (hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin (n + 1) ↦ S)) :
    MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1 MeasureTheory.Measure.count =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
        coordMax (Fin.last n) f (fun j ↦ x (j.1.castPred j.2)) := by
  classical
  let U : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ S
  let V : Finset ({j : Fin (n + 1) // j ≠ Fin.last n} → ℤ) := Fintype.piFinset fun _ ↦ S
  let e : (Fin n → ℤ) ≃ ({j : Fin (n + 1) // j ≠ Fin.last n} → ℤ) :=
    { toFun := fun x j ↦ x (j.1.castPred j.2)
      invFun := fun w i ↦ w ⟨Fin.castSucc i, Fin.castSucc_ne_last i⟩
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun w ↦ by
        ext ⟨k, hk⟩
        revert hk
        refine Fin.lastCases (fun h ↦ False.elim (h rfl)) (fun i _ ↦ by simp) k }
  have hsuppV : (coordMax (Fin.last n) f).support ⊆ ↑V := fun w hw ↦ by
    obtain ⟨s, hs⟩ := exists_coordInsert_eq_coordMax (Fin.last n) hf w
    have hmem : coordInsert (Fin.last n) w s ∈ f.support :=
      Function.mem_support.mpr (hs.symm ▸ Function.mem_support.mp hw)
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have hSj := Fintype.mem_piFinset.mp (hfS hmem) j.1
    simpa [coordInsert_apply_ne (Fin.last n) w s j.2] using hSj
  have hmap : U.map e.toEmbedding = V := by
    ext w
    simp only [U, V, Finset.mem_map, Equiv.coe_toEmbedding, Fintype.mem_piFinset]
    exact ⟨by rintro ⟨x, hx, rfl⟩ j; exact hx _,
      fun hw ↦ ⟨e.symm w, fun i ↦ hw _, e.apply_symm_apply w⟩⟩
  rw [← ENNReal.ofReal_one, lpNorm_count_eq_sum_rpow_of_support_subset zero_lt_one hsuppV]
  simp only [div_one, Real.rpow_one]
  rw [← hmap, Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg (coordMax_nonneg (Fin.last n) hf _)

/-- For each $t \in \mathbb{Z}$, the slice sum of $f(\mathrm{Fin.snoc}\;x\;t)$ over the box is
bounded above by $\|f_{\mathrm{last}}\|_1$. -/
lemma sum_snoc_slice_le_lpNorm_last {n : ℕ} {f : (Fin (n + 1) → ℤ) → ℝ}
    (hf : f.support.Finite) {S : Finset ℤ}
    (hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin (n + 1) ↦ S)) (t : ℤ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), f (Fin.snoc x t) ≤
      MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1 MeasureTheory.Measure.count := by
  rw [lpNorm_one_coordMax_last_eq_sum hf hfS]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← coordInsert_last_eq_snoc]
  exact le_coordMax (Fin.last n) hf _ t

/-- Decomposition of $\|f\|_p^p$ on $\mathbb{Z}^{n+1}$ into iterated slice sums along the last
coordinate. -/
lemma sum_rpow_finSucc_eq {n : ℕ} {p : ℝ} (hp : 0 < p) {f : (Fin (n + 1) → ℤ) → ℝ}
    (hf0 : 0 ≤ f) {S : Finset ℤ}
    (hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin (n + 1) ↦ S)) :
    MeasureTheory.lpNorm f (ENNReal.ofReal p) MeasureTheory.Measure.count ^ p =
      ∑ t ∈ S, ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), f (Fin.snoc x t) ^ p := by
  classical
  let U : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ S
  let e : ((Fin n → ℤ) × ℤ) ≃ (Fin (n + 1) → ℤ) :=
    { toFun := fun q ↦ Fin.snoc q.1 q.2
      invFun := fun z ↦ (Fin.init z, z (Fin.last n))
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := Fin.snoc_init_self }
  have hmap : (U ×ˢ S).map e.toEmbedding = Fintype.piFinset (fun _ : Fin (n + 1) ↦ S) := by
    ext z
    simp only [U, Finset.mem_map, Finset.mem_product, Equiv.coe_toEmbedding, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine Fin.lastCases (by simpa [e] using ht) fun i ↦ by simpa [e] using hx i
    · intro hz
      exact ⟨e.symm z, ⟨fun i ↦ hz (Fin.castSucc i), hz (Fin.last n)⟩, e.apply_symm_apply z⟩
  rw [lpNorm_count_rpow_eq_sum hp hfS, ← hmap, Finset.sum_map, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [abs_of_nonneg (hf0 _)]; rfl

/-- Slicewise Hölder and inductive Brascamp–Lieb bounds on each $t$-slice of
$f : \mathbb{Z}^{n+1} \to \mathbb{R}$. -/
lemma slice_rpow_bound {n : ℕ} (hn : 2 ≤ n) {f : (Fin (n + 1) → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : 0 ≤ f) {S : Finset ℤ}
    (hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin (n + 1) ↦ S))
    (ih : ∀ {g : (Fin n → ℤ) → ℝ}, g.support.Finite → 0 ≤ g →
      MeasureTheory.lpNorm g (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
        MeasureTheory.Measure.count ≤
        (∏ i : Fin n,
          MeasureTheory.lpNorm (coordMax i g) 1 MeasureTheory.Measure.count) ^
          (1 / (n : ℝ)))
    (t : ℤ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
        f (Fin.snoc x t) ^ (((n : ℝ) + 1) / (n : ℝ)) ≤
      (∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          f (Fin.snoc x t) ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        (∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), f (Fin.snoc x t)) ^ (1 / (n : ℝ)) ∧
    (∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
        f (Fin.snoc x t) ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ∏ i : Fin n,
        MeasureTheory.lpNorm (coordMax i (fun x : Fin n → ℤ ↦ f (Fin.snoc x t))) 1
          MeasureTheory.Measure.count ^ (1 / (n : ℝ)) := by
  classical
  let U : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ S
  let g : (Fin n → ℤ) → ℝ := fun x ↦ f (Fin.snoc x t)
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hpn_pos : 0 < (n : ℝ) / ((n : ℝ) - 1) := div_pos hn_pos hnm1_pos
  have hθ₁ : 0 < ((n : ℝ) - 1) / (n : ℝ) := div_pos hnm1_pos hn_pos
  have hθ₂ : 0 < 1 / (n : ℝ) := div_pos zero_lt_one hn_pos
  have hθ_sum : ((n : ℝ) - 1) / (n : ℝ) + 1 / (n : ℝ) = 1 := by
    rw [← add_div, sub_add_cancel, div_self hn_pos.ne']
  constructor
  · have hterm : ∀ x ∈ U,
        g x ^ (((n : ℝ) + 1) / (n : ℝ)) =
          (g x ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) *
            g x ^ (1 / (n : ℝ)) := by
      intro x _
      have hgx : 0 ≤ g x := hf0 _
      have hexp1 : ((n : ℝ) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (n : ℝ)) = 1 := by
        field_simp [hn_pos.ne', hnm1_pos.ne']
      rw [← Real.rpow_mul hgx, hexp1, Real.rpow_one]
      rcases eq_or_lt_of_le hgx with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
      · nth_rw 2 [← Real.rpow_one (g x)]
        rw [← Real.rpow_add hpos, add_div' 1 1 (n : ℝ) hn_pos.ne', one_mul]
    rw [Finset.sum_congr rfl hterm]
    exact sum_rpow_mul_rpow_le U (fun x _ ↦ Real.rpow_nonneg (hf0 _) _) (fun x _ ↦ hf0 _)
      hθ₁ hθ₂ hθ_sum
  · have hg_fin : g.support.Finite := support_snoc_slice_finite hf t
    have hg_supp : g.support ⊆ ↑U := fun x hx ↦ by
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have hSi := Fintype.mem_piFinset.mp (hfS hx) (Fin.castSucc i)
      simpa [Fin.snoc_castSucc] using hSi
    have hlp : MeasureTheory.lpNorm g (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
        MeasureTheory.Measure.count =
        (∑ x ∈ U, g x ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
      rw [lpNorm_count_eq_sum_rpow_of_support_subset hpn_pos hg_supp, one_div_div]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ by rw [abs_of_nonneg (hf0 _)]
    rw [← hlp, ← prod_rpow_eq Finset.univ (fun _ _ ↦ MeasureTheory.lpNorm_nonneg)]
    exact ih hg_fin (fun x ↦ hf0 _)

/-- Inductive step Hölder chain bounding the slice sums of $f^{(n+1)/n}$ on $\mathbb{Z}^{n+1}$
by $(\prod_{k=0}^n \|f_k\|_1)^{1/n}$. -/
lemma succ_sum_rpow_chain {n : ℕ} (hn : 2 ≤ n) {f : (Fin (n + 1) → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : 0 ≤ f) {S : Finset ℤ}
    (hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin (n + 1) ↦ S))
    (ih : ∀ {g : (Fin n → ℤ) → ℝ}, g.support.Finite → 0 ≤ g →
      MeasureTheory.lpNorm g (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
        MeasureTheory.Measure.count ≤
        (∏ i : Fin n,
          MeasureTheory.lpNorm (coordMax i g) 1 MeasureTheory.Measure.count) ^
          (1 / (n : ℝ))) :
    (∀ t ∈ S,
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          f (Fin.snoc x t) ^ (((n : ℝ) + 1) / (n : ℝ)) ≤
        (∏ i : Fin n,
          MeasureTheory.lpNorm (coordMax i (fun x : Fin n → ℤ ↦ f (Fin.snoc x t))) 1
            MeasureTheory.Measure.count ^ (1 / (n : ℝ))) *
          MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1
            MeasureTheory.Measure.count ^ (1 / (n : ℝ))) ∧
    ∑ t ∈ S,
        (∏ i : Fin n,
          MeasureTheory.lpNorm (coordMax i (fun x : Fin n → ℤ ↦ f (Fin.snoc x t))) 1
            MeasureTheory.Measure.count ^ (1 / (n : ℝ))) *
          MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1
            MeasureTheory.Measure.count ^ (1 / (n : ℝ)) ≤
      (∏ k : Fin (n + 1),
        MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count) ^
        (1 / (n : ℝ)) := by
  let M : Fin n → ℤ → ℝ := fun i t ↦
    MeasureTheory.lpNorm (coordMax i (fun x : Fin n → ℤ ↦ f (Fin.snoc x t))) 1
      MeasureTheory.Measure.count
  constructor
  · intro t _
    obtain ⟨h3, h1⟩ := slice_rpow_bound hn hf hf0 hfS ih t
    have h2 : (∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), f (Fin.snoc x t)) ^ (1 / (n : ℝ)) ≤
        MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1 MeasureTheory.Measure.count ^
          (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ hf0 _)
        (sum_snoc_slice_le_lpNorm_last hf hfS t) (by positivity)
    exact h3.trans (mul_le_mul h1 h2
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hf0 _) _)
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _))
  · calc
      ∑ t ∈ S, (∏ i : Fin n, M i t ^ (1 / (n : ℝ))) *
          MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1
            MeasureTheory.Measure.count ^ (1 / (n : ℝ))
        = (∑ t ∈ S, ∏ i : Fin n, M i t ^ (1 / (n : ℝ))) *
            MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1
              MeasureTheory.Measure.count ^ (1 / (n : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∏ i : Fin n, (∑ t ∈ S, M i t) ^ (1 / (n : ℝ))) *
            MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1
              MeasureTheory.Measure.count ^ (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (sum_prod_rpow_le (by omega) S (fun _ _ _ ↦ MeasureTheory.lpNorm_nonneg))
              (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
      _ = (∏ i : Fin n,
            MeasureTheory.lpNorm (coordMax (Fin.castSucc i) f) 1
              MeasureTheory.Measure.count ^ (1 / (n : ℝ))) *
            MeasureTheory.lpNorm (coordMax (Fin.last n) f) 1
              MeasureTheory.Measure.count ^ (1 / (n : ℝ)) := by
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [sum_lpNorm_one_coordMax_slice_eq i hf hfS]
      _ = ∏ k : Fin (n + 1),
            MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count ^
              (1 / (n : ℝ)) :=
            (Fin.prod_univ_castSucc fun k : Fin (n + 1) ↦
              MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count ^
                (1 / (n : ℝ))).symm
      _ = (∏ k : Fin (n + 1),
            MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count) ^
              (1 / (n : ℝ)) :=
            (prod_rpow_eq Finset.univ (fun _ _ ↦ MeasureTheory.lpNorm_nonneg) _).symm

end SuccSlices

/-! ### Discrete Brascamp–Lieb inequality -/

section BrascampLieb

/-- **Discrete Brascamp–Lieb inequality** on $\mathbb{Z}^n$: for $n \ge 2$ and any nonnegative
finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$,
$$\|f\|_{n/(n-1)} \le \left(\prod_{i=1}^n \|f_i\|_1\right)^{1/n},$$
where $f_i = \mathrm{coordMax}\;i\;f$ is the maximum of $f$ along the $i$-th coordinate axis. -/
theorem lpNorm_le_prod_coordMax_rpow {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) (hf0 : 0 ≤ f) :
    MeasureTheory.lpNorm f (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1)))
      MeasureTheory.Measure.count ≤
      (∏ i : Fin n,
        MeasureTheory.lpNorm (coordMax i f) 1 MeasureTheory.Measure.count) ^
        (1 / (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => exact lpNorm_le_prod_coordMax_rpow_two hf hf0
  | succ n hn ih =>
    classical
    let S : Finset ℤ := Finset.univ.biUnion fun k : Fin (n + 1) ↦ hf.toFinset.image (· k)
    have hfS : f.support ⊆ ↑(Fintype.piFinset fun _ : Fin (n + 1) ↦ S) := fun z hz ↦ by
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun k ↦ Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hz)⟩
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hp_eq : (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)) = ((n : ℝ) + 1) / (n : ℝ) := by
      push_cast; ring
    have hp_pos : 0 < ((n : ℝ) + 1) / (n : ℝ) := by positivity
    obtain ⟨hstep4, hchain_right⟩ := succ_sum_rpow_chain hn hf hf0 hfS (@ih)
    have hsum_le :
        MeasureTheory.lpNorm f
            (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)))
            MeasureTheory.Measure.count ^ (((n : ℝ) + 1) / (n : ℝ)) ≤
          (∏ k : Fin (n + 1),
            MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count) ^
            (1 / (n : ℝ)) := by
      rw [hp_eq, sum_rpow_finSucc_eq hp_pos hf0 hfS]
      exact (Finset.sum_le_sum hstep4).trans hchain_right
    have hprod_nn : 0 ≤ ∏ k : Fin (n + 1),
        MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count :=
      Finset.prod_nonneg fun _ _ ↦ MeasureTheory.lpNorm_nonneg
    have hexp_lhs : (((n : ℝ) + 1) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 := by
      field_simp [hn_pos.ne']
    have hexp_rhs : (1 / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)) =
        1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hn_pos.ne']
    calc
      MeasureTheory.lpNorm f
          (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)))
          MeasureTheory.Measure.count
        = (MeasureTheory.lpNorm f
            (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)))
            MeasureTheory.Measure.count ^ (((n : ℝ) + 1) / (n : ℝ))) ^
            ((n : ℝ) / ((n : ℝ) + 1)) := by
            rw [← Real.rpow_mul MeasureTheory.lpNorm_nonneg, hexp_lhs, Real.rpow_one]
      _ ≤ ((∏ k : Fin (n + 1),
            MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count) ^
            (1 / (n : ℝ))) ^ ((n : ℝ) / ((n : ℝ) + 1)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
              hsum_le (by positivity)
      _ = (∏ k : Fin (n + 1),
            MeasureTheory.lpNorm (coordMax k f) 1 MeasureTheory.Measure.count) ^
            (1 / ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul hprod_nn, hexp_rhs]

end BrascampLieb

end Papers.arxiv_2511_00393
