module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, "Parallelepipeds of maximal
   facet area and total edge length in ellipsoids, through prescribed boundary points",
   arXiv:2510.16488 (v4), https://arxiv.org/abs/2510.16488v4. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import PaperLib.Analysis.Convex.Maclaurin
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Symmetric Mean, Beta-Product, and Planar Trace–Determinant Inequalities

Algebraic and symmetric inequalities used in the study of extremal parallelepipeds inscribed in
ellipsoids, derived from Maclaurin's elementary symmetric mean inequality
(`PaperLib.Analysis.Convex.Maclaurin`), the Euclidean Cauchy–Schwarz inequality, and the
planar adjugate identity.

## Main declarations

* `sum_div_card_le_prod_of_sum_inv_eq`
* `sum_div_two_eq_prod`
* `sum_div_card_eq_prod_iff`
* `prod_mul_sqrt_sum_inv_sq_le`
* `prod_mul_sqrt_sum_inv_sq_fin_two`
* `prod_mul_sqrt_sum_inv_sq_eq_iff`
* `prod_mul_sqrt_sum_inv_sq_le_four`
* `prod_mul_sqrt_sum_inv_sq_four_fin_two`
* `prod_mul_sqrt_sum_inv_sq_four_eq_iff`
* `prod_mul_sum_inv_le_of_sum_sq_eq_one`
* `prod_mul_sum_inv_eq_iff_of_sum_sq_eq_one`
* `det_mul_trace_inv_eq_trace_fin_two`
* `sqrt_det_mul_sqrt_trace_inv_fin_two`
* `fin_three_det_mul_trace_inv_ne_trace`

## Source correspondence

Read against Section 4 of `main.tex` (`arXiv:2510.16488v4`):

* `\label{lem:lambda-phi}` / `\label{eq:Phi-bound}` (`lines 429–459`) and Theorem
  `\label{thm:S-global}` (`lines 461–514`):
  `sum_div_card_le_prod_of_sum_inv_eq`,
  `sum_div_two_eq_prod`,
  `sum_div_card_eq_prod_iff`,
  `prod_mul_sqrt_sum_inv_sq_le`,
  `prod_mul_sqrt_sum_inv_sq_fin_two`,
  `prod_mul_sqrt_sum_inv_sq_eq_iff`,
  `prod_mul_sqrt_sum_inv_sq_le_four`,
  `prod_mul_sqrt_sum_inv_sq_four_fin_two`,
  `prod_mul_sqrt_sum_inv_sq_four_eq_iff`,
  `prod_mul_sum_inv_le_of_sum_sq_eq_one`,
  `prod_mul_sum_inv_eq_iff_of_sum_sq_eq_one`.
* Planar trace–determinant identity in Theorem `\label{thm:S-global}` (`lines 509–513`):
  `det_mul_trace_inv_eq_trace_fin_two`,
  `sqrt_det_mul_sqrt_trace_inv_fin_two`,
  `fin_three_det_mul_trace_inv_ne_trace`.
-/

public section

namespace Papers.arxiv_2510_16488

open scoped RealInnerProductSpace

/-! ### 1. Reciprocal-mean and product inequalities -/

section SymmetricMean

/-- On `Fin n` with `1 ≤ n` and nonzero entries `y`, the `(n - 1)`-st elementary symmetric sum
equals `(∏ i, y i) * ∑ i, (y i)⁻¹`. -/
private lemma esymmSum_univ_pred_eq_prod_mul_sum_inv {n : ℕ} (hn : 1 ≤ n)
    {y : Fin n → ℝ} (hy : ∀ i, y i ≠ 0) :
    (Finset.univ : Finset (Fin n)).esymmSum (n - 1) y = (∏ i, y i) * ∑ i, (y i)⁻¹ := by
  rw [Finset.esymmSum_def]
  have hbij :
      (∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 1), ∏ j ∈ t, y j) =
        ∑ i : Fin n, ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, y j := by
    refine (Finset.sum_bij (fun i _ ↦ (Finset.univ : Finset (Fin n)).erase i)
      (fun i _ ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]⟩)
      ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro i₁ _ i₂ _ heq
      by_contra hne
      have hi₁ : i₁ ∈ (Finset.univ : Finset (Fin n)).erase i₂ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [← heq] at hi₁
      exact Finset.notMem_erase i₁ _ hi₁
    · intro t ht
      rcases Finset.mem_powersetCard.mp ht with ⟨ht_sub, ht_card⟩
      have hdiff_card : ((Finset.univ : Finset (Fin n)) \ t).card = 1 := by
        rw [Finset.card_sdiff_of_subset ht_sub, Finset.card_univ, Fintype.card_fin, ht_card]
        omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hdiff_card
      refine ⟨i, Finset.mem_univ _, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj
        have hi_diff : j ∈ (Finset.univ : Finset (Fin n)) \ t := by
          rw [hi_eq]; exact Finset.mem_singleton_self j
        simp [(Finset.mem_sdiff.mp hi_diff).2]
      · have hj_diff : j ∉ (Finset.univ : Finset (Fin n)) \ t := by
          rw [hi_eq]; exact Finset.notMem_singleton.mpr hj
        have hjt : j ∈ t := by
          by_contra hnot
          exact hj_diff (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        simp [hj, hjt]
  rw [hbij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (eq_mul_inv_iff_mul_eq₀ (hy i)).mpr
    (Finset.prod_erase_mul Finset.univ y (Finset.mem_univ i))

/-- For `n ≥ 2` positive reals `x : Fin n → ℝ` whose reciprocals have arithmetic mean `1`, the
arithmetic mean of `x` is at most the product `∏ i, x i`. -/
theorem sum_div_card_le_prod_of_sum_inv_eq {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hsum : (∑ i, (x i)⁻¹) / (n : ℝ) = 1) :
    (∑ i, x i) / (n : ℝ) ≤ ∏ i, x i := by
  let y : Fin n → ℝ := fun i ↦ (x i)⁻¹
  have hy : ∀ i, 0 < y i := fun i ↦ inv_pos.mpr (hx i)
  have hmac := Finset.esymmSum_univ_le_choose_mul_avg_pow
    (n := n) (k := n - 1) (by omega) (by omega) (fun i ↦ (hy i).le)
  have hchoose : Nat.choose n (n - 1) = n := by
    rw [← Nat.choose_symm (by omega : n - 1 ≤ n), Nat.sub_sub_self (by omega : 1 ≤ n),
      Nat.choose_one_right]
  have havg : (∑ i, y i) / (n : ℝ) = 1 := hsum
  rw [esymmSum_univ_pred_eq_prod_mul_sum_inv (by omega) (fun i ↦ (hy i).ne'), hchoose, havg,
    one_pow, mul_one] at hmac
  have hy_prod : ∏ i, y i = (∏ i, x i)⁻¹ := by simp [y, Finset.prod_inv_distrib]
  have hy_sum : ∑ i, (y i)⁻¹ = ∑ i, x i := by simp [y]
  rw [hy_prod, hy_sum] at hmac
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < ∏ i, x i := Finset.prod_pos fun i _ ↦ hx i
  rw [div_le_iff₀ hn_pos, mul_comm (∏ i, x i) (n : ℝ)]
  exact (inv_mul_le_iff₀' hprod_pos).mp hmac

/-- For two positive reals `x : Fin 2 → ℝ` whose reciprocals have arithmetic mean `1`, the
arithmetic mean equals the product `∏ i, x i`. -/
theorem sum_div_two_eq_prod {x : Fin 2 → ℝ} (hx : ∀ i, 0 < x i)
    (hsum : (∑ i, (x i)⁻¹) / 2 = 1) : (∑ i, x i) / 2 = ∏ i, x i := by
  let y : Fin 2 → ℝ := fun i ↦ (x i)⁻¹
  have hy_ne : ∀ i, y i ≠ 0 := fun i ↦ (inv_pos.mpr (hx i)).ne'
  have h1 := Finset.esymmSum_one_eq_choose_mul_avg_pow (Finset.univ : Finset (Fin 2)) (by decide) y
  have hpred := esymmSum_univ_pred_eq_prod_mul_sum_inv (n := 2) (by omega) hy_ne
  simp only [Finset.card_univ, Fintype.card_fin, Nat.choose_one_right, pow_one,
    Nat.cast_ofNat] at h1
  have havg : (∑ i, y i) / 2 = 1 := hsum
  rw [havg, mul_one] at h1
  rw [show (2 - 1 : ℕ) = 1 by rfl, h1] at hpred
  have hy_prod : ∏ i, y i = (∏ i, x i)⁻¹ := by simp [y, Finset.prod_inv_distrib]
  have hy_sum : ∑ i, (y i)⁻¹ = ∑ i, x i := by simp [y]
  rw [hy_prod, hy_sum] at hpred
  have hprod_ne : (∏ i, x i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hx i).ne'
  have heq : ∑ i, x i = (∏ i, x i) * 2 := (inv_mul_eq_iff_eq_mul₀ hprod_ne).mp hpred.symm
  linarith

/-- Equality characterization for `n ≥ 3`: for positive `x : Fin n → ℝ` with
`(∑ i, (x i)⁻¹) / n = 1`, we have `(∑ i, x i) / n = ∏ i, x i` if and only if `x i = 1` for
all `i`. -/
theorem sum_div_card_eq_prod_iff {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hsum : (∑ i, (x i)⁻¹) / (n : ℝ) = 1) :
    (∑ i, x i) / (n : ℝ) = ∏ i, x i ↔ ∀ i, x i = 1 := by
  let y : Fin n → ℝ := fun i ↦ (x i)⁻¹
  have hy : ∀ i, 0 < y i := fun i ↦ inv_pos.mpr (hx i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < ∏ i, x i := Finset.prod_pos fun i _ ↦ hx i
  have hchoose : Nat.choose n (n - 1) = n := by
    rw [← Nat.choose_symm (by omega : n - 1 ≤ n), Nat.sub_sub_self (by omega : 1 ≤ n),
      Nat.choose_one_right]
  have havg : (∑ i, y i) / (n : ℝ) = 1 := hsum
  have heq_iff : (∑ i, x i) / (n : ℝ) = ∏ i, x i ↔
      (Finset.univ : Finset (Fin n)).esymmSum (n - 1) y =
        (Nat.choose n (n - 1) : ℝ) * ((∑ i, y i) / (n : ℝ)) ^ (n - 1) := by
    rw [esymmSum_univ_pred_eq_prod_mul_sum_inv (by omega) (fun i ↦ (hy i).ne'), hchoose, havg,
      one_pow, mul_one]
    have hy_prod : ∏ i, y i = (∏ i, x i)⁻¹ := by simp [y, Finset.prod_inv_distrib]
    have hy_sum : ∑ i, (y i)⁻¹ = ∑ i, x i := by simp [y]
    rw [hy_prod, hy_sum, div_eq_iff hn_pos.ne', inv_mul_eq_iff_eq_mul₀ hprod_pos.ne',
      eq_comm, mul_comm (∏ i, x i)]
  rw [heq_iff, Finset.esymmSum_univ_eq_choose_mul_avg_pow_iff (by omega) (by omega) hy]
  constructor
  · intro hconst i
    have hsum_y : ∑ j, y j = (n : ℝ) * y i := by
      rw [Finset.sum_congr rfl fun j _ ↦ hconst j i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hyi : y i = 1 := by
      rw [hsum_y, mul_div_cancel_left₀ _ hn_pos.ne'] at havg
      exact havg
    have : (x i)⁻¹ = 1 := hyi
    exact inv_eq_one.mp this
  · intro hone i j
    simp [y, hone i, hone j]

end SymmetricMean

/-! ### 2. Beta-product and `\Phi`-functional inequalities -/

section BetaAndPhi

/-- Common squared-reformulation identity linking `(∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)` and
`n ^ ((2 - n) / 2)` to the normalized variable `x i = (n * β i ^ 2)⁻¹`. -/
private lemma beta_sq_lhs_rhs {n : ℕ} (hn : 1 ≤ n) {β : Fin n → ℝ} (hβ : ∀ i, 0 < β i) :
    let x : Fin n → ℝ := fun i ↦ ((n : ℝ) * β i ^ 2)⁻¹
    ((∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)) ^ 2 =
      ((∑ i, x i) / (n : ℝ)) * ((n : ℝ) ^ 2 * (∏ i, β i) ^ 2) ∧
    ((n : ℝ) ^ ((2 - (n : ℝ)) / 2)) ^ 2 =
      (∏ i, x i) * ((n : ℝ) ^ 2 * (∏ i, β i) ^ 2) := by
  intro x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod_ne : (∏ i, β i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hβ i).ne'
  have hinv_sq_nonneg : 0 ≤ ∑ i, (β i ^ 2)⁻¹ :=
    Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have hlhs : ((∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)) ^ 2 =
      ((∑ i, x i) / (n : ℝ)) * ((n : ℝ) ^ 2 * (∏ i, β i) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hinv_sq_nonneg]
    have hsum_x : ∑ i, x i = (n : ℝ)⁻¹ * ∑ i, (β i ^ 2)⁻¹ := by
      simp only [x, mul_inv, ← Finset.mul_sum]
    rw [hsum_x]
    field_simp [hn_pos.ne']
  have hrhs : ((n : ℝ) ^ ((2 - (n : ℝ)) / 2)) ^ 2 =
      (∏ i, x i) * ((n : ℝ) ^ 2 * (∏ i, β i) ^ 2) := by
    have hpow2 : ((n : ℝ) ^ ((2 - (n : ℝ)) / 2)) ^ 2 = (n : ℝ) ^ (2 - (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1
      norm_num
    have hrpow : (n : ℝ) ^ (2 - (n : ℝ)) = (n : ℝ) ^ 2 / (n : ℝ) ^ n := by
      rw [Real.rpow_sub hn_pos, Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hprod_x : ∏ i, x i = ((n : ℝ) ^ n)⁻¹ * ((∏ i, β i) ^ 2)⁻¹ := by
      simp only [x, mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow,
        Finset.prod_inv_distrib, Finset.card_univ, Fintype.card_fin]
      rw [inv_pow, mul_comm]
    rw [hpow2, hrpow, hprod_x]
    field_simp [hn_pos.ne', hprod_ne]
  exact ⟨hlhs, hrhs⟩

/-- Scaling identity relating `(∏ i, lam i) * √(∑ i, (lam i ^ 2)⁻¹)` to `β i = lam i / 2`. -/
private lemma prod_mul_sqrt_sum_inv_sq_scale_two {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℝ) :
    (∏ i, lam i) * √(∑ i, (lam i ^ 2)⁻¹) =
      (2 : ℝ) ^ (n - 1) * ((∏ i, lam i / 2) * √(∑ i, ((lam i / 2) ^ 2)⁻¹)) := by
  have hprod : ∏ i, lam i = (2 : ℝ) ^ n * ∏ i, lam i / 2 := by
    calc
      ∏ i, lam i = ∏ i, (2 * (lam i / 2)) := Finset.prod_congr rfl fun i _ ↦ by ring
      _ = (2 : ℝ) ^ n * ∏ i, lam i / 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ i, (lam i ^ 2)⁻¹ = (2⁻¹ : ℝ) ^ 2 * ∑ i, ((lam i / 2) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hprod, hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hpow : (2 : ℝ) ^ n * (2⁻¹ : ℝ) = (2 : ℝ) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ]
  calc
    ((2 : ℝ) ^ n * ∏ i, lam i / 2) * (2⁻¹ * √(∑ i, ((lam i / 2) ^ 2)⁻¹)) =
        ((2 : ℝ) ^ n * 2⁻¹) * ((∏ i, lam i / 2) * √(∑ i, ((lam i / 2) ^ 2)⁻¹)) := by ring
    _ = (2 : ℝ) ^ (n - 1) * ((∏ i, lam i / 2) * √(∑ i, ((lam i / 2) ^ 2)⁻¹)) := by rw [hpow]

/-- Reciprocal-mean normalization for `x i = (n * β i ^ 2)⁻¹` when `∑ i, β i ^ 2 = 1`. -/
private lemma sum_inv_n_mul_sq_eq_one {n : ℕ} (hn : 1 ≤ n) {β : Fin n → ℝ}
    (hsum : ∑ i, β i ^ 2 = 1) :
    (∑ i, (((n : ℝ) * β i ^ 2)⁻¹)⁻¹) / (n : ℝ) = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum : ∑ i, (((n : ℝ) * β i ^ 2)⁻¹)⁻¹ = (n : ℝ) := by
    calc
      ∑ i, (((n : ℝ) * β i ^ 2)⁻¹)⁻¹ = ∑ i, (n : ℝ) * β i ^ 2 := by simp
      _ = (n : ℝ) * ∑ i, β i ^ 2 := by rw [← Finset.mul_sum]
      _ = (n : ℝ) := by rw [hsum, mul_one]
  rw [hnum, div_self hn_pos.ne']

/-- Half-scaling normalization for `lam / 2` when `∑ i, lam i ^ 2 = 4`. -/
private lemma sum_half_sq_eq_one {n : ℕ} {lam : Fin n → ℝ} (hsum : ∑ i, lam i ^ 2 = 4) :
    ∑ i, (lam i / 2) ^ 2 = 1 := by
  calc
    ∑ i, (lam i / 2) ^ 2 = (∑ i, lam i ^ 2) / 4 := by
      simp [div_pow, ← Finset.sum_div]
      norm_num
    _ = 1 := by rw [hsum]; norm_num

/-- For `n ≥ 1` and positive `β : Fin n → ℝ` with `∑ i, β i ^ 2 = 1`, we have
`(∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹) ≤ n ^ ((2 - n) / 2)`. -/
theorem prod_mul_sqrt_sum_inv_sq_le {n : ℕ} (hn : 1 ≤ n) {β : Fin n → ℝ}
    (hβ : ∀ i, 0 < β i) (hsum : ∑ i, β i ^ 2 = 1) :
    (∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹) ≤ (n : ℝ) ^ ((2 - (n : ℝ)) / 2) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hβ0 : β 0 = 1 := by
      have hsq : β 0 ^ 2 = 1 := by simpa using hsum
      nlinarith [hβ 0]
    simp [hβ0]
  · let x : Fin n → ℝ := fun i ↦ ((n : ℝ) * β i ^ 2)⁻¹
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hx : ∀ i, 0 < x i := fun i ↦ inv_pos.mpr (mul_pos hn_pos (sq_pos_of_pos (hβ i)))
    have hineq := sum_div_card_le_prod_of_sum_inv_eq hn2 hx (sum_inv_n_mul_sq_eq_one hn hsum)
    have hfactor_pos : 0 < (n : ℝ) ^ 2 * (∏ i, β i) ^ 2 :=
      mul_pos (sq_pos_of_pos hn_pos) (sq_pos_of_pos (Finset.prod_pos fun i _ ↦ hβ i))
    have hmul := mul_le_mul_of_nonneg_right hineq hfactor_pos.le
    obtain ⟨hlhs, hrhs⟩ := beta_sq_lhs_rhs hn hβ
    rw [← hlhs, ← hrhs] at hmul
    have hL : 0 ≤ (∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹) :=
      mul_nonneg (Finset.prod_pos fun i _ ↦ hβ i).le (Real.sqrt_nonneg _)
    have hR : 0 ≤ (n : ℝ) ^ ((2 - (n : ℝ)) / 2) := (Real.rpow_pos_of_pos hn_pos _).le
    exact (sq_le_sq₀ hL hR).mp hmul

/-- In dimension `n = 2`, for positive `β : Fin 2 → ℝ` with `∑ i, β i ^ 2 = 1`, we have
`(∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹) = 1`. -/
theorem prod_mul_sqrt_sum_inv_sq_fin_two {β : Fin 2 → ℝ} (hβ : ∀ i, 0 < β i)
    (hsum : ∑ i, β i ^ 2 = 1) : (∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹) = 1 := by
  let x : Fin 2 → ℝ := fun i ↦ ((2 : ℝ) * β i ^ 2)⁻¹
  have hx : ∀ i, 0 < x i := fun i ↦ inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos (hβ i)))
  have hsum_x : (∑ i, (x i)⁻¹) / 2 = 1 := by
    simpa [x] using sum_inv_n_mul_sq_eq_one (n := 2) (by omega) hsum
  have heq := sum_div_two_eq_prod hx hsum_x
  have hmul := congrArg (fun t ↦ t * (((2 : ℕ) : ℝ) ^ 2 * (∏ i, β i) ^ 2)) heq
  obtain ⟨hlhs, hrhs⟩ := beta_sq_lhs_rhs (n := 2) (by omega) hβ
  have hrhs1 : (((2 : ℕ) : ℝ) ^ ((2 - ((2 : ℕ) : ℝ)) / 2)) ^ 2 = 1 ^ 2 := by norm_num
  have hL : 0 ≤ (∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹) :=
    mul_nonneg (Finset.prod_pos fun i _ ↦ hβ i).le (Real.sqrt_nonneg _)
  have hsq : ((∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)) ^ 2 = 1 ^ 2 := by
    rw [hlhs, ← hrhs1, hrhs]
    simpa only [Nat.cast_ofNat] using hmul
  exact (sq_eq_sq₀ hL zero_le_one).mp hsq

/-- Equality characterization for `n ≥ 3`: for positive `β : Fin n → ℝ` with `∑ i, β i ^ 2 = 1`,
`(∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹) = n ^ ((2 - n) / 2)` if and only if `β i = 1 / √n` for
all `i`. -/
theorem prod_mul_sqrt_sum_inv_sq_eq_iff {n : ℕ} (hn : 3 ≤ n) {β : Fin n → ℝ}
    (hβ : ∀ i, 0 < β i) (hsum : ∑ i, β i ^ 2 = 1) :
    (∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹) = (n : ℝ) ^ ((2 - (n : ℝ)) / 2) ↔
      ∀ i, β i = 1 / √(n : ℝ) := by
  let x : Fin n → ℝ := fun i ↦ ((n : ℝ) * β i ^ 2)⁻¹
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx : ∀ i, 0 < x i := fun i ↦ inv_pos.mpr (mul_pos hn_pos (sq_pos_of_pos (hβ i)))
  have hL : 0 ≤ (∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹) :=
    mul_nonneg (Finset.prod_pos fun i _ ↦ hβ i).le (Real.sqrt_nonneg _)
  have hR : 0 ≤ (n : ℝ) ^ ((2 - (n : ℝ)) / 2) := (Real.rpow_pos_of_pos hn_pos _).le
  have hfactor_ne : ((n : ℝ) ^ 2 * (∏ i, β i) ^ 2) ≠ 0 :=
    (mul_pos (sq_pos_of_pos hn_pos) (sq_pos_of_pos (Finset.prod_pos fun i _ ↦ hβ i))).ne'
  obtain ⟨hlhs, hrhs⟩ := beta_sq_lhs_rhs (by omega) hβ
  rw [← sq_eq_sq₀ hL hR, hlhs, hrhs, mul_left_inj' hfactor_ne,
    sum_div_card_eq_prod_iff hn hx (sum_inv_n_mul_sq_eq_one (by omega) hsum)]
  refine forall_congr' fun i ↦ ?_
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  constructor
  · intro hxi
    have hsq : β i ^ 2 = (1 / √(n : ℝ)) ^ 2 := by
      have hinv : (n : ℝ) * β i ^ 2 = 1 := inv_eq_one.mp hxi
      rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
      exact eq_one_div_of_mul_eq_one_right hinv
    exact (sq_eq_sq₀ (hβ i).le (div_nonneg zero_le_one hsqrt_pos.le)).mp hsq
  · intro hβi
    have hsq : (n : ℝ) * β i ^ 2 = 1 := by
      rw [hβi, div_pow, one_pow, Real.sq_sqrt hn_pos.le, mul_one_div_cancel hn_pos.ne']
    rw [show x i = ((n : ℝ) * β i ^ 2)⁻¹ from rfl, hsq, inv_one]

/-- For `n ≥ 1` and positive `lam : Fin n → ℝ` with `∑ i, lam i ^ 2 = 4`, we have
`(∏ i, lam i) * √(∑ i, (lam i ^ 2)⁻¹) ≤ 2 ^ (n - 1) * n ^ ((2 - n) / 2)`. -/
theorem prod_mul_sqrt_sum_inv_sq_le_four {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hsum : ∑ i, lam i ^ 2 = 4) :
    (∏ i, lam i) * √(∑ i, (lam i ^ 2)⁻¹) ≤
      (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2) := by
  let β : Fin n → ℝ := fun i ↦ lam i / 2
  have hβ : ∀ i, 0 < β i := fun i ↦ half_pos (hlam i)
  rw [prod_mul_sqrt_sum_inv_sq_scale_two hn lam]
  exact mul_le_mul_of_nonneg_left
    (prod_mul_sqrt_sum_inv_sq_le hn hβ (sum_half_sq_eq_one hsum)) (by positivity)

/-- In dimension `n = 2`, for positive `lam : Fin 2 → ℝ` with `∑ i, lam i ^ 2 = 4`, we have
`(∏ i, lam i) * √(∑ i, (lam i ^ 2)⁻¹) = 2`. -/
theorem prod_mul_sqrt_sum_inv_sq_four_fin_two {lam : Fin 2 → ℝ} (hlam : ∀ i, 0 < lam i)
    (hsum : ∑ i, lam i ^ 2 = 4) : (∏ i, lam i) * √(∑ i, (lam i ^ 2)⁻¹) = 2 := by
  let β : Fin 2 → ℝ := fun i ↦ lam i / 2
  have hβ : ∀ i, 0 < β i := fun i ↦ half_pos (hlam i)
  rw [prod_mul_sqrt_sum_inv_sq_scale_two (n := 2) (by omega) lam,
    prod_mul_sqrt_sum_inv_sq_fin_two hβ (sum_half_sq_eq_one hsum)]
  norm_num

/-- Equality characterization for `n = 1` or `n ≥ 3`: for positive `lam : Fin n → ℝ` with
`∑ i, lam i ^ 2 = 4`, `(∏ i, lam i) * √(∑ i, (lam i ^ 2)⁻¹) = 2 ^ (n - 1) * n ^ ((2 - n) / 2)`
if and only if `lam i = 2 / √n` for all `i`. -/
theorem prod_mul_sqrt_sum_inv_sq_four_eq_iff {n : ℕ} (hn : n = 1 ∨ 3 ≤ n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hsum : ∑ i, lam i ^ 2 = 4) :
    (∏ i, lam i) * √(∑ i, (lam i ^ 2)⁻¹) =
        (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2) ↔
      ∀ i, lam i = 2 / √(n : ℝ) := by
  rcases hn with rfl | hn3
  · have hlam0 : lam 0 = 2 := by
      have hsq : lam 0 ^ 2 = 4 := by simpa using hsum
      nlinarith [hlam 0]
    simp [hlam0]
  · let β : Fin n → ℝ := fun i ↦ lam i / 2
    have hβ : ∀ i, 0 < β i := fun i ↦ half_pos (hlam i)
    rw [prod_mul_sqrt_sum_inv_sq_scale_two (by omega) lam,
      mul_right_inj' (by positivity : (2 : ℝ) ^ (n - 1) ≠ 0),
      prod_mul_sqrt_sum_inv_sq_eq_iff hn3 hβ (sum_half_sq_eq_one hsum)]
    refine forall_congr' fun i ↦ ?_
    have hdiv : 2 * (1 / √(n : ℝ)) = 2 / √(n : ℝ) := by ring
    constructor
    · intro h
      have h' : lam i / 2 = 1 / √(n : ℝ) := h
      linarith
    · intro h
      change lam i / 2 = 1 / √(n : ℝ)
      linarith

/-- For `n ≥ 2` and positive `β : Fin n → ℝ` with `∑ i, β i ^ 2 = 1`, we have
`(∏ i, β i) * ∑ i, (β i)⁻¹ ≤ n ^ ((3 - n) / 2)`. -/
theorem prod_mul_sum_inv_le_of_sum_sq_eq_one {n : ℕ} (hn : 2 ≤ n) {β : Fin n → ℝ}
    (hβ : ∀ i, 0 < β i) (hsum : ∑ i, β i ^ 2 = 1) :
    (∏ i, β i) * ∑ i, (β i)⁻¹ ≤ (n : ℝ) ^ ((3 - (n : ℝ)) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < ∏ i, β i := Finset.prod_pos fun i _ ↦ hβ i
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (β i)⁻¹)
  have hinner : ⟪u, v⟫ = ∑ i, (β i)⁻¹ := by
    simp [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct]
  have hnorm_u : ‖u‖ = √(n : ℝ) := by
    simp [u, EuclideanSpace.norm_eq]
  have hnorm_v : ‖v‖ = √(∑ i, (β i ^ 2)⁻¹) := by
    simp [v, EuclideanSpace.norm_eq, inv_pow, sq_abs]
  have hcs : ∑ i, (β i)⁻¹ ≤ √(n : ℝ) * √(∑ i, (β i ^ 2)⁻¹) := by
    simpa [hinner, hnorm_u, hnorm_v] using real_inner_le_norm u v
  have hstep1 : (∏ i, β i) * ∑ i, (β i)⁻¹ ≤ √(n : ℝ) * ((∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)) := by
    calc
      (∏ i, β i) * ∑ i, (β i)⁻¹ ≤ (∏ i, β i) * (√(n : ℝ) * √(∑ i, (β i ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left hcs hprod_pos.le
      _ = √(n : ℝ) * ((∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)) := by ring
  have hstep2 : √(n : ℝ) * ((∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)) ≤
      √(n : ℝ) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2) :=
    mul_le_mul_of_nonneg_left (prod_mul_sqrt_sum_inv_sq_le (by omega) hβ hsum) (Real.sqrt_nonneg _)
  have hpow : √(n : ℝ) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2) = (n : ℝ) ^ ((3 - (n : ℝ)) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    congr 1
    ring
  exact hstep1.trans (hstep2.trans_eq hpow)

/-- Equality characterization for `n ≥ 2`: for positive `β : Fin n → ℝ` with `∑ i, β i ^ 2 = 1`,
`(∏ i, β i) * ∑ i, (β i)⁻¹ = n ^ ((3 - n) / 2)` if and only if `β i = 1 / √n` for all `i`. -/
theorem prod_mul_sum_inv_eq_iff_of_sum_sq_eq_one {n : ℕ} (hn : 2 ≤ n) {β : Fin n → ℝ}
    (hβ : ∀ i, 0 < β i) (hsum : ∑ i, β i ^ 2 = 1) :
    (∏ i, β i) * ∑ i, (β i)⁻¹ = (n : ℝ) ^ ((3 - (n : ℝ)) / 2) ↔
      ∀ i, β i = 1 / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hprod_pos : 0 < ∏ i, β i := Finset.prod_pos fun i _ ↦ hβ i
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (β i)⁻¹)
  have hinner : ⟪u, v⟫ = ∑ i, (β i)⁻¹ := by
    simp [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct]
  have hnorm_u : ‖u‖ = √(n : ℝ) := by
    simp [u, EuclideanSpace.norm_eq]
  have hnorm_v : ‖v‖ = √(∑ i, (β i ^ 2)⁻¹) := by
    simp [v, EuclideanSpace.norm_eq, inv_pow, sq_abs]
  constructor
  · intro heq
    have hcs : ∑ i, (β i)⁻¹ ≤ √(n : ℝ) * √(∑ i, (β i ^ 2)⁻¹) := by
      simpa [hinner, hnorm_u, hnorm_v] using real_inner_le_norm u v
    have hstep1 : (∏ i, β i) * ∑ i, (β i)⁻¹ ≤
        √(n : ℝ) * ((∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)) := by
      calc
        (∏ i, β i) * ∑ i, (β i)⁻¹ ≤ (∏ i, β i) * (√(n : ℝ) * √(∑ i, (β i ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left hcs hprod_pos.le
        _ = √(n : ℝ) * ((∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)) := by ring
    have hstep2 : √(n : ℝ) * ((∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)) ≤
        (n : ℝ) ^ ((3 - (n : ℝ)) / 2) := by
      have hpow : √(n : ℝ) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2) = (n : ℝ) ^ ((3 - (n : ℝ)) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
        congr 1
        ring
      calc
        √(n : ℝ) * ((∏ i, β i) * √(∑ i, (β i ^ 2)⁻¹)) ≤
            √(n : ℝ) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_left (prod_mul_sqrt_sum_inv_sq_le (by omega) hβ hsum)
            (Real.sqrt_nonneg _)
        _ = (n : ℝ) ^ ((3 - (n : ℝ)) / 2) := hpow
    have hcs_eq_mul : (∏ i, β i) * ∑ i, (β i)⁻¹ =
        (∏ i, β i) * (√(n : ℝ) * √(∑ i, (β i ^ 2)⁻¹)) := by
      have h := le_antisymm hstep1 (by linarith [heq, hstep2])
      linarith
    have hcs_eq : ⟪u, v⟫ = ‖u‖ * ‖v‖ := by
      rw [hinner, hnorm_u, hnorm_v]
      exact mul_left_cancel₀ hprod_pos.ne' hcs_eq_mul
    have hvec := inner_eq_norm_mul_iff_real.mp hcs_eq
    have hcoord : ∀ i : Fin n, ‖v‖ = ‖u‖ * (β i)⁻¹ := fun i ↦ by
      have hi := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) hvec
      simpa [u, v] using hi
    have hnorm_v_pos : 0 < ‖v‖ := by
      let i₀ : Fin n := ⟨0, by omega⟩
      rw [hcoord i₀]
      exact mul_pos (hnorm_u ▸ hsqrt_pos) (inv_pos.mpr (hβ i₀))
    let c : ℝ := ‖u‖ / ‖v‖
    have hc_pos : 0 < c := div_pos (hnorm_u ▸ hsqrt_pos) hnorm_v_pos
    have hβ_const : ∀ i, β i = c := fun i ↦ by
      have hci := hcoord i
      dsimp [c]
      rw [eq_div_iff hnorm_v_pos.ne', mul_comm, hci, mul_assoc, inv_mul_cancel₀ (hβ i).ne', mul_one]
    have hc_sq : (n : ℝ) * c ^ 2 = 1 := by
      simpa [hβ_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        hsum
    have hc_eq : c = 1 / √(n : ℝ) := by
      have hsq : c ^ 2 = (1 / √(n : ℝ)) ^ 2 := by
        rw [eq_one_div_of_mul_eq_one_right hc_sq]
        rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
      exact (sq_eq_sq₀ hc_pos.le (div_nonneg zero_le_one hsqrt_pos.le)).mp hsq
    intro i
    rw [hβ_const i, hc_eq]
  · intro hconst
    have hprod : ∏ i, β i = (n : ℝ) ^ (-(n : ℝ) / 2) := by
      calc
        ∏ i, β i = (1 / √(n : ℝ)) ^ n := by
          simp [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (n : ℝ) := by
          rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, Real.rpow_natCast]
          congr 2
          norm_num
        _ = (n : ℝ) ^ (-(n : ℝ) / 2) := by
          rw [← Real.rpow_mul hn_pos.le]
          congr 1
          ring
    have hsum_inv : ∑ i, (β i)⁻¹ = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      calc
        ∑ i, (β i)⁻¹ = (n : ℝ) * √(n : ℝ) := by
          simp [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = (n : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          norm_num
    rw [hprod, hsum_inv, ← Real.rpow_add hn_pos]
    congr 1
    ring

end BetaAndPhi

/-! ### 3. Planar trace–determinant identity and `Fin 3` counterexample -/

section PlanarTraceDet

/-- For any `2 × 2` real positive definite matrix `A`, `A.det * A⁻¹.trace = A.trace`. -/
theorem det_mul_trace_inv_eq_trace_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    A.det * A⁻¹.trace = A.trace := by
  have hdet : IsUnit A.det := IsUnit.mk0 A.det hA.det_pos.ne'
  rw [Matrix.nonsing_inv_apply _ hdet, Matrix.trace_smul, smul_eq_mul]
  have hadj : A.adjugate.trace = A.trace := by
    rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp [add_comm]
  rw [← mul_assoc, hdet.mul_val_inv, one_mul, hadj]

/-- For any `2 × 2` real positive definite matrix `A`, `√(A.det) * √(A⁻¹.trace) = √(A.trace)`. -/
theorem sqrt_det_mul_sqrt_trace_inv_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    √(A.det) * √(A⁻¹.trace) = √(A.trace) := by
  rw [← Real.sqrt_mul hA.det_pos.le, det_mul_trace_inv_eq_trace_fin_two hA]

/-- The planar identity `A.det * A⁻¹.trace = A.trace` fails in dimension `3`: for
`A = (2 : ℝ) • 1 : Matrix (Fin 3) (Fin 3) ℝ`, `A` is positive definite while
`A.det * A⁻¹.trace ≠ A.trace`. -/
theorem fin_three_det_mul_trace_inv_ne_trace :
    let A : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
    A.PosDef ∧ A.det * A⁻¹.trace ≠ A.trace := by
  intro A
  have hsymm : A.IsHermitian := by
    ext i j
    simp [A, Matrix.one_apply, eq_comm]
  have hpos : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
    have hx_ne : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    have hsum_pos : 0 < ∑ i, x i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
        (by rcases hx_ne with ⟨i, hi⟩; exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩)
    have hdot : star x ⬝ᵥ (A.mulVec x) = 2 * ∑ i, x i ^ 2 := by
      simp only [A, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot]
    exact mul_pos (by norm_num) hsum_pos
  have hdet : A.det = 8 := by
    simp [A]
    norm_num
  have hinv : A⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    simp [A, smul_smul]
  have htr_inv : A⁻¹.trace = 3 / 2 := by
    rw [hinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have htr : A.trace = 6 := by
    simp [A, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  refine ⟨hpos, ?_⟩
  rw [hdet, htr_inv, htr]
  norm_num

end PlanarTraceDet

end Papers.arxiv_2510_16488
