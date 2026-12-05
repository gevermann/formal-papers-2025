module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16355.CountMixtures

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial Truncation, Moment Matching, and Likelihood Ratio (`lemma:haha`)

This module formalizes the likelihood-ratio analysis in Section 3.4 (`\label{sec:indist}`,
Lemma `\label{lemma:haha}`) of Deeparnab Chakrabarty, Xi Chen, Simeon Ristic, C. Seshadhri, and
Erik Waingarten, *Monotonicity Testing of High-Dimensional Distributions with Subcube Conditioning*
(`arXiv:2502.16355v1`), proved under standard Lean axioms.

## Main declarations

- `countMinHalf`, `countDevTwice`, `countSign`, `rademacher_count_pow_eq`: integer-exponent
  Rademacher binomial likelihood factorization for `c ≤ q`.
- `likPoly`, `likPolyTrunc`, `natDegree_likPolyTrunc_le`, `abs_likPoly_eval_sub_trunc_le`,
  `half_le_likPoly_eval`: reduced likelihood polynomial, degree-`ℓ` truncation, generating-function
  tail bound, and lower bound.
- `three_lt_log_of_le`, `one_le_momentDegreeParam_of_le`, `momentDegreeParam_le_log_of_le`:
  explicit parameter bounds for `momentDegreeParam n` when `27 ≤ n`.
- `abs_toProbDist_yesCountMixPMF_sub_noCountMixPMF_le`,
  `toProbDist_yesCountMixPMF_div_noCountMixPMF_mem_Icc`, `tvDistPMF_sampleMix_yes_no_le`:
  pointwise likelihood-ratio bound (Lemma `\label{lemma:haha}`) on `goodCountFinFinset` and
  `O(1 / n^3)` total-variation indistinguishability of the `yes` and `no` sample mixtures.

## Source correspondence

- `lower-bound.tex`.

## Formalization notes

None in this module (Lemma `\label{lemma:haha}` holds on the repaired high-probability count event
`goodCountFinFinset` formalized in `Papers.arxiv_2502_16355.CountMixtures`).
-/

public section

open scoped BigOperators Finset Polynomial

namespace Papers.arxiv_2502_16355

/-! ### 1. Integer-Exponent Rademacher Factorization and Truncation Tail Bounds -/

/-- Paired-factor exponent `min c (q - c)` in the integer-power Rademacher likelihood. -/
def countMinHalf (q c : ℕ) : ℕ := min c (q - c)

lemma countMinHalf_def (q c : ℕ) : countMinHalf q c = min c (q - c) := by rfl

/-- Unpaired-factor exponent `max c (q - c) - min c (q - c) = |2c - q|` in the Rademacher
likelihood. -/
def countDevTwice (q c : ℕ) : ℕ := max c (q - c) - min c (q - c)

lemma countDevTwice_def (q c : ℕ) :
    countDevTwice q c = max c (q - c) - min c (q - c) := by rfl

/-- Sign `σ ∈ {-1, 1}` of `c - q / 2` in the integer-power Rademacher likelihood. -/
def countSign (q c : ℕ) : ℝ := if q - c ≤ c then 1 else -1

lemma countSign_def (q c : ℕ) : countSign q c = if q - c ≤ c then 1 else -1 := by rfl

lemma countMinHalf_le {q c : ℕ} (hc : c ≤ q) : countMinHalf q c ≤ q :=
  (min_le_left c (q - c)).trans hc

lemma coe_countDevTwice_eq {q c : ℕ} (hc : c ≤ q) :
    (countDevTwice q c : ℝ) = 2 * |(c : ℝ) - (q : ℝ) / 2| := by
  rw [countDevTwice_def]
  by_cases h : q - c ≤ c
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub (by omega), Nat.cast_sub hc,
      abs_of_nonneg (by have : (q : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast (by omega : q ≤ 2 * c)
                        linarith)]
    ring
  · push Not at h
    rw [max_eq_right h.le, min_eq_left h.le, Nat.cast_sub (by omega), Nat.cast_sub hc,
      abs_of_neg (by have : 2 * (c : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 * c < q)
                     linarith)]
    ring

lemma abs_countSign (q c : ℕ) : |countSign q c| = 1 := by
  rw [countSign_def]; split_ifs <;> norm_num

/-- **Exact integer-exponent Rademacher likelihood factorization** for all `c ≤ q` and `μ : ℝ`. -/
theorem rademacher_count_pow_eq {q c : ℕ} (hc : c ≤ q) (μ : ℝ) :
    ((1 + μ) / 2) ^ c * ((1 - μ) / 2) ^ (q - c) =
      (1 / 2 : ℝ) ^ q *
        ((1 - μ ^ 2) ^ countMinHalf q c * (1 + countSign q c * μ) ^ countDevTwice q c) := by
  have hhalf : ((1 + μ) / 2) ^ c * ((1 - μ) / 2) ^ (q - c) =
      (1 / 2 : ℝ) ^ q * ((1 + μ) ^ c * (1 - μ) ^ (q - c)) := by
    rw [div_pow, div_pow, one_div, inv_pow,
      show (2 : ℝ) ^ q = (2 : ℝ) ^ c * (2 : ℝ) ^ (q - c) by
        rw [← pow_add, Nat.add_sub_of_le hc]]
    field_simp
  rw [hhalf]; congr 1; rw [countMinHalf_def, countDevTwice_def, countSign_def]
  split_ifs with h
  · rw [max_eq_left h, min_eq_right h, one_mul]
    rw [show (1 + μ) ^ c = (1 + μ) ^ (q - c) * (1 + μ) ^ (c - (q - c)) by
      rw [← pow_add, Nat.add_sub_of_le h]]
    calc
      (1 + μ) ^ (q - c) * (1 + μ) ^ (c - (q - c)) * (1 - μ) ^ (q - c)
          = ((1 + μ) * (1 - μ)) ^ (q - c) * (1 + μ) ^ (c - (q - c)) := by rw [mul_pow]; ring
      _ = (1 - μ ^ 2) ^ (q - c) * (1 + μ) ^ (c - (q - c)) := by congr 1; ring
  · push Not at h
    rw [max_eq_right h.le, min_eq_left h.le]
    rw [show (1 - μ) ^ (q - c) = (1 - μ) ^ c * (1 - μ) ^ (q - c - c) by
      rw [← pow_add, Nat.add_sub_of_le h.le]]
    calc
      (1 + μ) ^ c * ((1 - μ) ^ c * (1 - μ) ^ (q - c - c))
          = ((1 + μ) * (1 - μ)) ^ c * (1 - μ) ^ (q - c - c) := by rw [mul_pow]; ring
      _ = (1 - μ ^ 2) ^ c * (1 + (-1) * μ) ^ (q - c - c) := by congr 1 <;> ring_nf

/-- Polynomial `(1 - X^2)^m * (1 + σ * X)^k` representing the reduced Rademacher likelihood. -/
noncomputable def likPoly (m k : ℕ) (σ : ℝ) : ℝ[X] :=
  (1 - Polynomial.X ^ 2) ^ m * (1 + Polynomial.C σ * Polynomial.X) ^ k

lemma likPoly_def (m k : ℕ) (σ : ℝ) :
    likPoly m k σ = (1 - Polynomial.X ^ 2) ^ m * (1 + Polynomial.C σ * Polynomial.X) ^ k := by rfl

@[simp, grind =] lemma eval_likPoly (m k : ℕ) (σ μ : ℝ) :
    (likPoly m k σ).eval μ = (1 - μ ^ 2) ^ m * (1 + σ * μ) ^ k := by simp [likPoly]

/-- Degree-`ℓ` Taylor/coefficient truncation of `likPoly m k σ`. -/
noncomputable def likPolyTrunc (m k ℓ : ℕ) (σ : ℝ) : ℝ[X] :=
  ∑ t ∈ Finset.range (ℓ + 1), Polynomial.monomial t ((likPoly m k σ).coeff t)

lemma likPolyTrunc_def (m k ℓ : ℕ) (σ : ℝ) :
    likPolyTrunc m k ℓ σ =
      ∑ t ∈ Finset.range (ℓ + 1), Polynomial.monomial t ((likPoly m k σ).coeff t) := by rfl

lemma natDegree_likPolyTrunc_le (m k ℓ : ℕ) (σ : ℝ) :
    (likPolyTrunc m k ℓ σ).natDegree ≤ ℓ := by
  rw [likPolyTrunc_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le ℓ, fun t ht ↦
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))⟩

@[simp] lemma eval_likPolyTrunc (m k ℓ : ℕ) (σ μ : ℝ) :
    (likPolyTrunc m k ℓ σ).eval μ =
      ∑ t ∈ Finset.range (ℓ + 1), (likPoly m k σ).coeff t * μ ^ t := by
  rw [likPolyTrunc_def]
  change (Polynomial.evalRingHom μ)
      (∑ t ∈ Finset.range (ℓ + 1), Polynomial.monomial t ((likPoly m k σ).coeff t)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ Polynomial.eval_monomial

private noncomputable def majLikPoly (m k : ℕ) : ℝ[X] :=
  (1 + Polynomial.X ^ 2) ^ m * (1 + Polynomial.X) ^ k

private def IsCoeffAbsLe (P Q : ℝ[X]) : Prop := ∀ t : ℕ, |P.coeff t| ≤ Q.coeff t

private lemma isCoeffAbsLe_add {P₁ Q₁ P₂ Q₂ : ℝ[X]} (h₁ : IsCoeffAbsLe P₁ Q₁)
    (h₂ : IsCoeffAbsLe P₂ Q₂) : IsCoeffAbsLe (P₁ + P₂) (Q₁ + Q₂) := fun t ↦ by
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (h₁ t) (h₂ t))

private lemma isCoeffAbsLe_sub {P₁ Q₁ P₂ Q₂ : ℝ[X]} (h₁ : IsCoeffAbsLe P₁ Q₁)
    (h₂ : IsCoeffAbsLe P₂ Q₂) : IsCoeffAbsLe (P₁ - P₂) (Q₁ + Q₂) := fun t ↦ by
  rw [Polynomial.coeff_sub, Polynomial.coeff_add]
  exact (abs_sub _ _).trans (add_le_add (h₁ t) (h₂ t))

private lemma isCoeffAbsLe_mul {P₁ Q₁ P₂ Q₂ : ℝ[X]} (h₁ : IsCoeffAbsLe P₁ Q₁)
    (h₂ : IsCoeffAbsLe P₂ Q₂) : IsCoeffAbsLe (P₁ * P₂) (Q₁ * Q₂) := fun t ↦ by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (h₁ ij.1) (h₂ ij.2) (abs_nonneg _) ((abs_nonneg _).trans (h₁ ij.1))

private lemma isCoeffAbsLe_pow {P Q : ℝ[X]} (h : IsCoeffAbsLe P Q) (d : ℕ) :
    IsCoeffAbsLe (P ^ d) (Q ^ d) := by
  induction d with
  | zero => intro t; simp only [pow_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
  | succ d ih => rw [pow_succ, pow_succ]; exact isCoeffAbsLe_mul ih h

private lemma isCoeffAbsLe_likPoly_majLikPoly (m k : ℕ) {σ : ℝ} (hσ : |σ| ≤ 1) :
    IsCoeffAbsLe (likPoly m k σ) (majLikPoly m k) := by
  refine isCoeffAbsLe_mul (isCoeffAbsLe_pow (isCoeffAbsLe_sub ?_ ?_) m)
    (isCoeffAbsLe_pow (isCoeffAbsLe_add ?_ ?_) k)
  · intro t; rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  · intro t; rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num
  · intro t; rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  · intro t; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; split_ifs <;> simp [hσ]

/-- Generating-function tail bound for degree-`ℓ` truncation of `likPoly m k σ`. -/
theorem abs_likPoly_eval_sub_trunc_le (m k ℓ : ℕ) {σ μ α r : ℝ} (hσ : |σ| ≤ 1)
    (hμ : |μ| ≤ α) (hr_pos : 0 < r) (hαr : α ≤ r) :
    |(likPoly m k σ).eval μ - (likPolyTrunc m k ℓ σ).eval μ| ≤
      (α / r) ^ (ℓ + 1) * ((1 + r ^ 2) ^ m * (1 + r) ^ k) := by
  have hα_nn : 0 ≤ α := (abs_nonneg μ).trans hμ
  let P := likPoly m k σ; let Q := majLikPoly m k; let D := max P.natDegree Q.natDegree
  have hP_eval : P.eval μ = ∑ t ∈ Finset.range (D + 1), P.coeff t * μ ^ t :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left _ _)) μ
  have hQ_eval : Q.eval r = ∑ t ∈ Finset.range (D + 1), Q.coeff t * r ^ t :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right _ _)) r
  have hcoeff := isCoeffAbsLe_likPoly_majLikPoly m k hσ
  have hQ_nn : ∀ t : ℕ, 0 ≤ Q.coeff t := fun t ↦ (abs_nonneg _).trans (hcoeff t)
  by_cases hD : D ≤ ℓ
  · have hdiff : P.eval μ - (likPolyTrunc m k ℓ σ).eval μ = 0 := by
      rw [hP_eval, eval_likPolyTrunc,
        ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD))]
      · ring
      · intro t _ hnot
        have hDt : D < t := by simpa [Finset.mem_range] using hnot
        have hgt : P.natDegree < t := (le_max_left _ _).trans_lt hDt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    rw [hdiff, abs_zero, show (1 + r ^ 2) ^ m * (1 + r) ^ k = Q.eval r by simp [Q, majLikPoly],
      hQ_eval]
    exact mul_nonneg (pow_nonneg (div_nonneg hα_nn hr_pos.le) _)
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hQ_nn t) (pow_nonneg hr_pos.le t))
  · push Not at hD
    have hsplit : P.eval μ - (likPolyTrunc m k ℓ σ).eval μ =
        ∑ t ∈ Finset.Ico (ℓ + 1) (D + 1), P.coeff t * μ ^ t := by
      rw [hP_eval, eval_likPolyTrunc]
      have hunion : Finset.range (D + 1) =
          Finset.range (ℓ + 1) ∪ Finset.Ico (ℓ + 1) (D + 1) := by
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (ℓ + 1)) (Finset.Ico (ℓ + 1) (D + 1)) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2; omega
      rw [hunion, Finset.sum_union hdisj]; ring
    have hαr_le1 : α / r ≤ 1 := (div_le_one hr_pos).mpr hαr
    calc
      |P.eval μ - (likPolyTrunc m k ℓ σ).eval μ|
          = |∑ t ∈ Finset.Ico (ℓ + 1) (D + 1), P.coeff t * μ ^ t| := by rw [hsplit]
      _ ≤ ∑ t ∈ Finset.Ico (ℓ + 1) (D + 1), |P.coeff t * μ ^ t| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Ico (ℓ + 1) (D + 1), Q.coeff t * α ^ t :=
            Finset.sum_le_sum fun t _ ↦ by
              rw [abs_mul, abs_pow]
              exact mul_le_mul (hcoeff t) (pow_le_pow_left₀ (abs_nonneg μ) hμ t)
                (pow_nonneg (abs_nonneg μ) t) (hQ_nn t)
      _ ≤ ∑ t ∈ Finset.Ico (ℓ + 1) (D + 1), (α / r) ^ (ℓ + 1) * (Q.coeff t * r ^ t) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hpow_le : (α / r) ^ t ≤ (α / r) ^ (ℓ + 1) :=
              pow_le_pow_of_le_one (div_nonneg hα_nn hr_pos.le) hαr_le1 (Finset.mem_Ico.mp ht).1
            have hα_eq : α ^ t = (α / r) ^ t * r ^ t := by
              rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero t hr_pos.ne')]
            calc
              Q.coeff t * α ^ t = Q.coeff t * ((α / r) ^ t * r ^ t) := by rw [hα_eq]
              _ ≤ Q.coeff t * ((α / r) ^ (ℓ + 1) * r ^ t) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hr_pos.le t)) (hQ_nn t)
              _ = (α / r) ^ (ℓ + 1) * (Q.coeff t * r ^ t) := by ring
      _ = (α / r) ^ (ℓ + 1) * ∑ t ∈ Finset.Ico (ℓ + 1) (D + 1), Q.coeff t * r ^ t :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (α / r) ^ (ℓ + 1) * ∑ t ∈ Finset.range (D + 1), Q.coeff t * r ^ t :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun _ ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
                fun t _ _ ↦ mul_nonneg (hQ_nn t) (pow_nonneg hr_pos.le t))
              (pow_nonneg (div_nonneg hα_nn hr_pos.le) _)
      _ = (α / r) ^ (ℓ + 1) * ((1 + r ^ 2) ^ m * (1 + r) ^ k) := by
            rw [← hQ_eval]; simp [Q, majLikPoly]

private lemma one_add_mul_le_pow_of_neg_one_le {y : ℝ} (hy : -1 ≤ y) (k : ℕ) :
    1 + (k : ℝ) * y ≤ (1 + y) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 1 + ((k + 1 : ℕ) : ℝ) * y ≤ (1 + (k : ℝ) * y) * (1 + y) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg y]
    exact hstep.trans ((mul_le_mul_of_nonneg_right ih (by linarith)).trans_eq (pow_succ _ k).symm)

private lemma one_sub_mul_le_pow_of_le_one {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  simpa [sub_eq_add_neg, mul_neg] using
    one_add_mul_le_pow_of_neg_one_le (y := -x) (by linarith) m

/-- Lower bound `1 / 2 ≤ (likPoly m k σ).eval μ` when `m ≤ q` and `q * α^2 + k * α ≤ 1 / 4`. -/
theorem half_le_likPoly_eval {m k q : ℕ} {σ μ α : ℝ} (hm : m ≤ q) (hσ : |σ| ≤ 1)
    (hμ : |μ| ≤ α) (hα2 : α ≤ 1) (hsmall : (q : ℝ) * α ^ 2 + (k : ℝ) * α ≤ 1 / 4) :
    1 / 2 ≤ (likPoly m k σ).eval μ := by
  have hα_nn : 0 ≤ α := (abs_nonneg μ).trans hμ
  have hμ_sq : μ ^ 2 ≤ α ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg μ) hμ 2
  have h1 : 3 / 4 ≤ (1 - μ ^ 2) ^ m := by
    have hle1 : μ ^ 2 ≤ 1 := hμ_sq.trans (pow_le_one₀ hα_nn hα2)
    have hbern := one_sub_mul_le_pow_of_le_one hle1 m
    have hm_le : (m : ℝ) * μ ^ 2 ≤ (q : ℝ) * α ^ 2 :=
      mul_le_mul (by exact_mod_cast hm) hμ_sq (sq_nonneg μ) (Nat.cast_nonneg q)
    have hk_nn : 0 ≤ (k : ℝ) * α := by positivity
    linarith
  have h2 : 3 / 4 ≤ (1 + σ * μ) ^ k := by
    have habs : |σ * μ| ≤ α := by
      rw [abs_mul]; exact (mul_le_mul hσ hμ (abs_nonneg μ) zero_le_one).trans_eq (one_mul α)
    have hbern := one_add_mul_le_pow_of_neg_one_le (y := σ * μ) (by linarith [(abs_le.mp habs).1]) k
    have hk_le : -(k : ℝ) * α ≤ (k : ℝ) * (σ * μ) := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp habs).1 (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have hq_nn : 0 ≤ (q : ℝ) * α ^ 2 := by positivity
    linarith
  rw [eval_likPoly]; nlinarith

/-! ### 2. Parameter Bounds and Likelihood-Ratio Indistinguishability (`lemma:haha`) -/

/-- For `27 ≤ n`, `3 < log n`. -/
lemma three_lt_log_of_le {n : ℕ} (hn : 27 ≤ n) : 3 < Real.log (n : ℝ) := by
  have hexp3 : Real.exp 3 < (n : ℝ) := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp 1) ^ 3 < 3 ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by omega)
    have hn27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (Real.log_exp 3).symm.trans_lt (Real.log_lt_log (Real.exp_pos 3) hexp3)

/-- For `27 ≤ n`, `1 ≤ momentDegreeParam n`. -/
lemma one_le_momentDegreeParam_of_le {n : ℕ} (hn : 27 ≤ n) : 1 ≤ momentDegreeParam n := by
  have hlog := three_lt_log_of_le hn
  have hll : 1 < Real.log (Real.log (n : ℝ)) :=
    (Real.log_exp 1).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans hlog))
  have hlt : Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans_lt (by linarith)
  rw [momentDegreeParam_def, Nat.one_le_iff_ne_zero]
  exact (Nat.floor_pos.mpr ((one_le_div (by linarith)).mpr hlt.le)).ne'

/-- For `27 ≤ n`, `(momentDegreeParam n : ℝ) ≤ log n`. -/
lemma momentDegreeParam_le_log_of_le {n : ℕ} (hn : 27 ≤ n) :
    (momentDegreeParam n : ℝ) ≤ Real.log (n : ℝ) := by
  have hlog := three_lt_log_of_le hn
  have hll : 1 < Real.log (Real.log (n : ℝ)) :=
    (Real.log_exp 1).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans hlog))
  rw [momentDegreeParam_def]
  exact (Nat.floor_le (div_nonneg (by linarith) (by linarith))).trans
    (div_le_self (by linarith) hll.le)

private lemma inv_log_pow_le_inv_pow_of_le {n : ℕ} (hn : 27 ≤ n) :
    (1 / (Real.log (n : ℝ)) ^ 12) ^ (momentDegreeParam n + 1) ≤ 1 / (n : ℝ) ^ 12 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog := three_lt_log_of_le hn
  have hll : 1 < Real.log (Real.log (n : ℝ)) :=
    (Real.log_exp 1).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans hlog))
  have hfloor : Real.log (n : ℝ) <
      ((momentDegreeParam n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) := by
    rw [momentDegreeParam_def]; exact (div_lt_iff₀ (by linarith)).mp (Nat.lt_floor_add_one _)
  rw [div_pow, one_pow]; refine one_div_le_one_div_of_le (pow_pos hn_pos 12) ?_
  have hn12 : (n : ℝ) ^ 12 = Real.exp (12 * Real.log (n : ℝ)) := by
    have h := Real.exp_nat_mul (Real.log (n : ℝ)) 12
    rw [Real.exp_log hn_pos] at h; simpa using h.symm
  have hlog12 : ((Real.log (n : ℝ)) ^ 12) ^ (momentDegreeParam n + 1) =
      Real.exp (((12 * (momentDegreeParam n + 1) : ℕ) : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [← pow_mul]
    have h := Real.exp_nat_mul (Real.log (Real.log (n : ℝ))) (12 * (momentDegreeParam n + 1))
    rw [Real.exp_log (by linarith)] at h; exact h.symm
  rw [hn12, hlog12]; exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

private lemma lik_scale_bounds {n q m k : ℕ} (hn : 27 ≤ n) (hm : m ≤ q) {α β : ℝ}
    (hβ_pos : 0 < β) (hβ_small : β * (Real.log n) ^ 15 ≤ Real.sqrt n / 8)
    (hq : (q : ℝ) ≤ (n : ℝ) / (64 * β ^ 2 * (Real.log n) ^ 32))
    (hα_nn : 0 ≤ α) (hα_le : α ≤ β * (Real.log n) ^ 3 / Real.sqrt n)
    (hk_le : (k : ℝ) ≤ (q : ℝ) * α + 2 * Real.sqrt q * Real.log n) :
    let r : ℝ := 1 / (Real.sqrt q + (k : ℝ) + 1)
    α ≤ r ∧ α / r ≤ 1 / (Real.log n) ^ 12 ∧ α ≤ 1 ∧
      (q : ℝ) * α ^ 2 + (k : ℝ) * α ≤ 1 / 4 ∧ (1 + r ^ 2) ^ m * (1 + r) ^ k ≤ 9 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog : 3 < Real.log (n : ℝ) := three_lt_log_of_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsqrtq_le : Real.sqrt q ≤ Real.sqrt n / (8 * β * (Real.log n) ^ 16) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hn_pos.le]; exact hq.trans_eq (by ring)
  have hlog12_le13 : (Real.log n) ^ 12 ≤ (Real.log n) ^ 13 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hlog12_le26 : (Real.log n) ^ 12 ≤ (Real.log n) ^ 26 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hαq : α * Real.sqrt q ≤
      (β * (Real.log n) ^ 3 / Real.sqrt n) * (Real.sqrt n / (8 * β * (Real.log n) ^ 16)) :=
    mul_le_mul hα_le hsqrtq_le (Real.sqrt_nonneg q) (by positivity)
  have ht1 : α * Real.sqrt q ≤ (1 / 8) / (Real.log n) ^ 12 := by
    calc α * Real.sqrt q ≤ (β * (Real.log n) ^ 3 / Real.sqrt n) *
          (Real.sqrt n / (8 * β * (Real.log n) ^ 16)) := hαq
      _ = 1 / (8 * (Real.log n) ^ 13) := by field_simp [hsqrt_pos.ne', hβ_pos.ne', hlog_pos.ne']
      _ ≤ (1 / 8) / (Real.log n) ^ 12 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have ht2 : (q : ℝ) * α ^ 2 ≤ (1 / 64) / (Real.log n) ^ 12 := by
    have hα_sq : α ^ 2 ≤ (β * (Real.log n) ^ 3 / Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ hα_nn hα_le 2
    calc (q : ℝ) * α ^ 2 ≤ ((n : ℝ) / (64 * β ^ 2 * (Real.log n) ^ 32)) *
          (β * (Real.log n) ^ 3 / Real.sqrt n) ^ 2 :=
        mul_le_mul hq hα_sq (sq_nonneg α) (by positivity)
      _ = 1 / (64 * (Real.log n) ^ 26) := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne', hβ_pos.ne', hlog_pos.ne']
      _ ≤ (1 / 64) / (Real.log n) ^ 12 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have ht3 : 2 * α * Real.sqrt q * Real.log n ≤ (2 / 8) / (Real.log n) ^ 12 := by
    calc 2 * α * Real.sqrt q * Real.log n = 2 * (α * Real.sqrt q) * Real.log n := by ring
      _ ≤ 2 * ((β * (Real.log n) ^ 3 / Real.sqrt n) *
            (Real.sqrt n / (8 * β * (Real.log n) ^ 16))) * Real.log n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαq (by norm_num)) hlog_pos.le
      _ = (2 / 8) / (Real.log n) ^ 12 := by field_simp [hsqrt_pos.ne', hβ_pos.ne', hlog_pos.ne']
  have ht4 : α ≤ (1 / 8) / (Real.log n) ^ 12 := by
    refine hα_le.trans ?_; rw [div_le_div_iff₀ hsqrt_pos (by positivity)]
    have hid : β * (Real.log n) ^ 3 * (8 * (Real.log n) ^ 12) =
        8 * (β * (Real.log n) ^ 15) := by ring
    linarith
  have hsum_terms : α * (Real.sqrt q + (k : ℝ) + 1) ≤ 1 / (Real.log n) ^ 12 := by
    have hmul : α * (Real.sqrt q + (k : ℝ) + 1) ≤
        α * Real.sqrt q + (q : ℝ) * α ^ 2 + 2 * α * Real.sqrt q * Real.log n + α := by
      have := mul_le_mul_of_nonneg_left hk_le hα_nn
      linarith [show α * ((q : ℝ) * α + 2 * Real.sqrt q * Real.log n) =
        (q : ℝ) * α ^ 2 + 2 * α * Real.sqrt q * Real.log n by ring]
    have hdiv_sum : (1 / 8) / (Real.log n) ^ 12 + (1 / 64) / (Real.log n) ^ 12 +
        (2 / 8) / (Real.log n) ^ 12 + (1 / 8) / (Real.log n) ^ 12 ≤ 1 / (Real.log n) ^ 12 := by
      rw [← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hlog12_gt : (4096 : ℝ) < (Real.log n) ^ 12 := by
    have hpow : (3 : ℝ) ^ 12 < (Real.log n) ^ 12 := pow_lt_pow_left₀ hlog (by norm_num) (by omega)
    linarith [show (4096 : ℝ) < (3 : ℝ) ^ 12 by norm_num]
  have hprod_le : α * (Real.sqrt q + (k : ℝ) + 1) ≤ 1 / 4 :=
    hsum_terms.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hα_le1 : α ≤ 1 := by
    have h1 : 1 ≤ Real.sqrt q + (k : ℝ) + 1 := by
      linarith [Real.sqrt_nonneg q, Nat.cast_nonneg (α := ℝ) k]
    exact ((mul_one α).symm.trans_le (mul_le_mul_of_nonneg_left h1 hα_nn)).trans
      (hprod_le.trans (by norm_num))
  have hsmall : (q : ℝ) * α ^ 2 + (k : ℝ) * α ≤ 1 / 4 := by
    have hka : (k : ℝ) * α ≤ α * (Real.sqrt q + (k : ℝ) + 1) := by
      rw [mul_comm (k : ℝ) α]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg q]) hα_nn
    have hq_le : (q : ℝ) * α ^ 2 ≤ 1 / 64 :=
      ht2.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hka_le : (k : ℝ) * α ≤ 1 / (Real.log n) ^ 12 := hka.trans hsum_terms
    have hinv : 1 / (Real.log n) ^ 12 ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let r : ℝ := 1 / (Real.sqrt q + (k : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hαr : α ≤ r := by
    dsimp only [r]; rw [le_div_iff₀ (by positivity)]; exact hprod_le.trans (by norm_num)
  have hα_div_r : α / r ≤ 1 / (Real.log n) ^ 12 := by
    dsimp only [r]; rw [one_div, div_inv_eq_mul]; exact hsum_terms
  have hmaj_le9 : (1 + r ^ 2) ^ m * (1 + r) ^ k ≤ 9 := by
    have hm_exp : (1 + r ^ 2) ^ m ≤ Real.exp 1 := by
      calc (1 + r ^ 2) ^ m ≤ (Real.exp (r ^ 2)) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (r ^ 2)]) m
        _ = Real.exp ((m : ℝ) * r ^ 2) := (Real.exp_nat_mul (r ^ 2) m).symm
        _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          have hm_q : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm
          have hden : (q : ℝ) + 1 ≤ (Real.sqrt q + (k : ℝ) + 1) ^ 2 := by
            nlinarith [Real.sqrt_nonneg q, Real.sq_sqrt (Nat.cast_nonneg q),
              Nat.cast_nonneg (α := ℝ) k]
          dsimp only [r]; rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]; linarith
    have hk_exp : (1 + r) ^ k ≤ Real.exp 1 := by
      calc (1 + r) ^ k ≤ (Real.exp r) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) k
        _ = Real.exp ((k : ℝ) * r) := (Real.exp_nat_mul r k).symm
        _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          dsimp only [r]; rw [mul_one_div, div_le_one (by positivity)]
          linarith [Real.sqrt_nonneg q]
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    exact (mul_le_mul hm_exp hk_exp (by positivity) (Real.exp_pos 1).le).trans
      (by nlinarith [Real.exp_pos 1])
  exact ⟨hαr, hα_div_r, hα_le1, hsmall, hmaj_le9⟩

private lemma abs_sum_probDist_mul_sub_le {α : Type*} [Fintype α] (Q : PMF α) (f g : α → ℝ)
    {ε : ℝ} (hfg : ∀ a : α, |f a - g a| ≤ ε) :
    |∑ a : α, Q.toProbDist a * f a - ∑ a : α, Q.toProbDist a * g a| ≤ ε := by
  rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : α, |Q.toProbDist a * f a - Q.toProbDist a * g a|
      = ∑ a : α, Q.toProbDist a * |f a - g a| := Finset.sum_congr rfl fun a _ ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg (Q.toProbDist_nonneg a)]
    _ ≤ ∑ a : α, Q.toProbDist a * ε :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hfg a) (Q.toProbDist_nonneg a)
    _ = ε := by rw [← Finset.sum_mul, Q.isProbDist_toProbDist.sum_eq_one, one_mul]

private lemma coord_lik_bounds {n ℓ q : ℕ} (hn : 27 ≤ n) (hℓ : ℓ = momentDegreeParam n)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_small : β * (Real.log n) ^ 15 ≤ Real.sqrt n / 8)
    (hq : (q : ℝ) ≤ (n : ℝ) / (64 * β ^ 2 * (Real.log n) ^ 32))
    {s : ℝ} (hs_eq : s = β / Real.sqrt n) (hs0 : 0 ≤ s) {ci : ℕ} (hci_le : ci ≤ q)
    (hci_good : |(ci : ℝ) - (q : ℝ) / 2| ≤
      (q : ℝ) * (s * (ℓ : ℝ) ^ 3) / 2 + Real.sqrt q * Real.log n) :
    let m := countMinHalf q ci; let k := countDevTwice q ci; let σ := countSign q ci
    1 / 2 ≤ (∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
        (likPoly m k σ).eval (scaledBiasMean ℓ s a)) ∧
      |(∑ a : Fin (ℓ + 2), (biasYesIdxPMF ℓ).toProbDist a *
          (likPoly m k σ).eval (scaledBiasMean ℓ s a)) -
        (∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
          (likPoly m k σ).eval (scaledBiasMean ℓ s a))| ≤ 2 / (n : ℝ) ^ 11 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ one_le_momentDegreeParam_of_le hn
  have hℓ_le : (ℓ : ℝ) ≤ Real.log (n : ℝ) := hℓ ▸ momentDegreeParam_le_log_of_le hn
  let α : ℝ := s * (ℓ : ℝ) ^ 3
  have hα_nn : 0 ≤ α := by positivity
  have hα_le : α ≤ β * (Real.log n) ^ 3 / Real.sqrt n := by
    dsimp only [α]; rw [hs_eq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hℓ_le 3) hβ_pos.le)
      hsqrt_pos.le
  let m := countMinHalf q ci; let k := countDevTwice q ci; let σ := countSign q ci
  have hk_le : (k : ℝ) ≤ (q : ℝ) * α + 2 * Real.sqrt q * Real.log n := by
    dsimp only [k]; rw [coe_countDevTwice_eq hci_le]; linarith
  have ⟨hαr, hα_div_r, hα_le1, hsmall, hmaj_le9⟩ :=
    lik_scale_bounds hn (countMinHalf_le hci_le) hβ_pos hβ_small hq hα_nn hα_le hk_le
  let r : ℝ := 1 / (Real.sqrt q + (k : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hmean_abs : ∀ a : Fin (ℓ + 2), |scaledBiasMean ℓ s a| ≤ α := fun a ↦ by
    rw [scaledBiasMean_apply, abs_mul, abs_of_nonneg hs0]
    have hlo : (-1 : ℝ) ≤ (biasIdxVal ℓ a : ℝ) := by exact_mod_cast neg_one_le_biasIdxVal ℓ a
    have hhi : (biasIdxVal ℓ a : ℝ) ≤ (ℓ : ℝ) ^ 3 := by exact_mod_cast biasIdxVal_le_cube ℓ a
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hℓ1)
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, hhi⟩) hs0
  refine ⟨?_, ?_⟩
  · calc (1 / 2 : ℝ) = ∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a * (1 / 2) := by
          rw [← Finset.sum_mul, (biasNoIdxPMF ℓ).isProbDist_toProbDist.sum_eq_one, one_mul]
      _ ≤ ∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
            (likPoly m k σ).eval (scaledBiasMean ℓ s a) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (half_le_likPoly_eval (countMinHalf_le hci_le) (by rw [abs_countSign])
              (hmean_abs a) hα_le1 hsmall)
            ((biasNoIdxPMF ℓ).toProbDist_nonneg a)
  · have htrunc_err : ∀ a : Fin (ℓ + 2),
        |(likPoly m k σ).eval (scaledBiasMean ℓ s a) -
          (likPolyTrunc m k ℓ σ).eval (scaledBiasMean ℓ s a)| ≤ 1 / (n : ℝ) ^ 11 := fun a ↦ by
      refine (abs_likPoly_eval_sub_trunc_le m k ℓ (by rw [abs_countSign]) (hmean_abs a)
        hr_pos hαr).trans ?_
      have hpow_le : (α / r) ^ (ℓ + 1) ≤ 1 / (n : ℝ) ^ 12 :=
        (pow_le_pow_left₀ (div_nonneg hα_nn hr_pos.le) hα_div_r (ℓ + 1)).trans
          (hℓ ▸ inv_log_pow_le_inv_pow_of_le hn)
      have hn9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 9 ≤ n)
      calc (α / r) ^ (ℓ + 1) * ((1 + r ^ 2) ^ m * (1 + r) ^ k)
            ≤ (1 / (n : ℝ) ^ 12) * 9 := mul_le_mul hpow_le hmaj_le9 (by positivity) (by positivity)
        _ ≤ (1 / (n : ℝ) ^ 12) * (n : ℝ) := mul_le_mul_of_nonneg_left hn9 (by positivity)
        _ = 1 / (n : ℝ) ^ 11 := by field_simp [hn_pos.ne']
    have hmom_eq : (∑ a : Fin (ℓ + 2), (biasYesIdxPMF ℓ).toProbDist a *
          (likPolyTrunc m k ℓ σ).eval (scaledBiasMean ℓ s a)) =
        ∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
          (likPolyTrunc m k ℓ σ).eval (scaledBiasMean ℓ s a) := by
      simp_rw [scaledBiasMean_apply]
      exact sum_biasYesIdxPMF_eval_mul_eq_biasNoIdxPMF (likPolyTrunc m k ℓ σ)
        (natDegree_likPolyTrunc_le m k ℓ σ) s
    have hy := abs_sum_probDist_mul_sub_le (biasYesIdxPMF ℓ)
      (fun a ↦ (likPoly m k σ).eval (scaledBiasMean ℓ s a))
      (fun a ↦ (likPolyTrunc m k ℓ σ).eval (scaledBiasMean ℓ s a)) htrunc_err
    have hn_err := abs_sum_probDist_mul_sub_le (biasNoIdxPMF ℓ)
      (fun a ↦ (likPoly m k σ).eval (scaledBiasMean ℓ s a))
      (fun a ↦ (likPolyTrunc m k ℓ σ).eval (scaledBiasMean ℓ s a)) htrunc_err
    have hsplit : (∑ a : Fin (ℓ + 2), (biasYesIdxPMF ℓ).toProbDist a *
          (likPoly m k σ).eval (scaledBiasMean ℓ s a)) -
        (∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
          (likPoly m k σ).eval (scaledBiasMean ℓ s a)) =
        (∑ a : Fin (ℓ + 2), (biasYesIdxPMF ℓ).toProbDist a *
          (likPoly m k σ).eval (scaledBiasMean ℓ s a) -
          ∑ a : Fin (ℓ + 2), (biasYesIdxPMF ℓ).toProbDist a *
          (likPolyTrunc m k ℓ σ).eval (scaledBiasMean ℓ s a)) -
        (∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
          (likPoly m k σ).eval (scaledBiasMean ℓ s a) -
          ∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
          (likPolyTrunc m k ℓ σ).eval (scaledBiasMean ℓ s a)) := by rw [hmom_eq]; ring
    rw [hsplit]; exact (abs_sub _ _).trans ((add_le_add hy hn_err).trans_eq (by ring))

private lemma prod_one_add_sub_one_le {n : ℕ} (hn : 27 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ i : Fin n, |u i| ≤ 4 / (n : ℝ) ^ 11) :
    |∏ i : Fin n, (1 + u i) - 1| ≤ 8 / (n : ℝ) ^ 10 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let η : ℝ := 4 / (n : ℝ) ^ 11
  have hη_nn : 0 ≤ η := by positivity
  have hnη_le : (n : ℝ) * η ≤ 1 / 4 := by
    have h1 : (n : ℝ) * η = 4 / (n : ℝ) ^ 10 := by dsimp only [η]; field_simp [hn_pos.ne']
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn10 : (27 : ℝ) ^ 10 ≤ (n : ℝ) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) 10
    linarith [show (16 : ℝ) ≤ (27 : ℝ) ^ 10 by norm_num]
  have hη_le : η ≤ 1 / 4 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hub : (∏ i : Fin n, (1 + u i)) ≤ 1 + 8 / (n : ℝ) ^ 10 := by
    have hprod : (∏ i : Fin n, (1 + u i)) ≤ Real.exp ((n : ℝ) * η) := by
      calc (∏ i : Fin n, (1 + u i)) ≤ ∏ _ : Fin n, Real.exp η :=
            Finset.prod_le_prod₀ (fun i _ ↦ by linarith [(abs_le.mp (hu i)).1])
              (fun i _ ↦ (by linarith [(abs_le.mp (hu i)).2] : 1 + u i ≤ η + 1).trans
                (Real.add_one_le_exp η))
        _ = (Real.exp η) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = Real.exp ((n : ℝ) * η) := (Real.exp_nat_mul η n).symm
    have hexp_ub : Real.exp ((n : ℝ) * η) ≤ 1 + 2 * ((n : ℝ) * η) := by
      refine (exp_le_one_div_one_sub_real (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg (Nat.cast_nonneg n) hη_nn]
    refine hprod.trans (hexp_ub.trans_eq ?_)
    dsimp only [η]; field_simp [hn_pos.ne']; ring
  have hlb : 1 - 8 / (n : ℝ) ^ 10 ≤ ∏ i : Fin n, (1 + u i) := by
    have h1m : Real.exp (-2 * η) ≤ 1 - η := by
      have hpos : 0 < 1 + 2 * η := by positivity
      have hexp : Real.exp (-2 * η) ≤ 1 / (1 + 2 * η) := by
        rw [show (-2 * η : ℝ) = -(2 * η) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (2 * η)])
      refine hexp.trans ?_; rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg η]
    have hprod : Real.exp (-2 * ((n : ℝ) * η)) ≤ ∏ i : Fin n, (1 + u i) := by
      calc Real.exp (-2 * ((n : ℝ) * η)) = Real.exp ((n : ℝ) * (-2 * η)) := by congr 1; ring
        _ = (Real.exp (-2 * η)) ^ n := Real.exp_nat_mul (-2 * η) n
        _ = ∏ _ : Fin n, Real.exp (-2 * η) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin n, (1 + u i) := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
            (fun i _ ↦ h1m.trans (by linarith [(abs_le.mp (hu i)).1]))
    have hexp_lb : 1 - 2 * ((n : ℝ) * η) ≤ Real.exp (-2 * ((n : ℝ) * η)) := by
      linarith [Real.add_one_le_exp (-2 * ((n : ℝ) * η))]
    refine (hexp_lb.trans' (le_of_eq ?_)).trans hprod
    dsimp only [η]; field_simp [hn_pos.ne']; ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Lemma `\label{lemma:haha}` (`lower-bound.tex:239-274`, additive form)**: for any good count
vector `c ∈ goodCountFinFinset n q α`, `yesCountMixPMF` and `noCountMixPMF` agree up to relative
error `8 / n^10`. -/
theorem abs_toProbDist_yesCountMixPMF_sub_noCountMixPMF_le {n ℓ q : ℕ} (hn : 27 ≤ n)
    (hℓ : ℓ = momentDegreeParam n) {β : ℝ} (hβ_pos : 0 < β)
    (hβ_small : β * (Real.log n) ^ 15 ≤ Real.sqrt n / 8)
    (hq : (q : ℝ) ≤ (n : ℝ) / (64 * β ^ 2 * (Real.log n) ^ 32))
    {s : ℝ} (hs_eq : s = β / Real.sqrt n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) {c : Fin n → Fin (q + 1)}
    (hc : c ∈ goodCountFinFinset n q (s * (ℓ : ℝ) ^ 3)) :
    |(yesCountMixPMF hs0 hs1 hsℓ q).toProbDist c - (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c| ≤
      (8 / (n : ℝ) ^ 10) * (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c := by
  have hc_coord := mem_goodCountFinFinset_iff.mp hc
  let E_y : Fin n → ℝ := fun i ↦ ∑ a : Fin (ℓ + 2), (biasYesIdxPMF ℓ).toProbDist a *
    (likPoly (countMinHalf q (c i)) (countDevTwice q (c i)) (countSign q (c i))).eval
      (scaledBiasMean ℓ s a)
  let E_n : Fin n → ℝ := fun i ↦ ∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
    (likPoly (countMinHalf q (c i)) (countDevTwice q (c i)) (countSign q (c i))).eval
      (scaledBiasMean ℓ s a)
  let K : Fin n → ℝ := fun i ↦ (Nat.choose q (c i) : ℝ) * (1 / 2 : ℝ) ^ q
  have hK_nn : ∀ i : Fin n, 0 ≤ K i := fun i ↦ by positivity
  have hEy_eq : (yesCountMixPMF hs0 hs1 hsℓ q).toProbDist c = ∏ i : Fin n, K i * E_y i := by
    rw [toProbDist_yesCountMixPMF]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [K, E_y]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [eval_likPoly, mul_assoc ((biasYesIdxPMF ℓ).toProbDist a),
      rademacher_count_pow_eq (Nat.le_of_lt_succ (c i).2)]; ring
  have hEn_eq : (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c = ∏ i : Fin n, K i * E_n i := by
    rw [toProbDist_noCountMixPMF]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [K, E_n]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [eval_likPoly, mul_assoc ((biasNoIdxPMF ℓ).toProbDist a),
      rademacher_count_pow_eq (Nat.le_of_lt_succ (c i).2)]; ring
  have hcoord : ∀ i : Fin n, 1 / 2 ≤ E_n i ∧ |E_y i - E_n i| ≤ 2 / (n : ℝ) ^ 11 := fun i ↦
    coord_lik_bounds hn hℓ hβ_pos hβ_small hq hs_eq hs0
      (Nat.le_of_lt_succ (c i).2) (hc_coord i)
  have hEn_pos : ∀ i : Fin n, 0 < E_n i := fun i ↦ by linarith [(hcoord i).1]
  let u : Fin n → ℝ := fun i ↦ (E_y i - E_n i) / E_n i
  have hu : ∀ i : Fin n, |u i| ≤ 4 / (n : ℝ) ^ 11 := fun i ↦ by
    dsimp only [u]; rw [abs_div, abs_of_pos (hEn_pos i), div_le_iff₀ (hEn_pos i)]
    have h4 : 2 / (n : ℝ) ^ 11 ≤ (4 / (n : ℝ) ^ 11) * E_n i := by
      have h12 : (1 / 2 : ℝ) ≤ E_n i := (hcoord i).1
      calc 2 / (n : ℝ) ^ 11 = (4 / (n : ℝ) ^ 11) * (1 / 2) := by ring
        _ ≤ (4 / (n : ℝ) ^ 11) * E_n i := mul_le_mul_of_nonneg_left h12 (by positivity)
    exact (hcoord i).2.trans h4
  have hEy_prod : (∏ i : Fin n, K i * E_y i) =
      (∏ i : Fin n, (1 + u i)) * (∏ i : Fin n, K i * E_n i) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1u : 1 + u i = E_y i / E_n i := by dsimp only [u]; field_simp [(hEn_pos i).ne']; ring
    rw [h1u]; field_simp [(hEn_pos i).ne']
  have hEn_nn : 0 ≤ ∏ i : Fin n, K i * E_n i :=
    Finset.prod_nonneg fun i _ ↦ mul_nonneg (hK_nn i) (hEn_pos i).le
  have hsub : (∏ i : Fin n, (1 + u i)) * (∏ i : Fin n, K i * E_n i) -
        (∏ i : Fin n, K i * E_n i) =
      ((∏ i : Fin n, (1 + u i)) - 1) * (∏ i : Fin n, K i * E_n i) := by ring
  rw [hEy_eq, hEn_eq, hEy_prod, hsub, abs_mul, abs_of_nonneg hEn_nn]
  exact mul_le_mul_of_nonneg_right (prod_one_add_sub_one_le hn hu) hEn_nn

/-- **Lemma `\label{lemma:haha}` (`lower-bound.tex:239-274`, multiplicative ratio form)**: for
every `c ∈ goodCountFinFinset n q α`, likelihood ratio lies in `[1 - 8/n^10, 1 + 8/n^10]`. -/
theorem toProbDist_yesCountMixPMF_div_noCountMixPMF_mem_Icc {n ℓ q : ℕ} (hn : 27 ≤ n)
    (hℓ : ℓ = momentDegreeParam n) {β : ℝ} (hβ_pos : 0 < β)
    (hβ_small : β * (Real.log n) ^ 15 ≤ Real.sqrt n / 8)
    (hq : (q : ℝ) ≤ (n : ℝ) / (64 * β ^ 2 * (Real.log n) ^ 32))
    {s : ℝ} (hs_eq : s = β / Real.sqrt n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) {c : Fin n → Fin (q + 1)}
    (hc : c ∈ goodCountFinFinset n q (s * (ℓ : ℝ) ^ 3)) :
    (yesCountMixPMF hs0 hs1 hsℓ q).toProbDist c / (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c ∈
      Set.Icc (1 - 8 / (n : ℝ) ^ 10) (1 + 8 / (n : ℝ) ^ 10) := by
  have hc_coord := mem_goodCountFinFinset_iff.mp hc
  have hEn_pos : 0 < (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c := by
    rw [toProbDist_noCountMixPMF]
    refine Finset.prod_pos fun i _ ↦ mul_pos (Nat.cast_pos.mpr (Nat.choose_pos
      (Nat.le_of_lt_succ (c i).2))) ?_
    have hsum_eq : (∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
        ((1 + scaledBiasMean ℓ s a) / 2) ^ (c i : ℕ) *
          ((1 - scaledBiasMean ℓ s a) / 2) ^ (q - (c i : ℕ))) =
        (1 / 2 : ℝ) ^ q * ∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
          (likPoly (countMinHalf q (c i)) (countDevTwice q (c i)) (countSign q (c i))).eval
            (scaledBiasMean ℓ s a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [eval_likPoly, mul_assoc ((biasNoIdxPMF ℓ).toProbDist a),
        rademacher_count_pow_eq (Nat.le_of_lt_succ (c i).2)]; ring
    rw [hsum_eq]
    have hlb := (coord_lik_bounds hn hℓ hβ_pos hβ_small hq hs_eq hs0
      (Nat.le_of_lt_succ (c i).2) (hc_coord i)).1
    positivity
  have habs := abs_toProbDist_yesCountMixPMF_sub_noCountMixPMF_le hn hℓ hβ_pos hβ_small hq hs_eq
    hs0 hs1 hsℓ hc
  have hdiv : |(yesCountMixPMF hs0 hs1 hsℓ q).toProbDist c /
      (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c - 1| ≤ 8 / (n : ℝ) ^ 10 := by
    have heq : (yesCountMixPMF hs0 hs1 hsℓ q).toProbDist c /
        (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c - 1 =
        ((yesCountMixPMF hs0 hs1 hsℓ q).toProbDist c -
          (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c) /
          (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c := by field_simp [hEn_pos.ne']
    rw [heq, abs_div, abs_of_pos hEn_pos, div_le_iff₀ hEn_pos]; exact habs
  exact ⟨by linarith [(abs_le.mp hdiv).1], by linarith [(abs_le.mp hdiv).2]⟩

/-- **Total-variation indistinguishability of `D_yes` and `D_no` (`lower-bound.tex:206-219`)**. -/
theorem tvDistPMF_sampleMix_yes_no_le {n ℓ q : ℕ} (hn : 27 ≤ n)
    (hℓ : ℓ = momentDegreeParam n) {β : ℝ} (hβ_pos : 0 < β)
    (hβ_small : β * (Real.log n) ^ 15 ≤ Real.sqrt n / 8)
    (hq : (q : ℝ) ≤ (n : ℝ) / (64 * β ^ 2 * (Real.log n) ^ 32))
    {s : ℝ} (hs_eq : s = β / Real.sqrt n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) :
    tvDistPMF (sampleMix (scaledBiasCoordPMF hs0 hs1 hsℓ) q (yesIdxPriorPMF n ℓ))
        (sampleMix (scaledBiasCoordPMF hs0 hs1 hsℓ) q (noIdxPriorPMF n ℓ)) ≤
      6 / (n : ℝ) ^ 3 := by
  rw [tvDistPMF_sampleMix_yes_no_eq_tvDistPMF_countMixPMF, tvDistPMF_def]
  let Py := yesCountMixPMF (n := n) hs0 hs1 hsℓ q; let Pn := noCountMixPMF (n := n) hs0 hs1 hsℓ q
  let G := goodCountFinFinset n q (s * (ℓ : ℝ) ^ 3)
  have hsplit : (∑ c : Fin n → Fin (q + 1), |Py.toProbDist c - Pn.toProbDist c|) =
      (∑ c ∈ G, |Py.toProbDist c - Pn.toProbDist c|) +
        ∑ c ∈ Gᶜ, |Py.toProbDist c - Pn.toProbDist c| := (Finset.sum_add_sum_compl G _).symm
  have hG_le : (∑ c ∈ G, |Py.toProbDist c - Pn.toProbDist c|) ≤ 8 / (n : ℝ) ^ 10 := by
    calc ∑ c ∈ G, |Py.toProbDist c - Pn.toProbDist c|
          ≤ ∑ c ∈ G, (8 / (n : ℝ) ^ 10) * Pn.toProbDist c :=
            Finset.sum_le_sum fun c hc ↦
              abs_toProbDist_yesCountMixPMF_sub_noCountMixPMF_le hn hℓ hβ_pos hβ_small hq hs_eq
                hs0 hs1 hsℓ hc
      _ = (8 / (n : ℝ) ^ 10) * ∑ c ∈ G, Pn.toProbDist c := (Finset.mul_sum _ _ _).symm
      _ ≤ (8 / (n : ℝ) ^ 10) * 1 :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg fun c ↦
              Pn.toProbDist_nonneg c).trans_eq Pn.isProbDist_toProbDist.sum_eq_one) (by positivity)
      _ = 8 / (n : ℝ) ^ 10 := mul_one _
  have hGc_le : (∑ c ∈ Gᶜ, |Py.toProbDist c - Pn.toProbDist c|) ≤ 4 / (n : ℝ) ^ 3 := by
    have htri : ∑ c ∈ Gᶜ, |Py.toProbDist c - Pn.toProbDist c| ≤
        (∑ c ∈ Gᶜ, Py.toProbDist c) + ∑ c ∈ Gᶜ, Pn.toProbDist c := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ ↦
        (abs_sub _ _).trans (by rw [abs_of_nonneg (Py.toProbDist_nonneg c),
          abs_of_nonneg (Pn.toProbDist_nonneg c)])
    have hℓ_pos : 1 ≤ ℓ := hℓ ▸ one_le_momentDegreeParam_of_le hn
    have hy := prob_compl_goodCountFinFinset_yesCountMixPMF_le_inv_cube (n := n) (q := q)
      (by omega) hℓ_pos hs0 hs1 hsℓ
    have hn_bad := prob_compl_goodCountFinFinset_noCountMixPMF_le_inv_cube (n := n) (q := q)
      (by omega) hℓ_pos hs0 hs1 hsℓ
    exact htri.trans ((add_le_add hy hn_bad).trans_eq (by ring))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h10_le_3 : 8 / (n : ℝ) ^ 10 ≤ 8 / (n : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hn_pos 3)
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega))
  have hsum : (∑ c ∈ G, |Py.toProbDist c - Pn.toProbDist c|) +
      ∑ c ∈ Gᶜ, |Py.toProbDist c - Pn.toProbDist c| ≤ 12 / (n : ℝ) ^ 3 := by
    have h12 : 8 / (n : ℝ) ^ 3 + 4 / (n : ℝ) ^ 3 = 12 / (n : ℝ) ^ 3 := by ring
    linarith
  rw [hsplit]; exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring)

end Papers.arxiv_2502_16355
