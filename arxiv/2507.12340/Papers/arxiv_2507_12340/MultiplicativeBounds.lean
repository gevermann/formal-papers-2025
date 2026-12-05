module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erick Ross, "Dimension sequences of modular
   forms", arXiv:2507.12340 (v1), https://arxiv.org/abs/2507.12340, DOI:
   https://doi.org/10.1007/s40993-025-00659-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2507_12340.DimensionFormulas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Multiplicative Bounds and Lower-Bound Functions for Level-Indexed Dimension Sequences

Formalizes the analytic and arithmetic bounding infrastructure of Section 3 of Erick Ross,
*Dimension sequences of modular forms* (`arXiv:2507.12340v1`,
`main.tex`, lines 298–371): the prime-factor product $\pi(N)$ and
its denominator positivity guard, explicit fractional-power bounds on $2^{\omega(N)}$ and $\pi(N)$
(Lemma 3.1), termwise multiplicative inequalities for Formula 2.1
and Formula 2.2, the lower-bound functions $B_k(N)$ and $B'_k(N)$ with their strict
monotonicity on $N \ge 240000$ and $N \ge 4000$, and the finite-verification omission criteria.

The multiplicative bounds, component inequalities, and strict monotonicity results are proved
purely under standard Lean axioms; the dimension lower bounds and omission criteria combine them
with the dimension formulas from `Papers.arxiv_2507_12340.DimensionFormulas` (via Shimura's
cusp-form dimension theorem `PaperLib.ModularForm.finrank_cuspForm_gamma0` under standard Lean
axioms).

## Main declarations

- **Product $\pi(N)$ and Lemma 3.1**:
  `rossPiProd`, `prime_sq_sub_prime_sub_one_pos`, `rossPiProd_pos`, `one_le_rossPiProd`,
  `two_pow_primeFactors_card_le`, `rossPiProd_le`, `mult_bound` (in `Papers.arxiv_2507_12340`).
- **Component bounds for Formula 2.1 and Formula 2.2**:
  `abs_cuspDimCoeff2_le`, `abs_cuspDimCoeff3_le`, `self_le_gamma0Psi`, `gamma0CuspCount_le`,
  `gamma0Elliptic2Count_le`, `gamma0Elliptic3Count_le`, `div_rossPiProd_le_gamma0PsiNew`,
  `gamma0CuspNew_le_sqrt`, `abs_gamma0Elliptic2New_le`, `abs_gamma0Elliptic3New_le`,
  `abs_moebius_le_one`, `gamma0CuspNew_le_gamma0PsiNew`, `abs_gamma0Elliptic2New_le_gamma0PsiNew`,
  `abs_gamma0Elliptic3New_le_gamma0PsiNew`, `gamma0CuspNew_eq_zero_of_odd_factorization`.
- **Lower-bound functions $B_k(N)$, $B'_k(N)$, monotonicity, and omission criteria**:
  `fullDimLowerBound`, `newDimLowerBound`, `fullDimLowerBound_le_finrank`,
  `newDimLowerBound_le_finrank`, `strictMonoOn_fullDimLowerBound`, `strictMonoOn_newDimLowerBound`,
  `omits_finrank_cuspForm_of_fullDimLowerBound`,
  `omits_finrank_cuspFormsNewGamma0_of_newDimLowerBound`.

## Source correspondence

- Lemma 3.1 (`arXiv:2507.12340v1`, lines 303–328): `rossPiProd`,
  `two_pow_primeFactors_card_le`, `rossPiProd_le`, `mult_bound`.
- Full-space bounds, $B_k(N)$, monotonicity, and finite check (lines 343–355):
  `abs_cuspDimCoeff2_le`, `abs_cuspDimCoeff3_le`, `self_le_gamma0Psi`, `gamma0CuspCount_le`,
  `gamma0Elliptic2Count_le`, `gamma0Elliptic3Count_le`, `fullDimLowerBound`,
  `fullDimLowerBound_le_finrank`, `strictMonoOn_fullDimLowerBound`,
  `omits_finrank_cuspForm_of_fullDimLowerBound`.
- Newspace bounds, $B'_k(N)$, monotonicity, and finite check (lines 361–370):
  `div_rossPiProd_le_gamma0PsiNew`, `gamma0CuspNew_le_sqrt`, `abs_gamma0Elliptic2New_le`,
  `abs_gamma0Elliptic3New_le`, `abs_moebius_le_one`, `newDimLowerBound`,
  `newDimLowerBound_le_finrank`, `strictMonoOn_newDimLowerBound`,
  `omits_finrank_cuspFormsNewGamma0_of_newDimLowerBound`.
-/

public section

namespace Papers.arxiv_2507_12340

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
  UpperHalfPlane
open scoped MatrixGroups ModularForm

/-! ### 1. The prime-factor product $\pi(N)$ and Lemma 3.1 -/

section MultiplicativeBound

/-- The prime-factor product $\pi(N) = \prod_{p \mid N} \frac{p^2}{p^2 - p - 1}$ from
Lemma 3.1 (`arXiv:2507.12340v1`, lines 305–308). -/
noncomputable def rossPiProd (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ) - 1)

/-- Defining equation for `rossPiProd`. -/
theorem rossPiProd_def (N : ℕ) :
    rossPiProd N = ∏ p ∈ N.primeFactors, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ) - 1) := by rfl

@[simp, grind =] theorem rossPiProd_zero : rossPiProd 0 = 1 := by simp [rossPiProd_def]
@[simp, grind =] theorem rossPiProd_one : rossPiProd 1 = 1 := by simp [rossPiProd_def]

/-- For every prime $p$, $(p : \mathbb{R})^2 - p - 1 > 0$, guarding denominators in `rossPiProd`. -/
theorem prime_sq_sub_prime_sub_one_pos {p : ℕ} (hp : p.Prime) :
    0 < (p : ℝ) ^ 2 - (p : ℝ) - 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  nlinarith

/-- Positivity of `rossPiProd N` for all $N \in \mathbb{N}$. -/
theorem rossPiProd_pos (N : ℕ) : 0 < rossPiProd N := by
  rw [rossPiProd_def]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  exact div_pos (sq_pos_of_pos (by exact_mod_cast hp_prime.pos))
    (prime_sq_sub_prime_sub_one_pos hp_prime)

/-- Lower bound `1 ≤ rossPiProd N` for all $N \in \mathbb{N}$. -/
theorem one_le_rossPiProd (N : ℕ) : 1 ≤ rossPiProd N := by
  rw [rossPiProd_def]
  refine Finset.one_le_prod₀ fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  rw [one_le_div (prime_sq_sub_prime_sub_one_pos hp_prime)]; linarith

private lemma prod_primeFactors_le {N : ℕ} (hN : 1 ≤ N) : (∏ p ∈ N.primeFactors, p) ≤ N := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p r hp hr =>
    rw [Nat.primeFactors_pow p hr.ne', hp.primeFactors, Finset.prod_singleton]
    exact Nat.le_self_pow hr.ne' p
  | coprime a b ha hb hab iha ihb =>
    rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
    exact Nat.mul_le_mul (iha (by omega)) (ihb (by omega))

private lemma seventeen_le_of_prime_of_gt_thirteen {p : ℕ} (hp : p.Prime) (h : ¬ p ≤ 13) :
    17 ≤ p := by
  by_contra! hp16; have : 14 ≤ p := by omega
  revert hp; interval_cases p <;> decide

private lemma mem_small_primes_of_prime_le_thirteen {p : ℕ} (hp : p.Prime) (h : p ≤ 13) :
    p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
  have := hp.two_le; revert hp; interval_cases p <;> decide

private lemma prod_primeFactors_le_small_mul_self {g : ℕ → ℝ} (hg0 : ∀ p, p.Prime → 0 ≤ g p)
    (hg_big : ∀ p, p.Prime → 17 ≤ p → g p ≤ (p : ℝ))
    (hg_small : ∀ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), 1 ≤ g p / (p : ℝ))
    {N : ℕ} (hN : 1 ≤ N) :
    ∏ p ∈ N.primeFactors, g p ≤
      (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (g p / (p : ℝ))) * (N : ℝ) := by
  let c : ℕ → ℝ := fun p ↦ if p ≤ 13 then g p / (p : ℝ) else 1
  have hstep : (∏ p ∈ N.primeFactors, g p) ≤
      (∏ p ∈ N.primeFactors, c p) * (∏ p ∈ N.primeFactors, (p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun p hp ↦ hg0 p (Nat.prime_of_mem_primeFactors hp)) fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
    dsimp only [c]; split_ifs with h13
    · rw [div_mul_cancel₀ _ hp_pos.ne']
    · rw [one_mul]; exact hg_big p hp_prime (seventeen_le_of_prime_of_gt_thirteen hp_prime h13)
  have hc_filt : ∏ p ∈ N.primeFactors, c p =
      ∏ p ∈ N.primeFactors.filter (· ≤ 13), (g p / (p : ℝ)) := by
    have h1 : ∏ p ∈ N.primeFactors.filter (fun p ↦ ¬ p ≤ 13), c p = 1 :=
      Finset.prod_eq_one fun p hp ↦ by simp [c, (Finset.mem_filter.mp hp).2]
    rw [← Finset.prod_filter_mul_prod_filter_not N.primeFactors (· ≤ 13) c, h1, mul_one]
    exact Finset.prod_congr rfl fun p hp ↦ by simp [c, (Finset.mem_filter.mp hp).2]
  have hsub : N.primeFactors.filter (· ≤ 13) ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := fun p hp ↦
    mem_small_primes_of_prime_le_thirteen
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
  have hc_le : ∏ p ∈ N.primeFactors, c p ≤
      ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (g p / (p : ℝ)) := by
    rw [hc_filt]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp ↦ zero_le_one.trans (hg_small p (hsub hp))) (fun p hp _ ↦ hg_small p hp)
  have hp_le_N : (∏ p ∈ N.primeFactors, (p : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (prod_primeFactors_le hN)
  exact hstep.trans <| mul_le_mul hc_le hp_le_N
    (Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg p)
    (Finset.prod_nonneg fun p hp ↦ zero_le_one.trans (hg_small p hp))

/-- First bound of Lemma 3.1: $2^{\omega(N)} \le 4.862 \, N^{1/4}$
for $N \ge 1$. -/
theorem two_pow_primeFactors_card_le {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ N.primeFactors.card ≤ 4.862 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
  have hrpow4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hlhs : ((2 : ℝ) ^ N.primeFactors.card) ^ 4 = ∏ _p ∈ N.primeFactors, (16 : ℝ) := by
    rw [Finset.prod_const, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hlhs, mul_pow, hrpow4]
  refine (prod_primeFactors_le_small_mul_self (fun _ _ ↦ by norm_num)
    (fun p _ h17 ↦ ?_) (fun p hp ↦ by fin_cases hp <;> norm_num) hN).trans
    (mul_le_mul_of_nonneg_right (by norm_num [Finset.prod_insert]) hN0)
  have h17r : (17 : ℝ) ≤ p := by exact_mod_cast h17
  linarith

private lemma prime_piFactor_pow_32_le_self {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) :
    ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ) - 1)) ^ 32 ≤ (p : ℝ) := by
  by_cases h34 : 34 ≤ p
  · have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp34 : (34 : ℝ) ≤ p := by exact_mod_cast h34
    set a : ℝ := ((p : ℝ) ^ 2 - (p : ℝ) - 1) / (p : ℝ) ^ 2
    have ha_pos : 0 < a := div_pos (prime_sq_sub_prime_sub_one_pos hp) (sq_pos_of_pos hp_pos)
    have hbern : 1 + (32 : ℝ) * (a - 1) ≤ a ^ 32 := by
      simpa using one_add_mul_sub_le_pow (a := a) (by linarith) 32
    have hquad : 1 / (p : ℝ) ≤ 1 + (32 : ℝ) * (a - 1) := by
      have hdiff : a - 1 = -(((p : ℝ) + 1) / (p : ℝ) ^ 2) := by
        dsimp only [a]; field_simp; ring
      rw [hdiff, div_le_iff₀ hp_pos]
      have hsimp : (1 + (32 : ℝ) * -(((p : ℝ) + 1) / (p : ℝ) ^ 2)) * (p : ℝ) =
          1 + ((p : ℝ) ^ 2 - 33 * (p : ℝ) - 32) / (p : ℝ) := by field_simp; ring
      rw [hsimp]
      linarith [div_nonneg (by nlinarith : 0 ≤ (p : ℝ) ^ 2 - 33 * (p : ℝ) - 32) hp_pos.le]
    have hrec : ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ) - 1)) ^ 32 = 1 / a ^ 32 := by
      dsimp only [a]; rw [one_div, ← inv_pow, inv_div]
    rw [hrec, div_le_iff₀ (pow_pos ha_pos 32)]
    exact ((div_le_iff₀ hp_pos).mp (hquad.trans hbern)).trans_eq (mul_comm _ _)
  · push Not at h34
    interval_cases p <;> first | (exfalso; revert hp; decide) | norm_num

/-- Second bound of Lemma 3.1: $\pi(N) \le 9.930 \, N^{1/32}$ for
$N \ge 1$. -/
theorem rossPiProd_le {N : ℕ} (hN : 1 ≤ N) :
    rossPiProd N ≤ 9.930 * (N : ℝ) ^ (1 / 32 : ℝ) := by
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  refine le_of_pow_le_pow_left₀ (by norm_num : 32 ≠ 0) (by positivity) ?_
  have hrpow32 : ((N : ℝ) ^ (1 / 32 : ℝ)) ^ 32 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  rw [mul_pow, hrpow32, rossPiProd_def, ← Finset.prod_pow]
  refine (prod_primeFactors_le_small_mul_self
    (fun _ hp ↦ pow_nonneg (div_nonneg (sq_nonneg _) (prime_sq_sub_prime_sub_one_pos hp).le) 32)
    (fun _ hp h17 ↦ prime_piFactor_pow_32_le_self hp h17)
    (fun p hp ↦ by fin_cases hp <;> norm_num) hN).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num [Finset.prod_insert]) hN0

/-- Combined Lemma 3.1 (`arXiv:2507.12340v1`, lines 303–316). -/
theorem mult_bound {N : ℕ} (hN : 1 ≤ N) :
    (2 : ℝ) ^ N.primeFactors.card ≤ 4.862 * (N : ℝ) ^ (1 / 4 : ℝ) ∧
      rossPiProd N ≤ 9.930 * (N : ℝ) ^ (1 / 32 : ℝ) :=
  ⟨two_pow_primeFactors_card_le hN, rossPiProd_le hN⟩

end MultiplicativeBound

/-! ### 2. Component bounds for Formula 2.1 and Formula 2.2 -/

section ComponentBounds

/-- For every $k \in \mathbb{N}$, $|c_2(k)| \le 1 / 4$ in $\mathbb{Q}$. -/
theorem abs_cuspDimCoeff2_le (k : ℕ) : |cuspDimCoeff2 k| ≤ 1 / 4 := by
  rw [cuspDimCoeff2_def, show 2 * k / 4 = k / 2 by omega]
  set q := k / 2
  have hmod : k = 2 * q + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with hr | hr <;>
    · rw [hmod, hr]; push_cast; ring_nf; norm_num

/-- Real-cast version of `abs_cuspDimCoeff2_le`. -/
private lemma abs_cuspDimCoeff2_cast_real_le (k : ℕ) : |(cuspDimCoeff2 k : ℝ)| ≤ 1 / 4 := by
  rw [← Rat.cast_abs]; exact (Rat.cast_le.mpr (abs_cuspDimCoeff2_le k)).trans (by norm_num)

/-- For every $k \in \mathbb{N}$, $|c_3(k)| \le 1 / 3$ in $\mathbb{Q}$. -/
theorem abs_cuspDimCoeff3_le (k : ℕ) : |cuspDimCoeff3 k| ≤ 1 / 3 := by
  rw [cuspDimCoeff3_def]
  set q := k / 3; set r := k % 3
  have hmod : k = 3 * q + r := (Nat.div_add_mod k 3).symm
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · rw [show 2 * k / 3 = 2 * q by omega, hmod, hr0]; push_cast; ring_nf; norm_num
  · rw [show 2 * k / 3 = 2 * q by omega, hmod, hr1]; push_cast; ring_nf; norm_num
  · rw [show 2 * k / 3 = 2 * q + 1 by omega, hmod, hr2]; push_cast; ring_nf; norm_num

/-- Real-cast version of `abs_cuspDimCoeff3_le`. -/
private lemma abs_cuspDimCoeff3_cast_real_le (k : ℕ) : |(cuspDimCoeff3 k : ℝ)| ≤ 1 / 3 := by
  rw [← Rat.cast_abs]; exact (Rat.cast_le.mpr (abs_cuspDimCoeff3_le k)).trans (by norm_num)

/-- For every level $N$, $N \le \psi(N)$. -/
theorem self_le_gamma0Psi (N : ℕ) : N ≤ gamma0Psi N := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero | one => simp
  | prime_pow p r hp hr =>
    rw [gamma0Psi_prime_pow hp hr]
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.le_succ p)
  | coprime a b _ _ hab iha ihb =>
    rw [gamma0Psi_mul_of_coprime hab]; exact Nat.mul_le_mul iha ihb

private lemma gamma0CuspCount_prime_pow_sq_le {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    gamma0CuspCount (p ^ r) ^ 2 ≤ 4 * p ^ r := by
  rw [gamma0CuspCount_prime_pow hp hr]; have hp2 := hp.two_le
  split_ifs with hodd
  · calc (2 * p ^ ((r - 1) / 2)) ^ 2
        = 4 * p ^ (((r - 1) / 2) * 2) := by rw [mul_pow, ← pow_mul]; ring
      _ = 4 * p ^ (r - 1) := by rw [show ((r - 1) / 2) * 2 = r - 1 by omega]
      _ ≤ 4 * p ^ r := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hp.pos (by omega))
  · calc ((p + 1) * p ^ (r / 2 - 1)) ^ 2
        = (p + 1) ^ 2 * p ^ ((r / 2 - 1) * 2) := by rw [mul_pow, ← pow_mul]
      _ ≤ (4 * p ^ 2) * p ^ ((r / 2 - 1) * 2) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 4 * p ^ r := by rw [mul_assoc, ← pow_add, show 2 + (r / 2 - 1) * 2 = r by omega]

/-- Multiplicative upper bound $\nu_\infty(N) \le 2^{\omega(N)} \sqrt{N}$. -/
theorem gamma0CuspCount_le (N : ℕ) :
    (gamma0CuspCount N : ℝ) ≤ (2 : ℝ) ^ N.primeFactors.card * Real.sqrt N := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero | one => simp
  | prime_pow p r hp hr =>
    rw [Nat.primeFactors_pow p hr.ne', hp.primeFactors, Finset.card_singleton, pow_one]
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
    exact_mod_cast gamma0CuspCount_prime_pow_sq_le hp hr
  | coprime a b _ _ hab iha ihb =>
    rw [gamma0CuspCount_mul_of_coprime hab, Nat.cast_mul, hab.primeFactors_mul,
      Finset.card_union_of_disjoint hab.disjoint_primeFactors, pow_add, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg a)]
    exact (mul_le_mul iha ihb (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

private lemma nat_mult_le_two_pow_primeFactors {f : ℕ → ℕ} (h0 : f 0 ≤ 1) (h1 : f 1 ≤ 1)
    (hpp : ∀ p r, p.Prime → 1 ≤ r → f (p ^ r) ≤ 2)
    (hmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b) (N : ℕ) :
    f N ≤ 2 ^ N.primeFactors.card := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => simpa using h0
  | one => simpa using h1
  | prime_pow p r hp hr =>
    rw [Nat.primeFactors_pow p hr.ne', hp.primeFactors, Finset.card_singleton, pow_one]
    exact hpp p r hp hr
  | coprime a b _ _ hab iha ihb =>
    rw [hmul a b hab, hab.primeFactors_mul,
      Finset.card_union_of_disjoint hab.disjoint_primeFactors, pow_add]
    exact Nat.mul_le_mul iha ihb

/-- Multiplicative upper bound $\nu_2(N) \le 2^{\omega(N)}$. -/
theorem gamma0Elliptic2Count_le (N : ℕ) : gamma0Elliptic2Count N ≤ 2 ^ N.primeFactors.card :=
  nat_mult_le_two_pow_primeFactors (by simp) (by simp)
    (fun p r hp hr ↦ by rw [gamma0Elliptic2Count_prime_pow hp hr]; split_ifs <;> omega)
    (fun _ _ ↦ gamma0Elliptic2Count_mul_of_coprime) N

/-- Multiplicative upper bound $\nu_3(N) \le 2^{\omega(N)}$. -/
theorem gamma0Elliptic3Count_le (N : ℕ) : gamma0Elliptic3Count N ≤ 2 ^ N.primeFactors.card :=
  nat_mult_le_two_pow_primeFactors (by simp) (by simp)
    (fun p r hp hr ↦ by rw [gamma0Elliptic3Count_prime_pow hp hr]; split_ifs <;> omega)
    (fun _ _ ↦ gamma0Elliptic3Count_mul_of_coprime) N

private lemma local_psiNew_mul_prime_sq_ge {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (p : ℝ) ^ r * ((p : ℝ) ^ 2 - (p : ℝ) - 1) ≤ (gamma0PsiNew (p ^ r) : ℝ) * (p : ℝ) ^ 2 := by
  rw [gamma0PsiNew_prime_pow hp hr]
  have hp2_nat : 2 ≤ p := hp.two_le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2_nat
  have hpsq_nat : p + 1 ≤ p ^ 2 := by nlinarith
  split_ifs with hr1 hr2
  · subst hr1; rw [pow_one, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; nlinarith
  · subst hr2
    rw [Nat.cast_sub (by omega : 1 ≤ p ^ 2 - p), Nat.cast_sub (by nlinarith : p ≤ p ^ 2),
      Nat.cast_pow, Nat.cast_one]
    exact (mul_comm _ _).le
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2),
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
    have hpow : (p : ℝ) ^ r = (p : ℝ) * ((p : ℝ) ^ (r - 3) * (p : ℝ) ^ 2) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    rw [hpow, show (p : ℝ) * ((p : ℝ) ^ (r - 3) * (p : ℝ) ^ 2) * ((p : ℝ) ^ 2 - (p : ℝ) - 1) =
        ((p : ℝ) * ((p : ℝ) ^ 2 - (p : ℝ) - 1)) * ((p : ℝ) ^ (r - 3) * (p : ℝ) ^ 2) by ring,
      mul_assoc (((p : ℝ) ^ 2 - 1) * ((p : ℝ) - 1))]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Multiplicative lower bound $N / \pi(N) \le \psi'(N)$. -/
theorem div_rossPiProd_le_gamma0PsiNew (N : ℕ) :
    (N : ℝ) / rossPiProd N ≤ (gamma0PsiNew N : ℝ) := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero | one => simp
  | prime_pow p r hp hr =>
    rw [rossPiProd_def, Nat.primeFactors_pow p hr.ne', hp.primeFactors, Finset.prod_singleton,
      Nat.cast_pow, div_div_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (by exact_mod_cast hp.pos))]
    exact local_psiNew_mul_prime_sq_ge hp hr
  | coprime a b _ _ hab iha ihb =>
    have hpi : rossPiProd (a * b) = rossPiProd a * rossPiProd b := by
      rw [rossPiProd_def, rossPiProd_def, rossPiProd_def, hab.primeFactors_mul,
        Finset.prod_union hab.disjoint_primeFactors]
    rw [hpi, gamma0PsiNew_mul_of_coprime hab, Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
    exact mul_le_mul iha ihb (div_nonneg (Nat.cast_nonneg _) (rossPiProd_pos b).le)
      (Nat.cast_nonneg _)

/-- Exact natural-number square bound $\nu'_\infty(N)^2 \le N$. -/
theorem gamma0CuspNew_sq_le (N : ℕ) : gamma0CuspNew N ^ 2 ≤ N := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero | one => simp
  | prime_pow p r hp hr =>
    rw [gamma0CuspNew_prime_pow hp hr]
    split_ifs with hodd hr2
    · simp
    · subst hr2; exact Nat.pow_le_pow_left (Nat.sub_le p 2) 2
    · calc ((p - 1) ^ 2 * p ^ (r / 2 - 2)) ^ 2
          = (p - 1) ^ 4 * p ^ ((r / 2 - 2) * 2) := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ p ^ 4 * p ^ ((r / 2 - 2) * 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le p 1) 4)
        _ = p ^ r := by rw [← pow_add, show 4 + (r / 2 - 2) * 2 = r by omega]
  | coprime a b _ _ hab iha ihb =>
    rw [gamma0CuspNew_mul_of_coprime hab, mul_pow]; exact Nat.mul_le_mul iha ihb

/-- Multiplicative upper bound $\nu'_\infty(N) \le \sqrt{N}$. -/
theorem gamma0CuspNew_le_sqrt (N : ℕ) : (gamma0CuspNew N : ℝ) ≤ Real.sqrt N := by
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast gamma0CuspNew_sq_le N

private lemma int_abs_mult_le_two_pow_primeFactors {f : ℕ → ℤ} (h0 : |f 0| ≤ 1) (h1 : |f 1| ≤ 1)
    (hpp : ∀ p r, p.Prime → 1 ≤ r → |f (p ^ r)| ≤ 2)
    (hmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b) (N : ℕ) :
    |f N| ≤ (2 : ℤ) ^ N.primeFactors.card := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => simpa using h0
  | one => simpa using h1
  | prime_pow p r hp hr =>
    rw [Nat.primeFactors_pow p hr.ne', hp.primeFactors, Finset.card_singleton, pow_one]
    exact hpp p r hp hr
  | coprime a b _ _ hab iha ihb =>
    rw [hmul a b hab, abs_mul, hab.primeFactors_mul,
      Finset.card_union_of_disjoint hab.disjoint_primeFactors, pow_add]
    exact mul_le_mul iha ihb (abs_nonneg _) (by positivity)

/-- Multiplicative upper bound $|\nu'_2(N)| \le 2^{\omega(N)}$. -/
theorem abs_gamma0Elliptic2New_le (N : ℕ) :
    |gamma0Elliptic2New N| ≤ (2 : ℤ) ^ N.primeFactors.card :=
  int_abs_mult_le_two_pow_primeFactors (by simp) (by simp)
    (fun p r hp hr ↦ by rw [gamma0Elliptic2New_prime_pow hp hr]; split_ifs <;> norm_num)
    (fun _ _ ↦ gamma0Elliptic2New_mul_of_coprime) N

/-- Multiplicative upper bound $|\nu'_3(N)| \le 2^{\omega(N)}$. -/
theorem abs_gamma0Elliptic3New_le (N : ℕ) :
    |gamma0Elliptic3New N| ≤ (2 : ℤ) ^ N.primeFactors.card :=
  int_abs_mult_le_two_pow_primeFactors (by simp) (by simp)
    (fun p r hp hr ↦ by rw [gamma0Elliptic3New_prime_pow hp hr]; split_ifs <;> norm_num)
    (fun _ _ ↦ gamma0Elliptic3New_mul_of_coprime) N

/-- For every natural number $N$, $|\mu(N)| \le 1$. -/
theorem abs_moebius_le_one (N : ℕ) : |ArithmeticFunction.moebius N| ≤ 1 := by
  rw [← gamma0Mobius_eq_moebius, gamma0Mobius_def]
  split_ifs
  · norm_num
  · rw [abs_pow, abs_neg, abs_one, one_pow]
  · norm_num

/-- Exact integer comparison $\nu'_\infty(N) \le \psi'(N)$. -/
theorem gamma0CuspNew_le_gamma0PsiNew (N : ℕ) : gamma0CuspNew N ≤ gamma0PsiNew N := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero | one => simp
  | prime_pow p r hp hr =>
    rw [gamma0CuspNew_prime_pow hp hr, gamma0PsiNew_prime_pow hp hr]; have hp2 := hp.two_le
    by_cases hodd : r % 2 = 1
    · rw [ite_eq_left hodd]; exact Nat.zero_le _
    · rw [ite_eq_right hodd]
      by_cases hr2 : r = 2
      · subst hr2; have : 2 * p ≤ p ^ 2 := by nlinarith
        simp; omega
      · rw [ite_eq_right hr2, ite_eq_right (by omega), ite_eq_right hr2]
        have hcoeff : (p - 1) ^ 2 ≤ (p ^ 2 - 1) * (p - 1) := by
          simpa [sq] using Nat.mul_le_mul_right (p - 1) (Nat.sub_le_sub_right (by nlinarith) 1)
        exact Nat.mul_le_mul hcoeff (Nat.pow_le_pow_right hp.pos (by omega))
  | coprime a b _ _ hab iha ihb =>
    rw [gamma0CuspNew_mul_of_coprime hab, gamma0PsiNew_mul_of_coprime hab]
    exact Nat.mul_le_mul iha ihb

private lemma three_le_gamma0PsiNew_prime_pow_of_three_le {p r : ℕ} (hp : p.Prime) (hr3 : 3 ≤ r) :
    3 ≤ gamma0PsiNew (p ^ r) := by
  rw [gamma0PsiNew_prime_pow hp (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hp2 := hp.two_le; have : 4 ≤ p ^ 2 := by nlinarith
  exact (show 3 = 3 * 1 * 1 from rfl).trans_le <|
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.one_le_pow _ _ hp.pos)

/-- Exact integer comparison $|\nu'_2(N)| \le \psi'(N)$. -/
theorem abs_gamma0Elliptic2New_le_gamma0PsiNew (N : ℕ) :
    |gamma0Elliptic2New N| ≤ (gamma0PsiNew N : ℤ) := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero | one => simp
  | prime_pow p r hp hr =>
    have hp2 := hp.two_le; rcases eq_or_ne r 1 with rfl | hr1
    · rw [gamma0Elliptic2New_prime_pow hp le_rfl, gamma0PsiNew_prime_pow hp le_rfl]
      split_ifs <;> norm_num <;> omega
    · rcases eq_or_ne r 2 with rfl | hr2
      · rw [gamma0Elliptic2New_prime_pow hp (by decide), gamma0PsiNew_prime_pow hp (by decide)]
        have : p + 2 ≤ p ^ 2 := by nlinarith
        split_ifs <;> norm_num <;> omega
      · have h3 : (3 : ℤ) ≤ (gamma0PsiNew (p ^ r) : ℤ) := by
          exact_mod_cast three_le_gamma0PsiNew_prime_pow_of_three_le hp (by omega)
        rw [gamma0Elliptic2New_prime_pow hp hr]; split_ifs <;> norm_num at * <;> omega
  | coprime a b _ _ hab iha ihb =>
    rw [gamma0Elliptic2New_mul_of_coprime hab, gamma0PsiNew_mul_of_coprime hab, abs_mul,
      Nat.cast_mul]
    exact mul_le_mul iha ihb (abs_nonneg _) (Nat.cast_nonneg _)

/-- Exact integer comparison
$|\nu'_3(N)| \le (\text{if } v_2(N) = 1 \text{ then } 2 \text{ else } 1) \cdot \psi'(N)$. -/
theorem abs_gamma0Elliptic3New_le_gamma0PsiNew (N : ℕ) :
    |gamma0Elliptic3New N| ≤
      (if N.factorization 2 = 1 then 2 else 1) * (gamma0PsiNew N : ℤ) := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero | one => simp
  | prime_pow p r hp hr =>
    have hp2 := hp.two_le
    rw [show (p ^ r).factorization 2 = if p = 2 then r else 0 by
      rw [hp.factorization_pow]; rcases eq_or_ne p 2 with rfl | hpne <;> simp [*]]
    rcases eq_or_ne r 1 with rfl | hr1
    · rw [gamma0Elliptic3New_prime_pow hp le_rfl, gamma0PsiNew_prime_pow hp le_rfl]
      split_ifs <;> norm_num <;> omega
    · rcases eq_or_ne r 2 with rfl | hr2
      · rw [gamma0Elliptic3New_prime_pow hp (by decide), gamma0PsiNew_prime_pow hp (by decide)]
        have : p + 2 ≤ p ^ 2 := by nlinarith
        split_ifs <;> norm_num <;> omega
      · have h3 : (3 : ℤ) ≤ (gamma0PsiNew (p ^ r) : ℤ) := by
          exact_mod_cast three_le_gamma0PsiNew_prime_pow_of_three_le hp (by omega)
        rw [gamma0Elliptic3New_prime_pow hp hr]; split_ifs <;> norm_num at * <;> omega
  | coprime a b ha hb hab iha ihb =>
    have hmul_v2 : (if (a * b).factorization 2 = 1 then (2 : ℤ) else 1) =
        (if a.factorization 2 = 1 then 2 else 1) * (if b.factorization 2 = 1 then 2 else 1) := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      have hdisj : a.factorization 2 = 0 ∨ b.factorization 2 = 0 := by
        by_contra! hboth
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
          (Nat.dvd_of_mem_primeFactors
            (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hboth.1))
          (Nat.dvd_of_mem_primeFactors
            (Nat.support_factorization b ▸ Finsupp.mem_support_iff.mpr hboth.2)) hab
      rcases hdisj with ha0 | hb0 <;> [rw [ha0, zero_add]; rw [hb0, add_zero]] <;> simp
    rw [gamma0Elliptic3New_mul_of_coprime hab, gamma0PsiNew_mul_of_coprime hab, abs_mul,
      Nat.cast_mul, hmul_v2]
    exact (mul_le_mul iha ihb (abs_nonneg _)
      (mul_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _))).trans_eq (by ring)

/-- Whenever `N.factorization p` is odd, the newspace cusp invariant vanishes. -/
theorem gamma0CuspNew_eq_zero_of_odd_factorization {N p : ℕ} (hodd : Odd (N.factorization p)) :
    gamma0CuspNew N = 0 := by
  have hfp_ne : N.factorization p ≠ 0 := by obtain ⟨m, hm⟩ := hodd; omega
  have hp_mem : p ∈ N.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  rw [gamma0CuspNew_def, ite_eq_right (Nat.mem_primeFactors.mp hp_mem).2.2]
  exact Finset.prod_eq_zero hp_mem (by simp [Nat.odd_iff.mp hodd])

end ComponentBounds

/-! ### 3. Lower-bound functions $B_k(N)$ and $B'_k(N)$, monotonicity, and omission criteria -/

section LowerBoundsAndOmission

/-- Explicit full-space lower-bound function $B_k(N)$ (`arXiv:2507.12340v1`, line 352). -/
noncomputable def fullDimLowerBound (k N : ℕ) : ℝ :=
  ((2 * (k : ℝ) - 1) / 12) * (N : ℝ) - (1 / 2 : ℝ) * 4.862 * (N : ℝ) ^ (3 / 4 : ℝ) -
    (5 / 6 : ℝ) * 4.862 * (N : ℝ) ^ (1 / 4 : ℝ)

/-- Defining equation for `fullDimLowerBound`. -/
theorem fullDimLowerBound_def (k N : ℕ) :
    fullDimLowerBound k N =
      ((2 * (k : ℝ) - 1) / 12) * (N : ℝ) - (1 / 2 : ℝ) * 4.862 * (N : ℝ) ^ (3 / 4 : ℝ) -
        (5 / 6 : ℝ) * 4.862 * (N : ℝ) ^ (1 / 4 : ℝ) := by rfl

/-- Explicit newspace lower-bound function $B'_k(N)$ (`arXiv:2507.12340v1`, line 366). -/
noncomputable def newDimLowerBound (k N : ℕ) : ℝ :=
  ((2 * (k : ℝ) - 1) / 12) * (1 / 9.930) * (N : ℝ) ^ (31 / 32 : ℝ) -
    (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) - (5 / 6 : ℝ) * 4.862 * (N : ℝ) ^ (1 / 4 : ℝ) - 1

/-- Defining equation for `newDimLowerBound`. -/
theorem newDimLowerBound_def (k N : ℕ) :
    newDimLowerBound k N =
      ((2 * (k : ℝ) - 1) / 12) * (1 / 9.930) * (N : ℝ) ^ (31 / 32 : ℝ) -
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) -
        (5 / 6 : ℝ) * 4.862 * (N : ℝ) ^ (1 / 4 : ℝ) - 1 := by rfl

/-- Intermediate full-space lower bound (`arXiv:2507.12340v1`, lines 346–348). -/
theorem fullDimIntermediate_le_finrank {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((2 * (k : ℝ) - 1) / 12) * (gamma0Psi N : ℝ) -
        (1 / 2 : ℝ) * (2 : ℝ) ^ N.primeFactors.card * Real.sqrt N -
        (5 / 6 : ℝ) * (2 : ℝ) ^ N.primeFactors.card ≤
      (Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) : ℝ) := by
  have hform := congr_arg (Rat.cast (K := ℝ)) (finrank_cuspForm_gamma0_eq_formula hN hk)
  push_cast at hform
  rw [hform, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero]
  have he2 : (gamma0Elliptic2Count N : ℝ) ≤ (2 : ℝ) ^ N.primeFactors.card := by
    rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_le.mpr (gamma0Elliptic2Count_le N)
  have he3 : (gamma0Elliptic3Count N : ℝ) ≤ (2 : ℝ) ^ N.primeFactors.card := by
    rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact Nat.cast_le.mpr (gamma0Elliptic3Count_le N)
  have ht2 := mul_le_mul_of_nonneg_right
    (neg_le_of_abs_le (abs_cuspDimCoeff2_cast_real_le k)) (Nat.cast_nonneg (gamma0Elliptic2Count N))
  have ht3 := mul_le_mul_of_nonneg_right
    (neg_le_of_abs_le (abs_cuspDimCoeff3_cast_real_le k)) (Nat.cast_nonneg (gamma0Elliptic3Count N))
  have hk_delta : (0 : ℝ) ≤ if k = 1 then 1 else 0 := by split_ifs <;> norm_num
  linarith [gamma0CuspCount_le N, (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N.primeFactors.card)]

/-- Full-space dimension lower bound (`arXiv:2507.12340v1`, line 352): for $N, k \ge 1$,
$B_k(N) \le \dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))$. -/
theorem fullDimLowerBound_le_finrank {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    fullDimLowerBound k N ≤
      (Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) : ℝ) := by
  refine le_trans ?_ (fullDimIntermediate_le_finrank hN hk)
  rw [fullDimLowerBound_def]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlead := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (self_le_gamma0Psi N))
    (by linarith : (0 : ℝ) ≤ (2 * (k : ℝ) - 1) / 12)
  have h2pow := two_pow_primeFactors_card_le hN
  have hmid : (2 : ℝ) ^ N.primeFactors.card * Real.sqrt N ≤ 4.862 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    calc (2 : ℝ) ^ N.primeFactors.card * Real.sqrt N
        ≤ (4.862 * (N : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt N :=
          mul_le_mul_of_nonneg_right h2pow (Real.sqrt_nonneg _)
      _ = 4.862 * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ = 4.862 * (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  linarith

/-- Newspace dimension lower bound (`arXiv:2507.12340v1`, line 366): for $N, k \ge 1$,
$B'_k(N) \le \dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))$. -/
theorem newDimLowerBound_le_finrank {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    newDimLowerBound k N ≤
      (Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) : ℝ) := by
  have hform := congr_arg (Rat.cast (K := ℝ)) (finrank_cuspFormsNewGamma0_eq_formula hN hk)
  push_cast at hform
  rw [hform, apply_ite (Rat.cast (K := ℝ)), Rat.cast_intCast, Rat.cast_zero, newDimLowerBound_def]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpsi_low : (1 / 9.930 : ℝ) * (N : ℝ) ^ (31 / 32 : ℝ) ≤ (gamma0PsiNew N : ℝ) := by
    have hsplit : (N : ℝ) = (N : ℝ) ^ (31 / 32 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hdiv_eq : (1 / 9.930 : ℝ) * (N : ℝ) ^ (31 / 32 : ℝ) =
        (N : ℝ) / (9.930 * (N : ℝ) ^ (1 / 32 : ℝ)) := by
      rw [eq_div_iff (by positivity : (9.930 * (N : ℝ) ^ (1 / 32 : ℝ)) ≠ 0)]
      linarith [show (1 / 9.930 : ℝ) * (N : ℝ) ^ (31 / 32 : ℝ) *
        (9.930 * (N : ℝ) ^ (1 / 32 : ℝ)) =
        (N : ℝ) ^ (31 / 32 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ) by ring]
    rw [hdiv_eq]
    exact (div_le_div_of_nonneg_left hN_pos.le (rossPiProd_pos N) (rossPiProd_le hN)).trans
      (div_rossPiProd_le_gamma0PsiNew N)
  have hlead : ((2 * (k : ℝ) - 1) / 12) * (1 / 9.930) * (N : ℝ) ^ (31 / 32 : ℝ) ≤
      ((2 * (k : ℝ) - 1) / 12) * (gamma0PsiNew N : ℝ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpsi_low (by linarith)
  have hcusp : (gamma0CuspNew N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact gamma0CuspNew_le_sqrt N
  have he2_abs : |(gamma0Elliptic2New N : ℝ)| ≤ (2 : ℝ) ^ N.primeFactors.card := by
    rw [← Int.cast_abs, ← Int.cast_ofNat, ← Int.cast_pow]
    exact Int.cast_le.mpr (abs_gamma0Elliptic2New_le N)
  have he3_abs : |(gamma0Elliptic3New N : ℝ)| ≤ (2 : ℝ) ^ N.primeFactors.card := by
    rw [← Int.cast_abs, ← Int.cast_ofNat, ← Int.cast_pow]
    exact Int.cast_le.mpr (abs_gamma0Elliptic3New_le N)
  have ht2 := mul_le_mul (abs_cuspDimCoeff2_cast_real_le k) he2_abs (abs_nonneg _) (by norm_num)
  have ht3 := mul_le_mul (abs_cuspDimCoeff3_cast_real_le k) he3_abs (abs_nonneg _) (by norm_num)
  have hmoeb : -(1 : ℝ) ≤ if k = 1 then (ArithmeticFunction.moebius N : ℝ) else 0 := by
    split_ifs
    · refine neg_le_of_abs_le ?_
      rw [← Int.cast_abs, ← Int.cast_one]; exact Int.cast_le.mpr (abs_moebius_le_one N)
    · norm_num
  have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ N.primeFactors.card := by positivity
  linarith [two_pow_primeFactors_card_le hN, hpow_pos,
    abs_mul (cuspDimCoeff2 k : ℝ) (gamma0Elliptic2New N : ℝ),
    neg_abs_le ((cuspDimCoeff2 k : ℝ) * (gamma0Elliptic2New N : ℝ)),
    abs_mul (cuspDimCoeff3 k : ℝ) (gamma0Elliptic3New N : ℝ),
    neg_abs_le ((cuspDimCoeff3 k : ℝ) * (gamma0Elliptic3New N : ℝ))]

/-- Strict monotonicity of $B_k(N)$ on $N \ge 240000$ for every $k \ge 1$ (`arXiv:2507.12340v1`,
line 354). -/
theorem strictMonoOn_fullDimLowerBound {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fullDimLowerBound k) (Set.Ici 240000) := by
  intro M hM N hN hMN
  rw [Set.mem_Ici] at hM hN; rw [fullDimLowerBound_def, fullDimLowerBound_def]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M; have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hMN_lt : (M : ℝ) < (N : ℝ) := by exact_mod_cast hMN
  set x : ℝ := (M : ℝ) ^ (1 / 4 : ℝ); set y : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have hx4 : x ^ 4 = (M : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]; norm_num
  have hy4 : y ^ 4 = (N : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hx3 : x ^ 3 = (M : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]; norm_num
  have hy3 : y ^ 3 = (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hx_lb : (22.1 : ℝ) ≤ x := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.rpow_nonneg hM0 _) ?_
    have hM24 : (240000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith [show (22.1 : ℝ) ^ 4 ≤ 240000 by norm_num]
  have hxy : x < y := by by_contra! hyx; linarith [pow_le_pow_left₀ (Real.rpow_nonneg hN0 _) hyx 4]
  set t : ℝ := x - 22.1; set d : ℝ := y - x
  have ht : 0 ≤ t := sub_nonneg.mpr hx_lb; have hd : 0 < d := sub_pos.mpr hxy
  have hpoly : 0 < (1 / 12 : ℝ) * (y ^ 4 - x ^ 4) - (1 / 2 : ℝ) * 4.862 * (y ^ 3 - x ^ 3) -
      (5 / 6 : ℝ) * 4.862 * (y - x) := by
    rw [show (1 / 12 : ℝ) * (y ^ 4 - x ^ 4) - (1 / 2 : ℝ) * 4.862 * (y ^ 3 - x ^ 3) -
        (5 / 6 : ℝ) * 4.862 * (y - x) =
        (d / 12) * (d ^ 3 + 4 * d ^ 2 * t + (14807 / 250) * d ^ 2 + 6 * d * t ^ 2 +
          (44421 / 250) * d * t + (2490891 / 2500) * d + 4 * t ^ 3 +
          (44421 / 250) * t ^ 2 + (2490891 / 1250) * t + 9578361 / 25000) by
      rw [show x = 22.1 + t by dsimp only [t]; ring,
        show y = 22.1 + t + d by dsimp only [t, d]; ring]; ring]
    positivity
  rw [← hx3, ← hy3]
  linarith [mul_le_mul_of_nonneg_right (by linarith : (1 / 12 : ℝ) ≤ (2 * (k : ℝ) - 1) / 12)
    (by linarith : 0 ≤ (N : ℝ) - (M : ℝ))]

private noncomputable def newDimLowerBoundReal (k : ℕ) (x : ℝ) : ℝ :=
  ((2 * (k : ℝ) - 1) / 12) * (1 / 9.930) * x ^ (31 / 32 : ℝ) -
    (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) - (5 / 6 : ℝ) * 4.862 * x ^ (1 / 4 : ℝ) - 1

private lemma strictMonoOn_newDimLowerBoundReal {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (newDimLowerBoundReal k) (Set.Ici (4000 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (4000 : ℝ)) ?_ ?_
  · have hc (p : ℝ) (hp : 0 ≤ p) : Continuous fun x : ℝ ↦ x ^ p :=
      continuous_id.rpow_const fun _ ↦ Or.inr hp
    exact ((((hc _ (by norm_num)).const_mul _).sub ((hc _ (by norm_num)).const_mul _)).sub
      ((hc _ (by norm_num)).const_mul _)).sub continuous_const |>.continuousOn
  · intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
    have hx_pos : 0 < x := by linarith
    have hd (p c : ℝ) := (Real.hasDerivAt_rpow_const (x := x) (p := p)
      (Or.inl hx_pos.ne')).const_mul c
    have hderiv : HasDerivAt (newDimLowerBoundReal k) _ x :=
      (((hd (31 / 32) (((2 * (k : ℝ) - 1) / 12) * (1 / 9.930))).sub (hd (1 / 2) (1 / 2))).sub
        (hd (1 / 4) ((5 / 6) * 4.862))).sub_const 1
    rw [hderiv.deriv]
    set u : ℝ := x ^ (1 / 32 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
    have hu32 : u ^ 32 = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hu_lb : (1.295 : ℝ) ≤ u := by
      by_contra! hu_lt
      linarith [pow_lt_pow_left₀ hu_lt hu_pos.le (by norm_num : 32 ≠ 0),
        show (1.295 : ℝ) ^ 32 < 4000 by norm_num]
    have he1 : x ^ ((31 / 32 : ℝ) - 1) * x ^ (3 / 4 : ℝ) = u ^ 23 := by
      rw [← Real.rpow_add hx_pos, show (31 / 32 : ℝ) - 1 + 3 / 4 = 23 / 32 by norm_num,
        ← Real.rpow_natCast u 23, ← Real.rpow_mul hx_pos.le]; norm_num
    have he2 : x ^ ((1 / 2 : ℝ) - 1) * x ^ (3 / 4 : ℝ) = u ^ 8 := by
      rw [← Real.rpow_add hx_pos, show (1 / 2 : ℝ) - 1 + 3 / 4 = 8 / 32 by norm_num,
        ← Real.rpow_natCast u 8, ← Real.rpow_mul hx_pos.le]; norm_num
    have he3 : x ^ ((1 / 4 : ℝ) - 1) * x ^ (3 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hx_pos, show (1 / 4 : ℝ) - 1 + 3 / 4 = 0 by norm_num, Real.rpow_zero]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hu15 : (48 : ℝ) ≤ u ^ 15 :=
      (show (48 : ℝ) ≤ (1.295 : ℝ) ^ 15 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hu_lb 15)
    have hu8 : (7.9 : ℝ) ≤ u ^ 8 :=
      (show (7.9 : ℝ) ≤ (1.295 : ℝ) ^ 8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hu_lb 8)
    have hu23 : 48 * u ^ 8 ≤ u ^ 23 := by
      simpa [← pow_add] using mul_le_mul_of_nonneg_right hu15 (by positivity : 0 ≤ u ^ 8)
    have hlead := mul_le_mul_of_nonneg_right
      (by linarith : (1 / 12 : ℝ) * (1 / 9.930) * (31 / 32 : ℝ) ≤
        ((2 * (k : ℝ) - 1) / 12) * (1 / 9.930) * (31 / 32 : ℝ))
      (by positivity : 0 ≤ u ^ 23)
    refine pos_of_mul_pos_left ?_ (Real.rpow_pos_of_pos hx_pos (3 / 4 : ℝ)).le
    rw [show (((2 * (k : ℝ) - 1) / 12) * (1 / 9.930) * ((31 / 32 : ℝ) * x ^ ((31 / 32 : ℝ) - 1)) -
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) -
          ((5 / 6 : ℝ) * 4.862) * ((1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1))) * x ^ (3 / 4 : ℝ) =
        ((2 * (k : ℝ) - 1) / 12) * (1 / 9.930) * (31 / 32 : ℝ) * u ^ 23 -
          (1 / 4 : ℝ) * u ^ 8 - (5 / 24 : ℝ) * 4.862 by
      linear_combination ((2 * (k : ℝ) - 1) / 12) * (1 / 9.930) * (31 / 32 : ℝ) * he1 -
        (1 / 4 : ℝ) * he2 - (5 / 24 : ℝ) * 4.862 * he3]
    linarith

/-- Strict monotonicity of $B'_k(N)$ on $N \ge 4000$ for every $k \ge 1$ (`arXiv:2507.12340v1`,
line 368). -/
theorem strictMonoOn_newDimLowerBound {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (newDimLowerBound k) (Set.Ici 4000) := by
  intro M hM N hN hMN; rw [Set.mem_Ici] at hM hN
  exact strictMonoOn_newDimLowerBoundReal hk (by rw [Set.mem_Ici]; exact_mod_cast hM)
    (by rw [Set.mem_Ici]; exact_mod_cast hN) (by exact_mod_cast hMN)

private lemma omits_of_strictMonoOn_lowerBound {f : ℕ → ℕ} {g : ℕ → ℝ} {M₀ N₀ B : ℕ}
    (hmono : StrictMonoOn g (Set.Ici M₀)) (hlow : ∀ N, 1 ≤ N → g N ≤ (f N : ℝ))
    (hN₀ : M₀ ≤ N₀) (hB : (B : ℝ) < g N₀)
    (hcheck : ∀ N, 1 ≤ N → N ≤ N₀ → f N ≠ B) : ∀ N, 1 ≤ N → f N ≠ B := by
  intro N hN
  by_cases hle : N ≤ N₀
  · exact hcheck N hN hle
  · push Not at hle; intro heq
    have heq_r : (f N : ℝ) = B := by exact_mod_cast heq
    linarith [hmono hN₀ (hN₀.trans hle.le) hle, hlow N hN]

/-- Finite-verification omission criterion for full cusp-form spaces (`arXiv:2507.12340v1`,
lines 354–355). -/
theorem omits_finrank_cuspForm_of_fullDimLowerBound {k N₀ B : ℕ} (hk : 1 ≤ k)
    (hN₀ : 240000 ≤ N₀) (hB : (B : ℝ) < fullDimLowerBound k N₀)
    (hcheck : ∀ N, 1 ≤ N → N ≤ N₀ →
      Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) ≠ B) :
    ∀ N, 1 ≤ N →
      Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) ≠ B :=
  omits_of_strictMonoOn_lowerBound (strictMonoOn_fullDimLowerBound hk)
    (fun _ hN ↦ fullDimLowerBound_le_finrank hN hk) hN₀ hB hcheck

/-- Finite-verification omission criterion for newspace cusp-form spaces (`arXiv:2507.12340v1`,
lines 368–370). -/
theorem omits_finrank_cuspFormsNewGamma0_of_newDimLowerBound {k N₀ B : ℕ} (hk : 1 ≤ k)
    (hN₀ : 4000 ≤ N₀) (hB : (B : ℝ) < newDimLowerBound k N₀)
    (hcheck : ∀ N, 1 ≤ N → N ≤ N₀ →
      Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) ≠ B) :
    ∀ N, 1 ≤ N →
      Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) ≠ B :=
  omits_of_strictMonoOn_lowerBound (strictMonoOn_newDimLowerBound hk)
    (fun _ hN ↦ newDimLowerBound_le_finrank hN hk) hN₀ hB hcheck

end LowerBoundsAndOmission

end Papers.arxiv_2507_12340
