module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "$q$-analogues of
   $\pi$-formulas due to Ramanujan and Guillera", arXiv:2509.05897,
   https://arxiv.org/abs/2509.05897v1. Original paper copyright (c) 2025 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Papers.arxiv_2509_05897.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hypergeometric WZ Seeds and Evaluations for $48/\pi^2$ and $128/\pi^2$

Formalization of the second half of Section 6 of John M. Campbell's paper
*$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897`):

1. **Guillera's $48/\pi^2$ series of convergence rate $27/64$**: `guillera2764Seed`,
   `guillera2764PrintedF`, `guillera2764F`, `guillera2764G`, their `EKHAD`-normalization
   derivation, discrete WZ pair (`isWZPair_guillera2764`), diagonal companion reduction
   (`wzCompanionH_guillera2764_eq`), and full triangular WZ proof (`theorem_guillera_48_div_pi_sq`).
2. **Eight-parameter hypergeometric family and Campbell's $128/\pi^2$ series of rate $256/729$**:
   `hypergeomGenTwo`, `campbell128Seed`, `campbell128F`, `campbell128G`, `EKHAD`-normalization,
   discrete WZ pair (`isWZPair_campbell128`), diagonal companion reduction
   (`wzCompanionH_campbell128_eq`), and repaired evaluation (`theorem_campbell_128_div_pi_sq`).
3. **Divergence of the un-repaired printed summand**: `campbell128PiSqUnrepairedTerm`,
   `not_summable_campbell128PiSqUnrepairedTerm`, `not_hasSum_campbell128PiSqUnrepairedTerm`.

## Main declarations

* `Papers.arxiv_2509_05897.guillera2764Seed`, `Papers.arxiv_2509_05897.guillera2764PrintedF`,
  `Papers.arxiv_2509_05897.guillera2764F`, `Papers.arxiv_2509_05897.guillera2764G`,
  `Papers.arxiv_2509_05897.guillera48PiSqTerm`, `Papers.arxiv_2509_05897.isWZPair_guillera2764`,
  `Papers.arxiv_2509_05897.wzCompanionH_guillera2764_eq`,
  `Papers.arxiv_2509_05897.theorem_guillera_48_div_pi_sq`.
* `Papers.arxiv_2509_05897.hypergeomGenTwo`, `Papers.arxiv_2509_05897.campbell128Seed`,
  `Papers.arxiv_2509_05897.campbell128CertPoly`, `Papers.arxiv_2509_05897.campbell128F`,
  `Papers.arxiv_2509_05897.campbell128G`, `Papers.arxiv_2509_05897.campbell128PiSqTerm`,
  `Papers.arxiv_2509_05897.isWZPair_campbell128`,
  `Papers.arxiv_2509_05897.wzCompanionH_campbell128_eq`,
  `Papers.arxiv_2509_05897.theorem_campbell_128_div_pi_sq`.
* `Papers.arxiv_2509_05897.campbell128PiSqUnrepairedTerm`,
  `Papers.arxiv_2509_05897.not_summable_campbell128PiSqUnrepairedTerm`,
  `Papers.arxiv_2509_05897.not_hasSum_campbell128PiSqUnrepairedTerm`.

## Source correspondence

* Section 6 (`\eqref{EKHADfor2764}`, lines 1228--1255): `guillera2764Seed`, `guillera2764PrintedF`,
  `guillera2764F`, `guillera2764G`, `isWZPair_guillera2764`, `guillera48PiSqTerm`,
  `wzCompanionH_guillera2764_eq`, `theorem_guillera_48_div_pi_sq`.
* Section 6 (`\eqref{inputfor2764}`, lines 1256--1286): `hypergeomGenTwo`, `campbell128Seed`,
  `campbell128F`, `campbell128G`, `isWZPair_campbell128`, `campbell128PiSqTerm`,
  `wzCompanionH_campbell128_eq`, `theorem_campbell_128_div_pi_sq`.

## Formalization Notes

In Section 6 (lines 1278--1286 of `qRamanujanV267.tex`), the displayed hypergeometric series for
$128/\pi^2$ of rate $256/729$ lists eight denominator parameters $1^5, (4/3)^2, 5/3$, omitting the
second copy of $5/3$ produced by `(1/2, 1, 2, 0, 1, 1, 1, 0)` in `\eqref{inputfor2764}`. The
printed summand diverges (`not_summable_campbell128PiSqUnrepairedTerm`); restoring $(5/3)^2$ yields
the convergent series summing to $128/\pi^2$ (`theorem_campbell_128_div_pi_sq`).
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Polynomial Topology

/-! ### Shared Pochhammer, multiplication, row-tail, and Euler Gamma limit helpers -/

section PochhammerHelpers

private lemma pochR_succ (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = (ascPochhammer ℝ n).eval a * (a + (n : ℝ)) :=
  ascPochhammer_succ_eval n a

private lemma pochR_succ_left (m : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (m + 1)).eval a = a * (ascPochhammer ℝ m).eval (a + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pochR_succ (m + 1) a, ih, pochR_succ m (a + 1)]; push_cast; ring

private lemma pochR_shift_one (m : ℕ) (a : ℝ) :
    a * (ascPochhammer ℝ (m + 1)).eval (a + 1) =
      (ascPochhammer ℝ (m + 1)).eval a * (a + 1 + (m : ℝ)) := by
  rw [ascPochhammer_eval_succ (m + 1) a]; push_cast; ring

private lemma pochR_shift_two (m : ℕ) (a : ℝ) :
    a * (a + 1) * (ascPochhammer ℝ (m + 1)).eval (a + 2) =
      (ascPochhammer ℝ m).eval a *
        (a + (m : ℝ)) * (a + 1 + (m : ℝ)) * (a + 2 + (m : ℝ)) := by
  have h1 := pochR_shift_one m (a + 1)
  have h2 := pochR_shift_one m a
  calc
    a * (a + 1) * (ascPochhammer ℝ (m + 1)).eval (a + 2)
        = a * ((a + 1) * (ascPochhammer ℝ (m + 1)).eval ((a + 1) + 1)) := by
          rw [show a + 2 = (a + 1) + 1 by ring]; ring
    _ = (a * (ascPochhammer ℝ (m + 1)).eval (a + 1)) * (a + 2 + (m : ℝ)) := by rw [h1]; ring
    _ = (ascPochhammer ℝ (m + 1)).eval a * (a + 1 + (m : ℝ)) * (a + 2 + (m : ℝ)) := by rw [h2]
    _ = _ := by rw [pochR_succ m a]

private lemma pochC_ofReal (n : ℕ) (a : ℝ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = Complex.ofReal ((ascPochhammer ℝ n).eval a) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma pochR_ne_zero (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (ascPochhammer ℝ n).eval a ≠ 0 := (ascPochhammer_pos n a ha).ne'

private lemma pochR_nonneg_of_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pochR_succ]; exact mul_nonneg ih (by positivity)

private lemma poch_shift_eq_div (a b : ℕ) :
    (ascPochhammer ℝ b).eval ((a : ℝ) + 1) =
      (ascPochhammer ℝ (a + b)).eval 1 / (ascPochhammer ℝ a).eval 1 := by
  rw [eq_div_iff (pochR_ne_zero a zero_lt_one), mul_comm, ascPochhammer_eval_one,
    ascPochhammer_eval_one, factorial_mul_ascPochhammer]

private lemma poch_two_mul (n : ℕ) :
    (ascPochhammer ℝ (2 * n)).eval 1 =
      4 ^ n * (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pochR_succ (2 * n + 1) 1,
      pochR_succ (2 * n) 1, ih, pow_succ, pochR_succ n (1 / 2), pochR_succ n 1]
    push_cast; ring

private lemma poch_three_mul (n : ℕ) :
    (ascPochhammer ℝ (3 * n)).eval 1 =
      27 ^ n * (ascPochhammer ℝ n).eval (1 / 3) * (ascPochhammer ℝ n).eval (2 / 3) *
        (ascPochhammer ℝ n).eval 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega, pochR_succ (3 * n + 1 + 1) 1,
      pochR_succ (3 * n + 1) 1, pochR_succ (3 * n) 1, ih, pow_succ,
      pochR_succ n (1 / 3), pochR_succ n (2 / 3), pochR_succ n 1]
    push_cast; ring

private lemma poch_three_mul_add_two (n : ℕ) :
    (ascPochhammer ℝ (3 * n + 2)).eval 1 =
      2 * 27 ^ n * (ascPochhammer ℝ n).eval (4 / 3) * (ascPochhammer ℝ n).eval (5 / 3) *
        (ascPochhammer ℝ n).eval 1 := by
  induction n with
  | zero => rw [Nat.mul_zero, zero_add, pochR_succ 1 1]; simp; norm_num
  | succ n ih =>
    rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 1 + 1 + 1 by omega,
      pochR_succ ((3 * n + 2) + 1 + 1) 1, pochR_succ ((3 * n + 2) + 1) 1,
      pochR_succ (3 * n + 2) 1, ih, pow_succ, pochR_succ n (4 / 3), pochR_succ n (5 / 3),
      pochR_succ n 1]
    push_cast; ring

private lemma poch_four_mul (n : ℕ) :
    (ascPochhammer ℝ (4 * n)).eval 1 =
      256 ^ n * (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) *
        (ascPochhammer ℝ n).eval (3 / 4) * (ascPochhammer ℝ n).eval 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega,
      pochR_succ (4 * n + 1 + 1 + 1) 1, pochR_succ (4 * n + 1 + 1) 1,
      pochR_succ (4 * n + 1) 1, pochR_succ (4 * n) 1, ih, pow_succ,
      pochR_succ n (1 / 4), pochR_succ n (1 / 2), pochR_succ n (3 / 4), pochR_succ n 1]
    push_cast; ring

private lemma pow_27_64 (n : ℕ) :
    (27 / 64 : ℝ) ^ n = (27 : ℝ) ^ n / ((4 : ℝ) ^ n) ^ 3 := by
  rw [div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num

private lemma pow_256_729 (n : ℕ) :
    (256 / 729 : ℝ) ^ n = (256 : ℝ) ^ n / ((27 : ℝ) ^ n) ^ 2 := by
  rw [div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num

private lemma pochR_eval_eq_prod_range (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ n).eval a = ∏ j ∈ Finset.range n, (a + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ m ∈ Finset.range M, r ^ m ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  induction M with
  | zero => simp [h1r.le]
  | succ M ih =>
    rw [Finset.sum_range_succ']
    have hmul : r * (∑ m ∈ Finset.range M, r ^ m) ≤ r * (1 - r)⁻¹ :=
      mul_le_mul_of_nonneg_left ih hr0
    have hident : r * (1 - r)⁻¹ + 1 = (1 - r)⁻¹ := by field_simp [h1r.ne']; ring
    have hsum : (∑ k ∈ Finset.range M, r ^ (k + 1)) + r ^ 0 =
        r * (∑ k ∈ Finset.range M, r ^ k) + 1 := by
      rw [pow_zero, Finset.mul_sum]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun k _ ↦ pow_succ' r k)
    linarith

private lemma sum_Ico_one_eq_sum_range_pred (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, f k = ∑ m ∈ Finset.range (N - 1), f (m + 1) := by
  cases N with
  | zero => simp
  | succ M =>
    simp only [Nat.add_sub_cancel]
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_range_succ]

private lemma seed_bound_of_step {f : ℕ → ℝ} {c r : ℝ} (hr : 0 ≤ r) {N : ℕ}
    (hf0 : f 1 ≤ c)
    (hstep : ∀ m : ℕ, m + 1 ≤ N → f (m + 1 + 1) ≤ f (m + 1) * r) :
    ∀ m : ℕ, m + 1 ≤ N → f (m + 1) ≤ c * r ^ m := by
  intro m hm
  induction m with
  | zero => simpa using hf0
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    exact (hstep m (by omega)).trans (mul_le_mul_of_nonneg_right (ih (by omega)) hr)

private lemma ekhad_prefactor_ind {p₁ p₂ : ℕ → ℂ} {A : ℕ → ℝ} {c : ℂ}
    (h1 : c * (-1 : ℂ) = (A 1 : ℂ))
    (hstep : ∀ k : ℕ, 1 ≤ k →
      (A (k + 1) : ℂ) = (A k : ℂ) * (-1 : ℂ) * (p₁ k / p₂ k))
    {n : ℕ} (hn : 1 ≤ n) :
    c * ((-1 : ℂ) ^ n * (∏ i ∈ Finset.Ico 1 n, p₁ i / p₂ i)) = (A n : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [Finset.prod_Ico_succ_top hm1 _, pow_succ (-1 : ℂ) (m + 1), hstep (m + 1) hm1, ← ih hm1]
    ring

private lemma tendsto_row_sum_of_seed_bound {F Seed : ℕ → ℕ → ℝ} {L r : ℝ}
    (hfac : ∀ N k : ℕ, F N k = F N 0 * Seed N k)
    (hseed_nonneg : ∀ N k : ℕ, 0 ≤ Seed N k)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ ⦃N : ℕ⦄, 1 ≤ N → ∀ m : ℕ, m + 1 ≤ N →
      Seed N (m + 1) ≤ (1 / (N : ℝ)) * r ^ m)
    (hF0 : Tendsto (fun N : ℕ ↦ F N 0) atTop (nhds L)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, F N k) atTop (nhds L) := by
  have htail : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Ico 1 N, Seed N k) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N ↦
      Finset.sum_nonneg fun k _ ↦ hseed_nonneg N k) ?_
      ((tendsto_const_nhds (x := (1 - r)⁻¹)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [sum_Ico_one_eq_sum_range_pred]
    calc
      ∑ m ∈ Finset.range (N - 1), Seed N (m + 1)
          ≤ ∑ m ∈ Finset.range (N - 1), (1 / (N : ℝ)) * r ^ m := by
            refine Finset.sum_le_sum fun m hm ↦ hbound hN m ?_
            have := Finset.mem_range.mp hm; omega
      _ = (1 / (N : ℝ)) * ∑ m ∈ Finset.range (N - 1), r ^ m := by rw [← Finset.mul_sum]
      _ ≤ (1 / (N : ℝ)) * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_geom_le_inv_one_sub hr0 hr1 (N - 1)) (by positivity)
      _ = (1 - r)⁻¹ / (N : ℝ) := by ring
  have hrow : Tendsto (fun N : ℕ ↦ F N 0 * (1 + ∑ k ∈ Finset.Ico 1 N, Seed N k))
      atTop (nhds (L * (1 + 0))) :=
    hF0.mul ((tendsto_const_nhds (x := (1 : ℝ))).add htail)
  rw [add_zero, mul_one] at hrow
  refine hrow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_one,
    Finset.sum_congr rfl fun k _ ↦ hfac N k, ← Finset.mul_sum]
  ring

private lemma tendsto_rpow_mul_poch_div_factorial {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - s) *
      ((ascPochhammer ℝ N).eval s / (N.factorial : ℝ))) atTop (nhds (Real.Gamma s)⁻¹) := by
  have hGs_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hGseq : Tendsto (fun N : ℕ ↦ (Real.GammaSeq s N)⁻¹) atTop (nhds (Real.Gamma s)⁻¹) :=
    (Real.GammaSeq_tendsto_Gamma s).inv₀ hGs_ne
  have hrat : Tendsto (fun N : ℕ ↦ (1 + s / (N : ℝ))⁻¹) atTop (nhds ((1 + 0)⁻¹)) :=
    (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
  have hprod := hrat.mul hGseq
  rw [add_zero, inv_one, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hsN_pos : 0 < s + (N : ℝ) := by linarith
  have hprod_eq : (∏ j ∈ Finset.range (N + 1), (s + (j : ℝ))) =
      (ascPochhammer ℝ N).eval s * (s + (N : ℝ)) := by
    rw [Finset.prod_range_succ, ← pochR_eval_eq_prod_range]
  have hdiv_rpow : (N : ℝ) / (N : ℝ) ^ s = (N : ℝ) ^ (1 - s) := by
    rw [Real.rpow_sub hN_pos, Real.rpow_one]
  have h1sN : (1 + s / (N : ℝ))⁻¹ = (N : ℝ) / (s + (N : ℝ)) := by
    rw [show 1 + s / (N : ℝ) = (s + (N : ℝ)) / (N : ℝ) by field_simp [hN_pos.ne']; ring, inv_div]
  dsimp only [Real.GammaSeq]
  rw [hprod_eq, h1sN, inv_div, ← hdiv_rpow]
  field_simp [hsN_pos.ne', (Real.rpow_pos_of_pos hN_pos s).ne', hfac_ne]

end PochhammerHelpers

/-! ### Guillera's $48/\pi^2$ WZ pair and evaluation of rate $27/64$ -/

section Guillera2764

/-- The hypergeometric seed
$\left[\begin{smallmatrix} 1/2, 1/2, 2n \\ n + 1, n + 1, 1 \end{smallmatrix}\right]_k$
to which `EKHAD`-normalization is applied in Section 6 (`\eqref{EKHADfor2764}`). -/
noncomputable def guillera2764Seed (n k : ℕ) : ℝ :=
  ((ascPochhammer ℝ k).eval (1 / 2) ^ 2 * (ascPochhammer ℝ k).eval (2 * (n : ℝ))) /
    ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) ^ 2 * (ascPochhammer ℝ k).eval 1)

/-- Definitional expansion of `guillera2764Seed`. -/
theorem guillera2764Seed_def (n k : ℕ) :
    guillera2764Seed n k =
      ((ascPochhammer ℝ k).eval (1 / 2) ^ 2 * (ascPochhammer ℝ k).eval (2 * (n : ℝ))) /
        ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) ^ 2 * (ascPochhammer ℝ k).eval 1) := by rfl

/-- Guillera's $F(n, k)$ as printed in Section 6:
$\left[\begin{smallmatrix} 1/2, 1/2, 1/2, 1 + k/2, 1/2 + k/2 \\ 1, 1, 1, k + 1, k + 1
\end{smallmatrix}\right]_n \left[\begin{smallmatrix} 1/2, 1/2 \\ 1, 1 \end{smallmatrix}\right]_k
\frac{96 n^3}{2n + k}$. -/
noncomputable def guillera2764PrintedF (n k : ℕ) : ℝ :=
  (((ascPochhammer ℝ n).eval (1 / 2) ^ 3 *
      (ascPochhammer ℝ n).eval (1 + (k : ℝ) / 2) *
      (ascPochhammer ℝ n).eval (1 / 2 + (k : ℝ) / 2)) /
    ((ascPochhammer ℝ n).eval 1 ^ 3 * (ascPochhammer ℝ n).eval ((k : ℝ) + 1) ^ 2)) *
    ((ascPochhammer ℝ k).eval (1 / 2) ^ 2 / (ascPochhammer ℝ k).eval 1 ^ 2) *
    (96 * (n : ℝ) ^ 3 / (2 * (n : ℝ) + (k : ℝ)))

/-- Definitional expansion of `guillera2764PrintedF`. -/
theorem guillera2764PrintedF_def (n k : ℕ) :
    guillera2764PrintedF n k =
      (((ascPochhammer ℝ n).eval (1 / 2) ^ 3 *
          (ascPochhammer ℝ n).eval (1 + (k : ℝ) / 2) *
          (ascPochhammer ℝ n).eval (1 / 2 + (k : ℝ) / 2)) /
        ((ascPochhammer ℝ n).eval 1 ^ 3 * (ascPochhammer ℝ n).eval ((k : ℝ) + 1) ^ 2)) *
        ((ascPochhammer ℝ k).eval (1 / 2) ^ 2 / (ascPochhammer ℝ k).eval 1 ^ 2) *
        (96 * (n : ℝ) ^ 3 / (2 * (n : ℝ) + (k : ℝ))) := by rfl

/-- Normalized $F$-component $48 n^2 \frac{(1/2)_n^4}{(1)_n^4} \mathrm{seed}(n, k)$ of Guillera's
$27/64$-rate WZ pair. -/
noncomputable def guillera2764F (n k : ℕ) : ℝ :=
  48 * (n : ℝ) ^ 2 * ((ascPochhammer ℝ n).eval (1 / 2) ^ 4 / (ascPochhammer ℝ n).eval 1 ^ 4) *
    guillera2764Seed n k

/-- Definitional expansion of `guillera2764F`. -/
theorem guillera2764F_def (n k : ℕ) :
    guillera2764F n k =
      48 * (n : ℝ) ^ 2 * ((ascPochhammer ℝ n).eval (1 / 2) ^ 4 / (ascPochhammer ℝ n).eval 1 ^ 4) *
        guillera2764Seed n k := by rfl

/-- Companion $G$-component of Guillera's $27/64$-rate WZ pair. -/
noncomputable def guillera2764G (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    12 * ((ascPochhammer ℝ n).eval (1 / 2) ^ 4 / (ascPochhammer ℝ n).eval 1 ^ 4) *
      (2 * (n : ℝ) * (4 * (n : ℝ) + 1) * ((m : ℝ) + 1) +
        (6 * (n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2) *
      (((ascPochhammer ℝ m).eval (2 * (n : ℝ) + 1) *
          (ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 2) /
        ((ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) ^ 2 *
          (ascPochhammer ℝ (m + 1)).eval 1))

@[simp]
theorem guillera2764G_zero (n : ℕ) : guillera2764G n 0 = 0 := by rfl

/-- Step-index formula for `guillera2764G n (m + 1)`. -/
theorem guillera2764G_succ (n m : ℕ) :
    guillera2764G n (m + 1) =
      12 * ((ascPochhammer ℝ n).eval (1 / 2) ^ 4 / (ascPochhammer ℝ n).eval 1 ^ 4) *
        (2 * (n : ℝ) * (4 * (n : ℝ) + 1) * ((m : ℝ) + 1) +
           (6 * (n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2) *
        (((ascPochhammer ℝ m).eval (2 * (n : ℝ) + 1) *
            (ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 2) /
          ((ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) ^ 2 *
            (ascPochhammer ℝ (m + 1)).eval 1)) := by rfl

private lemma poch_interleave_two (n k : ℕ) :
    (ascPochhammer ℝ n).eval (1 + (k : ℝ) / 2) *
        (ascPochhammer ℝ n).eval (1 / 2 + (k : ℝ) / 2) *
        (ascPochhammer ℝ k).eval 1 * (2 * (n : ℝ)) =
      (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval 1 *
        (ascPochhammer ℝ k).eval (2 * (n : ℝ)) * (2 * (n : ℝ) + (k : ℝ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_div, add_zero, ascPochhammer_zero, eval_one, mul_one]; ring
  | succ k ih =>
    have h1 : (ascPochhammer ℝ n).eval (1 / 2 + ((k + 1 : ℕ) : ℝ) / 2) =
        (ascPochhammer ℝ n).eval (1 + (k : ℝ) / 2) := by congr 1; push_cast; ring
    have h2 : (1 + ((k + 1 : ℕ) : ℝ) / 2) = (1 / 2 + (k : ℝ) / 2) + 1 := by push_cast; ring
    rw [h1, h2, pochR_succ k (2 * (n : ℝ)), pochR_succ k 1]
    apply mul_left_cancel₀ (show (1 / 2 + (k : ℝ) / 2) ≠ 0 by positivity)
    have hlhs : (1 / 2 + (k : ℝ) / 2) *
        ((ascPochhammer ℝ n).eval ((1 / 2 + (k : ℝ) / 2) + 1) *
          (ascPochhammer ℝ n).eval (1 + (k : ℝ) / 2) *
          ((ascPochhammer ℝ k).eval 1 * (1 + (k : ℝ))) * (2 * (n : ℝ))) =
        ((1 / 2 + (k : ℝ) / 2) * (ascPochhammer ℝ n).eval ((1 / 2 + (k : ℝ) / 2) + 1)) *
          (ascPochhammer ℝ n).eval (1 + (k : ℝ) / 2) *
          (ascPochhammer ℝ k).eval 1 * (2 * (n : ℝ)) * (1 + (k : ℝ)) := by ring
    rw [hlhs, ascPochhammer_eval_succ n (1 / 2 + (k : ℝ) / 2)]
    calc
      (ascPochhammer ℝ n).eval (1 / 2 + (k : ℝ) / 2) * (1 / 2 + (k : ℝ) / 2 + (n : ℝ)) *
          (ascPochhammer ℝ n).eval (1 + (k : ℝ) / 2) *
          (ascPochhammer ℝ k).eval 1 * (2 * (n : ℝ)) * (1 + (k : ℝ))
          = ((ascPochhammer ℝ n).eval (1 + (k : ℝ) / 2) *
              (ascPochhammer ℝ n).eval (1 / 2 + (k : ℝ) / 2) *
              (ascPochhammer ℝ k).eval 1 * (2 * (n : ℝ))) *
            (1 / 2 + (k : ℝ) / 2 + (n : ℝ)) * (1 + (k : ℝ)) := by ring
      _ = ((ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval 1 *
            (ascPochhammer ℝ k).eval (2 * (n : ℝ)) * (2 * (n : ℝ) + (k : ℝ))) *
            (1 / 2 + (k : ℝ) / 2 + (n : ℝ)) * (1 + (k : ℝ)) := by rw [ih]
      _ = _ := by push_cast; ring

/-- Exact equality between Guillera's printed $F(n, k)$ and the `EKHAD`-normalized seed expression
`guillera2764F n k` for all $n, k \in \mathbb{N}$. -/
theorem guillera2764PrintedF_eq_guillera2764F (n k : ℕ) :
    guillera2764PrintedF n k = guillera2764F n k := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [guillera2764PrintedF_def, guillera2764F_def]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h2n : 2 * (n : ℝ) ≠ 0 := by positivity
    have h2nk : 2 * (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have hp1n : (ascPochhammer ℝ n).eval 1 ≠ 0 := pochR_ne_zero n zero_lt_one
    have hp1k : (ascPochhammer ℝ k).eval 1 ≠ 0 := pochR_ne_zero k zero_lt_one
    have hp1nk : (ascPochhammer ℝ (n + k)).eval 1 ≠ 0 := pochR_ne_zero (n + k) zero_lt_one
    have hAB : (ascPochhammer ℝ n).eval (1 + (k : ℝ) / 2) *
          (ascPochhammer ℝ n).eval (1 / 2 + (k : ℝ) / 2) =
        ((ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval 1 *
          (ascPochhammer ℝ k).eval (2 * (n : ℝ)) * (2 * (n : ℝ) + (k : ℝ))) /
        ((ascPochhammer ℝ k).eval 1 * (2 * (n : ℝ))) := by
      rw [eq_div_iff (mul_ne_zero hp1k h2n)]; linear_combination poch_interleave_two n k
    have hkn : (ascPochhammer ℝ n).eval ((k : ℝ) + 1) =
        (ascPochhammer ℝ (n + k)).eval 1 / (ascPochhammer ℝ k).eval 1 := by
      rw [poch_shift_eq_div k n, add_comm]
    rw [guillera2764PrintedF_def, guillera2764F_def, guillera2764Seed_def,
      mul_assoc ((ascPochhammer ℝ n).eval (1 / 2) ^ 3), hAB, hkn, poch_shift_eq_div n k]
    field_simp [hn_pos.ne', h2n, h2nk, hp1n, hp1k, hp1nk]; ring

/-- First recurrence polynomial $p_1(n) = (2n + 1)^4$ for `EKHAD`-normalization of
`guillera2764Seed`. -/
def guillera2764P1 (n : ℕ) : ℂ := (2 * (n : ℂ) + 1) ^ 4

/-- Definitional expansion of `guillera2764P1`. -/
theorem guillera2764P1_def (n : ℕ) : guillera2764P1 n = (2 * (n : ℂ) + 1) ^ 4 := by rfl

/-- Second recurrence polynomial $p_2(n) = -16 n^2 (n + 1)^2$ for `EKHAD`-normalization of
`guillera2764Seed`. -/
def guillera2764P2 (n : ℕ) : ℂ := -16 * (n : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2

/-- Definitional expansion of `guillera2764P2`. -/
theorem guillera2764P2_def (n : ℕ) :
    guillera2764P2 n = -16 * (n : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2 := by rfl

/-- Unnormalized companion certificate produced by Zeilberger's algorithm on `guillera2764Seed`. -/
noncomputable def guillera2764RawG (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    4 * ((n : ℝ) + 1) ^ 2 *
      (2 * (n : ℝ) * (4 * (n : ℝ) + 1) * ((m : ℝ) + 1) +
        (6 * (n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2) *
      (((ascPochhammer ℝ m).eval (2 * (n : ℝ) + 1) *
          (ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 2) /
        ((ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) ^ 2 *
          (ascPochhammer ℝ (m + 1)).eval 1))

@[simp]
theorem guillera2764RawG_zero (n : ℕ) : guillera2764RawG n 0 = 0 := by rfl

/-- Step-index formula for `guillera2764RawG n (m + 1)`. -/
theorem guillera2764RawG_succ (n m : ℕ) :
    guillera2764RawG n (m + 1) =
      4 * ((n : ℝ) + 1) ^ 2 *
        (2 * (n : ℝ) * (4 * (n : ℝ) + 1) * ((m : ℝ) + 1) +
          (6 * (n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2) *
        (((ascPochhammer ℝ m).eval (2 * (n : ℝ) + 1) *
            (ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 2) /
          ((ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) ^ 2 *
            (ascPochhammer ℝ (m + 1)).eval 1)) := by rfl

private lemma guillera2764Seed_ekhad_recurrence_real (n k : ℕ) :
    (2 * (n : ℝ) + 1) ^ 4 * guillera2764Seed (n + 1) k +
        (-16 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) * guillera2764Seed n k =
      guillera2764RawG n (k + 1) - guillera2764RawG n k := by
  cases k with
  | zero =>
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [guillera2764Seed_def, ascPochhammer_zero, eval_one, guillera2764RawG_zero,
      guillera2764RawG_succ, Nat.cast_zero, zero_add, ascPochhammer_one, eval_X, one_pow, mul_one,
      one_mul, sub_zero]
    field_simp [hn1]; ring
  | succ m =>
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hnm2 : ((n : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hm2 : (1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hn2m : ((n : ℝ) + 2 + (m : ℝ)) ≠ 0 := by positivity
    have hp_n1 : (ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) ≠ 0 :=
      pochR_ne_zero (m + 1) (by positivity)
    have hp_1 : (ascPochhammer ℝ (m + 1)).eval 1 ≠ 0 := pochR_ne_zero (m + 1) zero_lt_one
    have h2n_succ : (ascPochhammer ℝ (m + 1)).eval (2 * ((n + 1 : ℕ) : ℝ)) =
        ((ascPochhammer ℝ m).eval (2 * (n : ℝ) + 1) *
          (2 * (n : ℝ) + 1 + (m : ℝ)) * (2 * (n : ℝ) + 2 + (m : ℝ))) / (2 * (n : ℝ) + 1) := by
      rw [eq_div_iff h2n1, show (2 * ((n + 1 : ℕ) : ℝ)) = (2 * (n : ℝ) + 1) + 1 by push_cast; ring,
        mul_comm _ (2 * (n : ℝ) + 1), pochR_shift_one m (2 * (n : ℝ) + 1),
        pochR_succ m (2 * (n : ℝ) + 1)]; ring
    have hn1_succ : (ascPochhammer ℝ (m + 1)).eval (((n + 1 : ℕ) : ℝ) + 1) =
        ((ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) *
          ((n : ℝ) + 2 + (m : ℝ))) / ((n : ℝ) + 1) := by
      rw [eq_div_iff hn1, show (((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + 1) + 1 by push_cast; ring,
        mul_comm _ ((n : ℝ) + 1), pochR_shift_one m ((n : ℝ) + 1)]; ring
    rw [guillera2764Seed_def, guillera2764Seed_def, guillera2764RawG_succ, guillera2764RawG_succ,
      pochR_succ_left m (2 * (n : ℝ)), h2n_succ, hn1_succ, pochR_succ (m + 1) (1 / 2),
      pochR_succ (m + 1) ((n : ℝ) + 1), pochR_succ (m + 1) 1, pochR_succ m (2 * (n : ℝ) + 1)]
    field_simp [hn1, h2n1, hnm2, hm2, hn2m, hp_n1, hp_1]; push_cast; ring

/-- First-order Zeilberger recurrence on `guillera2764Seed` producing the
`EKHAD`-normalized pair. -/
theorem guillera2764Seed_ekhad_recurrence (n k : ℕ) :
    guillera2764P1 n * (guillera2764Seed (n + 1) k : ℂ) +
        guillera2764P2 n * (guillera2764Seed n k : ℂ) =
      (guillera2764RawG n (k + 1) : ℂ) - (guillera2764RawG n k : ℂ) := by
  rw [guillera2764P1_def, guillera2764P2_def]
  exact_mod_cast guillera2764Seed_ekhad_recurrence_real n k

/-- The `EKHAD`-normalized pair built from `guillera2764Seed` satisfies the WZ difference equation
for all $n \ge 1$ and $k \in \mathbb{N}$. -/
theorem isWZPair_ekhadNormalize_guillera2764 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF guillera2764P1 guillera2764P2 (fun m j ↦ (guillera2764Seed m j : ℂ)) (n + 1) k -
        ekhadNormalizeF guillera2764P1 guillera2764P2
          (fun m j ↦ (guillera2764Seed m j : ℂ)) n k =
      ekhadNormalizeG guillera2764P1 guillera2764P2
          (fun m j ↦ (guillera2764RawG m j : ℂ)) n (k + 1) -
        ekhadNormalizeG guillera2764P1 guillera2764P2
          (fun m j ↦ (guillera2764RawG m j : ℂ)) n k := by
  refine isWZPair_ekhadNormalize guillera2764Seed_ekhad_recurrence (fun m hm ↦ ?_) hn k
  rw [guillera2764P2_def]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0)) (pow_ne_zero 2 hm1)

/-- For all $n \ge 1$, `guillera2764F n k` equals $(-3)$ times `ekhadNormalizeF` applied to
`guillera2764Seed`. -/
theorem guillera2764F_eq_mul_ekhadNormalizeF {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (guillera2764F n k : ℂ) =
      (-3 : ℂ) * ekhadNormalizeF guillera2764P1 guillera2764P2
        (fun m j ↦ (guillera2764Seed m j : ℂ)) n k := by
  have hpre : (-3 : ℂ) * ((-1 : ℂ) ^ n *
        (∏ i ∈ Finset.Ico 1 n, guillera2764P1 i / guillera2764P2 i)) =
      ((48 * (n : ℝ) ^ 2 *
        ((ascPochhammer ℝ n).eval (1 / 2) ^ 4 / (ascPochhammer ℝ n).eval 1 ^ 4) : ℝ) : ℂ) := by
    refine ekhad_prefactor_ind (A := fun m ↦ 48 * (m : ℝ) ^ 2 *
      ((ascPochhammer ℝ m).eval (1 / 2) ^ 4 / (ascPochhammer ℝ m).eval 1 ^ 4)) ?_ (fun m hm ↦ ?_) hn
    · simp only [ascPochhammer_one, eval_X, Nat.cast_one, one_pow, mul_one]; push_cast; ring
    · have hp1 : (ascPochhammer ℝ m).eval 1 ≠ 0 := pochR_ne_zero m zero_lt_one
      have hmR : (m : ℝ) ≠ 0 := by positivity
      have hm1R : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hstep :
          ((48 * ((m + 1 : ℕ) : ℝ) ^ 2 * ((ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 4 /
            (ascPochhammer ℝ (m + 1)).eval 1 ^ 4) : ℝ) : ℂ) =
          ((48 * (m : ℝ) ^ 2 * ((ascPochhammer ℝ m).eval (1 / 2) ^ 4 /
            (ascPochhammer ℝ m).eval 1 ^ 4) : ℝ) : ℂ) * (-1 : ℂ) *
            (guillera2764P1 m / guillera2764P2 m) := by
        have hR : 48 * ((m + 1 : ℕ) : ℝ) ^ 2 * ((ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 4 /
              (ascPochhammer ℝ (m + 1)).eval 1 ^ 4) =
            (48 * (m : ℝ) ^ 2 * ((ascPochhammer ℝ m).eval (1 / 2) ^ 4 /
              (ascPochhammer ℝ m).eval 1 ^ 4)) * (-1) *
              ((2 * (m : ℝ) + 1) ^ 4 / (-16 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2)) := by
          rw [pochR_succ m (1 / 2), pochR_succ m 1]; field_simp [hp1, hmR, hm1R]; push_cast; ring
        rw [guillera2764P1_def, guillera2764P2_def]
        have hC := congrArg Complex.ofReal hR
        simpa [Complex.ofReal_mul, Complex.ofReal_div] using hC
      exact hstep
  rw [guillera2764F_def, Complex.ofReal_mul, ← hpre, ekhadNormalizeF_def]; ring

/-- Real-valued discrete WZ difference equation for `(guillera2764F, guillera2764G)`. -/
theorem guillera2764_wz_eq (n k : ℕ) :
    guillera2764F (n + 1) k - guillera2764F n k =
      guillera2764G n (k + 1) - guillera2764G n k := by
  have hrec := guillera2764Seed_ekhad_recurrence_real n k
  have hp1n : (ascPochhammer ℝ n).eval 1 ≠ 0 := pochR_ne_zero n zero_lt_one
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  set S : ℝ := 3 * ((ascPochhammer ℝ n).eval (1 / 2) ^ 4 / (ascPochhammer ℝ n).eval 1 ^ 4) /
    ((n : ℝ) + 1) ^ 2
  have hFn1 : guillera2764F (n + 1) k = S * ((2 * (n : ℝ) + 1) ^ 4 * guillera2764Seed (n + 1) k) :=
    by dsimp only [S]; rw [guillera2764F_def, pochR_succ n (1 / 2), pochR_succ n 1]
       field_simp [hp1n, hn1]; push_cast; ring
  have hFn : -guillera2764F n k =
      S * ((-16 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) * guillera2764Seed n k) := by
    dsimp only [S]; rw [guillera2764F_def]; field_simp [hp1n, hn1]; ring
  have hG : ∀ j : ℕ, guillera2764G n j = S * guillera2764RawG n j := fun j ↦ by
    cases j with
    | zero => simp
    | succ m =>
      dsimp only [S]; rw [guillera2764G_succ, guillera2764RawG_succ]; field_simp [hp1n, hn1]; ring
  rw [sub_eq_add_neg, hFn1, hFn, ← mul_add, hrec, hG (k + 1), hG k, mul_sub]

/-- `(guillera2764F, guillera2764G)` is a Wilf--Zeilberger pair over $\mathbb{C}$. -/
theorem isWZPair_guillera2764 :
    IsWZPair (fun n k ↦ (guillera2764F n k : ℂ)) (fun n k ↦ (guillera2764G n k : ℂ)) := by
  rw [isWZPair_iff]; intro n k; exact_mod_cast guillera2764_wz_eq n k

/-- Summand $\left(\frac{27}{64}\right)^n
\left[\begin{smallmatrix} 1/3, 1/2, 1/2, 1/2, 2/3 \\ 1, 1, 1, 1, 1 \end{smallmatrix}\right]_n
(74n^2 + 27n + 3)$ of Guillera's series for $48/\pi^2$. -/
noncomputable def guillera48PiSqTerm (n : ℕ) : ℝ :=
  (27 / 64 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 3) * (ascPochhammer ℝ n).eval (1 / 2) ^ 3 *
      (ascPochhammer ℝ n).eval (2 / 3)) / (ascPochhammer ℝ n).eval 1 ^ 5) *
    (74 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 3)

/-- Definitional expansion of `guillera48PiSqTerm`. -/
theorem guillera48PiSqTerm_def (n : ℕ) :
    guillera48PiSqTerm n =
      (27 / 64 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 3) *
        (ascPochhammer ℝ n).eval (1 / 2) ^ 3 * (ascPochhammer ℝ n).eval (2 / 3)) /
        (ascPochhammer ℝ n).eval 1 ^ 5) * (74 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 3) := by rfl

/-- Representation of `guillera48PiSqTerm` via `Hypergeometric.generalizedCoeff` (`₅F₄`). -/
theorem guillera48PiSqTerm_eq_generalizedCoeff (n : ℕ) :
    guillera48PiSqTerm n =
      Hypergeometric.generalizedCoeff
        ![(1 / 3 : ℝ), 1 / 2, 1 / 2, 1 / 2, 2 / 3] ![(1 : ℝ), 1, 1, 1] (27 / 64) n *
        (74 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 3) := by
  rw [guillera48PiSqTerm_def, Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    ascPochhammer_eval_one, mul_one]; ring

private noncomputable def guilleraBase (n : ℕ) : ℝ :=
  (27 / 64 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 3) * (ascPochhammer ℝ n).eval (1 / 2) ^ 3 *
    (ascPochhammer ℝ n).eval (2 / 3)) / (ascPochhammer ℝ n).eval 1 ^ 5)

private lemma guillera2764F_succ_diag_eq (n : ℕ) :
    guillera2764F (n + 1) n = 3 * (2 * (n : ℝ) + 1) * (3 * (n : ℝ) + 1) * guilleraBase n := by
  have ha1 : (2 * ((n + 1 : ℕ) : ℝ)) = ((2 * n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h1 : (ascPochhammer ℝ n).eval (2 * ((n + 1 : ℕ) : ℝ)) =
      ((ascPochhammer ℝ (3 * n)).eval 1 * (1 + (3 * (n : ℝ)))) /
      ((ascPochhammer ℝ (2 * n)).eval 1 * (1 + (2 * (n : ℝ)))) := by
    rw [ha1, poch_shift_eq_div (2 * n + 1) n, show 2 * n + 1 + n = 3 * n + 1 by omega,
      pochR_succ (3 * n) 1, pochR_succ (2 * n) 1]; push_cast; rfl
  have h2 : (ascPochhammer ℝ n).eval (((n + 1 : ℕ) : ℝ) + 1) =
      ((ascPochhammer ℝ (2 * n)).eval 1 * (1 + (2 * (n : ℝ)))) /
      ((ascPochhammer ℝ n).eval 1 * (1 + (n : ℝ))) := by
    rw [poch_shift_eq_div (n + 1) n, show n + 1 + n = 2 * n + 1 by omega,
      pochR_succ (2 * n) 1, pochR_succ n 1]; push_cast; rfl
  rw [guillera2764F_def, guillera2764Seed_def, h1, h2, poch_three_mul n, poch_two_mul n,
    pochR_succ n (1 / 2), pochR_succ n 1]
  dsimp only [guilleraBase]; rw [pow_27_64 n]
  field_simp [pochR_ne_zero n zero_lt_one, pochR_ne_zero n (by norm_num : (0 : ℝ) < 1 / 2),
    show (1 + (n : ℝ)) ≠ 0 by positivity, show (1 + 2 * (n : ℝ)) ≠ 0 by positivity,
    show ((4 : ℝ) ^ n) ≠ 0 by positivity]
  push_cast; ring

private lemma guillera2764G_diag_eq (n : ℕ) :
    guillera2764G n n = 4 * (n : ℝ) * (14 * (n : ℝ) + 3) * guilleraBase n := by
  cases n with
  | zero => simp
  | succ m =>
    have ha1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) = ((2 * (m + 1) : ℕ) : ℝ) + 1 := by push_cast; ring
    have h3m : (ascPochhammer ℝ (3 * (m + 1))).eval 1 =
        (ascPochhammer ℝ (2 * (m + 1) + m)).eval 1 * (1 + ((2 * (m + 1) + m : ℕ) : ℝ)) := by
      rw [← pochR_succ (2 * (m + 1) + m) 1, show 2 * (m + 1) + m + 1 = 3 * (m + 1) by omega]
    have h1 : (ascPochhammer ℝ m).eval (2 * ((m + 1 : ℕ) : ℝ) + 1) =
        (ascPochhammer ℝ (3 * (m + 1))).eval 1 /
        ((ascPochhammer ℝ (2 * (m + 1))).eval 1 * (1 + ((2 * (m + 1) + m : ℕ) : ℝ))) := by
      rw [ha1, poch_shift_eq_div (2 * (m + 1)) m, h3m]
      field_simp [show (1 + ((2 * (m + 1) + m : ℕ) : ℝ)) ≠ 0 by positivity,
        pochR_ne_zero (2 * (m + 1)) zero_lt_one]
    have h2 : (ascPochhammer ℝ (m + 1)).eval (((m + 1 : ℕ) : ℝ) + 1) =
        (ascPochhammer ℝ (2 * (m + 1))).eval 1 / (ascPochhammer ℝ (m + 1)).eval 1 := by
      rw [poch_shift_eq_div (m + 1) (m + 1), show m + 1 + (m + 1) = 2 * (m + 1) by omega]
    rw [guillera2764G_succ, h1, h2, poch_three_mul (m + 1), poch_two_mul (m + 1)]
    dsimp only [guilleraBase]; rw [pow_27_64 (m + 1)]
    field_simp [pochR_ne_zero (m + 1) zero_lt_one,
      pochR_ne_zero (m + 1) (by norm_num : (0 : ℝ) < 1 / 2),
      show (1 + ((2 * (m + 1) + m : ℕ) : ℝ)) ≠ 0 by positivity,
      show ((4 : ℝ) ^ (m + 1)) ≠ 0 by positivity]
    push_cast; ring

/-- Companion diagonal evaluation $H(n, 0) = \text{guillera48PiSqTerm}(n)$ for Guillera's
$27/64$-rate WZ pair. -/
theorem wzCompanionH_guillera2764_eq (n : ℕ) :
    wzCompanionH (fun m k ↦ (guillera2764F m k : ℂ))
        (fun m k ↦ (guillera2764G m k : ℂ)) n 0 =
      (guillera48PiSqTerm n : ℂ) := by
  rw [wzCompanionH_def, add_zero]
  suffices h : guillera2764F (n + 1) n + guillera2764G n n = guillera48PiSqTerm n by
    exact_mod_cast h
  rw [guillera2764F_succ_diag_eq, guillera2764G_diag_eq, guillera48PiSqTerm_def]
  dsimp only [guilleraBase]; ring

private lemma guillera2764Seed_nonneg (N k : ℕ) : 0 ≤ guillera2764Seed N k := by
  rw [guillera2764Seed_def]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (pochR_nonneg_of_nonneg k (by positivity)))
    (mul_nonneg (sq_nonneg _) (ascPochhammer_pos k 1 zero_lt_one).le)

private lemma guillera2764Seed_bound {N : ℕ} (hN : 1 ≤ N) :
    ∀ m : ℕ, m + 1 ≤ N → guillera2764Seed N (m + 1) ≤ (1 / (N : ℝ)) * (3 / 4 : ℝ) ^ m := by
  refine seed_bound_of_step (by norm_num) ?_ fun m hm ↦ ?_
  · rw [guillera2764Seed_def]; simp only [ascPochhammer_one, eval_X, one_div, mul_one]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hN_pos]; nlinarith
  · have hstep : guillera2764Seed N (m + 1 + 1) = guillera2764Seed N (m + 1) *
        (((1 / 2 + ((m + 1 : ℕ) : ℝ)) / (1 + ((m + 1 : ℕ) : ℝ))) *
          (((1 / 2 + ((m + 1 : ℕ) : ℝ)) * (2 * (N : ℝ) + ((m + 1 : ℕ) : ℝ))) /
            (((N : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) ^ 2))) := by
      rw [guillera2764Seed_def, guillera2764Seed_def, pochR_succ (m + 1) (1 / 2),
        pochR_succ (m + 1) (2 * (N : ℝ)), pochR_succ (m + 1) ((N : ℝ) + 1), pochR_succ (m + 1) 1]
      field_simp [pochR_ne_zero (m + 1) (show (0 : ℝ) < (N : ℝ) + 1 by positivity),
        pochR_ne_zero (m + 1) zero_lt_one, show (1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 by positivity,
        show ((N : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 by positivity]
    have hf1 : (1 / 2 + ((m + 1 : ℕ) : ℝ)) / (1 + ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hf2 : ((1 / 2 + ((m + 1 : ℕ) : ℝ)) * (2 * (N : ℝ) + ((m + 1 : ℕ) : ℝ))) /
        (((N : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) ^ 2) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hjN : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
      nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity]
    rw [hstep]
    exact mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul hf1 hf2 (by positivity) zero_le_one])
      (guillera2764Seed_nonneg N (m + 1))

/-- Guillera's hypergeometric evaluation of convergence rate $27/64$:
$\sum_{n=0}^\infty \left(\frac{27}{64}\right)^n
\left[\begin{smallmatrix} 1/3, 1/2, 1/2, 1/2, 2/3 \\ 1, 1, 1, 1, 1 \end{smallmatrix}\right]_n
(74n^2 + 27n + 3) = \frac{48}{\pi^2}$. -/
theorem theorem_guillera_48_div_pi_sq :
    HasSum guillera48PiSqTerm (48 / Real.pi ^ 2) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ guillera48PiSqTerm n := fun n ↦ by
    rw [guillera48PiSqTerm_def]
    refine mul_nonneg (mul_nonneg (by positivity) (div_nonneg ?_ ?_)) (by positivity)
    · exact mul_nonneg (mul_nonneg (pochR_nonneg_of_nonneg n (by norm_num))
        (pow_nonneg (pochR_nonneg_of_nonneg n (by norm_num)) 3))
        (pochR_nonneg_of_nonneg n (by norm_num))
    · exact pow_nonneg (pochR_nonneg_of_nonneg n zero_le_one) 5
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, guillera48PiSqTerm n =
      ∑ k ∈ Finset.range N, guillera2764F N k := fun N ↦ by
    have hC := sum_wzCompanionH_sub_sum_G isWZPair_guillera2764 N
    simp only [wzCompanionH_guillera2764_eq, guillera2764G_zero, Complex.ofReal_zero,
      Finset.sum_const_zero, sub_zero, ← Complex.ofReal_sum] at hC
    exact Complex.ofReal_injective hC
  have hseed0 : ∀ N : ℕ, guillera2764Seed N 0 = 1 := fun N ↦ by simp [guillera2764Seed_def]
  have hfac : ∀ N k : ℕ, guillera2764F N k = guillera2764F N 0 * guillera2764Seed N k :=
    fun N k ↦ by rw [guillera2764F_def, guillera2764F_def, hseed0 N, mul_one]
  have hF0 : Tendsto (fun N : ℕ ↦ guillera2764F N 0) atTop (nhds (48 / Real.pi ^ 2)) := by
    have hmul := (tendsto_const_nhds (x := (48 : ℝ))).mul
      ((tendsto_rpow_mul_poch_div_factorial (s := 1 / 2) (by norm_num)).pow 4)
    have hlim_eq : 48 * ((Real.Gamma (1 / 2))⁻¹ ^ 4) = 48 / Real.pi ^ 2 := by
      rw [Real.Gamma_one_half_eq, inv_pow,
        show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
        Real.sq_sqrt Real.pi_pos.le, div_eq_mul_inv]
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hrpow4 : ((N : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 4 = (N : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hN_pos.le,
        show (1 - (1 / 2 : ℝ)) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [guillera2764F_def, hseed0 N, mul_one, ascPochhammer_eval_one, mul_pow, div_pow, hrpow4]
    ring
  exact (tendsto_row_sum_of_seed_bound hfac guillera2764Seed_nonneg
    (r := 3 / 4) (by norm_num) (by norm_num) (fun _ hN ↦ guillera2764Seed_bound hN) hF0).congr
    fun N ↦ (htel N).symm

end Guillera2764

/-! ### Eight-parameter hypergeometric seed and Campbell's $128/\pi^2$ evaluation -/

section Campbell128

/-- Eight-parameter hypergeometric family (`\eqref{inputfor2764}`):
$\mathcal{F}_{\alpha, \beta_1, \beta_2, \gamma_1, \gamma_2, \gamma_3, \gamma_4}(n, k; \delta) =
\left[\begin{smallmatrix} \alpha, 1 - \alpha, (\beta_1 + \beta_2) n + \gamma_1 \\
\beta_1 n + \gamma_2, \beta_2 n + \gamma_3, \gamma_4 \end{smallmatrix}\right]_{k + \delta n}$. -/
noncomputable def hypergeomGenTwo (α β₁ β₂ γ₁ γ₂ γ₃ γ₄ : ℂ) (δ n k : ℕ) : ℂ :=
  ((ascPochhammer ℂ (k + δ * n)).eval α * (ascPochhammer ℂ (k + δ * n)).eval (1 - α) *
      (ascPochhammer ℂ (k + δ * n)).eval ((β₁ + β₂) * (n : ℂ) + γ₁)) /
    ((ascPochhammer ℂ (k + δ * n)).eval (β₁ * (n : ℂ) + γ₂) *
      (ascPochhammer ℂ (k + δ * n)).eval (β₂ * (n : ℂ) + γ₃) *
      (ascPochhammer ℂ (k + δ * n)).eval γ₄)

/-- Definitional expansion of `hypergeomGenTwo`. -/
theorem hypergeomGenTwo_def (α β₁ β₂ γ₁ γ₂ γ₃ γ₄ : ℂ) (δ n k : ℕ) :
    hypergeomGenTwo α β₁ β₂ γ₁ γ₂ γ₃ γ₄ δ n k =
      ((ascPochhammer ℂ (k + δ * n)).eval α * (ascPochhammer ℂ (k + δ * n)).eval (1 - α) *
          (ascPochhammer ℂ (k + δ * n)).eval ((β₁ + β₂) * (n : ℂ) + γ₁)) /
        ((ascPochhammer ℂ (k + δ * n)).eval (β₁ * (n : ℂ) + γ₂) *
          (ascPochhammer ℂ (k + δ * n)).eval (β₂ * (n : ℂ) + γ₃) *
          (ascPochhammer ℂ (k + δ * n)).eval γ₄) := by rfl

/-- Specializing `hypergeomGenTwo` at `(1/2, 1, 1, 0, 1, 1, 1, 0)` recovers `guillera2764Seed`. -/
theorem hypergeomGenTwo_guillera2764 (n k : ℕ) :
    hypergeomGenTwo (1 / 2) 1 1 0 1 1 1 0 n k = (guillera2764Seed n k : ℂ) := by
  rw [hypergeomGenTwo_def, guillera2764Seed_def]; simp only [zero_mul, add_zero]
  rw [show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show ((1 : ℂ) + 1) * (n : ℂ) = ((2 * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) * (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    pochC_ofReal, pochC_ofReal, pochC_ofReal,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, pochC_ofReal]
  push_cast; ring

/-- Hypergeometric seed
$\left[\begin{smallmatrix} 1/2, 1/2, 3n \\ n + 1, 2n + 1, 1 \end{smallmatrix}\right]_k$
obtained at $(\alpha, \beta_1, \beta_2, \gamma_1, \gamma_2, \gamma_3, \gamma_4, \delta) =
(1/2, 1, 2, 0, 1, 1, 1, 0)$. -/
noncomputable def campbell128Seed (n k : ℕ) : ℝ :=
  ((ascPochhammer ℝ k).eval (1 / 2) ^ 2 * (ascPochhammer ℝ k).eval (3 * (n : ℝ))) /
    ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) *
      (ascPochhammer ℝ k).eval (2 * (n : ℝ) + 1) * (ascPochhammer ℝ k).eval 1)

/-- Definitional expansion of `campbell128Seed`. -/
theorem campbell128Seed_def (n k : ℕ) :
    campbell128Seed n k =
      ((ascPochhammer ℝ k).eval (1 / 2) ^ 2 * (ascPochhammer ℝ k).eval (3 * (n : ℝ))) /
        ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) *
          (ascPochhammer ℝ k).eval (2 * (n : ℝ) + 1) * (ascPochhammer ℝ k).eval 1) := by rfl

/-- Specializing `hypergeomGenTwo` at `(1/2, 1, 2, 0, 1, 1, 1, 0)` recovers `campbell128Seed`. -/
theorem hypergeomGenTwo_campbell128 (n k : ℕ) :
    hypergeomGenTwo (1 / 2) 1 2 0 1 1 1 0 n k = (campbell128Seed n k : ℂ) := by
  rw [hypergeomGenTwo_def, campbell128Seed_def]; simp only [zero_mul, add_zero]
  rw [show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show ((1 : ℂ) + 2) * (n : ℂ) = ((3 * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) * (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    show (2 : ℂ) * (n : ℂ) + 1 = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    pochC_ofReal, pochC_ofReal, pochC_ofReal, pochC_ofReal,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, pochC_ofReal]
  push_cast; ring

/-- Cubic certificate polynomial in `(n, k)` for the companion WZ pair of `campbell128Seed`. -/
noncomputable def campbell128CertPoly (n k : ℕ) : ℝ :=
  (9 / 32 * (n : ℝ) + 347 / 96 * (n : ℝ) ^ 2 + 761 / 48 * (n : ℝ) ^ 3 +
      57 / 2 * (n : ℝ) ^ 4 + 18 * (n : ℝ) ^ 5) * (k : ℝ) +
    (3 / 32 + 41 / 24 * (n : ℝ) + 39 / 4 * (n : ℝ) ^ 2 + 22 * (n : ℝ) ^ 3 +
      33 / 2 * (n : ℝ) ^ 4) * (k : ℝ) ^ 2 +
    (3 / 32 + 59 / 48 * (n : ℝ) + 25 / 6 * (n : ℝ) ^ 2 + 23 / 6 * (n : ℝ) ^ 3) * (k : ℝ) ^ 3

/-- Definitional expansion of `campbell128CertPoly`. -/
theorem campbell128CertPoly_def (n k : ℕ) :
    campbell128CertPoly n k =
      (9 / 32 * (n : ℝ) + 347 / 96 * (n : ℝ) ^ 2 + 761 / 48 * (n : ℝ) ^ 3 +
          57 / 2 * (n : ℝ) ^ 4 + 18 * (n : ℝ) ^ 5) * (k : ℝ) +
        (3 / 32 + 41 / 24 * (n : ℝ) + 39 / 4 * (n : ℝ) ^ 2 + 22 * (n : ℝ) ^ 3 +
          33 / 2 * (n : ℝ) ^ 4) * (k : ℝ) ^ 2 +
        (3 / 32 + 59 / 48 * (n : ℝ) + 25 / 6 * (n : ℝ) ^ 2 + 23 / 6 * (n : ℝ) ^ 3) *
          (k : ℝ) ^ 3 := by rfl

/-- Normalized $F$-component
$256 n^2 \frac{(1/4)_n^2 (3/4)_n^2}{(1)_n^4} \text{campbell128Seed}(n, k)$ of Campbell's
$256/729$-rate WZ pair. -/
noncomputable def campbell128F (n k : ℕ) : ℝ :=
  256 * (n : ℝ) ^ 2 * (((ascPochhammer ℝ n).eval (1 / 4) ^ 2 *
    (ascPochhammer ℝ n).eval (3 / 4) ^ 2) / (ascPochhammer ℝ n).eval 1 ^ 4) *
    campbell128Seed n k

/-- Definitional expansion of `campbell128F`. -/
theorem campbell128F_def (n k : ℕ) :
    campbell128F n k =
      256 * (n : ℝ) ^ 2 * (((ascPochhammer ℝ n).eval (1 / 4) ^ 2 *
        (ascPochhammer ℝ n).eval (3 / 4) ^ 2) / (ascPochhammer ℝ n).eval 1 ^ 4) *
        campbell128Seed n k := by rfl

/-- Companion $G$-component of Campbell's $256/729$-rate WZ pair. -/
noncomputable def campbell128G (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    (256 * (((ascPochhammer ℝ n).eval (1 / 4) ^ 2 * (ascPochhammer ℝ n).eval (3 / 4) ^ 2) /
        (ascPochhammer ℝ n).eval 1 ^ 4) / ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2))) *
      (3 / (2 * (n : ℝ) + 1 + ((m + 1 : ℕ) : ℝ))) * campbell128CertPoly n (m + 1) *
      (((ascPochhammer ℝ m).eval (3 * (n : ℝ) + 1) * (ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 2) /
        ((ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) *
          (ascPochhammer ℝ (m + 1)).eval (2 * (n : ℝ) + 1) * (ascPochhammer ℝ (m + 1)).eval 1))

@[simp]
theorem campbell128G_zero (n : ℕ) : campbell128G n 0 = 0 := by rfl

/-- Step-index formula for `campbell128G n (m + 1)`. -/
theorem campbell128G_succ (n m : ℕ) :
    campbell128G n (m + 1) =
      (256 * (((ascPochhammer ℝ n).eval (1 / 4) ^ 2 * (ascPochhammer ℝ n).eval (3 / 4) ^ 2) /
          (ascPochhammer ℝ n).eval 1 ^ 4) / ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2))) *
        (3 / (2 * (n : ℝ) + 1 + ((m + 1 : ℕ) : ℝ))) * campbell128CertPoly n (m + 1) *
        (((ascPochhammer ℝ m).eval (3 * (n : ℝ) + 1) *
            (ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 2) /
          ((ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) *
            (ascPochhammer ℝ (m + 1)).eval (2 * (n : ℝ) + 1) *
            (ascPochhammer ℝ (m + 1)).eval 1)) := by rfl

/-- First recurrence polynomial $p_1(n) = (4n + 1)^2 (4n + 3)^2$ for `EKHAD`-normalization of
`campbell128Seed`. -/
def campbell128P1 (n : ℕ) : ℂ := (4 * (n : ℂ) + 1) ^ 2 * (4 * (n : ℂ) + 3) ^ 2

/-- Definitional expansion of `campbell128P1`. -/
theorem campbell128P1_def (n : ℕ) :
    campbell128P1 n = (4 * (n : ℂ) + 1) ^ 2 * (4 * (n : ℂ) + 3) ^ 2 := by rfl

/-- Second recurrence polynomial $p_2(n) = -256 n^2 (n + 1)^2$ for `EKHAD`-normalization of
`campbell128Seed`. -/
def campbell128P2 (n : ℕ) : ℂ := -256 * (n : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2

/-- Definitional expansion of `campbell128P2`. -/
theorem campbell128P2_def (n : ℕ) :
    campbell128P2 n = -256 * (n : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2 := by rfl

/-- Unnormalized companion certificate produced by Zeilberger's algorithm on `campbell128Seed`. -/
noncomputable def campbell128RawG (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    (256 * ((n : ℝ) + 1) ^ 2 / ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2))) *
      (3 / (2 * (n : ℝ) + 1 + ((m + 1 : ℕ) : ℝ))) * campbell128CertPoly n (m + 1) *
      (((ascPochhammer ℝ m).eval (3 * (n : ℝ) + 1) * (ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 2) /
        ((ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) *
          (ascPochhammer ℝ (m + 1)).eval (2 * (n : ℝ) + 1) * (ascPochhammer ℝ (m + 1)).eval 1))

@[simp]
theorem campbell128RawG_zero (n : ℕ) : campbell128RawG n 0 = 0 := by rfl

/-- Step-index formula for `campbell128RawG n (m + 1)`. -/
theorem campbell128RawG_succ (n m : ℕ) :
    campbell128RawG n (m + 1) =
      (256 * ((n : ℝ) + 1) ^ 2 / ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2))) *
        (3 / (2 * (n : ℝ) + 1 + ((m + 1 : ℕ) : ℝ))) * campbell128CertPoly n (m + 1) *
        (((ascPochhammer ℝ m).eval (3 * (n : ℝ) + 1) *
            (ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 2) /
          ((ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) *
            (ascPochhammer ℝ (m + 1)).eval (2 * (n : ℝ) + 1) *
            (ascPochhammer ℝ (m + 1)).eval 1)) := by rfl

private lemma campbell128Seed_ekhad_recurrence_real (n k : ℕ) :
    ((4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2) * campbell128Seed (n + 1) k +
        (-256 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) * campbell128Seed n k =
      campbell128RawG n (k + 1) - campbell128RawG n k := by
  cases k with
  | zero =>
    simp only [campbell128Seed_def, campbell128RawG_zero, campbell128RawG_succ,
      campbell128CertPoly_def, zero_add, ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X,
      Nat.cast_one, one_pow, mul_one, one_mul, div_one, sub_zero]
    field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity, show (2 * (n : ℝ) + 1) ≠ 0 by positivity,
      show (2 * (n : ℝ) + 1 + 1) ≠ 0 by positivity, show (3 * (n : ℝ) + 1) ≠ 0 by positivity,
      show (3 * (n : ℝ) + 2) ≠ 0 by positivity]; ring
  | succ m =>
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2n12 : (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have h3n12 : (3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) ≠ 0 := by positivity
    have h3n_succ : (ascPochhammer ℝ (m + 1)).eval (3 * ((n + 1 : ℕ) : ℝ)) =
        ((ascPochhammer ℝ m).eval (3 * (n : ℝ) + 1) *
          (3 * (n : ℝ) + 1 + (m : ℝ)) * (3 * (n : ℝ) + 2 + (m : ℝ)) *
          (3 * (n : ℝ) + 3 + (m : ℝ))) /
        ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2)) := by
      rw [eq_div_iff h3n12, show (3 * ((n + 1 : ℕ) : ℝ)) = (3 * (n : ℝ) + 1) + 2 by push_cast; ring,
        mul_comm _ ((3 * (n : ℝ) + 1) * _), show 3 * (n : ℝ) + 2 = 3 * (n : ℝ) + 1 + 1 by ring,
        pochR_shift_two m (3 * (n : ℝ) + 1)]; ring
    have hn1_succ : (ascPochhammer ℝ (m + 1)).eval (((n + 1 : ℕ) : ℝ) + 1) =
        ((ascPochhammer ℝ (m + 1)).eval ((n : ℝ) + 1) * ((n : ℝ) + 2 + (m : ℝ))) /
        ((n : ℝ) + 1) := by
      rw [eq_div_iff hn1, show (((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + 1) + 1 by push_cast; ring,
        mul_comm _ ((n : ℝ) + 1), pochR_shift_one m ((n : ℝ) + 1)]; ring
    have h2n1_succ : (ascPochhammer ℝ (m + 1)).eval (2 * ((n + 1 : ℕ) : ℝ) + 1) =
        ((ascPochhammer ℝ (m + 1)).eval (2 * (n : ℝ) + 1) *
          (2 * (n : ℝ) + 2 + (m : ℝ)) * (2 * (n : ℝ) + 3 + (m : ℝ))) /
        ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) := by
      rw [eq_div_iff h2n12, pochR_succ m (2 * (n : ℝ) + 1),
        show (2 * ((n + 1 : ℕ) : ℝ) + 1) = (2 * (n : ℝ) + 1) + 2 by push_cast; ring,
        mul_comm _ ((2 * (n : ℝ) + 1) * _), show 2 * (n : ℝ) + 2 = 2 * (n : ℝ) + 1 + 1 by ring,
        pochR_shift_two m (2 * (n : ℝ) + 1)]; ring
    rw [campbell128Seed_def, campbell128Seed_def, campbell128RawG_succ, campbell128RawG_succ,
      campbell128CertPoly_def, campbell128CertPoly_def, pochR_succ_left m (3 * (n : ℝ)),
      h3n_succ, hn1_succ, h2n1_succ, pochR_succ (m + 1) (1 / 2), pochR_succ (m + 1) ((n : ℝ) + 1),
      pochR_succ (m + 1) (2 * (n : ℝ) + 1), pochR_succ (m + 1) 1,
      pochR_succ m (3 * (n : ℝ) + 1)]
    field_simp [hn1, pochR_ne_zero (m + 1) (show (0 : ℝ) < (n : ℝ) + 1 by positivity),
      pochR_ne_zero (m + 1) (show (0 : ℝ) < 2 * (n : ℝ) + 1 by positivity),
      pochR_ne_zero (m + 1) zero_lt_one, show ((n : ℝ) + 2 + (m : ℝ)) ≠ 0 by positivity,
      show (2 * (n : ℝ) + 2 + (m : ℝ)) ≠ 0 by positivity,
      show (2 * (n : ℝ) + 3 + (m : ℝ)) ≠ 0 by positivity,
      show (2 * (n : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 by positivity,
      show (2 * (n : ℝ) + 1 + ((m + 1 + 1 : ℕ) : ℝ)) ≠ 0 by positivity,
      show ((n : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 by positivity,
      show (1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 by positivity,
      show (3 * (n : ℝ) + 1) ≠ 0 by positivity, show (3 * (n : ℝ) + 2) ≠ 0 by positivity,
      show (2 * (n : ℝ) + 1) ≠ 0 by positivity, show (2 * (n : ℝ) + 2) ≠ 0 by positivity]
    push_cast; ring

/-- First-order Zeilberger recurrence on `campbell128Seed` producing the
`EKHAD`-normalized pair. -/
theorem campbell128Seed_ekhad_recurrence (n k : ℕ) :
    campbell128P1 n * (campbell128Seed (n + 1) k : ℂ) +
        campbell128P2 n * (campbell128Seed n k : ℂ) =
      (campbell128RawG n (k + 1) : ℂ) - (campbell128RawG n k : ℂ) := by
  rw [campbell128P1_def, campbell128P2_def]
  exact_mod_cast campbell128Seed_ekhad_recurrence_real n k

/-- The `EKHAD`-normalized pair built from `campbell128Seed` satisfies the WZ difference equation
for all $n \ge 1$ and $k \in \mathbb{N}$. -/
theorem isWZPair_ekhadNormalize_campbell128 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF campbell128P1 campbell128P2 (fun m j ↦ (campbell128Seed m j : ℂ)) (n + 1) k -
        ekhadNormalizeF campbell128P1 campbell128P2
          (fun m j ↦ (campbell128Seed m j : ℂ)) n k =
      ekhadNormalizeG campbell128P1 campbell128P2
          (fun m j ↦ (campbell128RawG m j : ℂ)) n (k + 1) -
        ekhadNormalizeG campbell128P1 campbell128P2
          (fun m j ↦ (campbell128RawG m j : ℂ)) n k := by
  refine isWZPair_ekhadNormalize campbell128Seed_ekhad_recurrence (fun m hm ↦ ?_) hn k
  rw [campbell128P2_def]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0)) (pow_ne_zero 2 hm1)

/-- For all $n \ge 1$, `campbell128F n k` equals $(-9)$ times `ekhadNormalizeF` applied to
`campbell128Seed`. -/
theorem campbell128F_eq_mul_ekhadNormalizeF {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (campbell128F n k : ℂ) =
      (-9 : ℂ) * ekhadNormalizeF campbell128P1 campbell128P2
        (fun m j ↦ (campbell128Seed m j : ℂ)) n k := by
  have hpre : (-9 : ℂ) * ((-1 : ℂ) ^ n *
        (∏ i ∈ Finset.Ico 1 n, campbell128P1 i / campbell128P2 i)) =
      ((256 * (n : ℝ) ^ 2 * (((ascPochhammer ℝ n).eval (1 / 4) ^ 2 *
        (ascPochhammer ℝ n).eval (3 / 4) ^ 2) /
          (ascPochhammer ℝ n).eval 1 ^ 4) : ℝ) : ℂ) := by
    refine ekhad_prefactor_ind (A := fun m ↦ 256 * (m : ℝ) ^ 2 *
      (((ascPochhammer ℝ m).eval (1 / 4) ^ 2 * (ascPochhammer ℝ m).eval (3 / 4) ^ 2) /
        (ascPochhammer ℝ m).eval 1 ^ 4)) ?_ (fun m hm ↦ ?_) hn
    · simp only [ascPochhammer_one, eval_X, Nat.cast_one, one_pow, mul_one]; push_cast; ring
    · have hp1 : (ascPochhammer ℝ m).eval 1 ≠ 0 := pochR_ne_zero m zero_lt_one
      have hmR : (m : ℝ) ≠ 0 := by positivity
      have hm1R : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hR : 256 * ((m + 1 : ℕ) : ℝ) ^ 2 * (((ascPochhammer ℝ (m + 1)).eval (1 / 4) ^ 2 *
                (ascPochhammer ℝ (m + 1)).eval (3 / 4) ^ 2) /
              (ascPochhammer ℝ (m + 1)).eval 1 ^ 4) =
          (256 * (m : ℝ) ^ 2 * (((ascPochhammer ℝ m).eval (1 / 4) ^ 2 *
                (ascPochhammer ℝ m).eval (3 / 4) ^ 2) / (ascPochhammer ℝ m).eval 1 ^ 4)) * (-1) *
            (((4 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 3) ^ 2) /
              (-256 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2)) := by
        rw [pochR_succ m (1 / 4), pochR_succ m (3 / 4), pochR_succ m 1]
        field_simp [hp1, hmR, hm1R]; push_cast; ring
      rw [campbell128P1_def, campbell128P2_def]
      simpa [Complex.ofReal_mul, Complex.ofReal_div] using congrArg Complex.ofReal hR
  rw [campbell128F_def, Complex.ofReal_mul, ← hpre, ekhadNormalizeF_def]; ring

/-- Real-valued discrete WZ difference equation for `(campbell128F, campbell128G)`. -/
theorem campbell128_wz_eq (n k : ℕ) :
    campbell128F (n + 1) k - campbell128F n k =
      campbell128G n (k + 1) - campbell128G n k := by
  have hrec := campbell128Seed_ekhad_recurrence_real n k
  have hp1n : (ascPochhammer ℝ n).eval 1 ≠ 0 := pochR_ne_zero n zero_lt_one
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  set S : ℝ := (((ascPochhammer ℝ n).eval (1 / 4) ^ 2 * (ascPochhammer ℝ n).eval (3 / 4) ^ 2) /
    (ascPochhammer ℝ n).eval 1 ^ 4) / ((n : ℝ) + 1) ^ 2
  have hFn1 : campbell128F (n + 1) k =
      S * (((4 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 3) ^ 2) * campbell128Seed (n + 1) k) := by
    dsimp only [S]
    rw [campbell128F_def, pochR_succ n (1 / 4), pochR_succ n (3 / 4), pochR_succ n 1]
    field_simp [hp1n, hn1]; push_cast; ring
  have hFn : -campbell128F n k =
      S * ((-256 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) * campbell128Seed n k) := by
    dsimp only [S]; rw [campbell128F_def]; field_simp [hp1n, hn1]
  have hG : ∀ j : ℕ, campbell128G n j = S * campbell128RawG n j := fun j ↦ by
    cases j with
    | zero => simp
    | succ m =>
      dsimp only [S]; rw [campbell128G_succ, campbell128RawG_succ]
      field_simp [hp1n, hn1, show (3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) ≠ 0 by positivity]
  rw [sub_eq_add_neg, hFn1, hFn, ← mul_add, hrec, hG (k + 1), hG k, mul_sub]

/-- `(campbell128F, campbell128G)` is a Wilf--Zeilberger pair over $\mathbb{C}$. -/
theorem isWZPair_campbell128 :
    IsWZPair (fun n k ↦ (campbell128F n k : ℂ)) (fun n k ↦ (campbell128G n k : ℂ)) := by
  rw [isWZPair_iff]; intro n k; exact_mod_cast campbell128_wz_eq n k

/-- Repaired summand of Campbell's $256/729$-rate series for $128/\pi^2$ with denominator
parameters $1^5, (4/3)^2, (5/3)^2$. -/
noncomputable def campbell128PiSqTerm (n : ℕ) : ℝ :=
  (256 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
      (ascPochhammer ℝ n).eval (1 / 2) ^ 3 * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
    ((ascPochhammer ℝ n).eval 1 ^ 5 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
      (ascPochhammer ℝ n).eval (5 / 3) ^ 2)) * (7568 * (n : ℝ) ^ 6 + 17184 * (n : ℝ) ^ 5 +
    15256 * (n : ℝ) ^ 4 + 6748 * (n : ℝ) ^ 3 + 1574 * (n : ℝ) ^ 2 + 186 * (n : ℝ) + 9)

/-- Definitional expansion of `campbell128PiSqTerm`. -/
theorem campbell128PiSqTerm_def (n : ℕ) :
    campbell128PiSqTerm n = (256 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
        (ascPochhammer ℝ n).eval (1 / 2) ^ 3 * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
      ((ascPochhammer ℝ n).eval 1 ^ 5 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
        (ascPochhammer ℝ n).eval (5 / 3) ^ 2)) * (7568 * (n : ℝ) ^ 6 + 17184 * (n : ℝ) ^ 5 +
      15256 * (n : ℝ) ^ 4 + 6748 * (n : ℝ) ^ 3 + 1574 * (n : ℝ) ^ 2 + 186 * (n : ℝ) + 9) := by rfl

/-- Representation of `campbell128PiSqTerm` via `Hypergeometric.generalizedCoeff` (`₉F₈`). -/
theorem campbell128PiSqTerm_eq_generalizedCoeff (n : ℕ) :
    campbell128PiSqTerm n =
      Hypergeometric.generalizedCoeff
        ![(1 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 2, 1 / 2, 1 / 2, 3 / 4, 3 / 4, 3 / 4]
        ![(1 : ℝ), 1, 1, 1, 4 / 3, 4 / 3, 5 / 3, 5 / 3] (256 / 729) n *
        (7568 * (n : ℝ) ^ 6 + 17184 * (n : ℝ) ^ 5 + 15256 * (n : ℝ) ^ 4 +
          6748 * (n : ℝ) ^ 3 + 1574 * (n : ℝ) ^ 2 + 186 * (n : ℝ) + 9) := by
  rw [campbell128PiSqTerm_def, Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    ascPochhammer_eval_one, mul_one]; ring

private noncomputable def campbell128Base (n : ℕ) : ℝ :=
  (256 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
      (ascPochhammer ℝ n).eval (1 / 2) ^ 3 * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
    ((ascPochhammer ℝ n).eval 1 ^ 5 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
      (ascPochhammer ℝ n).eval (5 / 3) ^ 2))

private lemma campbell128F_succ_diag_eq (n : ℕ) :
    campbell128F (n + 1) n =
      (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1) ^ 3 * (4 * (n : ℝ) + 3) ^ 2 * campbell128Base n := by
  have ha3 : (3 * ((n + 1 : ℕ) : ℝ)) = ((3 * n + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
  have ha2 : (2 * ((n + 1 : ℕ) : ℝ) + 1) = ((2 * n + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
  have h1 : (ascPochhammer ℝ n).eval (3 * ((n + 1 : ℕ) : ℝ)) =
      ((ascPochhammer ℝ (4 * n)).eval 1 * (1 + 4 * (n : ℝ)) * (1 + (4 * (n : ℝ) + 1))) /
      (ascPochhammer ℝ (3 * n + 2)).eval 1 := by
    rw [ha3, poch_shift_eq_div (3 * n + 2) n, show 3 * n + 2 + n = 4 * n + 1 + 1 by omega,
      pochR_succ (4 * n + 1) 1, pochR_succ (4 * n) 1]; push_cast; rfl
  have h2 : (ascPochhammer ℝ n).eval (((n + 1 : ℕ) : ℝ) + 1) =
      ((ascPochhammer ℝ (2 * n)).eval 1 * (1 + 2 * (n : ℝ))) /
      ((ascPochhammer ℝ n).eval 1 * (1 + (n : ℝ))) := by
    rw [poch_shift_eq_div (n + 1) n, show n + 1 + n = 2 * n + 1 by omega,
      pochR_succ (2 * n) 1, pochR_succ n 1]; push_cast; rfl
  have h3 : (ascPochhammer ℝ n).eval (2 * ((n + 1 : ℕ) : ℝ) + 1) =
      (ascPochhammer ℝ (3 * n + 2)).eval 1 /
      ((ascPochhammer ℝ (2 * n)).eval 1 * (1 + 2 * (n : ℝ)) * (1 + (2 * (n : ℝ) + 1))) := by
    rw [ha2, poch_shift_eq_div (2 * n + 2) n, show 2 * n + 2 + n = 3 * n + 2 by omega,
      show 2 * n + 2 = 2 * n + 1 + 1 by omega, pochR_succ (2 * n + 1) 1, pochR_succ (2 * n) 1]
    push_cast; rfl
  rw [campbell128F_def, campbell128Seed_def, h1, h2, h3, poch_four_mul n,
    poch_three_mul_add_two n, poch_two_mul n, pochR_succ n (1 / 4), pochR_succ n (3 / 4),
    pochR_succ n 1]
  dsimp only [campbell128Base]; rw [pow_256_729 n]
  field_simp [pochR_ne_zero n zero_lt_one, pochR_ne_zero n (by norm_num : (0 : ℝ) < 1 / 2),
    pochR_ne_zero n (by norm_num : (0 : ℝ) < 4 / 3),
    pochR_ne_zero n (by norm_num : (0 : ℝ) < 5 / 3),
    show (1 + (n : ℝ)) ≠ 0 by positivity, show (1 + 2 * (n : ℝ)) ≠ 0 by positivity,
    show (1 + (2 * (n : ℝ) + 1)) ≠ 0 by positivity, show ((27 : ℝ) ^ n) ≠ 0 by positivity]
  push_cast; ring

private lemma campbell128G_diag_base_eq (m : ℕ) :
    256 * (((ascPochhammer ℝ (m + 1)).eval (1 / 4) ^ 2 *
        (ascPochhammer ℝ (m + 1)).eval (3 / 4) ^ 2) / (ascPochhammer ℝ (m + 1)).eval 1 ^ 4) *
      (((ascPochhammer ℝ m).eval (3 * ((m + 1 : ℕ) : ℝ) + 1) *
          (ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 2) /
        ((ascPochhammer ℝ (m + 1)).eval (((m + 1 : ℕ) : ℝ) + 1) *
          (ascPochhammer ℝ (m + 1)).eval (2 * ((m + 1 : ℕ) : ℝ) + 1) *
          (ascPochhammer ℝ (m + 1)).eval 1)) =
      (16 * (3 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (3 * ((m + 1 : ℕ) : ℝ) + 2) ^ 2 /
        ((m + 1 : ℕ) : ℝ)) * campbell128Base (m + 1) := by
  set n : ℕ := m + 1
  have h4n : (ascPochhammer ℝ (4 * n)).eval 1 =
      (ascPochhammer ℝ (3 * n + m)).eval 1 * (1 + ((3 * n + m : ℕ) : ℝ)) := by
    rw [← pochR_succ (3 * n + m) 1, show 3 * n + m + 1 = 4 * n by omega]
  have h3n2 : (ascPochhammer ℝ (3 * n + 2)).eval 1 =
      (ascPochhammer ℝ (3 * n)).eval 1 * (1 + 3 * (n : ℝ)) * (1 + (3 * (n : ℝ) + 1)) := by
    rw [show 3 * n + 2 = 3 * n + 1 + 1 by omega, pochR_succ (3 * n + 1) 1, pochR_succ (3 * n) 1]
    push_cast; rfl
  have h3n : (ascPochhammer ℝ (3 * n)).eval 1 =
      (ascPochhammer ℝ (3 * n + 2)).eval 1 / ((1 + 3 * (n : ℝ)) * (1 + (3 * (n : ℝ) + 1))) := by
    rw [h3n2]; field_simp [show (1 + 3 * (n : ℝ)) * (1 + (3 * (n : ℝ) + 1)) ≠ 0 by positivity]
  have h1 : (ascPochhammer ℝ m).eval (3 * (n : ℝ) + 1) = (ascPochhammer ℝ (4 * n)).eval 1 /
      ((ascPochhammer ℝ (3 * n)).eval 1 * (1 + ((3 * n + m : ℕ) : ℝ))) := by
    rw [show (3 * (n : ℝ) + 1) = ((3 * n : ℕ) : ℝ) + 1 by push_cast; rfl,
      poch_shift_eq_div (3 * n) m, h4n]
    field_simp [show (1 + ((3 * n + m : ℕ) : ℝ)) ≠ 0 by positivity,
      pochR_ne_zero (3 * n) zero_lt_one]
  have h2 : (ascPochhammer ℝ n).eval ((n : ℝ) + 1) =
      (ascPochhammer ℝ (2 * n)).eval 1 / (ascPochhammer ℝ n).eval 1 := by
    rw [poch_shift_eq_div n n, show n + n = 2 * n by omega]
  have h3 : (ascPochhammer ℝ n).eval (2 * (n : ℝ) + 1) =
      (ascPochhammer ℝ (3 * n)).eval 1 / (ascPochhammer ℝ (2 * n)).eval 1 := by
    rw [show (2 * (n : ℝ) + 1) = ((2 * n : ℕ) : ℝ) + 1 by push_cast; rfl,
      poch_shift_eq_div (2 * n) n, show 2 * n + n = 3 * n by omega]
  have h2n_ne : (ascPochhammer ℝ (2 * n)).eval 1 ≠ 0 := pochR_ne_zero (2 * n) zero_lt_one
  rw [h1, h2, h3, h3n, poch_four_mul n, poch_three_mul_add_two n, poch_two_mul n]
  dsimp only [campbell128Base]; rw [pow_256_729 n]
  field_simp [pochR_ne_zero n zero_lt_one, h2n_ne, pochR_ne_zero n (by norm_num : (0 : ℝ) < 1 / 2),
    pochR_ne_zero n (by norm_num : (0 : ℝ) < 4 / 3),
    pochR_ne_zero n (by norm_num : (0 : ℝ) < 5 / 3),
    show (n : ℝ) ≠ 0 by dsimp only [n]; positivity,
    show (1 + ((3 * n + m : ℕ) : ℝ)) ≠ 0 by positivity, show (1 + 3 * (n : ℝ)) ≠ 0 by positivity,
    show (1 + (3 * (n : ℝ) + 1)) ≠ 0 by positivity, show ((27 : ℝ) ^ n) ≠ 0 by positivity,
    show ((4 : ℝ) ^ n) ≠ 0 by positivity]
  dsimp only [n]; push_cast; ring

/-- Companion diagonal evaluation $H(n, 0) = \text{campbell128PiSqTerm}(n)$ for Campbell's
$256/729$-rate WZ pair. -/
theorem wzCompanionH_campbell128_eq (n : ℕ) :
    wzCompanionH (fun m k ↦ (campbell128F m k : ℂ)) (fun m k ↦ (campbell128G m k : ℂ)) n 0 =
      (campbell128PiSqTerm n : ℂ) := by
  rw [wzCompanionH_def, add_zero]
  suffices h : campbell128F (n + 1) n + campbell128G n n = campbell128PiSqTerm n by exact_mod_cast h
  cases n with
  | zero =>
    rw [campbell128F_succ_diag_eq 0, campbell128G_zero, add_zero, campbell128PiSqTerm_def]
    dsimp only [campbell128Base]; norm_num
  | succ m =>
    rw [campbell128F_succ_diag_eq (m + 1)]
    have hGbase := campbell128G_diag_base_eq m
    have h3m1 : (3 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have h3m2 : (3 * ((m + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    have hm1 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hG_eq : campbell128G (m + 1) (m + 1) =
        (48 * campbell128CertPoly (m + 1) (m + 1) * (3 * ((m + 1 : ℕ) : ℝ) + 2)) /
          ((m + 1 : ℕ) : ℝ) * campbell128Base (m + 1) := by
      rw [campbell128G_succ,
        show (2 * ((m + 1 : ℕ) : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) = 3 * ((m + 1 : ℕ) : ℝ) + 1 by ring]
      set B0 : ℝ := 256 * (((ascPochhammer ℝ (m + 1)).eval (1 / 4) ^ 2 *
          (ascPochhammer ℝ (m + 1)).eval (3 / 4) ^ 2) / (ascPochhammer ℝ (m + 1)).eval 1 ^ 4)
      set B1 : ℝ := (((ascPochhammer ℝ m).eval (3 * ((m + 1 : ℕ) : ℝ) + 1) *
          (ascPochhammer ℝ (m + 1)).eval (1 / 2) ^ 2) /
        ((ascPochhammer ℝ (m + 1)).eval (((m + 1 : ℕ) : ℝ) + 1) *
          (ascPochhammer ℝ (m + 1)).eval (2 * ((m + 1 : ℕ) : ℝ) + 1) *
          (ascPochhammer ℝ (m + 1)).eval 1))
      calc
        B0 / ((3 * ((m + 1 : ℕ) : ℝ) + 1) * (3 * ((m + 1 : ℕ) : ℝ) + 2)) *
            (3 / (3 * ((m + 1 : ℕ) : ℝ) + 1)) * campbell128CertPoly (m + 1) (m + 1) * B1
            = (B0 * B1) * (3 * campbell128CertPoly (m + 1) (m + 1)) /
                ((3 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (3 * ((m + 1 : ℕ) : ℝ) + 2)) := by
              field_simp [h3m1, h3m2]
        _ = _ := by rw [hGbase]; field_simp [h3m1, h3m2, hm1]; ring
    rw [hG_eq, campbell128PiSqTerm_def]
    dsimp only [campbell128CertPoly, campbell128Base]; field_simp [hm1]; push_cast; ring

private lemma campbell128Seed_nonneg (N k : ℕ) : 0 ≤ campbell128Seed N k := by
  rw [campbell128Seed_def]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (pochR_nonneg_of_nonneg k (by positivity)))
    (mul_nonneg (mul_nonneg (pochR_nonneg_of_nonneg k (by positivity))
      (pochR_nonneg_of_nonneg k (by positivity))) (ascPochhammer_pos k 1 zero_lt_one).le)

private lemma campbell128Seed_bound {N : ℕ} (hN : 1 ≤ N) :
    ∀ m : ℕ, m + 1 ≤ N → campbell128Seed N (m + 1) ≤ (1 / (N : ℝ)) * (5 / 6 : ℝ) ^ m := by
  refine seed_bound_of_step (by norm_num) ?_ fun m hm ↦ ?_
  · rw [campbell128Seed_def]; simp only [ascPochhammer_one, eval_X, one_div, mul_one]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hN_pos]; nlinarith
  · have hstep : campbell128Seed N (m + 1 + 1) = campbell128Seed N (m + 1) *
        (((1 / 2 + ((m + 1 : ℕ) : ℝ)) / (1 + ((m + 1 : ℕ) : ℝ))) *
          (((1 / 2 + ((m + 1 : ℕ) : ℝ)) * (3 * (N : ℝ) + ((m + 1 : ℕ) : ℝ))) /
            (((N : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) * (2 * (N : ℝ) + 1 + ((m + 1 : ℕ) : ℝ))))) := by
      rw [campbell128Seed_def, campbell128Seed_def, pochR_succ (m + 1) (1 / 2),
        pochR_succ (m + 1) (3 * (N : ℝ)), pochR_succ (m + 1) ((N : ℝ) + 1),
        pochR_succ (m + 1) (2 * (N : ℝ) + 1), pochR_succ (m + 1) 1]
      field_simp [pochR_ne_zero (m + 1) (show (0 : ℝ) < (N : ℝ) + 1 by positivity),
        pochR_ne_zero (m + 1) (show (0 : ℝ) < 2 * (N : ℝ) + 1 by positivity),
        pochR_ne_zero (m + 1) zero_lt_one, show (1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 by positivity,
        show ((N : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 by positivity,
        show (2 * (N : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 by positivity]
    have hf1 : (1 / 2 + ((m + 1 : ℕ) : ℝ)) / (1 + ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hf2 : ((1 / 2 + ((m + 1 : ℕ) : ℝ)) * (3 * (N : ℝ) + ((m + 1 : ℕ) : ℝ))) /
        (((N : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) * (2 * (N : ℝ) + 1 + ((m + 1 : ℕ) : ℝ))) ≤ 5 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hjN : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
      nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity]
    rw [hstep]
    exact mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul hf1 hf2 (by positivity) zero_le_one])
      (campbell128Seed_nonneg N (m + 1))

/-- Campbell's repaired hypergeometric evaluation of convergence rate $256/729$
(summing `campbell128PiSqTerm` to $128/\pi^2$). -/
theorem theorem_campbell_128_div_pi_sq :
    HasSum campbell128PiSqTerm (128 / Real.pi ^ 2) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ campbell128PiSqTerm n := fun n ↦ by
    rw [campbell128PiSqTerm_def]
    refine mul_nonneg (mul_nonneg (by positivity) (div_nonneg ?_ ?_)) (by positivity)
    · exact mul_nonneg (mul_nonneg (pow_nonneg (pochR_nonneg_of_nonneg n (by norm_num)) 3)
        (pow_nonneg (pochR_nonneg_of_nonneg n (by norm_num)) 3))
        (pow_nonneg (pochR_nonneg_of_nonneg n (by norm_num)) 3)
    · exact mul_nonneg (mul_nonneg (pow_nonneg (pochR_nonneg_of_nonneg n zero_le_one) 5)
        (pow_nonneg (pochR_nonneg_of_nonneg n (by norm_num)) 2))
        (pow_nonneg (pochR_nonneg_of_nonneg n (by norm_num)) 2)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, campbell128PiSqTerm n =
      ∑ k ∈ Finset.range N, campbell128F N k := fun N ↦ by
    have hC := sum_wzCompanionH_sub_sum_G isWZPair_campbell128 N
    simp only [wzCompanionH_campbell128_eq, campbell128G_zero, Complex.ofReal_zero,
      Finset.sum_const_zero, sub_zero, ← Complex.ofReal_sum] at hC
    exact Complex.ofReal_injective hC
  have hseed0 : ∀ N : ℕ, campbell128Seed N 0 = 1 := fun N ↦ by simp [campbell128Seed_def]
  have hfac : ∀ N k : ℕ, campbell128F N k = campbell128F N 0 * campbell128Seed N k :=
    fun N k ↦ by rw [campbell128F_def, campbell128F_def, hseed0 N, mul_one]
  have hF0 : Tendsto (fun N : ℕ ↦ campbell128F N 0) atTop (nhds (128 / Real.pi ^ 2)) := by
    have h14 := tendsto_rpow_mul_poch_div_factorial (s := 1 / 4) (by norm_num)
    have h34 := tendsto_rpow_mul_poch_div_factorial (s := 3 / 4) (by norm_num)
    have hmul := (tendsto_const_nhds (x := (256 : ℝ))).mul ((h14.mul h34).pow 2)
    have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
      have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
      rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
        show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
      rw [h]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']; rw [Real.sq_sqrt two_pos.le]
    have hlim_eq : 256 * (((Real.Gamma (1 / 4))⁻¹ * (Real.Gamma (3 / 4))⁻¹) ^ 2) =
        128 / Real.pi ^ 2 := by
      rw [← mul_inv, hrefl, inv_pow, mul_pow, Real.sq_sqrt two_pos.le]
      field_simp [Real.pi_ne_zero]; ring
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hrpow : (N : ℝ) ^ (1 - (1 / 4 : ℝ)) * (N : ℝ) ^ (1 - (3 / 4 : ℝ)) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos, show (1 - (1 / 4 : ℝ)) + (1 - 3 / 4) = 1 by norm_num,
        Real.rpow_one]
    rw [campbell128F_def, hseed0 N, mul_one, ascPochhammer_eval_one]
    calc
      256 * ((((N : ℝ) ^ (1 - (1 / 4 : ℝ)) *
          ((ascPochhammer ℝ N).eval (1 / 4) / (N.factorial : ℝ))) *
          ((N : ℝ) ^ (1 - (3 / 4 : ℝ)) *
          ((ascPochhammer ℝ N).eval (3 / 4) / (N.factorial : ℝ)))) ^ 2)
          = 256 * (((N : ℝ) ^ (1 - (1 / 4 : ℝ)) * (N : ℝ) ^ (1 - (3 / 4 : ℝ))) ^ 2 *
              (((ascPochhammer ℝ N).eval (1 / 4) / (N.factorial : ℝ)) ^ 2 *
                ((ascPochhammer ℝ N).eval (3 / 4) / (N.factorial : ℝ)) ^ 2)) := by ring
      _ = _ := by rw [hrpow]; ring
  exact (tendsto_row_sum_of_seed_bound hfac campbell128Seed_nonneg
    (r := 5 / 6) (by norm_num) (by norm_num) (fun _ hN ↦ campbell128Seed_bound hN) hF0).congr
    fun N ↦ (htel N).symm

/-! ### Divergence of the un-repaired printed 8-denominator summand -/

/-- The un-repaired summand printed in Section 6 (lines 1280--1286) with eight denominator
parameters $1, 1, 1, 1, 1, \frac{4}{3}, \frac{4}{3}, \frac{5}{3}$ (missing the second copy of
$\frac{5}{3}$). -/
noncomputable def campbell128PiSqUnrepairedTerm (n : ℕ) : ℝ :=
  (256 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
      (ascPochhammer ℝ n).eval (1 / 2) ^ 3 * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
    ((ascPochhammer ℝ n).eval 1 ^ 5 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
      (ascPochhammer ℝ n).eval (5 / 3))) * (7568 * (n : ℝ) ^ 6 + 17184 * (n : ℝ) ^ 5 +
    15256 * (n : ℝ) ^ 4 + 6748 * (n : ℝ) ^ 3 + 1574 * (n : ℝ) ^ 2 + 186 * (n : ℝ) + 9)

/-- Definitional expansion of `campbell128PiSqUnrepairedTerm`. -/
theorem campbell128PiSqUnrepairedTerm_def (n : ℕ) :
    campbell128PiSqUnrepairedTerm n = (256 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
        (ascPochhammer ℝ n).eval (1 / 2) ^ 3 * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
      ((ascPochhammer ℝ n).eval 1 ^ 5 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
        (ascPochhammer ℝ n).eval (5 / 3))) * (7568 * (n : ℝ) ^ 6 + 17184 * (n : ℝ) ^ 5 +
      15256 * (n : ℝ) ^ 4 + 6748 * (n : ℝ) ^ 3 + 1574 * (n : ℝ) ^ 2 + 186 * (n : ℝ) + 9) := by rfl

/-- Exact multiplicative discrepancy `(5/3)_n` between the un-repaired and repaired summands. -/
theorem campbell128PiSqUnrepairedTerm_eq_mul_ascPochhammer (n : ℕ) :
    campbell128PiSqUnrepairedTerm n =
      campbell128PiSqTerm n * (ascPochhammer ℝ n).eval (5 / 3) := by
  rw [campbell128PiSqUnrepairedTerm_def, campbell128PiSqTerm_def]
  field_simp [pochR_ne_zero n (by norm_num : (0 : ℝ) < 5 / 3),
    pochR_ne_zero n (by norm_num : (0 : ℝ) < 4 / 3), pochR_ne_zero n zero_lt_one]

private lemma campbell128PiSqUnrepairedTerm_pos (n : ℕ) :
    0 < campbell128PiSqUnrepairedTerm n := by
  rw [campbell128PiSqUnrepairedTerm_def]
  refine mul_pos (mul_pos (by positivity) (div_pos ?_ ?_)) (by positivity)
  · exact mul_pos (mul_pos (pow_pos (ascPochhammer_pos n (1 / 4) (by norm_num)) 3)
      (pow_pos (ascPochhammer_pos n (1 / 2) (by norm_num)) 3))
      (pow_pos (ascPochhammer_pos n (3 / 4) (by norm_num)) 3)
  · exact mul_pos (mul_pos (pow_pos (ascPochhammer_pos n 1 zero_lt_one) 5)
      (pow_pos (ascPochhammer_pos n (4 / 3) (by norm_num)) 2))
      (ascPochhammer_pos n (5 / 3) (by norm_num))

private def campbell128SummandPoly (n : ℕ) : ℝ :=
  7568 * (n : ℝ) ^ 6 + 17184 * (n : ℝ) ^ 5 + 15256 * (n : ℝ) ^ 4 +
    6748 * (n : ℝ) ^ 3 + 1574 * (n : ℝ) ^ 2 + 186 * (n : ℝ) + 9

private lemma campbell128PiSqUnrepairedTerm_eq_poly (n : ℕ) :
    campbell128PiSqUnrepairedTerm n = (256 / 729 : ℝ) ^ n * (((ascPochhammer ℝ n).eval (1 / 4) ^ 3 *
        (ascPochhammer ℝ n).eval (1 / 2) ^ 3 * (ascPochhammer ℝ n).eval (3 / 4) ^ 3) /
      ((ascPochhammer ℝ n).eval 1 ^ 5 * (ascPochhammer ℝ n).eval (4 / 3) ^ 2 *
        (ascPochhammer ℝ n).eval (5 / 3))) * campbell128SummandPoly n := by rfl

private lemma campbell128PiSqUnrepairedTerm_le_succ {n : ℕ} (hn : 75 ≤ n) :
    campbell128PiSqUnrepairedTerm n ≤ campbell128PiSqUnrepairedTerm (n + 1) := by
  have hnR : (75 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hP_pos : 0 < campbell128SummandPoly n := by dsimp only [campbell128SummandPoly]; positivity
  have hP_mono : campbell128SummandPoly n ≤ campbell128SummandPoly (n + 1) := by
    dsimp only [campbell128SummandPoly]
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    gcongr
  have hstep : campbell128PiSqUnrepairedTerm (n + 1) = campbell128PiSqUnrepairedTerm n *
      ((256 / 729 : ℝ) * (((1 / 4 + (n : ℝ)) ^ 3 * (1 / 2 + (n : ℝ)) ^ 3 *
          (3 / 4 + (n : ℝ)) ^ 3) / ((1 + (n : ℝ)) ^ 5 * (4 / 3 + (n : ℝ)) ^ 2 *
          (5 / 3 + (n : ℝ)))) * (campbell128SummandPoly (n + 1) / campbell128SummandPoly n)) := by
    rw [campbell128PiSqUnrepairedTerm_eq_poly (n + 1), campbell128PiSqUnrepairedTerm_eq_poly n,
      pow_succ, pochR_succ n (1 / 4), pochR_succ n (1 / 2), pochR_succ n (3 / 4),
      pochR_succ n 1, pochR_succ n (4 / 3), pochR_succ n (5 / 3)]
    field_simp [pochR_ne_zero n zero_lt_one, pochR_ne_zero n (by norm_num : (0 : ℝ) < 4 / 3),
      pochR_ne_zero n (by norm_num : (0 : ℝ) < 5 / 3), show (1 + (n : ℝ)) ≠ 0 by positivity,
      show (4 / 3 + (n : ℝ)) ≠ 0 by positivity, show (5 / 3 + (n : ℝ)) ≠ 0 by positivity,
      hP_pos.ne']
  have hb1 : 1 + (n : ℝ) ≤ (3 / 2) * (1 / 4 + (n : ℝ)) := by linarith
  have hb2 : 1 + (n : ℝ) ≤ (3 / 2) * (1 / 2 + (n : ℝ)) := by linarith
  have hb3 : 4 / 3 + (n : ℝ) ≤ (3 / 2) * (1 / 2 + (n : ℝ)) := by linarith
  have hb4 : 4 / 3 + (n : ℝ) ≤ (3 / 2) * (3 / 4 + (n : ℝ)) := by linarith
  have hb5 : 5 / 3 + (n : ℝ) ≤ (3 / 2) * (3 / 4 + (n : ℝ)) := by linarith
  have hden_le : (1 + (n : ℝ)) ^ 5 * (4 / 3 + (n : ℝ)) ^ 2 * (5 / 3 + (n : ℝ)) ≤
      (256 / 729 : ℝ) *
        ((1 / 4 + (n : ℝ)) ^ 3 * (1 / 2 + (n : ℝ)) ^ 3 * (3 / 4 + (n : ℝ)) ^ 3) := by
    have hprod8 : (1 + (n : ℝ)) ^ 5 * (4 / 3 + (n : ℝ)) ^ 2 * (5 / 3 + (n : ℝ)) ≤
        ((3 / 2 : ℝ) ^ 3 * (3 / 2 : ℝ) ^ 2 * (3 / 2) * (3 / 2) * (3 / 2)) *
          ((1 / 4 + (n : ℝ)) ^ 3 * (1 / 2 + (n : ℝ)) ^ 3 * (3 / 4 + (n : ℝ)) ^ 2) := by
      calc
        (1 + (n : ℝ)) ^ 5 * (4 / 3 + (n : ℝ)) ^ 2 * (5 / 3 + (n : ℝ))
            = (1 + (n : ℝ)) ^ 3 * (1 + (n : ℝ)) ^ 2 * (4 / 3 + (n : ℝ)) *
                (4 / 3 + (n : ℝ)) * (5 / 3 + (n : ℝ)) := by ring
        _ ≤ ((3 / 2 : ℝ) * (1 / 4 + (n : ℝ))) ^ 3 * ((3 / 2 : ℝ) * (1 / 2 + (n : ℝ))) ^ 2 *
              ((3 / 2 : ℝ) * (1 / 2 + (n : ℝ))) * ((3 / 2 : ℝ) * (3 / 4 + (n : ℝ))) *
              ((3 / 2 : ℝ) * (3 / 4 + (n : ℝ))) := by gcongr
        _ = _ := by ring
    exact (hprod8.trans (mul_le_mul_of_nonneg_right
      (by linarith : _ ≤ (256 / 729 : ℝ) * (3 / 4 + (n : ℝ))) (by positivity))).trans_eq (by ring)
  have hrat1 : 1 ≤ (256 / 729 : ℝ) *
      (((1 / 4 + (n : ℝ)) ^ 3 * (1 / 2 + (n : ℝ)) ^ 3 * (3 / 4 + (n : ℝ)) ^ 3) /
        ((1 + (n : ℝ)) ^ 5 * (4 / 3 + (n : ℝ)) ^ 2 * (5 / 3 + (n : ℝ)))) := by
    rw [mul_div_assoc', one_le_div (by positivity)]; exact hden_le
  rw [hstep]
  refine le_mul_of_one_le_right (campbell128PiSqUnrepairedTerm_pos n).le ?_
  simpa using mul_le_mul hrat1 ((one_le_div hP_pos).mpr hP_mono) zero_le_one
    (zero_le_one.trans hrat1)

/-- The un-repaired printed summand with eight denominator parameters is not summable. -/
theorem not_summable_campbell128PiSqUnrepairedTerm : ¬ Summable campbell128PiSqUnrepairedTerm := by
  intro hsum
  have hlim : Tendsto (fun m : ℕ ↦ campbell128PiSqUnrepairedTerm (m + 75)) atTop (nhds 0) :=
    hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 75)
  have hlow : ∀ m : ℕ, campbell128PiSqUnrepairedTerm 75 ≤
      campbell128PiSqUnrepairedTerm (m + 75) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + 75 = (m + 75) + 1 by omega]
      exact ih.trans (campbell128PiSqUnrepairedTerm_le_succ (by omega))
  linarith [ge_of_tendsto' hlim hlow, campbell128PiSqUnrepairedTerm_pos 75]

/-- Consequently, the un-repaired printed summand does not sum to $128/\pi^2$. -/
theorem not_hasSum_campbell128PiSqUnrepairedTerm :
    ¬ HasSum campbell128PiSqUnrepairedTerm (128 / Real.pi ^ 2) :=
  fun h ↦ not_summable_campbell128PiSqUnrepairedTerm h.summable

end Campbell128

end Papers.arxiv_2509_05897
