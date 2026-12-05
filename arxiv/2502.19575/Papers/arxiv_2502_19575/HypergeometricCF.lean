module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Polynomial Continued
   Fractions for Algebraic Numbers", arXiv:2502.19575, https://arxiv.org/abs/2502.19575.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Papers.arxiv_2502_19575.CubicRoots
public import Papers.arxiv_2502_19575.Defs

import PaperLib.Algebra.ContinuedFractions.Equivalence
import Mathlib.Algebra.ContinuedFractions.Euler
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Lagrange-Inversion Hypergeometric Series and Euler's Continued Fraction

Formalizes Lemma 2.10 (`\label{lem4}`), Corollary 2.11 (`\label{cor3}`), and the degree-$k$
trinomial generalization (Proposition 6.1) of Henri Cohen's *Polynomial Continued Fractions for
Algebraic Numbers* (`arXiv:2502.19575`).

## Main declarations

- `raneyTerm`, `raneyTerm_def`, `raneyCatalan_eq_choose_div`, `summable_raneyTerm`,
  `tsum_raneyTerm_eq_one_add_mul_pow`: analytic convergence and functional equation
  $G_k(w) = 1 + w G_k(w)^k$ for the Raney $k$-Fuss–Catalan hypergeometric series
  $\sum_{n \ge 0} \frac{1}{(k-1)n + 1} \binom{kn}{n} w^n$.
- `trinomial_hypergeom_root`: degree-$k$ trinomial root formula (Proposition 6.1).
- `cubicHypergeomTerm`, `cubicHypergeomTerm_def`, `cubicHypergeomSeries`,
  `cubicHypergeomSeries_def`: the series $S(c) = \sum_{n \ge 0} \frac{1}{2n+1} \binom{3n}{n} c^{-n}$
  for $|c| > 27/4$.
- `summable_cubicHypergeomSeries`, `cubicHypergeomSeries_is_root`,
  `cubicHypergeomSeries_unique_real_root_of_lt`, `cubicHypergeomSeries_mem_Ioo_of_gt`,
  `cubicHypergeomSeries_eq_of_abs_lt`, `cubicHypergeomSeries_eq_middle_root`,
  `depressedCubic_hypergeom_root`: Lemma 2.10 (`\label{lem4}`, parts 1–3).
- `cubicEulerA`, `cubicEulerA_def`, `cubicEulerA_zero`, `cubicEulerA_one`, `cubicEulerA_add_two`,
  `cubicEulerB`, `cubicEulerB_def`, `cubicEulerB_zero`, `cubicEulerB_succ`, `cubicEulerCF`,
  `cubicEulerCF_def`, `cubicEulerCF_isPolynomialType`, `cubicEulerCF_convs_eq_partialSum`,
  `tendsto_cubicEulerCF_convs`, `cubicHypergeomSeries_isOfContinuedFractionType`,
  `depressedCubic_hypergeom_root_isOfContinuedFractionType`: Euler's polynomial continued fraction
  expansion of $S(c)$ and membership $S(c), \alpha \in \mathcal{C}$ (Corollary 2.11 /
  `\label{cor3}`).

## Source correspondence

From `main.tex` (`arXiv:2502.19575`):
- Lemma 2.10 (`\label{lem4}`, lines 215–249): `summable_cubicHypergeomSeries`,
  `cubicHypergeomSeries_is_root`, `cubicHypergeomSeries_unique_real_root_of_lt`,
  `cubicHypergeomSeries_mem_Ioo_of_gt`, `cubicHypergeomSeries_eq_of_abs_lt`,
  `cubicHypergeomSeries_eq_middle_root`, `depressedCubic_hypergeom_root`.
- Corollary 2.11 (`\label{cor3}`, lines 251–263): `cubicEulerA`, `cubicEulerB`, `cubicEulerCF`,
  `cubicEulerCF_isPolynomialType`, `cubicEulerCF_convs_eq_partialSum`,
  `tendsto_cubicEulerCF_convs`, `cubicHypergeomSeries_isOfContinuedFractionType`,
  `depressedCubic_hypergeom_root_isOfContinuedFractionType`.
- Proposition 6.1 (lines 454–457): `trinomial_hypergeom_root`.

## Formalization notes

Corollary 2.11 uses the exact partial quotient formulas from `main.tex` lines 259–263.
-/

public section

namespace Papers.arxiv_2502_19575

open Filter Finset Topology
open scoped Nat

/-! ### Raney Fuss–Catalan hypergeometric series and degree-$k$ trinomials -/

/-- The `n`-th term $C_n^{(k)} w^n = \frac{1}{(k-1)n + 1} \binom{kn}{n} w^n$ of the Raney
$k$-Fuss–Catalan series. -/
noncomputable def raneyTerm (k : ℕ) (w : ℝ) (n : ℕ) : ℝ :=
  (Nat.raneyCatalan k n : ℝ) * w ^ n

/-- Unfolding formula for `raneyTerm`. -/
theorem raneyTerm_def (k : ℕ) (w : ℝ) (n : ℕ) :
    raneyTerm k w n = (Nat.raneyCatalan k n : ℝ) * w ^ n := by rfl

/-- Combinatorial identity $((k - 1)n + 1) C_n^{(k)} = \binom{kn}{n}$ for $k \ge 1$. -/
theorem raneyCatalan_mul_sub_add_one {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((k - 1) * n + 1) * Nat.raneyCatalan k n = (k * n).choose n := by
  have hmul : (k * n + 1) * (((k - 1) * n + 1) * Nat.raneyCatalan k n) =
      (k * n + 1) * (k * n).choose n := by
    calc (k * n + 1) * (((k - 1) * n + 1) * Nat.raneyCatalan k n)
        = ((k - 1) * n + 1) * ((k * n + 1) * Nat.raneyCatalan k n) := by ring
      _ = ((k - 1) * n + 1) * (k * n + 1).choose n := by rw [Nat.mul_raneyCatalan_eq_choose]
      _ = (k * n + 1) * (k * n).choose n := by
          have hsub : k * n + 1 - n = (k - 1) * n + 1 := by
            have hk1 : k * n = (k - 1) * n + n := by
              calc k * n = (k - 1 + 1) * n := by congr 1; omega
                _ = (k - 1) * n + n := by rw [Nat.add_mul, one_mul]
            omega
          rw [← hsub]
          have h1 := Nat.choose_mul_succ_eq (k * n) n
          calc (k * n + 1 - n) * (k * n + 1).choose n
              = (k * n + 1).choose n * (k * n + 1 - n) := Nat.mul_comm _ _
            _ = (k * n).choose n * (k * n + 1) := h1.symm
            _ = (k * n + 1) * (k * n).choose n := Nat.mul_comm _ _
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- Real division form $C_n^{(k)} = \frac{1}{(k-1)n + 1} \binom{kn}{n}$ for $k \ge 1$. -/
theorem raneyCatalan_eq_choose_div {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Nat.raneyCatalan k n : ℝ) = (Nat.choose (k * n) n : ℝ) / (((k - 1) * n + 1 : ℕ) : ℝ) := by
  have hnat : (((k - 1) * n + 1 : ℕ) : ℝ) * (Nat.raneyCatalan k n : ℝ) =
      (Nat.choose (k * n) n : ℝ) := by
    exact_mod_cast raneyCatalan_mul_sub_add_one hk n
  have hpos : (((k - 1) * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact eq_div_of_mul_eq hpos (by linarith)

private lemma raneyCatalan_factorial_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Nat.raneyCatalan k n * (n ! * (((k - 1) * n + 1) * ((k - 1) * n)!)) = (k * n)! := by
  have hle : n ≤ k * n := Nat.le_mul_of_pos_left n (by omega)
  have hsub : k * n - n = (k - 1) * n := by
    have hk1 : k * n = (k - 1) * n + n := by
      calc k * n = (k - 1 + 1) * n := by congr 1; omega
        _ = (k - 1) * n + n := by rw [Nat.add_mul, one_mul]
    omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub, ← raneyCatalan_mul_sub_add_one hk n] at hchoose
  calc Nat.raneyCatalan k n * (n ! * (((k - 1) * n + 1) * ((k - 1) * n)!))
      = (((k - 1) * n + 1) * Nat.raneyCatalan k n) * n ! * ((k - 1) * n)! := by ring
    _ = (k * n)! := hchoose

private lemma factorial_add_eq_mul_prod (m k : ℕ) :
    (m + k)! = m ! * ∏ j ∈ Finset.range k, (m + j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, Finset.prod_range_succ, ih]
    ring

private lemma raneyCatalan_step_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Nat.raneyCatalan k (n + 1) * (k - 1) ^ (k - 1) ≤ k ^ k * Nat.raneyCatalan k n := by
  have hk1 : 1 ≤ k := by omega
  have hfac0 := raneyCatalan_factorial_eq hk1 n
  have hfac1 := raneyCatalan_factorial_eq hk1 (n + 1)
  have hkn : k * (n + 1) = k * n + k := by ring
  have hfact_top : (k * (n + 1))! =
      (k * n)! * (k * (n + 1)) * ∏ j ∈ Finset.range (k - 1), (k * n + j + 1) := by
    rw [hkn, factorial_add_eq_mul_prod]
    have hkr : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
    rw [hkr, Finset.prod_range_succ]
    have hlast : k * n + (k - 1) + 1 = k * (n + 1) := by omega
    rw [hlast]
    ring
  have hfact_bot : (((k - 1) * (n + 1) + 1) * ((k - 1) * (n + 1))!) =
      (((k - 1) * n + 1) * ((k - 1) * n)!) *
        ∏ j ∈ Finset.range (k - 1), ((k - 1) * n + j + 2) := by
    have heq : ((k - 1) * (n + 1) + 1) * ((k - 1) * (n + 1))! =
        (((k - 1) * n + 1) + (k - 1))! := by
      rw [← Nat.factorial_succ]
      congr 1
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [heq, factorial_add_eq_mul_prod]
    have h1 : ((k - 1) * n + 1)! = ((k - 1) * n + 1) * ((k - 1) * n)! := Nat.factorial_succ _
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ by omega
  have hprod_bound :
      (∏ j ∈ Finset.range (k - 1), (k * n + j + 1)) * (k - 1) ^ (k - 1) ≤
        k ^ (k - 1) * ∏ j ∈ Finset.range (k - 1), ((k - 1) * n + j + 2) := by
    have hpow1 : (k - 1) ^ (k - 1) = ∏ _j ∈ Finset.range (k - 1), (k - 1) := by simp
    have hpow2 : k ^ (k - 1) = ∏ _j ∈ Finset.range (k - 1), k := by simp
    rw [hpow1, hpow2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    have hlin : (k - 1) * (k * n) = k * ((k - 1) * n) := by ring
    calc (k * n + j + 1) * (k - 1)
        = (k * n) * (k - 1) + (j + 1) * (k - 1) := by ring
      _ = k * ((k - 1) * n) + (j + 1) * (k - 1) := by rw [mul_comm (k * n), hlin]
      _ ≤ k * ((k - 1) * n) + (j + 2) * k := by gcongr <;> omega
      _ = k * ((k - 1) * n + j + 2) := by ring
  have hden_pos : 0 < (n + 1)! * (((k - 1) * (n + 1) + 1) * ((k - 1) * (n + 1))!) := by
    positivity
  refine Nat.le_of_mul_le_mul_right ?_ hden_pos
  calc Nat.raneyCatalan k (n + 1) * (k - 1) ^ (k - 1) *
        ((n + 1)! * (((k - 1) * (n + 1) + 1) * ((k - 1) * (n + 1))!))
      = (Nat.raneyCatalan k (n + 1) *
          ((n + 1)! * (((k - 1) * (n + 1) + 1) * ((k - 1) * (n + 1))!))) *
          (k - 1) ^ (k - 1) := by ring
    _ = (k * (n + 1))! * (k - 1) ^ (k - 1) := by rw [hfac1]
    _ = (k * n)! * (k * (n + 1)) *
          ((∏ j ∈ Finset.range (k - 1), (k * n + j + 1)) * (k - 1) ^ (k - 1)) := by
          rw [hfact_top]; ring
    _ ≤ (k * n)! * (k * (n + 1)) *
          (k ^ (k - 1) * ∏ j ∈ Finset.range (k - 1), ((k - 1) * n + j + 2)) :=
          Nat.mul_le_mul_left _ hprod_bound
    _ = (k ^ ((k - 1) + 1) * Nat.raneyCatalan k n) *
          ((n + 1) * n ! * ((((k - 1) * n + 1) * ((k - 1) * n)!) *
            ∏ j ∈ Finset.range (k - 1), ((k - 1) * n + j + 2))) := by
          rw [← hfac0, pow_succ']
          ring
    _ = k ^ k * Nat.raneyCatalan k n *
          ((n + 1)! * (((k - 1) * (n + 1) + 1) * ((k - 1) * (n + 1))!)) := by
          have hkr : (k - 1) + 1 = k := by omega
          rw [hkr, ← hfact_bot, Nat.factorial_succ]

private lemma raneyCatalan_le_pow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (Nat.raneyCatalan k n : ℝ) ≤
      ((k : ℝ) ^ k / (((k - 1 : ℕ) : ℝ) ^ (k - 1))) ^ n := by
  have hk1_gt0 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk1_pos : (0 : ℝ) < (((k - 1 : ℕ) : ℝ) ^ (k - 1)) := by positivity
  have hnat : ∀ m : ℕ, Nat.raneyCatalan k m * ((k - 1) ^ (k - 1)) ^ m ≤ (k ^ k) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc Nat.raneyCatalan k (m + 1) * ((k - 1) ^ (k - 1)) ^ (m + 1)
          = (Nat.raneyCatalan k (m + 1) * (k - 1) ^ (k - 1)) * ((k - 1) ^ (k - 1)) ^ m := by
              rw [pow_succ']; ring
        _ ≤ (k ^ k * Nat.raneyCatalan k m) * ((k - 1) ^ (k - 1)) ^ m :=
              Nat.mul_le_mul_right _ (raneyCatalan_step_le hk m)
        _ = k ^ k * (Nat.raneyCatalan k m * ((k - 1) ^ (k - 1)) ^ m) := by ring
        _ ≤ k ^ k * (k ^ k) ^ m := Nat.mul_le_mul_left _ ih
        _ = (k ^ k) ^ (m + 1) := (pow_succ' _ m).symm
  have hreal : (Nat.raneyCatalan k n : ℝ) * (((k - 1 : ℕ) : ℝ) ^ (k - 1)) ^ n ≤
      ((k : ℝ) ^ k) ^ n := by exact_mod_cast hnat n
  rw [div_pow, le_div_iff₀ (pow_pos hk1_pos n)]
  exact hreal

private lemma summable_norm_raneyTerm {k : ℕ} (hk : 2 ≤ k) {w : ℝ}
    (hw : |w| * ((k : ℝ) ^ k / (((k - 1 : ℕ) : ℝ) ^ (k - 1))) < 1) :
    Summable (fun n : ℕ ↦ ‖raneyTerm k w n‖) := by
  let R : ℝ := |w| * ((k : ℝ) ^ k / (((k - 1 : ℕ) : ℝ) ^ (k - 1)))
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  refine (summable_geometric_of_lt_one hR_nonneg hw).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ ?_
  dsimp [raneyTerm, R]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, mul_pow, mul_comm (|w| ^ n)]
  exact mul_le_mul_of_nonneg_right (raneyCatalan_le_pow hk n) (pow_nonneg (abs_nonneg w) n)

/-- Convergence of the Raney $k$-Fuss–Catalan series for
$|w| \cdot \frac{k^k}{(k-1)^{k-1}} < 1$ ($k \ge 2$). -/
theorem summable_raneyTerm {k : ℕ} (hk : 2 ≤ k) {w : ℝ}
    (hw : |w| * ((k : ℝ) ^ k / (((k - 1 : ℕ) : ℝ) ^ (k - 1))) < 1) :
    Summable (raneyTerm k w) :=
  (summable_norm_raneyTerm hk hw).of_norm

private lemma tsum_raney_powerSeries_pow {k : ℕ} (hk : 2 ≤ k) {w : ℝ}
    (hw : |w| * ((k : ℝ) ^ k / (((k - 1 : ℕ) : ℝ) ^ (k - 1))) < 1) :
    ∀ m : ℕ,
      Summable (fun n : ℕ ↦
        ‖(((PowerSeries.raneyCatalanSeries k ^ m).coeff n : ℕ) : ℝ) * w ^ n‖) ∧
      (∑' n : ℕ, (((PowerSeries.raneyCatalanSeries k ^ m).coeff n : ℕ) : ℝ) * w ^ n) =
        (∑' n : ℕ, raneyTerm k w n) ^ m := by
  have habs1 : Summable (fun n ↦ ‖raneyTerm k w n‖) := summable_norm_raneyTerm hk hw
  intro m
  induction m with
  | zero =>
    have h0 : ∀ n : ℕ,
        (((PowerSeries.raneyCatalanSeries k ^ 0).coeff n : ℕ) : ℝ) * w ^ n =
          if n = 0 then (1 : ℝ) else 0 := by
      intro n
      cases n <;> simp [PowerSeries.coeff_one]
    simp_rw [h0]
    refine ⟨?_, ?_⟩
    · have hnorm : (fun n : ℕ ↦ ‖if n = 0 then (1 : ℝ) else 0‖) =
          fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
        ext n; split_ifs <;> simp
      rw [hnorm]
      exact (hasSum_ite_eq 0 (1 : ℝ)).summable
    · simp
  | succ m ihm =>
    obtain ⟨habs_m, htsum_m⟩ := ihm
    let f : ℕ → ℝ := fun j ↦ (((PowerSeries.raneyCatalanSeries k ^ m).coeff j : ℕ) : ℝ) * w ^ j
    have habs_f : Summable (fun n : ℕ ↦ ‖f n‖) := habs_m
    have hcoeff_prod : ∀ n : ℕ,
        (((PowerSeries.raneyCatalanSeries k ^ (m + 1)).coeff n : ℕ) : ℝ) * w ^ n =
          ∑ kl ∈ Finset.antidiagonal n, f kl.1 * raneyTerm k w kl.2 := by
      intro n
      rw [pow_succ, PowerSeries.coeff_mul, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
      dsimp [f, raneyTerm]
      rw [PowerSeries.coeff_raneyCatalanSeries, Nat.cast_mul, ← hadd, pow_add]
      ring
    simp_rw [hcoeff_prod]
    refine ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm (f := f) (g := raneyTerm k w)
      habs_f habs1, ?_⟩
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := f) (g := raneyTerm k w)
      habs_f habs1]
    dsimp only [f]
    rw [htsum_m, pow_succ]

/-- **Analytic Raney functional equation**: For $k \ge 2$ and
$|w| \cdot \frac{k^k}{(k-1)^{k-1}} < 1$, the sum $G = \sum_{n \ge 0} C_n^{(k)} w^n$ satisfies
$G = 1 + w G^k$. -/
theorem tsum_raneyTerm_eq_one_add_mul_pow {k : ℕ} (hk : 2 ≤ k) {w : ℝ}
    (hw : |w| * ((k : ℝ) ^ k / (((k - 1 : ℕ) : ℝ) ^ (k - 1))) < 1) :
    (∑' n : ℕ, raneyTerm k w n) = 1 + w * (∑' n : ℕ, raneyTerm k w n) ^ k := by
  obtain ⟨_, htsum_k⟩ := tsum_raney_powerSeries_pow hk hw k
  have hterm_eq : ∀ n : ℕ,
      raneyTerm k w n =
        (if n = 0 then (1 : ℝ) else 0) +
          (if n = 0 then (0 : ℝ) else
            w * (((PowerSeries.raneyCatalanSeries k ^ k).coeff (n - 1) : ℕ) : ℝ) *
              w ^ (n - 1)) := by
    intro n
    dsimp [raneyTerm]
    have hps :=
      congrArg (PowerSeries.coeff n) (PowerSeries.raneyCatalanSeries_eq_one_add_X_mul_pow k)
    rw [PowerSeries.coeff_raneyCatalanSeries, map_add, PowerSeries.coeff_one] at hps
    cases n with
    | zero =>
      simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul] at hps
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel] at hps ⊢
      rw [hps, pow_succ']
      ring
  have hsum_ite : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hsum_shift : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else
        w * (((PowerSeries.raneyCatalanSeries k ^ k).coeff (n - 1) : ℕ) : ℝ) * w ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    have hbase : Summable (fun m : ℕ ↦
        (((PowerSeries.raneyCatalanSeries k ^ k).coeff m : ℕ) : ℝ) * w ^ m) :=
      (tsum_raney_powerSeries_pow hk hw k).1.of_norm
    simpa [mul_assoc] using hbase.mul_left w
  calc ∑' n : ℕ, raneyTerm k w n
      = ∑' n : ℕ, ((if n = 0 then (1 : ℝ) else 0) +
          (if n = 0 then (0 : ℝ) else
            w * (((PowerSeries.raneyCatalanSeries k ^ k).coeff (n - 1) : ℕ) : ℝ) *
              w ^ (n - 1))) :=
        tsum_congr hterm_eq
    _ = (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0) +
          (∑' n : ℕ, if n = 0 then (0 : ℝ) else
            w * (((PowerSeries.raneyCatalanSeries k ^ k).coeff (n - 1) : ℕ) : ℝ) *
              w ^ (n - 1)) :=
        hsum_ite.tsum_add hsum_shift
    _ = 1 + ∑' m : ℕ,
          (w * ((((PowerSeries.raneyCatalanSeries k ^ k).coeff m : ℕ) : ℝ) * w ^ m)) := by
        rw [tsum_ite_eq 0 (fun _ ↦ (1 : ℝ)), hsum_shift.tsum_eq_zero_add]
        simp [mul_assoc]
    _ = 1 + w * (∑' n : ℕ, raneyTerm k w n) ^ k := by
        rw [tsum_mul_left, htsum_k]

/-- Let $P(x) = x^k + ax + b$ ($k \ge 2$). If
$\left|\frac{(k-1)^{k-1} a^k}{k^k b^{k-1}}\right| > 1$, then
$$\alpha = (-b/a) \sum_{n \ge 0} \frac{1}{(k-1)n + 1} \binom{kn}{n}
  \left(\frac{(-1)^k b^{k-1}}{a^k}\right)^n$$
converges and is a root of $P(x) = 0$. -/
theorem trinomial_hypergeom_root {k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (hratio : 1 < |(((k - 1 : ℕ) : ℝ) ^ (k - 1) * a ^ k) / ((k : ℝ) ^ k * b ^ (k - 1))|) :
    let w := (-1 : ℝ) ^ k * b ^ (k - 1) / a ^ k
    let α := (-b / a) * ∑' n : ℕ,
      ((Nat.choose (k * n) n : ℝ) / (((k - 1) * n + 1 : ℕ) : ℝ)) * w ^ n
    Summable (fun n : ℕ ↦
      ((Nat.choose (k * n) n : ℝ) / (((k - 1) * n + 1 : ℕ) : ℝ)) * w ^ n) ∧
      α ^ k + a * α + b = 0 := by
  intro w α
  have hk1 : 1 ≤ k := by omega
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_pow (by omega), mul_zero, zero_div, abs_zero] at hratio
    linarith
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow (by omega), mul_zero, div_zero, abs_zero] at hratio
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) ^ (k - 1) := by
    have : 0 < k - 1 := by omega
    positivity
  have hw_bound : |w| * ((k : ℝ) ^ k / (((k - 1 : ℕ) : ℝ) ^ (k - 1))) < 1 := by
    have hinv : (|w| * ((k : ℝ) ^ k / (((k - 1 : ℕ) : ℝ) ^ (k - 1))))⁻¹ =
        |(((k - 1 : ℕ) : ℝ) ^ (k - 1) * a ^ k) / ((k : ℝ) ^ k * b ^ (k - 1))| := by
      dsimp [w]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_div,
        abs_mul, abs_mul, abs_of_pos hk1_pos, abs_of_pos hk_pos, abs_pow, abs_pow]
      field_simp
    calc |w| * ((k : ℝ) ^ k / (((k - 1 : ℕ) : ℝ) ^ (k - 1)))
        = (|(((k - 1 : ℕ) : ℝ) ^ (k - 1) * a ^ k) / ((k : ℝ) ^ k * b ^ (k - 1))|)⁻¹ := by
          rw [← hinv, inv_inv]
      _ < 1 := inv_lt_one_of_one_lt₀ hratio
  have hterm_eq :
      (fun n : ℕ ↦ ((Nat.choose (k * n) n : ℝ) / (((k - 1) * n + 1 : ℕ) : ℝ)) * w ^ n) =
        raneyTerm k w := by
    ext n
    dsimp [raneyTerm]
    rw [raneyCatalan_eq_choose_div hk1 n]
  rw [hterm_eq]
  refine ⟨summable_raneyTerm hk hw_bound, ?_⟩
  set G : ℝ := ∑' n : ℕ, raneyTerm k w n
  have hG : G = 1 + w * G ^ k := tsum_raneyTerm_eq_one_add_mul_pow hk hw_bound
  have hα_eq : α = (-b / a) * G := by
    dsimp [α, G]
    rw [hterm_eq]
  rw [hα_eq]
  have hpow_neg : (-b / a) ^ k = (-1 : ℝ) ^ k * (b ^ k / a ^ k) := by
    rw [show -b / a = (-1 : ℝ) * (b / a) by ring, mul_pow, div_pow]
  have hk_split : b ^ k = b * b ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  calc ((-b / a) * G) ^ k + a * ((-b / a) * G) + b
      = (-b / a) ^ k * G ^ k + a * ((-b / a) * G) + b := by rw [mul_pow]
    _ = b * (1 + ((-1 : ℝ) ^ k * b ^ (k - 1) / a ^ k) * G ^ k - G) := by
        rw [hpow_neg, hk_split]
        field_simp
        ring
    _ = b * (1 + w * G ^ k - G) := rfl
    _ = 0 := by rw [← hG, sub_self, mul_zero]

/-! ### Cubic hypergeometric series $S(c)$ (Lemma 2.10 / `\label{lem4}`) -/

/-- The `n`-th term $\frac{1}{2n+1} \binom{3n}{n} c^{-n}$ of Cohen's cubic series $S(c)$. -/
noncomputable def cubicHypergeomTerm (c : ℝ) (n : ℕ) : ℝ :=
  ((Nat.choose (3 * n) n : ℝ) / (2 * n + 1)) * c⁻¹ ^ n

/-- Unfolding formula for `cubicHypergeomTerm`. -/
theorem cubicHypergeomTerm_def (c : ℝ) (n : ℕ) :
    cubicHypergeomTerm c n = ((Nat.choose (3 * n) n : ℝ) / (2 * n + 1)) * c⁻¹ ^ n := by rfl

/-- The cubic hypergeometric series $S(c) = \sum_{n \ge 0} \frac{1}{2n+1} \binom{3n}{n} c^{-n}$. -/
noncomputable def cubicHypergeomSeries (c : ℝ) : ℝ :=
  ∑' n : ℕ, cubicHypergeomTerm c n

/-- Unfolding formula for `cubicHypergeomSeries`. -/
theorem cubicHypergeomSeries_def (c : ℝ) :
    cubicHypergeomSeries c = ∑' n : ℕ, cubicHypergeomTerm c n := by rfl

/-- Relates `cubicHypergeomTerm` to `raneyTerm 3`. -/
theorem cubicHypergeomTerm_eq_raneyTerm (c : ℝ) (n : ℕ) :
    cubicHypergeomTerm c n = raneyTerm 3 c⁻¹ n := by
  rw [cubicHypergeomTerm_def, raneyTerm_def, raneyCatalan_eq_choose_div (by decide : 1 ≤ 3) n]
  push_cast
  ring

/-- For $|c| > 27/4$, the cubic hypergeometric series $S(c)$ converges. -/
theorem summable_cubicHypergeomSeries {c : ℝ} (hc : 27 / 4 < |c|) :
    Summable (cubicHypergeomTerm c) := by
  have hc_pos : 0 < |c| := by linarith
  have hw : |c⁻¹| * ((3 : ℝ) ^ 3 / (((3 - 1 : ℕ) : ℝ) ^ (3 - 1))) < 1 := by
    rw [abs_inv]
    norm_num
    rw [inv_mul_lt_iff₀ hc_pos]
    linarith
  have heq : cubicHypergeomTerm c = raneyTerm 3 c⁻¹ := funext (cubicHypergeomTerm_eq_raneyTerm c)
  rw [heq]
  exact summable_raneyTerm (by decide) hw

/-- For $|c| > 27/4$, $\beta = S(c)$ is a root of $x^3 - cx + c = 0$. -/
theorem cubicHypergeomSeries_is_root {c : ℝ} (hc : 27 / 4 < |c|) :
    cubicHypergeomSeries c ^ 3 - c * cubicHypergeomSeries c + c = 0 := by
  have hc_pos : 0 < |c| := by linarith
  have hc_ne : c ≠ 0 := abs_pos.mp hc_pos
  have hw : |c⁻¹| * ((3 : ℝ) ^ 3 / (((3 - 1 : ℕ) : ℝ) ^ (3 - 1))) < 1 := by
    rw [abs_inv]
    norm_num
    rw [inv_mul_lt_iff₀ hc_pos]
    linarith
  have hG : (∑' n : ℕ, raneyTerm 3 c⁻¹ n) = 1 + c⁻¹ * (∑' n : ℕ, raneyTerm 3 c⁻¹ n) ^ 3 :=
    tsum_raneyTerm_eq_one_add_mul_pow (by decide) hw
  have hS : cubicHypergeomSeries c = ∑' n : ℕ, raneyTerm 3 c⁻¹ n := by
    rw [cubicHypergeomSeries_def]
    exact tsum_congr (cubicHypergeomTerm_eq_raneyTerm c)
  rw [hS]
  have h2 : c * ∑' n : ℕ, raneyTerm 3 c⁻¹ n = c + (∑' n : ℕ, raneyTerm 3 c⁻¹ n) ^ 3 := by
    calc c * ∑' n : ℕ, raneyTerm 3 c⁻¹ n
        = c * (1 + c⁻¹ * (∑' n : ℕ, raneyTerm 3 c⁻¹ n) ^ 3) := by rw [← hG]
      _ = c + (∑' n : ℕ, raneyTerm 3 c⁻¹ n) ^ 3 := by field_simp
  linear_combination -h2

/-- If $c < -27/4$, then $S(c)$ is the unique real root of $x^3 - cx + c = 0$. -/
theorem cubicHypergeomSeries_unique_real_root_of_lt {c : ℝ} (hc : c < -27 / 4) :
    cubicHypergeomSeries c ^ 3 - c * cubicHypergeomSeries c + c = 0 ∧
      ∀ x : ℝ, x ^ 3 - c * x + c = 0 → x = cubicHypergeomSeries c := by
  have habs : 27 / 4 < |c| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hroot := cubicHypergeomSeries_is_root habs
  refine ⟨hroot, fun x hx ↦ ?_⟩
  have hdiff : x ^ 3 - c * x + c -
      (cubicHypergeomSeries c ^ 3 - c * cubicHypergeomSeries c + c) =
      (x - cubicHypergeomSeries c) *
        ((x + cubicHypergeomSeries c / 2) ^ 2 + 3 * cubicHypergeomSeries c ^ 2 / 4 - c) := by
    ring
  rw [hx, hroot, sub_zero] at hdiff
  rcases mul_eq_zero.mp hdiff.symm with hsub | hquad
  · exact sub_eq_zero.mp hsub
  · exfalso
    nlinarith [sq_nonneg (x + cubicHypergeomSeries c / 2), sq_nonneg (cubicHypergeomSeries c)]

/-- If $c > 27/4$, then $1 < S(c) < 3/2$. -/
theorem cubicHypergeomSeries_mem_Ioo_of_gt {c : ℝ} (hc : 27 / 4 < c) :
    1 < cubicHypergeomSeries c ∧ cubicHypergeomSeries c < 3 / 2 := by
  have habs : 27 / 4 < |c| := by rwa [abs_of_pos (by linarith)]
  have hsum := summable_cubicHypergeomSeries habs
  have hc_pos : 0 < c := by linarith
  have hgt1 : 1 < cubicHypergeomSeries c := by
    have h0 : cubicHypergeomTerm c 0 = 1 := by simp [cubicHypergeomTerm_def]
    have h1 : 0 < cubicHypergeomTerm c 1 := by
      rw [cubicHypergeomTerm_def]
      norm_num
      exact hc_pos
    have hle : cubicHypergeomTerm c 0 + cubicHypergeomTerm c 1 ≤ cubicHypergeomSeries c := by
      rw [cubicHypergeomSeries_def, ← Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      exact hsum.sum_le_tsum {0, 1} fun n _ ↦ by
        rw [cubicHypergeomTerm_def]
        positivity
    linarith
  have hne_three_halves : ∀ t : ℝ, 27 / 4 < t → cubicHypergeomSeries t ≠ 3 / 2 := by
    intro t ht heq
    have ht_abs : 27 / 4 < |t| := by rwa [abs_of_pos (by linarith)]
    have htr := cubicHypergeomSeries_is_root ht_abs
    rw [heq] at htr
    linarith
  have hS27_lt : cubicHypergeomSeries 27 < 3 / 2 := by
    have habs27 : 27 / 4 < |(27 : ℝ)| := by norm_num
    have hsum27 := summable_cubicHypergeomSeries habs27
    have hgeom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hle : cubicHypergeomSeries 27 ≤ ∑' n : ℕ, (1 / 4 : ℝ) ^ n := by
      rw [cubicHypergeomSeries_def]
      refine hsum27.tsum_le_tsum (fun n ↦ ?_) hgeom
      rw [cubicHypergeomTerm_eq_raneyTerm, raneyTerm_def]
      have hrc := raneyCatalan_le_pow (by decide : 2 ≤ 3) n
      norm_num at hrc
      calc (Nat.raneyCatalan 3 n : ℝ) * (27 : ℝ)⁻¹ ^ n
          ≤ (27 / 4 : ℝ) ^ n * (27 : ℝ)⁻¹ ^ n :=
            mul_le_mul_of_nonneg_right hrc (by positivity)
        _ = (1 / 4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    linarith
  have hcont : ContinuousOn cubicHypergeomSeries (Set.Ioi (27 / 4)) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨x, hx⟩
    rw [Set.mem_Ioi] at hx
    let r : ℝ := (27 / 4 + x) / 2
    have hr_gt : 27 / 4 < r := by change 27 / 4 < (27 / 4 + x) / 2; linarith
    have hr_lt : r < x := by change (27 / 4 + x) / 2 < x; linarith
    let q : ℝ := (27 / 4) / r
    have hq_nonneg : 0 ≤ q := by positivity
    have hq_lt1 : q < 1 := by
      dsimp [q]
      rw [div_lt_one (by linarith)]
      exact hr_gt
    have hterm_cont : ∀ n : ℕ,
        ContinuousOn (fun y : ℝ ↦ cubicHypergeomTerm y n) (Set.Ioi r) := by
      intro n
      simp_rw [cubicHypergeomTerm_def]
      fun_prop (disch := intro y hy; exact ne_of_gt (lt_trans (by linarith) hy))
    have hcont_r' : ContinuousOn (fun y : ℝ ↦ ∑' n : ℕ, cubicHypergeomTerm y n) (Set.Ioi r) := by
      refine continuousOn_tsum hterm_cont (summable_geometric_of_lt_one hq_nonneg hq_lt1) ?_
      intro n y hy
      rw [Set.mem_Ioi] at hy
      have hy_pos : 0 < y := lt_trans (by linarith) hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by rw [cubicHypergeomTerm_def]; positivity),
        cubicHypergeomTerm_eq_raneyTerm, raneyTerm_def]
      have hrc := raneyCatalan_le_pow (by decide : 2 ≤ 3) n
      norm_num at hrc
      calc (Nat.raneyCatalan 3 n : ℝ) * y⁻¹ ^ n
          ≤ (27 / 4 : ℝ) ^ n * r⁻¹ ^ n := by gcongr
        _ = q ^ n := by
            dsimp [q]
            rw [← mul_pow, show (27 / 4 : ℝ) * r⁻¹ = (27 / 4) / r by ring]
    have hfun : (fun y : ℝ ↦ ∑' n : ℕ, cubicHypergeomTerm y n) = cubicHypergeomSeries := by
      funext y
      exact (cubicHypergeomSeries_def y).symm
    have hcont_r : ContinuousOn cubicHypergeomSeries (Set.Ioi r) := hfun ▸ hcont_r'
    have hnhds : Set.Ioi r ∈ 𝓝 x := Ioi_mem_nhds hr_lt
    have hcat : ContinuousAt cubicHypergeomSeries x := (hcont_r x hr_lt).continuousAt hnhds
    exact hcat.comp continuous_subtype_val.continuousAt
  refine ⟨hgt1, ?_⟩
  by_contra! hge
  have hconn : IsConnected (Set.Ioi (27 / 4 : ℝ)) := isConnected_Ioi
  have himg := hconn.image cubicHypergeomSeries hcont
  have hmem : (3 / 2 : ℝ) ∈ Set.Icc (cubicHypergeomSeries 27) (cubicHypergeomSeries c) :=
    ⟨hS27_lt.le, hge⟩
  have hsub := himg.isPreconnected.Icc_subset
    (Set.mem_image_of_mem _ (by norm_num : (27 : ℝ) ∈ Set.Ioi (27 / 4)))
    (Set.mem_image_of_mem _ hc)
  obtain ⟨t, ht, hteq⟩ := hsub hmem
  exact hne_three_halves t ht hteq

/-- For $c > 27/4$, any real root $x$ of $x^3 - cx + c = 0$ with $|x| < 3/2$ equals $S(c)$
(in particular any root with $1 < |x| < 3/2$). -/
theorem cubicHypergeomSeries_eq_of_abs_lt {c x : ℝ} (hc : 27 / 4 < c)
    (hx : x ^ 3 - c * x + c = 0) (hx_lt : |x| < 3 / 2) :
    x = cubicHypergeomSeries c := by
  have habs : 27 / 4 < |c| := by rwa [abs_of_pos (by linarith)]
  have hs_root := cubicHypergeomSeries_is_root habs
  obtain ⟨hs_gt1, hs_lt⟩ := cubicHypergeomSeries_mem_Ioo_of_gt hc
  have hdiff :
      (x - cubicHypergeomSeries c) *
        (x ^ 2 + x * cubicHypergeomSeries c + cubicHypergeomSeries c ^ 2 - c) = 0 := by
    linear_combination hx - hs_root
  rcases mul_eq_zero.mp hdiff with hsub | hquad
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hx_bounds : -(3 / 2 : ℝ) < x ∧ x < 3 / 2 := abs_lt.mp hx_lt
    have h1 : x ^ 2 < 9 / 4 := by nlinarith
    have h2 : x * cubicHypergeomSeries c < 9 / 4 := by nlinarith
    have h3 : cubicHypergeomSeries c ^ 2 < 9 / 4 := by nlinarith
    linarith

/-- For $c > 27/4$, if $X^3 - cX + c = (X - \beta_1)(X - \beta_2)(X - \beta_3)$ with
$\beta_1 < -3 < 1 < \beta_2 < 3/2 < \beta_3$, then $S(c) = \beta_2$. -/
theorem cubicHypergeomSeries_eq_middle_root {c β₁ β₂ β₃ : ℝ} (hc : 27 / 4 < c)
    (hβ₁ : β₁ < -3) (hβ₂1 : 1 < β₂) (hβ₂2 : β₂ < 3 / 2) (hβ₃ : 3 / 2 < β₃)
    (hfac : trinomialCubicPoly c =
      (Polynomial.X - Polynomial.C β₁) * (Polynomial.X - Polynomial.C β₂) *
        (Polynomial.X - Polynomial.C β₃)) :
    cubicHypergeomSeries c = β₂ := by
  have habs : 27 / 4 < |c| := by rwa [abs_of_pos (by linarith)]
  obtain ⟨hS1, hS2⟩ := cubicHypergeomSeries_mem_Ioo_of_gt hc
  have hroot := (trinomial_root_iff_of_three_roots hfac (cubicHypergeomSeries c)).mp
    (cubicHypergeomSeries_is_root habs)
  rcases hroot with h | h | h <;> linarith

/-- Let $P(x) = x^3 + ax + b$ with $|r(P)| = |4a^3 / (27b^2)| > 1$. Then
$$\alpha = (-b/a) \sum_{n \ge 0} \frac{1}{2n+1} \binom{3n}{n} (-b^2 / a^3)^n$$
converges and is a root of $P(x) = 0$; moreover, $\alpha$ is the unique real root of $P$ when
$4a^3 / (27b^2) > 1$, and otherwise $\alpha$ is the unique root of $P$ satisfying
$|b/a| < |\alpha| < \frac{3}{2}|b/a|$. -/
theorem depressedCubic_hypergeom_root {a b : ℝ} (hr : 1 < |4 * a ^ 3 / (27 * b ^ 2)|) :
    let α := (-b / a) * ∑' n : ℕ,
      ((Nat.choose (3 * n) n : ℝ) / (2 * n + 1)) * (-b ^ 2 / a ^ 3) ^ n
    Summable (fun n : ℕ ↦
      ((Nat.choose (3 * n) n : ℝ) / (2 * n + 1)) * (-b ^ 2 / a ^ 3) ^ n) ∧
      α ^ 3 + a * α + b = 0 ∧
      (1 < 4 * a ^ 3 / (27 * b ^ 2) → ∀ x : ℝ, x ^ 3 + a * x + b = 0 → x = α) ∧
      (¬(1 < 4 * a ^ 3 / (27 * b ^ 2)) →
        |b / a| < |α| ∧ |α| < (3 / 2) * |b / a| ∧
          ∀ x : ℝ, x ^ 3 + a * x + b = 0 →
            |b / a| < |x| → |x| < (3 / 2) * |b / a| → x = α) := by
  intro α
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at hr
    norm_num at hr
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0] at hr
    norm_num at hr
  let c : ℝ := -a ^ 3 / b ^ 2
  have hc_inv : c⁻¹ = -b ^ 2 / a ^ 3 := by
    dsimp [c]
    field_simp
  have hc_abs : 27 / 4 < |c| := by
    dsimp [c]
    rw [abs_div] at hr ⊢
    rw [abs_neg]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 27)] at hr
    have hb2_pos : 0 < |b ^ 2| := abs_pos.mpr (pow_ne_zero 2 hb_ne)
    rw [one_lt_div (by positivity)] at hr
    rw [lt_div_iff₀ hb2_pos]
    linarith
  have hsumm : Summable (fun n : ℕ ↦
      ((Nat.choose (3 * n) n : ℝ) / (2 * n + 1)) * (-b ^ 2 / a ^ 3) ^ n) :=
    (summable_cubicHypergeomSeries hc_abs).congr fun n ↦ by
      simp [cubicHypergeomTerm_def, hc_inv]
  have hα_eq : α = (-b / a) * cubicHypergeomSeries c := by
    dsimp [α]
    rw [cubicHypergeomSeries_def]
    simp_rw [cubicHypergeomTerm_def, hc_inv]
  have hS_root := cubicHypergeomSeries_is_root hc_abs
  have hα_root : α ^ 3 + a * α + b = 0 := by
    rw [hα_eq]
    have hc_def : c = -a ^ 3 / b ^ 2 := rfl
    have hid :
        ((-b / a) * cubicHypergeomSeries c) ^ 3 + a * ((-b / a) * cubicHypergeomSeries c) + b =
          (b ^ 3 / a ^ 3) *
            (-(cubicHypergeomSeries c ^ 3) + (-a ^ 3 / b ^ 2) * cubicHypergeomSeries c -
              (-a ^ 3 / b ^ 2)) := by
      field_simp
      ring
    rw [hid, ← hc_def]
    linear_combination -(b ^ 3 / a ^ 3) * hS_root
  have htrans_root : ∀ x : ℝ,
      x ^ 3 + a * x + b = 0 → (-a / b * x) ^ 3 - c * (-a / b * x) + c = 0 := by
    intro x hx
    have hid : (-a / b * x) ^ 3 - (-a ^ 3 / b ^ 2) * (-a / b * x) + (-a ^ 3 / b ^ 2) =
        (-a ^ 3 / b ^ 3) * (x ^ 3 + a * x + b) := by
      field_simp
      ring
    dsimp [c]
    rw [hid, hx, mul_zero]
  refine ⟨hsumm, hα_root, ?_, ?_⟩
  · intro hr_pos x hx
    have hc_lt : c < -27 / 4 := by
      have hr_eq : 4 * a ^ 3 / (27 * b ^ 2) = -(4 / 27) * c := by
        dsimp [c]; field_simp
      linarith
    obtain ⟨_, huniq⟩ := cubicHypergeomSeries_unique_real_root_of_lt hc_lt
    have heq := huniq (-a / b * x) (htrans_root x hx)
    rw [hα_eq]
    have hmul := congrArg ((-b / a) * ·) heq
    have hcancel : (-b / a) * (-a / b * x) = x := by field_simp
    rwa [hcancel] at hmul
  · intro hr_not_pos
    have hc_gt : 27 / 4 < c := by
      have hr_eq : 4 * a ^ 3 / (27 * b ^ 2) = -(4 / 27) * c := by
        dsimp [c]; field_simp
      have hneg_r : 4 * a ^ 3 / (27 * b ^ 2) < -1 := by
        rcases abs_cases (4 * a ^ 3 / (27 * b ^ 2)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith
      linarith
    obtain ⟨hS_gt1, hS_lt⟩ := cubicHypergeomSeries_mem_Ioo_of_gt hc_gt
    have hba_pos : 0 < |b / a| := abs_pos.mpr (div_ne_zero hb_ne ha_ne)
    have hα_abs : |α| = |b / a| * cubicHypergeomSeries c := by
      rw [hα_eq, abs_mul, neg_div, abs_neg, abs_of_pos (by linarith : 0 < cubicHypergeomSeries c)]
    refine ⟨?_, ?_, fun x hx _ hx2 ↦ ?_⟩
    · rw [hα_abs]; nlinarith
    · rw [hα_abs]; nlinarith
    · have hy_root := htrans_root x hx
      have hab_pos : 0 < |a / b| := abs_pos.mpr (div_ne_zero ha_ne hb_ne)
      have hprod_one : |a / b| * |b / a| = 1 := by
        rw [← abs_mul, show (a / b) * (b / a) = 1 by field_simp, abs_one]
      have hy_lt : |-a / b * x| < 3 / 2 := by
        rw [abs_mul, neg_div, abs_neg]
        calc |a / b| * |x| < |a / b| * ((3 / 2) * |b / a|) :=
              mul_lt_mul_of_pos_left hx2 hab_pos
          _ = (3 / 2) * (|a / b| * |b / a|) := by ring
          _ = 3 / 2 := by rw [hprod_one, mul_one]
      have hy_eq := cubicHypergeomSeries_eq_of_abs_lt hc_gt hy_root hy_lt
      rw [hα_eq, ← hy_eq]
      field_simp

/-! ### Euler's polynomial continued fraction for $S(c)$ (Corollary 2.11 / `\label{cor3}`) -/

/-- Partial denominators $a(n)$ of Euler's polynomial continued fraction for $S(c)$:
$a(0) = 1$, $a(1) = 6c$, and $a(n) = (4c + 27)n^2 + (2c - 27)n + 6$ for $n \ge 2$. -/
def cubicEulerA (c : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 6 * c
  | n + 2 =>
      (4 * c + 27) * ((n + 2 : ℕ) : ℚ) ^ 2 + (2 * c - 27) * ((n + 2 : ℕ) : ℚ) + 6

/-- Unfolding formula for `cubicEulerA`. -/
theorem cubicEulerA_def (c : ℚ) (n : ℕ) :
    cubicEulerA c n = match n with
      | 0 => 1
      | 1 => 6 * c
      | k + 2 =>
          (4 * c + 27) * ((k + 2 : ℕ) : ℚ) ^ 2 + (2 * c - 27) * ((k + 2 : ℕ) : ℚ) + 6 := by
  rcases n with _ | _ | k <;> rfl

/-- Evaluation of `cubicEulerA` at `0`. -/
@[simp, grind =]
theorem cubicEulerA_zero (c : ℚ) : cubicEulerA c 0 = 1 := by rfl

/-- Evaluation of `cubicEulerA` at `1`. -/
@[simp, grind =]
theorem cubicEulerA_one (c : ℚ) : cubicEulerA c 1 = 6 * c := by rfl

/-- Evaluation of `cubicEulerA` at `n + 2`. -/
@[simp, grind =]
theorem cubicEulerA_add_two (c : ℚ) (n : ℕ) :
    cubicEulerA c (n + 2) =
      (4 * c + 27) * ((n + 2 : ℕ) : ℚ) ^ 2 + (2 * c - 27) * ((n + 2 : ℕ) : ℚ) + 6 := by rfl

/-- Partial numerators $b(n)$ of Euler's polynomial continued fraction for $S(c)$:
$b(0) = 6$ and $b(n) = -6cn(2n + 1)(3n + 1)(3n + 2)$ for $n \ge 1$. -/
def cubicEulerB (c : ℚ) : ℕ → ℚ
  | 0 => 6
  | n + 1 =>
      -6 * c * ((n + 1 : ℕ) : ℚ) * (2 * ((n + 1 : ℕ) : ℚ) + 1) *
        (3 * ((n + 1 : ℕ) : ℚ) + 1) * (3 * ((n + 1 : ℕ) : ℚ) + 2)

/-- Unfolding formula for `cubicEulerB`. -/
theorem cubicEulerB_def (c : ℚ) (n : ℕ) :
    cubicEulerB c n = match n with
      | 0 => 6
      | k + 1 =>
          -6 * c * ((k + 1 : ℕ) : ℚ) * (2 * ((k + 1 : ℕ) : ℚ) + 1) *
            (3 * ((k + 1 : ℕ) : ℚ) + 1) * (3 * ((k + 1 : ℕ) : ℚ) + 2) := by
  cases n <;> rfl

/-- Evaluation of `cubicEulerB` at `0`. -/
@[simp, grind =]
theorem cubicEulerB_zero (c : ℚ) : cubicEulerB c 0 = 6 := by rfl

/-- Evaluation of `cubicEulerB` at `n + 1`. -/
@[simp, grind =]
theorem cubicEulerB_succ (c : ℚ) (n : ℕ) :
    cubicEulerB c (n + 1) =
      -6 * c * ((n + 1 : ℕ) : ℚ) * (2 * ((n + 1 : ℕ) : ℚ) + 1) *
        (3 * ((n + 1 : ℕ) : ℚ) + 1) * (3 * ((n + 1 : ℕ) : ℚ) + 2) := by rfl

/-- Euler's polynomial continued fraction expansion of $S(c)$. -/
def cubicEulerCF (c : ℚ) : GenContFract ℚ :=
  ofCohenSeq (cubicEulerA c) (cubicEulerB c)

/-- Unfolding formula for `cubicEulerCF`. -/
theorem cubicEulerCF_def (c : ℚ) :
    cubicEulerCF c = ofCohenSeq (cubicEulerA c) (cubicEulerB c) := by rfl

private def cubicEulerRatioSeq (c : ℚ) (n : ℕ) : ℚ :=
  let m : ℚ := ((n + 1 : ℕ) : ℚ)
  3 * (3 * m - 1) * (3 * m - 2) / (2 * m * (2 * m + 1) * c)

private def cubicEulerScaleSeq (c : ℚ) (n : ℕ) : ℚ :=
  let m : ℚ := ((n + 1 : ℕ) : ℚ)
  2 * m * (2 * m + 1) * c

private lemma seq_get?_ofStream {α : Type*} (f : ℕ → α) (n : ℕ) :
    (Stream'.Seq.ofStream f).get? n = some (f n) := rfl

private lemma cubicEulerCF_eq_equivTransform {c : ℚ} (hc : c ≠ 0) :
    cubicEulerCF c =
      (GenContFract.euler 1 (Stream'.Seq.ofStream (cubicEulerRatioSeq c))).equivTransform
        (cubicEulerScaleSeq c) := by
  ext n : 2
  · simp [cubicEulerCF_def, GenContFract.equivTransform_h]
  · cases n with
    | zero =>
      simp only [cubicEulerCF_def, ofCohenSeq_s_get?, GenContFract.equivTransform_s_zero,
        GenContFract.euler_s_zero, seq_get?_ofStream, Option.map_some, Option.some.injEq,
        GenContFract.Pair.mk.injEq, zero_add, cubicEulerB_zero, cubicEulerA_one]
      dsimp [cubicEulerScaleSeq, cubicEulerRatioSeq]
      constructor
      · field_simp; ring
      · ring
    | succ k =>
      simp only [cubicEulerCF_def, ofCohenSeq_s_get?, GenContFract.equivTransform_s_succ,
        GenContFract.euler_s_succ, seq_get?_ofStream, Option.map_some, Option.some.injEq,
        GenContFract.Pair.mk.injEq, cubicEulerB_succ, cubicEulerA_add_two]
      dsimp [cubicEulerScaleSeq, cubicEulerRatioSeq]
      push_cast
      constructor
      · field_simp; ring
      · field_simp; ring

private lemma prod_cubicEulerRatioSeq {c : ℚ} (hc : c ≠ 0) (i : ℕ) :
    ∏ j ∈ Finset.range (i + 1), cubicEulerRatioSeq c j =
      (Nat.raneyCatalan 3 (i + 1) : ℚ) * c⁻¹ ^ (i + 1) := by
  induction i with
  | zero =>
    rw [Finset.prod_range_one]
    dsimp [cubicEulerRatioSeq]
    have hrc1 : Nat.raneyCatalan 3 1 = 1 := by
      rw [Nat.raneyCatalan_def]
      norm_num
    rw [hrc1]
    push_cast
    field_simp
    ring
  | succ i ih =>
    rw [Finset.prod_range_succ, ih]
    have hstep_nat :
        (2 * (i + 2) * (2 * (i + 2) + 1)) * Nat.raneyCatalan 3 (i + 2) =
          3 * (3 * (i + 2) - 1) * (3 * (i + 2) - 2) * Nat.raneyCatalan 3 (i + 1) := by
      have hfac1 := raneyCatalan_factorial_eq (by decide : 1 ≤ 3) (i + 1)
      have hfac2 := raneyCatalan_factorial_eq (by decide : 1 ≤ 3) (i + 2)
      have h3_1 : (3 - 1) * (i + 1) = 2 * (i + 1) := by omega
      have h3_2 : (3 - 1) * (i + 2) = 2 * (i + 2) := by omega
      rw [h3_1] at hfac1
      rw [h3_2] at hfac2
      have hk_3 : 3 * (i + 2) = (3 * (i + 1)) + 3 := by omega
      have hfact3 : (3 * (i + 2))! =
          (3 * (i + 1))! * (3 * (i + 1) + 1) * (3 * (i + 1) + 2) * (3 * (i + 1) + 3) := by
        rw [hk_3, factorial_add_eq_mul_prod]
        simp [Finset.prod_range_succ]
        ring
      have hfact2_bot : ((2 * (i + 2) + 1) * (2 * (i + 2))!) =
          ((2 * (i + 1) + 1) * (2 * (i + 1))!) * (2 * (i + 2)) * (2 * (i + 2) + 1) := by
        have h1 : (2 * (i + 2) + 1) * (2 * (i + 2))! = (2 * (i + 2) + 1)! := Nat.factorial_succ _
        have h2 : (2 * (i + 1) + 1) * (2 * (i + 1))! = (2 * (i + 1) + 1)! := Nat.factorial_succ _
        have hk_2 : 2 * (i + 2) + 1 = (2 * (i + 1) + 1) + 2 := by omega
        rw [h1, h2, hk_2, factorial_add_eq_mul_prod, Finset.prod_range_succ,
          Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        have ha : 2 * (i + 1) + 1 + 0 + 1 = 2 * (i + 2) := by omega
        have hb : 2 * (i + 1) + 1 + 1 + 1 = 2 * (i + 2) + 1 := by omega
        rw [ha, hb]
        ring
      have hpos : 0 < (i + 2)! * ((2 * (i + 1) + 1) * (2 * (i + 1))!) := by positivity
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      calc 2 * (i + 2) * (2 * (i + 2) + 1) * Nat.raneyCatalan 3 (i + 2) *
            ((i + 2)! * ((2 * (i + 1) + 1) * (2 * (i + 1))!))
          = Nat.raneyCatalan 3 (i + 2) *
              ((i + 2)! * (((2 * (i + 1) + 1) * (2 * (i + 1))!) *
                (2 * (i + 2)) * (2 * (i + 2) + 1))) := by ring
        _ = Nat.raneyCatalan 3 (i + 2) *
              ((i + 2)! * ((2 * (i + 2) + 1) * (2 * (i + 2))!)) := by rw [← hfact2_bot]
        _ = (3 * (i + 2))! := hfac2
        _ = (3 * (i + 1))! * (3 * (i + 1) + 1) * (3 * (i + 1) + 2) * (3 * (i + 1) + 3) := hfact3
        _ = (Nat.raneyCatalan 3 (i + 1) * ((i + 1)! * ((2 * (i + 1) + 1) * (2 * (i + 1))!))) *
              (3 * (i + 1) + 1) * (3 * (i + 1) + 2) * (3 * (i + 1) + 3) := by rw [hfac1]
        _ = 3 * (3 * (i + 2) - 1) * (3 * (i + 2) - 2) * Nat.raneyCatalan 3 (i + 1) *
              (((i + 2) * (i + 1)!) * ((2 * (i + 1) + 1) * (2 * (i + 1))!)) := by
              have ha : 3 * (i + 2) - 1 = 3 * (i + 1) + 2 := by omega
              have hb : 3 * (i + 2) - 2 = 3 * (i + 1) + 1 := by omega
              have hc3 : 3 * (i + 1) + 3 = 3 * (i + 2) := by omega
              rw [ha, hb, hc3]
              ring
        _ = 3 * (3 * (i + 2) - 1) * (3 * (i + 2) - 2) * Nat.raneyCatalan 3 (i + 1) *
              ((i + 2)! * ((2 * (i + 1) + 1) * (2 * (i + 1))!)) := by
              rw [Nat.factorial_succ (i + 1)]
    have hstep_rat :
        (2 * ((i : ℚ) + 2) * (2 * ((i : ℚ) + 2) + 1)) * (Nat.raneyCatalan 3 (i + 2) : ℚ) =
        3 * (3 * ((i : ℚ) + 2) - 1) * (3 * ((i : ℚ) + 2) - 2) *
          (Nat.raneyCatalan 3 (i + 1) : ℚ) := by
      have hcast :
          ((2 * (i + 2) * (2 * (i + 2) + 1) * Nat.raneyCatalan 3 (i + 2) : ℕ) : ℚ) =
          ((3 * (3 * (i + 2) - 1) * (3 * (i + 2) - 2) * Nat.raneyCatalan 3 (i + 1) : ℕ) : ℚ) :=
        by exact_mod_cast hstep_nat
      push_cast at hcast
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
      push_cast at hcast
      exact hcast
    dsimp [cubicEulerRatioSeq]
    have hidx : ((i + 1 + 1 : ℕ) : ℚ) = (i : ℚ) + 2 := by push_cast; ring
    have hrw_rhs : c⁻¹ ^ (i + 1 + 1) = c⁻¹ ^ (i + 1) * c⁻¹ := pow_succ _ _
    rw [hrw_rhs]
    have hden_ne : 2 * ((i : ℚ) + 2) * (2 * ((i : ℚ) + 2) + 1) * c ≠ 0 :=
      mul_ne_zero (by positivity) hc
    have hden2 : 2 * ((i : ℚ) + 2) * (2 * ((i : ℚ) + 2) + 1) ≠ 0 := by positivity
    calc (Nat.raneyCatalan 3 (i + 1) : ℚ) * c⁻¹ ^ (i + 1) *
          (3 * (3 * ((i + 1 + 1 : ℕ) : ℚ) - 1) * (3 * ((i + 1 + 1 : ℕ) : ℚ) - 2) /
            (2 * ((i + 1 + 1 : ℕ) : ℚ) * (2 * ((i + 1 + 1 : ℕ) : ℚ) + 1) * c))
        = (3 * (3 * ((i : ℚ) + 2) - 1) * (3 * ((i : ℚ) + 2) - 2) *
            (Nat.raneyCatalan 3 (i + 1) : ℚ)) * (c⁻¹ ^ (i + 1) * c⁻¹) /
            (2 * ((i : ℚ) + 2) * (2 * ((i : ℚ) + 2) + 1)) := by
            rw [hidx]
            field_simp
      _ = (Nat.raneyCatalan 3 (i + 1 + 1) : ℚ) * (c⁻¹ ^ (i + 1) * c⁻¹) := by
            have hstep_rat' :
                (2 * ((i : ℚ) + 2) * (2 * ((i : ℚ) + 2) + 1)) *
                  (Nat.raneyCatalan 3 (i + 1 + 1) : ℚ) =
                3 * (3 * ((i : ℚ) + 2) - 1) * (3 * ((i : ℚ) + 2) - 2) *
                  (Nat.raneyCatalan 3 (i + 1) : ℚ) := hstep_rat
            rw [← hstep_rat']
            field_simp

/-- The `n`-th convergent of `cubicEulerCF c` equals the `n`-th partial sum of $S(c)$ for every
$c \ne 0$. -/
theorem cubicEulerCF_convs_eq_partialSum {c : ℚ} (hc : c ≠ 0) (n : ℕ) :
    (cubicEulerCF c).convs n =
      ∑ i ∈ Finset.range (n + 1), ((Nat.raneyCatalan 3 i : ℚ) * c⁻¹ ^ i) := by
  have hscale_ne : ∀ k : ℕ, cubicEulerScaleSeq c k ≠ 0 := fun k ↦ by
    dsimp [cubicEulerScaleSeq]
    exact mul_ne_zero (by positivity) hc
  rw [cubicEulerCF_eq_equivTransform hc, GenContFract.convs_equivTransform_eq hscale_ne,
    GenContFract.convs_euler, Finset.sum_range_succ']
  simp only [Nat.raneyCatalan_zero_right, Nat.cast_one, pow_zero, mul_one,
    seq_get?_ofStream, Option.getD_some, prod_cubicEulerRatioSeq hc]
  ring

/-- For $|c| > 27/4$ ($c \in \mathbb{Q}$), `cubicEulerCF c` is of polynomial type. -/
theorem cubicEulerCF_isPolynomialType {c : ℚ} (hc : 27 / 4 < |c|) :
    IsPolynomialType (cubicEulerCF c) := by
  have hc_ne : c ≠ 0 := abs_pos.mp (by linarith)
  have h4c27 : 4 * c + 27 ≠ 0 := by
    intro h0
    have hc_eq : c = -27 / 4 := by linarith
    rw [hc_eq] at hc
    norm_num at hc
  let A : Polynomial ℚ :=
    Polynomial.C (4 * c + 27) * Polynomial.X ^ 2 +
      Polynomial.C (2 * c - 27) * Polynomial.X + Polynomial.C 6
  let B : Polynomial ℚ :=
    Polynomial.C (-6 * c) * Polynomial.X * (2 * Polynomial.X + 1) *
      (3 * Polynomial.X + 1) * (3 * Polynomial.X + 2)
  rw [cubicEulerCF_def]
  refine isPolynomialType_ofCohenSeq (A := A) (B := B) (N := 1) (fun n ↦ ?_) ?_ (fun n hn ↦ ?_)
  · cases n with
    | zero => simp
    | succ k =>
      rw [cubicEulerB_succ]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
      · exact mul_ne_zero (by norm_num) hc_ne
      · positivity
      · positivity
      · positivity
      · positivity
  · rw [eventually_atTop]
    have hA_ne : A ≠ 0 := by
      intro h0
      have hc2 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h0
      have hA2 : A.coeff 2 = 4 * c + 27 := by
        simp only [A, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      rw [hA2, Polynomial.coeff_zero] at hc2
      exact h4c27 hc2
    let N₀ : ℕ := A.roots.toFinset.sup Nat.ceil + 2
    refine ⟨N₀, fun n hn h0 ↦ ?_⟩
    cases n with
    | zero => omega
    | succ k =>
      have hroot : A.IsRoot (((k + 2 : ℕ) : ℚ)) := by
        rw [Polynomial.IsRoot]
        rw [cubicEulerA_add_two] at h0
        simpa [A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using h0
      have hmem : ((k + 2 : ℕ) : ℚ) ∈ A.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hA_ne).mpr hroot)
      have hle : Nat.ceil (((k + 2 : ℕ) : ℚ)) ≤ A.roots.toFinset.sup Nat.ceil :=
        Finset.le_sup (f := Nat.ceil) hmem
      rw [Nat.ceil_natCast] at hle
      dsimp [N₀] at hn
      omega
  · cases n with
    | zero => omega
    | succ k =>
      rw [cubicEulerA_add_two, cubicEulerB_succ]
      dsimp [A, B]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      exact ⟨trivial, trivial⟩

/-- Convergence of `cubicEulerCF c` to $S(c)$ for $|c| > 27/4$. -/
theorem tendsto_cubicEulerCF_convs {c : ℚ} (hc : 27 / 4 < |c|) :
    Tendsto (fun n : ℕ ↦ ((cubicEulerCF c).convs n : ℝ)) atTop
      (𝓝 (cubicHypergeomSeries (c : ℝ))) := by
  have hc_ne : c ≠ 0 := abs_pos.mp (by linarith)
  have hc_real : 27 / 4 < |(c : ℝ)| := by
    have hlt : ((27 / 4 : ℚ) : ℝ) < ((|c| : ℚ) : ℝ) := Rat.cast_lt.mpr hc
    simpa using hlt
  have hsum := summable_cubicHypergeomSeries hc_real
  have hconv : ∀ n : ℕ, ((cubicEulerCF c).convs n : ℝ) =
      ∑ i ∈ Finset.range (n + 1), cubicHypergeomTerm (c : ℝ) i := by
    intro n
    rw [cubicEulerCF_convs_eq_partialSum hc_ne n]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cubicHypergeomTerm_eq_raneyTerm, raneyTerm_def]
  simp_rw [hconv]
  exact (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- For any $c \in \mathbb{Q}$ with $|c| > 27/4$, $S(c) \in \mathcal{C}$. -/
theorem cubicHypergeomSeries_isOfContinuedFractionType {c : ℚ} (hc : 27 / 4 < |c|) :
    IsOfContinuedFractionType (cubicHypergeomSeries (c : ℝ)) := by
  have hc_real : 27 / 4 < |(c : ℝ)| := by
    have hlt : ((27 / 4 : ℚ) : ℝ) < ((|c| : ℚ) : ℝ) := Rat.cast_lt.mpr hc
    simpa using hlt
  have hS_ne : cubicHypergeomSeries (c : ℝ) ≠ 0 := by
    intro h0
    have hroot := cubicHypergeomSeries_is_root hc_real
    rw [h0] at hroot
    have hc_abs_pos : (0 : ℝ) < |(c : ℝ)| := by linarith
    have hc_ne : (c : ℝ) ≠ 0 := abs_pos.mp hc_abs_pos
    apply hc_ne
    linarith
  have htend := tendsto_cubicEulerCF_convs hc
  exact (isOfContinuedFractionType_iff _).mpr
    ⟨cubicEulerCF c, cubicEulerCF_isPolynomialType hc,
      eventually_dens_ne_zero_of_tendsto_ne_zero hS_ne htend, htend⟩

/-- For any $a, b \in \mathbb{Q}$ with $|4a^3 / (27b^2)| > 1$, the hypergeometric root
$\alpha = (-b/a) \sum_{n \ge 0} \frac{1}{2n+1}\binom{3n}{n}(-b^2/a^3)^n$ of $x^3 + ax + b = 0$
satisfies $\alpha \in \mathcal{C}$. -/
theorem depressedCubic_hypergeom_root_isOfContinuedFractionType {a b : ℚ}
    (hr : 1 < |4 * a ^ 3 / (27 * b ^ 2)|) :
    IsOfContinuedFractionType
      ((-(b : ℝ) / (a : ℝ)) * ∑' n : ℕ,
        ((Nat.choose (3 * n) n : ℝ) / (2 * n + 1)) * (-(b : ℝ) ^ 2 / (a : ℝ) ^ 3) ^ n) := by
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at hr
    norm_num at hr
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0] at hr
    norm_num at hr
  let c : ℚ := -a ^ 3 / b ^ 2
  have hc_abs : 27 / 4 < |c| := by
    dsimp [c]
    rw [abs_div] at hr ⊢
    rw [abs_neg]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 4),
      abs_of_pos (by norm_num : (0 : ℚ) < 27)] at hr
    have hb2_pos : 0 < |b ^ 2| := abs_pos.mpr (pow_ne_zero 2 hb_ne)
    rw [one_lt_div (by positivity)] at hr
    rw [lt_div_iff₀ hb2_pos]
    linarith
  have hS_cf : IsOfContinuedFractionType (cubicHypergeomSeries (c : ℝ)) :=
    cubicHypergeomSeries_isOfContinuedFractionType hc_abs
  let Mmat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -b / a
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
  have hunit : IsUnit Mmat.det := by
    rw [Matrix.det_fin_two]
    have hdet_ne : Mmat 0 0 * Mmat 1 1 - Mmat 0 1 * Mmat 1 0 ≠ 0 := by
      dsimp [Mmat]
      simpa using div_ne_zero (neg_ne_zero.mpr hb_ne) ha_ne
    exact IsUnit.mk0 _ hdet_ne
  let M : Matrix.GeneralLinearGroup (Fin 2) ℚ := Matrix.GeneralLinearGroup.mk'' Mmat hunit
  have hden : (M.val 1 0 : ℝ) * cubicHypergeomSeries (c : ℝ) + (M.val 1 1 : ℝ) ≠ 0 := by
    simp [M, Mmat]
  have hmob := mobius_mem_continuedFractionType M hS_cf hden
  have hc_inv : (c : ℝ)⁻¹ = -(b : ℝ) ^ 2 / (a : ℝ) ^ 3 := by
    dsimp [c]
    push_cast
    have ha_real : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha_ne
    have hb_real : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb_ne
    field_simp
  have hval :
      (((M.val 0 0 : ℚ) * cubicHypergeomSeries (c : ℝ) + (M.val 0 1 : ℚ)) /
        ((M.val 1 0 : ℚ) * cubicHypergeomSeries (c : ℝ) + (M.val 1 1 : ℚ))) =
      (-(b : ℝ) / (a : ℝ)) * ∑' n : ℕ,
        ((Nat.choose (3 * n) n : ℝ) / (2 * n + 1)) * (-(b : ℝ) ^ 2 / (a : ℝ) ^ 3) ^ n := by
    have hM00 : (M.val 0 0 : ℚ) = -b / a := rfl
    have hM01 : (M.val 0 1 : ℚ) = 0 := rfl
    have hM10 : (M.val 1 0 : ℚ) = 0 := rfl
    have hM11 : (M.val 1 1 : ℚ) = 1 := rfl
    rw [hM00, hM01, hM10, hM11]
    push_cast
    rw [cubicHypergeomSeries_def]
    simp_rw [cubicHypergeomTerm_def, hc_inv]
    ring
  rwa [hval] at hmob

end Papers.arxiv_2502_19575
