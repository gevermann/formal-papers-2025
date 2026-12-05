module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, Luca Sabatini,
   "Probabilistic construction of some extremal p-groups", arXiv:2502.05821,
   https://arxiv.org/abs/2502.05821, DOI: https://doi.org/10.1016/j.jalgebra.2025.06.013.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05821.PoissonBounds

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Appendix A.1 Bonferroni Bounds for Extremal Ab-Maximal $p$-Groups

This module formalizes the explicit $K = 3$ ($p \ge 13$, $n \ge 12$) and $K = 9$ ($p \ge 2$,
$n \ge 160$) Bonferroni upper bounds and their crude majorants from Appendix A.1 of Eberhard and
Sabatini's *"Probabilistic construction of some extremal $p$-groups"*.

## Main declarations

- **Large-prime ($p \ge 13$, $n \ge 12$, $K = 3$) Bonferroni bounds**:
  - `bonferroni_bound_large_prime_le_crude`: majorization of the exact $K = 3$ bound
    (`\label{eq:exact-bound-1}`) by the crude bound (`\label{eq:crude-bound-1}`).
  - `crude_bonferroni_bound_large_prime_lt_one`: strict `< 1` inequality for
    `\label{eq:crude-bound-1}` whenever $(p \ge 13 \wedge n \ge 13) \vee
    (p \ge 16 \wedge n \ge 12)$.
  - `bonferroni_bound_large_prime_lt_one`: strict `< 1` inequality for `\label{eq:exact-bound-1}`
    for all $p \ge 13$ and $n \ge 12$.
- **Large-dimension ($p \ge 2$, $n \ge 160$, $K = 9$) Bonferroni bounds**:
  - `bonferroni_bound_large_dim_le_crude`: majorization of the exact $K = 9$ bound
    (`\label{eq:exact-bound-2}`) by the crude bound (`\label{eq:crude-bound-2}`).
  - `crude_bonferroni_bound_large_dim_lt_one`: strict `< 1` inequality for
    `\label{eq:crude-bound-2}` for all $n \ge 180$.
  - `bonferroni_bound_large_dim_lt_one`: strict `< 1` inequality for `\label{eq:exact-bound-2}`
    for all $p \ge 2$ and $n \ge 160$.

## Source correspondence

- `main.tex` (`arXiv:2502.05821`):
  - Appendix A.1 (`\label{appendix-1}`, `\label{eq:exact-bound-1}`, `\label{eq:crude-bound-1}`,
    `\label{eq:exact-bound-2}`, `\label{eq:crude-bound-2}`, ll. 817–899):
    `bonferroni_bound_large_prime_le_crude`, `crude_bonferroni_bound_large_prime_lt_one`,
    `bonferroni_bound_large_prime_lt_one`, `bonferroni_bound_large_dim_le_crude`,
    `crude_bonferroni_bound_large_dim_lt_one`, `bonferroni_bound_large_dim_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

section BonferroniBounds

private noncomputable def polyF3 (x : ℝ) : ℝ := x - x ^ 2 / 2 + x ^ 3 / 6

private lemma polyF3_strictMono : StrictMono polyF3 := by
  intro x y hxy
  have hpos : 0 < (1 / 2 : ℝ) * (1 - (x + y) / 2) ^ 2 + (x - y) ^ 2 / 24 + 1 / 2 := by
    positivity
  have hid : polyF3 y - polyF3 x =
      (y - x) * ((1 / 2 : ℝ) * (1 - (x + y) / 2) ^ 2 + (x - y) ^ 2 / 24 + 1 / 2) := by
    simp only [polyF3]; ring
  linarith [mul_pos (sub_pos.mpr hxy) hpos]

private lemma bonferroni_first_three_le {p n : ℕ} (hp : 2 ≤ p) (hn : 3 ≤ n) :
    (∑ k ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) ≤
      polyF3 (poissonLambda p) + 2 * ((p : ℝ) ^ (3 * (n - 3)))⁻¹ := by
  have hsum_expand :
      (∑ k ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) =
      ((qBinom p n 3 : ℕ) : ℝ) * ((p : ℝ) ^ (3 * (n - 3)))⁻¹ -
        (1 / 2 : ℝ) * (((Nat.descFactorial (qBinom p n 3) 2 : ℕ) : ℝ) *
          ((p : ℝ) ^ (2 * (3 * (n - 3))))⁻¹) +
        (1 / 6 : ℝ) * (((Nat.descFactorial (qBinom p n 3) 3 : ℕ) : ℝ) *
          ((p : ℝ) ^ (3 * (3 * (n - 3))))⁻¹) := by
    rw [show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [Nat.factorial]
    ring_nf
  have hcast : ((qBinom p n 3 : ℕ) : ℝ) = qBinom (p : ℝ) n 3 := qBinom_natCast p n 3
  have h2_cast : ((Nat.descFactorial (qBinom p n 3) 2 : ℕ) : ℝ) =
      qBinom (p : ℝ) n 3 * (qBinom (p : ℝ) n 3 - 1) := by
    rw [← hcast]
    cases qBinom p n 3 with
    | zero => simp
    | succ m => rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring
  have h3_le : ((Nat.descFactorial (qBinom p n 3) 3 : ℕ) : ℝ) ≤ qBinom (p : ℝ) n 3 ^ 3 := by
    rw [← hcast]; exact_mod_cast Nat.descFactorial_le_pow (qBinom p n 3) 3
  let N : ℝ := (p : ℝ) ^ (3 * (n - 3))
  have hN_pos : 0 < N := by positivity
  have hm_le : qBinom (p : ℝ) n 3 ≤ 4 * N := qBinom_le_four_mul_pow hp n 3
  have hpow2 : (p : ℝ) ^ (2 * (3 * (n - 3))) = N ^ 2 := by dsimp only [N]; rw [mul_comm, pow_mul]
  have hpow3 : (p : ℝ) ^ (3 * (3 * (n - 3))) = N ^ 3 := by dsimp only [N]; rw [mul_comm, pow_mul]
  have hterm2 : -(1 / 2 : ℝ) * (qBinom (p : ℝ) n 3 * (qBinom (p : ℝ) n 3 - 1) * (N ^ 2)⁻¹) ≤
      -(1 / 2 : ℝ) * poissonLambdaSeq p n ^ 2 + 2 * N⁻¹ := by
    have hsplit : -(1 / 2 : ℝ) * (qBinom (p : ℝ) n 3 * (qBinom (p : ℝ) n 3 - 1) * (N ^ 2)⁻¹) =
        -(1 / 2 : ℝ) * poissonLambdaSeq p n ^ 2 +
          (1 / 2 : ℝ) * (qBinom (p : ℝ) n 3 * (N ^ 2)⁻¹) := by
      rw [poissonLambdaSeq_def]
      change -(1 / 2 : ℝ) * (qBinom (p : ℝ) n 3 * (qBinom (p : ℝ) n 3 - 1) * (N ^ 2)⁻¹) =
        -(1 / 2 : ℝ) * (qBinom (p : ℝ) n 3 * N⁻¹) ^ 2 +
          (1 / 2 : ℝ) * (qBinom (p : ℝ) n 3 * (N ^ 2)⁻¹)
      field_simp [hN_pos.ne']; ring
    have h2N : (1 / 2 : ℝ) * (qBinom (p : ℝ) n 3 * (N ^ 2)⁻¹) ≤ 2 * N⁻¹ := by
      calc (1 / 2 : ℝ) * (qBinom (p : ℝ) n 3 * (N ^ 2)⁻¹)
          ≤ (1 / 2 : ℝ) * ((4 * N) * (N ^ 2)⁻¹) := by gcongr
        _ = 2 * N⁻¹ := by field_simp [hN_pos.ne']; ring
    linarith
  have hterm3 : (1 / 6 : ℝ) * (((Nat.descFactorial (qBinom p n 3) 3 : ℕ) : ℝ) * (N ^ 3)⁻¹) ≤
      (1 / 6 : ℝ) * poissonLambdaSeq p n ^ 3 := by
    calc (1 / 6 : ℝ) * (((Nat.descFactorial (qBinom p n 3) 3 : ℕ) : ℝ) * (N ^ 3)⁻¹)
        ≤ (1 / 6 : ℝ) * (qBinom (p : ℝ) n 3 ^ 3 * (N ^ 3)⁻¹) := by gcongr
      _ = (1 / 6 : ℝ) * poissonLambdaSeq p n ^ 3 := by rw [poissonLambdaSeq_def, mul_pow, inv_pow]
  have hseq_poly : polyF3 (poissonLambdaSeq p n) ≤ polyF3 (poissonLambda p) :=
    polyF3_strictMono.monotone (poissonLambdaSeq_le_poissonLambda hp hn)
  rw [hsum_expand, hcast, h2_cast, hpow2, hpow3]
  have hterm1 : qBinom (p : ℝ) n 3 * N⁻¹ = poissonLambdaSeq p n := rfl
  rw [hterm1]
  have hpoly_eq : poissonLambdaSeq p n - (1 / 2 : ℝ) * poissonLambdaSeq p n ^ 2 +
      (1 / 6 : ℝ) * poissonLambdaSeq p n ^ 3 = polyF3 (poissonLambdaSeq p n) := by
    simp only [polyF3]; ring
  linarith

private lemma bonferroni_mid_sum_exact_bound {p n : ℕ} (hp : 2 ≤ p) (hn : 12 ≤ n) :
    (1 / 6 : ℝ) * (∑ d ∈ Finset.Icc 3 8,
        qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ 3 * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹) ≤
      (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 *
        ((p : ℝ) ^ (12 - (n : ℤ)) + 2 * (p : ℝ) ^ (11 - (n : ℤ)) +
          2 * (p : ℝ) ^ (8 - (n : ℤ)) + (p : ℝ) ^ (3 - (n : ℤ))) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  let c : ℝ := (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (one_sub_inv_sub_inv_sq_pos hp)
  have hterm : ∀ d ∈ Finset.Icc 3 8,
      qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ 3 * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ ≤
        c ^ 4 * (p : ℝ) ^ (-(d : ℤ) ^ 2 + 12 * (d : ℤ) - 24 - (n : ℤ)) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have h1 := qBinom_le_neumannPraeger hp n d
    have h2 : qBinom (p : ℝ) d 3 ^ 3 ≤ c ^ 3 * (p : ℝ) ^ (9 * (d - 3)) := by
      have hpow := pow_le_pow_left₀ (qBinom_nonneg (Nat.cast_nonneg p) d 3)
        (qBinom_le_neumannPraeger hp d 3) 3
      calc qBinom (p : ℝ) d 3 ^ 3 ≤ (c * (p : ℝ) ^ (3 * (d - 3))) ^ 3 := hpow
        _ = c ^ 3 * (p : ℝ) ^ (9 * (d - 3)) := by rw [mul_pow, ← pow_mul]; ring_nf
    have h0b := pow_nonneg (qBinom_nonneg (Nat.cast_nonneg p) d 3) 3
    have hmul := mul_le_mul h1 h2 h0b (by positivity)
    have hexp : (p : ℝ) ^ (d * (n - d)) * (p : ℝ) ^ (9 * (d - 3)) *
        ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ =
        (p : ℝ) ^ (-(d : ℤ) ^ 2 + 12 * (d : ℤ) - 24 - (n : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hp0,
        ← zpow_add₀ hp0]
      congr 1; zify [show d ≤ n by omega, hd.1, show 3 ≤ n by omega]; ring
    calc qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ 3 * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹
        ≤ (c * (p : ℝ) ^ (d * (n - d))) * (c ^ 3 * (p : ℝ) ^ (9 * (d - 3))) *
            ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = c ^ 4 * (p : ℝ) ^ (-(d : ℤ) ^ 2 + 12 * (d : ℤ) - 24 - (n : ℤ)) := by
          rw [← hexp]; ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hsum_eval :
      (∑ d ∈ Finset.Icc (3 : ℕ) 8, (p : ℝ) ^ (-(d : ℤ) ^ 2 + 12 * (d : ℤ) - 24 - (n : ℤ))) =
      (p : ℝ) ^ (12 - (n : ℤ)) + 2 * (p : ℝ) ^ (11 - (n : ℤ)) +
        2 * (p : ℝ) ^ (8 - (n : ℤ)) + (p : ℝ) ^ (3 - (n : ℤ)) := by
    rw [show (Finset.Icc 3 8 : Finset ℕ) = {3, 4, 5, 6, 7, 8} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
    ring
  rw [hsum_eval] at hsum
  linarith

/-- Crude upper bound (`\label{eq:crude-bound-1}`) for the large-prime Bonferroni sum
($p \ge 13$, $n \ge 12$). -/
theorem bonferroni_bound_large_prime_le_crude {p n : ℕ} (hp : 13 ≤ p) (hn : 12 ≤ n) :
    (∑ k ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) +
      (1 / 6 : ℝ) * (∑ d ∈ Finset.Icc 3 8,
        qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ 3 * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹) +
      16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ ≤
    (poissonLambda p - poissonLambda p ^ 2 / 2 + poissonLambda p ^ 3 / 6) +
      2 * ((p : ℝ) ^ (3 * (n - 3)))⁻¹ +
      (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 *
        ((p : ℝ) ^ (12 - (n : ℤ)) + 5 * (p : ℝ) ^ (11 - (n : ℤ))) +
      16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ := by
  have hp2 : 2 ≤ p := by omega
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hfirst := bonferroni_first_three_le (n := n) hp2 (by omega)
  have hmid := bonferroni_mid_sum_exact_bound hp2 hn
  have hp_le8 : (p : ℝ) ^ (8 - (n : ℤ)) ≤ (p : ℝ) ^ (11 - (n : ℤ)) :=
    zpow_le_zpow_right₀ hp1 (by omega)
  have hp_le3 : (p : ℝ) ^ (3 - (n : ℤ)) ≤ (p : ℝ) ^ (11 - (n : ℤ)) :=
    zpow_le_zpow_right₀ hp1 (by omega)
  have hc_nonneg : 0 ≤ (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 := by
    have := inv_pos.mpr (one_sub_inv_sub_inv_sq_pos hp2); positivity
  have hmid2 := mul_le_mul_of_nonneg_left (by linarith :
    (p : ℝ) ^ (12 - (n : ℤ)) + 2 * (p : ℝ) ^ (11 - (n : ℤ)) +
      2 * (p : ℝ) ^ (8 - (n : ℤ)) + (p : ℝ) ^ (3 - (n : ℤ)) ≤
    (p : ℝ) ^ (12 - (n : ℤ)) + 5 * (p : ℝ) ^ (11 - (n : ℤ))) hc_nonneg
  have hF3 : polyF3 (poissonLambda p) =
      poissonLambda p - poissonLambda p ^ 2 / 2 + poissonLambda p ^ 3 / 6 := rfl
  linarith

private lemma tail_high_dim_antitone {p n : ℕ} (hp : 13 ≤ p) (m : ℕ) (hm1 : 1 ≤ m)
    (hmn : m ≤ n - 4) :
    ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ ≤ (m : ℝ) * ((p : ℝ) ^ m)⁻¹ := by
  have hp13 : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hle_p : ∀ k : ℕ, 1 ≤ k → ((k + 1 : ℕ) : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ ≤
      (k : ℝ) * ((p : ℝ) ^ k)⁻¹ := fun k hk ↦ by
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hmul_le : ((k + 1 : ℕ) : ℝ) ≤ (p : ℝ) * (k : ℝ) := by push_cast; nlinarith
    have hpow_ne : (p : ℝ) ^ k ≠ 0 := by positivity
    calc ((k + 1 : ℕ) : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹
        ≤ ((p : ℝ) * (k : ℝ)) * ((p : ℝ) ^ (k + 1))⁻¹ := by gcongr
      _ = (k : ℝ) * ((p : ℝ) ^ k)⁻¹ := by rw [pow_succ']; field_simp [hp_pos.ne', hpow_ne]
  have hind : ∀ t : ℕ, m ≤ t → (t : ℝ) * ((p : ℝ) ^ t)⁻¹ ≤ (m : ℝ) * ((p : ℝ) ^ m)⁻¹ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => exact (hle_p t (by omega)).trans ih
  exact hind (n - 4) hmn

private lemma neumannPraeger_coeff_pow4_anti {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    (1 - (q : ℝ)⁻¹ - ((q : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 ≤
      (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hpq_r : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  have h1 : (q : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ := inv_anti₀ hp_pos hpq_r
  have h2 : ((q : ℝ) ^ 2)⁻¹ ≤ ((p : ℝ) ^ 2)⁻¹ := inv_anti₀ hp2_pos (by gcongr)
  have hanti := inv_anti₀ (one_sub_inv_sub_inv_sq_pos hp) (by linarith :
    1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹ ≤ 1 - (q : ℝ)⁻¹ - ((q : ℝ) ^ 2)⁻¹)
  have hq0 : 0 ≤ (1 - (q : ℝ)⁻¹ - ((q : ℝ) ^ 2)⁻¹)⁻¹ :=
    (inv_pos.mpr (one_sub_inv_sub_inv_sq_pos (hp.trans hpq))).le
  exact pow_le_pow_left₀ hq0 hanti 4

private lemma crude1_majorant {p p₀ n n₀ : ℕ} (hp₀ : 13 ≤ p₀) (hp : p₀ ≤ p) (hn₀ : 12 ≤ n₀)
    (hn : n₀ ≤ n) :
    (poissonLambda p - poissonLambda p ^ 2 / 2 + poissonLambda p ^ 3 / 6) +
      2 * ((p : ℝ) ^ (3 * (n - 3)))⁻¹ +
      (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 *
        ((p : ℝ) ^ (12 - (n : ℤ)) + 5 * (p : ℝ) ^ (11 - (n : ℤ))) +
      16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ ≤
    polyF3 (poissonLambda p₀) + 2 * ((p₀ : ℝ) ^ (3 * (n₀ - 3)))⁻¹ +
      (1 - (p₀ : ℝ)⁻¹ - ((p₀ : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 *
        ((p₀ : ℝ) ^ (12 - (n₀ : ℤ)) + 5 * (p₀ : ℝ) ^ (11 - (n₀ : ℤ))) +
      16 * (((n₀ - 4 : ℕ) : ℝ) * ((p₀ : ℝ) ^ (n₀ - 4))⁻¹) := by
  have hp₀_r : (1 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ p₀)
  have hp_r : (p₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp2 : 2 ≤ p := by omega
  have hF3 : poissonLambda p - poissonLambda p ^ 2 / 2 + poissonLambda p ^ 3 / 6 ≤
      polyF3 (poissonLambda p₀) :=
    polyF3_strictMono.monotone (poissonLambda_antitone (by omega) hp)
  have hpow := nat_pow_inv_le_of_le hp₀_r hp_r (by omega : 3 * (n₀ - 3) ≤ 3 * (n - 3))
  have hc4 : (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 ≤
      (1 - (p₀ : ℝ)⁻¹ - ((p₀ : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 :=
    div_le_div_of_nonneg_right (neumannPraeger_coeff_pow4_anti (by omega) hp) (by norm_num)
  have h12 := zpow_le_zpow_anti hp₀_r hp_r (by omega : 12 - (n : ℤ) ≤ 12 - (n₀ : ℤ)) (by omega)
  have h11 := zpow_le_zpow_anti hp₀_r hp_r (by omega : 11 - (n : ℤ) ≤ 11 - (n₀ : ℤ)) (by omega)
  have hsum_le : (p : ℝ) ^ (12 - (n : ℤ)) + 5 * (p : ℝ) ^ (11 - (n : ℤ)) ≤
      (p₀ : ℝ) ^ (12 - (n₀ : ℤ)) + 5 * (p₀ : ℝ) ^ (11 - (n₀ : ℤ)) := by linarith
  have hc0 : 0 ≤ (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 := by
    have := inv_pos.mpr (one_sub_inv_sub_inv_sq_pos hp2); positivity
  have hmid := mul_le_mul hc4 hsum_le (by positivity) (by positivity)
  have htail : ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ ≤
      ((n₀ - 4 : ℕ) : ℝ) * ((p₀ : ℝ) ^ (n₀ - 4))⁻¹ :=
    (tail_high_dim_antitone (by omega : 13 ≤ p) (n₀ - 4) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (nat_pow_inv_le_of_le hp₀_r hp_r (le_refl (n₀ - 4)))
        (by positivity))
  linarith

/-- The crude large-prime Bonferroni majorant is strictly less than $1$ whenever either
$p \ge 13$ and $n \ge 13$, or $p \ge 16$ and $n \ge 12$. -/
theorem crude_bonferroni_bound_large_prime_lt_one {p n : ℕ}
    (hpn : (13 ≤ p ∧ 13 ≤ n) ∨ (16 ≤ p ∧ 12 ≤ n)) :
    (poissonLambda p - poissonLambda p ^ 2 / 2 + poissonLambda p ^ 3 / 6) +
      2 * ((p : ℝ) ^ (3 * (n - 3)))⁻¹ +
      (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 *
        ((p : ℝ) ^ (12 - (n : ℤ)) + 5 * (p : ℝ) ^ (11 - (n : ℤ))) +
      16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ < 1 := by
  rcases hpn with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · have hmaj := crude1_majorant (by decide : 13 ≤ 13) hp (by decide : 12 ≤ 13) hn
    have hval : polyF3 (poissonLambda 13) + 2 * ((13 : ℝ) ^ (3 * (13 - 3)))⁻¹ +
        (1 - (13 : ℝ)⁻¹ - ((13 : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 *
          ((13 : ℝ) ^ (12 - (13 : ℤ)) + 5 * (13 : ℝ) ^ (11 - (13 : ℤ))) +
        16 * (((13 - 4 : ℕ) : ℝ) * ((13 : ℝ) ^ (13 - 4))⁻¹) < 1 := by
      rw [polyF3, poissonLambda_def]; norm_num
    linarith
  · have hmaj := crude1_majorant (by decide : 13 ≤ 16) hp (by decide : 12 ≤ 12) hn
    have hval : polyF3 (poissonLambda 16) + 2 * ((16 : ℝ) ^ (3 * (12 - 3)))⁻¹ +
        (1 - (16 : ℝ)⁻¹ - ((16 : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 *
          ((16 : ℝ) ^ (12 - (12 : ℤ)) + 5 * (16 : ℝ) ^ (11 - (12 : ℤ))) +
        16 * (((12 - 4 : ℕ) : ℝ) * ((16 : ℝ) ^ (12 - 4))⁻¹) < 1 := by
      rw [polyF3, poissonLambda_def]; norm_num
    linarith

/-- For all $p \ge 13$ and $n \ge 12$, the large-prime $K = 3$ Bonferroni upper bound
(`\label{eq:exact-bound-1}`) is strictly less than $1$. -/
theorem bonferroni_bound_large_prime_lt_one {p n : ℕ} (hp : 13 ≤ p) (hn : 12 ≤ n) :
    (∑ k ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) +
      (1 / 6 : ℝ) * (∑ d ∈ Finset.Icc 3 8,
        qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ 3 * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹) +
      16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ < 1 := by
  have hp2 : 2 ≤ p := by omega
  have hp13_r : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hfirst := bonferroni_first_three_le (n := n) hp2 (by omega)
  have hmid := bonferroni_mid_sum_exact_bound hp2 hn
  have hF3 : polyF3 (poissonLambda p) ≤ polyF3 (poissonLambda 13) :=
    polyF3_strictMono.monotone (poissonLambda_antitone (by decide) hp)
  have hpow := nat_pow_inv_le_of_le (by norm_num) hp13_r (by omega : 27 ≤ 3 * (n - 3))
  have hc4 : (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 ≤
      (1 - (13 : ℝ)⁻¹ - ((13 : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 :=
    div_le_div_of_nonneg_right (neumannPraeger_coeff_pow4_anti (by decide : 2 ≤ 13) hp)
      (by norm_num)
  have h12 := zpow_le_zpow_anti (by norm_num) hp13_r (by omega : 12 - (n : ℤ) ≤ 0) (by omega)
  have h11 := zpow_le_zpow_anti (by norm_num) hp13_r (by omega : 11 - (n : ℤ) ≤ -1) (by omega)
  have h8 := zpow_le_zpow_anti (by norm_num) hp13_r (by omega : 8 - (n : ℤ) ≤ -4) (by omega)
  have h3 := zpow_le_zpow_anti (by norm_num) hp13_r (by omega : 3 - (n : ℤ) ≤ -9) (by omega)
  have hmid_le : (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 *
      ((p : ℝ) ^ (12 - (n : ℤ)) + 2 * (p : ℝ) ^ (11 - (n : ℤ)) +
        2 * (p : ℝ) ^ (8 - (n : ℤ)) + (p : ℝ) ^ (3 - (n : ℤ))) ≤
      (1 - (13 : ℝ)⁻¹ - ((13 : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 *
        (1 + 2 * (13 : ℝ) ^ (-1 : ℤ) + 2 * (13 : ℝ) ^ (-4 : ℤ) + (13 : ℝ) ^ (-9 : ℤ)) :=
    mul_le_mul hc4 (by linarith [show (13 : ℝ) ^ (0 : ℤ) = 1 from zpow_zero _])
      (by positivity) (by positivity)
  have htail : ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ ≤ 8 * ((13 : ℝ) ^ 8)⁻¹ :=
    (tail_high_dim_antitone hp 8 (by decide) (by omega)).trans
      (mul_le_mul_of_nonneg_left (nat_pow_inv_le_of_le (by norm_num) hp13_r (le_refl 8))
        (by norm_num))
  have hval : polyF3 (poissonLambda 13) + 2 * ((13 : ℝ) ^ 27)⁻¹ +
      (1 - (13 : ℝ)⁻¹ - ((13 : ℝ) ^ 2)⁻¹)⁻¹ ^ 4 / 6 *
        (1 + 2 * (13 : ℝ) ^ (-1 : ℤ) + 2 * (13 : ℝ) ^ (-4 : ℤ) + (13 : ℝ) ^ (-9 : ℤ)) +
      16 * (8 * ((13 : ℝ) ^ 8)⁻¹) < 1 := by
    rw [polyF3, poissonLambda_def]; norm_num
  linarith

private noncomputable def polyF9 (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * x ^ k

private noncomputable def polyS8 (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 9, (-t) ^ k / (k.factorial : ℝ)

private lemma hasDerivAt_polyF9 (t : ℝ) : HasDerivAt polyF9 (polyS8 t) t := by
  have hterm : ∀ k ∈ Finset.Icc 1 9,
      HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * x ^ k)
        ((-1 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) * t ^ (k - 1)) t := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    convert (hasDerivAt_pow k t).const_mul ((-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ)) using 1
    have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      nth_rw 1 [show k = (k - 1) + 1 by omega]
      rw [Nat.factorial_succ, Nat.cast_mul, show k - 1 + 1 = k by omega]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]; field_simp [hk_ne, hfac_ne]
  have hsum_eq : (∑ k ∈ Finset.Icc 1 9,
      (-1 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) * t ^ (k - 1)) = polyS8 t := by
    rw [show (Finset.Icc 1 9 : Finset ℕ) = Finset.Ico 1 10 by decide,
      Finset.sum_Ico_eq_sum_range, polyS8]
    simp only [Nat.reduceSub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 1 + j - 1 = j by omega, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [← hsum_eq]
  exact HasDerivAt.fun_sum hterm

private lemma polyS8_pos (t : ℝ) : 0 < polyS8 t := by
  have hid : 40320 * polyS8 t =
      (t ^ 4 - 4 * t ^ 3 + 20 * t ^ 2 - 88 * t + 160) ^ 2 +
        (16 * t ^ 2 - 60 * t + 32) ^ 2 +
        1376 * (t - 3) ^ 2 + 16 * (t - 2) ^ 2 + 1248 := by
    simp only [polyS8, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  have hpos : 0 < 40320 * polyS8 t := by rw [hid]; positivity
  linarith

private lemma polyF9_strictMono : StrictMono polyF9 :=
  strictMono_of_hasDerivAt_pos hasDerivAt_polyF9 polyS8_pos

private lemma bonferroni_first_nine_le {p n : ℕ} (hp : 2 ≤ p) (hn : 3 ≤ n) :
    (∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) ≤
      polyF9 (poissonLambdaSeq p n) +
        (∑ k ∈ ({2, 4, 6, 8} : Finset ℕ),
          (k.choose 2 : ℝ) * poissonLambda 2 ^ k / (k.factorial : ℝ)) *
          (p : ℝ) ^ (9 - 3 * (n : ℤ)) := by
  have hseq_ge_one : 1 ≤ poissonLambdaSeq p n := by
    rw [poissonLambdaSeq_def]
    have hlow := natCast_pow_mul_sub_le_qBinom hp hn
    rw [qBinom_natCast] at hlow
    have hN_pos : 0 < (p : ℝ) ^ (3 * (n - 3)) := by positivity
    calc (1 : ℝ) = (p : ℝ) ^ (3 * (n - 3)) * ((p : ℝ) ^ (3 * (n - 3)))⁻¹ :=
          (mul_inv_cancel₀ hN_pos.ne').symm
      _ ≤ qBinom (p : ℝ) n 3 * ((p : ℝ) ^ (3 * (n - 3)))⁻¹ := by gcongr
  have hseq_le : poissonLambdaSeq p n ≤ poissonLambda 2 :=
    (poissonLambdaSeq_le_poissonLambda hp hn).trans (poissonLambda_antitone (by decide) hp)
  have hpow_z : ((p : ℝ) ^ (3 * (n - 3)))⁻¹ = (p : ℝ) ^ (9 - 3 * (n : ℤ)) := by
    rw [← zpow_natCast, ← zpow_neg]; congr 1; zify [hn]; ring
  have hodd : ∀ k ∈ ({1, 3, 5, 7, 9} : Finset ℕ),
      (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ ≤
      (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * poissonLambdaSeq p n ^ k := fun k hk ↦ by
    have hk_odd : (-1 : ℝ) ^ (k - 1) = 1 := by fin_cases hk <;> norm_num
    rw [hk_odd, one_div, mul_assoc]
    exact mul_le_mul_of_nonneg_left (descFactorial_qBinom_three_upper p n k) (by positivity)
  have heven : ∀ k ∈ ({2, 4, 6, 8} : Finset ℕ),
      (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ ≤
      (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * poissonLambdaSeq p n ^ k +
        (k.choose 2 : ℝ) * poissonLambda 2 ^ k / (k.factorial : ℝ) *
          (p : ℝ) ^ (9 - 3 * (n : ℤ)) := fun k hk ↦ by
    have hk_even : (-1 : ℝ) ^ (k - 1) = -1 := by fin_cases hk <;> norm_num
    have hk1 : 1 ≤ k := by fin_cases hk <;> decide
    have hlow := descFactorial_qBinom_three_lower (p := p) (n := n) (by omega) hk1
    have hpow_seq : poissonLambdaSeq p n ^ (k - 1) ≤ poissonLambda 2 ^ k :=
      (pow_le_pow_right₀ hseq_ge_one (by omega)).trans
        (pow_le_pow_left₀ (poissonLambdaSeq_nonneg p n) hseq_le k)
    have hcorr : (k.choose 2 : ℝ) * poissonLambdaSeq p n ^ (k - 1) *
        ((p : ℝ) ^ (3 * (n - 3)))⁻¹ * (k.factorial : ℝ)⁻¹ ≤
        (k.choose 2 : ℝ) * poissonLambda 2 ^ k / (k.factorial : ℝ) *
          (p : ℝ) ^ (9 - 3 * (n : ℤ)) := by
      rw [← hpow_z, div_eq_mul_inv]
      calc (k.choose 2 : ℝ) * poissonLambdaSeq p n ^ (k - 1) *
            ((p : ℝ) ^ (3 * (n - 3)))⁻¹ * (k.factorial : ℝ)⁻¹
          = (k.choose 2 : ℝ) * poissonLambdaSeq p n ^ (k - 1) * (k.factorial : ℝ)⁻¹ *
              ((p : ℝ) ^ (3 * (n - 3)))⁻¹ := by ring
        _ ≤ (k.choose 2 : ℝ) * poissonLambda 2 ^ k * (k.factorial : ℝ)⁻¹ *
              ((p : ℝ) ^ (3 * (n - 3)))⁻¹ := by gcongr
    have hinv_le := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)
    rw [hk_even]
    calc (-1 : ℝ) / (k.factorial : ℝ) *
          ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹
        = -((k.factorial : ℝ)⁻¹ * (((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) *
            ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹)) := by ring
      _ ≤ -((k.factorial : ℝ)⁻¹ * (poissonLambdaSeq p n ^ k -
            (k.choose 2 : ℝ) * poissonLambdaSeq p n ^ (k - 1) * ((p : ℝ) ^ (3 * (n - 3)))⁻¹)) :=
          neg_le_neg hinv_le
      _ = (-1 : ℝ) / (k.factorial : ℝ) * poissonLambdaSeq p n ^ k +
            (k.choose 2 : ℝ) * poissonLambdaSeq p n ^ (k - 1) *
              ((p : ℝ) ^ (3 * (n - 3)))⁻¹ * (k.factorial : ℝ)⁻¹ := by ring
      _ ≤ (-1 : ℝ) / (k.factorial : ℝ) * poissonLambdaSeq p n ^ k +
            (k.choose 2 : ℝ) * poissonLambda 2 ^ k / (k.factorial : ℝ) *
              (p : ℝ) ^ (9 - 3 * (n : ℤ)) := add_le_add_right hcorr _
  have hpart : (Finset.Icc 1 9 : Finset ℕ) = ({1, 3, 5, 7, 9} ∪ {2, 4, 6, 8} : Finset ℕ) := by
    decide
  have hdisj : Disjoint ({1, 3, 5, 7, 9} : Finset ℕ) ({2, 4, 6, 8} : Finset ℕ) := by decide
  rw [hpart, Finset.sum_union hdisj]
  have hsum_odd := Finset.sum_le_sum hodd
  have hsum_even := Finset.sum_le_sum heven
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_even
  have hF9_eq :
      (∑ k ∈ ({1, 3, 5, 7, 9} : Finset ℕ),
        (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * poissonLambdaSeq p n ^ k) +
      (∑ k ∈ ({2, 4, 6, 8} : Finset ℕ),
        (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * poissonLambdaSeq p n ^ k) =
      polyF9 (poissonLambdaSeq p n) := by rw [polyF9, hpart, Finset.sum_union hdisj]
  linarith

private lemma large_dim_tail_le {p n : ℕ} (hp : 2 ≤ p) (hn : 160 ≤ n) :
    16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ ≤ (2 : ℝ) ^ (-25 : ℤ) := by
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hbound : ((n - 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n - 140) := by
    simpa using nat_sub_le_pow_sub (a := 140) (b := 2) (s := 4) (t := 160) (by decide) (by decide)
      (by decide) (by norm_num) n hn
  have hpow : ((p : ℝ) ^ (n - 4))⁻¹ ≤ (2 : ℝ) ^ (4 - (n : ℤ)) := by
    rw [show (4 : ℤ) - (n : ℤ) = -((n - 4 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hp2_r _)
  have hexp : (2 : ℝ) ^ (n - 140) * (2 : ℝ) ^ (4 - (n : ℤ)) = (2 : ℝ) ^ (-136 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  calc 16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹
      ≤ 16 * (2 : ℝ) ^ (n - 140) * (2 : ℝ) ^ (4 - (n : ℤ)) := by gcongr
    _ = (2 : ℝ) ^ (4 : ℤ) * ((2 : ℝ) ^ (n - 140) * (2 : ℝ) ^ (4 - (n : ℤ))) := by norm_num; ring
    _ = (2 : ℝ) ^ (-132 : ℤ) := by rw [hexp, ← zpow_add₀ (by norm_num)]; norm_num
    _ ≤ (2 : ℝ) ^ (-25 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Crude upper bound (`\label{eq:crude-bound-2}`) for the large-dimension Bonferroni sum
($p \ge 2$, $n \ge 160$). -/
theorem bonferroni_bound_large_dim_le_crude {p n : ℕ} (hp : 2 ≤ p) (hn : 160 ≤ n) :
    (∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) +
      (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ),
        ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
          (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ))) +
      16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ ≤
    (∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * poissonLambda 2 ^ k) +
      (4 : ℝ) ^ 11 * ((2 : ℝ) ^ (9 - 3 * (n : ℤ)) + (2 : ℝ) ^ (147 - (n : ℤ))) +
      16 * ((n - 4 : ℕ) : ℝ) * (2 : ℝ) ^ (4 - (n : ℤ)) := by
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 := bonferroni_first_nine_le hp (by omega : 3 ≤ n)
  have hF9 : polyF9 (poissonLambdaSeq p n) ≤ polyF9 (poissonLambda 2) :=
    polyF9_strictMono.monotone
      ((poissonLambdaSeq_le_poissonLambda hp (by omega)).trans
        (poissonLambda_antitone (by decide) hp))
  have heven_coeff : (∑ k ∈ ({2, 4, 6, 8} : Finset ℕ),
      (k.choose 2 : ℝ) * poissonLambda 2 ^ k / (k.factorial : ℝ)) ≤ (4 : ℝ) ^ 11 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, poissonLambda_two_eq]
    norm_num [Nat.factorial, Nat.choose]
  have hp_9_3n := zpow_le_zpow_anti (by norm_num) hp2_r (le_refl (9 - 3 * (n : ℤ))) (by omega)
  have hfirst_le :
      (∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) ≤
      polyF9 (poissonLambda 2) + (4 : ℝ) ^ 11 * (2 : ℝ) ^ (9 - 3 * (n : ℤ)) := by
    have hprod := mul_le_mul heven_coeff hp_9_3n (by positivity) (by positivity); linarith
  have hmid_le :
      (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ),
        ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
          (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ))) ≤
      (4 : ℝ) ^ 11 * (2 : ℝ) ^ (147 - (n : ℤ)) := by
    have hterm : ∀ k ∈ ({3, 5, 7, 9} : Finset ℕ),
        ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
          (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ)) ≤
        ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
          (2 : ℝ) ^ (147 - (n : ℤ)) := fun k hk ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hexp : -(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ) ≤
          147 - (n : ℤ) := by fin_cases hk <;> omega
      exact zpow_le_zpow_anti (by norm_num) hp2_r hexp (by omega)
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul] at hsum
    have hcoeff : (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ),
        ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) ≤ (4 : ℝ) ^ 11 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [Nat.factorial]
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
  have htail_le : 16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ ≤
      16 * ((n - 4 : ℕ) : ℝ) * (2 : ℝ) ^ (4 - (n : ℤ)) := by
    have hpow : ((p : ℝ) ^ (n - 4))⁻¹ ≤ (2 : ℝ) ^ (4 - (n : ℤ)) := by
      rw [show (4 : ℤ) - (n : ℤ) = -((n - 4 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hp2_r _)
    gcongr
  have hpoly_sum : polyF9 (poissonLambda 2) =
      ∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * poissonLambda 2 ^ k := rfl
  linarith

/-- For all $n \ge 180$, the crude large-dimension Bonferroni majorant (`\label{eq:crude-bound-2}`)
is strictly less than $1$. -/
theorem crude_bonferroni_bound_large_dim_lt_one {n : ℕ} (hn : 180 ≤ n) :
    (∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * poissonLambda 2 ^ k) +
      (4 : ℝ) ^ 11 * ((2 : ℝ) ^ (9 - 3 * (n : ℤ)) + (2 : ℝ) ^ (147 - (n : ℤ))) +
      16 * ((n - 4 : ℕ) : ℝ) * (2 : ℝ) ^ (4 - (n : ℤ)) < 1 := by
  have h1 : (2 : ℝ) ^ (9 - 3 * (n : ℤ)) ≤ (2 : ℝ) ^ (-33 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ (147 - (n : ℤ)) ≤ (2 : ℝ) ^ (-33 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h12 : (4 : ℝ) ^ 11 * ((2 : ℝ) ^ (9 - 3 * (n : ℤ)) + (2 : ℝ) ^ (147 - (n : ℤ))) ≤
      (4 : ℝ) ^ 11 * ((2 : ℝ) ^ (-33 : ℤ) + (2 : ℝ) ^ (-33 : ℤ)) := by gcongr
  have h3 : 16 * ((n - 4 : ℕ) : ℝ) * (2 : ℝ) ^ (4 - (n : ℤ)) ≤ (2 : ℝ) ^ (-25 : ℤ) := by
    have htail := large_dim_tail_le (by decide : 2 ≤ 2) (by omega : 160 ≤ n)
    rwa [show (4 : ℤ) - (n : ℤ) = -((n - 4 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hval :
      (∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * poissonLambda 2 ^ k) +
        (4 : ℝ) ^ 11 * ((2 : ℝ) ^ (-33 : ℤ) + (2 : ℝ) ^ (-33 : ℤ)) +
        (2 : ℝ) ^ (-25 : ℤ) < 1 := by
    rw [show (Finset.Icc 1 9 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, poissonLambda_two_eq]
    norm_num [Nat.factorial]
  exact (add_le_add (add_le_add (le_refl _) h12) h3).trans_lt hval

/-- For all $p \ge 2$ and $n \ge 160$, the large-dimension $K = 9$ Bonferroni upper bound
(`\label{eq:exact-bound-2}`) is strictly less than $1$. -/
theorem bonferroni_bound_large_dim_lt_one {p n : ℕ} (hp : 2 ≤ p) (hn : 160 ≤ n) :
    (∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) +
      (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ),
        ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
          (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ))) +
      16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ < 1 := by
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 := bonferroni_first_nine_le hp (by omega : 3 ≤ n)
  have hF9 : polyF9 (poissonLambdaSeq p n) ≤ polyF9 (poissonLambda 2) :=
    polyF9_strictMono.monotone
      ((poissonLambdaSeq_le_poissonLambda hp (by omega)).trans
        (poissonLambda_antitone (by decide) hp))
  have h9_3n := zpow_le_zpow_anti (by norm_num) hp2_r (by omega : 9 - 3 * (n : ℤ) ≤ -25) (by omega)
  have hmid :
      (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ),
        ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
          (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ))) ≤
      ∑ k ∈ ({3, 5, 7, 9} : Finset ℕ),
        ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
          (2 : ℝ) ^ (if k = 9 then (-13 : ℤ) else -25) := by
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine zpow_le_zpow_anti (by norm_num) hp2_r ?_ (by split_ifs <;> omega)
    fin_cases hk <;> simp <;> omega
  have htail := large_dim_tail_le hp hn
  have heven_pos : 0 ≤ ∑ k ∈ ({2, 4, 6, 8} : Finset ℕ),
      (k.choose 2 : ℝ) * poissonLambda 2 ^ k / (k.factorial : ℝ) := by
    have h2 : 0 ≤ poissonLambda 2 := poissonLambda_nonneg (by decide)
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  have heven_mul := mul_le_mul_of_nonneg_left h9_3n heven_pos
  have hval :
      polyF9 (poissonLambda 2) +
        (∑ k ∈ ({2, 4, 6, 8} : Finset ℕ),
          (k.choose 2 : ℝ) * poissonLambda 2 ^ k / (k.factorial : ℝ)) * (2 : ℝ) ^ (-25 : ℤ) +
        (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ),
          ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
            (2 : ℝ) ^ (if k = 9 then (-13 : ℤ) else -25)) +
        (2 : ℝ) ^ (-25 : ℤ) < 1 := by
    rw [polyF9, show (Finset.Icc 1 9 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, poissonLambda_two_eq]
    norm_num [Nat.factorial, Nat.choose]
  linarith

end BonferroniBounds

end Papers.arxiv_2502_05821
