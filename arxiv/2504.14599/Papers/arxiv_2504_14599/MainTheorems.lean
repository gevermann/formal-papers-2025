module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Interpolated
   multiple $t$-values of general level with fixed weight, depth and height", arXiv:2504.14599,
   https://arxiv.org/abs/2504.14599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Papers.arxiv_2504_14599.Convergence
public import Papers.arxiv_2504_14599.Defs
public import Papers.arxiv_2504_14599.DifferentialEquation
public import Papers.arxiv_2504_14599.Indices

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Main Generating-Function Theorems (Theorems 2.3 and 2.1, Remarks (i)–(iii))

This module solves the second-order linear differential equation of Proposition 2.2
(`DifferentialEquation.lean`) by power-series coefficient extraction to establish the two main
theorems of Zhonghua Li and Zhenlu Wang (`arXiv:2504.14599`, Section 2) and all three remarks
following Theorem 2.1:

* **Coefficient recurrence** (`genFunc₀Coeff_zero`, `genFunc₀Coeff_succ`,
  `genFunc₀Coeff_eq_pochhammer`): exact initial condition for $p_a$ and two-term recurrence for
  $p_{a + qN}$, yielding the closed Pochhammer ratio.
* **Theorem 2.3** (`theorem_2_3`): the ${}_3F_2(z^N)$ representation of $\Phi_0^r(u, v, w; z)$
  on the closed unit disk `‖z‖ ≤ 1`.
* **Theorem 2.1** (`theorem_2_1`): the ${}_3F_2(1)$ representation of the generating function of
  fixed-weight-depth-height sums $X_0^r(k, n, s)$, obtained by evaluating Theorem 2.3 at $z = 1$.
* **Remarks (i)–(iii)** (`theorem_2_1_r_zero`, `theorem_2_1_r_one`, `thomae_3F2_one_at_one`,
  `theorem_2_1_level_one`): specializations to $r = 0$ (MtVs of level $N$), $r = 1$ (MtSVs of
  level $N$), and $N = a = 1$ (interpolated MZVs via Thomae's transformation PBM 7.4.4.1).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.14599`), Section 2:
Theorem 2.1 (lines 197–203), Remarks (i)–(iii) (lines 205–210), Theorem 2.3 and its power-series
proof (lines 279–306), and the proof of Theorem 2.1 at $z = 1$ (lines 310–312).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14599

open Asymptotics Complex Filter Finset MeasureTheory Topology

/-! ### 1. Power-Series Coefficient Extraction from Proposition 2.2 -/

private lemma summable_succ_pow_mul_geom_main (k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable (fun q : ℕ ↦ ((q + 1 : ℝ) ^ k) * ρ ^ q) := by
  have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_of_nonneg hρ0.le]; exact hρ1)
  refine (((summable_nat_add_iff 1).mpr h).mul_left ρ⁻¹).congr fun q ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]; field_simp [hρ0.ne']

private lemma eq_zero_of_tsum_shift_pow_eq_zero {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {c : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ q : ℕ, ‖c q‖ ≤ C * (q + 1 : ℝ) ^ 2)
    (hzero : ∀ z : ℂ, ‖z‖ < 1 → ∑' q : ℕ, c q * z ^ (q * N + a) = 0) :
    ∀ q : ℕ, c q = 0 := by
  have hN1 : 1 ≤ N := le_trans ha1 haN
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have htsum_tail : ∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 →
        c n + ∑' k : ℕ, c (n + 1 + k) * z ^ ((k + 1) * N) = 0 := by
      intro z hz hz0
      have hsum_full : Summable (fun q : ℕ ↦ c q * z ^ (q * N + a)) := by
        have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        refine Summable.of_norm_bounded
          ((summable_succ_pow_mul_geom_main 2 hzpos hz).mul_left C) fun q ↦ ?_
        rw [norm_mul, norm_pow]
        have hle : ‖z‖ ^ (q * N + a) ≤ ‖z‖ ^ q :=
          pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith)
        calc ‖c q‖ * ‖z‖ ^ (q * N + a) ≤ (C * (q + 1 : ℝ) ^ 2) * ‖z‖ ^ q := by gcongr; exact hc q
          _ = C * ((q + 1 : ℝ) ^ 2 * ‖z‖ ^ q) := by ring
      have hsplit := hsum_full.sum_add_tsum_nat_add (n + 1)
      have hpre : ∑ q ∈ Finset.range (n + 1), c q * z ^ (q * N + a) =
          c n * z ^ (n * N + a) := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun q hq ↦ by
          rw [Finset.mem_range] at hq; rw [ih q hq, zero_mul]), zero_add]
      have h0 : c n * z ^ (n * N + a) +
          ∑' k : ℕ, c (k + (n + 1)) * z ^ ((k + (n + 1)) * N + a) = 0 := by
        rw [← hpre, hsplit]; exact hzero z hz
      have hzpow0 : z ^ (n * N + a) ≠ 0 := pow_ne_zero _ hz0
      have hfac : ∑' k : ℕ, c (k + (n + 1)) * z ^ ((k + (n + 1)) * N + a) =
          z ^ (n * N + a) * ∑' k : ℕ, c (n + 1 + k) * z ^ ((k + 1) * N) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        have hadd : k + (n + 1) = n + 1 + k := by omega
        have hexp : (n + 1 + k) * N + a = (n * N + a) + (k + 1) * N := by nlinarith
        rw [hadd, hexp, pow_add]; ring
      rw [hfac] at h0
      have h0' : z ^ (n * N + a) * (c n + ∑' k : ℕ, c (n + 1 + k) * z ^ ((k + 1) * N)) = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp h0').resolve_left hzpow0
    set M := ∑' k : ℕ, C * ((n + 1 + k + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k
    have hMsum : Summable (fun k : ℕ ↦ C * ((n + 1 + k + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) := by
      have h1 : Summable (fun q : ℕ ↦ C * ((q + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ q) :=
        ((summable_succ_pow_mul_geom_main 2 (ρ := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).mul_left C).congr fun q ↦ by ring
      have h2 := (summable_nat_add_iff (n + 1)).mpr h1
      refine (h2.mul_left ((2 : ℝ) ^ (n + 1))).congr fun k ↦ ?_
      have hpow : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (k + (n + 1)) = (1 / 2 : ℝ) ^ k := by
        rw [pow_add (1 / 2 : ℝ) k (n + 1), mul_left_comm, ← mul_pow]
        norm_num
      have hcast : ((k + (n + 1) : ℕ) : ℝ) + 1 = (n + 1 + k + 1 : ℝ) := by push_cast; ring
      rw [hcast]; linear_combination C * (n + 1 + k + 1 : ℝ) ^ 2 * hpow
    have htail_bd : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
        ‖∑' k : ℕ, c (n + 1 + k) * z ^ ((k + 1) * N)‖ ≤ ‖z‖ * M := by
      intro z hz
      have hmul : ‖z‖ * M =
          ∑' k : ℕ, ‖z‖ * (C * ((n + 1 + k + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) := tsum_mul_left.symm
      rw [hmul]
      have hle : ∀ k : ℕ, ‖c (n + 1 + k) * z ^ ((k + 1) * N)‖ ≤
          ‖z‖ * (C * ((n + 1 + k + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k) := fun k ↦ by
        rw [norm_mul, norm_pow]
        have hzp : ‖z‖ ^ ((k + 1) * N) ≤ ‖z‖ * (1 / 2 : ℝ) ^ k := by
          have h1 : ‖z‖ ^ ((k + 1) * N) ≤ ‖z‖ ^ (k + 1) :=
            pow_le_pow_of_le_one (norm_nonneg z) (by linarith) (by nlinarith)
          rw [pow_succ'] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg z))
        have hc' : ‖c (n + 1 + k)‖ ≤ C * (n + 1 + k + 1 : ℝ) ^ 2 := by
          simpa only [Nat.cast_add, Nat.cast_one] using hc (n + 1 + k)
        calc ‖c (n + 1 + k)‖ * ‖z‖ ^ ((k + 1) * N)
            ≤ (C * (n + 1 + k + 1 : ℝ) ^ 2) * (‖z‖ * (1 / 2 : ℝ) ^ k) := by gcongr
          _ = ‖z‖ * (C * (n + 1 + k + 1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) := by ring
      have hsum_k : Summable (fun k : ℕ ↦ ‖c (n + 1 + k) * z ^ ((k + 1) * N)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hMsum.mul_left ‖z‖)
      exact (norm_tsum_le_tsum_norm hsum_k).trans (Summable.tsum_le_tsum hle hsum_k
        (hMsum.mul_left ‖z‖))
    by_contra hne
    have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
    have hM0 : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
    set δ : ℝ := min (1 / 2) (‖c n‖ / (2 * (M + 1)))
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
    have hδbd : δ * M < ‖c n‖ := by
      have h1 : δ ≤ ‖c n‖ / (2 * (M + 1)) := min_le_right _ _
      calc δ * M ≤ (‖c n‖ / (2 * (M + 1))) * M := by gcongr
        _ < ‖c n‖ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
            nlinarith
    have hcn_eq : c n = -(∑' k : ℕ, c (n + 1 + k) * ((δ : ℂ) ^ ((k + 1) * N))) := by
      have h := htsum_tail (δ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hδ0.le]; linarith)
        (Complex.ofReal_ne_zero.mpr hδ0.ne')
      linear_combination h
    have hnorm_cn : ‖c n‖ ≤ δ * M := by
      rw [hcn_eq, norm_neg]
      simpa only [Complex.norm_real, Real.norm_of_nonneg hδ0.le] using
        htail_bd (δ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hδ0.le]; exact hδhalf)
    linarith

private lemma ode_coeff_identities {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) :
    ((a : ℂ) * ((a : ℂ) - u - v * r) + r * (u * v - w ^ 2)) *
        genFunc₀Coeff N a r u v w 0 = 1 ∧
    ∀ q : ℕ,
      (((q + 1) * N + a : ℕ) : ℂ) * ((((q + 1) * N + a : ℕ) : ℂ) - u - v * r) *
          genFunc₀Coeff N a r u v w (q + 1) +
        r * (u * v - w ^ 2) * genFunc₀Coeff N a r u v w (q + 1) =
      (((q * N + a : ℕ) : ℂ) * ((((q * N + a : ℕ) : ℂ) - u + v - v * r)) -
          (1 - r) * (u * v - w ^ 2)) * genFunc₀Coeff N a r u v w q := by
  let p : ℕ → ℂ := genFunc₀Coeff N a r u v w
  let A : ℕ → ℂ := fun q ↦
    ((q * N + a : ℕ) : ℂ) * (((q * N + a : ℕ) : ℂ) - u - v * r) + r * (u * v - w ^ 2)
  let B : ℕ → ℂ := fun q ↦
    ((q * N + a : ℕ) : ℂ) * (((q * N + a : ℕ) : ℂ) - u + v - v * r) - (1 - r) * (u * v - w ^ 2)
  let c : ℕ → ℂ := fun q ↦
    match q with
    | 0 => A 0 * p 0 - 1
    | q + 1 => A (q + 1) * p (q + 1) - B q * p q
  have hsum_p := summable_genFunc₀Coeff_norm ha1 haN hu hv hw
  set P : ℝ := ∑' q : ℕ, ‖p q‖
  have hP0 : 0 ≤ P := tsum_nonneg fun _ ↦ norm_nonneg _
  have hp_bd : ∀ q : ℕ, ‖p q‖ ≤ P := fun q ↦ hsum_p.le_tsum q (fun _ _ ↦ norm_nonneg _)
  set K : ℝ := (((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) ^ 2 +
    (1 + ‖r‖) * ‖u * v - w ^ 2‖
  have hK0 : 0 ≤ K := by positivity
  have hA_bd : ∀ q : ℕ, ‖A q‖ ≤ K * (q + 1 : ℝ) ^ 2 := fun q ↦ by
    have hm : ((q * N + a : ℕ) : ℝ) ≤ ((N + a : ℕ) : ℝ) * (q + 1 : ℝ) := by
      exact_mod_cast (by nlinarith : q * N + a ≤ (N + a) * (q + 1))
    have hq1 : (1 : ℝ) ≤ (q + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
    have h1 : ‖(((q * N + a : ℕ) : ℂ) - u - v * r)‖ ≤
        (((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ) := by
      calc ‖(((q * N + a : ℕ) : ℂ) - u - v * r)‖
          ≤ ‖(((q * N + a : ℕ) : ℂ) - u)‖ + ‖v * r‖ := norm_sub_le _ _
        _ ≤ ‖((q * N + a : ℕ) : ℂ)‖ + ‖u‖ + ‖v * r‖ := by gcongr; exact norm_sub_le _ _
        _ = ((q * N + a : ℕ) : ℝ) + ‖u‖ + ‖v * r‖ := by rw [Complex.norm_natCast]
        _ ≤ ((N + a : ℕ) : ℝ) * (q + 1 : ℝ) + (‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ) := by
            have : (‖u‖ + ‖v * r‖) * 1 ≤ (‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ) :=
              mul_le_mul (by linarith [norm_nonneg v]) hq1 zero_le_one (by positivity)
            linarith
        _ = (((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ) := by ring
    calc ‖A q‖ ≤ ‖((q * N + a : ℕ) : ℂ) * (((q * N + a : ℕ) : ℂ) - u - v * r)‖ +
            ‖r * (u * v - w ^ 2)‖ := norm_add_le _ _
      _ = ((q * N + a : ℕ) : ℝ) * ‖(((q * N + a : ℕ) : ℂ) - u - v * r)‖ +
            ‖r‖ * ‖u * v - w ^ 2‖ := by rw [norm_mul, norm_mul, Complex.norm_natCast]
      _ ≤ ((((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ)) *
            ((((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ)) +
            ((1 + ‖r‖) * ‖u * v - w ^ 2‖) * (q + 1 : ℝ) ^ 2 := by
          have hsq : (1 : ℝ) ≤ (q + 1 : ℝ) ^ 2 := by nlinarith
          have h2 : ((q * N + a : ℕ) : ℝ) ≤
              (((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ) := by
            have hle_c : ((N + a : ℕ) : ℝ) ≤ ((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1 := by
              linarith [norm_nonneg u, norm_nonneg v, norm_nonneg (v * r)]
            exact hm.trans (mul_le_mul_of_nonneg_right hle_c (by positivity))
          have h3 : ‖r‖ * ‖u * v - w ^ 2‖ ≤
              ((1 + ‖r‖) * ‖u * v - w ^ 2‖) * (q + 1 : ℝ) ^ 2 := by
            calc ‖r‖ * ‖u * v - w ^ 2‖ ≤ (1 + ‖r‖) * ‖u * v - w ^ 2‖ * 1 := by
                  nlinarith [norm_nonneg (u * v - w ^ 2)]
              _ ≤ (1 + ‖r‖) * ‖u * v - w ^ 2‖ * (q + 1 : ℝ) ^ 2 := by gcongr
          gcongr
      _ = K * (q + 1 : ℝ) ^ 2 := by simp only [K]; ring
  have hB_bd : ∀ q : ℕ, ‖B q‖ ≤ K * (q + 1 : ℝ) ^ 2 := fun q ↦ by
    have hm : ((q * N + a : ℕ) : ℝ) ≤ ((N + a : ℕ) : ℝ) * (q + 1 : ℝ) := by
      exact_mod_cast (by nlinarith : q * N + a ≤ (N + a) * (q + 1))
    have hq1 : (1 : ℝ) ≤ (q + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
    have h1 : ‖(((q * N + a : ℕ) : ℂ) - u + v - v * r)‖ ≤
        (((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ) := by
      calc ‖(((q * N + a : ℕ) : ℂ) - u + v - v * r)‖
          ≤ ‖(((q * N + a : ℕ) : ℂ) - u + v)‖ + ‖v * r‖ := norm_sub_le _ _
        _ ≤ ‖(((q * N + a : ℕ) : ℂ) - u)‖ + ‖v‖ + ‖v * r‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖((q * N + a : ℕ) : ℂ)‖ + ‖u‖ + ‖v‖ + ‖v * r‖ := by gcongr; exact norm_sub_le _ _
        _ = ((q * N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ := by rw [Complex.norm_natCast]
        _ ≤ ((N + a : ℕ) : ℝ) * (q + 1 : ℝ) + (‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ) := by
            have : (‖u‖ + ‖v‖ + ‖v * r‖) * 1 ≤ (‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ) :=
              mul_le_mul (by linarith) hq1 zero_le_one (by positivity)
            linarith
        _ = (((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ) := by ring
    have h1r : ‖1 - r‖ ≤ 1 + ‖r‖ := (norm_sub_le _ _).trans (by simp)
    calc ‖B q‖ ≤ ‖((q * N + a : ℕ) : ℂ) * (((q * N + a : ℕ) : ℂ) - u + v - v * r)‖ +
            ‖(1 - r) * (u * v - w ^ 2)‖ := norm_sub_le _ _
      _ = ((q * N + a : ℕ) : ℝ) * ‖(((q * N + a : ℕ) : ℂ) - u + v - v * r)‖ +
            ‖1 - r‖ * ‖u * v - w ^ 2‖ := by rw [norm_mul, norm_mul, Complex.norm_natCast]
      _ ≤ ((((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ)) *
            ((((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ)) +
            ((1 + ‖r‖) * ‖u * v - w ^ 2‖) * (q + 1 : ℝ) ^ 2 := by
          have hsq : (1 : ℝ) ≤ (q + 1 : ℝ) ^ 2 := by nlinarith
          have h2 : ((q * N + a : ℕ) : ℝ) ≤
              (((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1) * (q + 1 : ℝ) := by
            have hle_c : ((N + a : ℕ) : ℝ) ≤ ((N + a : ℕ) : ℝ) + ‖u‖ + ‖v‖ + ‖v * r‖ + 1 := by
              linarith [norm_nonneg u, norm_nonneg v, norm_nonneg (v * r)]
            exact hm.trans (mul_le_mul_of_nonneg_right hle_c (by positivity))
          have h3 : ‖1 - r‖ * ‖u * v - w ^ 2‖ ≤
              ((1 + ‖r‖) * ‖u * v - w ^ 2‖) * (q + 1 : ℝ) ^ 2 := by
            calc ‖1 - r‖ * ‖u * v - w ^ 2‖ ≤ (1 + ‖r‖) * ‖u * v - w ^ 2‖ * 1 := by
                  nlinarith [norm_nonneg (u * v - w ^ 2)]
              _ ≤ (1 + ‖r‖) * ‖u * v - w ^ 2‖ * (q + 1 : ℝ) ^ 2 := by gcongr
          gcongr
      _ = K * (q + 1 : ℝ) ^ 2 := by simp only [K]; ring
  have hc_bd : ∀ q : ℕ, ‖c q‖ ≤ (2 * K * P + 1) * (q + 1 : ℝ) ^ 2 := fun q ↦ by
    cases q with
    | zero =>
      simp only [c, Nat.cast_zero, zero_add, one_pow, mul_one]
      calc ‖A 0 * p 0 - 1‖ ≤ ‖A 0‖ * ‖p 0‖ + 1 :=
            (norm_sub_le _ _).trans (by rw [norm_mul, norm_one])
        _ ≤ (K * ((0 : ℕ) + 1 : ℝ) ^ 2) * P + 1 := by
            gcongr
            · exact hA_bd 0
            · exact hp_bd 0
        _ ≤ 2 * K * P + 1 := by simp only [Nat.cast_zero]; nlinarith
    | succ q =>
      simp only [c]
      calc ‖A (q + 1) * p (q + 1) - B q * p q‖
          ≤ ‖A (q + 1)‖ * ‖p (q + 1)‖ + ‖B q‖ * ‖p q‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ (K * ((q + 1 : ℕ) + 1 : ℝ) ^ 2) * P + (K * (q + 1 : ℝ) ^ 2) * P := by
            gcongr
            · exact hA_bd (q + 1)
            · exact hp_bd (q + 1)
            · exact hB_bd q
            · exact hp_bd q
        _ ≤ (K * ((q + 1 : ℕ) + 1 : ℝ) ^ 2) * P + (K * ((q + 1 : ℕ) + 1 : ℝ) ^ 2) * P := by
            gcongr; linarith
        _ ≤ (2 * K * P + 1) * ((q + 1 : ℕ) + 1 : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (((q + 1 : ℕ) : ℝ) + 1)]
  have hc_zero : ∀ z : ℂ, ‖z‖ < 1 → ∑' q : ℕ, c q * z ^ (q * N + a) = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hterm : ∀ q : ℕ, c q * (0 : ℂ) ^ (q * N + a) = 0 := fun q ↦ by
        rw [zero_pow (by omega : q * N + a ≠ 0), mul_zero]
      simp only [hterm, tsum_zero]
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hode := proposition_2_2 ha1 haN hu hv hw hz
      have h0 := genFunc₀_eq_tsum_pow ha1 haN hu hv hw hz.le
      have h1 := (hasDerivAt_genFunc₀ ha1 haN hu hv hw hz).deriv
      have h2 := (hasDerivAt_deriv_genFunc₀ ha1 haN hu hv hw hz).deriv
      have hsumA : Summable (fun q : ℕ ↦ A q * p q * z ^ (q * N + a)) := by
        refine Summable.of_norm_bounded
          ((summable_succ_pow_mul_geom_main 2 hzpos hz).mul_left (K * P)) fun q ↦ ?_
        rw [norm_mul, norm_mul, norm_pow]
        have hle : ‖z‖ ^ (q * N + a) ≤ ‖z‖ ^ q :=
          pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith)
        calc ‖A q‖ * ‖p q‖ * ‖z‖ ^ (q * N + a)
            ≤ (K * (q + 1 : ℝ) ^ 2) * P * ‖z‖ ^ q := by
              gcongr
              · exact hA_bd q
              · exact hp_bd q
          _ = K * P * ((q + 1 : ℝ) ^ 2 * ‖z‖ ^ q) := by ring
      have hsumB : Summable (fun q : ℕ ↦ B q * p q * z ^ ((q + 1) * N + a)) := by
        refine Summable.of_norm_bounded
          ((summable_succ_pow_mul_geom_main 2 hzpos hz).mul_left (K * P)) fun q ↦ ?_
        rw [norm_mul, norm_mul, norm_pow]
        have hle : ‖z‖ ^ ((q + 1) * N + a) ≤ ‖z‖ ^ q :=
          pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith)
        calc ‖B q‖ * ‖p q‖ * ‖z‖ ^ ((q + 1) * N + a)
            ≤ (K * (q + 1 : ℝ) ^ 2) * P * ‖z‖ ^ q := by
              gcongr
              · exact hB_bd q
              · exact hp_bd q
          _ = K * P * ((q + 1 : ℝ) ^ 2 * ‖z‖ ^ q) := by ring
      have hsum_0 : Summable (fun q : ℕ ↦ p q * z ^ (q * N + a)) :=
        Summable.of_norm_bounded hsum_p fun q ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz.le)
      have hsum_1 : Summable (fun q : ℕ ↦
          p q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1)) := by
        refine Summable.of_norm_bounded
          ((summable_succ_pow_mul_geom_main 1 hzpos hz).mul_left
            (P * ((N + a : ℕ) : ℝ) * ‖z‖⁻¹)) fun q ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        have hzp : ‖z‖ ^ (q * N + a - 1) ≤ ‖z‖⁻¹ * ‖z‖ ^ q := by
          have hle : ‖z‖ ^ (q * N + a) ≤ ‖z‖ ^ q :=
            pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith)
          rw [show q * N + a = (q * N + a - 1) + 1 by omega, pow_succ'] at hle
          calc ‖z‖ ^ (q * N + a - 1) = ‖z‖⁻¹ * (‖z‖ * ‖z‖ ^ (q * N + a - 1)) := by
                field_simp [hzpos.ne']
            _ ≤ ‖z‖⁻¹ * ‖z‖ ^ q := by gcongr
        have hm : ((q * N + a : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((N + a : ℕ) : ℝ) := by
          exact_mod_cast (by nlinarith : q * N + a ≤ (q + 1) * (N + a))
        calc ‖p q‖ * ((q * N + a : ℕ) : ℝ) * ‖z‖ ^ (q * N + a - 1)
            ≤ P * ((q + 1 : ℝ) * ((N + a : ℕ) : ℝ)) * (‖z‖⁻¹ * ‖z‖ ^ q) := by
              gcongr; exact hp_bd q
          _ = P * ((N + a : ℕ) : ℝ) * ‖z‖⁻¹ * ((q + 1 : ℝ) ^ 1 * ‖z‖ ^ q) := by
              rw [pow_one]; ring
      have hsum_2 : Summable (fun q : ℕ ↦
          p q * ((q * N + a : ℕ) : ℂ) * ((q * N + a - 1 : ℕ) : ℂ) * z ^ (q * N + a - 2)) := by
        refine Summable.of_norm_bounded
          ((summable_succ_pow_mul_geom_main 2 hzpos hz).mul_left
            (P * ((N + a : ℕ) : ℝ) ^ 2 * (‖z‖ ^ 2)⁻¹)) fun q ↦ ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
        have hzp : ‖z‖ ^ (q * N + a - 2) ≤ (‖z‖ ^ 2)⁻¹ * ‖z‖ ^ q := by
          by_cases hge2 : 2 ≤ q * N + a
          · have hle : ‖z‖ ^ (q * N + a) ≤ ‖z‖ ^ q :=
              pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith)
            rw [show q * N + a = (q * N + a - 2) + 2 by omega, pow_add] at hle
            calc ‖z‖ ^ (q * N + a - 2) = (‖z‖ ^ 2)⁻¹ * (‖z‖ ^ (q * N + a - 2) * ‖z‖ ^ 2) := by
                  field_simp [hzpos.ne']
              _ ≤ (‖z‖ ^ 2)⁻¹ * ‖z‖ ^ q := by gcongr
          · have hq0 : q = 0 := by nlinarith
            subst hq0
            have hsub0 : 0 * N + a - 2 = 0 := by omega
            rw [hsub0, pow_zero, mul_one]
            exact (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ (norm_nonneg z) hz.le)
        have hm : ((q * N + a : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((N + a : ℕ) : ℝ) := by
          exact_mod_cast (by nlinarith : q * N + a ≤ (q + 1) * (N + a))
        have hm1 : ((q * N + a - 1 : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((N + a : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sub_le _ 1).trans (by nlinarith : q * N + a ≤ (q + 1) * (N + a))
        calc ‖p q‖ * ((q * N + a : ℕ) : ℝ) * ((q * N + a - 1 : ℕ) : ℝ) * ‖z‖ ^ (q * N + a - 2)
            ≤ P * ((q + 1 : ℝ) * ((N + a : ℕ) : ℝ)) * ((q + 1 : ℝ) * ((N + a : ℕ) : ℝ)) *
                ((‖z‖ ^ 2)⁻¹ * ‖z‖ ^ q) := by gcongr; exact hp_bd q
          _ = P * ((N + a : ℕ) : ℝ) ^ 2 * (‖z‖ ^ 2)⁻¹ * ((q + 1 : ℝ) ^ 2 * ‖z‖ ^ q) := by ring
      have hlhs : (∑' q : ℕ, A q * p q * z ^ (q * N + a)) -
          (∑' q : ℕ, B q * p q * z ^ ((q + 1) * N + a)) = z ^ a := by
        rw [← hsumA.tsum_sub hsumB]
        have hode' : z ^ 2 * (1 - z ^ N) *
              (∑' q : ℕ, p q * ((q * N + a : ℕ) : ℂ) * ((q * N + a - 1 : ℕ) : ℂ) *
                z ^ (q * N + a - 2)) +
            z * ((1 - u) * (1 - z ^ N) - v * (r + (1 - r) * z ^ N)) *
              (∑' q : ℕ, p q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1)) +
            (r + (1 - r) * z ^ N) * (u * v - w ^ 2) *
              (∑' q : ℕ, p q * z ^ (q * N + a)) = z ^ a := by
          simpa only [p, h0, h1, h2] using hode
        rw [← hode']
        have hm2 : z ^ 2 * (1 - z ^ N) * (∑' q : ℕ, p q * ((q * N + a : ℕ) : ℂ) *
              ((q * N + a - 1 : ℕ) : ℂ) * z ^ (q * N + a - 2)) =
            ∑' q : ℕ, z ^ 2 * (1 - z ^ N) * (p q * ((q * N + a : ℕ) : ℂ) *
              ((q * N + a - 1 : ℕ) : ℂ) * z ^ (q * N + a - 2)) := tsum_mul_left.symm
        have hm1 : z * ((1 - u) * (1 - z ^ N) - v * (r + (1 - r) * z ^ N)) *
              (∑' q : ℕ, p q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1)) =
            ∑' q : ℕ, z * ((1 - u) * (1 - z ^ N) - v * (r + (1 - r) * z ^ N)) *
              (p q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1)) := tsum_mul_left.symm
        have hm0 : (r + (1 - r) * z ^ N) * (u * v - w ^ 2) *
              (∑' q : ℕ, p q * z ^ (q * N + a)) =
            ∑' q : ℕ, (r + (1 - r) * z ^ N) * (u * v - w ^ 2) *
              (p q * z ^ (q * N + a)) := tsum_mul_left.symm
        rw [hm2, hm1, hm0,
          ← (hsum_2.mul_left _).tsum_add (hsum_1.mul_left _),
          ← ((hsum_2.mul_left _).add (hsum_1.mul_left _)).tsum_add (hsum_0.mul_left _)]
        refine tsum_congr fun q ↦ ?_
        have hz1 : z * z ^ (q * N + a - 1) = z ^ (q * N + a) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hz2 : ((q * N + a - 1 : ℕ) : ℂ) * (z ^ 2 * z ^ (q * N + a - 2)) =
            (((q * N + a : ℕ) : ℂ) - 1) * z ^ (q * N + a) := by
          by_cases hge2 : 2 ≤ q * N + a
          · have hsub1 : ((q * N + a - 1 : ℕ) : ℂ) = ((q * N + a : ℕ) : ℂ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [hsub1, ← pow_add, Nat.add_sub_cancel' hge2]
          · have h1 : q * N + a = 1 := by omega
            simp [h1]
        have hzN : z ^ ((q + 1) * N + a) = z ^ N * z ^ (q * N + a) := by
          rw [← pow_add]; congr 1; ring
        simp only [A, B, hzN]
        linear_combination p q * ((q * N + a : ℕ) : ℂ) * (1 - z ^ N) * (-hz2) +
          p q * ((q * N + a : ℕ) : ℂ) * ((1 - u) * (1 - z ^ N) - v * (r + (1 - r) * z ^ N)) *
            (-hz1)
      have hsplitA := hsumA.tsum_eq_zero_add
      have hsum_c : Summable (fun q : ℕ ↦ c q * z ^ (q * N + a)) := by
        refine Summable.of_norm_bounded
          ((summable_succ_pow_mul_geom_main 2 hzpos hz).mul_left (2 * K * P + 1)) fun q ↦ ?_
        rw [norm_mul, norm_pow]
        have hle : ‖z‖ ^ (q * N + a) ≤ ‖z‖ ^ q :=
          pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith)
        calc ‖c q‖ * ‖z‖ ^ (q * N + a)
            ≤ ((2 * K * P + 1) * (q + 1 : ℝ) ^ 2) * ‖z‖ ^ q := by gcongr; exact hc_bd q
          _ = (2 * K * P + 1) * ((q + 1 : ℝ) ^ 2 * ‖z‖ ^ q) := by ring
      have hsplitC := hsum_c.tsum_eq_zero_add
      rw [hsplitC]
      have htailC : ∑' q : ℕ, c (q + 1) * z ^ ((q + 1) * N + a) =
          (∑' q : ℕ, A (q + 1) * p (q + 1) * z ^ ((q + 1) * N + a)) -
            ∑' q : ℕ, B q * p q * z ^ ((q + 1) * N + a) := by
        have hA1 : Summable (fun q : ℕ ↦ A (q + 1) * p (q + 1) * z ^ ((q + 1) * N + a)) :=
          (summable_nat_add_iff 1).mpr hsumA
        rw [← hA1.tsum_sub hsumB]
        refine tsum_congr fun q ↦ ?_; simp only [c]; ring
      rw [htailC]; simp only [c, zero_mul, zero_add]
      linear_combination hsplitA.symm + hlhs
  have hall := eq_zero_of_tsum_shift_pow_eq_zero ha1 haN (by positivity) hc_bd hc_zero
  refine ⟨?_, fun q ↦ ?_⟩
  · have h0 := hall 0; simp only [c, A, zero_mul, zero_add] at h0; linear_combination h0
  · have hq := hall (q + 1); simp only [c, A, B] at hq; linear_combination hq

/-- Initial power-series coefficient $p_a = ((a - \alpha_1)(a - \alpha_2))^{-1}$
(`main.tex` line 290). -/
theorem genFunc₀Coeff_zero {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w α₁ α₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (hα_sum : α₁ + α₂ = u + v * r) (hα_prod : α₁ * α₂ = r * (u * v - w ^ 2)) :
    genFunc₀Coeff N a r u v w 0 = (((a : ℂ) - α₁) * ((a : ℂ) - α₂))⁻¹ := by
  have hα := norm_alpha_lt_half hu hv hw hα_sum hα_prod
  have hd1 : ((a : ℂ) - α₁) ≠ 0 := by simpa using add_mul_sub_ne_zero (N := N) ha1 hα.1 0
  have hd2 : ((a : ℂ) - α₂) ≠ 0 := by simpa using add_mul_sub_ne_zero (N := N) ha1 hα.2 0
  have h0 := (ode_coeff_identities ha1 haN hu hv hw).1
  have hfac : ((a : ℂ) * ((a : ℂ) - u - v * r) + r * (u * v - w ^ 2)) =
      ((a : ℂ) - α₁) * ((a : ℂ) - α₂) := by
    linear_combination (a : ℂ) * hα_sum - hα_prod
  rw [hfac] at h0
  exact eq_inv_of_mul_eq_one_right h0

/-- Two-term recurrence for $p_{a + (q + 1)N}$ (`main.tex` lines 298–302). -/
theorem genFunc₀Coeff_succ {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w α₁ α₂ β₁ β₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (hα_sum : α₁ + α₂ = u + v * r) (hα_prod : α₁ * α₂ = r * (u * v - w ^ 2))
    (hβ_sum : β₁ + β₂ = -u + v * (1 - r)) (hβ_prod : β₁ * β₂ = (r - 1) * (u * v - w ^ 2))
    (q : ℕ) :
    genFunc₀Coeff N a r u v w (q + 1) =
      ((((q * N + a : ℕ) : ℂ) + β₁) * (((q * N + a : ℕ) : ℂ) + β₂)) /
        (((((q + 1) * N + a : ℕ) : ℂ) - α₁) * ((((q + 1) * N + a : ℕ) : ℂ) - α₂)) *
        genFunc₀Coeff N a r u v w q := by
  have hα := norm_alpha_lt_half hu hv hw hα_sum hα_prod
  have hd1 : ((((q + 1) * N + a : ℕ) : ℂ) - α₁) ≠ 0 := by
    have h := add_mul_sub_ne_zero (N := N) ha1 hα.1 (q + 1)
    convert h using 1; push_cast; ring
  have hd2 : ((((q + 1) * N + a : ℕ) : ℂ) - α₂) ≠ 0 := by
    have h := add_mul_sub_ne_zero (N := N) ha1 hα.2 (q + 1)
    convert h using 1; push_cast; ring
  have hrec := (ode_coeff_identities ha1 haN hu hv hw).2 q
  have hden : ((((q + 1) * N + a : ℕ) : ℂ) - α₁) * ((((q + 1) * N + a : ℕ) : ℂ) - α₂) ≠ 0 :=
    mul_ne_zero hd1 hd2
  have hlhs : ((((q + 1) * N + a : ℕ) : ℂ) - α₁) * ((((q + 1) * N + a : ℕ) : ℂ) - α₂) *
      genFunc₀Coeff N a r u v w (q + 1) =
      ((((q * N + a : ℕ) : ℂ) + β₁) * (((q * N + a : ℕ) : ℂ) + β₂)) *
      genFunc₀Coeff N a r u v w q := by
    linear_combination hrec +
      genFunc₀Coeff N a r u v w (q + 1) *
        (-((((q + 1) * N + a : ℕ) : ℂ) * hα_sum) + hα_prod) -
      genFunc₀Coeff N a r u v w q *
        ((((q * N + a : ℕ) : ℂ) * hβ_sum) + hβ_prod)
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination hlhs

/-- Closed-form Pochhammer evaluation of `genFunc₀Coeff` (`main.tex` line 303). -/
theorem genFunc₀Coeff_eq_pochhammer {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {r u v w α₁ α₂ β₁ β₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (hα_sum : α₁ + α₂ = u + v * r) (hα_prod : α₁ * α₂ = r * (u * v - w ^ 2))
    (hβ_sum : β₁ + β₂ = -u + v * (1 - r)) (hβ_prod : β₁ * β₂ = (r - 1) * (u * v - w ^ 2))
    (q : ℕ) :
    genFunc₀Coeff N a r u v w q =
      (((a : ℂ) - α₁) * ((a : ℂ) - α₂))⁻¹ *
        Hypergeometric.generalizedCoeff
          ![((a : ℂ) + β₁) / (N : ℂ), ((a : ℂ) + β₂) / (N : ℂ), (1 : ℂ)]
          ![((a : ℂ) - α₁) / (N : ℂ) + 1, ((a : ℂ) - α₂) / (N : ℂ) + 1] 1 q := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hα := norm_alpha_lt_half hu hv hw hα_sum hα_prod
  have hpoch_ne : ∀ (α : ℂ), ‖α‖ < 1 / 2 → ∀ n : ℕ,
      (ascPochhammer ℂ n).eval (((a : ℂ) - α) / (N : ℂ) + 1) ≠ 0 := fun α hα' n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_ne_zero ih (div_add_one_add_ne_zero ha1 haN hα' n)
  induction q with
  | zero =>
    rw [Hypergeometric.generalizedCoeff_zero, mul_one]
    exact genFunc₀Coeff_zero ha1 haN hu hv hw hα_sum hα_prod
  | succ q ih =>
    rw [genFunc₀Coeff_succ ha1 haN hu hv hw hα_sum hα_prod hβ_sum hβ_prod q, ih]
    have hsucc := Hypergeometric.generalizedCoeff_succ
      ![((a : ℂ) + β₁) / (N : ℂ), ((a : ℂ) + β₂) / (N : ℂ), (1 : ℂ)]
      ![((a : ℂ) - α₁) / (N : ℂ) + 1, ((a : ℂ) - α₂) / (N : ℂ) + 1] (1 : ℂ) q
      (Nat.cast_ne_zero.mpr (q + 1).factorial_ne_zero)
      (fun j ↦ by
        fin_cases j
        · exact hpoch_ne α₁ hα.1 (q + 1)
        · exact hpoch_ne α₂ hα.2 (q + 1))
    rw [hsucc]
    simp only [Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
    have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
    have hd1 : (((a : ℂ) - α₁) / (N : ℂ) + 1 + (q : ℂ)) ≠ 0 :=
      div_add_one_add_ne_zero ha1 haN hα.1 q
    have hd2 : (((a : ℂ) - α₂) / (N : ℂ) + 1 + (q : ℂ)) ≠ 0 :=
      div_add_one_add_ne_zero ha1 haN hα.2 q
    have hnum1 : (((q * N + a : ℕ) : ℂ) + β₁) =
        (N : ℂ) * (((a : ℂ) + β₁) / (N : ℂ) + (q : ℂ)) := by
      push_cast; field_simp [hN]; ring
    have hnum2 : (((q * N + a : ℕ) : ℂ) + β₂) =
        (N : ℂ) * (((a : ℂ) + β₂) / (N : ℂ) + (q : ℂ)) := by
      push_cast; field_simp [hN]; ring
    have hden1 : ((((q + 1) * N + a : ℕ) : ℂ) - α₁) =
        (N : ℂ) * (((a : ℂ) - α₁) / (N : ℂ) + 1 + (q : ℂ)) := by
      push_cast; field_simp [hN]; ring
    have hden2 : ((((q + 1) * N + a : ℕ) : ℂ) - α₂) =
        (N : ℂ) * (((a : ℂ) - α₂) / (N : ℂ) + 1 + (q : ℂ)) := by
      push_cast; field_simp [hN]; ring
    rw [hnum1, hnum2, hden1, hden2]
    have hratio :
        ((N : ℂ) * (((a : ℂ) + β₁) / (N : ℂ) + (q : ℂ)) *
            ((N : ℂ) * (((a : ℂ) + β₂) / (N : ℂ) + (q : ℂ)))) /
          ((N : ℂ) * (((a : ℂ) - α₁) / (N : ℂ) + 1 + (q : ℂ)) *
            ((N : ℂ) * (((a : ℂ) - α₂) / (N : ℂ) + 1 + (q : ℂ)))) =
        (((a : ℂ) + β₁) / (N : ℂ) + (q : ℂ)) * (((a : ℂ) + β₂) / (N : ℂ) + (q : ℂ)) *
            (1 + (q : ℂ)) /
          (((q : ℂ) + 1) * ((((a : ℂ) - α₁) / (N : ℂ) + 1 + (q : ℂ)) *
            (((a : ℂ) - α₂) / (N : ℂ) + 1 + (q : ℂ)))) := by
      have h1q : (1 : ℂ) + (q : ℂ) = (q : ℂ) + 1 := add_comm _ _
      rw [h1q]
      field_simp [hN, hq1, hd1, hd2]
    rw [hratio]
    ring

/-! ### 2. Theorems 2.3 and 2.1 -/

/-- **Theorem 2.3** (`main.tex` lines 280–286): for $1 \le a \le N$, parameters $u, v, w$ in the
polydisk of radius `genRadius r`, `‖z‖ ≤ 1`, and Vieta roots $\alpha_1, \alpha_2, \beta_1, \beta_2$,
$$\Phi_0^r(u, v, w; z) = \frac{z^a}{(a - \alpha_1)(a - \alpha_2)}
  {}_3F_2\left(\begin{matrix} \frac{a+\beta_1}{N}, \frac{a+\beta_2}{N}, 1 \\
    \frac{a-\alpha_1}{N}+1, \frac{a-\alpha_2}{N}+1 \end{matrix}; z^N\right).$$ -/
theorem theorem_2_3 {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z α₁ α₂ β₁ β₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ ≤ 1)
    (hα_sum : α₁ + α₂ = u + v * r) (hα_prod : α₁ * α₂ = r * (u * v - w ^ 2))
    (hβ_sum : β₁ + β₂ = -u + v * (1 - r)) (hβ_prod : β₁ * β₂ = (r - 1) * (u * v - w ^ 2)) :
    genFunc₀ N a r u v w z =
      z ^ a / (((a : ℂ) - α₁) * ((a : ℂ) - α₂)) *
        Hypergeometric.generalized
          ![((a : ℂ) + β₁) / (N : ℂ), ((a : ℂ) + β₂) / (N : ℂ), (1 : ℂ)]
          ![((a : ℂ) - α₁) / (N : ℂ) + 1, ((a : ℂ) - α₂) / (N : ℂ) + 1] (z ^ N) := by
  rw [genFunc₀_eq_tsum_pow ha1 haN hu hv hw hz, Hypergeometric.generalized_def, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  rw [genFunc₀Coeff_eq_pochhammer ha1 haN hu hv hw hα_sum hα_prod hβ_sum hβ_prod q]
  simp only [Hypergeometric.generalizedCoeff_def, one_pow, mul_one, pow_add, pow_mul]
  ring

/-- **Theorem 2.1** (`main.tex` lines 197–203): for $1 \le a \le N$, parameters $u, v, w$ in the
polydisk of radius `genRadius r`, and Vieta roots $\alpha_1, \alpha_2, \beta_1, \beta_2$,
$$\sum_{k \ge n+s,\; n \ge s \ge 1} X_0^r(k, n, s) u^{k-n-s} v^{n-s} w^{2s-2} =
  \frac{1}{(a - \alpha_1)(a - \alpha_2)}
  {}_3F_2\left(\begin{matrix} \frac{a+\beta_1}{N}, \frac{a+\beta_2}{N}, 1 \\
    \frac{a-\alpha_1}{N}+1, \frac{a-\alpha_2}{N}+1 \end{matrix}; 1\right).$$ -/
theorem theorem_2_1 {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w α₁ α₂ β₁ β₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (hα_sum : α₁ + α₂ = u + v * r) (hα_prod : α₁ * α₂ = r * (u * v - w ^ 2))
    (hβ_sum : β₁ + β₂ = -u + v * (1 - r)) (hβ_prod : β₁ * β₂ = (r - 1) * (u * v - w ^ 2)) :
    (∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
      sumInterpolatedT₀ N a r t.1.1 t.1.2.1 t.1.2.2 *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)) =
      1 / (((a : ℂ) - α₁) * ((a : ℂ) - α₂)) *
        Hypergeometric.generalized
          ![((a : ℂ) + β₁) / (N : ℂ), ((a : ℂ) + β₂) / (N : ℂ), (1 : ℂ)]
          ![((a : ℂ) - α₁) / (N : ℂ) + 1, ((a : ℂ) - α₂) / (N : ℂ) + 1] 1 := by
  have h := theorem_2_3 ha1 haN hu hv hw (z := 1) (by simp) hα_sum hα_prod hβ_sum hβ_prod
  simpa only [genFunc₀_one ha1 haN, one_pow] using h

/-! ### 3. Remarks (i)–(iii): Specializations to $r = 0$, $r = 1$, and $N = a = 1$ -/

/-- **Remark (i)** (`main.tex` line 207): setting $r = 0$ in Theorem 2.1 recovers the generating
function for level-$N$ multiple $t$-values (`[Li-Wang, Theorem 2.1]`). -/
theorem theorem_2_1_r_zero {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {u v w β₁ β₂ : ℂ}
    (hu : ‖u‖ < genRadius 0) (hv : ‖v‖ < genRadius 0) (hw : ‖w‖ < genRadius 0)
    (hβ_sum : β₁ + β₂ = -u + v) (hβ_prod : β₁ * β₂ = w ^ 2 - u * v) :
    (∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
      (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, (multipleTValue N a idx : ℂ)) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)) =
      1 / (((a : ℂ) - u) * (a : ℂ)) *
        Hypergeometric.generalized
          ![((a : ℂ) + β₁) / (N : ℂ), ((a : ℂ) + β₂) / (N : ℂ), (1 : ℂ)]
          ![((a : ℂ) - u) / (N : ℂ) + 1, (a : ℂ) / (N : ℂ) + 1] 1 := by
  have h := theorem_2_1 ha1 haN (r := 0) (α₁ := u) (α₂ := 0) (β₁ := β₁) (β₂ := β₂) hu hv hw
    (by ring) (by ring) (by linear_combination hβ_sum) (by linear_combination hβ_prod)
  simpa only [sumInterpolatedT₀_def, interpolatedMultipleTValue_zero, Complex.coe_algebraMap,
    sub_zero] using h

/-- **Remark (ii)** (`main.tex` line 208): setting $r = 1$ in Theorem 2.1 recovers the generating
function for level-$N$ multiple $t$-star values (`[Li-Wang, Theorem 2.2]`). -/
theorem theorem_2_1_r_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {u v w α₁ α₂ : ℂ}
    (hu : ‖u‖ < genRadius 1) (hv : ‖v‖ < genRadius 1) (hw : ‖w‖ < genRadius 1)
    (hα_sum : α₁ + α₂ = u + v) (hα_prod : α₁ * α₂ = u * v - w ^ 2) :
    (∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
      (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, (multipleTStarValue N a idx : ℂ)) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)) =
      1 / (((a : ℂ) - α₁) * ((a : ℂ) - α₂)) *
        Hypergeometric.generalized
          ![((a : ℂ) - u) / (N : ℂ), (a : ℂ) / (N : ℂ), (1 : ℂ)]
          ![((a : ℂ) - α₁) / (N : ℂ) + 1, ((a : ℂ) - α₂) / (N : ℂ) + 1] 1 := by
  have h := theorem_2_1 ha1 haN (r := 1) (α₁ := α₁) (α₂ := α₂) (β₁ := -u) (β₂ := 0) hu hv hw
    (by linear_combination hα_sum) (by linear_combination hα_prod) (by ring) (by ring)
  have hsum_eq : ∀ t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
      sumInterpolatedT₀ N a (1 : ℂ) t.1.1 t.1.2.1 t.1.2.2 =
        ∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, (multipleTStarValue N a idx : ℂ) := by
    intro t
    rw [sumInterpolatedT₀_def]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    have hadm := (mem_admissibleIndexSet.mp hidx).1
    simpa only [Complex.coe_algebraMap] using interpolatedMultipleTValue_one ha1 haN hadm (R := ℂ)
  simp only [hsum_eq, ← sub_eq_add_neg, add_zero] at h
  exact h

private lemma gamma_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma ascPochhammer_eval_eq_gamma_div {w : ℂ} (hw : ∀ k : ℕ, w + (k : ℂ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval w = Complex.Gamma (w + n) / Complex.Gamma w := by
  have h0 : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ hw k (by linear_combination hk)
  rw [eq_div_iff h0]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show w + ((n + 1 : ℕ) : ℂ) = (w + n) + 1 by push_cast; ring,
      Complex.Gamma_add_one (w + n) (hw n), ascPochhammer_succ_eval, ← ih]; ring

private lemma summable_norm_3F2_one {a b c d e : ℂ}
    (hd : ∀ k : ℕ, d + (k : ℂ) ≠ 0) (he : ∀ k : ℕ, e + (k : ℂ) ≠ 0)
    (hs : 0 < (d + e - a - b - c).re) :
    Summable (fun n : ℕ ↦ ‖Hypergeometric.generalizedCoeff ![a, b, c] ![d, e] 1 n‖) := by
  set s := d + e - a - b - c
  have h_asymp : ∀ (w : ℂ), (fun n : ℕ ↦ Complex.Gamma ((n : ℂ) + w)) ~[atTop]
      fun n : ℕ ↦ (n : ℂ) ^ (w - 1) * (n.factorial : ℂ) := fun w ↦ by
    simpa only [show ∀ n : ℕ, (n : ℂ) + 1 + (w - 1) = (n : ℂ) + w from fun _ ↦ by ring] using
      Complex.isEquivalent_Gamma_natCast_add_one_add (w - 1)
  have hratio : (fun n : ℕ ↦
        (Complex.Gamma ((n : ℂ) + a) * Complex.Gamma ((n : ℂ) + b) * Complex.Gamma ((n : ℂ) + c)) /
        (Complex.Gamma ((n : ℂ) + d) * Complex.Gamma ((n : ℂ) + e) * (n.factorial : ℂ))) ~[atTop]
      fun n : ℕ ↦ (n : ℂ) ^ (-s - 1) := by
    have hnum := ((h_asymp a).mul (h_asymp b)).mul (h_asymp c)
    have hden := ((h_asymp d).mul (h_asymp e)).mul
      (IsEquivalent.refl (u := fun n : ℕ ↦ (n.factorial : ℂ)))
    refine (hnum.div hden).trans ?_
    refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hpow : ((n : ℂ) ^ (a - 1) * (n : ℂ) ^ (b - 1) * (n : ℂ) ^ (c - 1)) /
        ((n : ℂ) ^ (d - 1) * (n : ℂ) ^ (e - 1)) = (n : ℂ) ^ (-s - 1) := by
      rw [← Complex.cpow_add _ _ hn0, ← Complex.cpow_add _ _ hn0, ← Complex.cpow_add _ _ hn0,
        ← Complex.cpow_sub _ _ hn0]
      congr 1; simp only [s]; ring
    rw [← hpow]; simp only [Pi.div_apply, Pi.mul_apply]; field_simp [hfac]
  by_cases habc : (∃ k : ℕ, a + (k : ℂ) = 0) ∨ (∃ k : ℕ, b + (k : ℂ) = 0) ∨
      (∃ k : ℕ, c + (k : ℂ) = 0)
  · rcases habc with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt (a := ![a, b, c])
        ![d, e] (1 : ℂ) (i₀ := 0) (m := k) (by simp; linear_combination hk) (by omega), norm_zero]
    · refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt (a := ![a, b, c])
        ![d, e] (1 : ℂ) (i₀ := 1) (m := k) (by simp; linear_combination hk) (by omega), norm_zero]
    · refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt (a := ![a, b, c])
        ![d, e] (1 : ℂ) (i₀ := 2) (m := k) (by simp; linear_combination hk) (by omega), norm_zero]
  · push Not at habc
    rcases habc with ⟨ha, hb, hc⟩
    set C0 : ℂ := Complex.Gamma d * Complex.Gamma e /
      (Complex.Gamma a * Complex.Gamma b * Complex.Gamma c)
    have hcoeff : ∀ n : ℕ, Hypergeometric.generalizedCoeff ![a, b, c] ![d, e] 1 n =
        C0 * ((Complex.Gamma ((n : ℂ) + a) * Complex.Gamma ((n : ℂ) + b) *
          Complex.Gamma ((n : ℂ) + c)) /
        (Complex.Gamma ((n : ℂ) + d) * Complex.Gamma ((n : ℂ) + e) *
          (n.factorial : ℂ))) := fun n ↦ by
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one,
        ascPochhammer_eval_eq_gamma_div ha, ascPochhammer_eval_eq_gamma_div hb,
        ascPochhammer_eval_eq_gamma_div hc, ascPochhammer_eval_eq_gamma_div hd,
        ascPochhammer_eval_eq_gamma_div he]
      have hga : Complex.Gamma a ≠ 0 :=
        Complex.Gamma_ne_zero fun k hk ↦ ha k (by linear_combination hk)
      have hgb : Complex.Gamma b ≠ 0 :=
        Complex.Gamma_ne_zero fun k hk ↦ hb k (by linear_combination hk)
      have hgc : Complex.Gamma c ≠ 0 :=
        Complex.Gamma_ne_zero fun k hk ↦ hc k (by linear_combination hk)
      have hgd : Complex.Gamma d ≠ 0 :=
        Complex.Gamma_ne_zero fun k hk ↦ hd k (by linear_combination hk)
      have hge : Complex.Gamma e ≠ 0 :=
        Complex.Gamma_ne_zero fun k hk ↦ he k (by linear_combination hk)
      simp only [C0, add_comm (n : ℂ)]
      field_simp [hga, hgb, hgc, hgd, hge]
    have hbigO := hratio.isBigO
    rcases hbigO.bound with ⟨M, hM⟩
    rw [Filter.eventually_atTop] at hM
    rcases hM with ⟨N₀, hN₀⟩
    have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(s.re + 1))) := by
      have h := Real.summable_nat_rpow_inv.mpr (show 1 < s.re + 1 by linarith)
      refine h.congr fun n ↦ ?_
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]
    rw [← summable_nat_add_iff (N₀ + 1)]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((summable_nat_add_iff (N₀ + 1)).mpr hp).mul_left (‖C0‖ * M))
    have hgt : 0 < n + (N₀ + 1) := by omega
    rw [hcoeff, norm_mul]
    have hbd := hN₀ (n + (N₀ + 1)) (by omega)
    have hnp : ‖((n + (N₀ + 1) : ℕ) : ℂ) ^ (-s - 1)‖ =
        ((n + (N₀ + 1) : ℕ) : ℝ) ^ (-(s.re + 1)) := by
      rw [Complex.norm_natCast_cpow_of_pos hgt]
      congr 1; simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; ring
    rw [hnp] at hbd
    calc ‖C0‖ * ‖(Complex.Gamma ((↑(n + (N₀ + 1)) : ℂ) + a) *
              Complex.Gamma ((↑(n + (N₀ + 1)) : ℂ) + b) *
              Complex.Gamma ((↑(n + (N₀ + 1)) : ℂ) + c)) /
            (Complex.Gamma ((↑(n + (N₀ + 1)) : ℂ) + d) *
              Complex.Gamma ((↑(n + (N₀ + 1)) : ℂ) + e) * ↑(n + (N₀ + 1)).factorial)‖
        ≤ ‖C0‖ * (M * ((n + (N₀ + 1) : ℕ) : ℝ) ^ (-(s.re + 1))) :=
          mul_le_mul_of_nonneg_left hbd (norm_nonneg C0)
      _ = ‖C0‖ * M * ((n + (N₀ + 1) : ℕ) : ℝ) ^ (-(s.re + 1)) := by ring

private lemma thomae_3F2_one_step {a b c d e : ℂ}
    (hc : 0 < c.re) (hdc : 0 < (d - c).re) (hs : 0 < (d + e - a - b - c).re)
    (he : ∀ k : ℕ, e + (k : ℂ) ≠ 0) :
    Hypergeometric.generalized ![a, b, c] ![d, e] 1 =
      Complex.Gamma d * Complex.Gamma (d + e - a - b - c) /
        (Complex.Gamma (d - c) * Complex.Gamma (d + e - a - b)) *
        Hypergeometric.generalized ![e - a, e - b, c] ![e, d + e - a - b] 1 := by
  set s := d + e - a - b - c
  have hcs : c + s = d + e - a - b := by simp only [s]; ring
  have hd_re : 0 < d.re := by
    have : d.re = c.re + (d - c).re := by simp
    linarith
  have hcs_re : 0 < (c + s).re := by
    have : (c + s).re = c.re + s.re := by simp
    linarith
  have hd_ne : ∀ k : ℕ, d + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcs_ne : ∀ k : ℕ, (c + s) + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hgc : Complex.Gamma c ≠ 0 := gamma_ne_zero_of_re_pos hc
  have hgd : Complex.Gamma d ≠ 0 := gamma_ne_zero_of_re_pos hd_re
  have hgdc : Complex.Gamma (d - c) ≠ 0 := gamma_ne_zero_of_re_pos hdc
  have hgs : Complex.Gamma s ≠ 0 := gamma_ne_zero_of_re_pos hs
  have hgcs : Complex.Gamma (c + s) ≠ 0 := gamma_ne_zero_of_re_pos hcs_re
  have hB1 : Complex.betaIntegral c (d - c) ≠ 0 := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div c (d - c) hc hdc, add_sub_cancel]
    exact div_ne_zero (mul_ne_zero hgc hgdc) hgd
  have hB2 : Complex.betaIntegral c s ≠ 0 := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div c s hc hs]
    exact div_ne_zero (mul_ne_zero hgc hgs) hgcs
  have hint_term : ∀ (α β : ℂ), 0 < α.re → 0 < β.re → ∀ n : ℕ,
      ∫ t in Set.Ioo (0 : ℝ) 1,
        ((t : ℂ) ^ (α + (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (β - 1)) =
      Complex.betaIntegral (α + n) β := fun α β hα hβ n ↦ by
    have hαn : 0 < (α + n).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
  have hint_norm_term : ∀ (α β : ℂ), 0 < α.re → 0 < β.re → ∀ n : ℕ,
      ∫ t in Set.Ioo (0 : ℝ) 1,
        ‖(t : ℂ) ^ (α + (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (β - 1)‖ =
      (Complex.betaIntegral (α.re + n : ℝ) (β.re : ℝ)).re := fun α β hα hβ n ↦ by
    have hαn : 0 < ((α.re + n : ℝ) : ℂ).re := by
      simp; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hβ' : 0 < ((β.re : ℝ) : ℂ).re := by simpa using hβ
    have hbi := hint_term ((α.re : ℝ) : ℂ) ((β.re : ℝ) : ℂ) (by simpa using hα) hβ' n
    have hcast : ((α.re : ℝ) : ℂ) + (n : ℂ) = ((α.re + n : ℝ) : ℂ) := by push_cast; ring
    rw [hcast] at hbi
    have hre := congrArg Complex.reCLM hbi
    rw [← ContinuousLinearMap.integral_comp_comm] at hre
    · simp only [Complex.reCLM_apply] at hre
      rw [← hre]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Complex.norm_cpow_eq_rpow_re_of_pos h1t]
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
      have h1 : (t : ℂ) ^ (((α.re + n : ℝ) : ℂ) - 1) = ((t ^ (α.re + n - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow ht0.le]; push_cast; rfl
      have h2 : ((1 - t : ℝ) : ℂ) ^ (((β.re : ℝ) : ℂ) - 1) =
          (((1 - t) ^ (β.re - 1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow h1t.le]; push_cast; rfl
      rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
    · have hconv := Complex.betaIntegral_convergent hαn hβ'
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hconv
      exact hconv.congr_fun (fun t _ ↦ by simp only [Complex.ofReal_sub, Complex.ofReal_one])
        measurableSet_Ioo
  have hswap : ∀ (A B C D E : ℂ),
      0 < C.re → 0 < (D - C).re → 0 < (D + E - A - B - C).re → (∀ k : ℕ, E + (k : ℂ) ≠ 0) →
      Hypergeometric.generalized ![A, B, C] ![D, E] 1 =
        (Complex.betaIntegral C (D - C))⁻¹ *
          ∫ t in Set.Ioo (0 : ℝ) 1,
            (t : ℂ) ^ (C - 1) * ((1 - t : ℝ) : ℂ) ^ (D - C - 1) *
              ordinaryHypergeometric A B E (t : ℂ) := by
    intro A B C D E hC hDC hS hE
    have hD_re : 0 < D.re := by
      have : D.re = C.re + (D - C).re := by simp [Complex.sub_re]
      linarith
    have hBC : Complex.betaIntegral C (D - C) ≠ 0 := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div C (D - C) hC hDC, add_sub_cancel]
      exact div_ne_zero (mul_ne_zero (gamma_ne_zero_of_re_pos hC) (gamma_ne_zero_of_re_pos hDC))
        (gamma_ne_zero_of_re_pos hD_re)
    let f : ℕ → ℝ → ℂ := fun n t ↦
      ordinaryHypergeometricCoefficient A B E n *
        ((t : ℂ) ^ (C + (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (D - C - 1))
    have hf_int : ∀ n : ℕ, IntegrableOn (f n) (Set.Ioo (0 : ℝ) 1) volume := fun n ↦ by
      have hCn : 0 < (C + n).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hconv := Complex.betaIntegral_convergent hCn hDC
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hconv
      exact (hconv.congr_fun (fun t _ ↦ by simp only [Complex.ofReal_sub, Complex.ofReal_one])
        measurableSet_Ioo).const_mul _
    have hf_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖f n t‖) := by
      have hD_real_ne : ∀ k : ℕ, ((D.re : ℝ) : ℂ) + (k : ℂ) ≠ 0 := fun k hk ↦ by
        have hre := congrArg Complex.re hk
        simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h3F2_sum := summable_norm_3F2_one (a := A) (b := B) (c := ((C.re : ℝ) : ℂ))
        (d := ((D.re : ℝ) : ℂ)) (e := E) hD_real_ne hE (by
          have : (((D.re : ℝ) : ℂ) + E - A - B - ((C.re : ℝ) : ℂ)).re = (D + E - A - B - C).re := by
            simp
          linarith)
      have hC_real : 0 < ((C.re : ℝ) : ℂ).re := by simpa using hC
      have hDC_real : 0 < (((D.re : ℝ) : ℂ) - ((C.re : ℝ) : ℂ)).re := by simpa using hDC
      have hB_real : 0 ≤ (Complex.betaIntegral (C.re : ℝ) ((D - C).re : ℝ)).re := by
        have h := hint_norm_term C (D - C) hC hDC 0
        simp only [Nat.cast_zero, add_zero] at h
        rw [← h]; exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _
      refine (h3F2_sum.mul_left (Complex.betaIntegral (C.re : ℝ) ((D - C).re : ℝ)).re).congr
        fun n ↦ ?_
      have hnt := hint_norm_term C (D - C) hC hDC n
      have hfn : (∫ t in Set.Ioo (0 : ℝ) 1, ‖f n t‖) =
          ‖ordinaryHypergeometricCoefficient A B E n‖ *
            (Complex.betaIntegral (C.re + n : ℝ) ((D - C).re : ℝ)).re := by
        simp only [f]
        rw [show (fun t : ℝ ↦ ‖ordinaryHypergeometricCoefficient A B E n *
            ((t : ℂ) ^ (C + (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (D - C - 1))‖) =
            fun t : ℝ ↦ ‖ordinaryHypergeometricCoefficient A B E n‖ *
              ‖(t : ℂ) ^ (C + (n : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (D - C - 1)‖ from
            funext fun _ ↦ norm_mul _ _, integral_const_mul, hnt]
      have hbeta := Complex.betaIntegral_add_nat_left (b := ((C.re : ℝ) : ℂ))
        (c := ((D.re : ℝ) : ℂ)) hC_real hDC_real n
      have hcast1 : ((C.re : ℝ) : ℂ) + (n : ℂ) = ((C.re + n : ℝ) : ℂ) := by push_cast; ring
      have hcast2 : ((D.re : ℝ) : ℂ) - ((C.re : ℝ) : ℂ) = (((D - C).re : ℝ) : ℂ) := by
        simp
      rw [hcast1, hcast2] at hbeta
      have hpos_poch : ∀ (m : ℕ) (x : ℝ), 0 < x →
          ∃ r : ℝ, 0 < r ∧ (ascPochhammer ℂ m).eval (x : ℂ) = (r : ℂ) := fun m x hx ↦ by
        induction m with
        | zero => exact ⟨1, one_pos, by simp⟩
        | succ m ih =>
          rcases ih with ⟨r, hr, hrm⟩
          refine ⟨r * (x + m), mul_pos hr (by linarith [Nat.cast_nonneg (α := ℝ) m]), ?_⟩
          rw [ascPochhammer_succ_eval, hrm]; push_cast; rfl
      rcases hpos_poch n C.re hC with ⟨rC, hrC, hEqC⟩
      rcases hpos_poch n D.re hD_re with ⟨rD, hrD, hEqD⟩
      rw [hEqC, hEqD, ← Complex.ofReal_div] at hbeta
      have hre_beta := congrArg Complex.re hbeta
      rw [Complex.re_ofReal_mul] at hre_beta
      rw [hfn, hre_beta]
      have hcoeff3 : ‖Hypergeometric.generalizedCoeff ![A, B, ((C.re : ℝ) : ℂ)]
            ![((D.re : ℝ) : ℂ), E] 1 n‖ =
          ‖ordinaryHypergeometricCoefficient A B E n‖ * (rC / rD) := by
        rw [Hypergeometric.generalizedCoeff_def, ordinaryHypergeometricCoefficient,
          Fin.prod_univ_three, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, hEqC, hEqD]
        have heq : ((ascPochhammer ℂ n).eval A * (ascPochhammer ℂ n).eval B * (rC : ℂ)) /
              ((n.factorial : ℂ) * ((rD : ℂ) * (ascPochhammer ℂ n).eval E)) =
            ((n.factorial : ℂ)⁻¹ * (ascPochhammer ℂ n).eval A * (ascPochhammer ℂ n).eval B *
              ((ascPochhammer ℂ n).eval E)⁻¹) * ((rC / rD : ℝ) : ℂ) := by
          push_cast; field_simp [hrD.ne']
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hrC.le hrD.le)]
      rw [hcoeff3]; ring
    have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hf_int hf_sum
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∑' n : ℕ, f n t) =
          (t : ℂ) ^ (C - 1) * ((1 - t : ℝ) : ℂ) ^ (D - C - 1) *
            ordinaryHypergeometric A B E (t : ℂ) := by
      intro t ht
      rw [show ordinaryHypergeometric A B E (t : ℂ) =
          ∑' n : ℕ, ordinaryHypergeometricCoefficient A B E n * (t : ℂ) ^ n by
            simpa only [ordinaryHypergeometricCoefficient, smul_eq_mul] using
              congrFun (ordinaryHypergeometric_eq_tsum (𝔸 := ℂ) (a := A) (b := B) (c := E))
                (t : ℂ),
        ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      have hpow : (t : ℂ) ^ (C + (n : ℂ) - 1) = (t : ℂ) ^ (C - 1) * (t : ℂ) ^ n := by
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ ht0]
        congr 1; ring
      simp only [f, hpow]; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ (hpt t ht).symm),
      ← htsum_int, ← tsum_mul_left, Hypergeometric.generalized_def]
    refine tsum_congr fun n ↦ ?_
    have hintn : ∫ t in Set.Ioo (0 : ℝ) 1, f n t =
        ordinaryHypergeometricCoefficient A B E n * Complex.betaIntegral (C + n) (D - C) := by
      simp only [f, integral_const_mul, hint_term C (D - C) hC hDC n]
    rw [hintn, Complex.betaIntegral_add_nat_left hC hDC n,
      Hypergeometric.generalizedCoeff_def, ordinaryHypergeometricCoefficient,
      Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    field_simp [hBC]
  have h1 := hswap a b c d e hc hdc hs he
  have h2 := hswap (e - a) (e - b) c (c + s) e hc (by simpa only [add_sub_cancel_left] using hs)
    (by
      have : ((c + s) + e - (e - a) - (e - b) - c).re = (d - c).re := by
        congr 1; simp only [s]; ring
      linarith) he
  have heq_int :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (c - 1) * ((1 - t : ℝ) : ℂ) ^ (d - c - 1) *
          ordinaryHypergeometric a b e (t : ℂ)) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (c - 1) * ((1 - t : ℝ) : ℂ) ^ ((c + s) - c - 1) *
          ordinaryHypergeometric (e - a) (e - b) e (t : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have htnorm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    have h1t : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
    rw [Complex.ordinaryHypergeometric_euler_transform a b he htnorm]
    have hsub : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, add_sub_cancel_left]
    have hpow : ((1 - t : ℝ) : ℂ) ^ (d - c - 1) * ((1 - t : ℝ) : ℂ) ^ (e - a - b) =
        ((1 - t : ℝ) : ℂ) ^ (s - 1) := by
      rw [← Complex.cpow_add _ _ h1t]; congr 1; simp only [s]; ring
    linear_combination (t : ℂ) ^ (c - 1) *
      ordinaryHypergeometric (e - a) (e - b) e (t : ℂ) * hpow
  rw [h1, heq_int, ← hcs]
  have h2' : ∫ t in Set.Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (c - 1) * ((1 - t : ℝ) : ℂ) ^ (c + s - c - 1) *
        ordinaryHypergeometric (e - a) (e - b) e (t : ℂ) =
      Complex.betaIntegral c s *
        Hypergeometric.generalized ![e - a, e - b, c] ![e, c + s] 1 := by
    have hsym : Hypergeometric.generalized ![e - a, e - b, c] ![c + s, e] 1 =
        Hypergeometric.generalized ![e - a, e - b, c] ![e, c + s] 1 := by
      simp only [Hypergeometric.generalized_def, Hypergeometric.generalizedCoeff_def,
        Fin.prod_univ_two]
      refine tsum_congr fun n ↦ ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hsym, add_sub_cancel_left] at h2
    rw [add_sub_cancel_left, h2, ← mul_assoc, mul_inv_cancel₀ hB2, one_mul]
  rw [h2', ← mul_assoc, Complex.betaIntegral_eq_Gamma_mul_div c (d - c) hc hdc, add_sub_cancel,
    Complex.betaIntegral_eq_Gamma_mul_div c s hc hs]
  field_simp [hgc, hgd, hgdc, hgs, hgcs]

/-- **Thomae's ${}_3F_2(1)$ transformation** (`[Prudnikov-Brychkov-Marichev, 7.4.4.1]`) specialized
at unit third upper parameter $c = 1$:
$${}_3F_2\left(\begin{matrix} a, b, 1 \\ d, e \end{matrix}; 1\right) =
  \frac{\Gamma(d)\Gamma(e)\Gamma(s)}{\Gamma(s + a)\Gamma(s + b)}
  {}_3F_2\left(\begin{matrix} d - 1, e - 1, s \\ s + a, s + b \end{matrix}; 1\right),
  \quad s = d + e - a - b - 1.$$ -/
theorem thomae_3F2_one_at_one {a b d e : ℂ}
    (ha : 0 < a.re) (hda : 0 < (d - a).re) (he1 : 0 < (e - 1).re)
    (hs : 0 < (d + e - a - b - 1).re) :
    Hypergeometric.generalized ![a, b, (1 : ℂ)] ![d, e] 1 =
      Complex.Gamma d * Complex.Gamma e * Complex.Gamma (d + e - a - b - 1) /
        (Complex.Gamma (d + e - b - 1) * Complex.Gamma (d + e - a - 1)) *
        Hypergeometric.generalized ![d - 1, e - 1, d + e - a - b - 1]
          ![d + e - b - 1, d + e - a - 1] 1 := by
  set s := d + e - a - b - 1
  have he_re : 0 < e.re := by
    have : e.re = (e - 1).re + 1 := by simp [Complex.sub_re]
    linarith
  have he_ne : ∀ k : ℕ, e + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have has_re : 0 < (a + s).re := by
    have : (a + s).re = a.re + s.re := by simp [Complex.add_re]
    linarith
  have has_ne : ∀ k : ℕ, (a + s) + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hperm1 : Hypergeometric.generalized ![a, b, (1 : ℂ)] ![d, e] 1 =
      Hypergeometric.generalized ![b, (1 : ℂ), a] ![d, e] 1 := by
    simp only [Hypergeometric.generalized_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_three]
    refine tsum_congr fun n ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hstep1 := thomae_3F2_one_step (a := b) (b := (1 : ℂ)) (c := a) (d := d) (e := e)
    ha hda (by
      have : (d + e - b - 1 - a).re = s.re := by congr 1; simp only [s]; ring
      linarith) he_ne
  have hstep2 := thomae_3F2_one_step (a := e - b) (b := a) (c := e - 1) (d := e)
    (e := d + e - b - 1) he1 (by simp)
    (by
      have : (e + (d + e - b - 1) - (e - b) - a - (e - 1)).re = (d - a).re := by
        congr 1; ring
      linarith)
    (by
      intro k hk
      exact has_ne k (by rw [show a + s = d + e - b - 1 by simp only [s]; ring]; exact hk))
  have hperm2 : Hypergeometric.generalized ![e - b, e - 1, a] ![e, d + e - b - 1] 1 =
      Hypergeometric.generalized ![e - b, a, e - 1] ![e, d + e - b - 1] 1 := by
    simp only [Hypergeometric.generalized_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_three]
    refine tsum_congr fun n ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hperm3 :
      Hypergeometric.generalized
          ![(d + e - b - 1) - (e - b), (d + e - b - 1) - a, e - 1]
          ![d + e - b - 1, e + (d + e - b - 1) - (e - b) - a] 1 =
        Hypergeometric.generalized ![d - 1, e - 1, s] ![d + e - b - 1, d + e - a - 1] 1 := by
    have h1 : (d + e - b - 1) - (e - b) = d - 1 := by ring
    have h2 : (d + e - b - 1) - a = s := by simp only [s]; ring
    have h3 : e + (d + e - b - 1) - (e - b) - a = d + e - a - 1 := by ring
    rw [h1, h2, h3]
    simp only [Hypergeometric.generalized_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_three]
    refine tsum_congr fun n ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hperm1, hstep1, hperm2, hstep2, hperm3]
  have hs_eq : d + e - b - 1 - a = s := by simp only [s]; ring
  have heq1 : e + (d + e - b - 1) - (e - b) - a - (e - 1) = d - a := by ring
  have heq2 : e - (e - 1) = 1 := by ring
  have heq3 : e + (d + e - b - 1) - (e - b) - a = d + e - a - 1 := by ring
  rw [hs_eq, heq1, heq2, heq3, Complex.Gamma_one, one_mul]
  have hgda : Complex.Gamma (d - a) ≠ 0 := gamma_ne_zero_of_re_pos hda
  have hg1 : Complex.Gamma (d + e - b - 1) ≠ 0 := by
    rw [show d + e - b - 1 = a + s by simp only [s]; ring]
    exact gamma_ne_zero_of_re_pos has_re
  have hg2 : Complex.Gamma (d + e - a - 1) ≠ 0 := by
    have hre : 0 < (d + e - a - 1).re := by
      have : (d + e - a - 1).re = (d - a).re + (e - 1).re := by
        simp [Complex.sub_re, Complex.add_re]; ring
      linarith
    exact gamma_ne_zero_of_re_pos hre
  rw [← mul_assoc]
  congr 1
  field_simp [hgda, hg1, hg2]

/-- **Remark (iii)** (`main.tex` line 209): setting $N = a = 1$ in Theorem 2.1 and applying
Thomae's transformation `[Prudnikov-Brychkov-Marichev, 7.4.4.1]` reduces the generating function
to Li's formula for interpolated multiple zeta values (`[Li2022, Theorem 3.1]`):
$$\sum_{k \ge n+s,\; n \ge s \ge 1} X_{1,1,0}^r(k, n, s) u^{k-n-s} v^{n-s} w^{2s-2} =
  \frac{\Gamma(1 - \alpha_1)\Gamma(1 - \alpha_2)\Gamma(1 - v)}
    {\Gamma(2 - v + \beta_1)\Gamma(2 - v + \beta_2)}
  {}_3F_2\left(\begin{matrix} 1 - \alpha_1, 1 - \alpha_2, 1 - v \\
    2 - v + \beta_1, 2 - v + \beta_2 \end{matrix}; 1\right).$$ -/
theorem theorem_2_1_level_one {r u v w α₁ α₂ β₁ β₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (hα_sum : α₁ + α₂ = u + v * r) (hα_prod : α₁ * α₂ = r * (u * v - w ^ 2))
    (hβ_sum : β₁ + β₂ = -u + v * (1 - r)) (hβ_prod : β₁ * β₂ = (r - 1) * (u * v - w ^ 2)) :
    (∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
      sumInterpolatedT₀ 1 1 r t.1.1 t.1.2.1 t.1.2.2 *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)) =
      Complex.Gamma (1 - α₁) * Complex.Gamma (1 - α₂) * Complex.Gamma (1 - v) /
        (Complex.Gamma (2 - v + β₁) * Complex.Gamma (2 - v + β₂)) *
        Hypergeometric.generalized ![1 - α₁, 1 - α₂, 1 - v]
          ![2 - v + β₁, 2 - v + β₂] 1 := by
  have hmain := theorem_2_1 (N := 1) (a := 1) le_rfl le_rfl hu hv hw hα_sum hα_prod hβ_sum hβ_prod
  simp only [Nat.cast_one, div_one] at hmain
  rw [hmain]
  have hα := norm_alpha_lt_half hu hv hw hα_sum hα_prod
  have hβ := norm_beta_lt_half hu hv hw hβ_sum hβ_prod
  have hv_bd : ‖v‖ < 1 / 8 := by
    rw [genRadius_def] at hv
    have hR : (1 : ℝ) ≤ 1 + ‖r‖ := by linarith [norm_nonneg r]
    have hle : (8 * (1 + ‖r‖))⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have h1 : 0 < (1 + β₁).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [neg_le_of_abs_le (Complex.abs_re_le_norm β₁)]
  have h2 : 0 < ((1 - α₁ + 1) - (1 + β₁)).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re]
    linarith [Complex.re_le_norm α₁, Complex.re_le_norm β₁]
  have h3 : 0 < ((1 - α₂ + 1) - 1).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re]
    linarith [Complex.re_le_norm α₂]
  have hs_eq : (1 - α₁ + 1) + (1 - α₂ + 1) - (1 + β₁) - (1 + β₂) - 1 = 1 - v := by
    linear_combination -hα_sum - hβ_sum
  have h4 : 0 < ((1 - α₁ + 1) + (1 - α₂ + 1) - (1 + β₁) - (1 + β₂) - 1).re := by
    rw [hs_eq]; simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm v]
  rw [thomae_3F2_one_at_one h1 h2 h3 h4, hs_eq]
  have heq_a1 : (1 - α₁ + 1) - 1 = 1 - α₁ := by ring
  have heq_a2 : (1 - α₂ + 1) - 1 = 1 - α₂ := by ring
  have heq_b1 : (1 - α₁ + 1) + (1 - α₂ + 1) - (1 + β₂) - 1 = 2 - v + β₁ := by
    linear_combination -hα_sum - hβ_sum
  have heq_b2 : (1 - α₁ + 1) + (1 - α₂ + 1) - (1 + β₁) - 1 = 2 - v + β₂ := by
    linear_combination -hα_sum - hβ_sum
  rw [heq_a1, heq_a2, heq_b1, heq_b2]
  have hne1 : 1 - α₁ ≠ 0 := by simpa using add_mul_sub_ne_zero (N := 1) (a := 1) le_rfl hα.1 0
  have hne2 : 1 - α₂ ≠ 0 := by simpa using add_mul_sub_ne_zero (N := 1) (a := 1) le_rfl hα.2 0
  rw [Complex.Gamma_add_one (1 - α₁) hne1, Complex.Gamma_add_one (1 - α₂) hne2, ← mul_assoc]
  congr 1
  field_simp [hne1, hne2]

end Papers.arxiv_2504_14599
