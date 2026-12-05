module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Tzu-Chieh Wei, "Estimation
   of Nonlinear Physical Quantities By Measuring Ancillas", arXiv:2502.07571v1,
   https://arxiv.org/abs/2502.07571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07571.PolyApproxBase

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Power and Logarithm Polynomial Approximations for QSVT

This module proves unconditional scalar polynomial approximations for fractional positive powers,
fractional negative powers, and inverse logarithms on `[-1, 1]` under standard Lean axioms,
building on `PolyApproxBase.lean`:

1. `posPowerPoly_exists`: even polynomial of degree `O(κ log(1/ε))` bounded by `1` on `[-1, 1]`
   approximating `x^c / 2` on `[1/(2κ), 1]` (`lemma: positive`).
2. `negPowerPoly_exists`: even polynomial of degree `O(κ log(κ/ε))` bounded by `1` on `[-1, 1]`
   approximating `x^(-c) / (2κ^c)` on `[4/(5κ), 1]` (`lemma: negative`).
3. `lemma_logx_poly`: explicit degree-`⌈β⁻¹ log(1/ε)⌉` polynomial on `[β, 1]` (`lemma: logx`,
   `main.tex:509-516`) and `logInvEvenPoly_exists` (even `[-1, 1]`-bounded QSVT extension for
   Section 4.1).

## Main definitions

- `Papers.«arxiv-2502.07571».posBinomCoeff`
- `Papers.«arxiv-2502.07571».negBinomCoeff`
- `Papers.«arxiv-2502.07571».logTaylorRawPoly`
- `Papers.«arxiv-2502.07571».logTaylorPoly`

## Main results

- `Papers.«arxiv-2502.07571».posPowerPoly_exists`
- `Papers.«arxiv-2502.07571».negPowerPoly_exists`
- `Papers.«arxiv-2502.07571».lemma_logx_poly`
- `Papers.«arxiv-2502.07571».logInvEvenPoly_exists`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Polynomial Finset

/-! ### Part 4: Positive Power Exponent Polynomial (`lemma: positive`) -/

/-- Recursive binomial coefficient `a_k(s)` for `(1 - u)^s = 1 - ∑_{k ≥ 1} a_k(s) u^k` with
`s ∈ (0, 1)`: `a_0 = 1`, `a_1 = s`, `a_{k+1} = ((k - s) / (k + 1)) a_k`. -/
def posBinomCoeff (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => s
  | k + 2 => (((k : ℝ) + 1 - s) / ((k : ℝ) + 2)) * posBinomCoeff s (k + 1)

/-- Positivity of the binomial power-series coefficients `posBinomCoeff s k` for `s ∈ (0, 1)`. -/
theorem posBinomCoeff_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    0 < posBinomCoeff s k := by
  match k with
  | 0 => simp [posBinomCoeff]
  | 1 => simp [posBinomCoeff, hs0]
  | k + 2 =>
    rw [posBinomCoeff]
    have hnum : 0 < (k : ℝ) + 1 - s := by linarith
    exact mul_pos (div_pos hnum (by positivity)) (posBinomCoeff_pos hs0 hs1 (k + 1))

/-- Upper bound `posBinomCoeff s k ≤ s / k` for `s ∈ (0, 1)` and `k ≥ 1`. -/
theorem posBinomCoeff_le_div {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ} (hk : 1 ≤ k) :
    posBinomCoeff s k ≤ s / (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp [posBinomCoeff]
  | succ m hm ih =>
    rcases m with _ | m'
    · omega
    · rw [posBinomCoeff]
      have h1 : ((m' : ℝ) + 1 - s) / ((m' : ℝ) + 2) ≤ ((m' : ℝ) + 1) / ((m' : ℝ) + 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hnum_nn : 0 ≤ ((m' : ℝ) + 1 - s) / ((m' : ℝ) + 2) :=
        div_nonneg (by linarith) (by positivity)
      calc
        (((m' : ℝ) + 1 - s) / ((m' : ℝ) + 2)) * posBinomCoeff s (m' + 1)
            ≤ (((m' : ℝ) + 1 - s) / ((m' : ℝ) + 2)) * (s / ((m' + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left ih hnum_nn
        _ ≤ (((m' : ℝ) + 1) / ((m' : ℝ) + 2)) * (s / ((m' + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = s / ((m' + 1 + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring

/-- Exact truncation tail bound for the binomial series of `(1 - u)^s` (`s ∈ (0, 1)`,
`u ∈ [0, 1]`): `0 ≤ (1 - ∑_{k=1}^K a_k(s) u^k) - (1 - u)^s ≤ u^K`. -/
theorem posBinom_tail_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K : ℕ} (hK : 1 ≤ K)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * u ^ k) - (1 - u) ^ s ∧
      (1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * u ^ k) - (1 - u) ^ s ≤ u ^ K := by
  let S : ℝ → ℝ := fun t ↦ 1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * t ^ k
  have hS_strict : ∀ v : ℝ, 0 ≤ v → v < 1 →
      0 ≤ S v - (1 - v) ^ s ∧ S v - (1 - v) ^ s ≤ v ^ K := by
    intro v hv0 hv1
    let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (-s) * S t
    have htele : ∀ t : ℝ,
        s * S t - (1 - t) * (∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (k : ℝ) * t ^ (k - 1)) =
        ((K : ℝ) - s) * posBinomCoeff s K * t ^ K := by
      intro t
      have hstep : ∀ m ≥ 1,
          posBinomCoeff s (m + 1) * ((m : ℝ) + 1) = ((m : ℝ) - s) * posBinomCoeff s m := by
        intro m hm
        rcases m with _ | m'
        · omega
        · rw [posBinomCoeff]; push_cast; field_simp; ring
      -- Prove by induction on `K ≥ 1`
      dsimp only [S]
      clear g
      induction K, hK using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, mul_one,
          Nat.sub_self, pow_zero, posBinomCoeff]
        ring
      | succ m hm ihm =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        have hrec := hstep m hm
        have hpow : t ^ (m + 1) = t * t ^ m := by rw [pow_succ']
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub]
        push_cast at hrec ⊢
        linear_combination ihm - t ^ m * hrec -
          ((m : ℝ) + 1) * posBinomCoeff s (m + 1) * hpow
    have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) v, HasDerivAt g
        (((K : ℝ) - s) * posBinomCoeff s K * t ^ K * (1 - t) ^ (-s - 1)) t := by
      intro t ht
      have hpos : 0 < 1 - t := by linarith [ht.2, hv1]
      have h1 : HasDerivAt (fun x ↦ (1 - x) ^ (-s)) (s * (1 - t) ^ (-s - 1)) t := by
        have ha : HasDerivAt (fun x ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
        have hb := (Real.hasDerivAt_rpow_const (x := 1 - t) (p := -s) (Or.inl hpos.ne')).comp t ha
        change HasDerivAt (fun x ↦ (1 - x) ^ (-s)) _ t at hb
        convert hb using 1; ring
      have h2 : HasDerivAt S
          (-(∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (k : ℝ) * t ^ (k - 1))) t := by
        have hsum : HasDerivAt (fun x ↦ ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * x ^ k)
            (∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * ((k : ℝ) * t ^ (k - 1))) t :=
          HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k t).const_mul (posBinomCoeff s k)
        convert (hasDerivAt_const t (1 : ℝ)).sub hsum using 1
        simp only [zero_sub]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hprod := h1.mul h2
      convert hprod using 1
      have hrpow_split : (1 - t) ^ (-s) = (1 - t) * (1 - t) ^ (-s - 1) := by
        rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (-s - 1) ≠ 0)]
        ring_nf
      rw [hrpow_split]
      have ht' := htele t
      linear_combination (1 - t) ^ (-s - 1) * ht'.symm
    have hg_cont : ContinuousOn g (Set.Icc 0 v) := by
      refine ContinuousOn.mul ?_ (by fun_prop)
      refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by linarith [ht.2, hv1])
    have hg_mono : MonotoneOn g (Set.Icc 0 v) :=
      monotoneOn_of_hasDerivAt_nonneg hg_cont hg_deriv fun t ht ↦ by
        have hpos : 0 < 1 - t := by linarith [ht.2, hv1]
        have hKs : 0 ≤ (K : ℝ) - s := by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg hKs (posBinomCoeff_pos hs0 hs1 K).le)
          (pow_nonneg ht.1.le K)) (Real.rpow_nonneg hpos.le _)
    have hg0 : g 0 = 1 := by
      simp only [g, S, sub_zero, Real.one_rpow, one_mul]
      have hsum0 : ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (0 : ℝ) ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk1 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp [zero_pow hk1]
      rw [hsum0, sub_zero]
    have h1_le_gv : 1 ≤ g v := by rw [← hg0]; exact hg_mono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    -- Upper bound: `F(t) = g(t) - v^K (1 - t)^(-s)` has `F'(t) ≤ 0` on `(0, v)`!
    let F : ℝ → ℝ := fun t ↦ g t - v ^ K * (1 - t) ^ (-s)
    have hF_anti : AntitoneOn F (Set.Icc 0 v) := by
      refine antitoneOn_of_hasDerivAt_nonpos
        (f' := fun t ↦ (((K : ℝ) - s) * posBinomCoeff s K * t ^ K - s * v ^ K) *
          (1 - t) ^ (-s - 1))
        (hg_cont.sub (continuousOn_const.mul
          (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by linarith [ht.2, hv1]))))
        (fun t ht ↦ ?_)
        (fun t ht ↦ ?_)
      · have hpos : 0 < 1 - t := by linarith [ht.2, hv1]
        have h1 : HasDerivAt (fun x ↦ (1 - x) ^ (-s)) (s * (1 - t) ^ (-s - 1)) t := by
          have ha : HasDerivAt (fun x ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
          have hb := (Real.hasDerivAt_rpow_const (x := 1 - t) (p := -s) (Or.inl hpos.ne')).comp t ha
          change HasDerivAt (fun x ↦ (1 - x) ^ (-s)) _ t at hb
          convert hb using 1; ring
        convert (hg_deriv t ht).sub (h1.const_mul (v ^ K)) using 1; ring
      · have hpos : 0 < 1 - t := by linarith [ht.2, hv1]
        have hcoeff : ((K : ℝ) - s) * posBinomCoeff s K ≤ s := by
          have hle := posBinomCoeff_le_div hs0 hs1 hK
          have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
          have h1 : ((K : ℝ) - s) * posBinomCoeff s K ≤ (K : ℝ) * (s / (K : ℝ)) := by
            have hKs : (K : ℝ) - s ≤ (K : ℝ) := by linarith
            exact mul_le_mul hKs hle (posBinomCoeff_pos hs0 hs1 K).le hKpos.le
          rwa [mul_div_cancel₀ _ hKpos.ne'] at h1
        have hpow : t ^ K ≤ v ^ K := pow_le_pow_left₀ ht.1.le ht.2.le K
        have hnum : ((K : ℝ) - s) * posBinomCoeff s K * t ^ K ≤ s * v ^ K :=
          mul_le_mul hcoeff hpow (pow_nonneg ht.1.le K) hs0.le
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hpos.le _)
    have hFv : F v ≤ F 0 := hF_anti ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    simp only [F, hg0, sub_zero, Real.one_rpow, mul_one] at hFv
    have hpos_v : 0 < 1 - v := by linarith
    have hrpow_cancel : (1 - v) ^ s * (1 - v) ^ (-s) = 1 := by
      rw [← Real.rpow_add hpos_v, add_neg_cancel, Real.rpow_zero]
    have hS_eq : S v = (1 - v) ^ s * g v := by
      simp only [g, ← mul_assoc, hrpow_cancel, one_mul]
    rw [hS_eq]
    refine ⟨?_, ?_⟩
    · have : (1 - v) ^ s * 1 ≤ (1 - v) ^ s * g v :=
        mul_le_mul_of_nonneg_left h1_le_gv (Real.rpow_nonneg hpos_v.le _)
      linarith
    · have hgv : g v - 1 ≤ v ^ K * (1 - v) ^ (-s) := by linarith [pow_nonneg hv0 K]
      calc
        (1 - v) ^ s * g v - (1 - v) ^ s = (1 - v) ^ s * (g v - 1) := by ring
        _ ≤ (1 - v) ^ s * (v ^ K * (1 - v) ^ (-s)) :=
          mul_le_mul_of_nonneg_left hgv (Real.rpow_nonneg hpos_v.le _)
        _ = v ^ K * ((1 - v) ^ s * (1 - v) ^ (-s)) := by ring
        _ = v ^ K := by rw [hrpow_cancel, mul_one]
  rcases lt_or_eq_of_le hu1 with hu_lt | rfl
  · exact hS_strict u hu0 hu_lt
  · -- Continuity at `u = 1`
    have hlim : Filter.Tendsto (fun v : ℝ ↦ S v - (1 - v) ^ s) (nhdsWithin 1 (Set.Iio 1))
        (nhds (S 1 - (1 - 1) ^ s)) := by
      have hcont : ContinuousOn (fun v : ℝ ↦ S v - (1 - v) ^ s) (Set.Iic 1) :=
        ContinuousOn.sub (by fun_prop)
          (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith))
      exact (hcont.continuousWithinAt le_rfl).mono Set.Iio_subset_Iic_self
    have hlim_rhs : Filter.Tendsto (fun v : ℝ ↦ v ^ K) (nhdsWithin 1 (Set.Iio 1))
        (nhds ((1 : ℝ) ^ K)) := (continuous_pow K).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Iio 1)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact le_rfl
    have hev_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun t ht ↦ ⟨ht.1, ht.2⟩⟩
    refine ⟨ge_of_tendsto hlim
        (Filter.mem_of_superset hev_mem fun v hv ↦ (hS_strict v hv.1.le hv.2).1),
      le_of_tendsto_of_tendsto hlim hlim_rhs
        (Filter.mem_of_superset hev_mem fun v hv ↦ (hS_strict v hv.1.le hv.2).2)⟩

/-- **Positive Power Exponent Polynomial (`lemma: positive`)**: for any `c ∈ (0, 1)`, `κ ≥ 1`, and
`ε ∈ (0, 1/2]`, there exists an even real polynomial `P ∈ ℝ[X]` of degree `≤ 2 D` with
`D = ⌈√(K log(16/ε))⌉` and `K = ⌈4 κ² log(8/ε)⌉` (so `deg P = O(κ log(1/ε))`), satisfying
`|P(x)| ≤ 1` for all `x ∈ [-1, 1]` and `|P(x) - x^c / 2| ≤ ε` for all `x ∈ [1/(2κ), 1]`. -/
theorem posPowerPoly_exists {c κ ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hκ : 1 ≤ κ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let K : ℕ := max 1 (Nat.ceil (4 * κ ^ 2 * Real.log (8 / ε)))
    let D : ℕ := Nat.ceil (Real.sqrt ((K : ℝ) * Real.log (16 / ε)))
    ∃ P : ℝ[X],
      P.natDegree ≤ 2 * D ∧
      P.comp (-X) = P ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) ∧
      (∀ x ∈ Set.Icc (1 / (2 * κ)) 1, |P.eval x - x ^ c / 2| ≤ ε) := by
  intro K D
  let s : ℝ := c / 2
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have hK1 : 1 ≤ K := le_max_left _ _
  let P : ℝ[X] := C (1 / 2 : ℝ) * (1 - ∑ k ∈ Finset.Icc 1 K,
    C (posBinomCoeff s k) * chebyshevTruncPoly k D)
  have hsum_coeff : ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k ≤ 1 := by
    have h1 := (posBinom_tail_bound hs0 hs1 hK1 zero_le_one le_rfl).1
    simp only [one_pow, mul_one, sub_self, Real.zero_rpow hs0.ne', sub_zero] at h1
    linarith
  have hD_err : ∀ k ∈ Finset.Icc 1 K, 2 * Real.exp (-((D : ℝ) ^ 2 / (k : ℝ))) ≤ ε / 8 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hlog_pos : 0 ≤ Real.log (16 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    have hD_ge : Real.sqrt ((K : ℝ) * Real.log (16 / ε)) ≤ (D : ℝ) := Nat.le_ceil _
    have hD_sq : (K : ℝ) * Real.log (16 / ε) ≤ (D : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD_ge 2
      rwa [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hlog_pos)] at hsq
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
    have hdiv : Real.log (16 / ε) ≤ (D : ℝ) ^ 2 / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      calc
        Real.log (16 / ε) * (k : ℝ) = (k : ℝ) * Real.log (16 / ε) := mul_comm _ _
        _ ≤ (K : ℝ) * Real.log (16 / ε) := mul_le_mul_of_nonneg_right hk_le hlog_pos
        _ ≤ (D : ℝ) ^ 2 := hD_sq
    calc
      2 * Real.exp (-((D : ℝ) ^ 2 / (k : ℝ)))
          ≤ 2 * Real.exp (-Real.log (16 / ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
      _ = 2 * (16 / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε / 8 := by field_simp [hε0.ne']; ring
  have htrunc_err : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (chebyshevTruncPoly k D).eval x) -
        (1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (1 - x ^ 2) ^ k)| ≤ ε / 8 := by
    intro x hx
    have hrew : (1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (chebyshevTruncPoly k D).eval x) -
        (1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (1 - x ^ 2) ^ k) =
        ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k *
          ((1 - x ^ 2) ^ k - (chebyshevTruncPoly k D).eval x) := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    calc
      |∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k *
          ((1 - x ^ 2) ^ k - (chebyshevTruncPoly k D).eval x)|
          ≤ ∑ k ∈ Finset.Icc 1 K,
              |posBinomCoeff s k * ((1 - x ^ 2) ^ k - (chebyshevTruncPoly k D).eval x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (ε / 8) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [abs_mul, abs_of_pos (posBinomCoeff_pos hs0 hs1 k)]
        exact mul_le_mul_of_nonneg_left
          ((chebyshevTruncPoly_approx (Finset.mem_Icc.mp hk).1 hx).trans (hD_err k hk))
          (posBinomCoeff_pos hs0 hs1 k).le
      _ = (∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k) * (ε / 8) := by rw [Finset.sum_mul]
      _ ≤ 1 * (ε / 8) := mul_le_mul_of_nonneg_right hsum_coeff (by linarith)
      _ = ε / 8 := one_mul _
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (by simp) ?_))
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ ↦
      (natDegree_C_mul_le _ _).trans (chebyshevTruncPoly_natDegree_le k D)⟩
  · simp only [P, mul_comp, C_comp, sub_comp, one_comp, Polynomial.sum_comp]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ by rw [chebyshevTruncPoly_even]
  · intro x hx
    have hu0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hu1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hS_nn : 0 ≤ 1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (1 - x ^ 2) ^ k := by
      have h1 := (posBinom_tail_bound hs0 hs1 hK1 hu0 hu1).1
      have h2 : 0 ≤ (1 - (1 - x ^ 2)) ^ s := Real.rpow_nonneg (by linarith) _
      linarith
    have hS_le : 1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (1 - x ^ 2) ^ k ≤ 1 := by
      have : 0 ≤ ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (1 - x ^ 2) ^ k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (posBinomCoeff_pos hs0 hs1 k).le (pow_nonneg hu0 k)
      linarith
    have hev : P.eval x = (1 / 2 : ℝ) *
        (1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (chebyshevTruncPoly k D).eval x) := by
      simp [P, eval_finsetSum]
    rw [hev]
    have htr := abs_le.mp (htrunc_err x hx)
    rw [abs_le]
    constructor <;> linarith
  · intro x hx
    have hx_pos : 0 < 1 / (2 * κ) := by positivity
    have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hu0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx_Icc.1, hx_Icc.2]
    have hu1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hxc : (1 - (1 - x ^ 2)) ^ s = x ^ c := by
      rw [sub_sub_cancel]
      have hx0 : 0 ≤ x := by linarith [hx.1]
      rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hx0]
      congr 1; dsimp only [s]; ring
    have htail := posBinom_tail_bound hs0 hs1 hK1 hu0 hu1
    rw [hxc] at htail
    have huK : (1 - x ^ 2) ^ K ≤ ε / 8 := by
      have hx_sq : 1 / (4 * κ ^ 2) ≤ x ^ 2 := by
        have h1 : (1 / (2 * κ)) ^ 2 ≤ x ^ 2 :=
          pow_le_pow_left₀ (by positivity) hx.1 2
        have h2 : (1 / (2 * κ)) ^ 2 = 1 / (4 * κ ^ 2) := by ring
        linarith
      have hK_ge : 4 * κ ^ 2 * Real.log (8 / ε) ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hlog_pos : 0 ≤ Real.log (8 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
      have hexp_arg : Real.log (8 / ε) ≤ (K : ℝ) * x ^ 2 := by
        calc
          Real.log (8 / ε) = (4 * κ ^ 2 * Real.log (8 / ε)) * (1 / (4 * κ ^ 2)) := by
            field_simp
          _ ≤ (K : ℝ) * x ^ 2 :=
            mul_le_mul hK_ge hx_sq (by positivity) (Nat.cast_nonneg _)
      calc
        (1 - x ^ 2) ^ K ≤ Real.exp (-((K : ℝ) * x ^ 2)) :=
          one_sub_pow_le_exp (sq_nonneg x) (by nlinarith [hx_Icc.1, hx_Icc.2]) K
        _ ≤ Real.exp (-Real.log (8 / ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = ε / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hε0.ne']
    have hev : P.eval x = (1 / 2 : ℝ) *
        (1 - ∑ k ∈ Finset.Icc 1 K, posBinomCoeff s k * (chebyshevTruncPoly k D).eval x) := by
      simp [P, eval_finsetSum]
    rw [hev]
    have htr := abs_le.mp (htrunc_err x hx_Icc)
    rw [abs_le]
    constructor <;> linarith

/-! ### Part 5: Negative Power Exponent Polynomial (`lemma: negative`) -/

/-- Recursive binomial coefficient `b_k(s)` for `(1 - u)^(-s) = ∑_{k ≥ 0} b_k(s) u^k` with
`s ∈ (0, 1)`: `b_0 = 1`, `b_{k+1} = ((k + s) / (k + 1)) b_k`. -/
def negBinomCoeff (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (((k : ℝ) + s) / ((k : ℝ) + 1)) * negBinomCoeff s k

/-- Positivity of the negative binomial coefficients `negBinomCoeff s k` for `s > 0`. -/
theorem negBinomCoeff_pos {s : ℝ} (hs0 : 0 < s) (k : ℕ) : 0 < negBinomCoeff s k := by
  induction k with
  | zero => simp [negBinomCoeff]
  | succ k ih => rw [negBinomCoeff]; positivity

/-- Upper bound `negBinomCoeff s k ≤ 1` for `s ∈ (0, 1)`. -/
theorem negBinomCoeff_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    negBinomCoeff s k ≤ 1 := by
  induction k with
  | zero => simp [negBinomCoeff]
  | succ k ih =>
    rw [negBinomCoeff]
    have h1 : ((k : ℝ) + s) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (by linarith)

/-- Exact truncation tail bound for the binomial series of `(1 - u)^(-s)` (`s ∈ (0, 1)`,
`u ∈ [0, 1)`): `0 ≤ (1 - u)^(-s) - ∑_{k=0}^K b_k(s) u^k ≤ u^(K+1) / (1 - u)`. -/
theorem negBinom_tail_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (K : ℕ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ (1 - u) ^ (-s) - ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * u ^ k ∧
      (1 - u) ^ (-s) - ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * u ^ k ≤
        u ^ (K + 1) / (1 - u) := by
  let T : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * t ^ k
  let h : ℝ → ℝ := fun t ↦ (1 - t) ^ s * T t
  have hT_deriv : ∀ t : ℝ, HasDerivAt T
      (∑ k ∈ Finset.range K, negBinomCoeff s (k + 1) * ((k : ℝ) + 1) * t ^ k) t := by
    intro t
    have h1 : HasDerivAt T
        (∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * ((k : ℝ) * t ^ (k - 1))) t :=
      HasDerivAt.fun_sum fun k _ ↦ by simpa [mul_assoc] using (hasDerivAt_pow k t).const_mul _
    convert h1 using 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Nat.add_sub_cancel]; push_cast; ring
  have htele : ∀ t : ℝ,
      (1 - t) * (∑ k ∈ Finset.range K, negBinomCoeff s (k + 1) * ((k : ℝ) + 1) * t ^ k) -
        s * T t = -((K : ℝ) + s) * negBinomCoeff s K * t ^ K := by
    intro t
    have hcoeff : ∀ k : ℕ, negBinomCoeff s (k + 1) * ((k : ℝ) + 1) =
        ((k : ℝ) + s) * negBinomCoeff s k := by
      intro k; rw [negBinomCoeff]; field_simp
    dsimp only [T]
    clear h hT_deriv
    induction K with
    | zero => simp [negBinomCoeff]
    | succ m ihm =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1)]
      have hcm := hcoeff m
      have hpow : t ^ (m + 1) = t * t ^ m := by rw [pow_succ']
      push_cast at ihm ⊢
      linear_combination ihm + t ^ m * hcm +
        ((m : ℝ) + 1) * negBinomCoeff s (m + 1) * hpow
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) u, HasDerivAt h
      (-((K : ℝ) + s) * negBinomCoeff s K * t ^ K * (1 - t) ^ (s - 1)) t := by
    intro t ht
    have hpos : 0 < 1 - t := by linarith [ht.2, hu1]
    have h1 : HasDerivAt (fun x ↦ (1 - x) ^ s) (-s * (1 - t) ^ (s - 1)) t := by
      have ha : HasDerivAt (fun x ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb := (Real.hasDerivAt_rpow_const (x := 1 - t) (p := s) (Or.inl hpos.ne')).comp t ha
      change HasDerivAt (fun x ↦ (1 - x) ^ s) _ t at hb
      convert hb using 1; ring
    have hprod := h1.mul (hT_deriv t)
    convert hprod using 1
    have hrpow_split : (1 - t) ^ s = (1 - t) * (1 - t) ^ (s - 1) := by
      rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (s - 1) ≠ 0)]
      ring_nf
    rw [hrpow_split]
    have ht' := htele t
    linear_combination (1 - t) ^ (s - 1) * ht'.symm
  have hh_cont : ContinuousOn h (Set.Icc 0 u) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by linarith [ht.2, hu1])
  have hh_anti : AntitoneOn h (Set.Icc 0 u) :=
    antitoneOn_of_hasDerivAt_nonpos hh_cont hh_deriv fun t ht ↦ by
      have hpos : 0 < 1 - t := by linarith [ht.2, hu1]
      have hnum : 0 ≤ ((K : ℝ) + s) * negBinomCoeff s K * t ^ K * (1 - t) ^ (s - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (negBinomCoeff_pos hs0 K).le)
          (pow_nonneg ht.1.le K)) (Real.rpow_nonneg hpos.le _)
      linarith
  have hh0 : h 0 = 1 := by
    simp only [h, T, sub_zero, Real.one_rpow, one_mul]
    rw [Finset.sum_range_succ']
    simp [negBinomCoeff]
  have hhu_le1 : h u ≤ 1 := by rw [← hh0]; exact hh_anti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  let G : ℝ → ℝ := fun t ↦ h t + (1 - u) ^ (s - 1) * t ^ (K + 1)
  have hG_mono : MonotoneOn G (Set.Icc 0 u) := by
    refine monotoneOn_of_hasDerivAt_nonneg
      (f' := fun t ↦ -((K : ℝ) + s) * negBinomCoeff s K * t ^ K * (1 - t) ^ (s - 1) +
        (1 - u) ^ (s - 1) * (((K : ℝ) + 1) * t ^ K))
      (hh_cont.add (by fun_prop))
      (fun t ht ↦ (hh_deriv t ht).add
        (by simpa [Nat.cast_add] using (hasDerivAt_pow (K + 1) t).const_mul _))
      (fun t ht ↦ ?_)
    have hpos_u : 0 < 1 - u := by linarith
    have hpos_t : 0 < 1 - t := by linarith [ht.2, hu1]
    have hrpow_le : (1 - t) ^ (s - 1) ≤ (1 - u) ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos hpos_u (by linarith [ht.2]) (by linarith)
    have h1 : ((K : ℝ) + s) * negBinomCoeff s K ≤ (K : ℝ) + 1 := by
      calc
        ((K : ℝ) + s) * negBinomCoeff s K ≤ ((K : ℝ) + s) * 1 :=
          mul_le_mul_of_nonneg_left (negBinomCoeff_le_one hs0 hs1 K) (by positivity)
        _ ≤ (K : ℝ) + 1 := by linarith
    have h2 := mul_le_mul h1 hrpow_le (Real.rpow_nonneg hpos_t.le _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg ht.1.le K)
    linarith
  have hG0 : G 0 ≤ G u := hG_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [G, hh0, zero_pow (Nat.succ_ne_zero K), mul_zero, add_zero] at hG0
  have hpos_u : 0 < 1 - u := by linarith
  have hcancel : (1 - u) ^ (-s) * (1 - u) ^ s = 1 := by
    rw [← Real.rpow_add hpos_u, neg_add_cancel, Real.rpow_zero]
  have hdiff : (1 - u) ^ (-s) - T u = (1 - u) ^ (-s) * (1 - h u) := by
    simp only [h]; rw [mul_sub, mul_one, ← mul_assoc, hcancel, one_mul]
  rw [hdiff]
  refine ⟨mul_nonneg (Real.rpow_nonneg hpos_u.le _) (by linarith), ?_⟩
  calc
    (1 - u) ^ (-s) * (1 - h u)
        ≤ (1 - u) ^ (-s) * ((1 - u) ^ (s - 1) * u ^ (K + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hpos_u.le _)
    _ = ((1 - u) ^ (-s) * (1 - u) ^ (s - 1)) * u ^ (K + 1) := by ring
    _ = u ^ (K + 1) / (1 - u) := by
      rw [← Real.rpow_add hpos_u, show -s + (s - 1) = -1 by ring, Real.rpow_neg_one, div_eq_inv_mul]

/-- Sharp derivative-sum bound for the negative binomial series:
`∑_{k=0}^K k b_k(s) u^(k-1) ≤ s (1 - u)^(-s - 1)` for `s ∈ (0, 1)` and `u ∈ [0, 1)`. -/
theorem negBinom_deriv_sum_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (K : ℕ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∑ k ∈ Finset.range (K + 1), (k : ℝ) * negBinomCoeff s k * u ^ (k - 1) ≤
      s * (1 - u) ^ (-s - 1) := by
  have hrew : ∑ k ∈ Finset.range (K + 1), (k : ℝ) * negBinomCoeff s k * u ^ (k - 1) =
      ∑ k ∈ Finset.range K, negBinomCoeff s (k + 1) * ((k : ℝ) + 1) * u ^ k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel]; push_cast; ring
  rw [hrew]
  have htele :
      (1 - u) * (∑ k ∈ Finset.range K, negBinomCoeff s (k + 1) * ((k : ℝ) + 1) * u ^ k) -
        s * (∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * u ^ k) =
      -((K : ℝ) + s) * negBinomCoeff s K * u ^ K := by
    have hcoeff : ∀ k : ℕ, negBinomCoeff s (k + 1) * ((k : ℝ) + 1) =
        ((k : ℝ) + s) * negBinomCoeff s k := by
      intro k; rw [negBinomCoeff]; field_simp
    clear hrew
    induction K with
    | zero => simp [negBinomCoeff]
    | succ m ihm =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1)]
      have hcm := hcoeff m
      have hpow : u ^ (m + 1) = u * u ^ m := by rw [pow_succ']
      push_cast at ihm ⊢
      linear_combination ihm + u ^ m * hcm +
        ((m : ℝ) + 1) * negBinomCoeff s (m + 1) * hpow
  have hpos : 0 < 1 - u := by linarith
  have htail := (negBinom_tail_bound hs0 hs1 K hu0 hu1).1
  have hrhs_nonpos : -((K : ℝ) + s) * negBinomCoeff s K * u ^ K ≤ 0 := by
    have : 0 ≤ ((K : ℝ) + s) * negBinomCoeff s K * u ^ K :=
      mul_nonneg (mul_nonneg (by positivity) (negBinomCoeff_pos hs0 K).le) (pow_nonneg hu0 K)
    linarith
  have hmul : (1 - u) * (∑ k ∈ Finset.range K, negBinomCoeff s (k + 1) * ((k : ℝ) + 1) * u ^ k) ≤
      s * (1 - u) ^ (-s) := by
    have h1 : s * (∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * u ^ k) ≤
        s * (1 - u) ^ (-s) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0.le
    linarith
  have hdiv := (le_div_iff₀' hpos).mpr hmul
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one (1 - u), ← Real.rpow_add hpos]
  ring_nf


private theorem exp_nat_ge_pow_271 (n : ℕ) : ((271 / 100 : ℝ) ^ n) ≤ Real.exp (n : ℝ) := by
  have he1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    ((271 / 100 : ℝ) ^ n) ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) he1 n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private theorem negPowerPoly_deg_bound {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let K : ℕ := max 1 (Nat.ceil (4 * κ ^ 2 * Real.log (40 * κ ^ 2 / ε)))
    let D₁ : ℕ := Nat.ceil (Real.sqrt ((K : ℝ) * Real.log (16 * ((K : ℝ) + 1) / ε)))
    let η : ℝ := ε / (8 * ((K : ℝ) + 2))
    let m : ℕ := Nat.ceil (5 * κ ^ 2)
    let D₀ : ℕ := Nat.ceil (Real.sqrt ((m : ℝ) * Real.log 100))
    let r : ℕ := max 2 (Nat.ceil (20000 * Real.log (1 / η)))
    ((D₀ * r + D₁ : ℕ) : ℝ) ≤ 10 ^ 6 * κ * (Real.log (κ / ε) + 10) := by
  intro K D₁ η m D₀ r
  have hκ_pos : 0 < κ := by linarith
  have hK1 : 1 ≤ K := le_max_left _ _
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by
    dsimp only [η]; rw [div_le_iff₀ (by positivity)]
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hL_nn : 0 ≤ Real.log (κ / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hL_ge : (1 : ℝ) ≤ Real.log (κ / ε) + 10 := by linarith
  have hlog40 : Real.log (40 * κ ^ 2 / ε) ≤ 2 * Real.log (κ / ε) + 4 := by
    have h1 : 40 * κ ^ 2 / ε ≤ Real.exp 4 * (κ / ε) ^ 2 := by
      have he4 : (40 : ℝ) ≤ Real.exp 4 := by
        have h := exp_nat_ge_pow_271 4; norm_num at h; exact le_trans (by norm_num) h
      have hsq : κ ^ 2 / ε ≤ (κ / ε) ^ 2 := by
        rw [div_pow, sq, sq]
        have hle : ε * ε ≤ ε := by nlinarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle
      calc
        40 * κ ^ 2 / ε = 40 * (κ ^ 2 / ε) := by ring
        _ ≤ Real.exp 4 * (κ / ε) ^ 2 := mul_le_mul he4 hsq (by positivity) (Real.exp_pos _).le
    calc
      Real.log (40 * κ ^ 2 / ε) ≤ Real.log (Real.exp 4 * (κ / ε) ^ 2) :=
        Real.log_le_log (by positivity) h1
      _ = 4 + 2 * Real.log (κ / ε) := by
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
        push_cast; ring
      _ = 2 * Real.log (κ / ε) + 4 := by ring
  have hK_le : (K : ℝ) ≤ 10 * κ ^ 2 * (Real.log (κ / ε) + 3) := by
    have hlog40_nn : 0 ≤ Real.log (40 * κ ^ 2 / ε) :=
      Real.log_nonneg (by rw [le_div_iff₀ hε0]; nlinarith)
    have hceil : (Nat.ceil (4 * κ ^ 2 * Real.log (40 * κ ^ 2 / ε)) : ℝ) ≤
        4 * κ ^ 2 * Real.log (40 * κ ^ 2 / ε) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : (K : ℝ) ≤ max 1 (4 * κ ^ 2 * Real.log (40 * κ ^ 2 / ε) + 1) := by
      dsimp only [K]; push_cast; exact max_le_max_left 1 hceil
    refine h1.trans (max_le (by nlinarith) ?_)
    nlinarith
  have hlogK : Real.log ((K : ℝ) + 2) ≤ 3 * Real.log (κ / ε) + 8 := by
    have h1 : (K : ℝ) + 2 ≤ Real.exp 8 * (κ / ε) ^ 3 := by
      have hL_exp : Real.log (κ / ε) + 3 ≤ Real.exp 2 * (κ / ε) := by
        have h1' : Real.log (κ / ε) ≤ κ / ε :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have hke : 2 ≤ κ / ε := by rw [le_div_iff₀ hε0]; linarith
        have he2 : (7 : ℝ) ≤ Real.exp 2 := by
          have h := exp_nat_ge_pow_271 2; norm_num at h; exact le_trans (by norm_num) h
        nlinarith
      have hke_sq : κ ^ 2 ≤ (κ / ε) ^ 2 := by
        refine pow_le_pow_left₀ hκ_pos.le ?_ 2
        rw [le_div_iff₀ hε0]; nlinarith
      have he6 : (12 : ℝ) * Real.exp 2 ≤ Real.exp 8 := by
        have he6' : (12 : ℝ) ≤ Real.exp 6 := by
          have h := exp_nat_ge_pow_271 6; norm_num at h; exact le_trans (by norm_num) h
        calc
          12 * Real.exp 2 ≤ Real.exp 6 * Real.exp 2 :=
            mul_le_mul_of_nonneg_right he6' (Real.exp_pos _).le
          _ = Real.exp 8 := by rw [← Real.exp_add]; norm_num
      have hke_ge1 : (1 : ℝ) ≤ (κ / ε) ^ 3 := one_le_pow₀ (by rw [le_div_iff₀ hε0]; linarith)
      have hprod : 10 * κ ^ 2 * (Real.log (κ / ε) + 3) ≤ 10 * Real.exp 2 * (κ / ε) ^ 3 := by
        have hmul := mul_le_mul hke_sq hL_exp (by linarith) (by positivity)
        have h3 : (κ / ε) ^ 2 * (Real.exp 2 * (κ / ε)) = Real.exp 2 * (κ / ε) ^ 3 := by ring
        nlinarith
      have he2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      nlinarith
    calc
      Real.log ((K : ℝ) + 2) ≤ Real.log (Real.exp 8 * (κ / ε) ^ 3) :=
        Real.log_le_log (by positivity) h1
      _ = 3 * Real.log (κ / ε) + 8 := by
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
        push_cast; ring
  have hlog_inv_η : Real.log (1 / η) ≤ 4 * Real.log (κ / ε) + 11 := by
    have hη_eq : 1 / η = 8 * ((K : ℝ) + 2) * (1 / ε) := by dsimp only [η]; field_simp [hε0.ne']
    rw [hη_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    have hlog8 : Real.log 8 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h := exp_nat_ge_pow_271 3; norm_num at h; exact le_trans (by norm_num) h
    have hlogε : Real.log (1 / ε) ≤ Real.log (κ / ε) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hκ hε0.le)
    linarith
  have hD0_le : (D₀ : ℝ) ≤ 7 * κ := by
    have hm_le : (m : ℝ) ≤ 6 * κ ^ 2 := by
      have h := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 5 * κ ^ 2)).le
      nlinarith
    have hlog100 : Real.log 100 ≤ 5 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h := exp_nat_ge_pow_271 5; norm_num at h; exact le_trans (by norm_num) h
    have hsqrt_le : Real.sqrt ((m : ℝ) * Real.log 100) ≤ 6 * κ := by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 : (m : ℝ) * Real.log 100 ≤ (6 * κ ^ 2) * 5 :=
        mul_le_mul hm_le hlog100 (Real.log_nonneg (by norm_num)) (by positivity)
      nlinarith
    have hceil := (Nat.ceil_lt_add_one (Real.sqrt_nonneg ((m : ℝ) * Real.log 100))).le
    nlinarith
  have hr_le : (r : ℝ) ≤ 90000 * (Real.log (κ / ε) + 10) := by
    have hlog_inv_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
    have hceil := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20000 * Real.log (1 / η))).le
    have h1 : (r : ℝ) ≤ max 2 (20000 * Real.log (1 / η) + 1) := by
      dsimp only [r]; push_cast; exact max_le_max_left 2 hceil
    refine h1.trans (max_le (by linarith) ?_)
    linarith
  have hD1_le : (D₁ : ℝ) ≤ 100 * κ * (Real.log (κ / ε) + 10) := by
    have hlog16 : Real.log (16 * ((K : ℝ) + 1) / ε) ≤ 4 * Real.log (κ / ε) + 12 := by
      have h1 : 16 * ((K : ℝ) + 1) / ε ≤ 16 * ((K : ℝ) + 2) * (1 / ε) := by
        have hεi : 0 ≤ ε⁻¹ := (inv_pos.mpr hε0).le
        rw [div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_right (by linarith) hεi
      calc
        Real.log (16 * ((K : ℝ) + 1) / ε)
            ≤ Real.log (16 * ((K : ℝ) + 2) * (1 / ε)) := Real.log_le_log (by positivity) h1
        _ = Real.log 16 + Real.log ((K : ℝ) + 2) + Real.log (1 / ε) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity)]
        _ ≤ 4 + (3 * Real.log (κ / ε) + 8) + Real.log (κ / ε) := by
          have h16 : Real.log 16 ≤ 4 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have h := exp_nat_ge_pow_271 4; norm_num at h; exact le_trans (by norm_num) h
          have hε' : Real.log (1 / ε) ≤ Real.log (κ / ε) :=
            Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hκ hε0.le)
          linarith
        _ = 4 * Real.log (κ / ε) + 12 := by ring
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have harg_nn : 0 ≤ Real.log (16 * ((K : ℝ) + 1) / ε) :=
      Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    have hsqrt_le : Real.sqrt ((K : ℝ) * Real.log (16 * ((K : ℝ) + 1) / ε)) ≤
        20 * κ * (Real.log (κ / ε) + 10) := by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 := mul_le_mul hK_le hlog16 harg_nn (by positivity)
      nlinarith [sq_nonneg κ, sq_nonneg (Real.log (κ / ε))]
    have hceil := (Nat.ceil_lt_add_one
      (Real.sqrt_nonneg ((K : ℝ) * Real.log (16 * ((K : ℝ) + 1) / ε)))).le
    nlinarith
  push_cast
  have hprod : (D₀ : ℝ) * (r : ℝ) ≤ (7 * κ) * (90000 * (Real.log (κ / ε) + 10)) :=
    mul_le_mul hD0_le hr_le (Nat.cast_nonneg _) (by positivity)
  nlinarith

/-- **Negative Power Exponent Polynomial (`lemma: negative`)**: for any `c ∈ (0, 1)`, `κ ≥ 1`, and
`ε ∈ (0, 1/2]`, there exists an even real polynomial `P ∈ ℝ[X]` of degree `O(κ log(κ/ε))`
(explicitly bounded below) satisfying `|P(x)| ≤ 1` for all `x ∈ [-1, 1]` and
`|P(x) - x^(-c) / (2 κ^c)| ≤ ε` for all `x ∈ [4/(5κ), 1]`. -/
theorem negPowerPoly_exists {c κ ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hκ : 1 ≤ κ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (d : ℕ) (P : ℝ[X]),
      (d : ℝ) ≤ 10 ^ 6 * κ * (Real.log (κ / ε) + 10) ∧
      P.natDegree ≤ 2 * d ∧
      P.comp (-X) = P ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) ∧
      (∀ x ∈ Set.Icc (4 / (5 * κ)) 1, |P.eval x - x ^ (-c) / (2 * κ ^ c)| ≤ ε) := by
  let s : ℝ := c / 2
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have hκ_pos : 0 < κ := by linarith
  have hκc_ge : 1 ≤ κ ^ c := Real.one_le_rpow hκ hc0.le
  -- Truncated Taylor order `K` for `(1 - u)^(-s)` on `[5/(9κ), 1]` (`u ≤ 1 - 25/(81κ²)`)
  let K : ℕ := max 1 (Nat.ceil (4 * κ ^ 2 * Real.log (40 * κ ^ 2 / ε)))
  have hK1 : 1 ≤ K := le_max_left _ _
  let D₁ : ℕ := Nat.ceil (Real.sqrt ((K : ℝ) * Real.log (16 * ((K : ℝ) + 1) / ε)))
  let Tpoly : ℝ[X] := C ((2 * κ ^ c)⁻¹) *
    (1 + ∑ k ∈ Finset.Icc 1 K, C (negBinomCoeff s k) * chebyshevTruncPoly k D₁)
  -- Error of Chebyshev truncation on `[-1, 1]`: `≤ ε / 16`
  have hT_trunc : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |Tpoly.eval x - (2 * κ ^ c)⁻¹ *
        ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * (1 - x ^ 2) ^ k| ≤ ε / 16 := by
    intro x hx
    have hsplit : ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * (1 - x ^ 2) ^ k =
        1 + ∑ k ∈ Finset.Icc 1 K, negBinomCoeff s k * (1 - x ^ 2) ^ k := by
      rw [Finset.sum_range_succ']
      simp only [negBinomCoeff, pow_zero, mul_one, add_comm]
      congr 1
      refine Finset.sum_nbij' (fun k ↦ k + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hk⟩
      · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro k _; omega
      · intro k hk; have := Finset.mem_Icc.mp hk; omega
      · intro k _; rfl
    have hev : Tpoly.eval x = (2 * κ ^ c)⁻¹ *
        (1 + ∑ k ∈ Finset.Icc 1 K, negBinomCoeff s k * (chebyshevTruncPoly k D₁).eval x) := by
      simp [Tpoly, eval_finsetSum]
    rw [hev, hsplit, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    have hsub_eq :
        (1 + ∑ k ∈ Finset.Icc 1 K, negBinomCoeff s k * (chebyshevTruncPoly k D₁).eval x) -
        (1 + ∑ k ∈ Finset.Icc 1 K, negBinomCoeff s k * (1 - x ^ 2) ^ k) =
        -(∑ k ∈ Finset.Icc 1 K, negBinomCoeff s k *
          ((1 - x ^ 2) ^ k - (chebyshevTruncPoly k D₁).eval x)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub_eq, abs_neg]
    have hK_bound : ∀ k ∈ Finset.Icc 1 K,
        2 * Real.exp (-((D₁ : ℝ) ^ 2 / (k : ℝ))) ≤ ε / (8 * ((K : ℝ) + 1)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have harg_ge : (1 : ℝ) ≤ 16 * ((K : ℝ) + 1) / ε := by
        rw [le_div_iff₀ hε0]; linarith
      have hlog_nn : 0 ≤ Real.log (16 * ((K : ℝ) + 1) / ε) := Real.log_nonneg harg_ge
      have hD_sq : (K : ℝ) * Real.log (16 * ((K : ℝ) + 1) / ε) ≤ (D₁ : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (Nat.le_ceil _ : Real.sqrt _ ≤ (D₁ : ℝ)) 2
        rwa [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hlog_nn)] at hsq
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
      have hdiv : Real.log (16 * ((K : ℝ) + 1) / ε) ≤ (D₁ : ℝ) ^ 2 / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        calc
          Real.log (16 * ((K : ℝ) + 1) / ε) * (k : ℝ) =
              (k : ℝ) * Real.log (16 * ((K : ℝ) + 1) / ε) := mul_comm _ _
          _ ≤ (K : ℝ) * Real.log (16 * ((K : ℝ) + 1) / ε) :=
            mul_le_mul_of_nonneg_right hk_le hlog_nn
          _ ≤ (D₁ : ℝ) ^ 2 := hD_sq
      calc
        2 * Real.exp (-((D₁ : ℝ) ^ 2 / (k : ℝ)))
            ≤ 2 * Real.exp (-Real.log (16 * ((K : ℝ) + 1) / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
        _ = 2 * (16 * ((K : ℝ) + 1) / ε)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / (8 * ((K : ℝ) + 1)) := by field_simp [hε0.ne']; ring
    have hsum_le : |∑ k ∈ Finset.Icc 1 K, negBinomCoeff s k *
        ((1 - x ^ 2) ^ k - (chebyshevTruncPoly k D₁).eval x)| ≤ ε / 8 := by
      calc
        |∑ k ∈ Finset.Icc 1 K, negBinomCoeff s k *
            ((1 - x ^ 2) ^ k - (chebyshevTruncPoly k D₁).eval x)|
            ≤ ∑ k ∈ Finset.Icc 1 K,
                |negBinomCoeff s k * ((1 - x ^ 2) ^ k - (chebyshevTruncPoly k D₁).eval x)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 K, (ε / (8 * ((K : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, abs_of_pos (negBinomCoeff_pos hs0 k)]
          calc
            negBinomCoeff s k * |(1 - x ^ 2) ^ k - (chebyshevTruncPoly k D₁).eval x|
                ≤ 1 * (ε / (8 * ((K : ℝ) + 1))) :=
              mul_le_mul (negBinomCoeff_le_one hs0 hs1 k)
                ((chebyshevTruncPoly_approx (Finset.mem_Icc.mp hk).1 hx).trans (hK_bound k hk))
                (abs_nonneg _) zero_le_one
            _ = ε / (8 * ((K : ℝ) + 1)) := one_mul _
        _ = (K : ℝ) * (ε / (8 * ((K : ℝ) + 1))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ ((K : ℝ) + 1) * (ε / (8 * ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 8 := by field_simp
    have hinv_le : (2 * κ ^ c)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact (inv_le_inv₀ (by positivity) two_pos).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)).trans (by linarith)
  -- Global bound `|Tpoly.eval x| ≤ K + 2` on `[-1, 1]`
  have hT_global : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Tpoly.eval x| ≤ (K : ℝ) + 2 := by
    intro x hx
    have hsum_le : |(2 * κ ^ c)⁻¹ *
        ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * (1 - x ^ 2) ^ k| ≤ (K : ℝ) + 1 := by
      have hu0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hu1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      have hnn : 0 ≤ ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * (1 - x ^ 2) ^ k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (negBinomCoeff_pos hs0 k).le (pow_nonneg hu0 k)
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) hnn)]
      have hleK : ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * (1 - x ^ 2) ^ k ≤
          (K : ℝ) + 1 := by
        calc
          ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * (1 - x ^ 2) ^ k
              ≤ ∑ _k ∈ Finset.range (K + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦
              (mul_le_mul (negBinomCoeff_le_one hs0 hs1 k) (pow_le_one₀ hu0 hu1)
                (pow_nonneg hu0 k) zero_le_one).trans (by norm_num)
          _ = (K : ℝ) + 1 := by simp
      have hinv_le : (2 * κ ^ c)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith
      calc
        (2 * κ ^ c)⁻¹ * ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * (1 - x ^ 2) ^ k
            ≤ 1 * ((K : ℝ) + 1) := mul_le_mul hinv_le hleK hnn zero_le_one
        _ = (K : ℝ) + 1 := one_mul _
    have htr := abs_le.mp (hT_trunc x hx)
    have hsg := abs_le.mp hsum_le
    rw [abs_le]; constructor <;> linarith
  -- Accuracy of `Tpoly` on `|x| ≥ 5/(9κ)` (`≤ ε / 5`, and `|Tpoly x| ≤ 9/10 + ε/5 ≤ 1`!)
  have hT_good : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 5 / (9 * κ) ≤ |x| →
      |Tpoly.eval x - |x| ^ (-c) / (2 * κ ^ c)| ≤ ε / 5 := by
    intro x hx hge
    have hx_pos : 0 < |x| := lt_of_lt_of_le (by positivity) hge
    have hu0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hu1 : 1 - x ^ 2 < 1 := by
      have : 0 < x ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hx_pos
      linarith
    have htail := negBinom_tail_bound hs0 hs1 K hu0 hu1
    have hxc : (1 - (1 - x ^ 2)) ^ (-s) = |x| ^ (-c) := by
      rw [sub_sub_cancel, ← sq_abs, show (|x| ^ 2 : ℝ) = |x| ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul hx_pos.le]
      congr 1; dsimp only [s]; ring
    rw [hxc] at htail
    have htail_eps : (1 - x ^ 2) ^ (K + 1) / (1 - (1 - x ^ 2)) ≤ ε / 10 := by
      rw [sub_sub_cancel]
      have hx2_ge : 25 / (81 * κ ^ 2) ≤ x ^ 2 := by
        rw [← sq_abs x, show (25 / (81 * κ ^ 2) : ℝ) = (5 / (9 * κ)) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) hge 2
      have hK_ge : 4 * κ ^ 2 * Real.log (40 * κ ^ 2 / ε) ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hlog_pos : 0 ≤ Real.log (40 * κ ^ 2 / ε) := Real.log_nonneg (by
        rw [le_div_iff₀ hε0]; nlinarith)
      have hexp_arg : Real.log (40 * κ ^ 2 / ε) ≤ ((K + 1 : ℕ) : ℝ) * x ^ 2 := by
        have hK1_ge : 4 * κ ^ 2 * Real.log (40 * κ ^ 2 / ε) ≤ ((K + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        calc
          Real.log (40 * κ ^ 2 / ε)
              ≤ (4 * κ ^ 2 * Real.log (40 * κ ^ 2 / ε)) * (25 / (81 * κ ^ 2)) := by
            have h1 : (4 * κ ^ 2 * Real.log (40 * κ ^ 2 / ε)) * (25 / (81 * κ ^ 2)) =
                (100 / 81 : ℝ) * Real.log (40 * κ ^ 2 / ε) := by field_simp; ring
            rw [h1]; linarith
          _ ≤ ((K + 1 : ℕ) : ℝ) * x ^ 2 :=
            mul_le_mul hK1_ge hx2_ge (by positivity) (Nat.cast_nonneg _)
      calc
        (1 - x ^ 2) ^ (K + 1) / x ^ 2
            ≤ Real.exp (-(((K + 1 : ℕ) : ℝ) * x ^ 2)) / (25 / (81 * κ ^ 2)) :=
          div_le_div₀ (Real.exp_pos _).le (one_sub_pow_le_exp (sq_nonneg x) (by linarith) _)
            (by positivity) hx2_ge
        _ ≤ Real.exp (-Real.log (40 * κ ^ 2 / ε)) / (25 / (81 * κ ^ 2)) :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = (ε / (40 * κ ^ 2)) / (25 / (81 * κ ^ 2)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        _ = (81 / 1000 : ℝ) * ε := by field_simp [hκ_pos.ne']; ring
        _ ≤ ε / 10 := by linarith
    have htr := hT_trunc x hx
    have hinv_le : (2 * κ ^ c)⁻¹ ≤ 1 / 2 := by
      have : 2 ≤ 2 * κ ^ c := by linarith
      rw [one_div]
      exact (inv_le_inv₀ (by positivity) two_pos).mpr this
    have htail_scaled : |(2 * κ ^ c)⁻¹ *
        (∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * (1 - x ^ 2) ^ k) -
        |x| ^ (-c) / (2 * κ ^ c)| ≤ ε / 20 := by
      rw [div_eq_inv_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)),
        abs_sub_comm, abs_of_nonneg htail.1]
      exact (mul_le_mul hinv_le (htail.2.trans htail_eps) htail.1 (by norm_num)).trans
        (by linarith)
    calc
      |Tpoly.eval x - |x| ^ (-c) / (2 * κ ^ c)|
          ≤ |Tpoly.eval x - (2 * κ ^ c)⁻¹ *
              ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * (1 - x ^ 2) ^ k| +
            |(2 * κ ^ c)⁻¹ *
              ∑ k ∈ Finset.range (K + 1), negBinomCoeff s k * (1 - x ^ 2) ^ k -
              |x| ^ (-c) / (2 * κ ^ c)| := abs_sub_le _ _ _
      _ ≤ ε / 16 + ε / 20 := add_le_add htr htail_scaled
      _ ≤ ε / 5 := by linarith
  -- Choose `η = ε / (8 * (K + 2))` and multiply `Tpoly` by `W` from `stepPoly_exists`!
  let η : ℝ := ε / (8 * ((K : ℝ) + 2))
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by
    dsimp only [η]; rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  obtain ⟨W, hW_deg, hW_even, hW_Icc, hW_lo, hW_hi⟩ := stepPoly_exists hκ hη0 hη1
  let P : ℝ[X] := W * Tpoly
  have hT_deg : Tpoly.natDegree ≤ 2 * D₁ := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le (by simp) ?_))
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ ↦ (natDegree_C_mul_le _ _).trans
      (chebyshevTruncPoly_natDegree_le k D₁)⟩
  have hT_even : Tpoly.comp (-X) = Tpoly := by
    simp only [Tpoly, mul_comp, C_comp, add_comp, one_comp, Polynomial.sum_comp]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ by rw [chebyshevTruncPoly_even]
  let m : ℕ := Nat.ceil (5 * κ ^ 2)
  let D₀ : ℕ := Nat.ceil (Real.sqrt ((m : ℝ) * Real.log 100))
  let r : ℕ := max 2 (Nat.ceil (20000 * Real.log (1 / η)))
  let d : ℕ := D₀ * r + D₁
  have hd_bound : (d : ℝ) ≤ 10 ^ 6 * κ * (Real.log (κ / ε) + 10) :=
    negPowerPoly_deg_bound hκ hε0 hε1
  refine ⟨d, P, hd_bound, ?_, ?_, ?_, ?_⟩
  · refine (natDegree_mul_le).trans ?_
    calc
      W.natDegree + Tpoly.natDegree ≤ 2 * D₀ * r + 2 * D₁ := Nat.add_le_add hW_deg hT_deg
      _ = 2 * d := by dsimp only [d]; ring
  · simp only [P, mul_comp, hW_even, hT_even]
  · -- Global bound `|P(x)| ≤ 1` on `[-1, 1]`
    intro x hx
    rw [show P.eval x = W.eval x * Tpoly.eval x from eval_mul]
    by_cases hxlo : |x| ≤ 5 / (9 * κ)
    · rw [abs_mul, abs_of_nonneg (hW_Icc x hx).1]
      calc
        W.eval x * |Tpoly.eval x| ≤ η * ((K : ℝ) + 2) :=
          mul_le_mul (hW_lo x hx hxlo) (hT_global x hx) (abs_nonneg _) hη0.le
        _ = ε / 8 := by dsimp only [η]; field_simp
        _ ≤ 1 := by linarith
    · have hge : 5 / (9 * κ) ≤ |x| := le_of_not_ge hxlo
      have hfgood := hT_good x hx hge
      have hval_le : |x| ^ (-c) / (2 * κ ^ c) ≤ 9 / 10 := by
        have h1 : |x| ^ (-c) ≤ (5 / (9 * κ)) ^ (-c) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
        have h2 : (5 / (9 * κ)) ^ (-c) / (2 * κ ^ c) = (9 / 5 : ℝ) ^ c / 2 := by
          rw [Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) hκ_pos.le,
            Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_neg hκ_pos.le]
          field_simp
          rw [Real.div_rpow (by norm_num) (by norm_num)]
          field_simp
        have h3 : (9 / 5 : ℝ) ^ c ≤ 9 / 5 := by
          calc
            (9 / 5 : ℝ) ^ c ≤ (9 / 5 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1.le
            _ = 9 / 5 := Real.rpow_one _
        calc
          |x| ^ (-c) / (2 * κ ^ c) ≤ (5 / (9 * κ)) ^ (-c) / (2 * κ ^ c) :=
            div_le_div_of_nonneg_right h1 (by positivity)
          _ = (9 / 5 : ℝ) ^ c / 2 := h2
          _ ≤ 9 / 10 := by linarith
      have hT_le : |Tpoly.eval x| ≤ 1 := by
        have h1 := abs_le.mp hfgood
        have hnn : 0 ≤ |x| ^ (-c) / (2 * κ ^ c) := by positivity
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_nonneg (hW_Icc x hx).1]
      exact (mul_le_mul (hW_Icc x hx).2 hT_le (abs_nonneg _) zero_le_one).trans (by norm_num)
  · -- Accuracy `|P(x) - x^(-c) / (2 κ^c)| ≤ ε` on `[4/(5κ), 1]`
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx.2⟩
    have hge_hi : 4 / (5 * κ) ≤ |x| := by rw [abs_of_pos hx_pos]; exact hx.1
    have hge_lo : 5 / (9 * κ) ≤ |x| := by
      have : 5 / (9 * κ) ≤ 4 / (5 * κ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact this.trans hge_hi
    have hT_err := hT_good x hx_Icc hge_lo
    rw [abs_of_pos hx_pos] at hT_err
    have hW_err := hW_hi x hx_Icc hge_hi
    have hsplit : P.eval x - x ^ (-c) / (2 * κ ^ c) =
        (W.eval x - 1) * Tpoly.eval x + (Tpoly.eval x - x ^ (-c) / (2 * κ ^ c)) := by
      rw [show P.eval x = W.eval x * Tpoly.eval x from eval_mul]; ring
    rw [hsplit]
    have h1 : |(W.eval x - 1) * Tpoly.eval x| ≤ ε / 8 := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (by linarith [(hW_Icc x hx_Icc).2])]
      calc
        (1 - W.eval x) * |Tpoly.eval x| ≤ η * ((K : ℝ) + 2) :=
          mul_le_mul hW_err (hT_global x hx_Icc) (abs_nonneg _) hη0.le
        _ = ε / 8 := by dsimp only [η]; field_simp
    calc
      |(W.eval x - 1) * Tpoly.eval x + (Tpoly.eval x - x ^ (-c) / (2 * κ ^ c))|
          ≤ |(W.eval x - 1) * Tpoly.eval x| + |Tpoly.eval x - x ^ (-c) / (2 * κ ^ c)| :=
        abs_add_le _ _
      _ ≤ ε / 8 + ε / 5 := add_le_add h1 hT_err
      _ ≤ ε := by linarith

/-! ### Part 6: Logarithm Approximation (`lemma: logx` and Section 4.1 QSVT) -/

/-- Explicit truncated Taylor polynomial `L_K(1 - X) = ∑_{k=1}^K (1 - X)^k / k` approximating
`log(1/x)` on `(0, 1]`. -/
def logTaylorRawPoly (K : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.Icc 1 K, C ((k : ℝ)⁻¹) * (1 - X) ^ k

/-- Explicit formula for `logTaylorRawPoly K` as a finite sum in the shifted basis `(1 - X) ^ k`. -/
theorem logTaylorRawPoly_eq (K : ℕ) :
    logTaylorRawPoly K = ∑ k ∈ Finset.Icc 1 K, C ((k : ℝ)⁻¹) * (1 - X) ^ k := by
  rw [logTaylorRawPoly]

/-- Normalized logarithm polynomial `P_K(X) = (2 log(1/β))⁻¹ ∑_{k=1}^K (1 - X)^k / k` for
`lemma: logx` (`main.tex:509-516`). -/
def logTaylorPoly (β : ℝ) (K : ℕ) : ℝ[X] :=
  C ((2 * Real.log (1 / β))⁻¹) * logTaylorRawPoly K

/-- Explicit formula for `logTaylorPoly β K`. -/
theorem logTaylorPoly_eq (β : ℝ) (K : ℕ) :
    logTaylorPoly β K = C ((2 * Real.log (1 / β))⁻¹) * logTaylorRawPoly K := by
  rw [logTaylorPoly]

/-- Exact derivative-based tail bound for `L_K(u) = ∑_{k=1}^K u^k / k` against `-log(1 - u)`:
`0 ≤ -log(1 - u) - L_K(u) ≤ u^K * (-log(1 - u))` for all `u ∈ [0, 1)`. -/
theorem logTaylorRawPoly_tail {K : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ -Real.log (1 - u) - ∑ k ∈ Finset.Icc 1 K, u ^ k / (k : ℝ) ∧
      -Real.log (1 - u) - ∑ k ∈ Finset.Icc 1 K, u ^ k / (k : ℝ) ≤
        u ^ K * (-Real.log (1 - u)) := by
  let H : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - ∑ k ∈ Finset.Icc 1 K, t ^ k / (k : ℝ)
  have hH_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) u, HasDerivAt H (t ^ K / (1 - t)) t := by
    intro t ht
    have hpos : 0 < 1 - t := by linarith [ht.2, hu1]
    have hlog : HasDerivAt (fun x ↦ -Real.log (1 - x)) (1 / (1 - t)) t := by
      have ha : HasDerivAt (fun x ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb := ((Real.hasDerivAt_log hpos.ne').comp t ha).neg
      change HasDerivAt (fun x ↦ -Real.log (1 - x)) _ t at hb
      convert hb using 1; field_simp [hpos.ne']
    have hsum : HasDerivAt (fun x ↦ ∑ k ∈ Finset.Icc 1 K, x ^ k / (k : ℝ))
        (∑ k ∈ Finset.range K, t ^ k) t := by
      have h1 : HasDerivAt (fun x ↦ ∑ k ∈ Finset.Icc 1 K, x ^ k / (k : ℝ))
          (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) * t ^ (k - 1)) / (k : ℝ)) t :=
        HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k t).div_const (k : ℝ)
      convert h1 using 1
      refine Finset.sum_nbij' (fun k ↦ k + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hk⟩
      · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro k _; omega
      · intro k hk; have := Finset.mem_Icc.mp hk; omega
      · intro k _
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel, mul_div_cancel_left₀ _ hne]
    convert hlog.sub hsum using 1
    have hgeom : (1 - t) * (∑ k ∈ Finset.range K, t ^ k) = 1 - t ^ K := by
      have := geom_sum_mul_neg t K
      linarith
    field_simp [hpos.ne']
    linarith
  have hH_cont : ContinuousOn H (Set.Icc 0 u) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    exact (ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.2, hu1]).neg
  have hH0 : H 0 = 0 := by
    simp only [H, sub_zero, Real.log_one, neg_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [zero_pow hk0]
  have hmono := monotoneOn_of_hasDerivAt_nonneg hH_cont hH_deriv fun t ht ↦
    div_nonneg (pow_nonneg ht.1.le K) (by linarith [ht.2, hu1])
  have hF_anti : AntitoneOn (fun t ↦ H t - u ^ K * (-Real.log (1 - t))) (Set.Icc 0 u) := by
    refine antitoneOn_of_hasDerivAt_nonpos
      (f' := fun t ↦ (t ^ K - u ^ K) / (1 - t))
      (hH_cont.sub (continuousOn_const.mul
        ((ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.2, hu1]).neg)))
      (fun t ht ↦ ?_)
      (fun t ht ↦ div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (pow_le_pow_left₀ ht.1.le ht.2.le K)) (by linarith [ht.2, hu1]))
    have hpos : 0 < 1 - t := by linarith [ht.2, hu1]
    have hlog : HasDerivAt (fun x ↦ -Real.log (1 - x)) (1 / (1 - t)) t := by
      have ha : HasDerivAt (fun x ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb := ((Real.hasDerivAt_log hpos.ne').comp t ha).neg
      change HasDerivAt (fun x ↦ -Real.log (1 - x)) _ t at hb
      convert hb using 1; field_simp [hpos.ne']
    convert (hH_deriv t ht).sub (hlog.const_mul (u ^ K)) using 1; ring
  have h1 : H 0 ≤ H u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have h2 : H u - u ^ K * (-Real.log (1 - u)) ≤ H 0 - u ^ K * (-Real.log (1 - 0)) :=
    hF_anti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [hH0, sub_zero, Real.log_one, neg_zero, mul_zero, sub_self] at h1 h2
  exact ⟨h1, by linarith⟩

/-- **Logarithm Polynomial Approximation (`lemma: logx`, `main.tex:509-516`)**: for any `β ∈ (0, 1)`
and `ε ∈ (0, 1/2]`, the explicit polynomial `logTaylorPoly β K` of degree
`K = ⌈β⁻¹ log(1/ε)⌉` satisfies `|P(x)| ≤ 1` (in fact `0 ≤ P(x) ≤ 1/2`) and
`|P(x) - log(1/x) / (2 log(1/β))| ≤ ε` for all `x ∈ [β, 1]`. -/
theorem lemma_logx_poly {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let K : ℕ := Nat.ceil (β⁻¹ * Real.log (1 / ε))
    let P : ℝ[X] := logTaylorPoly β K
    P.natDegree ≤ K ∧
    (∀ x ∈ Set.Icc β 1, 0 ≤ P.eval x ∧ P.eval x ≤ 1 / 2) ∧
    (∀ x ∈ Set.Icc β 1, |P.eval x - Real.log (1 / x) / (2 * Real.log (1 / β))| ≤ ε) := by
  intro K P
  have hlogβ : 0 < Real.log (1 / β) := Real.log_pos (by rw [one_lt_div hβ0]; exact hβ1)
  have hdeg : P.natDegree ≤ K := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans ?_)
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hlin : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hpow : ((1 - X : ℝ[X]) ^ k).natDegree ≤ k :=
      (natDegree_pow_le).trans ((Nat.mul_le_mul_left k hlin).trans (by omega))
    exact ((natDegree_C_mul_le _ _).trans hpow).trans hkK
  have heval : ∀ x : ℝ, P.eval x =
      (2 * Real.log (1 / β))⁻¹ * ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ) := by
    intro x
    simp only [P, logTaylorPoly, logTaylorRawPoly, eval_mul, eval_C, eval_finsetSum, eval_pow,
      eval_sub, eval_one, eval_X]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨hdeg, ?_, ?_⟩
  · intro x hx
    rw [heval]
    have hu0 : 0 ≤ 1 - x := by linarith [hx.2]
    have hu1 : 1 - x < 1 := by linarith [hx.1]
    have htail := (logTaylorRawPoly_tail (K := K) hu0 hu1).1
    have hlog_eq : -Real.log (1 - (1 - x)) = Real.log (1 / x) := by
      rw [sub_sub_cancel, one_div, Real.log_inv]
    rw [hlog_eq] at htail
    have hx0 : 0 < x := lt_of_lt_of_le hβ0 hx.1
    have hlog_le : Real.log (1 / x) ≤ Real.log (1 / β) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hβ0 hx.1)
    refine ⟨mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hu0 k) (Nat.cast_nonneg k)), ?_⟩
    calc
      (2 * Real.log (1 / β))⁻¹ * ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ)
          ≤ (2 * Real.log (1 / β))⁻¹ * Real.log (1 / β) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by positivity))
      _ = 1 / 2 := by field_simp [hlogβ.ne']
  · intro x hx
    rw [heval]
    have hu0 : 0 ≤ 1 - x := by linarith [hx.2]
    have hu1 : 1 - x < 1 := by linarith [hx.1]
    have htail := logTaylorRawPoly_tail (K := K) hu0 hu1
    have hlog_eq : -Real.log (1 - (1 - x)) = Real.log (1 / x) := by
      rw [sub_sub_cancel, one_div, Real.log_inv]
    rw [hlog_eq] at htail
    have hx0 : 0 < x := lt_of_lt_of_le hβ0 hx.1
    have hlog_le : Real.log (1 / x) ≤ Real.log (1 / β) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hβ0 hx.1)
    have hpow_le : (1 - x) ^ K ≤ ε := by
      have hK_ge : β⁻¹ * Real.log (1 / ε) ≤ (K : ℝ) := Nat.le_ceil _
      have hlog_pos : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
      have harg : Real.log (1 / ε) ≤ (K : ℝ) * β := by
        have := mul_le_mul_of_nonneg_right hK_ge hβ0.le
        rwa [mul_comm (β⁻¹), mul_assoc, inv_mul_cancel₀ hβ0.ne', mul_one] at this
      calc
        (1 - x) ^ K ≤ (1 - β) ^ K := pow_le_pow_left₀ hu0 (by linarith [hx.1]) K
        _ ≤ Real.exp (-((K : ℝ) * β)) := one_sub_pow_le_exp hβ0.le hβ1.le K
        _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    rw [show Real.log (1 / x) / (2 * Real.log (1 / β)) =
        (2 * Real.log (1 / β))⁻¹ * Real.log (1 / x) by ring,
      ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)),
      abs_sub_comm, abs_of_nonneg htail.1]
    calc
      (2 * Real.log (1 / β))⁻¹ * (Real.log (1 / x) - ∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ))
          ≤ (2 * Real.log (1 / β))⁻¹ * ((1 - x) ^ K * Real.log (1 / x)) :=
        mul_le_mul_of_nonneg_left htail.2 (inv_nonneg.mpr (by positivity))
      _ ≤ (2 * Real.log (1 / β))⁻¹ * (ε * Real.log (1 / β)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hpow_le hlog_le
            (Real.log_nonneg (by rw [one_le_div (by linarith)]; exact hx.2))
            hε0.le) (inv_nonneg.mpr (by positivity))
      _ = ε / 2 := by field_simp [hlogβ.ne']
      _ ≤ ε := by linarith

/-- **Even `[-1, 1]`-bounded QSVT Logarithm Polynomial (Section 4.1)**: for any `β ∈ (0, 1)` and
`ε ∈ (0, 1/2]`, there exists an even real polynomial `P ∈ ℝ[X]` satisfying `|P(x)| ≤ 1` for all
`x ∈ [-1, 1]` and `|P(x) - log(1/x) / (2 log(1/β))| ≤ ε` for all `x ∈ [β, 1]`. -/
theorem logInvEvenPoly_exists {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (d : ℕ) (P : ℝ[X]),
      P.natDegree ≤ 2 * d ∧
      P.comp (-X) = P ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) ∧
      (∀ x ∈ Set.Icc β 1, |P.eval x - Real.log (1 / x) / (2 * Real.log (1 / β))| ≤ ε) := by
  -- Use `log(1/x) = (1/2) log(1/x²) = (1/2) (-log(1 - (1 - x²)))` on `|x| ∈ [β_lo, 1]`
  -- with `β_lo = β^(3/2) < β`, where `log(1/|x|) / (2 log(1/β)) ≤ 3/4` on `[β_lo, 1]`!
  have hlogβ : 0 < Real.log (1 / β) := Real.log_pos (by rw [one_lt_div hβ0]; exact hβ1)
  let βlo : ℝ := β ^ (3 / 2 : ℝ)
  have hβlo_pos : 0 < βlo := Real.rpow_pos_of_pos hβ0 _
  have hβlo_lt : βlo < β := by
    have h1 : β ^ (3 / 2 : ℝ) < β ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt hβ0 hβ1 (by norm_num)
    simpa [βlo] using h1
  let K : ℕ := max 1 (Nat.ceil (βlo ^ (-2 : ℝ) * Real.log (4 / ε)))
  have hK1 : 1 ≤ K := le_max_left _ _
  let cscale : ℝ := (4 * Real.log (1 / β))⁻¹
  let Lpoly : ℝ[X] := C cscale * ∑ k ∈ Finset.Icc 1 K, C ((k : ℝ)⁻¹) * (1 - X ^ 2) ^ k
  have hL_eval : ∀ x : ℝ, Lpoly.eval x =
      cscale * ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ) := by
    intro x
    simp only [Lpoly, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_one, eval_X]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hL_even : Lpoly.comp (-X) = Lpoly := by
    simp only [Lpoly, mul_comp, C_comp, Polynomial.sum_comp, pow_comp, sub_comp, one_comp, X_comp,
      even_two.neg_pow]
  have hL_deg : Lpoly.natDegree ≤ 2 * K := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans ?_)
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have h1 : ((1 - X ^ 2 : ℝ[X]) ^ k).natDegree ≤ 2 * k := by
      refine (natDegree_pow_le).trans ?_
      have hsq : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left k hsq).trans (by omega)
    exact ((natDegree_C_mul_le _ _).trans h1).trans (by omega)
  let M : ℝ := cscale * (K : ℝ) + 1
  have hM_pos : 0 < M := by dsimp only [M, cscale]; positivity
  have hL_global : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Lpoly.eval x| ≤ M := by
    intro x hx
    rw [hL_eval]
    have hu0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hu1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ) :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hu0 k) (Nat.cast_nonneg k)
    rw [abs_of_nonneg (mul_nonneg (by dsimp only [cscale]; positivity) hnn)]
    have hsum_le : ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ) ≤ (K : ℝ) := by
      calc
        ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ)
            ≤ ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          exact (div_le_one (by linarith)).mpr ((pow_le_one₀ hu0 hu1).trans hk1)
        _ = (K : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    have := mul_le_mul_of_nonneg_left hsum_le (by dsimp only [cscale]; positivity : 0 ≤ cscale)
    linarith
  have hL_good : ∀ x ∈ Set.Icc (-1 : ℝ) 1, βlo ≤ |x| →
      0 ≤ Real.log (1 / |x|) / (2 * Real.log (1 / β)) - Lpoly.eval x ∧
        Real.log (1 / |x|) / (2 * Real.log (1 / β)) - Lpoly.eval x ≤ ε / 2 ∧
        0 ≤ Lpoly.eval x ∧ Lpoly.eval x ≤ 3 / 4 := by
    intro x hx hge
    have hx_pos : 0 < |x| := lt_of_lt_of_le hβlo_pos hge
    have hu0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hu1 : 1 - x ^ 2 < 1 := by
      have : 0 < x ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hx_pos
      linarith
    have htail := logTaylorRawPoly_tail (K := K) hu0 hu1
    have hlog2 : -Real.log (1 - (1 - x ^ 2)) = 2 * Real.log (1 / |x|) := by
      rw [sub_sub_cancel, ← sq_abs, Real.log_pow, one_div, Real.log_inv]
      push_cast; ring
    rw [hlog2] at htail
    have hlog_le : Real.log (1 / |x|) ≤ (3 / 2 : ℝ) * Real.log (1 / β) := by
      have h1 : Real.log (1 / |x|) ≤ Real.log (1 / βlo) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hβlo_pos hge)
      have h2 : Real.log (1 / βlo) = (3 / 2 : ℝ) * Real.log (1 / β) := by
        dsimp only [βlo]
        rw [one_div, Real.log_inv, Real.log_rpow hβ0, one_div, Real.log_inv]
        ring
      linarith
    have hpow_le : (1 - x ^ 2) ^ K ≤ ε / 4 := by
      have hK_ge : βlo ^ (-2 : ℝ) * Real.log (4 / ε) ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp only [K]; exact_mod_cast le_max_right 1 _)
      have hlog4 : 0 ≤ Real.log (4 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
      have hsq_ge : βlo ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ hβlo_pos.le hge 2
      have harg : Real.log (4 / ε) ≤ (K : ℝ) * x ^ 2 := by
        calc
          Real.log (4 / ε) = (βlo ^ (-2 : ℝ) * Real.log (4 / ε)) * βlo ^ 2 := by
            rw [Real.rpow_neg hβlo_pos.le, show βlo ^ (2 : ℝ) = βlo ^ 2 by norm_cast]
            field_simp [hβlo_pos.ne']
          _ ≤ (K : ℝ) * x ^ 2 := mul_le_mul hK_ge hsq_ge (sq_nonneg _) (Nat.cast_nonneg _)
      calc
        (1 - x ^ 2) ^ K ≤ Real.exp (-((K : ℝ) * x ^ 2)) :=
          one_sub_pow_le_exp (sq_nonneg x) (by linarith) K
        _ ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = ε / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [hL_eval]
    have hrew : Real.log (1 / |x|) / (2 * Real.log (1 / β)) -
        cscale * ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ) =
        cscale * (2 * Real.log (1 / |x|) - ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ)) := by
      dsimp only [cscale]; field_simp [hlogβ.ne']; ring
    have hnn_sum : 0 ≤ ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ) :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hu0 k) (Nat.cast_nonneg k)
    have hL_nn : 0 ≤ cscale * ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ) :=
      mul_nonneg (by dsimp only [cscale]; positivity) hnn_sum
    have hdiff_nn : 0 ≤ Real.log (1 / |x|) / (2 * Real.log (1 / β)) -
        cscale * ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ) := by
      rw [hrew]; exact mul_nonneg (by dsimp only [cscale]; positivity) htail.1
    have hdiff_le : Real.log (1 / |x|) / (2 * Real.log (1 / β)) -
        cscale * ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ) ≤ ε / 2 := by
      rw [hrew]
      have hlogx_nn : 0 ≤ Real.log (1 / |x|) :=
        Real.log_nonneg (by rw [one_le_div hx_pos]; exact abs_le.mpr hx)
      calc
        cscale * (2 * Real.log (1 / |x|) - ∑ k ∈ Finset.Icc 1 K, (1 - x ^ 2) ^ k / (k : ℝ))
            ≤ cscale * ((1 - x ^ 2) ^ K * (2 * Real.log (1 / |x|))) :=
          mul_le_mul_of_nonneg_left htail.2 (by dsimp only [cscale]; positivity)
        _ ≤ cscale * ((ε / 4) * (3 * Real.log (1 / β))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_le (by linarith) (by linarith) (by linarith))
            (by dsimp only [cscale]; positivity)
        _ = (3 / 16 : ℝ) * ε := by dsimp only [cscale]; field_simp [hlogβ.ne']; ring
        _ ≤ ε / 2 := by linarith
    have hval_le : Real.log (1 / |x|) / (2 * Real.log (1 / β)) ≤ 3 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact ⟨hdiff_nn, hdiff_le, hL_nn, by linarith⟩
  -- Apply `binomialMajorityPoly r k₀` directly to `u = X^2`, separating `βlo^2` and `β^2`!
  let δ : ℝ := (β ^ 2 - βlo ^ 2) / 2
  have hδ_pos : 0 < δ := by
    have : βlo ^ 2 < β ^ 2 := by nlinarith
    dsimp only [δ]; linarith
  let mid : ℝ := (β ^ 2 + βlo ^ 2) / 2
  have hmid0 : 0 ≤ mid := by dsimp only [mid]; positivity
  have hmid1 : mid ≤ 1 := by
    have h1 : β ^ 2 ≤ 1 := by nlinarith
    have h2 : βlo ^ 2 ≤ 1 := by nlinarith
    dsimp only [mid]; linarith
  let η : ℝ := ε / (4 * M)
  have hη0 : 0 < η := by positivity
  let r : ℕ := max 2 (Nat.ceil (4 * Real.log (1 / η) / δ ^ 2))
  let k₀ : ℕ := Nat.ceil (mid * (r : ℝ))
  have hk₀_le : k₀ ≤ r := by
    refine Nat.ceil_le.mpr ?_
    exact mul_le_of_le_one_left (Nat.cast_nonneg r) hmid1
  let W : ℝ[X] := (binomialMajorityPoly r k₀).comp (X ^ 2)
  let P : ℝ[X] := W * Lpoly
  have hW_deg : W.natDegree ≤ 2 * r := by
    refine (natDegree_comp_le).trans ?_
    have h1 : (X ^ 2 : ℝ[X]).natDegree = 2 := natDegree_X_pow 2
    rw [h1]
    exact (Nat.mul_le_mul_right 2 (binomialMajorityPoly_natDegree_le r k₀)).trans (by omega)
  have hW_even : W.comp (-X) = W := by
    simp only [W, Polynomial.comp_assoc, pow_comp, X_comp, even_two.neg_pow]
  have hW_Icc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ W.eval x ∧ W.eval x ≤ 1 := by
    intro x hx
    rw [show W.eval x = (binomialMajorityPoly r k₀).eval (x ^ 2) by simp [W, eval_comp]]
    exact binomialMajorityPoly_mem_Icc r k₀ ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
  have hr_ge : 4 * Real.log (1 / η) / δ ^ 2 ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hW_lo : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |x| ≤ βlo → W.eval x ≤ η := by
    intro x hx hle
    rw [show W.eval x = (binomialMajorityPoly r k₀).eval (x ^ 2) by simp [W, eval_comp]]
    have hsq : x ^ 2 ≤ βlo ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hle 2
    have hgap : δ ≤ mid - x ^ 2 := by dsimp only [δ, mid]; linarith
    have hb := binomialMajorityPoly_le_exp (r := r) (k₀ := k₀) (u := x ^ 2) (p := mid)
      (sq_nonneg x) (by linarith) hmid1 (Nat.le_ceil _)
    refine hb.trans ?_
    have hsq_gap : δ ^ 2 ≤ (mid - x ^ 2) ^ 2 := pow_le_pow_left₀ hδ_pos.le hgap 2
    have harg : Real.log (1 / η) ≤ (r : ℝ) * (mid - x ^ 2) ^ 2 / 4 := by
      have h1 : 4 * Real.log (1 / η) ≤ (r : ℝ) * δ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hr_ge
      have h2 : (r : ℝ) * δ ^ 2 ≤ (r : ℝ) * (mid - x ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_gap (Nat.cast_nonneg r)
      linarith
    calc
      Real.exp (-((r : ℝ) * (mid - x ^ 2) ^ 2 / 4))
          ≤ Real.exp (-Real.log (1 / η)) := Real.exp_le_exp.mpr (by linarith)
      _ = η := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have hW_hi : ∀ x ∈ Set.Icc (-1 : ℝ) 1, β ≤ |x| → 1 - W.eval x ≤ η := by
    intro x hx hge
    rw [show W.eval x = (binomialMajorityPoly r k₀).eval (x ^ 2) by simp [W, eval_comp]]
    have hsq : β ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hβ0.le hge 2
    have hgap : δ ≤ x ^ 2 - mid := by dsimp only [δ, mid]; linarith
    have hk₀_ub : (k₀ : ℝ) ≤ mid * (r : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hmid0 (Nat.cast_nonneg r))).le
    have hb := one_sub_binomialMajorityPoly_le_exp (r := r) (k₀ := k₀) (u := x ^ 2) (q := mid)
      hmid0 (by linarith) (by nlinarith [hx.1, hx.2]) hk₀_ub (hk₀_le.trans (Nat.le_succ r))
    refine hb.trans ?_
    have hsq_gap : δ ^ 2 ≤ (x ^ 2 - mid) ^ 2 := pow_le_pow_left₀ hδ_pos.le hgap 2
    have harg : Real.log (1 / η) ≤ (r : ℝ) * (x ^ 2 - mid) ^ 2 / 4 := by
      have h1 : 4 * Real.log (1 / η) ≤ (r : ℝ) * δ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hr_ge
      have h2 : (r : ℝ) * δ ^ 2 ≤ (r : ℝ) * (x ^ 2 - mid) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_gap (Nat.cast_nonneg r)
      linarith
    calc
      Real.exp (-((r : ℝ) * (x ^ 2 - mid) ^ 2 / 4))
          ≤ Real.exp (-Real.log (1 / η)) := Real.exp_le_exp.mpr (by linarith)
      _ = η := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  refine ⟨r + K, P, ?_, ?_, ?_, ?_⟩
  · refine (natDegree_mul_le).trans ?_
    have := Nat.add_le_add hW_deg hL_deg
    omega
  · simp only [P, mul_comp, hW_even, hL_even]
  · intro x hx
    rw [show P.eval x = W.eval x * Lpoly.eval x from eval_mul]
    by_cases hxlo : |x| ≤ βlo
    · rw [abs_mul, abs_of_nonneg (hW_Icc x hx).1]
      calc
        W.eval x * |Lpoly.eval x| ≤ η * M :=
          mul_le_mul (hW_lo x hx hxlo) (hL_global x hx) (abs_nonneg _) hη0.le
        _ = ε / 4 := by dsimp only [η]; field_simp [hM_pos.ne']
        _ ≤ 1 := by linarith
    · have hgood := hL_good x hx (le_of_not_ge hxlo)
      have hL1 : Lpoly.eval x ≤ 1 := by linarith [hgood.2.2.2]
      rw [abs_mul, abs_of_nonneg (hW_Icc x hx).1, abs_of_nonneg hgood.2.2.1]
      exact (mul_le_mul (hW_Icc x hx).2 hL1 hgood.2.2.1 zero_le_one).trans (by norm_num)
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hβ0 hx.1
    have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx.2⟩
    have hge_hi : β ≤ |x| := by rw [abs_of_pos hx_pos]; exact hx.1
    have hge_lo : βlo ≤ |x| := hβlo_lt.le.trans hge_hi
    have hgood := hL_good x hx_Icc hge_lo
    rw [abs_of_pos hx_pos] at hgood
    have hsplit : P.eval x - Real.log (1 / x) / (2 * Real.log (1 / β)) =
        (W.eval x - 1) * Lpoly.eval x +
          (Lpoly.eval x - Real.log (1 / x) / (2 * Real.log (1 / β))) := by
      rw [show P.eval x = W.eval x * Lpoly.eval x from eval_mul]; ring
    rw [hsplit]
    have h1 : |(W.eval x - 1) * Lpoly.eval x| ≤ ε / 4 := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (by linarith [(hW_Icc x hx_Icc).2])]
      calc
        (1 - W.eval x) * |Lpoly.eval x| ≤ η * M :=
          mul_le_mul (hW_hi x hx_Icc hge_hi) (hL_global x hx_Icc) (abs_nonneg _) hη0.le
        _ = ε / 4 := by dsimp only [η]; field_simp [hM_pos.ne']
    have h2 : |Lpoly.eval x - Real.log (1 / x) / (2 * Real.log (1 / β))| ≤ ε / 2 := by
      rw [abs_sub_comm, abs_of_nonneg hgood.1]; exact hgood.2.1
    calc
      |(W.eval x - 1) * Lpoly.eval x +
          (Lpoly.eval x - Real.log (1 / x) / (2 * Real.log (1 / β)))|
          ≤ |(W.eval x - 1) * Lpoly.eval x| +
            |Lpoly.eval x - Real.log (1 / x) / (2 * Real.log (1 / β))| := abs_add_le _ _
      _ ≤ ε / 4 + ε / 2 := add_le_add h1 h2
      _ ≤ ε := by linarith

end Papers.arxiv_2502_07571
