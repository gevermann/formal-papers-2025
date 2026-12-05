module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Liu, Jinjin Ma, Binjie Chang, Xinhua
   Xiong, "Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums",
   arXiv:2510.02041v1, https://arxiv.org/abs/2510.02041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_02041/README.md.
-/

public import Papers.arxiv_2510_02041.SecondDerivSum
public import Papers.arxiv_2510_02041.VanDerCorputBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dyadic Weyl-van der Corput Exponential Sum Bounds (Lemmas 4.4 and 4.5)

This module formalizes Lemmas 4.4 and 4.5 (`riemann-zeta.tex` lines 479–502) of Liu, Ma, Chang, and
Xiong (`arXiv:2510.02041v1`):

- `Papers.arxiv_2510_02041.lemma4_4`: dyadic van der Corput inner-sum bound (`\label{lemma4.4}`,
  Eq. `\label{21}`).
- `Papers.arxiv_2510_02041.lemma4_5`: second-derivative bound on differenced logarithmic phases
  (`\label{lemma4.5}`, Eq. `\label{22}`).

## Source correspondence

- `riemann-zeta.tex` Section 4.2, Lemma `\label{lemma4.4}` (Eq. `\label{21}`, lines 479–491):
  `lemma4_4`.
- `riemann-zeta.tex` Section 4.2, Lemma `\label{lemma4.5}` (Eq. `\label{22}`, lines 493–502):
  `lemma4_5`.
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset
open scoped Interval

namespace Papers.arxiv_2510_02041

/-! ### Lemma 4.4: Dyadic van der Corput inner-sum bound -/

/-- **Lemma 4.4** (`\label{lemma4.4}`, `\cite[p. 1275]{1}`, Eq. `\label{21}`, lines 479–491):
for `τ > 1`, `q > 0`, `t₂ > 0`, `X > 0`, `1 ≤ L`, `1 ≤ M` with `(L : ℝ) ≤ (τ - 1) * X + 1`,
`(M : ℝ) ≤ q * t₂ ^ (-(1 / 3 : ℝ)) * X`, and `q * t₂ ^ (-(1 / 3 : ℝ)) ≤ 1`,
`max {1, sup_{1 ≤ K ≤ L} ‖∑_{n=N+1}^{N+K} exp(-i t log n)‖}` satisfies Eq. `\label{21}`. -/
theorem lemma4_4 {t τ q t₂ X : ℝ} (hτ : 1 < τ) (hq : 0 < q) (ht₂ : 0 < t₂) (hX : 0 < X)
    (hq_t₂ : q * t₂ ^ (-(1 / 3 : ℝ)) ≤ 1)
    {N L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hL_le : (L : ℝ) ≤ (τ - 1) * X + 1)
    (hM_le : (M : ℝ) ≤ q * t₂ ^ (-(1 / 3 : ℝ)) * X) :
    max 1 (Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
        (fun K ↦ ‖∑ n ∈ Finset.Ioc N (N + K),
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))‖)) ≤
      ((((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ) *
          ((τ - 1) * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ)) +
        ((2 ^ (1 / 2 : ℝ) * (τ * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ)) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
            Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
              (fun K ↦ ‖∑ n ∈ Finset.Ioc N (N + K),
                Complex.exp (-Complex.I * (t : ℂ) *
                  ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖)) ^ (1 / 2 : ℝ) := by
  let f : ℕ → ℝ := fun n ↦ -(t / (2 * Real.pi)) * Real.log (n : ℝ)
  have hexp_f : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (f n : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) := fun n ↦ by
    dsimp [f]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  have h1_le : (1 : ℝ) ≤
      ((((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ) *
          ((τ - 1) * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ)) +
        ((2 ^ (1 / 2 : ℝ) * (τ * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ)) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
            Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
              (fun K ↦ ‖∑ n ∈ Finset.Ioc N (N + K),
                Complex.exp (-Complex.I * (t : ℂ) *
                  ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖)) ^ (1 / 2 : ℝ) := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hsecond_nn : 0 ≤
        ((2 ^ (1 / 2 : ℝ) * (τ * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ)) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
            Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
              (fun K ↦ ‖∑ n ∈ Finset.Ioc N (N + K),
                Complex.exp (-Complex.I * (t : ℂ) *
                  ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖)) ^ (1 / 2 : ℝ) := by
      refine mul_nonneg (by positivity) (Real.rpow_nonneg ?_ _)
      refine Finset.sum_nonneg fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hm_le : (m : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hm.2.le)
      let gm : ℕ → ℝ := fun K ↦ ‖∑ n ∈ Finset.Ioc N (N + K),
        Complex.exp (-Complex.I * (t : ℂ) *
          ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖
      have hsup_nn : 0 ≤ Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩ gm :=
        (norm_nonneg _).trans (Finset.le_sup' gm (Finset.mem_Iic.mpr (Nat.zero_le L)))
      exact mul_nonneg (by linarith) hsup_nn
    have hnum_ge : (M : ℝ) ^ (1 / 2 : ℝ) ≤
        ((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ) *
          ((τ - 1) * X + 1) ^ (1 / 2 : ℝ) := by
      have ha1 : 1 ≤ (τ - 1) * X + 1 := by nlinarith
      have ha2 : (M : ℝ) ≤ (τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X := by nlinarith
      have hb1 : (1 : ℝ) ≤ ((τ - 1) * X + 1) ^ (1 / 2 : ℝ) := Real.one_le_rpow ha1 (by norm_num)
      have hb2 : (M : ℝ) ^ (1 / 2 : ℝ) ≤
          ((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hM_pos.le ha2 (by norm_num)
      calc (M : ℝ) ^ (1 / 2 : ℝ)
          ≤ ((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ) := hb2
        _ ≤ ((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ) *
              ((τ - 1) * X + 1) ^ (1 / 2 : ℝ) :=
            le_mul_of_one_le_right (by positivity) hb1
    have hdiv_ge : (1 : ℝ) ≤
        (((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ) *
          ((τ - 1) * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ) :=
      (one_le_div (Real.rpow_pos_of_pos hM_pos _)).mpr hnum_ge
    linarith
  refine max_le h1_le (Finset.sup'_le _ _ fun K hK ↦ ?_)
  rw [Finset.mem_Icc] at hK
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hK_le : (K : ℝ) ≤ (τ - 1) * X + 1 := (Nat.cast_le.mpr hK.2).trans hL_le
  have hexp_diff : ∀ n m : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((f (n + m) - f n : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ) *
          ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)) := fun n m ↦ by
    have hf_sub : f (n + m) - f n =
        -(t / (2 * Real.pi)) * (Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)) := by
      dsimp [f]; ring
    rw [hf_sub]; congr 1
    set d : ℝ := Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ)
    push_cast; field_simp [Real.pi_ne_zero]
  have h43 := lemma4_3 f N K M hM
  simp_rw [hexp_f, hexp_diff] at h43
  rw [Nat.cast_add] at h43
  set innerSum : ℝ := ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
    Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
      (fun J ↦ ‖∑ n ∈ Finset.Ioc N (N + J),
        Complex.exp (-Complex.I * (t : ℂ) *
          ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖)
  have hinner_nn : 0 ≤ innerSum := by
    dsimp [innerSum]
    refine Finset.sum_nonneg fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hm_le : (m : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hm.2.le)
    let gm : ℕ → ℝ := fun J ↦ ‖∑ n ∈ Finset.Ioc N (N + J),
      Complex.exp (-Complex.I * (t : ℂ) *
        ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖
    have hsup_nn : 0 ≤ Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩ gm :=
      (norm_nonneg _).trans (Finset.le_sup' gm (Finset.mem_Iic.mpr (Nat.zero_le L)))
    exact mul_nonneg (by linarith) hsup_nn
  have hinner_K_nn : 0 ≤ ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
      Finset.sup' (Finset.Iic K) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le K)⟩
        (fun J ↦ ‖∑ n ∈ Finset.Ioc N (N + J),
          Complex.exp (-Complex.I * (t : ℂ) *
            ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖) := by
    refine Finset.sum_nonneg fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hm_le : (m : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hm.2.le)
    let gm : ℕ → ℝ := fun J ↦ ‖∑ n ∈ Finset.Ioc N (N + J),
      Complex.exp (-Complex.I * (t : ℂ) *
        ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖
    have hsup_nn : 0 ≤ Finset.sup' (Finset.Iic K) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le K)⟩ gm :=
      (norm_nonneg _).trans (Finset.le_sup' gm (Finset.mem_Iic.mpr (Nat.zero_le K)))
    exact mul_nonneg (by linarith) hsup_nn
  have hinner_mono : (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
      Finset.sup' (Finset.Iic K) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le K)⟩
        (fun J ↦ ‖∑ n ∈ Finset.Ioc N (N + J),
          Complex.exp (-Complex.I * (t : ℂ) *
            ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖)) ≤ innerSum := by
    dsimp [innerSum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hm_le : (m : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hm.2.le)
    let gm : ℕ → ℝ := fun J ↦ ‖∑ n ∈ Finset.Ioc N (N + J),
      Complex.exp (-Complex.I * (t : ℂ) *
        ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖
    refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun J hJ ↦ ?_) (by linarith)
    rw [Finset.mem_Iic] at hJ
    exact Finset.le_sup' gm (Finset.mem_Iic.mpr (hJ.trans hK.2))
  let A : ℝ := (((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) *
    ((τ - 1) * X + 1)) / (M : ℝ)
  let B : ℝ := (2 * (τ * X + 1) / (M : ℝ)) * innerSum
  have hA_nn : 0 ≤ A := by
    dsimp [A]
    have : 0 ≤ (τ - 1) * X + 1 := by nlinarith
    have : 0 ≤ q * t₂ ^ (-(1 / 3 : ℝ)) * X := by positivity
    positivity
  have hB_nn : 0 ≤ B := by
    dsimp [B]
    have : 0 ≤ τ * X + 1 := by nlinarith
    positivity
  have hsq_le : ‖∑ n ∈ Finset.Ioc N (N + K),
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤ A + B := by
    refine h43.trans ?_
    have hterm1 : ((K : ℝ) + (M : ℝ)) * (K : ℝ) / (M : ℝ) ≤ A := by
      dsimp [A]
      refine div_le_div_of_nonneg_right ?_ hM_pos.le
      have hc1 : (K : ℝ) + (M : ℝ) ≤ (τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X := by linarith
      exact mul_le_mul hc1 hK_le (Nat.cast_nonneg K) (by nlinarith)
    have hterm2 : 2 * ((K : ℝ) + (M : ℝ)) / (M : ℝ) *
        (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
          Finset.sup' (Finset.Iic K) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le K)⟩
            (fun J ↦ ‖∑ n ∈ Finset.Ioc N (N + J),
              Complex.exp (-Complex.I * (t : ℂ) *
                ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖)) ≤ B := by
      dsimp [B]
      have hKM : (K : ℝ) + (M : ℝ) ≤ τ * X + 1 := by
        have h1 : q * t₂ ^ (-(1 / 3 : ℝ)) * X ≤ 1 * X :=
          mul_le_mul_of_nonneg_right hq_t₂ hX.le
        linarith
      have hpref : 2 * ((K : ℝ) + (M : ℝ)) / (M : ℝ) ≤ 2 * (τ * X + 1) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hM_pos.le
      exact mul_le_mul hpref hinner_mono hinner_K_nn (by positivity)
    linarith
  have hsqrt_le : ‖∑ n ∈ Finset.Ioc N (N + K),
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))‖ ≤ Real.sqrt (A + B) := by
    rw [Real.le_sqrt (norm_nonneg _) (add_nonneg hA_nn hB_nn)]
    exact hsq_le
  have hsqrt_sub : Real.sqrt (A + B) ≤ Real.sqrt A + Real.sqrt B := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hA_sq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nn
    have hB_sq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_nn
    have hAB_nn : 0 ≤ Real.sqrt A * Real.sqrt B := by positivity
    nlinarith
  have hA_eq : Real.sqrt A =
      (((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ) *
        ((τ - 1) * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [A]
    have hc1 : 0 ≤ (τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X := by
      have : 0 ≤ (τ - 1) * X + 1 := by nlinarith
      have : 0 ≤ q * t₂ ^ (-(1 / 3 : ℝ)) * X := by positivity
      linarith
    have hc2 : 0 ≤ (τ - 1) * X + 1 := by nlinarith
    rw [Real.sqrt_div (mul_nonneg hc1 hc2), Real.sqrt_mul hc1,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hB_eq : Real.sqrt B =
      ((2 ^ (1 / 2 : ℝ) * (τ * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ)) *
        innerSum ^ (1 / 2 : ℝ) := by
    dsimp [B]
    have hc1 : 0 ≤ τ * X + 1 := by nlinarith
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [← hA_eq, ← hB_eq]
  exact hsqrt_le.trans hsqrt_sub

/-! ### Lemma 4.5: Second-derivative bound on differenced logarithmic phases -/

/-- **Lemma 4.5** (`\label{lemma4.5}`, `\cite[p. 1276]{1}`, Eq. `\label{22}`, lines 493–502):
for `1 < τ`, `0 < t`, `0 < X`, `1 ≤ m` with `(m : ℝ) ≤ X`, and `X < (N + 1 : ℝ)`,
`((N + L : ℕ) : ℝ) ≤ τ * X`, `(L : ℝ) ≤ (τ - 1) * X + 1`,
`max_{K ≤ L} ‖∑_{n=N+1}^{N+K} exp(-i t (log(n + m) - log n))‖` satisfies Eq. `\label{22}`. -/
theorem lemma4_5 {t τ X : ℝ} (hτ : 1 < τ) (ht : 0 < t) (hX : 0 < X)
    {N L m : ℕ} (hm : 1 ≤ m) (hm_le : (m : ℝ) ≤ X)
    (hN_gt : X < ((N + 1 : ℕ) : ℝ))
    (hNL_le : ((N + L : ℕ) : ℝ) ≤ τ * X)
    (hL_le : (L : ℝ) ≤ (τ - 1) * X + 1) :
    Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
        (fun K ↦ ‖∑ n ∈ Finset.Ioc N (N + K),
          Complex.exp (-Complex.I * (t : ℂ) *
            ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖) ≤
      (1 / 5 : ℝ) *
        ((8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
            (Real.pi ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) +
          (8 * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
            (Real.pi ^ (1 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) +
          (8 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
            ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) +
          (15 * (τ - 1) * (m : ℝ) * t) / (Real.pi * X ^ 2) +
          (15 * (m : ℝ) * t) / (Real.pi * X ^ 3) + 15) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let V : ℝ := Real.pi * X ^ 3 / ((m : ℝ) * t)
  let W : ℝ := Real.pi * (τ + 1) ^ 3 * X ^ 3 / ((m : ℝ) * t)
  have hV : 0 < V := by dsimp [V]; positivity
  have hVW : V < W := by
    dsimp [V, W]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hpow : (1 : ℝ) < (τ + 1) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
    have hX3 : 0 < X ^ 3 := pow_pos hX 3
    have h1 : Real.pi * X ^ 3 < Real.pi * ((τ + 1) ^ 3 * X ^ 3) :=
      mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left hX3 hpow) hpi_pos
    linarith
  let g : ℝ → ℝ := fun x ↦ -(t / (2 * Real.pi)) * (Real.log (x + (m : ℝ)) - Real.log x)
  let g' : ℝ → ℝ := fun x ↦ (t / (2 * Real.pi)) * ((m : ℝ) / (x * (x + (m : ℝ))))
  let g'' : ℝ → ℝ := fun x ↦
    -(((m : ℝ) * t * (2 * x + (m : ℝ))) / (2 * Real.pi * x ^ 2 * (x + (m : ℝ)) ^ 2))
  refine Finset.sup'_le _ _ fun K hK ↦ ?_
  rw [Finset.mem_Iic] at hK
  have hexp_g : ∀ n : ℕ,
      Complex.exp (-Complex.I * (t : ℂ) *
        ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (g (n : ℝ) : ℂ)) := fun n ↦ by
    dsimp [g]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  simp_rw [hexp_g]
  have hK_range : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + K : ℕ) : ℝ), X < x ∧ x ≤ τ * X := fun x hx ↦
    ⟨hN_gt.trans_le hx.1, hx.2.trans ((Nat.cast_le.mpr (by omega)).trans hNL_le)⟩
  have hg : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + K : ℕ) : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have hx_pos : 0 < x := hX.trans (hK_range x hx).1
    have hxm_pos : 0 < x + (m : ℝ) := by linarith
    have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (z + (m : ℝ))) (1 / (x + (m : ℝ))) x :=
      (HasDerivAt.comp x (Real.hasDerivAt_log hxm_pos.ne')
        ((hasDerivAt_id x).add_const (m : ℝ))).congr_deriv (by simp [one_div])
    have hd2 : HasDerivAt Real.log (1 / x) x := by
      simpa [one_div] using Real.hasDerivAt_log hx_pos.ne'
    refine ((hd1.sub hd2).const_mul (-(t / (2 * Real.pi)))).congr_deriv ?_
    dsimp [g']; field_simp [Real.pi_ne_zero, hx_pos.ne', hxm_pos.ne']; ring
  have hg' : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + K : ℕ) : ℝ), HasDerivAt g' (g'' x) x := by
    intro x hx
    have hx_pos : 0 < x := hX.trans (hK_range x hx).1
    have hxm_pos : 0 < x + (m : ℝ) := by linarith
    have hd_den : HasDerivAt (fun z : ℝ ↦ z * (z + (m : ℝ))) (2 * x + (m : ℝ)) x := by
      have hm_mul := (hasDerivAt_id x).mul ((hasDerivAt_id x).add_const (m : ℝ))
      simp only [id_eq, one_mul, mul_one] at hm_mul
      exact hm_mul.congr_deriv (by ring)
    have hd_quot : HasDerivAt (fun z : ℝ ↦ (m : ℝ) / (z * (z + (m : ℝ))))
        (-((m : ℝ) * (2 * x + (m : ℝ))) / (x * (x + (m : ℝ))) ^ 2) x := by
      have hq := (hasDerivAt_const x (m : ℝ)).div hd_den (mul_ne_zero hx_pos.ne' hxm_pos.ne')
      refine hq.congr_deriv ?_
      field_simp [hx_pos.ne', hxm_pos.ne']; ring
    refine (hd_quot.const_mul (t / (2 * Real.pi))).congr_deriv ?_
    dsimp [g'']; field_simp [Real.pi_ne_zero, hx_pos.ne', hxm_pos.ne']
  have hg''_cont : ContinuousOn g'' (Icc ((N + 1 : ℕ) : ℝ) ((N + K : ℕ) : ℝ)) := by
    intro x hx
    have hx_pos : 0 < x := hX.trans (hK_range x hx).1
    have hxm_pos : 0 < x + (m : ℝ) := by linarith
    dsimp [g'']
    have hden_ne : 2 * Real.pi * x ^ 2 * (x + (m : ℝ)) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi_pos.ne')
        (pow_ne_zero 2 hx_pos.ne')) (pow_ne_zero 2 hxm_pos.ne')
    exact (((continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).add
      continuousAt_const)).div
      ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
        ((continuousAt_id.add continuousAt_const).pow 2)) hden_ne).neg).continuousWithinAt
  have hg''_lower : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + K : ℕ) : ℝ), 1 / W ≤ |g'' x| := by
    intro x hx
    obtain ⟨hx_gt, hx_le⟩ := hK_range x hx
    have hx_pos : 0 < x := hX.trans hx_gt
    have hxm_pos : 0 < x + (m : ℝ) := by linarith
    have hg''_pos : 0 < ((m : ℝ) * t * (2 * x + (m : ℝ))) /
        (2 * Real.pi * x ^ 2 * (x + (m : ℝ)) ^ 2) := by positivity
    have hg''_neg : g'' x < 0 := by dsimp [g'']; linarith
    rw [abs_of_neg hg''_neg]
    dsimp [W, g'']; simp only [neg_neg]
    rw [one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hxm_le : x + (m : ℝ) ≤ (τ + 1) * X := by linarith
    have hx_le' : x ≤ (τ + 1) * X := by linarith
    have hcub : x * (x + (m : ℝ)) ^ 2 ≤ (τ + 1) ^ 3 * X ^ 3 := by
      calc x * (x + (m : ℝ)) ^ 2
          ≤ ((τ + 1) * X) * ((τ + 1) * X) ^ 2 :=
            mul_le_mul hx_le' (pow_le_pow_left₀ hxm_pos.le hxm_le 2) (sq_nonneg _) (by positivity)
        _ = (τ + 1) ^ 3 * X ^ 3 := by ring
    have h2xm : 2 * x ≤ 2 * x + (m : ℝ) := by linarith
    have hstep1 : Real.pi * (x * (x + (m : ℝ)) ^ 2) ≤ Real.pi * ((τ + 1) ^ 3 * X ^ 3) :=
      mul_le_mul_of_nonneg_left hcub hpi_pos.le
    calc (m : ℝ) * t * (2 * Real.pi * x ^ 2 * (x + (m : ℝ)) ^ 2)
        = (m : ℝ) * t * (2 * x) * (Real.pi * (x * (x + (m : ℝ)) ^ 2)) := by ring
      _ ≤ (m : ℝ) * t * (2 * x + (m : ℝ)) * (Real.pi * ((τ + 1) ^ 3 * X ^ 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2xm (by positivity)) hstep1
            (by positivity) (by positivity)
      _ = (m : ℝ) * t * (2 * x + (m : ℝ)) * (Real.pi * (τ + 1) ^ 3 * X ^ 3) := by ring
  have hg''_upper : ∀ x ∈ Icc ((N + 1 : ℕ) : ℝ) ((N + K : ℕ) : ℝ), |g'' x| ≤ 1 / V := by
    intro x hx
    obtain ⟨hx_gt, _⟩ := hK_range x hx
    have hx_pos : 0 < x := hX.trans hx_gt
    have hxm_pos : 0 < x + (m : ℝ) := by linarith
    have hg''_pos : 0 < ((m : ℝ) * t * (2 * x + (m : ℝ))) /
        (2 * Real.pi * x ^ 2 * (x + (m : ℝ)) ^ 2) := by positivity
    have hg''_neg : g'' x < 0 := by dsimp [g'']; linarith
    rw [abs_of_neg hg''_neg]
    dsimp [V, g'']; simp only [neg_neg]
    rw [one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hX3_le : X ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hX.le hx_gt.le 3
    have hnum : 2 * x + (m : ℝ) ≤ 2 * (x + (m : ℝ)) := by linarith
    have hden : Real.pi * x ^ 3 ≤ Real.pi * x ^ 2 * (x + (m : ℝ)) := by
      have heq : Real.pi * x ^ 2 * (x + (m : ℝ)) - Real.pi * x ^ 3 =
          Real.pi * x ^ 2 * (m : ℝ) := by ring
      have hnn : 0 ≤ Real.pi * x ^ 2 * (m : ℝ) := by positivity
      linarith
    have hstep1 : (m : ℝ) * t * (2 * x + (m : ℝ)) * (Real.pi * X ^ 3) ≤
        (m : ℝ) * t * (2 * (x + (m : ℝ))) * (Real.pi * x ^ 2 * (x + (m : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnum (by positivity))
        ((mul_le_mul_of_nonneg_left hX3_le hpi_pos.le).trans hden)
        (by positivity) (by positivity)
    calc (m : ℝ) * t * (2 * x + (m : ℝ)) * (Real.pi * X ^ 3)
        ≤ (m : ℝ) * t * (2 * (x + (m : ℝ))) * (Real.pi * x ^ 2 * (x + (m : ℝ))) := hstep1
      _ = (m : ℝ) * t * (2 * Real.pi * x ^ 2 * (x + (m : ℝ)) ^ 2) := by ring
  have h41 := lemma4_1 N K hV hVW hg hg' hg''_cont hg''_lower hg''_upper
  refine h41.trans ?_
  have hK_le : (K : ℝ) ≤ (τ - 1) * X + 1 := (Nat.cast_le.mpr hK).trans hL_le
  have hKV : (K : ℝ) / V + 1 ≤ ((τ - 1) * X + 1) / V + 1 :=
    add_le_add (div_le_div_of_nonneg_right hK_le hV.le) le_rfl
  have hW_nn : 0 ≤ 8 * W ^ (1 / 2 : ℝ) + 15 := by positivity
  have hprod_le : (1 / 5 : ℝ) * ((K : ℝ) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) ≤
      (1 / 5 : ℝ) * (((τ - 1) * X + 1) / V + 1) * (8 * W ^ (1 / 2 : ℝ) + 15) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKV (by norm_num)) hW_nn
  refine hprod_le.trans_eq ?_
  have hW_sqrt : W ^ (1 / 2 : ℝ) =
      (Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
        ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := by
    dsimp [W]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hpi_pos.le (by positivity),
      Real.mul_rpow hm_pos.le ht.le,
      ← Real.rpow_natCast (τ + 1) 3, ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast X 3, ← Real.rpow_mul hX.le]
    norm_num
  have hX32 : X ^ (3 / 2 : ℝ) = X * X ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hX, Real.rpow_one]
  have hX_sq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
    rw [← Real.rpow_add hX]; norm_num
  have hpi_sq : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) = Real.pi := by
    rw [← Real.rpow_add hpi_pos]; norm_num
  have hm_sq : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) := by
    rw [← Real.rpow_add hm_pos]; norm_num
  have ht_sq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
    rw [← Real.rpow_add ht]; norm_num
  dsimp [V]
  rw [hW_sqrt]
  have hm12_ne : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have ht12_ne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hX_ne : X ≠ 0 := hX.ne'
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have ht_ne : t ≠ 0 := ht.ne'
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have ht1 : ((τ - 1) * X * (m : ℝ) * t / (Real.pi * X ^ 3)) *
      (8 * (Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
        ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) =
      (8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
        (Real.pi ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity), hX32]
    calc ((τ - 1) * X * (m : ℝ) * t *
            (8 * (Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * (X * X ^ (1 / 2 : ℝ))))) *
          (Real.pi ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ))
        = 8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) * t * X ^ 2 *
            (Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ)) *
            (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
      _ = 8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) * t * X ^ 2 * Real.pi * X := by
            rw [hpi_sq, hX_sq]
      _ = (8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) *
            ((Real.pi * X ^ 3) * ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) := by
            calc 8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) * t * X ^ 2 * Real.pi * X
                = 8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * Real.pi * X ^ 3 * (m : ℝ) * t := by ring
              _ = 8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * Real.pi * X ^ 3 *
                    ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) *
                    (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := by rw [hm_sq, ht_sq]
              _ = (8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) *
                    ((Real.pi * X ^ 3) * ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) := by ring
  have ht2 : ((m : ℝ) * t / (Real.pi * X ^ 3)) *
      (8 * (Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
        ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) =
      (8 * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
        (Real.pi ^ (1 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity), hX32]
    calc ((m : ℝ) * t *
            (8 * (Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * (X * X ^ (1 / 2 : ℝ))))) *
          (Real.pi ^ (1 / 2 : ℝ) * (X * X ^ (1 / 2 : ℝ)))
        = 8 * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) * t * X ^ 2 *
            (Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ)) *
            (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
      _ = 8 * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) * t * X ^ 2 * Real.pi * X := by
            rw [hpi_sq, hX_sq]
      _ = (8 * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) *
            ((Real.pi * X ^ 3) * ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) := by
            calc 8 * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) * t * X ^ 2 * Real.pi * X
                = 8 * (τ + 1) ^ (3 / 2 : ℝ) * Real.pi * X ^ 3 * (m : ℝ) * t := by ring
              _ = 8 * (τ + 1) ^ (3 / 2 : ℝ) * Real.pi * X ^ 3 *
                    ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) *
                    (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := by rw [hm_sq, ht_sq]
              _ = (8 * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) *
                    ((Real.pi * X ^ 3) * ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) := by ring
  have ht4 : 15 * ((τ - 1) * X * (m : ℝ) * t / (Real.pi * X ^ 3)) =
      (15 * (τ - 1) * (m : ℝ) * t) / (Real.pi * X ^ 2) := by
    field_simp [hpi_ne, hX_ne]
  have ht5 : 15 * ((m : ℝ) * t / (Real.pi * X ^ 3)) =
      (15 * (m : ℝ) * t) / (Real.pi * X ^ 3) := by ring
  calc (1 / 5 : ℝ) * (((τ - 1) * X + 1) / (Real.pi * X ^ 3 / ((m : ℝ) * t)) + 1) *
        (8 * ((Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
          ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) + 15)
      = (1 / 5 : ℝ) *
          (((τ - 1) * X * (m : ℝ) * t / (Real.pi * X ^ 3)) *
              (8 * (Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
                ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) +
            ((m : ℝ) * t / (Real.pi * X ^ 3)) *
              (8 * (Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
                ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) +
            (8 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
              ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) +
            15 * ((τ - 1) * X * (m : ℝ) * t / (Real.pi * X ^ 3)) +
            15 * ((m : ℝ) * t / (Real.pi * X ^ 3)) + 15) := by
          field_simp [hpi_ne, hX_ne, hm_ne, ht_ne, hm12_ne, ht12_ne]
          ring
    _ = (1 / 5 : ℝ) *
          ((8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
              (Real.pi ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) +
            (8 * (τ + 1) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
              (Real.pi ^ (1 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) +
            (8 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
              ((m : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) +
            (15 * (τ - 1) * (m : ℝ) * t) / (Real.pi * X ^ 2) +
            (15 * (m : ℝ) * t) / (Real.pi * X ^ 3) + 15) := by
          rw [ht1, ht2, ht4, ht5]

end Papers.arxiv_2510_02041
