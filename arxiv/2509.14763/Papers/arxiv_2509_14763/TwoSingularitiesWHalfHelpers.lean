module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesDefectCore

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Half-Integer Weight Convolution and WKB Kernel Bounds (`arXiv:2509.14763`, Section 5)

Proves reusable `tsWHalf` Taylor convolution and conjugate-pole partial-fraction lemmas and
deduces the fixed-`m` half-integer Darboux decay bounds `exists_tsJtilde_mul_pow_whalf_bound`
(`m ≥ 2`) via pure algebraic power-series
identities without contour integration.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Reusable `tsWHalf` Taylor convolution and conjugate-pole helpers -/

/-- Degree-1 polynomial Taylor convolution bound preserving `1 / √(r + 1)` decay. -/
theorem taylorCoeff_deg1_mul_sqrt_bound {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (c₀ c₁ : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg_bd : ∀ k : ℕ, ‖tsTaylorCoeff g k‖ ≤ C / (Real.sqrt ((k : ℝ) + 1) * R ^ k)) (r : ℕ) :
    ‖tsTaylorCoeff (fun z ↦ (c₀ + c₁ * z) * g z) r‖ ≤
      ((‖c₀‖ + 2 * ‖c₁‖ * R) * C) / (Real.sqrt ((r : ℝ) + 1) * R ^ r) := by
  have hzg : AnalyticAt ℂ (fun z ↦ z * g z) 0 := analyticAt_id.mul hg
  have hf1 : AnalyticAt ℂ (fun z ↦ c₀ * g z) 0 := analyticAt_const.mul hg
  have hf2 : AnalyticAt ℂ (fun z ↦ c₁ * (z * g z)) 0 := analyticAt_const.mul hzg
  have heq : (fun z ↦ (c₀ + c₁ * z) * g z) = fun z ↦ c₀ * g z + c₁ * (z * g z) := by
    ext z; ring
  rw [heq, tsTaylorCoeff_add hf1 hf2 r, tsTaylorCoeff_const_mul _ hg r,
    tsTaylorCoeff_const_mul _ hzg r]
  rcases r with _ | n
  · simp only [Nat.cast_zero, zero_add, Real.sqrt_one, pow_zero, mul_one, div_one,
      tsTaylorCoeff_zero_idx, zero_mul, mul_zero, add_zero, norm_mul]
    have h0 := hg_bd 0
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, pow_zero, mul_one, div_one,
      tsTaylorCoeff_zero_idx] at h0
    exact (mul_le_mul_of_nonneg_left h0 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (norm_nonneg c₁) hR.le]) hC)
  · rw [tsTaylorCoeff_mul_id hg n]
    have ht := norm_add_le (c₀ * tsTaylorCoeff g (n + 1)) (c₁ * tsTaylorCoeff g n)
    rw [norm_mul, norm_mul] at ht
    have h1 := mul_le_mul_of_nonneg_left (hg_bd (n + 1)) (norm_nonneg c₀)
    have hsq_cmp : Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hg_n : ‖tsTaylorCoeff g n‖ ≤
        (2 * R * C) / (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) * R ^ (n + 1)) := by
      have hs_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      calc
        ‖tsTaylorCoeff g n‖ ≤ C / (Real.sqrt ((n : ℝ) + 1) * R ^ n) := hg_bd n
        _ = (2 * R * C) / ((2 * Real.sqrt ((n : ℝ) + 1)) * R ^ (n + 1)) := by
            rw [pow_succ]; field_simp [hR.ne', hs_pos.ne']
        _ ≤ (2 * R * C) / (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) * R ^ (n + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hsq_cmp (pow_nonneg hR.le _))
    have h2 := mul_le_mul_of_nonneg_left hg_n (norm_nonneg c₁)
    have hcomb : ‖c₀‖ * (C / (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) * R ^ (n + 1))) +
        ‖c₁‖ * ((2 * R * C) / (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) * R ^ (n + 1))) =
        ((‖c₀‖ + 2 * ‖c₁‖ * R) * C) / (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) * R ^ (n + 1)) := by
      ring
    linarith

/-- Product of two `O(1 / √(r + 1))` Taylor series is `O(1)`. -/
theorem inv_sqrt_mul_inv_sqrt_bound {R C_f C_g : ℝ} (hR : 0 < R) (hCf : 0 ≤ C_f) (hCg : 0 ≤ C_g)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf_bd : ∀ k : ℕ, ‖tsTaylorCoeff f k‖ ≤ C_f / (Real.sqrt ((k : ℝ) + 1) * R ^ k))
    (hg_bd : ∀ k : ℕ, ‖tsTaylorCoeff g k‖ ≤ C_g / (Real.sqrt ((k : ℝ) + 1) * R ^ k)) (r : ℕ) :
    ‖tsTaylorCoeff (fun z ↦ f z * g z) r‖ ≤ (6 * C_f * C_g) / R ^ r := by
  rw [tsTaylorCoeff_mul hf hg r]
  refine (norm_sum_le _ _).trans ?_
  have ht_k : ∀ k ∈ Finset.range (r + 1),
      ‖tsTaylorCoeff f k * tsTaylorCoeff g (r - k)‖ ≤
        ((C_f * C_g) / R ^ r) *
          ((1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1))) := by
    intro k hk
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [norm_mul]
    refine (mul_le_mul (hf_bd k) (hg_bd (r - k)) (norm_nonneg _) (by positivity)).trans_eq ?_
    have hp : R ^ k * R ^ (r - k) = R ^ r := by rw [← pow_add, Nat.add_sub_of_le hk_le]
    have hs1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : Real.sqrt (((r - k : ℕ) : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hR.ne', hs1, hs2]; rw [← hp]; ring
  calc
    ∑ k ∈ Finset.range (r + 1), ‖tsTaylorCoeff f k * tsTaylorCoeff g (r - k)‖
      ≤ ((C_f * C_g) / R ^ r) *
          ∑ k ∈ Finset.range (r + 1),
            (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1)) :=
        (Finset.sum_le_sum ht_k).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ ((C_f * C_g) / R ^ r) * 6 :=
        mul_le_mul_of_nonneg_left (conv_inv_sqrt_le_six r) (by positivity)
    _ = (6 * C_f * C_g) / R ^ r := by ring

/-- Binomial monotonicity `(p - 1 + k)! / ((p - 1)! * k!) ≤ L! / N!` when `1 ≤ p`,
`p - 1 + N ≤ L`, and `k ≤ N`. -/
private lemma analyticAt_inv_sub_chi0_pow {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) (p : ℕ) :
    AnalyticAt ℂ (fun z ↦ (tsSingulant₀ b c - z) ^ (-((p : ℕ) : ℤ))) 0 :=
  (analyticAt_const.sub analyticAt_id).zpow (by simpa using tsSingulant₀_ne_zero hb hc)

theorem binom_le_factorial_div {p L k N : ℕ} (_hp : 1 ≤ p) (hpL : p - 1 + N ≤ L) (hk : k ≤ N) :
    ((p - 1 + k).factorial : ℝ) / (((p - 1).factorial : ℝ) * (k.factorial : ℝ)) ≤
      (L.factorial : ℝ) / (N.factorial : ℝ) := by
  have hch_eq : ((p - 1 + k).factorial : ℝ) / (((p - 1).factorial : ℝ) * (k.factorial : ℝ)) =
      (((p - 1 + k).choose (p - 1) : ℕ) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ p - 1 + k by omega)
    rw [show p - 1 + k - (p - 1) = k by omega] at h
    have hp1f : (((p - 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_iff (mul_ne_zero hp1f hkf)]
    rw [mul_assoc] at h
    exact_mod_cast h.symm
  have hch_mono : (p - 1 + k).choose (p - 1) ≤ (p - 1 + N).choose (p - 1) :=
    Nat.choose_le_choose (p - 1) (by omega)
  have htop : (((p - 1 + N).choose (p - 1) : ℕ) : ℝ) ≤ (L.factorial : ℝ) / (N.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ p - 1 + N by omega)
    rw [show p - 1 + N - (p - 1) = N by omega] at h
    have h1 : (p - 1 + N).choose (p - 1) * N.factorial ≤ (p - 1 + N).factorial := by
      have hp1_pos : 1 ≤ (p - 1).factorial := Nat.factorial_pos _
      nlinarith
    have h2 : (p - 1 + N).factorial ≤ L.factorial := Nat.factorial_le hpL
    have hNf : (0 : ℝ) < (N.factorial : ℝ) := by positivity
    rw [le_div_iff₀ hNf]
    exact_mod_cast h1.trans h2
  rw [hch_eq]
  exact (Nat.cast_le.mpr hch_mono).trans htop

/-- Convolution of `O(1 / √(r + 1))` with `(χ_0 - z)^{-p}` (`1 ≤ p ≤ m - 1`, `m ≥ 2`) is
`O(tsWHalf b c m j)`. -/
theorem inv_sqrt_conv_inv_sub_pow_bound {b c C_f : ℝ} (hb : b ≠ 0) (hc : 0 < c) (hCf : 0 ≤ C_f)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf_bd : ∀ r : ℕ,
      ‖tsTaylorCoeff f r‖ ≤ C_f / (Real.sqrt ((r : ℝ) + 1) * ‖tsSingulant₀ b c‖ ^ r))
    {m p : ℕ} (hm : 2 ≤ m) (hp1 : 1 ≤ p) (hpm : p ≤ m - 1) (j : ℕ) :
    ‖tsTaylorCoeff (fun z ↦ f z * (tsSingulant₀ b c - z) ^ (-((p : ℕ) : ℤ))) (j + 1)‖ ≤
      (4 * C_f * ‖tsSingulant₀ b c‖ ^ (m - p) / Real.sqrt Real.pi) * tsWHalf b c m j := by
  have hpow_an := analyticAt_inv_sub_chi0_pow hb hc p
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb hc
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [tsTaylorCoeff_mul hf hpow_an (j + 1)]
  refine (norm_sum_le _ _).trans ?_
  have ht_r : ∀ r ∈ Finset.range (j + 2),
      ‖tsTaylorCoeff f r * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 1 - r)‖ ≤
        ((C_f * ‖χ₀‖ ^ (m - p)) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) *
          ((1 : ℝ) / Real.sqrt ((r : ℝ) + 1)) := by
    intro r hr
    have hr_le : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set k := j + 1 - r
    have hgp_pos : 0 < Real.Gamma (p : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hp1)
    have hgpk_pos : 0 < Real.Gamma ((p : ℝ) + (k : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, tsTaylorCoeff_inv_sub_pow hχ_ne hp1 k, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_pow]
    have hg_eq : Real.Gamma ((p : ℝ) + (k : ℝ)) / (Real.Gamma (p : ℝ) * (k.factorial : ℝ)) =
        ((p - 1 + k).factorial : ℝ) / (((p - 1).factorial : ℝ) * (k.factorial : ℝ)) := by
      have h1 : (p : ℝ) + (k : ℝ) = ((p - 1 + k : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show p + k = (p - 1 + k) + 1 by omega)
      have h2 : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show p = (p - 1) + 1 by omega)
      rw [h1, Real.Gamma_nat_eq_factorial, h2, Real.Gamma_nat_eq_factorial]
    rw [hg_eq]
    have hbin := div_le_div_of_nonneg_right
      (binom_le_factorial_div hp1 (show p - 1 + (j + 1) ≤ m + j - 1 by omega)
        (show k ≤ j + 1 by dsimp only [k]; omega))
      (pow_nonneg hR₀.le (p + k))
    have hfr := hf_bd r
    refine (mul_le_mul hfr hbin (by positivity) (by positivity)).trans_eq ?_
    have hp_pow : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (p + k) * ‖χ₀‖ ^ (m - p) = ‖χ₀‖ ^ (m + j + 1) := by
      rw [← pow_add, ← pow_add, show r + (p + k) + (m - p) = m + j + 1 by dsimp only [k]; omega]
    have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hs_ne : Real.sqrt ((r : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hR₀.ne', hj1f, hs_ne]
    rw [← hp_pow]; ring
  have hsq_le : Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) ≤ Real.sqrt ((m + j : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by push_cast; exact_mod_cast (show j + 1 + 1 ≤ m + j by omega))
  calc
    ∑ r ∈ Finset.range (j + 2),
        ‖tsTaylorCoeff f r * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 1 - r)‖
      ≤ ((C_f * ‖χ₀‖ ^ (m - p)) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) *
          ∑ r ∈ Finset.range (j + 2), (1 : ℝ) / Real.sqrt ((r : ℝ) + 1) :=
        (Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ ((C_f * ‖χ₀‖ ^ (m - p)) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) *
          (2 * Real.sqrt ((m + j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          ((sum_inv_sqrt_le_two_sqrt (j + 1)).trans (mul_le_mul_of_nonneg_left hsq_le zero_le_two))
          (by positivity)
    _ = (2 * C_f * ‖χ₀‖ ^ (m - p)) *
          (Real.sqrt ((m + j : ℕ) : ℝ) *
            (((m + j - 1).factorial : ℝ) /
              ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) := by ring
    _ ≤ (2 * C_f * ‖χ₀‖ ^ (m - p)) * ((2 / Real.sqrt Real.pi) * tsWHalf b c m j) := by
        have hwh := sqrt_mul_factorial_sub_one_le_tsWHalf hb hc (by omega : 1 ≤ m) j
        rw [hχ'] at hwh
        exact mul_le_mul_of_nonneg_left hwh (by positivity)
    _ = (4 * C_f * ‖χ₀‖ ^ (m - p) / Real.sqrt Real.pi) * tsWHalf b c m j := by ring

/-- Derivative of `O(1 / √(r + 1))` times `(χ_0 - z)^{-p}` (`1 ≤ p ≤ m - 2`, `m ≥ 3`) is
`O(tsWHalf b c m j)` at index `j + 1`. -/
theorem deriv_inv_sqrt_conv_inv_sub_pow_bound {b c C_f : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hCf : 0 ≤ C_f) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf_bd : ∀ r : ℕ,
      ‖tsTaylorCoeff f r‖ ≤ C_f / (Real.sqrt ((r : ℝ) + 1) * ‖tsSingulant₀ b c‖ ^ r))
    {m p : ℕ} (hm : 3 ≤ m) (hp1 : 1 ≤ p) (hpm : p ≤ m - 2) (j : ℕ) :
    ‖tsTaylorCoeff (deriv (fun z ↦ f z * (tsSingulant₀ b c - z) ^ (-((p : ℕ) : ℤ)))) (j + 1)‖ ≤
      (4 * C_f * ‖tsSingulant₀ b c‖ ^ (m - 1 - p) / Real.sqrt Real.pi) * tsWHalf b c m j := by
  have hχ_ne : tsSingulant₀ b c ≠ 0 := tsSingulant₀_ne_zero hb hc
  have hpow_an := analyticAt_inv_sub_chi0_pow hb hc p
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [tsTaylorCoeff_deriv, norm_mul, Complex.norm_natCast,
    tsTaylorCoeff_mul hf hpow_an (j + 2)]
  have hsum_le : ‖∑ r ∈ Finset.range (j + 3),
      tsTaylorCoeff f r * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 2 - r)‖ ≤
      ((C_f * ‖χ₀‖ ^ (m - 1 - p)) *
        (((m + j - 1).factorial : ℝ) /
          ((((j + 2).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) *
        (2 * Real.sqrt ((m + j : ℕ) : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have ht_r : ∀ r ∈ Finset.range (j + 3),
        ‖tsTaylorCoeff f r * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 2 - r)‖ ≤
          ((C_f * ‖χ₀‖ ^ (m - 1 - p)) *
            (((m + j - 1).factorial : ℝ) /
              ((((j + 2).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) *
            ((1 : ℝ) / Real.sqrt ((r : ℝ) + 1)) := by
      intro r hr
      have hr_le : r ≤ j + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      set k := j + 2 - r
      have hgp_pos : 0 < Real.Gamma (p : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hp1)
      have hgpk_pos : 0 < Real.Gamma ((p : ℝ) + (k : ℝ)) :=
        Real.Gamma_pos_of_pos (by positivity)
      rw [norm_mul, tsTaylorCoeff_inv_sub_pow hχ_ne hp1 k, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_pow]
      have hg_eq : Real.Gamma ((p : ℝ) + (k : ℝ)) / (Real.Gamma (p : ℝ) * (k.factorial : ℝ)) =
          ((p - 1 + k).factorial : ℝ) / (((p - 1).factorial : ℝ) * (k.factorial : ℝ)) := by
        have h1 : (p : ℝ) + (k : ℝ) = ((p - 1 + k : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show p + k = (p - 1 + k) + 1 by omega)
        have h2 : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show p = (p - 1) + 1 by omega)
        rw [h1, Real.Gamma_nat_eq_factorial, h2, Real.Gamma_nat_eq_factorial]
      rw [hg_eq]
      have hbin := div_le_div_of_nonneg_right
        (binom_le_factorial_div hp1 (show p - 1 + (j + 2) ≤ m + j - 1 by omega)
          (show k ≤ j + 2 by dsimp only [k]; omega))
        (pow_nonneg hR₀.le (p + k))
      have hfr := hf_bd r
      refine (mul_le_mul hfr hbin (by positivity) (by positivity)).trans_eq ?_
      have hp_pow : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (p + k) * ‖χ₀‖ ^ (m - 1 - p) = ‖χ₀‖ ^ (m + j + 1) := by
        rw [← pow_add, ← pow_add,
          show r + (p + k) + (m - 1 - p) = m + j + 1 by dsimp only [k]; omega]
      have hj2f : (((j + 2).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hs_ne : Real.sqrt ((r : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hR₀.ne', hj2f, hs_ne]
      rw [← hp_pow]; ring
    have hsq_le : Real.sqrt (((j + 2 : ℕ) : ℝ) + 1) ≤ Real.sqrt ((m + j : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; exact_mod_cast (show j + 2 + 1 ≤ m + j by omega))
    exact ((Finset.sum_le_sum ht_r).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left
        ((sum_inv_sqrt_le_two_sqrt (j + 2)).trans (mul_le_mul_of_nonneg_left hsq_le zero_le_two))
        (by positivity))
  have hfac_j2 : (((j + 2).factorial : ℕ) : ℝ) =
      ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1).factorial : ℕ) : ℝ) := by
    rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  have hwh := sqrt_mul_factorial_sub_one_le_tsWHalf hb hc (by omega : 1 ≤ m) j
  rw [hχ'] at hwh
  calc
    ((j + 1 + 1 : ℕ) : ℝ) * ‖∑ r ∈ Finset.range (j + 3),
        tsTaylorCoeff f r * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 2 - r)‖
      ≤ ((j + 1 + 1 : ℕ) : ℝ) * (((C_f * ‖χ₀‖ ^ (m - 1 - p)) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 2).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) *
          (2 * Real.sqrt ((m + j : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
    _ = (2 * C_f * ‖χ₀‖ ^ (m - 1 - p)) *
          (Real.sqrt ((m + j : ℕ) : ℝ) *
            (((m + j - 1).factorial : ℝ) /
              ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)))) := by
        rw [hfac_j2]
        have hj2_ne : ((j + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hj2_ne, hj1f, hR₀.ne']
    _ ≤ (2 * C_f * ‖χ₀‖ ^ (m - 1 - p)) * ((2 / Real.sqrt Real.pi) * tsWHalf b c m j) :=
        mul_le_mul_of_nonneg_left hwh (by positivity)
    _ = (4 * C_f * ‖χ₀‖ ^ (m - 1 - p) / Real.sqrt Real.pi) * tsWHalf b c m j := by ring

/-- Convolution of `O(1)` with `(χ_0 - z)^{-p}` (`1 ≤ p ≤ m - 2`, `m ≥ 3`) is
`O(tsWHalf b c m j)`. -/
theorem plain_conv_inv_sub_pow_bound {b c C_f : ℝ} (hb : b ≠ 0) (hc : 0 < c) (hCf : 0 ≤ C_f)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf_bd : ∀ r : ℕ, ‖tsTaylorCoeff f r‖ ≤ C_f / ‖tsSingulant₀ b c‖ ^ r)
    {m p : ℕ} (hm : 3 ≤ m) (hp1 : 1 ≤ p) (hpm : p ≤ m - 2) (j : ℕ) :
    ‖tsTaylorCoeff (fun z ↦ f z * (tsSingulant₀ b c - z) ^ (-((p : ℕ) : ℤ))) (j + 1)‖ ≤
      (2 * C_f * ‖tsSingulant₀ b c‖ ^ (m - p) / Real.sqrt Real.pi) * tsWHalf b c m j := by
  set χ₀ := tsSingulant₀ b c
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb hc
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpow_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((p : ℕ) : ℤ))) 0 :=
    analyticAt_inv_sub_chi0_pow hb hc p
  rw [tsTaylorCoeff_mul hf hpow_an (j + 1)]
  refine (norm_sum_le _ _).trans ?_
  have hB : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  have hgp_pos : 0 < Real.Gamma (p : ℝ) := Real.Gamma_pos_of_pos hB
  have ht_r : ∀ r ∈ Finset.range (j + 2),
      ‖tsTaylorCoeff f r * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 1 - r)‖ ≤
        ((C_f * ‖χ₀‖ ^ (m - p)) / (Real.Gamma (p : ℝ) * ‖χ₀‖ ^ (m + j + 1))) *
          (Real.Gamma ((p : ℝ) + ((j + 1 - r : ℕ) : ℝ)) /
            (((j + 1 - r).factorial : ℕ) : ℝ)) := by
    intro r hr
    have hr_le : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hgpk : 0 < Real.Gamma ((p : ℝ) + ((j + 1 - r : ℕ) : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, tsTaylorCoeff_inv_sub_pow hχ_ne hp1 (j + 1 - r), norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_pow]
    have hfr := hf_bd r
    refine (mul_le_mul_of_nonneg_right hfr (by positivity)).trans_eq ?_
    have hp_pow : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (p + (j + 1 - r)) * ‖χ₀‖ ^ (m - p) = ‖χ₀‖ ^ (m + j + 1) := by
      rw [← pow_add, ← pow_add, show r + (p + (j + 1 - r)) + (m - p) = m + j + 1 by omega]
    have hkf : (((j + 1 - r).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hR₀.ne', hgp_pos.ne', hkf]
    rw [← hp_pow]; ring
  have hrefl := Finset.sum_range_reflect
    (fun s ↦ Real.Gamma ((p : ℝ) + (s : ℝ)) / (s.factorial : ℝ)) (j + 2)
  have hhs := sum_gamma_div_factorial_eq hB (j + 1)
  have hfac_cmp : ((p + j + 1).factorial : ℝ) / (p.factorial : ℝ) ≤
      ((m + j - 1).factorial : ℝ) := by
    have hp_one : (1 : ℝ) ≤ (p.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have hle : ((p + j + 1).factorial : ℝ) ≤ ((m + j - 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    exact (div_le_self (by positivity) hp_one).trans hle
  calc
    ∑ r ∈ Finset.range (j + 2),
        ‖tsTaylorCoeff f r * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 1 - r)‖
      ≤ ((C_f * ‖χ₀‖ ^ (m - p)) / (Real.Gamma (p : ℝ) * ‖χ₀‖ ^ (m + j + 1))) *
          ∑ s ∈ Finset.range (j + 2), Real.Gamma ((p : ℝ) + (s : ℝ)) / (s.factorial : ℝ) := by
        refine (Finset.sum_le_sum ht_r).trans_eq ?_
        rw [← Finset.mul_sum]; exact congr_arg _ hrefl
    _ = (C_f * ‖χ₀‖ ^ (m - p)) *
          ((((p + j + 1).factorial : ℝ) / (p.factorial : ℝ)) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) := by
        rw [hhs]
        have hgtop : Real.Gamma ((p : ℝ) + ((j + 1 : ℕ) : ℝ) + 1) =
            ((p + j + 1).factorial : ℝ) := by
          have hrw : (p : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 = ((p + j + 1 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [hrw, Real.Gamma_nat_eq_factorial]
        have hgbot : Real.Gamma (p : ℝ) * (p : ℝ) = (p.factorial : ℝ) := by
          rw [mul_comm, ← Real.Gamma_add_one hB.ne', Real.Gamma_nat_eq_factorial]
        rw [hgtop]
        have hjf : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hR₀.ne', hgp_pos.ne', hjf, hB.ne', hpf]
        rw [← hgbot]; ring
    _ ≤ (C_f * ‖χ₀‖ ^ (m - p)) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hfac_cmp (by positivity)) (by positivity)
    _ ≤ (C_f * ‖χ₀‖ ^ (m - p)) * ((2 / Real.sqrt Real.pi) * tsWHalf b c m j) := by
        have hwh := factorial_sub_one_le_tsWHalf hb hc (by omega : 1 ≤ m) j
        rw [hχ'] at hwh
        exact mul_le_mul_of_nonneg_left hwh (by positivity)
    _ = (2 * C_f * ‖χ₀‖ ^ (m - p) / Real.sqrt Real.pi) * tsWHalf b c m j := by ring

/-- Convolution of `O(r + 1)` with `(χ_0 - z)^{-p}` (`1 ≤ p ≤ m - 3`, `m ≥ 4`) is
`O(tsWHalf b c m j)`. -/
theorem linear_conv_inv_sub_pow_bound {b c C_f : ℝ} (hb : b ≠ 0) (hc : 0 < c) (hCf : 0 ≤ C_f)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf_bd : ∀ r : ℕ, ‖tsTaylorCoeff f r‖ ≤ C_f * ((r : ℝ) + 1) / ‖tsSingulant₀ b c‖ ^ r)
    {m p : ℕ} (hm : 4 ≤ m) (hp1 : 1 ≤ p) (hpm : p ≤ m - 3) (j : ℕ) :
    ‖tsTaylorCoeff (fun z ↦ f z * (tsSingulant₀ b c - z) ^ (-((p : ℕ) : ℤ))) (j + 1)‖ ≤
      (2 * C_f * ‖tsSingulant₀ b c‖ ^ (m - p) / Real.sqrt Real.pi) * tsWHalf b c m j := by
  have hR₀ : 0 < ‖tsSingulant₀ b c‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hpow_an := analyticAt_inv_sub_chi0_pow hb hc p
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb hc
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [tsTaylorCoeff_mul hf hpow_an (j + 1)]
  refine (norm_sum_le _ _).trans ?_
  have hB : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  have hB1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hgp_pos : 0 < Real.Gamma (p : ℝ) := Real.Gamma_pos_of_pos hB
  have ht_r : ∀ r ∈ Finset.range (j + 2),
      ‖tsTaylorCoeff f r * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 1 - r)‖ ≤
        ((C_f * ‖χ₀‖ ^ (m - p)) / (Real.Gamma (p : ℝ) * ‖χ₀‖ ^ (m + j + 1))) *
          ((((j + 1 + 1 - (j + 1 - r) : ℕ) : ℝ) *
            (Real.Gamma ((p : ℝ) + ((j + 1 - r : ℕ) : ℝ)) /
              (((j + 1 - r).factorial : ℕ) : ℝ)))) := by
    intro r hr
    have hr_le : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hgpk : 0 < Real.Gamma ((p : ℝ) + ((j + 1 - r : ℕ) : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, tsTaylorCoeff_inv_sub_pow hχ_ne hp1 (j + 1 - r), norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_pow]
    have hfr := hf_bd r
    refine (mul_le_mul_of_nonneg_right hfr (by positivity)).trans_eq ?_
    have hr_eq : ((j + 1 + 1 - (j + 1 - r) : ℕ) : ℝ) = (r : ℝ) + 1 := by
      rw [show j + 1 + 1 - (j + 1 - r) = r + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [hr_eq]
    have hp_pow : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (p + (j + 1 - r)) * ‖χ₀‖ ^ (m - p) = ‖χ₀‖ ^ (m + j + 1) := by
      rw [← pow_add, ← pow_add, show r + (p + (j + 1 - r)) + (m - p) = m + j + 1 by omega]
    have hkf : (((j + 1 - r).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hR₀.ne', hgp_pos.ne', hkf]
    rw [← hp_pow]; ring
  have hrefl := Finset.sum_range_reflect
    (fun s ↦ (((j + 1 + 1 - s : ℕ) : ℝ) *
      (Real.Gamma ((p : ℝ) + (s : ℝ)) / (s.factorial : ℝ)))) (j + 2)
  have hhs := sum_mul_gamma_div_factorial_eq hB (j + 1)
  have hfac_cmp : ((p + j + 2).factorial : ℝ) / (((p + 1).factorial : ℕ) : ℝ) ≤
      ((m + j - 1).factorial : ℝ) := by
    have hp_one : (1 : ℝ) ≤ (((p + 1).factorial : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have hle : ((p + j + 2).factorial : ℝ) ≤ ((m + j - 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    exact (div_le_self (by positivity) hp_one).trans hle
  calc
    ∑ r ∈ Finset.range (j + 2),
        ‖tsTaylorCoeff f r * tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 1 - r)‖
      ≤ ((C_f * ‖χ₀‖ ^ (m - p)) / (Real.Gamma (p : ℝ) * ‖χ₀‖ ^ (m + j + 1))) *
          ∑ s ∈ Finset.range (j + 2),
            (((j + 1 + 1 - s : ℕ) : ℝ) *
              (Real.Gamma ((p : ℝ) + (s : ℝ)) / (s.factorial : ℝ))) := by
        refine (Finset.sum_le_sum ht_r).trans_eq ?_
        rw [← Finset.mul_sum]; exact congr_arg _ hrefl
    _ = (C_f * ‖χ₀‖ ^ (m - p)) *
          ((((p + j + 2).factorial : ℝ) / (((p + 1).factorial : ℕ) : ℝ)) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) := by
        rw [hhs]
        have hgtop : Real.Gamma ((p : ℝ) + ((j + 1 : ℕ) : ℝ) + 2) =
            ((p + j + 2).factorial : ℝ) := by
          have hrw : (p : ℝ) + ((j + 1 : ℕ) : ℝ) + 2 = ((p + j + 2 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [hrw, Real.Gamma_nat_eq_factorial]
        have hgbot : Real.Gamma (p : ℝ) * (p : ℝ) * ((p : ℝ) + 1) =
            (((p + 1).factorial : ℕ) : ℝ) := by
          have h1 : Real.Gamma (p : ℝ) * (p : ℝ) = Real.Gamma ((p : ℝ) + 1) := by
            rw [mul_comm, Real.Gamma_add_one hB.ne']
          rw [h1, mul_comm, ← Real.Gamma_add_one hB1.ne',
            show (p : ℝ) + 1 = ((p + 1 : ℕ) : ℝ) by push_cast; ring, Real.Gamma_nat_eq_factorial]
        rw [hgtop]
        have hjf : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hp1f : (((p + 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hR₀.ne', hgp_pos.ne', hjf, hB.ne', hB1.ne', hp1f]
        rw [← hgbot]; ring
    _ ≤ (C_f * ‖χ₀‖ ^ (m - p)) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hfac_cmp (by positivity)) (by positivity)
    _ ≤ (C_f * ‖χ₀‖ ^ (m - p)) * ((2 / Real.sqrt Real.pi) * tsWHalf b c m j) := by
        have hwh := factorial_sub_one_le_tsWHalf hb hc (by omega : 1 ≤ m) j
        rw [hχ'] at hwh
        exact mul_le_mul_of_nonneg_left hwh (by positivity)
    _ = (2 * C_f * ‖χ₀‖ ^ (m - p) / Real.sqrt Real.pi) * tsWHalf b c m j := by ring

/-- Partial-fraction Taylor bound for `(conj χ_0 - z)^{-1} * (χ_0 - z)^{-p}` (`p ≥ 1`). -/
theorem exists_conj_pole_inv_sub_pow_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_cp > 0, ∀ k : ℕ,
      ‖tsTaylorCoeff
          (fun z ↦ (starRingEnd ℂ (tsSingulant₀ b c) - z) ^ (-((1 : ℕ) : ℤ)) *
            (tsSingulant₀ b c - z) ^ (-((p : ℕ) : ℤ))) k‖ ≤
        C_cp * ((((p - 1 + k).factorial : ℝ) / (((p - 1).factorial : ℝ) * (k.factorial : ℝ))) /
          ‖tsSingulant₀ b c‖ ^ k) := by
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  obtain ⟨_, him_lt⟩ := tsSingulant₀_im_bounds hb hc
  have hdiff_ne : starRingEnd ℂ χ₀ - χ₀ ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him; linarith
  have hd_pos : 0 < ‖starRingEnd ℂ χ₀ - χ₀‖ := norm_pos_iff.mpr hdiff_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  induction p, hp using Nat.le_induction with
  | base =>
    refine ⟨2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖) + 1, by positivity, fun k ↦ ?_⟩
    have hev : (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) *
        (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) =ᶠ[𝓝 0]
        fun z ↦ (starRingEnd ℂ χ₀ - χ₀)⁻¹ *
          ((χ₀ - z) ^ (-((1 : ℕ) : ℤ)) - (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) := by
      filter_upwards [hpac] with z hz
      obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
      have hd1' : χ₀ - z ≠ 0 := hd1
      have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
      simp only [Nat.cast_one, zpow_neg_one]
      field_simp [hdiff_ne, hd1', hd2']; ring
    have han1 : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
    have han2 : AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχb_ne)
    have hsub_an : AnalyticAt ℂ
        (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) - (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      han1.sub han2
    rw [tsTaylorCoeff_congr_nhds hev, tsTaylorCoeff_const_mul _ hsub_an k,
      tsTaylorCoeff_sub han1 han2 k, tsTaylorCoeff_inv_sub_pow hχ_ne le_rfl k,
      tsTaylorCoeff_inv_sub_pow hχb_ne le_rfl k]
    have hg1 : Real.Gamma (((1 : ℕ) : ℝ) + (k : ℝ)) /
        (Real.Gamma ((1 : ℕ) : ℝ) * (k.factorial : ℝ)) = 1 := by
      rw [Nat.cast_one, Real.Gamma_one, one_mul,
        show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    have hbin1 : ((1 - 1 + k).factorial : ℝ) /
        (((1 - 1).factorial : ℝ) * (k.factorial : ℝ)) = 1 := by
      simp [Nat.factorial_ne_zero k]
    rw [hg1, hbin1, Complex.ofReal_one, norm_mul, norm_inv]
    have ht := norm_sub_le ((1 : ℂ) / χ₀ ^ (1 + k)) ((1 : ℂ) / (starRingEnd ℂ χ₀) ^ (1 + k))
    rw [norm_div, norm_one, Complex.norm_pow, norm_div, norm_one, Complex.norm_pow,
      Complex.norm_conj] at ht
    calc
      ‖starRingEnd ℂ χ₀ - χ₀‖⁻¹ * ‖(1 : ℂ) / χ₀ ^ (1 + k) - (1 : ℂ) / (starRingEnd ℂ χ₀) ^ (1 + k)‖
        ≤ ‖starRingEnd ℂ χ₀ - χ₀‖⁻¹ * (1 / ‖χ₀‖ ^ (1 + k) + 1 / ‖χ₀‖ ^ (1 + k)) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖)) * (1 / ‖χ₀‖ ^ k) := by
          rw [show 1 + k = k + 1 by omega, pow_succ]; field_simp [hd_pos.ne', hR₀.ne']; ring
      _ ≤ (2 / (‖starRingEnd ℂ χ₀ - χ₀‖ * ‖χ₀‖) + 1) * (1 / ‖χ₀‖ ^ k) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  | succ q hq ih =>
    obtain ⟨C_prev, hCprev_pos, hCprev⟩ := ih
    refine ⟨(1 / ‖χ₀‖ ^ (q + 1) + C_prev) / ‖starRingEnd ℂ χ₀ - χ₀‖ + 1,
      by positivity, fun k ↦ ?_⟩
    have hev : (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) *
        (χ₀ - z) ^ (-(((q + 1 : ℕ) : ℤ)))) =ᶠ[𝓝 0]
        fun z ↦ (starRingEnd ℂ χ₀ - χ₀)⁻¹ *
          ((χ₀ - z) ^ (-(((q + 1 : ℕ) : ℤ))) -
            (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) * (χ₀ - z) ^ (-((q : ℕ) : ℤ))) := by
      filter_upwards [hpac] with z hz
      obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
      have hd1' : χ₀ - z ≠ 0 := hd1
      have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
      simp only [Nat.cast_one, zpow_neg, zpow_natCast]
      rw [pow_succ (χ₀ - z) q]
      field_simp [hdiff_ne, hd1', hd2']; ring
    have han_q1 : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-(((q + 1 : ℕ) : ℤ)))) 0 :=
      (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
    have han_prev : AnalyticAt ℂ
        (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) * (χ₀ - z) ^ (-((q : ℕ) : ℤ))) 0 :=
      ((analyticAt_const.sub analyticAt_id).zpow (by simpa using hχb_ne)).mul
        ((analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne))
    have hsub_an : AnalyticAt ℂ
        (fun z ↦ (χ₀ - z) ^ (-(((q + 1 : ℕ) : ℤ))) -
          (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) * (χ₀ - z) ^ (-((q : ℕ) : ℤ))) 0 :=
      han_q1.sub han_prev
    rw [tsTaylorCoeff_congr_nhds hev, tsTaylorCoeff_const_mul _ hsub_an k,
      tsTaylorCoeff_sub han_q1 han_prev k, norm_mul, norm_inv]
    have ht1 : ‖tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((q + 1 : ℕ) : ℤ)))) k‖ =
        (1 / ‖χ₀‖ ^ (q + 1)) *
          ((((q + 1 - 1 + k).factorial : ℝ) / (((q + 1 - 1).factorial : ℝ) * (k.factorial : ℝ))) /
            ‖χ₀‖ ^ k) := by
      have hg1 : 0 < Real.Gamma ((q + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
      have hg2 : 0 < Real.Gamma (((q + 1 : ℕ) : ℝ) + (k : ℝ)) :=
        Real.Gamma_pos_of_pos (by positivity)
      rw [tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ q + 1) k, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_pow, Nat.add_sub_cancel]
      have hnum : Real.Gamma (((q + 1 : ℕ) : ℝ) + (k : ℝ)) = ((q + k).factorial : ℝ) := by
        have hrw : ((q + 1 : ℕ) : ℝ) + (k : ℝ) = ((q + k : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hrw, Real.Gamma_nat_eq_factorial]
      have hden : Real.Gamma ((q + 1 : ℕ) : ℝ) = (q.factorial : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
      rw [hnum, hden, pow_add]; ring
    have hbin_step : ((q - 1 + k).factorial : ℝ) / (((q - 1).factorial : ℝ) * (k.factorial : ℝ)) ≤
        ((q + k).factorial : ℝ) / ((q.factorial : ℝ) * (k.factorial : ℝ)) := by
      have h1 : (((q - 1 + k).choose (q - 1) : ℕ) : ℝ) =
          ((q - 1 + k).factorial : ℝ) / (((q - 1).factorial : ℝ) * (k.factorial : ℝ)) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show q - 1 ≤ q - 1 + k by omega)
        rw [show q - 1 + k - (q - 1) = k by omega] at h
        rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]
        rw [mul_assoc] at h
        exact_mod_cast h
      have h2 : (((q + k).choose q : ℕ) : ℝ) =
          ((q + k).factorial : ℝ) / ((q.factorial : ℝ) * (k.factorial : ℝ)) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show q ≤ q + k by omega)
        rw [Nat.add_sub_cancel_left] at h
        rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]
        rw [mul_assoc] at h
        exact_mod_cast h
      rw [← h1, ← h2]
      refine Nat.cast_le.mpr ?_
      rw [← Nat.choose_symm (show q - 1 ≤ q - 1 + k by omega),
        show q - 1 + k - (q - 1) = k by omega,
        ← Nat.choose_symm (show q ≤ q + k by omega), Nat.add_sub_cancel_left]
      exact Nat.choose_le_choose k (by omega)
    have ht2 : ‖tsTaylorCoeff
        (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) * (χ₀ - z) ^ (-((q : ℕ) : ℤ))) k‖ ≤
        C_prev *
          ((((q + 1 - 1 + k).factorial : ℝ) / (((q + 1 - 1).factorial : ℝ) * (k.factorial : ℝ))) /
            ‖χ₀‖ ^ k) := by
      rw [Nat.add_sub_cancel]
      exact (hCprev k).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hbin_step (pow_nonneg hR₀.le k)) hCprev_pos.le)
    have htri := (norm_sub_le _ _).trans (add_le_add ht1.le ht2)
    calc
      ‖starRingEnd ℂ χ₀ - χ₀‖⁻¹ *
          ‖tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((q + 1 : ℕ) : ℤ)))) k -
            tsTaylorCoeff (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) *
              (χ₀ - z) ^ (-((q : ℕ) : ℤ))) k‖
        ≤ ‖starRingEnd ℂ χ₀ - χ₀‖⁻¹ *
            ((1 / ‖χ₀‖ ^ (q + 1) + C_prev) *
              ((((q + 1 - 1 + k).factorial : ℝ) /
                (((q + 1 - 1).factorial : ℝ) * (k.factorial : ℝ))) / ‖χ₀‖ ^ k)) :=
          mul_le_mul_of_nonneg_left (htri.trans_eq (by ring)) (by positivity)
      _ = ((1 / ‖χ₀‖ ^ (q + 1) + C_prev) / ‖starRingEnd ℂ χ₀ - χ₀‖) *
            ((((q + 1 - 1 + k).factorial : ℝ) /
              (((q + 1 - 1).factorial : ℝ) * (k.factorial : ℝ))) / ‖χ₀‖ ^ k) := by
          field_simp [hd_pos.ne']
      _ ≤ ((1 / ‖χ₀‖ ^ (q + 1) + C_prev) / ‖starRingEnd ℂ χ₀ - χ₀‖ + 1) *
            ((((q + 1 - 1 + k).factorial : ℝ) /
              (((q + 1 - 1).factorial : ℝ) * (k.factorial : ℝ))) / ‖χ₀‖ ^ k) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Convolution of `O(1)` with `(conj χ_0 - z)^{-1} * (χ_0 - z)^{-p}` (`1 ≤ p ≤ m - 2`, `m ≥ 3`)
is `O(tsWHalf b c m j)`. -/
theorem exists_plain_conv_conj_pole_bound {b c C_f : ℝ} (hb : 0 < b) (hc : 0 < c) (hCf : 0 ≤ C_f)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf_bd : ∀ r : ℕ, ‖tsTaylorCoeff f r‖ ≤ C_f / ‖tsSingulant₀ b c‖ ^ r)
    {m p : ℕ} (hm : 3 ≤ m) (hp1 : 1 ≤ p) (hpm : p ≤ m - 2) :
    ∃ C_pcp > 0, ∀ j : ℕ,
      ‖tsTaylorCoeff
          (fun z ↦ f z * ((starRingEnd ℂ (tsSingulant₀ b c) - z) ^ (-((1 : ℕ) : ℤ)) *
            (tsSingulant₀ b c - z) ^ (-((p : ℕ) : ℤ)))) (j + 1)‖ ≤
        C_pcp * tsWHalf b c m j := by
  obtain ⟨C_cp, hCcp_pos, hCcp⟩ := exists_conj_pole_inv_sub_pow_bound hb hc hp1
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hcp_an : AnalyticAt ℂ
      (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) * (χ₀ - z) ^ (-((p : ℕ) : ℤ))) 0 :=
    ((analyticAt_const.sub analyticAt_id).zpow (by simpa using hχb_ne)).mul
      ((analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne))
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  refine ⟨2 * C_f * C_cp * ‖χ₀‖ ^ m / Real.sqrt Real.pi + 1, by positivity, fun j ↦ ?_⟩
  rw [tsTaylorCoeff_mul hf hcp_an (j + 1)]
  refine (norm_sum_le _ _).trans ?_
  have hB : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  have hgp_pos : 0 < Real.Gamma (p : ℝ) := Real.Gamma_pos_of_pos hB
  have ht_r : ∀ r ∈ Finset.range (j + 2),
      ‖tsTaylorCoeff f r *
        tsTaylorCoeff
          (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) *
            (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 1 - r)‖ ≤
        ((C_f * C_cp * ‖χ₀‖ ^ m) / (Real.Gamma (p : ℝ) * ‖χ₀‖ ^ (m + j + 1))) *
          (Real.Gamma ((p : ℝ) + ((j + 1 - r : ℕ) : ℝ)) /
            (((j + 1 - r).factorial : ℕ) : ℝ)) := by
    intro r hr
    have hr_le : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set s := j + 1 - r
    rw [norm_mul]
    have hfr := hf_bd r
    have hcs := hCcp s
    have hg_eq : ((p - 1 + s).factorial : ℝ) / (((p - 1).factorial : ℝ) * (s.factorial : ℝ)) =
        Real.Gamma ((p : ℝ) + (s : ℝ)) / (Real.Gamma (p : ℝ) * (s.factorial : ℝ)) := by
      have h1 : (p : ℝ) + (s : ℝ) = ((p - 1 + s : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show p + s = (p - 1 + s) + 1 by omega)
      have h2 : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show p = (p - 1) + 1 by omega)
      rw [h1, Real.Gamma_nat_eq_factorial, h2, Real.Gamma_nat_eq_factorial]
    rw [hg_eq] at hcs
    have hgs_pos : 0 < Real.Gamma ((p : ℝ) + (s : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    refine (mul_le_mul hfr hcs (norm_nonneg _) (by positivity)).trans_eq ?_
    have hp_pow : ‖χ₀‖ ^ r * ‖χ₀‖ ^ s * ‖χ₀‖ ^ m = ‖χ₀‖ ^ (m + j + 1) := by
      rw [← pow_add, ← pow_add, show r + s + m = m + j + 1 by dsimp only [s]; omega]
    have hsf : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hR₀.ne', hgp_pos.ne', hsf]
    rw [← hp_pow]; ring
  have hrefl := Finset.sum_range_reflect
    (fun s ↦ Real.Gamma ((p : ℝ) + (s : ℝ)) / (s.factorial : ℝ)) (j + 2)
  have hhs := sum_gamma_div_factorial_eq hB (j + 1)
  have hfac_cmp : ((p + j + 1).factorial : ℝ) / (p.factorial : ℝ) ≤
      ((m + j - 1).factorial : ℝ) := by
    have hp_one : (1 : ℝ) ≤ (p.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have hle : ((p + j + 1).factorial : ℝ) ≤ ((m + j - 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    exact (div_le_self (by positivity) hp_one).trans hle
  have hwh := factorial_sub_one_le_tsWHalf hb.ne' hc (by omega : 1 ≤ m) j
  rw [hχ'] at hwh
  calc
    ∑ r ∈ Finset.range (j + 2),
        ‖tsTaylorCoeff f r *
          tsTaylorCoeff
            (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) *
              (χ₀ - z) ^ (-((p : ℕ) : ℤ))) (j + 1 - r)‖
      ≤ ((C_f * C_cp * ‖χ₀‖ ^ m) / (Real.Gamma (p : ℝ) * ‖χ₀‖ ^ (m + j + 1))) *
          ∑ s ∈ Finset.range (j + 2), Real.Gamma ((p : ℝ) + (s : ℝ)) / (s.factorial : ℝ) := by
        refine (Finset.sum_le_sum ht_r).trans_eq ?_
        rw [← Finset.mul_sum]; exact congr_arg _ hrefl
    _ = (C_f * C_cp * ‖χ₀‖ ^ m) *
          ((((p + j + 1).factorial : ℝ) / (p.factorial : ℝ)) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) := by
        rw [hhs]
        have hgtop : Real.Gamma ((p : ℝ) + ((j + 1 : ℕ) : ℝ) + 1) =
            ((p + j + 1).factorial : ℝ) := by
          have hrw : (p : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 = ((p + j + 1 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [hrw, Real.Gamma_nat_eq_factorial]
        have hgbot : Real.Gamma (p : ℝ) * (p : ℝ) = (p.factorial : ℝ) := by
          rw [mul_comm, ← Real.Gamma_add_one hB.ne', Real.Gamma_nat_eq_factorial]
        rw [hgtop]
        have hjf : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hR₀.ne', hgp_pos.ne', hjf, hB.ne', hpf]
        rw [← hgbot]; ring
    _ ≤ (C_f * C_cp * ‖χ₀‖ ^ m) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hfac_cmp (by positivity)) (by positivity)
    _ ≤ (C_f * C_cp * ‖χ₀‖ ^ m) * ((2 / Real.sqrt Real.pi) * tsWHalf b c m j) :=
        mul_le_mul_of_nonneg_left hwh (by positivity)
    _ ≤ (2 * C_f * C_cp * ‖χ₀‖ ^ m / Real.sqrt Real.pi + 1) * tsWHalf b c m j := by
        have hwh_nn := (tsWHalf_pos hb.ne' hc m j).le
        have heq : (C_f * C_cp * ‖χ₀‖ ^ m) * ((2 / Real.sqrt Real.pi) * tsWHalf b c m j) =
            (2 * C_f * C_cp * ‖χ₀‖ ^ m / Real.sqrt Real.pi) * tsWHalf b c m j := by ring
        linarith

/-! ### Fixed-`m` `tsWHalf` bound on `tsJtilde * (χ_0 - z)^{-(m - 1)}` (`m ≥ 2`) -/

/-- `tsWHalf` bound on `[z^{j + 1}] (tsJtilde b c z * (χ_0 - z)^{-(m - 1)})` for every `m ≥ 2`. -/
theorem exists_tsJtilde_mul_pow_whalf_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ C_Jp > 0, ∀ j : ℕ,
      ‖tsTaylorCoeff
          (fun z ↦ tsJtilde b c z * (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1)‖ ≤
        C_Jp * tsWHalf b c m j := by
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_ZSub, hCZSub_pos, hCZSub⟩ := exists_tsZSub_bound hb hc
  obtain ⟨C_PZS, hCPZS_pos, hCPZS⟩ := exists_tsP2_mul_tsZSub_coeff_bound hb hc
  obtain ⟨C_ZW, hCZW_pos, _, hCKW⟩ := exists_tsZ_and_tsKW_coeff_bound hb hc
  obtain ⟨C_cp, hCcp_pos, hCcp⟩ := exists_conj_pole_inv_sub_pow_bound hb hc (by omega : 1 ≤ m - 1)
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  set c_pZ : ℂ := χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set c_mZ : ℂ := (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
    starRingEnd ℂ χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set p0 : ℂ := -(c_pZ / χ₀) + c_mZ / starRingEnd ℂ χ₀
  set p1 : ℂ := c_pZ / (χ₀ * starRingEnd ℂ χ₀) - c_mZ / (starRingEnd ℂ χ₀ * χ₀)
  set l0 : ℂ := 1 / starRingEnd ℂ χ₀
  set l1 : ℂ := -(1 / (χ₀ * starRingEnd ℂ χ₀))
  set g0 : ℂ := 1 / χ₀
  set g1 : ℂ := -(1 / (χ₀ * starRingEnd ℂ χ₀))
  set G_B : ℂ → ℂ := fun z ↦ (g0 + g1 * z) * tsZSub b c z
  set F_sqrt : ℂ → ℂ := fun z ↦
    (p0 + p1 * z) * tsA1Tilde b c z -
      (-(c_pZ / (χ₀ * starRingEnd ℂ χ₀)) + (l0 + l1 * z) * tsZSub b c z) +
      tsP2 b c z * tsKW b c z
  set T1 : ℂ → ℂ := fun z ↦ F_sqrt z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))
  set T2 : ℂ → ℂ := fun z ↦ (tsA1Tilde b c z * G_B z) * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))
  set T3 : ℂ → ℂ := fun z ↦
    (c_mZ * l0 + (c_mZ * l1) * z) *
      ((starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))))
  have hev : (fun z ↦ tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) =ᶠ[𝓝 0]
      fun z ↦ T1 z + T2 z - T3 z := by
    filter_upwards [hpac] with z hz
    obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1' : χ₀ - z ≠ 0 := hd1
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hPZ : tsP2 b c z * tsZ b c z = (p0 + p1 * z) + (χ₀ - z) * G_B z := by
      dsimp only [p0, p1, c_pZ, c_mZ, G_B, g0, g1]
      rw [tsZSub_def, tsP2_def, hχ']
      generalize tsZ b c z = Zv
      field_simp [hχ_ne, hχb_ne, hd1', hd2', hs2_ne, hpi_ne]; ring
    have hdiv : (tsP2 b c z * tsZ b c z) / (starRingEnd ℂ χ₀ - z) =
        -(c_pZ / (χ₀ * starRingEnd ℂ χ₀)) + (l0 + l1 * z) * tsZSub b c z +
          (c_mZ * l0 + (c_mZ * l1) * z) * (starRingEnd ℂ χ₀ - z)⁻¹ := by
      have hZ_eq : tsZ b c z = -(c_pZ / (χ₀ - z)) + c_mZ / (starRingEnd ℂ χ₀ - z) +
          tsZSub b c z := by
        dsimp only [c_pZ, c_mZ]
        rw [tsZSub_def, hχ']
        generalize tsZ b c z = Zv
        field_simp [hd1', hd2', hs2_ne, hpi_ne]; ring
      dsimp only [l0, l1]
      rw [tsP2_def, hχ', hZ_eq]
      generalize tsZSub b c z = ZSv
      field_simp [hχ_ne, hχb_ne, hd1', hd2']; ring
    have hp_step : (χ₀ - z) * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) =
        (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ))) := by
      rw [← zpow_one_add₀ hd1',
        show (1 : ℤ) + -(((m - 1 : ℕ) : ℤ)) = -(((m - 2 : ℕ) : ℤ)) by omega]
    dsimp only [T1, T2, T3, F_sqrt]
    rw [tsJtilde_def, hχ', hdiv, hPZ]
    simp only [Nat.cast_one, zpow_neg_one]
    linear_combination tsA1Tilde b c z * G_B z * hp_step
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
    (differentiableOn_tsA1Tilde hb hc).analyticAt hpac
  have hZS_an : AnalyticAt ℂ (tsZSub b c) 0 := (differentiableOn_tsZSub hb hc).analyticAt hpac
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
  have hPKW_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsKW b c z) 0 := hP2_an.mul hKW_an
  set C_PKW : ℝ := 6 * C_ZW * Real.sqrt 2 + 6 * C_ZW + 2 * (C_PZS / ‖χ₀‖)
  have hPKW_sqrt : ∀ r : ℕ,
      ‖tsTaylorCoeff (fun z ↦ tsP2 b c z * tsKW b c z) r‖ ≤
        C_PKW / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
    intro r
    rcases r with _ | _ | r
    · simp only [Nat.cast_zero, zero_add, Real.sqrt_one, pow_zero, mul_one, div_one]
      have h0 := taylorCoeff_tsP2_mul_bound hb.ne' hc hCZW_pos.le hKW_an hCKW 0
      simp only [pow_zero, div_one] at h0
      have hnn1 : 0 ≤ 6 * C_ZW * Real.sqrt 2 := by positivity
      have hnn2 : 0 ≤ 2 * (C_PZS / ‖χ₀‖) := by positivity
      exact h0.trans (by dsimp only [C_PKW]; linarith)
    · simp only [zero_add, Nat.cast_one, pow_one]
      have h1 := taylorCoeff_tsP2_mul_bound hb.ne' hc hCZW_pos.le hKW_an hCKW 1
      rw [pow_one] at h1
      have hχ' : tsSingulant₀ b c = χ₀ := rfl; rw [hχ'] at h1
      have hs2_pos : 0 < Real.sqrt (1 + 1) := Real.sqrt_pos.mpr (by norm_num)
      calc
        ‖tsTaylorCoeff (fun z ↦ tsP2 b c z * tsKW b c z) 1‖ ≤ (6 * C_ZW) / ‖χ₀‖ := h1
        _ = (6 * C_ZW * Real.sqrt 2) / (Real.sqrt (1 + 1) * ‖χ₀‖) := by
            rw [show (1 : ℝ) + 1 = 2 by norm_num]; field_simp [hs2_pos.ne']
        _ ≤ C_PKW / (Real.sqrt (1 + 1) * ‖χ₀‖) :=
            div_le_div_of_nonneg_right
              (by
                have hnn : 0 ≤ 6 * C_ZW + 2 * (C_PZS / ‖χ₀‖) := by positivity
                dsimp only [C_PKW]; linarith)
              (by positivity)
    · have hev_zPKW : (fun z ↦ z * (tsP2 b c z * tsKW b c z)) =ᶠ[𝓝 0]
          fun z ↦ ((p0 + p1 * z) - tsAlpha2 b c * tsP2 b c z) + tsP2 b c z * tsZSub b c z := by
        filter_upwards [hpac] with z hz
        obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
        have hd1' : χ₀ - z ≠ 0 := hd1
        have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
        have hχ' : tsSingulant₀ b c = χ₀ := rfl
        have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hZ_rel : z * tsKW b c z = tsZ b c z - tsAlpha2 b c := mul_tsKW_eq hb hc z
        have hPZ : tsP2 b c z * tsZ b c z = (p0 + p1 * z) + tsP2 b c z * tsZSub b c z := by
          dsimp only [p0, p1, c_pZ, c_mZ]
          rw [tsZSub_def, tsP2_def, hχ']
          generalize tsZ b c z = Zv
          field_simp [hχ_ne, hχb_ne, hd1', hd2', hs2_ne, hpi_ne]; ring
        calc
          z * (tsP2 b c z * tsKW b c z) = tsP2 b c z * (z * tsKW b c z) := by ring
          _ = tsP2 b c z * tsZ b c z - tsAlpha2 b c * tsP2 b c z := by rw [hZ_rel]; ring
          _ = ((p0 + p1 * z) - tsAlpha2 b c * tsP2 b c z) + tsP2 b c z * tsZSub b c z := by
              rw [hPZ]; ring
      have hpoly_an : AnalyticAt ℂ (fun z ↦ (p0 + p1 * z) - tsAlpha2 b c * tsP2 b c z) 0 :=
        (analyticAt_const.add (analyticAt_const.mul hid_an)).sub (analyticAt_const.mul hP2_an)
      have hPZS_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsZSub b c z) 0 := hP2_an.mul hZS_an
      have hvan :
          tsTaylorCoeff (fun z ↦ (p0 + p1 * z) - tsAlpha2 b c * tsP2 b c z) (r + 3) = 0 := by
        have hp_an : AnalyticAt ℂ (fun z ↦ p0 + p1 * z) 0 :=
          analyticAt_const.add (analyticAt_const.mul hid_an)
        have haP_an : AnalyticAt ℂ (fun z ↦ tsAlpha2 b c * tsP2 b c z) 0 :=
          analyticAt_const.mul hP2_an
        have hp1_an : AnalyticAt ℂ (fun z ↦ p1 * z) 0 := analyticAt_const.mul hid_an
        rw [tsTaylorCoeff_sub hp_an haP_an (r + 3),
          tsTaylorCoeff_add analyticAt_const hp1_an (r + 3), tsTaylorCoeff_const _ (r + 3),
          tsTaylorCoeff_const_mul _ hid_an (r + 3), tsTaylorCoeff_const_mul _ hP2_an (r + 3),
          (tsP2_taylorCoeff_bound_and_vanish hb.ne' hc).2 (r + 3) (by omega)]
        have hid3 : tsTaylorCoeff (fun z : ℂ ↦ z) (r + 3) = 0 := by
          rw [tsTaylorCoeff_def, iteratedDeriv_succ', iteratedDeriv_succ']; simp
        simp [hid3]
      rw [← tsTaylorCoeff_mul_id hPKW_an (r + 2), tsTaylorCoeff_congr_nhds hev_zPKW,
        tsTaylorCoeff_add hpoly_an hPZS_an (r + 3), hvan, zero_add]
      have hsq_le : Real.sqrt (((r + 2 : ℕ) : ℝ) + 1) ≤ Real.sqrt (((r + 3 : ℕ) : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      calc
        ‖tsTaylorCoeff (fun z ↦ tsP2 b c z * tsZSub b c z) (r + 3)‖
          ≤ C_PZS / (Real.sqrt (((r + 3 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (r + 3)) := hCPZS (r + 3)
        _ ≤ C_PZS / (Real.sqrt (((r + 2 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (r + 3)) :=
            div_le_div_of_nonneg_left hCPZS_pos.le (by positivity)
              (mul_le_mul_of_nonneg_right hsq_le (by positivity))
        _ = (C_PZS / ‖χ₀‖) / (Real.sqrt (((r + 2 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (r + 2)) := by
            rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]
            field_simp [hR₀.ne',
              (Real.sqrt_pos.mpr (show (0 : ℝ) < ((r + 2 : ℕ) : ℝ) + 1 by positivity)).ne']
        _ ≤ C_PKW / (Real.sqrt (((r + 2 : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (r + 2)) :=
            div_le_div_of_nonneg_right
              (by
                have hnn1 : 0 ≤ 6 * C_ZW * Real.sqrt 2 + 6 * C_ZW := by positivity
                have hnn2 : 0 ≤ C_PZS / ‖χ₀‖ := by positivity
                dsimp only [C_PKW]; linarith)
              (by positivity)
  set C_Fsq : ℝ := (‖p0‖ + 2 * ‖p1‖ * ‖χ₀‖) * C_A1 + ‖-(c_pZ / (χ₀ * starRingEnd ℂ χ₀))‖ +
    (‖l0‖ + 2 * ‖l1‖ * ‖χ₀‖) * C_ZSub + C_PKW
  have hFsq_an : AnalyticAt ℂ F_sqrt 0 :=
    (((analyticAt_const.add (analyticAt_const.mul hid_an)).mul hA1T_an).sub
      (analyticAt_const.add
        ((analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZS_an))).add hPKW_an
  have hCA1' : ∀ k : ℕ, ‖tsTaylorCoeff (tsA1Tilde b c) k‖ ≤
      C_A1 / (Real.sqrt ((k : ℝ) + 1) * ‖χ₀‖ ^ k) := fun k ↦ by
    rw [← tsA1TildeCoeff_def]; exact hCA1 k
  have hFsq_bd : ∀ r : ℕ,
      ‖tsTaylorCoeff F_sqrt r‖ ≤ C_Fsq / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
    intro r; dsimp only [F_sqrt]
    have ha1_an : AnalyticAt ℂ (fun z ↦ (p0 + p1 * z) * tsA1Tilde b c z) 0 :=
      (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hA1T_an
    have hlz_an : AnalyticAt ℂ (fun z ↦ (l0 + l1 * z) * tsZSub b c z) 0 :=
      (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZS_an
    have hc_lz_an : AnalyticAt ℂ
        (fun z ↦ -(c_pZ / (χ₀ * starRingEnd ℂ χ₀)) + (l0 + l1 * z) * tsZSub b c z) 0 :=
      analyticAt_const.add hlz_an
    have hsub_an : AnalyticAt ℂ
        (fun z ↦ (p0 + p1 * z) * tsA1Tilde b c z -
          (-(c_pZ / (χ₀ * starRingEnd ℂ χ₀)) + (l0 + l1 * z) * tsZSub b c z)) 0 :=
      ha1_an.sub hc_lz_an
    rw [tsTaylorCoeff_add hsub_an hPKW_an r, tsTaylorCoeff_sub ha1_an hc_lz_an r,
      tsTaylorCoeff_add analyticAt_const hlz_an r]
    have hb1 := taylorCoeff_deg1_mul_sqrt_bound hR₀ hCA1_pos.le p0 p1 hA1T_an hCA1' r
    have hb2 : ‖tsTaylorCoeff (fun _ : ℂ ↦ -(c_pZ / (χ₀ * starRingEnd ℂ χ₀))) r‖ ≤
        ‖-(c_pZ / (χ₀ * starRingEnd ℂ χ₀))‖ / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by
      rw [tsTaylorCoeff_const]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · simp only [hr0, ↓reduceIte, norm_zero]; positivity
    have hb3 := taylorCoeff_deg1_mul_sqrt_bound hR₀ hCZSub_pos.le l0 l1 hZS_an hCZSub r
    have hb4 := hPKW_sqrt r
    have ht1 := norm_add_le
      (tsTaylorCoeff (fun z ↦ (p0 + p1 * z) * tsA1Tilde b c z) r -
        (tsTaylorCoeff (fun _ : ℂ ↦ -(c_pZ / (χ₀ * starRingEnd ℂ χ₀))) r +
          tsTaylorCoeff (fun z ↦ (l0 + l1 * z) * tsZSub b c z) r))
      (tsTaylorCoeff (fun z ↦ tsP2 b c z * tsKW b c z) r)
    have ht2 := norm_sub_le (tsTaylorCoeff (fun z ↦ (p0 + p1 * z) * tsA1Tilde b c z) r)
      (tsTaylorCoeff (fun _ : ℂ ↦ -(c_pZ / (χ₀ * starRingEnd ℂ χ₀))) r +
        tsTaylorCoeff (fun z ↦ (l0 + l1 * z) * tsZSub b c z) r)
    have ht3 := norm_add_le (tsTaylorCoeff (fun _ : ℂ ↦ -(c_pZ / (χ₀ * starRingEnd ℂ χ₀))) r)
      (tsTaylorCoeff (fun z ↦ (l0 + l1 * z) * tsZSub b c z) r)
    have hcomb : ((‖p0‖ + 2 * ‖p1‖ * ‖χ₀‖) * C_A1) / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) +
        ‖-(c_pZ / (χ₀ * starRingEnd ℂ χ₀))‖ / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) +
        ((‖l0‖ + 2 * ‖l1‖ * ‖χ₀‖) * C_ZSub) / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) +
        C_PKW / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) =
        C_Fsq / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) := by dsimp only [C_Fsq]; ring
    linarith
  set C_GB : ℝ := (‖g0‖ + 2 * ‖g1‖ * ‖χ₀‖) * C_ZSub + 1
  have hGB_an : AnalyticAt ℂ G_B 0 :=
    (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZS_an
  have hGB_bd : ∀ r : ℕ, ‖tsTaylorCoeff G_B r‖ ≤ C_GB / (Real.sqrt ((r : ℝ) + 1) * ‖χ₀‖ ^ r) :=
    fun r ↦ (taylorCoeff_deg1_mul_sqrt_bound hR₀ hCZSub_pos.le g0 g1 hZS_an hCZSub r).trans
      (div_le_div_of_nonneg_right (by dsimp only [C_GB]; linarith) (by positivity))
  set C_AGB : ℝ := 6 * C_A1 * C_GB
  have hAGB_an : AnalyticAt ℂ (fun z ↦ tsA1Tilde b c z * G_B z) 0 := hA1T_an.mul hGB_an
  have hAGB_bd : ∀ r : ℕ, ‖tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * G_B z) r‖ ≤
      C_AGB / ‖χ₀‖ ^ r := fun r ↦
    inv_sqrt_mul_inv_sqrt_bound hR₀ hCA1_pos.le (by dsimp only [C_GB]; positivity)
      hA1T_an hGB_an hCA1' hGB_bd r
  set C_T1 : ℝ := 4 * C_Fsq * ‖χ₀‖ ^ (m - (m - 1)) / Real.sqrt Real.pi
  set C_T2 : ℝ := 2 * C_AGB * ‖χ₀‖ ^ m / Real.sqrt Real.pi +
    2 * C_AGB * ‖χ₀‖ ^ (m - (m - 2)) / Real.sqrt Real.pi
  set C_T3 : ℝ := (‖c_mZ * l0‖ + ‖c_mZ * l1‖ * ‖χ₀‖) * C_cp * ‖χ₀‖ ^ m * (2 / Real.sqrt Real.pi)
  set C_Jp : ℝ := C_T1 + C_T2 + C_T3 + 1
  refine ⟨C_Jp, by dsimp only [C_Jp, C_T1, C_T2, C_T3, C_AGB, C_GB, C_Fsq, C_PKW]; positivity,
    fun j ↦ ?_⟩
  have hT1_an : AnalyticAt ℂ T1 0 :=
    hFsq_an.mul ((analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne))
  have hT2_an : AnalyticAt ℂ T2 0 :=
    hAGB_an.mul ((analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne))
  have hcp_an : AnalyticAt ℂ
      (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) *
        (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) 0 :=
    ((analyticAt_const.sub hid_an).zpow (by simpa using hχb_ne)).mul
      ((analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne))
  have hT3_an : AnalyticAt ℂ T3 0 :=
    (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hcp_an
  have hT12_an : AnalyticAt ℂ (fun z ↦ T1 z + T2 z) 0 := hT1_an.add hT2_an
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [tsTaylorCoeff_congr_nhds hev, tsTaylorCoeff_sub hT12_an hT3_an (j + 1),
    tsTaylorCoeff_add hT1_an hT2_an (j + 1)]
  have hb_T1 : ‖tsTaylorCoeff T1 (j + 1)‖ ≤ C_T1 * tsWHalf b c m j := by
    dsimp only [T1, C_T1]
    have h := inv_sqrt_conv_inv_sub_pow_bound hb.ne' hc
      (by dsimp only [C_Fsq, C_PKW]; positivity) hFsq_an hFsq_bd hm
      (by omega : 1 ≤ m - 1) le_rfl j
    rwa [hχ'] at h
  have hb_T2 : ‖tsTaylorCoeff T2 (j + 1)‖ ≤ C_T2 * tsWHalf b c m j := by
    dsimp only [T2]
    rcases eq_or_lt_of_le hm with rfl | hm3
    · have h2 : (fun z ↦ (tsA1Tilde b c z * G_B z) * (χ₀ - z) ^ (-(((2 - 2 : ℕ) : ℤ)))) =
          fun z ↦ tsA1Tilde b c z * G_B z := by ext z; simp
      rw [h2]
      have h1' : ‖tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * G_B z) (j + 1)‖ ≤
          (C_AGB / ‖χ₀‖) * (1 / ‖χ₀‖ ^ j) := by
        refine (hAGB_bd (j + 1)).trans_eq ?_
        rw [pow_succ]; field_simp [hR₀.ne']
      have hwh := inv_pow_le_tsWHalf hb.ne' hc (le_refl 2) j
      rw [hχ'] at hwh
      have hm_le : ‖tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * G_B z) (j + 1)‖ ≤
          (2 * C_AGB * ‖χ₀‖ ^ 2 / Real.sqrt Real.pi) * tsWHalf b c 2 j := by
        refine (h1'.trans (mul_le_mul_of_nonneg_left hwh
          (by dsimp only [C_AGB, C_GB]; positivity))).trans_eq ?_
        have hp : ‖χ₀‖ ^ (2 + 1) = ‖χ₀‖ ^ 2 * ‖χ₀‖ := pow_succ _ 2
        rw [hp]; field_simp [hR₀.ne']
      have hnn_t2 : 0 ≤ 2 * C_AGB * ‖χ₀‖ ^ (2 - (2 - 2)) / Real.sqrt Real.pi := by
        dsimp only [C_AGB, C_GB]; positivity
      exact hm_le.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hnn_t2) (tsWHalf_pos hb.ne' hc 2 j).le)
    · have h := plain_conv_inv_sub_pow_bound hb.ne' hc
        (by dsimp only [C_AGB, C_GB]; positivity) hAGB_an hAGB_bd hm3
        (by omega : 1 ≤ m - 2) le_rfl j
      rw [hχ'] at h
      have hnn_t2 : 0 ≤ 2 * C_AGB * ‖χ₀‖ ^ m / Real.sqrt Real.pi := by
        dsimp only [C_AGB, C_GB]; positivity
      exact h.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hnn_t2) (tsWHalf_pos hb.ne' hc m j).le)
  have hb_T3 : ‖tsTaylorCoeff T3 (j + 1)‖ ≤ C_T3 * tsWHalf b c m j := by
    dsimp only [T3]
    set f_cp : ℂ → ℂ := fun z ↦
      (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))
    have hzf : AnalyticAt ℂ (fun z ↦ z * f_cp z) 0 := hid_an.mul hcp_an
    have hf1 : AnalyticAt ℂ (fun z ↦ (c_mZ * l0) * f_cp z) 0 := analyticAt_const.mul hcp_an
    have hf2 : AnalyticAt ℂ (fun z ↦ (c_mZ * l1) * (z * f_cp z)) 0 := analyticAt_const.mul hzf
    have heq : (fun z ↦ (c_mZ * l0 + (c_mZ * l1) * z) * f_cp z) =
        fun z ↦ (c_mZ * l0) * f_cp z + (c_mZ * l1) * (z * f_cp z) := by ext z; ring
    rw [heq, tsTaylorCoeff_add hf1 hf2 (j + 1), tsTaylorCoeff_const_mul _ hcp_an (j + 1),
      tsTaylorCoeff_const_mul _ hzf (j + 1), tsTaylorCoeff_mul_id hcp_an j]
    have hcp_le : ∀ k : ℕ, k ≤ j + 1 →
        ‖tsTaylorCoeff f_cp k‖ ≤
          (C_cp * ‖χ₀‖ ^ (m + j + 1 - k)) *
            (((m + j - 1).factorial : ℝ) /
              ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) := by
      intro k hk
      have h1 := hCcp k
      have hbin := binom_le_factorial_div (by omega : 1 ≤ m - 1)
        (show m - 1 - 1 + (j + 1) ≤ m + j - 1 by omega) hk
      refine (h1.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hbin (pow_nonneg hR₀.le k)) hCcp_pos.le)).trans_eq ?_
      have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (m + j + 1 - k) = ‖χ₀‖ ^ (m + j + 1) := by
        rw [← pow_add, show k + (m + j + 1 - k) = m + j + 1 by omega]
      have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hR₀.ne', hj1f]; rw [← hp]
    have ht := norm_add_le ((c_mZ * l0) * tsTaylorCoeff f_cp (j + 1))
      ((c_mZ * l1) * tsTaylorCoeff f_cp j)
    rw [norm_mul (c_mZ * l0), norm_mul (c_mZ * l1)] at ht
    have hm1 := mul_le_mul_of_nonneg_left (hcp_le (j + 1) le_rfl) (norm_nonneg (c_mZ * l0))
    have hm2 := mul_le_mul_of_nonneg_left (hcp_le j (Nat.le_succ j)) (norm_nonneg (c_mZ * l1))
    rw [show m + j + 1 - (j + 1) = m by omega] at hm1
    rw [show m + j + 1 - j = m + 1 by omega, pow_succ ‖χ₀‖ m] at hm2
    have hwh := factorial_sub_one_le_tsWHalf hb.ne' hc (by omega : 1 ≤ m) j
    rw [hχ'] at hwh
    set S_fac := ((m + j - 1).factorial : ℝ) /
      ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))
    have hcomb : ‖c_mZ * l0‖ * ((C_cp * ‖χ₀‖ ^ m) * S_fac) +
        ‖c_mZ * l1‖ * ((C_cp * (‖χ₀‖ ^ m * ‖χ₀‖)) * S_fac) =
        ((‖c_mZ * l0‖ + ‖c_mZ * l1‖ * ‖χ₀‖) * C_cp * ‖χ₀‖ ^ m) * S_fac := by ring
    have hwh_m : ((‖c_mZ * l0‖ + ‖c_mZ * l1‖ * ‖χ₀‖) * C_cp * ‖χ₀‖ ^ m) * S_fac ≤
        C_T3 * tsWHalf b c m j := by
      refine (mul_le_mul_of_nonneg_left hwh
        (show 0 ≤ (‖c_mZ * l0‖ + ‖c_mZ * l1‖ * ‖χ₀‖) * C_cp * ‖χ₀‖ ^ m by positivity)).trans_eq ?_
      dsimp only [C_T3]; ring
    linarith
  have ht1 := norm_sub_le (tsTaylorCoeff T1 (j + 1) + tsTaylorCoeff T2 (j + 1))
    (tsTaylorCoeff T3 (j + 1))
  have ht2 := norm_add_le (tsTaylorCoeff T1 (j + 1)) (tsTaylorCoeff T2 (j + 1))
  have hwh_nn := (tsWHalf_pos hb.ne' hc m j).le
  have hcomb_jp : C_Jp * tsWHalf b c m j =
      C_T1 * tsWHalf b c m j + C_T2 * tsWHalf b c m j +
        C_T3 * tsWHalf b c m j + tsWHalf b c m j := by
    dsimp only [C_Jp]; ring
  linarith

end Papers.arxiv_2509_14763
