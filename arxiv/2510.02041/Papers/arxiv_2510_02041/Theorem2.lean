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

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2510_02041.DyadicExponentialSum
public import Papers.arxiv_2510_02041.DyadicZetaSum
public import Papers.arxiv_2510_02041.TailSum
public import Papers.arxiv_2510_02041.Theorem1
public import Papers.arxiv_2510_02041.VanDerCorputBounds
public import Papers.arxiv_2510_02041.ZetaRepresentation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dyadic Weyl-van der Corput Zeta Bound and Theorem 1.2

This module formalizes Sections 4.2 and 4.3 (`riemann-zeta.tex` lines 83–89 & 514–547) of Liu,
Ma, Chang, and Xiong (`arXiv:2510.02041v1`):

- `Papers.arxiv_2510_02041.constc1` .. `Papers.arxiv_2510_02041.constc6` and
  `Papers.arxiv_2510_02041.lemma4_7`: Weyl-van der Corput dyadic estimate on
  `∑_{t^{1/3} < n ≤ t^{2/3}} (log n) / n^{1/2 + i t}`.
- `Papers.arxiv_2510_02041.constQ1` .. `Papers.arxiv_2510_02041.constQ6` and
  `Papers.arxiv_2510_02041.theorem1_2`: effective `O(t^{1/6} (log t)^2)` upper bound on
  `‖deriv riemannZeta (1/2 + t * I)‖` for all `t ≥ exp 6` (`\label{theorem1.2}`, Eq. `\label{70}`).

## Source correspondence

- `riemann-zeta.tex` Section 4.2, Lemma `\label{lemma4.7}` (Eqs. `\label{19}`–`\label{20}`,
  lines 514–538): `constc1`..`constc6`, `lemma4_7`.
- `riemann-zeta.tex` Section 1 & Section 4.3, Theorem `\label{theorem1.2}` (Eqs. `\label{10}`,
  `\label{50}`–`\label{51}`, lines 83–89, 381–396 & 540–547): `constQ1`..`constQ6`,
  `theorem1_2`.
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset
open scoped Interval

namespace Papers.arxiv_2510_02041

/-! ### Explicit Constants `c₁`..`c₆` (Lemma 4.7) and `Q₁`..`Q₆` (Theorem 1.2) -/

/-- Auxiliary combined coefficient `A₀(τ, q)` from summing Lemma 4.5 against Lemma 4.6. -/
noncomputable def constA0 (τ q : ℝ) : ℝ :=
  (32 * τ * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (3 / 2 : ℝ)) / (75 * Real.pi ^ (1 / 2 : ℝ)) +
    (32 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) / 15 +
    (τ * q ^ 2) / (2 * Real.pi) +
    (3 / 2 : ℝ) * q

/-- Auxiliary dyadic Weyl-van der Corput constant `K₀(τ, q, t₂)` in Lemma 4.4. -/
noncomputable def constK0 (τ q t₂ : ℝ) : ℝ :=
  (Real.sqrt 2 * (τ + q * t₂ ^ (-(1 / 3 : ℝ))) ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ)) /
      q ^ (1 / 2 : ℝ) +
    (2 * (τ + 1) ^ (1 / 2 : ℝ) * (constA0 τ q) ^ (1 / 2 : ℝ)) / q ^ (1 / 2 : ℝ)

/-- Constant `c₁(τ, q, t₂)` in Lemma 4.7 (`riemann-zeta.tex` lines 517 & 519). -/
noncomputable def constc1 (τ q t₂ : ℝ) : ℝ :=
  (2 * constK0 τ q t₂) / (9 * Real.log τ)

/-- Constant `c₂(τ, q, t₂)` in Lemma 4.7 (`riemann-zeta.tex` lines 517 & 519). -/
noncomputable def constc2 (τ q t₂ : ℝ) : ℝ :=
  (2 * constK0 τ q t₂) / 3

/-- Constant `c₃(τ, q, t₂)` in Lemma 4.7 (`riemann-zeta.tex` lines 517 & 519). -/
noncomputable def constc3 (_τ _q _t₂ : ℝ) : ℝ := 0

/-- Constant `c₄(τ, t₂)` in Lemma 4.7 (`riemann-zeta.tex` lines 517 & 519). -/
noncomputable def constc4 (_τ _t₂ : ℝ) : ℝ := 0

/-- Constant `c₅(τ, q, t₂)` in Lemma 4.7 (`riemann-zeta.tex` lines 517 & 519). -/
noncomputable def constc5 (_τ _q _t₂ : ℝ) : ℝ := 0

/-- Constant `c₆(τ, q, t₂)` in Lemma 4.7 (`riemann-zeta.tex` lines 517, 519 & 525). -/
noncomputable def constc6 (_τ _q t₂ : ℝ) : ℝ :=
  max 0 (2 * t₂ ^ (1 / 3 : ℝ) * ((2 / 3 : ℝ) * Real.log t₂ - 2) + 4.499)

/-- Constant `Q₁(τ, q, t₂)` in Theorem 1.2 (`riemann-zeta.tex` lines 86–88 & 543). -/
noncomputable def constQ1 (τ q t₂ : ℝ) : ℝ := constc1 τ q t₂

/-- Constant `Q₂(k, τ, q, t₂)` in Theorem 1.2 (`riemann-zeta.tex` lines 86–88 & 543). -/
noncomputable def constQ2 (k τ q t₂ : ℝ) : ℝ :=
  constC1 k + constc2 τ q t₂ + 2 / 3

/-- Constant `Q₃(k, τ, q, t₂)` in Theorem 1.2 (`riemann-zeta.tex` lines 86–88 & 543). -/
noncomputable def constQ3 (k τ q t₂ : ℝ) : ℝ :=
  max 0 (constC2 k + constc3 τ q t₂ - 4)

/-- Constant `Q₄(τ, t₂)` in Theorem 1.2 (`riemann-zeta.tex` lines 86–88 & 543). -/
noncomputable def constQ4 (τ t₂ : ℝ) : ℝ := constc4 τ t₂

/-- Constant `Q₅(k, τ, q, t₂)` in Theorem 1.2 (`riemann-zeta.tex` lines 86–88 & 543). -/
noncomputable def constQ5 (k τ q t₂ : ℝ) : ℝ :=
  constC3 k + constC9 k + constC10 k + constC11 k + constc5 τ q t₂ + 8.047

/-- Constant `Q₆(k, τ, q, t₁, t₂)` in Theorem 1.2 (`riemann-zeta.tex` lines 86–88 & 543). -/
noncomputable def constQ6 (k τ q t₁ t₂ : ℝ) : ℝ :=
  constC4 k t₁ + constC5 k + constC6 k + constC7 k + constC8 k + constc6 τ q t₂ + 10.451

/-! ### Non-negativity, Monotonicity, and Inner Weyl-van der Corput Block Bound -/

private lemma constc_nonneg {τ q t₂ : ℝ} (hτ : 1 < τ) (hq : 0 < q) (ht₂ : 0 < t₂) :
    0 ≤ constc1 τ q t₂ ∧ 0 ≤ constc2 τ q t₂ ∧ 0 ≤ constc3 τ q t₂ ∧
    0 ≤ constc4 τ t₂ ∧ 0 ≤ constc5 τ q t₂ ∧ 0 ≤ constc6 τ q t₂ := by
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hlogτ : 0 < Real.log τ := Real.log_pos hτ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA0 : 0 ≤ constA0 τ q := by dsimp [constA0]; positivity
  have hK0 : 0 ≤ constK0 τ q t₂ := by dsimp [constK0]; positivity
  refine ⟨?_, ?_, le_rfl, le_rfl, le_rfl, le_max_left 0 _⟩
  · dsimp [constc1]; positivity
  · dsimp [constc2]; positivity

private lemma log_div_rpow_half_antitone_t2 {u v : ℝ} (hu : Real.exp 2 ≤ u) (huv : u ≤ v) :
    Real.log v / v ^ (1 / 2 : ℝ) ≤ Real.log u / u ^ (1 / 2 : ℝ) := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 2) hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hd_sqrt : ∀ x : ℝ, 0 < x → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
    intro x hx
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hfn : (fun z : ℝ ↦ z ^ (1 / 2 : ℝ)) = Real.sqrt := by
      ext z; exact (Real.sqrt_eq_rpow z).symm
    rw [hfn] at hd
    refine hd.congr_deriv ?_
    have hpow : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le,
        ← Real.sqrt_eq_rpow]
    rw [hpow]; ring
  have hanti : AntitoneOn (fun x : ℝ ↦ Real.log x / Real.sqrt x) (Ici (Real.exp 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
      exact ((Real.continuousAt_log hx_pos.ne').div Real.continuous_sqrt.continuousAt
        (Real.sqrt_pos.mpr hx_pos).ne').continuousWithinAt
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) (interior_subset hx)
      exact ((Real.differentiableAt_log hx_pos.ne').div
        (hd_sqrt x hx_pos).differentiableAt
        (Real.sqrt_pos.mpr hx_pos).ne').differentiableWithinAt
    · intro x hx
      have hx_ge : Real.exp 2 ≤ x := interior_subset hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_ge
      have hlog_ge2 : 2 ≤ Real.log x := by
        have h1 := Real.log_le_log (Real.exp_pos 2) hx_ge
        rwa [Real.log_exp] at h1
      have hd_log : HasDerivAt Real.log (1 / x) x := by
        simpa [one_div] using Real.hasDerivAt_log hx_pos.ne'
      have hdiv : HasDerivAt (fun z : ℝ ↦ Real.log z / Real.sqrt z)
          (((1 / x) * Real.sqrt x - Real.log x * (1 / (2 * Real.sqrt x))) / Real.sqrt x ^ 2) x :=
        hd_log.div (hd_sqrt x hx_pos) (Real.sqrt_pos.mpr hx_pos).ne'
      rw [hdiv.deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hnum_eq : (1 / x) * Real.sqrt x - Real.log x * (1 / (2 * Real.sqrt x)) =
          (2 - Real.log x) / (2 * Real.sqrt x) := by
        set r := Real.sqrt x
        have hr : 0 < r := Real.sqrt_pos.mpr hx_pos
        have hx_eq : x = r ^ 2 := (Real.sq_sqrt hx_pos.le).symm
        rw [hx_eq]
        field_simp [hr.ne']
      rw [hnum_eq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact hanti hu (hu.trans huv) huv

private lemma exp_six_gt_bound : (403 : ℝ) < Real.exp 6 := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1 : Real.exp 6 = (Real.exp 1 ^ 2) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 : (7.389 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
  have h3 : (7.389 : ℝ) ^ 3 ≤ (Real.exp 1 ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h2.le 3
  linarith [show (403 : ℝ) < (7.389 : ℝ) ^ 3 by norm_num]

private lemma exp_two_le_rpow_one_third {t : ℝ} (ht : Real.exp 6 ≤ t) :
    Real.exp 2 ≤ t ^ (1 / 3 : ℝ) := by
  have h1 : (Real.exp 6) ^ (1 / 3 : ℝ) ≤ t ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (Real.exp_pos 6).le ht (by norm_num)
  have h2 : (Real.exp 6) ^ (1 / 3 : ℝ) = Real.exp 2 := by
    rw [← Real.exp_mul]; norm_num
  rwa [h2] at h1

private lemma inner_vdc_sum_le {t τ q X : ℝ} (hτ : 1 < τ) (hq : 2 ≤ q) (ht : Real.exp 6 ≤ t)
    (hX_lo : t ^ (1 / 3 : ℝ) ≤ X) (hX_hi : X ≤ t ^ (2 / 3 : ℝ))
    (hq_t : q * t ^ (-(1 / 3 : ℝ)) ≤ 1)
    {N₀ N₁ : ℕ} (hN₀_lt : X < (N₀ : ℝ) + 1)
    (hN₁_le : (N₁ : ℝ) ≤ τ * X) (hN₀_lt_N₁ : N₀ < N₁) :
    let L : ℕ := N₁ - N₀
    let M : ℕ := ⌊q * X / t ^ (1 / 3 : ℝ)⌋₊
    (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
      Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
        (fun K ↦ ‖∑ n ∈ Finset.Ioc N₀ (N₀ + K),
          Complex.exp (-Complex.I * (t : ℂ) *
            ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖)) ≤
      constA0 τ q * X := by
  intro L M
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hq_pos : 0 < q := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have he6_gt : (403 : ℝ) < Real.exp 6 := exp_six_gt_bound
  have ht_gt : (403 : ℝ) < t := lt_of_lt_of_le he6_gt ht
  have ht_pos : 0 < t := by linarith
  have he2_le_t13 : Real.exp 2 ≤ t ^ (1 / 3 : ℝ) := exp_two_le_rpow_one_third ht
  have hX_ge_e2 : Real.exp 2 ≤ X := he2_le_t13.trans hX_lo
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 2) hX_ge_e2
  have hX_ge1 : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hX_ge_e2
  have hL_le : (L : ℝ) ≤ (τ - 1) * X + 1 := by
    have hL_eq : (L : ℝ) = (N₁ : ℝ) - (N₀ : ℝ) := Nat.cast_sub (le_of_lt hN₀_lt_N₁)
    linarith
  have hNL_eq : N₀ + L = N₁ := Nat.add_sub_cancel' (le_of_lt hN₀_lt_N₁)
  have hM_le_real : (M : ℝ) ≤ q * X / t ^ (1 / 3 : ℝ) :=
    Nat.floor_le (by positivity)
  have hM_ge2 : 2 ≤ M := by
    refine Nat.le_floor ?_
    rw [Nat.cast_ofNat, le_div_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
    exact mul_le_mul hq hX_lo (Real.rpow_nonneg ht_pos.le _) (by linarith)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_le_X : (M : ℝ) ≤ X := by
    have h1 : q * X / t ^ (1 / 3 : ℝ) = (q * t ^ (-(1 / 3 : ℝ))) * X := by
      rw [Real.rpow_neg ht_pos.le, div_eq_mul_inv]; ring
    have h2 : (q * t ^ (-(1 / 3 : ℝ))) * X ≤ 1 * X :=
      mul_le_mul_of_nonneg_right hq_t hX_pos.le
    linarith
  have hterm_m : ∀ m ∈ Finset.Ico 1 M,
      (1 - (m : ℝ) / M) *
        Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
          (fun K ↦ ‖∑ n ∈ Finset.Ioc N₀ (N₀ + K),
            Complex.exp (-Complex.I * (t : ℂ) *
              ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖) ≤
      (1 / 5 : ℝ) *
        ((8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
            (Real.pi ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) *
              ((1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ)) +
          (8 * (τ + 1) ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
            (Real.pi ^ (1 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) *
              ((1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ)) +
          (8 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
            t ^ (1 / 2 : ℝ) * ((1 - (m : ℝ) / M) * (m : ℝ) ^ (-(1 / 2 : ℝ))) +
          (15 * (τ - 1) * t) / (Real.pi * X ^ 2) * ((1 - (m : ℝ) / M) * (m : ℝ)) +
          (15 * t) / (Real.pi * X ^ 3) * ((1 - (m : ℝ) / M) * (m : ℝ)) +
          15 * (1 - (m : ℝ) / M)) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.1
    have hm_le_X : (m : ℝ) ≤ X := (Nat.cast_le.mpr hm.2.le).trans hM_le_X
    have h1m_nn : 0 ≤ 1 - (m : ℝ) / M := by
      have : (m : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hm.2.le)
      linarith
    have h45 := lemma4_5 hτ ht_pos hX_pos hm.1 hm_le_X (by push_cast; exact hN₀_lt)
      (by rw [hNL_eq]; exact hN₁_le) hL_le
    refine (mul_le_mul_of_nonneg_left h45 h1m_nn).trans_eq ?_
    have hm_inv : ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (Real.rpow_neg hm_pos.le (1 / 2 : ℝ)).symm
    rw [div_eq_mul_inv (8 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)),
      mul_inv, hm_inv]
    ring
  refine (Finset.sum_le_sum hterm_m).trans ?_
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hM_ge1 : 1 ≤ M := by omega
  have hs12 := lemma4_6_sqrt M
  have hsm12 := lemma4_6_inv_sqrt M
  have hs1 := lemma4_6_linear hM_ge1
  have hs0 := lemma4_6_const hM_ge1
  have hM32_le : (M : ℝ) ^ (3 / 2 : ℝ) ≤ q ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ) / t ^ (1 / 2 : ℝ) := by
    calc (M : ℝ) ^ (3 / 2 : ℝ)
        ≤ (q * X / t ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hM_pos.le hM_le_real (by norm_num)
      _ = q ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ) / t ^ (1 / 2 : ℝ) := by
            rw [Real.div_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
              Real.mul_rpow hq_pos.le hX_pos.le, ← Real.rpow_mul ht_pos.le]
            norm_num
  have hM12_le : (M : ℝ) ^ (1 / 2 : ℝ) ≤ q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) / t ^ (1 / 6 : ℝ) := by
    calc (M : ℝ) ^ (1 / 2 : ℝ)
        ≤ (q * X / t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hM_pos.le hM_le_real (by norm_num)
      _ = q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) / t ^ (1 / 6 : ℝ) := by
            rw [Real.div_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
              Real.mul_rpow hq_pos.le hX_pos.le, ← Real.rpow_mul ht_pos.le]
            norm_num
  have hM2_le : (M : ℝ) ^ 2 ≤ q ^ 2 * X ^ 2 / t ^ (2 / 3 : ℝ) := by
    calc (M : ℝ) ^ 2
        ≤ (q * X / t ^ (1 / 3 : ℝ)) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_pos hM_pos, abs_of_pos (by positivity)]; exact hM_le_real)
      _ = q ^ 2 * X ^ 2 / t ^ (2 / 3 : ℝ) := by
            rw [div_pow, mul_pow, ← Real.rpow_natCast (t ^ (1 / 3 : ℝ)) 2,
              ← Real.rpow_mul ht_pos.le]
            norm_num
  have hτ1 : 0 < τ - 1 := by linarith
  have ht12_ne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  have hX12_ne : X ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
  have hX32_ne : X ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
  have hX_ne : X ≠ 0 := hX_pos.ne'
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have hpi12_ne : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpi_pos _).ne'
  have hX32_eq : X ^ (3 / 2 : ℝ) = X * X ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hX_pos, Real.rpow_one]
  have hb1 : (1 / 5 : ℝ) * ((8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
      (Real.pi ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) *
      (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ))) ≤
      (32 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (3 / 2 : ℝ)) /
        (75 * Real.pi ^ (1 / 2 : ℝ)) * X := by
    have h1 : (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ)) ≤
        (4 / 15 : ℝ) * (q ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ) / t ^ (1 / 2 : ℝ)) :=
      hs12.trans (mul_le_mul_of_nonneg_left hM32_le (by norm_num))
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)).trans_eq ?_
    rw [hX32_eq]
    field_simp [hpi12_ne, hX12_ne, ht12_ne]
    ring
  have hb2 : (1 / 5 : ℝ) * ((8 * (τ + 1) ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
      (Real.pi ^ (1 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) *
      (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ))) ≤
      (32 * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (3 / 2 : ℝ)) /
        (75 * Real.pi ^ (1 / 2 : ℝ)) * X := by
    have h1 : (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ)) ≤
        (4 / 15 : ℝ) * (q ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ) / t ^ (1 / 2 : ℝ)) :=
      hs12.trans (mul_le_mul_of_nonneg_left hM32_le (by norm_num))
    have h2 : (1 / 5 : ℝ) * ((8 * (τ + 1) ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
        (Real.pi ^ (1 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) *
        ((4 / 15 : ℝ) * (q ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ) / t ^ (1 / 2 : ℝ)))) =
        (32 * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (3 / 2 : ℝ)) /
          (75 * Real.pi ^ (1 / 2 : ℝ)) * 1 := by
      field_simp [hpi12_ne, hX32_ne, ht12_ne]
      ring
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)).trans ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_left hX_ge1 (by positivity)
  have hb3 : (1 / 5 : ℝ) * ((8 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
      t ^ (1 / 2 : ℝ) *
      (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) ≤
      (32 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) / 15 * X := by
    have h1 : (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        (4 / 3 : ℝ) * (q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) / t ^ (1 / 6 : ℝ)) :=
      hsm12.trans (mul_le_mul_of_nonneg_left hM12_le (by norm_num))
    have hX2_eq : X ^ (3 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X * X := by
      rw [← Real.rpow_add hX_pos, show (3 / 2 : ℝ) + (1 / 2 : ℝ) = 2 by norm_num,
        Real.rpow_two]
      ring
    have ht23_eq : t ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) = t ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have h2 : (1 / 5 : ℝ) * ((8 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
        t ^ (1 / 2 : ℝ) *
        ((4 / 3 : ℝ) * (q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) / t ^ (1 / 6 : ℝ)))) =
        (32 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) / 15 *
          (X * (X / t ^ (2 / 3 : ℝ))) := by
      calc (1 / 5 : ℝ) * ((8 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
            t ^ (1 / 2 : ℝ) *
            ((4 / 3 : ℝ) * (q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) / t ^ (1 / 6 : ℝ))))
          = (32 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) / 15 *
              ((X ^ (3 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) / (t ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ))) := by
              ring
        _ = (32 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) / 15 *
              (X * (X / t ^ (2 / 3 : ℝ))) := by
              rw [hX2_eq, ht23_eq]; ring
    have hX_div_le : X / t ^ (2 / 3 : ℝ) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos ht_pos _)).mpr hX_hi
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)).trans ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hX_pos.le hX_div_le) (by positivity)
  have hb4 : (1 / 5 : ℝ) * ((15 * (τ - 1) * t) / (Real.pi * X ^ 2) *
      (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ))) ≤
      ((τ - 1) * q ^ 2) / (2 * Real.pi) * X := by
    have h1 : (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ)) ≤
        (1 / 6 : ℝ) * (q ^ 2 * X ^ 2 / t ^ (2 / 3 : ℝ)) :=
      hs1.trans (mul_le_mul_of_nonneg_left hM2_le (by norm_num))
    have ht13_eq : t / t ^ (2 / 3 : ℝ) = t ^ (1 / 3 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
      calc t * t ^ (-(2 / 3 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
        _ = t ^ (1 + -(2 / 3 : ℝ)) := (Real.rpow_add ht_pos 1 _).symm
        _ = t ^ (1 / 3 : ℝ) := by norm_num
    have h2 : (1 / 5 : ℝ) * ((15 * (τ - 1) * t) / (Real.pi * X ^ 2) *
        ((1 / 6 : ℝ) * (q ^ 2 * X ^ 2 / t ^ (2 / 3 : ℝ)))) =
        ((τ - 1) * q ^ 2) / (2 * Real.pi) * t ^ (1 / 3 : ℝ) := by
      have ht23_ne : t ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      calc (1 / 5 : ℝ) * ((15 * (τ - 1) * t) / (Real.pi * X ^ 2) *
            ((1 / 6 : ℝ) * (q ^ 2 * X ^ 2 / t ^ (2 / 3 : ℝ))))
          = ((τ - 1) * q ^ 2) / (2 * Real.pi) * (X ^ 2 / X ^ 2) * (t / t ^ (2 / 3 : ℝ)) := by
              field_simp [hpi_ne, hX_ne, ht23_ne]
              ring
        _ = ((τ - 1) * q ^ 2) / (2 * Real.pi) * t ^ (1 / 3 : ℝ) := by
              rw [div_self (sq_pos_of_pos hX_pos).ne', mul_one, ht13_eq]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)).trans ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_left hX_lo (by positivity)
  have hb5 : (1 / 5 : ℝ) * ((15 * t) / (Real.pi * X ^ 3) *
      (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ))) ≤
      q ^ 2 / (2 * Real.pi) * X := by
    have h1 : (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ)) ≤
        (1 / 6 : ℝ) * (q ^ 2 * X ^ 2 / t ^ (2 / 3 : ℝ)) :=
      hs1.trans (mul_le_mul_of_nonneg_left hM2_le (by norm_num))
    have ht13_eq : t / t ^ (2 / 3 : ℝ) = t ^ (1 / 3 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
      calc t * t ^ (-(2 / 3 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
        _ = t ^ (1 + -(2 / 3 : ℝ)) := (Real.rpow_add ht_pos 1 _).symm
        _ = t ^ (1 / 3 : ℝ) := by norm_num
    have h2 : (1 / 5 : ℝ) * ((15 * t) / (Real.pi * X ^ 3) *
        ((1 / 6 : ℝ) * (q ^ 2 * X ^ 2 / t ^ (2 / 3 : ℝ)))) =
        (q ^ 2 / (2 * Real.pi) * t ^ (1 / 3 : ℝ)) * X⁻¹ := by
      have ht23_ne : t ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      have hX3 : X ^ 3 = X ^ 2 * X := by ring
      rw [hX3]
      calc (1 / 5 : ℝ) * ((15 * t) / (Real.pi * (X ^ 2 * X)) *
            ((1 / 6 : ℝ) * (q ^ 2 * X ^ 2 / t ^ (2 / 3 : ℝ))))
          = (q ^ 2 / (2 * Real.pi) * (t / t ^ (2 / 3 : ℝ))) * (X ^ 2 / X ^ 2) * X⁻¹ := by
              field_simp [hpi_ne, hX_ne, ht23_ne]
              ring
        _ = (q ^ 2 / (2 * Real.pi) * t ^ (1 / 3 : ℝ)) * X⁻¹ := by
              rw [div_self (sq_pos_of_pos hX_pos).ne', mul_one, ht13_eq]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)).trans ?_
    rw [h2]
    calc (q ^ 2 / (2 * Real.pi) * t ^ (1 / 3 : ℝ)) * X⁻¹
        ≤ (q ^ 2 / (2 * Real.pi) * X) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hX_lo (by positivity))
              (inv_le_one_of_one_le₀ hX_ge1) (inv_nonneg.mpr hX_pos.le) (by positivity)
      _ = q ^ 2 / (2 * Real.pi) * X := mul_one _
  have hb6 : (1 / 5 : ℝ) * (15 * (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M))) ≤
      (3 / 2 : ℝ) * q * X := by
    have h1 : (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M)) ≤ (1 / 2 : ℝ) * X :=
      hs0.trans (mul_le_mul_of_nonneg_left hM_le_X (by norm_num))
    have h2 : (1 / 5 : ℝ) * (15 * ((1 / 2 : ℝ) * X)) = (3 / 2 : ℝ) * 1 * X := by ring
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)).trans ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
      hX_pos.le
  have hsum_coeff :
      (32 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (3 / 2 : ℝ)) /
          (75 * Real.pi ^ (1 / 2 : ℝ)) * X +
        (32 * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (3 / 2 : ℝ)) /
          (75 * Real.pi ^ (1 / 2 : ℝ)) * X +
        (32 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) / 15 * X +
        ((τ - 1) * q ^ 2) / (2 * Real.pi) * X +
        q ^ 2 / (2 * Real.pi) * X +
        (3 / 2 : ℝ) * q * X = constA0 τ q * X := by
    dsimp [constA0]; ring
  have hdist : (1 / 5 : ℝ) *
      ((8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
          (Real.pi ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ)) +
        (8 * (τ + 1) ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
          (Real.pi ^ (1 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ)) +
        (8 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
          t ^ (1 / 2 : ℝ) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (-(1 / 2 : ℝ))) +
        (15 * (τ - 1) * t) / (Real.pi * X ^ 2) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ)) +
        (15 * t) / (Real.pi * X ^ 3) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ)) +
        15 * (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M))) =
      (1 / 5 : ℝ) * ((8 * (τ - 1) * (τ + 1) ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
          (Real.pi ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ))) +
      (1 / 5 : ℝ) * ((8 * (τ + 1) ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) /
          (Real.pi ^ (1 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ))) +
      (1 / 5 : ℝ) * ((8 * Real.pi ^ (1 / 2 : ℝ) * (τ + 1) ^ (3 / 2 : ℝ) * X ^ (3 / 2 : ℝ)) /
          t ^ (1 / 2 : ℝ) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) +
      (1 / 5 : ℝ) * ((15 * (τ - 1) * t) / (Real.pi * X ^ 2) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ))) +
      (1 / 5 : ℝ) * ((15 * t) / (Real.pi * X ^ 3) *
          (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ))) +
      (1 / 5 : ℝ) * (15 * (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M))) := by ring
  linarith

private lemma dyadic_block_bound_lemma4_7 {t τ q t₂ X : ℝ} (hτ : 1 < τ) (hq : 2 ≤ q)
    (ht₂ : Real.exp 6 ≤ t₂) (hq_t₂ : q * t₂ ^ (-(1 / 3 : ℝ)) ≤ 1)
    (ht₂_lt_t : t₂ < t) (hX_lo : t ^ (1 / 3 : ℝ) ≤ X) (hX_hi : X ≤ t ^ (2 / 3 : ℝ))
    {N₀ N₁ : ℕ} (hN₀_lt : X < (N₀ : ℝ) + 1)
    (hN₁_le : (N₁ : ℝ) ≤ τ * X) (hN₀_lt_N₁ : N₀ < N₁) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖∑ n ∈ Finset.Ioc N₀ N₁, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log X := by
  intro s
  have ht : Real.exp 6 ≤ t := ht₂.trans ht₂_lt_t.le
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hq_pos : 0 < q := by linarith
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le (Real.exp_pos 6) ht₂
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have he6_gt : (403 : ℝ) < Real.exp 6 := exp_six_gt_bound
  have ht_gt : (403 : ℝ) < t := lt_of_lt_of_le he6_gt ht
  have ht_pos : 0 < t := by linarith
  have he2_le_t13 : Real.exp 2 ≤ t ^ (1 / 3 : ℝ) := exp_two_le_rpow_one_third ht
  have hX_ge_e2 : Real.exp 2 ≤ X := he2_le_t13.trans hX_lo
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 2) hX_ge_e2
  have hX_ge1 : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hX_ge_e2
  have hq_t : q * t ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    have h1 : t ^ (-(1 / 3 : ℝ)) ≤ t₂ ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht₂_pos ht₂_lt_t.le (by norm_num)
    exact (mul_le_mul_of_nonneg_left h1 hq_pos.le).trans hq_t₂
  let L : ℕ := N₁ - N₀
  have hL : 1 ≤ L := by omega
  have hL_le : (L : ℝ) ≤ (τ - 1) * X + 1 := by
    have hL_eq : (L : ℝ) = (N₁ : ℝ) - (N₀ : ℝ) := Nat.cast_sub (le_of_lt hN₀_lt_N₁)
    linarith
  let M : ℕ := ⌊q * X / t ^ (1 / 3 : ℝ)⌋₊
  have hM_le_real : (M : ℝ) ≤ q * X / t ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hM_le : (M : ℝ) ≤ q * t₂ ^ (-(1 / 3 : ℝ)) * X := by
    have h1 : q * X / t ^ (1 / 3 : ℝ) = (q * t ^ (-(1 / 3 : ℝ))) * X := by
      rw [Real.rpow_neg ht_pos.le, div_eq_mul_inv]; ring
    have h2 : (q * t ^ (-(1 / 3 : ℝ))) * X ≤ (q * t₂ ^ (-(1 / 3 : ℝ))) * X := by
      refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht₂_pos ht₂_lt_t.le (by norm_num)) hq_pos.le
    linarith
  have hM_ge1 : 1 ≤ M := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
    have h1 : 1 * t ^ (1 / 3 : ℝ) ≤ q * X :=
      mul_le_mul (by linarith) hX_lo (Real.rpow_nonneg ht_pos.le _) hq_pos.le
    linarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_ge1
  have hreindex : (∑ n ∈ Finset.Ioc N₀ N₁, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ m ∈ Finset.Icc 1 L,
        ((Real.log ((N₀ + m : ℕ) : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-(t * Real.log ((N₀ + m : ℕ) : ℝ)) : ℝ)) := by
    refine Finset.sum_bij (fun n _ ↦ n - N₀) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
    · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Ioc] at hn₁ hn₂; omega
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨N₀ + m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left N₀ m⟩
    · intro n hn
      rw [Finset.mem_Ioc] at hn
      have hadd : N₀ + (n - N₀) = n := Nat.add_sub_cancel' (le_of_lt hn.1)
      rw [hadd]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcpow : ((n : ℕ) : ℂ) ^ (-s) =
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (-(t * Real.log (n : ℝ)) : ℝ)) := by
        rw [← Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.ofReal_log hn_pos.le]
        have hexp_eq : (Real.log (n : ℝ) : ℂ) * (-s) =
            ((Real.log (n : ℝ) * (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
              Complex.I * (-(t * Real.log (n : ℝ)) : ℝ) := by
          dsimp [s]; push_cast; ring
        rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hn_pos]
      rw [hcpow, Real.rpow_neg hn_pos.le, Complex.ofReal_inv, ← mul_assoc, ← div_eq_mul_inv,
        ← Complex.ofReal_div]
  rw [hreindex]
  have habel := norm_sum_mul_le_of_antitone_pos hL
    (fun m ↦ Real.log ((N₀ + m : ℕ) : ℝ) / ((N₀ + m : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (fun m ↦ -(t * Real.log ((N₀ + m : ℕ) : ℝ)))
    (by
      have hm1 : (8 : ℝ) ≤ ((N₀ + L : ℕ) : ℝ) := by
        have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have he2_gt : (7.389 : ℝ) < Real.exp 2 := by
          have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h1]; nlinarith
        have hlt_real : (7 : ℝ) < ((N₀ + L : ℕ) : ℝ) := by
          push_cast
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          linarith [hN₀_lt, hX_ge_e2, hL1]
        have hlt_nat : 7 < N₀ + L := by exact_mod_cast hlt_real
        exact_mod_cast (by omega : 8 ≤ N₀ + L)
      exact div_pos (Real.log_pos (by linarith)) (Real.rpow_pos_of_pos (by linarith) _))
    (fun i j hi hij hjL ↦ by
      have hi_ge : Real.exp 2 ≤ ((N₀ + i : ℕ) : ℝ) := by
        push_cast
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
        linarith
      have hij_le : ((N₀ + i : ℕ) : ℝ) ≤ ((N₀ + j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      exact log_div_rpow_half_antitone_t2 hi_ge hij_le)
  have hw1_le : Real.log ((N₀ + 1 : ℕ) : ℝ) / ((N₀ + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      Real.log X / X ^ (1 / 2 : ℝ) := by
    push_cast
    exact log_div_rpow_half_antitone_t2 hX_ge_e2 hN₀_lt.le
  have h44 := lemma4_4 (t := t) (N := N₀) hτ hq_pos ht₂_pos hX_pos hq_t₂ hL hM_ge1 hL_le hM_le
  have hcongr_sup : Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
      (fun K ↦ ‖∑ m ∈ Finset.Icc 1 K,
        Complex.exp (Complex.I * (-(t * Real.log ((N₀ + m : ℕ) : ℝ)) : ℝ))‖) =
      Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
        (fun K ↦ ‖∑ n ∈ Finset.Ioc N₀ (N₀ + K),
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))‖) := by
    refine Finset.sup'_congr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ rfl fun K _ ↦ ?_
    congr 1
    refine Finset.sum_bij (fun m _ ↦ N₀ + m) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ioc]; omega
    · intro m₁ _ m₂ _ h; omega
    · intro n hn; rw [Finset.mem_Ioc] at hn
      exact ⟨n - N₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel' (le_of_lt hn.1)⟩
    · intro m _; congr 1; push_cast; ring
  rw [hcongr_sup] at habel
  have hinner := inner_vdc_sum_le hτ hq ht hX_lo hX_hi hq_t hN₀_lt hN₁_le hN₀_lt_N₁
  have hM_inv_le : 1 / (M : ℝ) ^ (1 / 2 : ℝ) ≤
      (Real.sqrt 2 * t ^ (1 / 6 : ℝ)) / (q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by
    have hM_ge2_real : (2 : ℝ) ≤ q * X / t ^ (1 / 3 : ℝ) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
      exact mul_le_mul hq hX_lo (Real.rpow_nonneg ht_pos.le _) hq_pos.le
    have hM_ge2 : (2 : ℕ) ≤ M := Nat.le_floor hM_ge2_real
    have hM_gt : q * X / t ^ (1 / 3 : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM2_cast : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    have h1 : q * X / t ^ (1 / 3 : ℝ) ≤ 2 * (M : ℝ) := by linarith
    have h2 : (q * X / t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (M : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (q * X / t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) =
        (q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) / t ^ (1 / 6 : ℝ) := by
      rw [Real.div_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
        Real.mul_rpow hq_pos.le hX_pos.le, ← Real.rpow_mul ht_pos.le]
      norm_num
    have h4 : (2 * (M : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hM_pos.le, ← Real.sqrt_eq_rpow 2]
    rw [h3, h4, div_le_iff₀ (Real.rpow_pos_of_pos ht_pos _)] at h2
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hM_pos _) (by positivity)]
    linarith
  have hA0_nn : 0 ≤ constA0 τ q := by dsimp [constA0]; positivity
  have hSj_le : max 1 (Finset.sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
      (fun K ↦ ‖∑ n ∈ Finset.Ioc N₀ (N₀ + K),
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))‖)) ≤
      constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ) := by
    refine h44.trans ?_
    have hτ1 : 0 < τ - 1 := by linarith
    have hc1 : ((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ) ≤
        (τ + q * t₂ ^ (-(1 / 3 : ℝ))) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
      have h1 : (τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X ≤
          (τ + q * t₂ ^ (-(1 / 3 : ℝ))) * X := by linarith
      have hnn : 0 ≤ (τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X := by positivity
      calc ((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ)
          ≤ ((τ + q * t₂ ^ (-(1 / 3 : ℝ))) * X) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hnn h1 (by norm_num)
        _ = (τ + q * t₂ ^ (-(1 / 3 : ℝ))) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by positivity) hX_pos.le
    have hc2 : ((τ - 1) * X + 1) ^ (1 / 2 : ℝ) ≤ τ ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
      have h1 : (τ - 1) * X + 1 ≤ τ * X := by linarith
      have hnn : 0 ≤ (τ - 1) * X + 1 := by positivity
      calc ((τ - 1) * X + 1) ^ (1 / 2 : ℝ)
          ≤ (τ * X) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hnn h1 (by norm_num)
        _ = τ ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := Real.mul_rpow hτ_pos.le hX_pos.le
    have hc3 : (τ * X + 1) ^ (1 / 2 : ℝ) ≤ (τ + 1) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
      have h1 : τ * X + 1 ≤ (τ + 1) * X := by linarith
      calc (τ * X + 1) ^ (1 / 2 : ℝ)
          ≤ ((τ + 1) * X) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (τ + 1) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := Real.mul_rpow (by positivity) hX_pos.le
    have hc4 : (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
        Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
          (fun K ↦ ‖∑ n ∈ Finset.Ioc N₀ (N₀ + K),
            Complex.exp (-Complex.I * (t : ℂ) *
              ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖)) ^ (1 / 2 : ℝ) ≤
        (constA0 τ q) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
          Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
            (fun K ↦ ‖∑ n ∈ Finset.Ioc N₀ (N₀ + K),
              Complex.exp (-Complex.I * (t : ℂ) *
                ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖) := by
        refine Finset.sum_nonneg fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        have hm_le : (m : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hm.2.le)
        let gm : ℕ → ℝ := fun K ↦ ‖∑ n ∈ Finset.Ioc N₀ (N₀ + K),
          Complex.exp (-Complex.I * (t : ℂ) *
            ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖
        have hsup_nn : 0 ≤ Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩ gm :=
          (norm_nonneg _).trans (Finset.le_sup' gm (Finset.mem_Iic.mpr (Nat.zero_le L)))
        exact mul_nonneg (by linarith) hsup_nn
      exact (Real.rpow_le_rpow hsum_nn hinner (by norm_num)).trans_eq
        (Real.mul_rpow hA0_nn hX_pos.le)
    have hX12_ne : X ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
    have hq12_ne : q ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    have htermA : (((τ - 1) * X + 1 + q * t₂ ^ (-(1 / 3 : ℝ)) * X) ^ (1 / 2 : ℝ) *
        ((τ - 1) * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ) ≤
        ((Real.sqrt 2 * (τ + q * t₂ ^ (-(1 / 3 : ℝ))) ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ)) /
          q ^ (1 / 2 : ℝ)) * t ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ) := by
      rw [div_eq_mul_inv, ← one_div]
      refine (mul_le_mul (mul_le_mul hc1 hc2 (by positivity) (by positivity))
        hM_inv_le (by positivity) (by positivity)).trans_eq ?_
      field_simp [hq12_ne, hX12_ne]
    have htermB : ((2 ^ (1 / 2 : ℝ) * (τ * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ)) *
        (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
          Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
            (fun K ↦ ‖∑ n ∈ Finset.Ioc N₀ (N₀ + K),
              Complex.exp (-Complex.I * (t : ℂ) *
                ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖)) ^ (1 / 2 : ℝ) ≤
        ((2 * (τ + 1) ^ (1 / 2 : ℝ) * (constA0 τ q) ^ (1 / 2 : ℝ)) / q ^ (1 / 2 : ℝ)) *
          t ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ) := by
      have hpref : (2 ^ (1 / 2 : ℝ) * (τ * X + 1) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ (1 / 2 : ℝ) ≤
          (2 ^ (1 / 2 : ℝ) * ((τ + 1) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ))) *
            ((Real.sqrt 2 * t ^ (1 / 6 : ℝ)) / (q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ))) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hc3 (by positivity))
          hM_inv_le (by positivity) (by positivity)
      have hc4_nn : 0 ≤ (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
          Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
            (fun K ↦ ‖∑ n ∈ Finset.Ioc N₀ (N₀ + K),
              Complex.exp (-Complex.I * (t : ℂ) *
                ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖)) ^ (1 / 2 : ℝ) := by
        refine Real.rpow_nonneg (Finset.sum_nonneg fun m hm ↦ ?_) _
        rw [Finset.mem_Ico] at hm
        have hm_le : (m : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hm.2.le)
        let gm : ℕ → ℝ := fun K ↦ ‖∑ n ∈ Finset.Ioc N₀ (N₀ + K),
          Complex.exp (-Complex.I * (t : ℂ) *
            ((Real.log ((n + m : ℕ) : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ))‖
        exact mul_nonneg (by linarith)
          ((norm_nonneg _).trans (Finset.le_sup' gm (Finset.mem_Iic.mpr (Nat.zero_le L))))
      refine (mul_le_mul hpref hc4 hc4_nn (by positivity)).trans_eq ?_
      have hsq2_sq : 2 ^ (1 / 2 : ℝ) * Real.sqrt 2 = 2 := by
        rw [← Real.sqrt_eq_rpow 2]; exact Real.mul_self_sqrt (by norm_num)
      calc (2 ^ (1 / 2 : ℝ) * ((τ + 1) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ))) *
            ((Real.sqrt 2 * t ^ (1 / 6 : ℝ)) / (q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ))) *
            ((constA0 τ q) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ))
          = ((2 ^ (1 / 2 : ℝ) * Real.sqrt 2) * (τ + 1) ^ (1 / 2 : ℝ) *
              (constA0 τ q) ^ (1 / 2 : ℝ)) / q ^ (1 / 2 : ℝ) *
              (X ^ (1 / 2 : ℝ) / X ^ (1 / 2 : ℝ)) * t ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ) := by ring
        _ = ((2 * (τ + 1) ^ (1 / 2 : ℝ) * (constA0 τ q) ^ (1 / 2 : ℝ)) / q ^ (1 / 2 : ℝ)) *
              t ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ) := by
              rw [hsq2_sq, div_self hX12_ne, mul_one]
    dsimp [constK0]
    linarith
  have hw1_nn : 0 ≤ Real.log ((N₀ + 1 : ℕ) : ℝ) / ((N₀ + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    push_cast
    have h1 : (1 : ℝ) ≤ (N₀ : ℝ) + 1 := by linarith
    exact div_nonneg (Real.log_nonneg h1) (Real.rpow_nonneg (by linarith) _)
  have hK0_nn : 0 ≤ constK0 τ q t₂ := by dsimp [constK0]; positivity
  refine habel.trans ((mul_le_mul hw1_le hSj_le (by positivity) (hw1_nn.trans hw1_le)).trans_eq ?_)
  have hX12_ne : X ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
  calc (Real.log X / X ^ (1 / 2 : ℝ)) * (constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ))
      = constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log X * (X ^ (1 / 2 : ℝ) / X ^ (1 / 2 : ℝ)) := by
          ring
    _ = constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log X := by
          rw [div_self hX12_ne, mul_one]

/-! ### Lemma 4.7 and Theorem 1.2 -/

/-- **Lemma 4.7** (`\label{lemma4.7}`, Eqs. `\label{19}`–`\label{20}`, lines 514–538):
for `1 < τ`, `2 ≤ q`, `exp 6 ≤ t₂`, `q * t₂^{-(1/3)} ≤ 1`, and `exp 6 ≤ t`,
`‖∑_{t^{1/3} < n ≤ t^{2/3}} (log n) / n^{1/2 + i t}‖` satisfies Lemma `\label{lemma4.7}`. -/
theorem lemma4_7 {t τ q t₂ : ℝ} (hτ : 1 < τ) (hq : 2 ≤ q) (ht₂ : Real.exp 6 ≤ t₂)
    (hq_t₂ : q * t₂ ^ (-(1 / 3 : ℝ)) ≤ 1) (ht : Real.exp 6 ≤ t) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      constc1 τ q t₂ * t ^ (1 / 6 : ℝ) * (Real.log t) ^ 2 +
      constc2 τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log t +
      constc3 τ q t₂ * t ^ (1 / 6 : ℝ) +
      constc4 τ t₂ * (Real.log t) ^ 2 +
      constc5 τ q t₂ * Real.log t +
      constc6 τ q t₂ := by
  intro s
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hq_pos : 0 < q := by linarith
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le (Real.exp_pos 6) ht₂
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 6) ht
  have ht_ge1 : 1 ≤ t := (Real.one_le_exp (by norm_num)).trans ht
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht_ge1
  have hlogτ_pos : 0 < Real.log τ := Real.log_pos hτ
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := constc_nonneg hτ hq_pos ht₂_pos
  by_cases ht_small : t ≤ t₂
  · have hu_ge_e2 : Real.exp 2 ≤ t₂ ^ (2 / 3 : ℝ) := by
      have h1 : (Real.exp 6) ^ (2 / 3 : ℝ) ≤ t₂ ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (Real.exp_pos 6).le ht₂ (by norm_num)
      have h2 : (Real.exp 6) ^ (2 / 3 : ℝ) = Real.exp 4 := by
        rw [← Real.exp_mul]; norm_num
      rw [h2] at h1
      exact (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 4)).trans h1
    have hsub : Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊ ⊆
        Finset.Icc 1 ⌊t₂ ^ (2 / 3 : ℝ)⌋₊ := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc]
      have hpow_le : t ^ (2 / 3 : ℝ) ≤ t₂ ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow ht_pos.le ht_small (by norm_num)
      exact ⟨by omega, hn.2.trans (Nat.floor_le_floor hpow_le)⟩
    have htri : ‖∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊,
          (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        ∑ n ∈ Finset.Icc 1 ⌊t₂ ^ (2 / 3 : ℝ)⌋₊, Real.log n / Real.sqrt n := by
      calc ‖∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊,
              (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖
          ≤ ∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊,
              ‖(Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊, Real.log n / Real.sqrt n := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              rw [Finset.mem_Ioc] at hn
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
              have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Real.log_nonneg hn1),
                ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
              have hre : (-s).re = -(1 / 2 : ℝ) := by simp [s]
              rw [hre, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊t₂ ^ (2 / 3 : ℝ)⌋₊, Real.log n / Real.sqrt n :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦
                div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1))
                  (Real.sqrt_nonneg _)
    have hlow_sum : ∑ n ∈ Finset.Icc 1 ⌊t₂ ^ (2 / 3 : ℝ)⌋₊, Real.log n / Real.sqrt n ≤
        2 * (t₂ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) * Real.log (t₂ ^ (2 / 3 : ℝ)) -
          4 * (t₂ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) + 4.499 := by
      have h0 := norm_sum_Icc_one_floor_le hu_ge_e2 0
      dsimp only at h0
      have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊t₂ ^ (2 / 3 : ℝ)⌋₊,
          (Real.log n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) =
          ((∑ n ∈ Finset.Icc 1 ⌊t₂ ^ (2 / 3 : ℝ)⌋₊, Real.log n / Real.sqrt n : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
        rw [← Complex.ofReal_natCast,
          show -((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by simp,
          ← Complex.ofReal_cpow hn_pos.le, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow,
          div_eq_mul_inv, Complex.ofReal_mul]
      have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊t₂ ^ (2 / 3 : ℝ)⌋₊, Real.log n / Real.sqrt n :=
        Finset.sum_nonneg fun n hn ↦
          div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hn).1))
            (Real.sqrt_nonneg _)
      rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at h0
      exact h0
    have hc6_ge : 2 * (t₂ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) * Real.log (t₂ ^ (2 / 3 : ℝ)) -
        4 * (t₂ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) + 4.499 ≤ constc6 τ q t₂ := by
      have hpow : (t₂ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) = t₂ ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_mul ht₂_pos.le]; norm_num
      have hlog : Real.log (t₂ ^ (2 / 3 : ℝ)) = (2 / 3 : ℝ) * Real.log t₂ :=
        Real.log_rpow ht₂_pos _
      rw [hpow, hlog]
      dsimp [constc6]
      have heq : 2 * t₂ ^ (1 / 3 : ℝ) * ((2 / 3 : ℝ) * Real.log t₂) -
          4 * t₂ ^ (1 / 3 : ℝ) + 4.499 =
          2 * t₂ ^ (1 / 3 : ℝ) * ((2 / 3 : ℝ) * Real.log t₂ - 2) + 4.499 := by ring
      rw [heq]
      exact le_max_right 0 _
    have hother_nn : 0 ≤
        constc1 τ q t₂ * t ^ (1 / 6 : ℝ) * (Real.log t) ^ 2 +
        constc2 τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log t +
        constc3 τ q t₂ * t ^ (1 / 6 : ℝ) +
        constc4 τ t₂ * (Real.log t) ^ 2 +
        constc5 τ q t₂ * Real.log t := by
      have ht16_nn : 0 ≤ t ^ (1 / 6 : ℝ) := Real.rpow_nonneg ht_pos.le _
      have t1 : 0 ≤ constc1 τ q t₂ * t ^ (1 / 6 : ℝ) * (Real.log t) ^ 2 :=
        mul_nonneg (mul_nonneg hc1 ht16_nn) (sq_nonneg (Real.log t))
      have t2 : 0 ≤ constc2 τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log t :=
        mul_nonneg (mul_nonneg hc2 ht16_nn) hlogt_nn
      have t3 : 0 ≤ constc3 τ q t₂ * t ^ (1 / 6 : ℝ) := mul_nonneg hc3 ht16_nn
      have t4 : 0 ≤ constc4 τ t₂ * (Real.log t) ^ 2 :=
        mul_nonneg hc4 (sq_nonneg (Real.log t))
      have t5 : 0 ≤ constc5 τ q t₂ * Real.log t := mul_nonneg hc5 hlogt_nn
      linarith
    linarith
  push Not at ht_small
  let J : ℕ := ⌊Real.log t / (3 * Real.log τ)⌋₊ + 1
  have hJ_pos : 1 ≤ J := Nat.succ_pos _
  let X : ℕ → ℝ := fun j ↦ τ ^ j * t ^ (1 / 3 : ℝ)
  have hX_mono : Monotone X := fun i j hij ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hτ.le hij) (Real.rpow_nonneg ht_pos.le _)
  have hX_Jm1_le : X (J - 1) ≤ t ^ (2 / 3 : ℝ) := by
    dsimp [X]
    have hsub : J - 1 = ⌊Real.log t / (3 * Real.log τ)⌋₊ := Nat.add_sub_cancel _ 1
    rw [hsub]
    have hfl_le : (⌊Real.log t / (3 * Real.log τ)⌋₊ : ℝ) ≤ Real.log t / (3 * Real.log τ) :=
      Nat.floor_le (by positivity)
    rw [← Real.rpow_natCast τ, Real.rpow_def_of_pos hτ_pos, Real.rpow_def_of_pos ht_pos,
      Real.rpow_def_of_pos ht_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hfl_le hlogτ_pos.le
    have h2 : Real.log τ * (Real.log t / (3 * Real.log τ)) = (1 / 3 : ℝ) * Real.log t := by
      field_simp [hlogτ_pos.ne']
    linarith
  have ht23_lt_XJ : t ^ (2 / 3 : ℝ) < X J := by
    dsimp [X]
    have hJ_gt : Real.log t / (3 * Real.log τ) < (J : ℝ) := by
      dsimp [J]; push_cast; exact Nat.lt_floor_add_one _
    rw [← Real.rpow_natCast τ, Real.rpow_def_of_pos hτ_pos, Real.rpow_def_of_pos ht_pos,
      Real.rpow_def_of_pos ht_pos, ← Real.exp_add]
    refine Real.exp_lt_exp.mpr ?_
    have h1 := mul_lt_mul_of_pos_left hJ_gt hlogτ_pos
    have h2 : Real.log τ * (Real.log t / (3 * Real.log τ)) = (1 / 3 : ℝ) * Real.log t := by
      field_simp [hlogτ_pos.ne']
    linarith
  let N : ℕ → ℕ := fun j ↦ if j < J then ⌊X j⌋₊ else ⌊t ^ (2 / 3 : ℝ)⌋₊
  have hN0_eq : N 0 = ⌊t ^ (1 / 3 : ℝ)⌋₊ := by simp [N, X]
  have hNJ_eq : N J = ⌊t ^ (2 / 3 : ℝ)⌋₊ := by simp [N]
  have hN_mono : Monotone N := by
    intro i j hij
    dsimp [N]
    split_ifs with hi hj hj
    · exact Nat.floor_le_floor (hX_mono hij)
    · exact Nat.floor_le_floor ((hX_mono (by omega : i ≤ J - 1)).trans hX_Jm1_le)
    · omega
    · exact le_rfl
  have hpart : ∀ M : ℕ,
      (∑ n ∈ Finset.Ioc (N 0) (N M), (Real.log n : ℂ) * (n : ℂ) ^ (-s)) =
        ∑ j ∈ Finset.Icc 1 M,
          ∑ n ∈ Finset.Ioc (N (j - 1)) (N j), (Real.log n : ℂ) * (n : ℂ) ^ (-s) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : M + 1 ∉ Finset.Icc 1 M := by simp [Finset.mem_Icc]
      have hIoc : Finset.Ioc (N 0) (N (M + 1)) =
          Finset.Ioc (N 0) (N M) ∪ Finset.Ioc (N M) (N (M + 1)) := by
        have h0M : N 0 ≤ N M := hN_mono (Nat.zero_le M)
        have hMM1 : N M ≤ N (M + 1) := hN_mono (Nat.le_succ M)
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc (N 0) (N M)) (Finset.Ioc (N M) (N (M + 1))) := by
        rw [Finset.disjoint_left]; intro n hn1 hn2
        simp only [Finset.mem_Ioc] at hn1 hn2; omega
      rw [hIcc, Finset.sum_insert hnotmem, Nat.add_sub_cancel, hIoc,
        Finset.sum_union hdisj, ih, add_comm]
  have hblock_bound : ∀ j ∈ Finset.Icc 1 J,
      ‖∑ n ∈ Finset.Ioc (N (j - 1)) (N j), (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log (X (j - 1)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rcases hj with ⟨hj1, hjJ⟩
    have hX_lo : t ^ (1 / 3 : ℝ) ≤ X (j - 1) := by
      have h0 := hX_mono (Nat.zero_le (j - 1))
      simpa [X] using h0
    have hX_hi : X (j - 1) ≤ t ^ (2 / 3 : ℝ) :=
      (hX_mono (by omega : j - 1 ≤ J - 1)).trans hX_Jm1_le
    have hX_pos : 0 < X (j - 1) := lt_of_lt_of_le (Real.rpow_pos_of_pos ht_pos _) hX_lo
    have he2_le_t13 : Real.exp 2 ≤ t ^ (1 / 3 : ℝ) := exp_two_le_rpow_one_third ht
    have hX_ge1 : 1 ≤ X (j - 1) :=
      ((Real.one_le_exp (by norm_num)).trans he2_le_t13).trans hX_lo
    have hXj_eq : X j = τ * X (j - 1) := by
      dsimp [X]
      have hj_eq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj_eq, pow_succ']
      ring
    have hN_le : N (j - 1) ≤ N j := hN_mono (by omega)
    rcases eq_or_lt_of_le hN_le with hN_eq | hN_lt
    · rw [hN_eq, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      have hK0_nn : 0 ≤ constK0 τ q t₂ := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hA0_nn : 0 ≤ constA0 τ q := by dsimp [constA0]; positivity
        dsimp [constK0]; positivity
      have hlogX_nn : 0 ≤ Real.log (X (j - 1)) := Real.log_nonneg hX_ge1
      exact mul_nonneg (mul_nonneg hK0_nn (Real.rpow_nonneg ht_pos.le _)) hlogX_nn
    · have hN_jm1 : N (j - 1) = ⌊X (j - 1)⌋₊ := by
        dsimp [N]
        split_ifs with h
        · rfl
        · exact False.elim (h (by omega))
      have hN_jm1_lt : X (j - 1) < (N (j - 1) : ℝ) + 1 := by
        rw [hN_jm1]; exact Nat.lt_floor_add_one _
      have hN_j_le : (N j : ℝ) ≤ τ * X (j - 1) := by
        dsimp [N]
        split_ifs with hlt
        · exact (Nat.floor_le (by positivity)).trans hXj_eq.le
        · have hj_eq : j = J := by omega
          subst hj_eq
          exact (Nat.floor_le (Real.rpow_nonneg ht_pos.le _)).trans
            (ht23_lt_XJ.le.trans hXj_eq.le)
      exact dyadic_block_bound_lemma4_7 hτ hq ht₂ hq_t₂ ht_small hX_lo hX_hi
        hN_jm1_lt hN_j_le hN_lt
  have hlogX_le : ∀ j ∈ Finset.Icc 1 J, Real.log (X (j - 1)) ≤ (2 / 3 : ℝ) * Real.log t := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hX_pos : 0 < X (j - 1) := by dsimp [X]; positivity
    have hX_le : X (j - 1) ≤ t ^ (2 / 3 : ℝ) :=
      (hX_mono (by omega : j - 1 ≤ J - 1)).trans hX_Jm1_le
    calc Real.log (X (j - 1))
        ≤ Real.log (t ^ (2 / 3 : ℝ)) := Real.log_le_log hX_pos hX_le
      _ = (2 / 3 : ℝ) * Real.log t := Real.log_rpow ht_pos _
  have hJ_le : (J : ℝ) ≤ Real.log t / (3 * Real.log τ) + 1 := by
    dsimp [J]; push_cast
    linarith [Nat.floor_le (div_nonneg hlogt_nn (by positivity : 0 ≤ 3 * Real.log τ))]
  have hK0_nn : 0 ≤ constK0 τ q t₂ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hA0_nn : 0 ≤ constA0 τ q := by dsimp [constA0]; positivity
    dsimp [constK0]; positivity
  rw [← hN0_eq, ← hNJ_eq, hpart J]
  calc ‖∑ j ∈ Finset.Icc 1 J,
          ∑ n ∈ Finset.Ioc (N (j - 1)) (N j), (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖
      ≤ ∑ j ∈ Finset.Icc 1 J,
          ‖∑ n ∈ Finset.Ioc (N (j - 1)) (N j), (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 J, constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log (X (j - 1)) :=
          Finset.sum_le_sum hblock_bound
    _ ≤ ∑ _j ∈ Finset.Icc 1 J, constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * ((2 / 3 : ℝ) * Real.log t) :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hlogX_le j hj) (by positivity)
    _ = (J : ℝ) * (constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * ((2 / 3 : ℝ) * Real.log t)) := by
          simp [Nat.card_Icc]
    _ ≤ (Real.log t / (3 * Real.log τ) + 1) *
          (constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * ((2 / 3 : ℝ) * Real.log t)) :=
          mul_le_mul_of_nonneg_right hJ_le (mul_nonneg (mul_nonneg hK0_nn
            (Real.rpow_nonneg ht_pos.le _)) (mul_nonneg (by norm_num) hlogt_nn))
    _ ≤ constc1 τ q t₂ * t ^ (1 / 6 : ℝ) * (Real.log t) ^ 2 +
          constc2 τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log t +
          constc3 τ q t₂ * t ^ (1 / 6 : ℝ) +
          constc4 τ t₂ * (Real.log t) ^ 2 +
          constc5 τ q t₂ * Real.log t +
          constc6 τ q t₂ := by
          have heq_main : (Real.log t / (3 * Real.log τ) + 1) *
              (constK0 τ q t₂ * t ^ (1 / 6 : ℝ) * ((2 / 3 : ℝ) * Real.log t)) =
              constc1 τ q t₂ * t ^ (1 / 6 : ℝ) * (Real.log t) ^ 2 +
                constc2 τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log t := by
            dsimp [constc1, constc2]
            field_simp [hlogτ_pos.ne']
            ring
          have hc345 : constc3 τ q t₂ * t ^ (1 / 6 : ℝ) +
              constc4 τ t₂ * (Real.log t) ^ 2 +
              constc5 τ q t₂ * Real.log t = 0 := by
            simp [constc3, constc4, constc5]
          linarith

/-- **Theorem 1.2** (`\label{theorem1.2}`, Eqs. `\label{10}`, `\label{50}`–`\label{51}`, lines
83–89, 381–396 & 540–547):
for `1 < k`, `1 < τ`, `2 ≤ q`, `exp 3 ≤ t₁`, `exp 6 ≤ t₂`, `q * t₂^{-(1/3)} ≤ 1`, and `exp 6 ≤ t`,
`‖deriv riemannZeta (1/2 + i t)‖ ≤`
`Q₁ t^{1/6} (log t)^2 + Q₂ t^{1/6} log t + Q₃ t^{1/6} + Q₄ (log t)^2 + Q₅ log t + Q₆`. -/
theorem theorem1_2 {t k τ q t₁ t₂ : ℝ} (hk : 1 < k) (hτ : 1 < τ) (hq : 2 ≤ q)
    (ht₁ : Real.exp 3 ≤ t₁) (ht₂ : Real.exp 6 ≤ t₂) (hq_t₂ : q * t₂ ^ (-(1 / 3 : ℝ)) ≤ 1)
    (ht : Real.exp 6 ≤ t) :
    ‖deriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      constQ1 τ q t₂ * t ^ (1 / 6 : ℝ) * (Real.log t) ^ 2 +
      constQ2 k τ q t₂ * t ^ (1 / 6 : ℝ) * Real.log t +
      constQ3 k τ q t₂ * t ^ (1 / 6 : ℝ) +
      constQ4 τ t₂ * (Real.log t) ^ 2 +
      constQ5 k τ q t₂ * Real.log t +
      constQ6 k τ q t₁ t₂ := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let N : ℕ := ⌊t ^ 2⌋₊
  have he6_gt : (403 : ℝ) < Real.exp 6 := exp_six_gt_bound
  have ht_gt : (403 : ℝ) < t := lt_of_lt_of_le he6_gt ht
  have ht_pos : 0 < t := by linarith
  have ht_ge1 : 1 ≤ t := by linarith
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht_ge1
  have ht_ge_e3 : Real.exp 3 ≤ t :=
    (Real.exp_le_exp.mpr (by norm_num : (3 : ℝ) ≤ 6)).trans ht
  have ht_ge_e2 : Real.exp 2 ≤ t :=
    (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 6)).trans ht
  have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
  have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
  have hs_re : 0 < s.re := by simp [s]
  have hs_ne1 : s ≠ 1 := by
    intro h; have him := congrArg Complex.im h; simp [s] at him; linarith
  have hrep := deriv_riemannZeta_eq_neg_sum_add_err hN1 hs_re hs_ne1
  have h13_le_23 : ⌊t ^ (1 / 3 : ℝ)⌋₊ ≤ ⌊t ^ (2 / 3 : ℝ)⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num))
  have h23_le_1 : ⌊t ^ (2 / 3 : ℝ)⌋₊ ≤ ⌊t⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_self_of_one_le ht_ge1 (by norm_num))
  have h1_le_2 : ⌊t⌋₊ ≤ N := Nat.floor_le_floor ht_le_t2
  have hsplit : (∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) =
      (∑ n ∈ Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
      (∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
      (∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
      (∑ n ∈ Finset.Ioc ⌊t⌋₊ N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) := by
    have hset : Finset.Icc 1 N =
        Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊ ∪
        Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊ ∪
        Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊ ∪
        Finset.Ioc ⌊t⌋₊ N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hd1 : Disjoint (Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊)
        (Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hd2 : Disjoint (Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊ ∪
        Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊)
        (Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hd3 : Disjoint (Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊ ∪
        Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊ ∪
        Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊)
        (Finset.Ioc ⌊t⌋₊ N) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hset, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have htri : ‖deriv riemannZeta s‖ ≤
      ‖∑ n ∈ Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
      ‖∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
      ‖∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
      ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
      ‖zetaErrE N s‖ := by
    rw [hrep, hsplit]
    calc ‖-(∑ n ∈ Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
            ∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊,
              (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
            ∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
            ∑ n ∈ Finset.Ioc ⌊t⌋₊ N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) + zetaErrE N s‖
        ≤ ‖-(∑ n ∈ Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
              ∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊,
                (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
              ∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
              ∑ n ∈ Finset.Ioc ⌊t⌋₊ N, (Real.log n : ℂ) * (n : ℂ) ^ (-s))‖ +
            ‖zetaErrE N s‖ := norm_add_le _ _
      _ = ‖∑ n ∈ Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
            ∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊,
              (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
            ∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
            ∑ n ∈ Finset.Ioc ⌊t⌋₊ N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
            ‖zetaErrE N s‖ := by rw [norm_neg]
      _ ≤ ‖∑ n ∈ Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
            ∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊,
              (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
            ∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
            ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
            ‖zetaErrE N s‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖∑ n ∈ Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s) +
            ∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊,
              (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
            ‖∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
            ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
            ‖zetaErrE N s‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ‖∑ n ∈ Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
            ‖∑ n ∈ Finset.Ioc ⌊t ^ (1 / 3 : ℝ)⌋₊ ⌊t ^ (2 / 3 : ℝ)⌋₊,
              (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
            ‖∑ n ∈ Finset.Ioc ⌊t ^ (2 / 3 : ℝ)⌋₊ ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
            ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
            ‖zetaErrE N s‖ :=
            add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
  have hu_ge_e2 : Real.exp 2 ≤ t ^ (1 / 3 : ℝ) := by
    have h1 : (Real.exp 6) ^ (1 / 3 : ℝ) ≤ t ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (Real.exp_pos 6).le ht (by norm_num)
    have h2 : (Real.exp 6) ^ (1 / 3 : ℝ) = Real.exp 2 := by
      rw [← Real.exp_mul]; norm_num
    rwa [h2] at h1
  have hb_low : ‖∑ n ∈ Finset.Icc 1 ⌊t ^ (1 / 3 : ℝ)⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      (2 / 3 : ℝ) * t ^ (1 / 6 : ℝ) * Real.log t - 4 * t ^ (1 / 6 : ℝ) + 4.499 := by
    refine (norm_sum_Icc_one_floor_le hu_ge_e2 t).trans_eq ?_
    have hpow : (t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) = t ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_mul ht_pos.le]; norm_num
    have hlog : Real.log (t ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * Real.log t :=
      Real.log_rpow ht_pos _
    rw [hpow, hlog]
    ring
  have hb_47 := lemma4_7 hτ hq ht₂ hq_t₂ ht
  have hb_42 := lemma4_2 (k := k) (t₁ := t₁) hk ht₁ ht_ge_e3
  have hb_24 := lemma2_4 ht_ge_e2
  have hb_err := norm_zetaErrE_le_of_exp_six_le ht
  obtain ⟨_, _, _, _, hc5_nn, hc6_nn, hc7_nn, hc8_nn, hc9_nn, hc10_nn, hc11_nn⟩ :=
    constC_nonneg (t₁ := t₁) hk
  have ht_m16 : t ^ (-(1 / 6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht_ge1 (by norm_num)
  have ht_m12 : t ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht_ge1 (by norm_num)
  have ht_m13 : t ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht_ge1 (by norm_num)
  have ht_m23 : t ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht_ge1 (by norm_num)
  have hneg_pow1 : constC5 k * t ^ (-(1 / 6 : ℝ)) + constC6 k * t ^ (-(1 / 2 : ℝ)) +
      constC7 k * t ^ (-(1 / 3 : ℝ)) + constC8 k * t ^ (-(2 / 3 : ℝ)) ≤
      constC5 k + constC6 k + constC7 k + constC8 k := by
    have h1 := mul_le_of_le_one_right hc5_nn ht_m16
    have h2 := mul_le_of_le_one_right hc6_nn ht_m12
    have h3 := mul_le_of_le_one_right hc7_nn ht_m13
    have h4 := mul_le_of_le_one_right hc8_nn ht_m23
    linarith
  have hneg_pow2 : constC9 k * t ^ (-(2 / 3 : ℝ)) * Real.log t +
      constC10 k * t ^ (-(1 / 2 : ℝ)) * Real.log t +
      constC11 k * t ^ (-(1 / 3 : ℝ)) * Real.log t ≤
      (constC9 k + constC10 k + constC11 k) * Real.log t := by
    have h1 : constC9 k * t ^ (-(2 / 3 : ℝ)) ≤ constC9 k := mul_le_of_le_one_right hc9_nn ht_m23
    have h2 : constC10 k * t ^ (-(1 / 2 : ℝ)) ≤ constC10 k := mul_le_of_le_one_right hc10_nn ht_m12
    have h3 : constC11 k * t ^ (-(1 / 3 : ℝ)) ≤ constC11 k := mul_le_of_le_one_right hc11_nn ht_m13
    have hsum : constC9 k * t ^ (-(2 / 3 : ℝ)) + constC10 k * t ^ (-(1 / 2 : ℝ)) +
        constC11 k * t ^ (-(1 / 3 : ℝ)) ≤ constC9 k + constC10 k + constC11 k := by linarith
    have hmul := mul_le_mul_of_nonneg_right hsum hlogt_nn
    linarith [show constC9 k * t ^ (-(2 / 3 : ℝ)) * Real.log t +
        constC10 k * t ^ (-(1 / 2 : ℝ)) * Real.log t +
        constC11 k * t ^ (-(1 / 3 : ℝ)) * Real.log t =
      (constC9 k * t ^ (-(2 / 3 : ℝ)) + constC10 k * t ^ (-(1 / 2 : ℝ)) +
        constC11 k * t ^ (-(1 / 3 : ℝ))) * Real.log t by ring]
  have hq3_le : (constC2 k + constc3 τ q t₂ - 4) * t ^ (1 / 6 : ℝ) ≤
      constQ3 k τ q t₂ * t ^ (1 / 6 : ℝ) := by
    dsimp [constQ3]
    exact mul_le_mul_of_nonneg_right (le_max_right 0 _) (Real.rpow_nonneg ht_pos.le _)
  have hlogt_extra : 8.001 * Real.log t ≤ 8.047 * Real.log t :=
    mul_le_mul_of_nonneg_right (by norm_num) hlogt_nn
  rw [show ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = s from rfl]
  dsimp [constQ1, constQ2, constQ4, constQ5, constQ6]
  linarith

/-- Concrete specialization of `theorem1_2` at `k = 2`, `τ = 2`, `q = 2`, `t₁ = exp 3`,
`t₂ = exp 6`, witnessing joint satisfiability of all parameter hypotheses in Theorem 1.2 for
every `t ≥ exp 6`. -/
theorem theorem1_2_default {t : ℝ} (ht : Real.exp 6 ≤ t) :
    ‖deriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      constQ1 2 2 (Real.exp 6) * t ^ (1 / 6 : ℝ) * (Real.log t) ^ 2 +
      constQ2 2 2 2 (Real.exp 6) * t ^ (1 / 6 : ℝ) * Real.log t +
      constQ3 2 2 2 (Real.exp 6) * t ^ (1 / 6 : ℝ) +
      constQ4 2 (Real.exp 6) * (Real.log t) ^ 2 +
      constQ5 2 2 2 (Real.exp 6) * Real.log t +
      constQ6 2 2 2 (Real.exp 3) (Real.exp 6) := by
  have hqt2 : (2 : ℝ) * (Real.exp 6) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    have hpow : (Real.exp 6) ^ (-(1 / 3 : ℝ)) = Real.exp (-2 : ℝ) := by
      rw [← Real.exp_mul]; norm_num
    have hgt2 : (2 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2 : (2 : ℝ) * 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2
      linarith
    have hinv : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hgt2
    rw [hpow]
    linarith
  exact theorem1_2 (by norm_num) (by norm_num) le_rfl le_rfl le_rfl hqt2 ht

end Papers.arxiv_2510_02041
