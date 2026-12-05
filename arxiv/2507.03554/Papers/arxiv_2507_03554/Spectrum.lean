module
/- Source paper attribution (adapted work):
   Title: "On the weak uniform Diophantine exponent of a real number"
     (Russian original: "О слабой равномерной диофантовой экспоненте вещественного числа")
   Author: Oleg N. German (О. Н. Герман)
   Copyright © 2025 Oleg N. German
   Source: https://arxiv.org/abs/2507.03554 (arXiv:2507.03554v1, submitted 2025-07-04)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (see CC BY 4.0, Section 5).
   Adaptation notice: Adapted into an AI-generated Lean 4 formalization from the source preprint;
     no endorsement by the original author or licensor is implied. -/

public import PaperLib.NumberTheory.DiophantineApproximation.ContinuedFractionLimit
public import Papers.arxiv_2507_03554.RelativeHyperbolic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spectrum of the Weak Uniform Diophantine Exponent (`arXiv:2507.03554v1`, §6, Theorems 1–2)

This module formalizes Section 6 of `arXiv:2507.03554v1` and completes the proofs of **Theorem
2** and **Theorem 1**:

- **Equation (13)** (`\label{eq:next_partial_qoutient_definition}`,
  `weak_exp_real_number.tex:L830-832`): power-growth continued fraction `powerGrowthTheta γ` with
  $a_0 = 1$, $a_{k+1} = \lfloor q_k^\gamma \rfloor + 1$ ($\gamma > 0$), satisfying Equations
  (15)–(18) and realizing $\hat{\hat\omega}(\Lambda_{\theta_\gamma}) = \frac{\gamma}{2 + 2\gamma}$
   across $(0, 1/2)$.
- **Endpoint $0$** (`weak_exp_real_number.tex:L897`): any irrational $\theta > 1$ with bounded
  partial quotients (specifically $\varphi = \frac{1 + \sqrt{5}}{2}$) satisfies
  $\hat{\hat\omega}(\Lambda_\varphi) = 0$ and $\hat{\hat\omega}(\varphi) = 1$.
- **Equation (19)** (`\label{eq:next_partial_qoutient_definition_exponential}`,
  `weak_exp_real_number.tex:L900-903`): super-exponential continued fraction `superExpGrowthTheta`
  with $a_0 = 1$, $a_{k+1} = \lfloor q_k^k \rfloor + 1 = q_k^k + 1$, realizing
  $\hat{\hat\omega}(\Lambda_{\theta_{\mathrm{exp}}}) = \frac{1}{2}$ and
  $\hat{\hat\omega}(\theta_{\mathrm{exp}}) = 2$.
- **Theorem 2** (`spectrum_of_the_weak_for_lattices`, `weak_exp_real_number.tex:L427-429`):
  the spectrum of $\hat{\hat\omega}(\Lambda_\theta)$ over $\theta \in \mathbb{R} \setminus
  \mathbb{Q}$ is $[0, 1/2]$, and over $\theta \in \mathbb{R}$ is $[0, 1/2] \cup \{\infty\}$.
- **Theorem 1** (`spectrum_of_the_weak_for_a_real_number`, `weak_exp_real_number.tex:L209-211`):
  the spectrum of $\hat{\hat\omega}(\theta)$ over $\theta \in \mathbb{R} \setminus \mathbb{Q}$ is
  $[1, 2]$, and over $\theta \in \mathbb{R}$ is $[1, 2] \cup \{\infty\}$.
-/

@[expose] public section

namespace Papers.arxiv_2507_03554

open Filter Topology

/-! ### General convergent product bounds via consecutive denominators -/

private theorem mul_abs_den_convergent_mul_sub_num_bounds {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    ((θ.convergent k).den : ℝ) /
        (((θ.convergent k).den : ℝ) + ((θ.convergent (k + 1)).den : ℝ)) <
      ((θ.convergent k).den : ℝ) *
        |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| ∧
    ((θ.convergent k).den : ℝ) *
        |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| ≤
      ((θ.convergent k).den : ℝ) / ((θ.convergent (k + 1)).den : ℝ) := by
  set qk : ℝ := ((θ.convergent k).den : ℝ)
  set qk1 : ℝ := ((θ.convergent (k + 1)).den : ℝ)
  have hqk : 0 < qk := Nat.cast_pos.mpr (θ.convergent k).pos
  have hqk1 : 0 < qk1 := Nat.cast_pos.mpr (θ.convergent (k + 1)).pos
  have hrew : qk * |θ - (θ.convergent k : ℝ)| =
      |qk * θ - ((θ.convergent k).num : ℝ)| := by
    calc qk * |θ - (θ.convergent k : ℝ)| = |qk| * |θ - (θ.convergent k : ℝ)| := by
          rw [abs_of_pos hqk]
      _ = |qk * (θ - (θ.convergent k : ℝ))| := (abs_mul _ _).symm
      _ = |qk * θ - ((θ.convergent k).num : ℝ)| := by
          rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hqk.ne']
  constructor
  · have hlo := Real.one_div_lt_abs_sub_convergent hθ k
    have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlo hqk) hqk
    rw [hrew] at hmul
    have hlhs : qk * (qk * (1 / (qk * (qk + qk1)))) = qk / (qk + qk1) := by
      field_simp [hqk.ne', (add_pos hqk hqk1).ne']
    rwa [hlhs] at hmul
  · have hhi := Real.abs_sub_convergent_le θ k
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi hqk.le) hqk.le
    rw [hrew] at hmul
    have hrhs : qk * (qk * (1 / (qk * qk1))) = qk / qk1 := by
      field_simp [hqk.ne', hqk1.ne']
    rwa [hrhs] at hmul

/-! ### Power-growth continued fraction -/

/-- Auxiliary denominator-pair recursion `(q_{k-1}, q_k)` for the power-growth continued fraction
with $a_0 = 1$ and $a_{k+1} = \lfloor q_k^\gamma \rfloor + 1$. -/
noncomputable def powerGrowthPair (γ : ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let p := powerGrowthPair γ k
    (p.2, (⌊(p.2 : ℝ) ^ γ⌋₊ + 1) * p.2 + p.1)

/-- Partial-quotient sequence $a_{k+1} = \lfloor q_k^\gamma \rfloor + 1$
(`powerGrowthTail γ k`, `weak_exp_real_number.tex:L830-832`). -/
noncomputable def powerGrowthTail (γ : ℝ) (k : ℕ) : ℕ :=
  ⌊((powerGrowthPair γ k).2 : ℝ) ^ γ⌋₊ + 1

/-- Real number $\theta_\gamma = [1; a_1, a_2, \ldots]$ defined by Equation (13)
(`\label{eq:next_partial_qoutient_definition}`, `weak_exp_real_number.tex:L829-833`). -/
noncomputable def powerGrowthTheta (γ : ℝ) : ℝ :=
  Real.ofContFract 1 (powerGrowthTail γ)

theorem one_le_powerGrowthTail (γ : ℝ) (k : ℕ) : 1 ≤ powerGrowthTail γ k :=
  Nat.le_add_left 1 _

theorem irrational_powerGrowthTheta (γ : ℝ) : Irrational (powerGrowthTheta γ) :=
  Real.irrational_ofContFract 1 (one_le_powerGrowthTail γ)

theorem powerGrowthTheta_mem_Ioo (γ : ℝ) :
    1 < powerGrowthTheta γ ∧ powerGrowthTheta γ < 2 := by
  obtain ⟨h1, h2⟩ := Real.ofContFract_mem_Ioo 1 (one_le_powerGrowthTail γ)
  exact ⟨by simpa [powerGrowthTheta] using h1, by rw [powerGrowthTheta]; norm_num at h2; exact h2⟩

private theorem powerGrowthPair_eq_contDen (γ : ℝ) :
    powerGrowthPair γ 0 = (0, Real.contDen (powerGrowthTail γ) 0) ∧
      ∀ m : ℕ, powerGrowthPair γ (m + 1) =
        (Real.contDen (powerGrowthTail γ) m, Real.contDen (powerGrowthTail γ) (m + 1)) := by
  refine ⟨by simp [powerGrowthPair, Real.contDen_zero], fun m ↦ ?_⟩
  induction m with
  | zero =>
    simp [powerGrowthPair, Real.contDen_zero, Real.contDen_one, powerGrowthTail]
  | succ m ih =>
    have hm2 : (powerGrowthPair γ (m + 1)).2 = Real.contDen (powerGrowthTail γ) (m + 1) := by
      rw [ih]
    have hm1 : (powerGrowthPair γ (m + 1)).1 = Real.contDen (powerGrowthTail γ) m := by
      rw [ih]
    change ((powerGrowthPair γ (m + 1)).2,
        powerGrowthTail γ (m + 1) * (powerGrowthPair γ (m + 1)).2 +
          (powerGrowthPair γ (m + 1)).1) =
      (Real.contDen (powerGrowthTail γ) (m + 1), Real.contDen (powerGrowthTail γ) (m + 2))
    rw [hm2, hm1, Real.contDen_add_two]

theorem powerGrowthPair_snd_eq_contDen (γ : ℝ) (k : ℕ) :
    (powerGrowthPair γ k).2 = Real.contDen (powerGrowthTail γ) k := by
  cases k with
  | zero => simp [powerGrowthPair, Real.contDen_zero]
  | succ m => rw [(powerGrowthPair_eq_contDen γ).2 m]

/-- **Equation (13)** (`\label{eq:next_partial_qoutient_definition}`,
`weak_exp_real_number.tex:L830-832`): for every $k \in \mathbb{N}$, the $(k+1)$-st partial quotient
of `powerGrowthTheta γ` equals $\lfloor q_k^\gamma \rfloor + 1$. -/
theorem partialQuotient_powerGrowthTheta (γ : ℝ) (k : ℕ) :
    (powerGrowthTheta γ).partialQuotient k =
      ⌊(((powerGrowthTheta γ).convergent k).den : ℝ) ^ γ⌋₊ + 1 := by
  rw [powerGrowthTheta, Real.partialQuotient_ofContFract 1 (one_le_powerGrowthTail γ) k,
    Real.den_convergent_ofContFract 1 (one_le_powerGrowthTail γ) k]
  simp [powerGrowthTail, powerGrowthPair_snd_eq_contDen]

/-- **Equations (15)–(17)** (`\label{eq:bounds_for_the_product}`,
`weak_exp_real_number.tex:L840-858`) for
$\theta = \text{powerGrowthTheta } \gamma$ ($\gamma > 0$). -/
theorem powerGrowthTheta_den_and_err_bounds {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    let θ := powerGrowthTheta γ
    let qk : ℝ := ((θ.convergent k).den : ℝ)
    let qk1 : ℝ := ((θ.convergent (k + 1)).den : ℝ)
    qk ^ (1 + γ) < qk1 ∧
      qk1 < 3 * qk ^ (1 + γ) ∧
      1 / (qk ^ γ + 3) < qk * |qk * θ - ((θ.convergent k).num : ℝ)| ∧
      qk * |qk * θ - ((θ.convergent k).num : ℝ)| < 1 / qk ^ γ := by
  have hden_eq : ∀ n : ℕ,
      ((powerGrowthTheta γ).convergent n).den = Real.contDen (powerGrowthTail γ) n :=
    Real.den_convergent_ofContFract 1 (one_le_powerGrowthTail γ)
  have hq0 : ((powerGrowthTheta γ).convergent 0).den = 1 := by
    rw [hden_eq 0, Real.contDen_zero]
  have hq1 : ((powerGrowthTheta γ).convergent 1).den = 2 := by
    rw [hden_eq 1, Real.contDen_one, powerGrowthTail, powerGrowthPair]
    simp [Real.one_rpow]
  set θ := powerGrowthTheta γ
  set qk : ℝ := ((θ.convergent k).den : ℝ)
  set qk1 : ℝ := ((θ.convergent (k + 1)).den : ℝ)
  have hqk_ge1 : 1 ≤ qk := Nat.one_le_cast.mpr (θ.convergent k).pos
  have hqk_pos : 0 < qk := lt_of_lt_of_le zero_lt_one hqk_ge1
  have hqk_pow_ge1 : 1 ≤ qk ^ γ := Real.one_le_rpow hqk_ge1 hγ.le
  have hqk_pow_pos : 0 < qk ^ γ := lt_of_lt_of_le zero_lt_one hqk_pow_ge1
  have hpow_split : qk ^ (1 + γ) = qk ^ γ * qk := by
    rw [Real.rpow_add hqk_pos, Real.rpow_one, mul_comm]
  -- Establish qk ^ (1 + γ) < qk1, qk1 < 3 * qk ^ (1 + γ), and qk + qk1 ≤ (qk ^ γ + 3) * qk.
  have hden_tri :
      qk ^ (1 + γ) < qk1 ∧ qk1 < 3 * qk ^ (1 + γ) ∧ qk + qk1 ≤ (qk ^ γ + 3) * qk := by
    cases k with
    | zero =>
      have hqk_1 : qk = 1 := by simp only [qk, θ, hq0, Nat.cast_one]
      have hqk1_2 : qk1 = 2 := by simp only [qk1, θ, hq1, Nat.cast_ofNat]
      rw [hqk_1, hqk1_2, Real.one_rpow, Real.one_rpow]
      exact ⟨by norm_num, by norm_num, by norm_num⟩
    | succ m =>
      have hrec_nat : (θ.convergent (m + 2)).den =
          powerGrowthTail γ (m + 1) * (θ.convergent (m + 1)).den + (θ.convergent m).den := by
        rw [hden_eq (m + 2), hden_eq (m + 1), hden_eq m, Real.contDen_add_two]
      have hrec : qk1 = (powerGrowthTail γ (m + 1) : ℝ) * qk + ((θ.convergent m).den : ℝ) := by
        dsimp [qk1, qk]; exact_mod_cast hrec_nat
      have htail_eq : powerGrowthTail γ (m + 1) = ⌊qk ^ γ⌋₊ + 1 := by
        rw [powerGrowthTail, powerGrowthPair_snd_eq_contDen, ← hden_eq (m + 1)]
      have ha_gt : qk ^ γ < (powerGrowthTail γ (m + 1) : ℝ) := by
        rw [htail_eq]; push_cast; exact Nat.lt_floor_add_one (qk ^ γ)
      have ha_le : (powerGrowthTail γ (m + 1) : ℝ) ≤ qk ^ γ + 1 := by
        rw [htail_eq]; push_cast
        linarith [Nat.floor_le (Real.rpow_nonneg hqk_pos.le γ)]
      have hqm_pos : (1 : ℝ) ≤ ((θ.convergent m).den : ℝ) :=
        Nat.one_le_cast.mpr (θ.convergent m).pos
      have hqm_le_qk : ((θ.convergent m).den : ℝ) ≤ qk :=
        Nat.cast_le.mpr (Real.monotone_den_convergent θ m.le_succ)
      have hqk_ge2 : (2 : ℝ) ≤ qk := by
        have h1le : (θ.convergent 1).den ≤ (θ.convergent (m + 1)).den :=
          Real.monotone_den_convergent θ (by omega)
        rw [hq1] at h1le
        exact Nat.ofNat_le_cast.mpr h1le
      have hqk_pow_gt1 : 1 < qk ^ γ := by
        calc (1 : ℝ) = qk ^ (0 : ℝ) := (Real.rpow_zero qk).symm
          _ < qk ^ γ := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hγ
      refine ⟨?_, ?_, ?_⟩
      · rw [hpow_split, hrec]
        nlinarith
      · rw [hpow_split, hrec]
        nlinarith
      · rw [hrec]
        nlinarith
  have herr := mul_abs_den_convergent_mul_sub_num_bounds (irrational_powerGrowthTheta γ) k
  refine ⟨hden_tri.1, hden_tri.2.1, ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ herr.1
    have h1 : 1 / (qk ^ γ + 3) = qk / ((qk ^ γ + 3) * qk) := by
      field_simp [hqk_pos.ne', (by linarith : qk ^ γ + 3 ≠ 0)]
    rw [h1]
    exact div_le_div_of_nonneg_left hqk_pos.le
      (add_pos hqk_pos (lt_trans (Real.rpow_pos_of_pos hqk_pos _) hden_tri.1)) hden_tri.2.2
  · refine lt_of_le_of_lt herr.2 ?_
    have h1 : qk / qk ^ (1 + γ) = 1 / qk ^ γ := by
      rw [hpow_split]
      field_simp [hqk_pos.ne', hqk_pow_pos.ne']
    rw [← h1]
    exact div_lt_div_of_pos_left hqk_pos (Real.rpow_pos_of_pos hqk_pos _) hden_tri.1

/-- Section 6 (`weak_exp_real_number.tex:L891-893`): for every $\gamma > 0$,
$\hat{\hat\omega}(\Lambda_{\theta_\gamma}) = \frac{\gamma}{2 + 2\gamma}$. -/
theorem weakUniformLatticeExponent_powerGrowthTheta {γ : ℝ} (hγ : 0 < γ) :
    weakUniformLatticeExponent (thetaLattice (powerGrowthTheta γ)) =
      ((γ / (2 + 2 * γ) : ℝ) : EReal) := by
  set θ := powerGrowthTheta γ
  have hθ_irr : Irrational θ := irrational_powerGrowthTheta γ
  obtain ⟨hθ1, hθ2⟩ := powerGrowthTheta_mem_Ioo γ
  -- Step 1: verify Lemma 2's decay condition q_k |q_k θ - p_k| > 3 q_{k+1} |q_{k+1} θ - p_{k+1}|.
  have hden_top : Tendsto (fun k : ℕ ↦ ((θ.convergent k).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hθ_irr)
  have hdecay : ∀ᶠ k : ℕ in atTop,
      3 * ((θ.convergent (k + 1)).den : ℝ) *
          |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| <
        ((θ.convergent k).den : ℝ) *
          |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by
    have hpow_top : Tendsto (fun k : ℕ ↦ (((θ.convergent k).den : ℝ)) ^ (γ ^ 2)) atTop atTop :=
      (tendsto_rpow_atTop (pow_pos hγ 2)).comp hden_top
    filter_upwards [hpow_top.eventually (eventually_gt_atTop (12 : ℝ))] with k hk12
    obtain ⟨hq1_gt, -, herr_lo, -⟩ := powerGrowthTheta_den_and_err_bounds hγ k
    obtain ⟨-, -, -, herr1_hi⟩ := powerGrowthTheta_den_and_err_bounds hγ (k + 1)
    set qk : ℝ := ((θ.convergent k).den : ℝ)
    set qk1 : ℝ := ((θ.convergent (k + 1)).den : ℝ)
    have hqk_ge1 : 1 ≤ qk := Nat.one_le_cast.mpr (θ.convergent k).pos
    have hqk_pos : 0 < qk := lt_of_lt_of_le zero_lt_one hqk_ge1
    have hqk_pow_ge1 : 1 ≤ qk ^ γ := Real.one_le_rpow hqk_ge1 hγ.le
    -- Technical inequality (18): 3 * (qk ^ γ + 3) < qk ^ (γ * (1 + γ)) < qk1 ^ γ.
    have htech : 3 * (qk ^ γ + 3) < qk1 ^ γ := by
      have h1 : 3 * (qk ^ γ + 3) ≤ 12 * qk ^ γ := by linarith
      have h2 : 12 * qk ^ γ < qk ^ (γ ^ 2) * qk ^ γ :=
        mul_lt_mul_of_pos_right hk12 (lt_of_lt_of_le zero_lt_one hqk_pow_ge1)
      have h3 : qk ^ (γ ^ 2) * qk ^ γ = (qk ^ (1 + γ)) ^ γ := by
        rw [← Real.rpow_add hqk_pos, ← Real.rpow_mul hqk_pos.le]
        congr 1; ring
      have h4 : (qk ^ (1 + γ)) ^ γ < qk1 ^ γ :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hqk_pos.le _) hq1_gt hγ
      linarith
    have hqk1_pow_pos : 0 < qk1 ^ γ :=
      Real.rpow_pos_of_pos (lt_trans (Real.rpow_pos_of_pos hqk_pos _) hq1_gt) _
    have hfrac : 3 * (1 / qk1 ^ γ) < 1 / (qk ^ γ + 3) := by
      rw [mul_one_div, div_lt_div_iff₀ hqk1_pow_pos (by linarith)]
      linarith
    linarith
  -- Step 2: apply Corollary 1!
  rw [weakUniformLatticeExponent_thetaLattice_eq_sSup_convergents hθ_irr hθ1 hθ2 hdecay]
  let β_star : ℝ := γ / (2 + 2 * γ)
  have hβ_star_pos : 0 < β_star := div_pos hγ (by linarith)
  apply le_antisymm
  · refine erealSup_le fun β ⟨K, hK⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
    by_contra! hβ_gt
    have hβ_pos : 0 < β := lt_trans hβ_star_pos hβ_gt
    have hexp_pos : 0 < 2 * β * (1 + γ) - γ := by
      have h1 : γ < β * (2 + 2 * γ) := (div_lt_iff₀ (by linarith)).mp hβ_gt
      linarith
    have hpow_lim : Tendsto (fun k : ℕ ↦
        (((θ.convergent k).den : ℝ)) ^ (2 * β * (1 + γ) - γ)) atTop atTop :=
      (tendsto_rpow_atTop hexp_pos).comp hden_top
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      (hpow_lim.eventually (eventually_gt_atTop ((2 : ℝ) ^ (1 - 2 * β) + 1)))
    let k : ℕ := max K K₁
    have hpi_le := hK k (le_max_left K K₁)
    have hgt_pow := hK₁ k (le_max_right K K₁)
    obtain ⟨hq1_gt, -, herr_lo, -⟩ := powerGrowthTheta_den_and_err_bounds hγ k
    have hpi_bounds := geomMeanAbs_sq_convergentLatticeVec_bounds hθ_irr hθ1 hθ2 k
    set qk : ℝ := ((θ.convergent k).den : ℝ)
    set qk1 : ℝ := ((θ.convergent (k + 1)).den : ℝ)
    have hqk_ge1 : 1 ≤ qk := Nat.one_le_cast.mpr (θ.convergent k).pos
    have hqk_pos : 0 < qk := lt_of_lt_of_le zero_lt_one hqk_ge1
    have hqk_pow_ge1 : 1 ≤ qk ^ γ := Real.one_le_rpow hqk_ge1 hγ.le
    -- Lower bound: (1 / 2) * qk ^ (-γ) < Π(v_k)^2.
    have hpi_sq_lo : (1 / 2 : ℝ) * qk ^ (-γ) < geomMeanAbs (convergentLatticeVec θ k) ^ 2 := by
      have h1 : (1 / 2 : ℝ) * qk ^ (-γ) ≤ 2 * (1 / (qk ^ γ + 3)) := by
        rw [Real.rpow_neg hqk_pos.le, ← one_div, mul_one_div, mul_one_div]
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        linarith
      linarith [hpi_bounds.1, herr_lo]
    -- Upper bound: ‖v_{k+1}‖ > 2 * qk1 > 2 * qk ^ (1 + γ),
    -- so Π(v_k)^2 < (2 * qk ^ (1 + γ)) ^ (-2 * β).
    have hnorm_v1_gt : 2 * qk ^ (1 + γ) < ‖convergentLatticeVec θ (k + 1)‖ := by
      rw [norm_convergentLatticeVec_eq hθ_irr hθ1 (k + 1)]
      have hpq := den_le_num_convergent_of_one_lt hθ_irr hθ1 (k + 1)
      have hp_ge_q : qk1 ≤ ((θ.convergent (k + 1)).num : ℝ) := by
        simpa [qk1] using (Int.cast_le (R := ℝ)).mpr hpq
      have hqk1_pos : 1 ≤ qk1 := Nat.one_le_cast.mpr (θ.convergent (k + 1)).pos
      nlinarith
    have hnorm_v1_pos : 0 < ‖convergentLatticeVec θ (k + 1)‖ :=
      lt_trans (mul_pos zero_lt_two (Real.rpow_pos_of_pos hqk_pos _)) hnorm_v1_gt
    have hpi_sq_hi : geomMeanAbs (convergentLatticeVec θ k) ^ 2 <
        (2 : ℝ) ^ (-(2 * β)) * qk ^ (-(2 * β * (1 + γ))) := by
      have hsq_le : geomMeanAbs (convergentLatticeVec θ k) ^ 2 ≤
          (‖convergentLatticeVec θ (k + 1)‖ ^ (-β)) ^ 2 :=
        pow_le_pow_left₀ (geomMeanAbs_nonneg _) hpi_le 2
      have hrpow2 : (‖convergentLatticeVec θ (k + 1)‖ ^ (-β)) ^ 2 =
          ‖convergentLatticeVec θ (k + 1)‖ ^ (-(2 * β)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_v1_pos.le]
        congr 1; push_cast; ring
      have hlt_rpow : ‖convergentLatticeVec θ (k + 1)‖ ^ (-(2 * β)) <
          (2 * qk ^ (1 + γ)) ^ (-(2 * β)) := by
        rw [Real.rpow_neg hnorm_v1_pos.le,
          Real.rpow_neg (mul_pos zero_lt_two (Real.rpow_pos_of_pos hqk_pos _)).le]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (mul_pos zero_lt_two
          (Real.rpow_pos_of_pos hqk_pos _)) _)
          (Real.rpow_lt_rpow (mul_pos zero_lt_two (Real.rpow_pos_of_pos hqk_pos _)).le
            hnorm_v1_gt (by linarith))
      have hmul_rpow : (2 * qk ^ (1 + γ)) ^ (-(2 * β)) =
          (2 : ℝ) ^ (-(2 * β)) * qk ^ (-(2 * β * (1 + γ))) := by
        rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hqk_pos.le _),
          ← Real.rpow_mul hqk_pos.le]
        congr 2; ring
      linarith
    -- Combine lower and upper bounds on Π(v_k)^2 to get qk ^ (2β(1+γ) - γ) < 2 ^ (1 - 2β).
    have hcomb : (1 / 2 : ℝ) * qk ^ (-γ) <
        (2 : ℝ) ^ (-(2 * β)) * qk ^ (-(2 * β * (1 + γ))) := lt_trans hpi_sq_lo hpi_sq_hi
    have hmul_q : qk ^ (2 * β * (1 + γ) - γ) < (2 : ℝ) ^ (1 - 2 * β) := by
      have hpos_factor : 0 < (2 : ℝ) * qk ^ (2 * β * (1 + γ)) :=
        mul_pos zero_lt_two (Real.rpow_pos_of_pos hqk_pos _)
      have hm := mul_lt_mul_of_pos_left hcomb hpos_factor
      have hl : (2 : ℝ) * qk ^ (2 * β * (1 + γ)) * ((1 / 2 : ℝ) * qk ^ (-γ)) =
          qk ^ (2 * β * (1 + γ) - γ) := by
        calc (2 : ℝ) * qk ^ (2 * β * (1 + γ)) * ((1 / 2 : ℝ) * qk ^ (-γ))
            = qk ^ (2 * β * (1 + γ)) * qk ^ (-γ) := by ring
          _ = qk ^ (2 * β * (1 + γ) - γ) := by
              rw [← Real.rpow_add hqk_pos, sub_eq_add_neg]
      have hr : (2 : ℝ) * qk ^ (2 * β * (1 + γ)) *
            ((2 : ℝ) ^ (-(2 * β)) * qk ^ (-(2 * β * (1 + γ)))) = (2 : ℝ) ^ (1 - 2 * β) := by
        have hq_canc : qk ^ (2 * β * (1 + γ)) * qk ^ (-(2 * β * (1 + γ))) = 1 := by
          rw [← Real.rpow_add hqk_pos, add_neg_cancel, Real.rpow_zero]
        have h2_comb : (2 : ℝ) * (2 : ℝ) ^ (-(2 * β)) = (2 : ℝ) ^ (1 - 2 * β) := by
          calc (2 : ℝ) * (2 : ℝ) ^ (-(2 * β)) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 * β)) := by
                rw [Real.rpow_one]
            _ = (2 : ℝ) ^ (1 - 2 * β) := by
                rw [← Real.rpow_add zero_lt_two, sub_eq_add_neg]
        calc (2 : ℝ) * qk ^ (2 * β * (1 + γ)) *
              ((2 : ℝ) ^ (-(2 * β)) * qk ^ (-(2 * β * (1 + γ))))
            = ((2 : ℝ) * (2 : ℝ) ^ (-(2 * β))) *
                (qk ^ (2 * β * (1 + γ)) * qk ^ (-(2 * β * (1 + γ)))) := by ring
          _ = (2 : ℝ) ^ (1 - 2 * β) := by rw [hq_canc, mul_one, h2_comb]
      rwa [hl, hr] at hm
    linarith
  · -- Lower bound: show every β ∈ (0, β_star) belongs to the convergent exponent set!
    have hmem_lt : ∀ β : ℝ, 0 < β → β < β_star →
        ∃ K : ℕ, ∀ k ≥ K,
          geomMeanAbs (convergentLatticeVec θ k) ≤ ‖convergentLatticeVec θ (k + 1)‖ ^ (-β) := by
      intro β hβ_pos hβ_lt
      have hexp_pos : 0 < γ - 2 * β * (1 + γ) := by
        have h1 : β * (2 + 2 * γ) < γ := (lt_div_iff₀ (by linarith)).mp hβ_lt
        linarith
      have hlim0 : Tendsto (fun k : ℕ ↦
          5 * (15 : ℝ) ^ (2 * β) * (((θ.convergent k).den : ℝ)) ^ (-(γ - 2 * β * (1 + γ))))
          atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop hexp_pos).comp hden_top).const_mul
          (5 * (15 : ℝ) ^ (2 * β))
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim0.eventually (gt_mem_nhds zero_lt_one))
      refine ⟨K, fun k hk ↦ ?_⟩
      have hlt1 := hK k hk
      obtain ⟨-, hq1_lt, -, herr_hi⟩ := powerGrowthTheta_den_and_err_bounds hγ k
      have hpi_bounds := geomMeanAbs_sq_convergentLatticeVec_bounds hθ_irr hθ1 hθ2 k
      set qk : ℝ := ((θ.convergent k).den : ℝ)
      set qk1 : ℝ := ((θ.convergent (k + 1)).den : ℝ)
      have hqk_pos : 0 < qk := Nat.cast_pos.mpr (θ.convergent k).pos
      have hpi_sq_hi : geomMeanAbs (convergentLatticeVec θ k) ^ 2 < 5 * qk ^ (-γ) := by
        have h1 : 5 * (1 / qk ^ γ) = 5 * qk ^ (-γ) := by
          rw [Real.rpow_neg hqk_pos.le, one_div]
        linarith [hpi_bounds.2, herr_hi]
      -- Upper bound on ‖v_{k+1}‖: q_{k+1} + p_{k+1} θ < 5 * q_{k+1} < 15 * qk ^ (1 + γ).
      have hnorm_v1_pos : 0 < ‖convergentLatticeVec θ (k + 1)‖ :=
        lt_trans (by linarith) (theta_lt_norm_convergentLatticeVec hθ_irr hθ1 (k + 1))
      have hnorm_v1_lt : ‖convergentLatticeVec θ (k + 1)‖ < 15 * qk ^ (1 + γ) := by
        rw [norm_convergentLatticeVec_eq hθ_irr hθ1 (k + 1)]
        have hp_le_2q : ((θ.convergent (k + 1)).num : ℝ) ≤ 2 * qk1 := by
          have hZ := num_convergent_le_two_mul_den_of_lt_two hθ_irr hθ2 (k + 1)
          have hR : ((θ.convergent (k + 1)).num : ℝ) ≤
              ((2 * ((θ.convergent (k + 1)).den : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr hZ
          simpa [qk1] using hR
        have hqk1_pos : 1 ≤ qk1 := Nat.one_le_cast.mpr (θ.convergent (k + 1)).pos
        nlinarith
      have hsq_le : geomMeanAbs (convergentLatticeVec θ k) ^ 2 ≤
          (‖convergentLatticeVec θ (k + 1)‖ ^ (-β)) ^ 2 := by
        have hrpow2 : (‖convergentLatticeVec θ (k + 1)‖ ^ (-β)) ^ 2 =
            ‖convergentLatticeVec θ (k + 1)‖ ^ (-(2 * β)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_v1_pos.le]
          congr 1; push_cast; ring
        rw [hrpow2]
        have hrpow_lo : (15 * qk ^ (1 + γ)) ^ (-(2 * β)) ≤
            ‖convergentLatticeVec θ (k + 1)‖ ^ (-(2 * β)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hnorm_v1_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hnorm_v1_pos _)
            (Real.rpow_le_rpow hnorm_v1_pos.le hnorm_v1_lt.le (by linarith))
        have h15_split : (15 * qk ^ (1 + γ)) ^ (-(2 * β)) =
            (15 : ℝ) ^ (-(2 * β)) * qk ^ (-(2 * β * (1 + γ))) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hqk_pos.le _),
            ← Real.rpow_mul hqk_pos.le]
          congr 2; ring
        have h5_le : 5 * qk ^ (-γ) ≤ (15 : ℝ) ^ (-(2 * β)) * qk ^ (-(2 * β * (1 + γ))) := by
          have h15_pos : 0 < (15 : ℝ) ^ (2 * β) := Real.rpow_pos_of_pos (by norm_num) _
          have hmul1 : 5 * (15 : ℝ) ^ (2 * β) * qk ^ (-γ) ≤ qk ^ (-(2 * β * (1 + γ))) := by
            calc 5 * (15 : ℝ) ^ (2 * β) * qk ^ (-γ)
                = (5 * (15 : ℝ) ^ (2 * β) * qk ^ (-(γ - 2 * β * (1 + γ)))) *
                    qk ^ (-(2 * β * (1 + γ))) := by
                  rw [mul_assoc (5 * (15 : ℝ) ^ (2 * β)), ← Real.rpow_add hqk_pos]
                  congr 2; ring
              _ ≤ 1 * qk ^ (-(2 * β * (1 + γ))) :=
                  mul_le_mul_of_nonneg_right hlt1.le (Real.rpow_nonneg hqk_pos.le _)
              _ = qk ^ (-(2 * β * (1 + γ))) := one_mul _
          have h15_inv : (15 : ℝ) ^ (-(2 * β)) = ((15 : ℝ) ^ (2 * β))⁻¹ :=
            Real.rpow_neg (by norm_num) (2 * β)
          rw [h15_inv]
          calc 5 * qk ^ (-γ) = ((15 : ℝ) ^ (2 * β))⁻¹ * (5 * (15 : ℝ) ^ (2 * β) * qk ^ (-γ)) := by
                field_simp [h15_pos.ne']
            _ ≤ ((15 : ℝ) ^ (2 * β))⁻¹ * qk ^ (-(2 * β * (1 + γ))) :=
                mul_le_mul_of_nonneg_left hmul1 (inv_nonneg.mpr h15_pos.le)
        linarith
      nlinarith [geomMeanAbs_nonneg (convergentLatticeVec θ k),
        Real.rpow_nonneg hnorm_v1_pos.le (-β)]
    by_contra! hlt_sup
    induction hS : sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        ∃ K : ℕ, ∀ k ≥ K,
          geomMeanAbs (convergentLatticeVec θ k) ≤
            ‖convergentLatticeVec θ (k + 1)‖ ^ (-γ) }) using EReal.rec with
    | bot =>
      have hmem := hmem_lt (β_star / 2) (by linarith) (by linarith)
      have hle : (((β_star / 2 : ℝ)) : EReal) ≤ ⊥ := hS ▸ le_erealSup_of_mem hmem
      exact not_le_of_gt (EReal.bot_lt_coe _) hle
    | top =>
      rw [hS] at hlt_sup
      exact not_top_lt hlt_sup
    | coe b =>
      rw [hS] at hlt_sup
      have hb_lt : b < β_star := EReal.coe_lt_coe_iff.mp hlt_sup
      let β : ℝ := (max b 0 + β_star) / 2
      have hmem := hmem_lt β (by dsimp [β]; positivity)
        (by dsimp [β]; linarith [ max_lt hb_lt hβ_star_pos ])
      have hle : (β : EReal) ≤ (b : EReal) := hS ▸ le_erealSup_of_mem hmem
      have hβb : β ≤ b := EReal.coe_le_coe_iff.mp hle
      dsimp [β] at hβb
      linarith [le_max_left b 0]

/-! ### Endpoint $0$: bounded partial quotients and $\varphi = \frac{1 + \sqrt{5}}{2}$ -/

/-- Section 6 (`weak_exp_real_number.tex:L897`): if $\theta > 1$ has bounded partial quotients,
then $\omega(\Lambda_\theta) = 0$, $\hat{\hat\omega}(\Lambda_\theta) = 0$, and
$\hat{\hat\omega}(\theta) = 1$. -/
theorem weakUniform_eq_zero_of_hasBoundedPartialQuotients {θ : ℝ} (hθ1 : 1 < θ)
    (hbdd : θ.HasBoundedPartialQuotients) :
    regularLatticeExponent (thetaLattice θ) = 0 ∧
      weakUniformLatticeExponent (thetaLattice θ) = 0 ∧
      weakUniformDiophantineExponent θ = 1 := by
  let _ : DiscreteTopology (thetaLattice θ) := discreteTopology_thetaLattice θ
  let _ : IsZLattice ℝ (thetaLattice θ) := isZLattice_thetaLattice θ
  have hreg_θ : regularDiophantineExponent θ = 1 :=
    regularDiophantineExponent_eq_one_of_hasBoundedPartialQuotients hbdd
  have hreg_lat : regularLatticeExponent (thetaLattice θ) = 0 := by
    rw [regularLatticeExponent_thetaLattice hθ1, hreg_θ]
    change (((1 : ℝ) : EReal) - ((1 : ℝ) : EReal)) / ((2 : ℝ) : EReal) = ((0 : ℝ) : EReal)
    rw [← EReal.coe_sub, ← EReal.coe_div]
    norm_num
  have hw_lat : weakUniformLatticeExponent (thetaLattice θ) = 0 :=
    le_antisymm (hreg_lat ▸ weakUniformLatticeExponent_le_regular (thetaLattice θ))
      (zero_le_weakUniformLatticeExponent (thetaLattice θ))
  have hw_real : weakUniformDiophantineExponent θ = 1 := by
    rw [(weakUniformLatticeExponent_thetaLattice_eq hθ1).2, hw_lat]
    change ((2 : ℝ) : EReal) * ((0 : ℝ) : EReal) + ((1 : ℝ) : EReal) = ((1 : ℝ) : EReal)
    rw [← EReal.coe_mul, ← EReal.coe_add]
    norm_num
  exact ⟨hreg_lat, hw_lat, hw_real⟩

/-- Concrete realization of the lower endpoint $0$ (and $1$) via the golden ratio $\varphi$. -/
theorem weakUniform_goldenRatio :
    weakUniformLatticeExponent (thetaLattice Real.goldenRatio) = 0 ∧
      weakUniformDiophantineExponent Real.goldenRatio = 1 := by
  have hbdd : Real.goldenRatio.HasBoundedPartialQuotients := by
    rw [← Real.ofContFract_one_one]
    exact Real.hasBoundedPartialQuotients_ofContFract 1 (fun _ ↦ le_rfl) ⟨1, fun _ ↦ le_rfl⟩
  have h := weakUniform_eq_zero_of_hasBoundedPartialQuotients Real.one_lt_goldenRatio hbdd
  exact ⟨h.2.1, h.2.2⟩

/-! ### Endpoint $1 / 2$: super-exponential continued fraction -/

/-- Auxiliary denominator-pair recursion `(q_{k-1}, q_k)` for $a_0 = 1$ and
$a_{k+1} = q_k^k + 1$. -/
def superExpPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let p := superExpPair k
    (p.2, (p.2 ^ k + 1) * p.2 + p.1)

/-- Partial-quotient sequence $a_{k+1} = \lfloor q_k^k \rfloor + 1 = q_k^k + 1$
(`\label{eq:next_partial_qoutient_definition_exponential}`, `weak_exp_real_number.tex:L900-902`). -/
def superExpTail (k : ℕ) : ℕ :=
  (superExpPair k).2 ^ k + 1

/-- Real number $\theta_{\mathrm{exp}} = [1; a_1, a_2, \ldots]$ with $a_{k+1} = q_k^k + 1$. -/
noncomputable def superExpGrowthTheta : ℝ :=
  Real.ofContFract 1 superExpTail

theorem one_le_superExpTail (k : ℕ) : 1 ≤ superExpTail k :=
  Nat.le_add_left 1 _

theorem irrational_superExpGrowthTheta : Irrational superExpGrowthTheta :=
  Real.irrational_ofContFract 1 one_le_superExpTail

theorem superExpGrowthTheta_mem_Ioo :
    1 < superExpGrowthTheta ∧ superExpGrowthTheta < 2 := by
  obtain ⟨h1, h2⟩ := Real.ofContFract_mem_Ioo 1 one_le_superExpTail
  exact ⟨by simpa [superExpGrowthTheta] using h1,
    by rw [superExpGrowthTheta]; norm_num at h2; exact h2⟩

private theorem superExpPair_eq_contDen :
    superExpPair 0 = (0, Real.contDen superExpTail 0) ∧
      ∀ m : ℕ, superExpPair (m + 1) =
        (Real.contDen superExpTail m, Real.contDen superExpTail (m + 1)) := by
  refine ⟨by simp [superExpPair, Real.contDen_zero], fun m ↦ ?_⟩
  induction m with
  | zero =>
    simp [superExpPair, Real.contDen_zero, Real.contDen_one, superExpTail]
  | succ m ih =>
    have hm2 : (superExpPair (m + 1)).2 = Real.contDen superExpTail (m + 1) := by rw [ih]
    have hm1 : (superExpPair (m + 1)).1 = Real.contDen superExpTail m := by rw [ih]
    change ((superExpPair (m + 1)).2,
        superExpTail (m + 1) * (superExpPair (m + 1)).2 + (superExpPair (m + 1)).1) =
      (Real.contDen superExpTail (m + 1), Real.contDen superExpTail (m + 2))
    rw [hm2, hm1, Real.contDen_add_two]

theorem superExpPair_snd_eq_contDen (k : ℕ) :
    (superExpPair k).2 = Real.contDen superExpTail k := by
  cases k with
  | zero => simp [superExpPair, Real.contDen_zero]
  | succ m => rw [(superExpPair_eq_contDen).2 m]

/-- **Equation (19)** (`\label{eq:next_partial_qoutient_definition_exponential}`,
`weak_exp_real_number.tex:L900-902`): for every $k \in \mathbb{N}$, the $(k+1)$-st partial quotient
of `superExpGrowthTheta` equals $q_k^k + 1 = \lfloor q_k^k \rfloor + 1$. -/
theorem partialQuotient_superExpGrowthTheta (k : ℕ) :
    superExpGrowthTheta.partialQuotient k =
      ((superExpGrowthTheta.convergent k).den) ^ k + 1 := by
  rw [superExpGrowthTheta, Real.partialQuotient_ofContFract 1 one_le_superExpTail k,
    Real.den_convergent_ofContFract 1 one_le_superExpTail k]
  simp [superExpTail, superExpPair_snd_eq_contDen]

/-- Section 6 (`weak_exp_real_number.tex:L899-903`): `superExpGrowthTheta` realizes the upper
endpoints $\hat{\hat\omega}(\Lambda_{\theta_{\mathrm{exp}}}) = \frac{1}{2}$ and
$\hat{\hat\omega}(\theta_{\mathrm{exp}}) = 2$. -/
theorem weakUniform_superExpGrowthTheta :
    weakUniformLatticeExponent (thetaLattice superExpGrowthTheta) = ((1 / 2 : ℝ) : EReal) ∧
      weakUniformDiophantineExponent superExpGrowthTheta = 2 := by
  set θ := superExpGrowthTheta
  have hθ_irr : Irrational θ := irrational_superExpGrowthTheta
  obtain ⟨hθ1, hθ2⟩ := superExpGrowthTheta_mem_Ioo
  have hden_eq : ∀ n : ℕ, (θ.convergent n).den = Real.contDen superExpTail n :=
    Real.den_convergent_ofContFract 1 one_le_superExpTail
  have hq0 : (θ.convergent 0).den = 1 := by
    rw [hden_eq 0, Real.contDen_zero]
  have hq1 : (θ.convergent 1).den = 2 := by
    rw [hden_eq 1, Real.contDen_one, superExpTail, superExpPair]
    rfl
  -- Basic denominator and error bounds for every k : ℕ.
  have hbounds : ∀ k : ℕ,
      let qk := (θ.convergent k).den
      let qk1 := (θ.convergent (k + 1)).den
      qk ^ (k + 1) < qk1 ∧ qk1 ≤ 3 * qk ^ (k + 1) ∧
        1 / (((qk ^ k : ℕ) : ℝ) + 3) <
          (qk : ℝ) * |(qk : ℝ) * θ - ((θ.convergent k).num : ℝ)| ∧
        (qk : ℝ) * |(qk : ℝ) * θ - ((θ.convergent k).num : ℝ)| < 1 / ((qk ^ k : ℕ) : ℝ) := by
    intro k
    have hstep_nat : (θ.convergent k).den ^ (k + 1) < (θ.convergent (k + 1)).den ∧
        (θ.convergent (k + 1)).den ≤ 3 * (θ.convergent k).den ^ (k + 1) ∧
        (θ.convergent k).den + (θ.convergent (k + 1)).den ≤
          ((θ.convergent k).den ^ k + 3) * (θ.convergent k).den := by
      cases k with
      | zero =>
        rw [hq0, hq1]
        exact ⟨by norm_num, by norm_num, by norm_num⟩
      | succ m =>
        have hrec : (θ.convergent (m + 2)).den =
            ((θ.convergent (m + 1)).den ^ (m + 1) + 1) * (θ.convergent (m + 1)).den +
              (θ.convergent m).den := by
          rw [hden_eq (m + 2), hden_eq (m + 1), hden_eq m, Real.contDen_add_two, superExpTail,
            superExpPair_snd_eq_contDen]
        have hqm_pos : 1 ≤ (θ.convergent m).den := (θ.convergent m).pos
        have hqm_le : (θ.convergent m).den ≤ (θ.convergent (m + 1)).den :=
          Real.monotone_den_convergent θ m.le_succ
        have hpow_ge1 : 1 ≤ (θ.convergent (m + 1)).den ^ (m + 1) :=
          Nat.one_le_pow _ _ (θ.convergent (m + 1)).pos
        have hpow_mul : (θ.convergent (m + 1)).den ^ (m + 2) =
            (θ.convergent (m + 1)).den ^ (m + 1) * (θ.convergent (m + 1)).den :=
          pow_succ _ _
        refine ⟨?_, ?_, ?_⟩
        · rw [hrec, hpow_mul]; nlinarith
        · rw [hrec, hpow_mul]; nlinarith
        · rw [hrec]; nlinarith
    have herr := mul_abs_den_convergent_mul_sub_num_bounds hθ_irr k
    set qk : ℕ := (θ.convergent k).den
    set qk1 : ℕ := (θ.convergent (k + 1)).den
    have hqk_pos : (0 : ℝ) < (qk : ℝ) := Nat.cast_pos.mpr (θ.convergent k).pos
    have hqk_pow_pos : (0 : ℝ) < ((qk ^ k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos (θ.convergent k).pos k)
    refine ⟨hstep_nat.1, hstep_nat.2.1, ?_, ?_⟩
    · refine lt_of_le_of_lt ?_ herr.1
      have h1 : 1 / (((qk ^ k : ℕ) : ℝ) + 3) =
          (qk : ℝ) / ((((qk ^ k : ℕ) : ℝ) + 3) * (qk : ℝ)) := by
        field_simp [hqk_pos.ne']
      rw [h1]
      have hsum_R : (qk : ℝ) + (qk1 : ℝ) ≤ (((qk ^ k : ℕ) : ℝ) + 3) * (qk : ℝ) :=
        by exact_mod_cast hstep_nat.2.2
      exact div_le_div_of_nonneg_left hqk_pos.le
        (add_pos hqk_pos (Nat.cast_pos.mpr (θ.convergent (k + 1)).pos)) hsum_R
    · refine lt_of_le_of_lt herr.2 ?_
      have hlt_R : ((qk ^ (k + 1) : ℕ) : ℝ) < (qk1 : ℝ) := Nat.cast_lt.mpr hstep_nat.1
      have hdiv_eq : (qk : ℝ) / ((qk ^ (k + 1) : ℕ) : ℝ) = 1 / ((qk ^ k : ℕ) : ℝ) := by
        rw [pow_succ, Nat.cast_mul]
        field_simp [hqk_pos.ne', hqk_pow_pos.ne']
      rw [← hdiv_eq]
      exact div_lt_div_of_pos_left hqk_pos (by positivity) hlt_R
  -- Verify Lemma 2's decay condition for all k ≥ 2!
  have hdecay : ∀ᶠ k : ℕ in atTop,
      3 * ((θ.convergent (k + 1)).den : ℝ) *
          |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| <
        ((θ.convergent k).den : ℝ) *
          |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by
    filter_upwards [eventually_ge_atTop 2] with k hk2
    obtain ⟨hq1_gt, -, herr_lo, -⟩ := hbounds k
    obtain ⟨-, -, -, herr1_hi⟩ := hbounds (k + 1)
    set qk : ℕ := (θ.convergent k).den
    set qk1 : ℕ := (θ.convergent (k + 1)).den
    have hqk_ge2 : 2 ≤ qk := by
      have hm : (θ.convergent 1).den ≤ (θ.convergent k).den :=
        Real.monotone_den_convergent θ (by omega)
      rwa [hq1] at hm
    have hnat_ineq : 3 * (qk ^ k + 3) < qk1 ^ (k + 1) := by
      have hpow1 : qk ^ ((k + 1) * (k + 1)) < qk1 ^ (k + 1) := by
        rw [pow_mul]
        exact Nat.pow_lt_pow_left hq1_gt (by omega)
      have hexp_ge : k + 7 ≤ (k + 1) * (k + 1) := by nlinarith
      have hpow2 : qk ^ (k + 7) ≤ qk ^ ((k + 1) * (k + 1)) :=
        Nat.pow_le_pow_right (by omega) hexp_ge
      have hpow7 : 128 * qk ^ k ≤ qk ^ (k + 7) := by
        rw [pow_add, mul_comm (qk ^ k)]
        exact Nat.mul_le_mul_right (qk ^ k)
          (calc 128 = 2 ^ 7 := by norm_num
            _ ≤ qk ^ 7 := Nat.pow_le_pow_left hqk_ge2 7)
      have hqk_pow_ge1 : 1 ≤ qk ^ k := Nat.one_le_pow _ _ (by omega)
      omega
    have hR_ineq : 3 * (((qk ^ k : ℕ) : ℝ) + 3) < ((qk1 ^ (k + 1) : ℕ) : ℝ) :=
      by exact_mod_cast hnat_ineq
    have hqk1_pow_pos : (0 : ℝ) < ((qk1 ^ (k + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos (θ.convergent (k + 1)).pos _)
    have hfrac : 3 * (1 / ((qk1 ^ (k + 1) : ℕ) : ℝ)) < 1 / (((qk ^ k : ℕ) : ℝ) + 3) := by
      rw [mul_one_div, div_lt_div_iff₀ hqk1_pow_pos (by positivity)]
      linarith
    linarith
  -- Deduce hat_hat_omega(Λ_{θ_exp}) = 1 / 2 from Corollary 2 (≤ 1/2) and Corollary 1 (≥ 1/2)!
  have hlat_eq : weakUniformLatticeExponent (thetaLattice θ) = ((1 / 2 : ℝ) : EReal) := by
    apply le_antisymm (weakUniform_upper_bounds_of_one_lt hθ_irr hθ1).1
    rw [weakUniformLatticeExponent_thetaLattice_eq_sSup_convergents hθ_irr hθ1 hθ2 hdecay]
    have hden_top : Tendsto (fun k : ℕ ↦ ((θ.convergent k).den : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hθ_irr)
    have hmem_lt : ∀ β : ℝ, 0 < β → β < 1 / 2 →
        ∃ K : ℕ, ∀ k ≥ K,
          geomMeanAbs (convergentLatticeVec θ k) ≤ ‖convergentLatticeVec θ (k + 1)‖ ^ (-β) := by
      intro β hβ_pos hβ_lt
      let K₁ : ℕ := ⌊(2 * β + 1) / (1 - 2 * β)⌋₊ + 2
      have hlim0 : Tendsto (fun k : ℕ ↦
          5 * (15 : ℝ) ^ (2 * β) * (((θ.convergent k).den : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hden_top).const_mul (5 * (15 : ℝ) ^ (2 * β))
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hlim0.eventually (gt_mem_nhds zero_lt_one))
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hk_K₁ : K₁ ≤ k := le_trans (le_max_left K₁ K₂) hk
      have hlt1 := hK₂ k (le_trans (le_max_right K₁ K₂) hk)
      obtain ⟨-, hq1_le, -, herr_hi⟩ := hbounds k
      have hpi_bounds := geomMeanAbs_sq_convergentLatticeVec_bounds hθ_irr hθ1 hθ2 k
      set qk : ℝ := ((θ.convergent k).den : ℝ)
      set qk1 : ℝ := ((θ.convergent (k + 1)).den : ℝ)
      have hqk_ge1 : 1 ≤ qk := Nat.one_le_cast.mpr (θ.convergent k).pos
      have hqk_pos : 0 < qk := lt_of_lt_of_le zero_lt_one hqk_ge1
      have hpi_sq_hi : geomMeanAbs (convergentLatticeVec θ k) ^ 2 < 5 * qk ^ (-(k : ℝ)) := by
        have h1 : ((θ.convergent k).den ^ k : ℕ) = (θ.convergent k).den ^ k := rfl
        have hcast_pow : (((θ.convergent k).den ^ k : ℕ) : ℝ) = qk ^ (k : ℝ) := by
          rw [Nat.cast_pow, Real.rpow_natCast]
        rw [hcast_pow] at herr_hi
        have hinv : 5 * (1 / qk ^ (k : ℝ)) = 5 * qk ^ (-(k : ℝ)) := by
          rw [Real.rpow_neg hqk_pos.le, one_div]
        linarith [hpi_bounds.2, herr_hi]
      have hnorm_v1_pos : 0 < ‖convergentLatticeVec θ (k + 1)‖ :=
        lt_trans (by linarith) (theta_lt_norm_convergentLatticeVec hθ_irr hθ1 (k + 1))
      have hnorm_v1_lt : ‖convergentLatticeVec θ (k + 1)‖ < 15 * qk ^ ((k : ℝ) + 1) := by
        rw [norm_convergentLatticeVec_eq hθ_irr hθ1 (k + 1)]
        have hp_le_2q : ((θ.convergent (k + 1)).num : ℝ) ≤ 2 * qk1 := by
          have hZ := num_convergent_le_two_mul_den_of_lt_two hθ_irr hθ2 (k + 1)
          have hR : ((θ.convergent (k + 1)).num : ℝ) ≤
              ((2 * ((θ.convergent (k + 1)).den : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr hZ
          simpa [qk1] using hR
        have hqk1_le_R : qk1 ≤ 3 * qk ^ ((k : ℝ) + 1) := by
          have hR : (qk1 : ℝ) ≤ ((3 * (θ.convergent k).den ^ (k + 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hq1_le
          have hpow : (((θ.convergent k).den ^ (k + 1) : ℕ) : ℝ) = qk ^ ((k : ℝ) + 1) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast qk (k + 1), Nat.cast_add, Nat.cast_one]
          rw [Nat.cast_mul, Nat.cast_ofNat, hpow] at hR
          exact hR
        have hqk1_pos : 1 ≤ qk1 := Nat.one_le_cast.mpr (θ.convergent (k + 1)).pos
        nlinarith
      -- Show 2 * β * (k + 1) - k ≤ -1 from k ≥ K₁!
      have hexp_le_neg1 : 2 * β * ((k : ℝ) + 1) - (k : ℝ) ≤ -1 := by
        have hK₁_gt : (2 * β + 1) / (1 - 2 * β) < (k : ℝ) := by
          have hfl : (2 * β + 1) / (1 - 2 * β) < (K₁ : ℝ) := by
            dsimp [K₁]
            push_cast
            linarith [Nat.lt_floor_add_one ((2 * β + 1) / (1 - 2 * β))]
          exact lt_of_lt_of_le hfl (Nat.cast_le.mpr hk_K₁)
        have hm := (div_lt_iff₀ (by linarith : 0 < 1 - 2 * β)).mp hK₁_gt
        linarith
      have hsq_le : geomMeanAbs (convergentLatticeVec θ k) ^ 2 ≤
          (‖convergentLatticeVec θ (k + 1)‖ ^ (-β)) ^ 2 := by
        have hrpow2 : (‖convergentLatticeVec θ (k + 1)‖ ^ (-β)) ^ 2 =
            ‖convergentLatticeVec θ (k + 1)‖ ^ (-(2 * β)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_v1_pos.le]
          congr 1; push_cast; ring
        rw [hrpow2]
        have hrpow_lo : (15 * qk ^ ((k : ℝ) + 1)) ^ (-(2 * β)) ≤
            ‖convergentLatticeVec θ (k + 1)‖ ^ (-(2 * β)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hnorm_v1_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hnorm_v1_pos _)
            (Real.rpow_le_rpow hnorm_v1_pos.le hnorm_v1_lt.le (by linarith))
        have h15_split : (15 * qk ^ ((k : ℝ) + 1)) ^ (-(2 * β)) =
            (15 : ℝ) ^ (-(2 * β)) * qk ^ (-(2 * β * ((k : ℝ) + 1))) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hqk_pos.le _),
            ← Real.rpow_mul hqk_pos.le]
          congr 2; ring
        have h5_le : 5 * qk ^ (-(k : ℝ)) ≤
            (15 : ℝ) ^ (-(2 * β)) * qk ^ (-(2 * β * ((k : ℝ) + 1))) := by
          have h15_pos : 0 < (15 : ℝ) ^ (2 * β) := Real.rpow_pos_of_pos (by norm_num) _
          have hq_exp_le : qk ^ (2 * β * ((k : ℝ) + 1) - (k : ℝ)) ≤ qk⁻¹ := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hqk_ge1 hexp_le_neg1
          have hmul1 : 5 * (15 : ℝ) ^ (2 * β) * qk ^ (-(k : ℝ)) ≤
              qk ^ (-(2 * β * ((k : ℝ) + 1))) := by
            calc 5 * (15 : ℝ) ^ (2 * β) * qk ^ (-(k : ℝ))
                = (5 * (15 : ℝ) ^ (2 * β) * qk ^ (2 * β * ((k : ℝ) + 1) - (k : ℝ))) *
                    qk ^ (-(2 * β * ((k : ℝ) + 1))) := by
                  rw [mul_assoc (5 * (15 : ℝ) ^ (2 * β)), ← Real.rpow_add hqk_pos]
                  congr 2; ring
              _ ≤ (5 * (15 : ℝ) ^ (2 * β) * qk⁻¹) * qk ^ (-(2 * β * ((k : ℝ) + 1))) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hqk_pos.le _)
                  exact mul_le_mul_of_nonneg_left hq_exp_le (by positivity)
              _ ≤ 1 * qk ^ (-(2 * β * ((k : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_right hlt1.le (Real.rpow_nonneg hqk_pos.le _)
              _ = qk ^ (-(2 * β * ((k : ℝ) + 1))) := one_mul _
          have h15_inv : (15 : ℝ) ^ (-(2 * β)) = ((15 : ℝ) ^ (2 * β))⁻¹ :=
            Real.rpow_neg (by norm_num) (2 * β)
          rw [h15_inv]
          calc 5 * qk ^ (-(k : ℝ))
              = ((15 : ℝ) ^ (2 * β))⁻¹ * (5 * (15 : ℝ) ^ (2 * β) * qk ^ (-(k : ℝ))) := by
                field_simp [h15_pos.ne']
            _ ≤ ((15 : ℝ) ^ (2 * β))⁻¹ * qk ^ (-(2 * β * ((k : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hmul1 (inv_nonneg.mpr h15_pos.le)
        linarith
      nlinarith [geomMeanAbs_nonneg (convergentLatticeVec θ k),
        Real.rpow_nonneg hnorm_v1_pos.le (-β)]
    by_contra! hlt_sup
    induction hS : sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        ∃ K : ℕ, ∀ k ≥ K,
          geomMeanAbs (convergentLatticeVec θ k) ≤
            ‖convergentLatticeVec θ (k + 1)‖ ^ (-γ) }) using EReal.rec with
    | bot =>
      have hle : (((1 / 4 : ℝ)) : EReal) ≤ ⊥ :=
        hS ▸ le_erealSup_of_mem (hmem_lt (1 / 4) (by norm_num) (by norm_num))
      exact not_le_of_gt (EReal.bot_lt_coe _) hle
    | top =>
      rw [hS] at hlt_sup
      exact not_top_lt hlt_sup
    | coe b =>
      rw [hS] at hlt_sup
      have hb_lt : b < 1 / 2 := EReal.coe_lt_coe_iff.mp hlt_sup
      let β : ℝ := (max b 0 + 1 / 2) / 2
      have hmem := hmem_lt β (by dsimp [β]; positivity)
        (by dsimp [β]; linarith [max_lt hb_lt (by norm_num : (0 : ℝ) < 1 / 2)])
      have hle : (β : EReal) ≤ (b : EReal) := hS ▸ le_erealSup_of_mem hmem
      have hβb : β ≤ b := EReal.coe_le_coe_iff.mp hle
      dsimp [β] at hβb
      linarith [le_max_left b 0]
  refine ⟨hlat_eq, ?_⟩
  rw [(weakUniformLatticeExponent_thetaLattice_eq hθ1).2, hlat_eq]
  change ((2 : ℝ) : EReal) * ((1 / 2 : ℝ) : EReal) + ((1 : ℝ) : EReal) = ((2 : ℝ) : EReal)
  rw [← EReal.coe_mul, ← EReal.coe_add]
  norm_num

/-! ### Main Spectrum Theorems: Theorem 2 and Theorem 1 -/

/-- Realization of every $x \in [0, 1/2]$ by an irrational $\theta > 1$:
$\hat{\hat\omega}(\Lambda_\theta) = x$ and $\hat{\hat\omega}(\theta) = 2x + 1$. -/
theorem exists_irrational_gt_one_weakUniform_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    ∃ θ : ℝ, Irrational θ ∧ 1 < θ ∧
      weakUniformLatticeExponent (thetaLattice θ) = (x : EReal) ∧
      weakUniformDiophantineExponent θ = ((2 * x + 1 : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · refine ⟨Real.goldenRatio, Real.goldenRatio_irrational, Real.one_lt_goldenRatio, ?_, ?_⟩
    · simpa using weakUniform_goldenRatio.1
    · simpa using weakUniform_goldenRatio.2
  · rcases eq_or_lt_of_le hx1 with rfl | hx_lt
    · refine ⟨superExpGrowthTheta, irrational_superExpGrowthTheta,
        superExpGrowthTheta_mem_Ioo.1, weakUniform_superExpGrowthTheta.1, ?_⟩
      rw [weakUniform_superExpGrowthTheta.2]
      norm_num
      rfl
    · let γ : ℝ := 2 * x / (1 - 2 * x)
      have hγ_pos : 0 < γ := div_pos (by linarith) (by linarith)
      have hγ_val : γ / (2 + 2 * γ) = x := by
        dsimp [γ]
        have hden : 1 - 2 * x ≠ 0 := by linarith
        field_simp [hden]
        ring
      have hθ1 : 1 < powerGrowthTheta γ := (powerGrowthTheta_mem_Ioo γ).1
      have hlat : weakUniformLatticeExponent (thetaLattice (powerGrowthTheta γ)) = (x : EReal) := by
        rw [weakUniformLatticeExponent_powerGrowthTheta hγ_pos, hγ_val]
      have hreal : weakUniformDiophantineExponent (powerGrowthTheta γ) =
          ((2 * x + 1 : ℝ) : EReal) := by
        rw [(weakUniformLatticeExponent_thetaLattice_eq hθ1).2, hlat]
        change ((2 : ℝ) : EReal) * (x : EReal) + ((1 : ℝ) : EReal) = _
        rw [← EReal.coe_mul, ← EReal.coe_add]
      exact ⟨powerGrowthTheta γ, irrational_powerGrowthTheta γ, hθ1, hlat, hreal⟩

/-- **Theorem 2 (irrational spectrum)** (`\label{t:spectrum_of_the_weak_for_lattices}`,
`weak_exp_real_number.tex:L427-429`): the set of values of $\hat{\hat\omega}(\Lambda_\theta)$ as
$\theta$ ranges over $\mathbb{R} \setminus \mathbb{Q}$ is the closed interval $[0, 1/2]$. -/
theorem spectrum_of_the_weak_for_lattices_irrational :
    { y : EReal | ∃ θ : ℝ, Irrational θ ∧
      weakUniformLatticeExponent (thetaLattice θ) = y } =
    (fun x : ℝ ↦ (x : EReal)) '' Set.Icc (0 : ℝ) (1 / 2) := by
  ext y
  simp only [Set.mem_ofPred, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    let _ : DiscreteTopology (thetaLattice θ) := discreteTopology_thetaLattice θ
    let _ : IsZLattice ℝ (thetaLattice θ) := isZLattice_thetaLattice θ
    have hlo : (0 : EReal) ≤ weakUniformLatticeExponent (thetaLattice θ) :=
      zero_le_weakUniformLatticeExponent (thetaLattice θ)
    have hhi : weakUniformLatticeExponent (thetaLattice θ) ≤ ((1 / 2 : ℝ) : EReal) :=
      (weakUniform_upper_bounds_of_irrational hθ).1
    induction hw : weakUniformLatticeExponent (thetaLattice θ) using EReal.rec with
    | bot =>
      rw [hw] at hlo
      exact absurd hlo (not_le_of_gt (EReal.bot_lt_coe 0))
    | top =>
      rw [hw] at hhi
      exact absurd (top_le_iff.mp hhi) (EReal.coe_ne_top _)
    | coe x =>
      rw [hw] at hlo hhi
      exact ⟨x, ⟨EReal.coe_le_coe_iff.mp hlo, EReal.coe_le_coe_iff.mp hhi⟩, rfl⟩
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    obtain ⟨θ, hθ, -, hlat, -⟩ := exists_irrational_gt_one_weakUniform_eq hx0 hx1
    exact ⟨θ, hθ, hlat⟩

/-- **Theorem 2 (full real spectrum)** (`\label{t:spectrum_of_the_weak_for_lattices}`,
`weak_exp_real_number.tex:L427-429`): the spectrum of $\hat{\hat\omega}(\Lambda_\theta)$ over all
$\theta \in \mathbb{R}$ is $[0, 1/2] \cup \{\infty\}$ (attaining $\infty$ at every
$\theta \in \mathbb{Q}$). -/
theorem spectrum_of_the_weak_for_lattices :
    Set.range (fun θ : ℝ ↦ weakUniformLatticeExponent (thetaLattice θ)) =
      ((fun x : ℝ ↦ (x : EReal)) '' Set.Icc (0 : ℝ) (1 / 2)) ∪ {⊤} := by
  rw [← spectrum_of_the_weak_for_lattices_irrational]
  ext y
  simp only [Set.mem_range, Set.mem_union, Set.mem_ofPred, Set.mem_singleton_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    by_cases hrat : ∃ r : ℚ, (r : ℝ) = θ
    · exact Or.inr (weakUniformLatticeExponent_thetaLattice_of_rat hrat)
    · exact Or.inl ⟨θ, hrat, rfl⟩
  · rintro (⟨θ, _, rfl⟩ | rfl)
    · exact ⟨θ, rfl⟩
    · exact ⟨0, weakUniformLatticeExponent_thetaLattice_of_rat ⟨0, by norm_num⟩⟩

/-- **Theorem 1 (irrational spectrum)** (`\label{t:spectrum_of_the_weak_for_a_real_number}`,
`weak_exp_real_number.tex:L209-211`): the set of values of $\hat{\hat\omega}(\theta)$ as $\theta$
ranges over $\mathbb{R} \setminus \mathbb{Q}$ is the closed interval $[1, 2]$. -/
theorem spectrum_of_the_weak_for_a_real_number_irrational :
    { y : EReal | ∃ θ : ℝ, Irrational θ ∧ weakUniformDiophantineExponent θ = y } =
      (fun x : ℝ ↦ (x : EReal)) '' Set.Icc (1 : ℝ) 2 := by
  ext y
  simp only [Set.mem_ofPred, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hlo : (1 : EReal) ≤ weakUniformDiophantineExponent θ :=
      one_le_weakUniformDiophantineExponent θ
    have hhi : weakUniformDiophantineExponent θ ≤ 2 :=
      (weakUniform_upper_bounds_of_irrational hθ).2
    induction hw : weakUniformDiophantineExponent θ using EReal.rec with
    | bot =>
      rw [hw] at hlo
      exact absurd hlo (not_le_of_gt (EReal.bot_lt_coe 1))
    | top =>
      rw [hw] at hhi
      exact absurd (top_le_iff.mp hhi) (EReal.coe_ne_top 2)
    | coe x =>
      rw [hw] at hlo hhi
      exact ⟨x, ⟨EReal.coe_le_coe_iff.mp hlo, EReal.coe_le_coe_iff.mp hhi⟩, rfl⟩
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    let x : ℝ := (z - 1) / 2
    obtain ⟨θ, hθ, -, -, hreal⟩ :=
      exists_irrational_gt_one_weakUniform_eq (show 0 ≤ x by dsimp [x]; linarith)
        (show x ≤ 1 / 2 by dsimp [x]; linarith)
    refine ⟨θ, hθ, ?_⟩
    have hx_eq : 2 * x + 1 = z := by dsimp [x]; ring
    rwa [hx_eq] at hreal

/-- **Theorem 1 (full real spectrum)** (`\label{t:spectrum_of_the_weak_for_a_real_number}`,
`weak_exp_real_number.tex:L209-211`): the spectrum of $\hat{\hat\omega}(\theta)$ over all
$\theta \in \mathbb{R}$ is $[1, 2] \cup \{\infty\}$ (attaining $\infty$ at every
$\theta \in \mathbb{Q}$). -/
theorem spectrum_of_the_weak_for_a_real_number :
    Set.range weakUniformDiophantineExponent =
      ((fun x : ℝ ↦ (x : EReal)) '' Set.Icc (1 : ℝ) 2) ∪ {⊤} := by
  rw [← spectrum_of_the_weak_for_a_real_number_irrational]
  ext y
  simp only [Set.mem_range, Set.mem_union, Set.mem_ofPred, Set.mem_singleton_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    by_cases hrat : ∃ r : ℚ, (r : ℝ) = θ
    · exact Or.inr (weakUniformDiophantineExponent_of_rat hrat)
    · exact Or.inl ⟨θ, hrat, rfl⟩
  · rintro (⟨θ, _, rfl⟩ | rfl)
    · exact ⟨θ, rfl⟩
    · exact ⟨0, weakUniformDiophantineExponent_of_rat ⟨0, by norm_num⟩⟩

end Papers.arxiv_2507_03554
