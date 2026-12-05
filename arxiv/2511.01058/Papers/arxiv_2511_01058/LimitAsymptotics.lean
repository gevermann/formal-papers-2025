module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Binomial/Gumbel Limit-Profile Asymptotics and Super-Exponential Error Decay

This module formalizes the limiting geometric-maximum asymptotics
(Section 4.2) and the super-exponential factorial error decay bounds used
to deduce the Sylow--Burnside limit profiles in Howes (`arXiv:2511.01058v1`).

## Main declarations

In `Papers.arxiv_2511_01058`:
* `tendsto_geomMax_fixed`, `tendsto_geomMax_fixed'`: fixed-`k` binomial limit
  $(1 - (1 - 1/p_m)^{\lfloor c p_m \rfloor})^{k_m} \to (1 - e^{-c})^{k_0}$.
* `tendsto_geomMax_diverging_of_log_div_tendsto_zero`, `tendsto_geomMax_diverging`,
  `tendsto_geomMax_diverging'`: cutoff-window binomial/Gumbel limit
  $(1 - (1 - 1/p_m)^{\lfloor p_m \log k_m + c p_m \rfloor})^{k_m} \to \exp(-e^{-c})$.
* `tendsto_pow_div_factorial_sub`, `tendsto_burnsideError_linear`,
  `tendsto_burnsideError_cutoff`, `tendsto_burnsideError_of_le`: super-exponential factorial
  error-decay limits.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{lem:Qlimit}`: `tendsto_geomMax_fixed`, `tendsto_geomMax_fixed'`,
  `tendsto_geomMax_diverging_of_log_div_tendsto_zero`, `tendsto_geomMax_diverging`,
  `tendsto_geomMax_diverging'`.
* Section 4.2 (`\label{thrm:mix}` error decay): `tendsto_pow_div_factorial_sub`,
  `tendsto_burnsideError_linear`, `tendsto_burnsideError_cutoff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace Papers.arxiv_2511_01058

/-! ### 1. Limit-profile asymptotics and factorial error decay -/

section LimitProfiles

private lemma exp_neg_sub_two_sq_le_one_sub_le_exp_neg {u : ℝ} (hu1 : u ≤ 1 / 2) :
    Real.exp (-u - 2 * u ^ 2) ≤ 1 - u ∧ 1 - u ≤ Real.exp (-u) := by
  have hupper : 1 - u ≤ Real.exp (-u) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u)
  have h1mu_pos : 0 < 1 - u := by linarith
  have hpoly : 1 ≤ (1 + (u + 2 * u ^ 2)) * (1 - u) := by
    have hsq : 0 ≤ u ^ 2 * (1 - 2 * u) := mul_nonneg (sq_nonneg u) (by linarith)
    linarith [show (1 + (u + 2 * u ^ 2)) * (1 - u) = 1 + u ^ 2 * (1 - 2 * u) by ring]
  have hexp_le : 1 + (u + 2 * u ^ 2) ≤ Real.exp (u + 2 * u ^ 2) := by
    simpa [add_comm] using Real.add_one_le_exp (u + 2 * u ^ 2)
  have hexp_mul : 1 ≤ Real.exp (u + 2 * u ^ 2) * (1 - u) :=
    hpoly.trans (mul_le_mul_of_nonneg_right hexp_le h1mu_pos.le)
  have hlower : Real.exp (-u - 2 * u ^ 2) ≤ 1 - u := by
    have hpos : 0 < Real.exp (-u - 2 * u ^ 2) := Real.exp_pos _
    have hprod := mul_le_mul_of_nonneg_left hexp_mul hpos.le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, show (-u - 2 * u ^ 2) + (u + 2 * u ^ 2) = 0 by ring,
      Real.exp_zero, one_mul] at hprod
    exact hprod
  exact ⟨hlower, hupper⟩

private lemma exp_pow_bounds_one_sub {u : ℝ} (hu1 : u ≤ 1 / 2) (n : ℕ) :
    Real.exp (-(n : ℝ) * (u + 2 * u ^ 2)) ≤ (1 - u) ^ n ∧
      (1 - u) ^ n ≤ Real.exp (-(n : ℝ) * u) := by
  have ⟨hl, hu⟩ := exp_neg_sub_two_sq_le_one_sub_le_exp_neg hu1
  have h1 : Real.exp (-(n : ℝ) * (u + 2 * u ^ 2)) ≤ (1 - u) ^ n := by
    rw [show -(n : ℝ) * (u + 2 * u ^ 2) = (n : ℝ) * (-u - 2 * u ^ 2) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hl n
  have h2 : (1 - u) ^ n ≤ Real.exp (-(n : ℝ) * u) := by
    rw [show -(n : ℝ) * u = (n : ℝ) * (-u) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) hu n
  exact ⟨h1, h2⟩

private lemma tendsto_natCast_inv_zero {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun m ↦ 1 / (p m : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)

/-- Fixed-$k$ binomial limit (`\label{lem:Qlimit}`(1)): if $p_m \to \infty$, $k_m \to k_0$ in
$\mathbb{N}$, and $c \ge 0$, then $(1 - (1 - 1 / p_m)^{\lfloor p_m c \rfloor})^{k_m} \to
(1 - e^{-c})^{k_0}$. -/
theorem tendsto_geomMax_fixed {p k : ℕ → ℕ} {k₀ : ℕ} {c : ℝ}
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop (𝓝 k₀)) (hc : 0 ≤ c) :
    Tendsto (fun m ↦ (1 - (1 - 1 / (p m : ℝ)) ^ ⌊(p m : ℝ) * c⌋₊) ^ k m) atTop
      (𝓝 ((1 - Real.exp (-c)) ^ k₀)) := by
  have hpinv : Tendsto (fun m ↦ 1 / (p m : ℝ)) atTop (𝓝 0) := tendsto_natCast_inv_zero hp
  have hp2 : ∀ᶠ m in atTop, 2 ≤ p m := hp.eventually (eventually_ge_atTop 2)
  have hsub_lim : Tendsto (fun m ↦ c - 1 / (p m : ℝ)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub hpinv
  have hratio : Tendsto (fun m ↦ (⌊(p m : ℝ) * c⌋₊ : ℝ) / (p m : ℝ)) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hp2] with m hm
      have hp_pos : (0 : ℝ) < (p m : ℝ) := by exact_mod_cast (by omega : 0 < p m)
      have hlt : (p m : ℝ) * c < (⌊(p m : ℝ) * c⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one ((p m : ℝ) * c)
      rw [le_div_iff₀ hp_pos, sub_mul, div_mul_cancel₀ _ hp_pos.ne']
      linarith
    · filter_upwards [hp2] with m hm
      have hp_pos : (0 : ℝ) < (p m : ℝ) := by exact_mod_cast (by omega : 0 < p m)
      have hle : (⌊(p m : ℝ) * c⌋₊ : ℝ) ≤ (p m : ℝ) * c :=
        Nat.floor_le (mul_nonneg hp_pos.le hc)
      exact (div_le_iff₀ hp_pos).mpr (by linarith)
  have hexp_pow : Tendsto (fun m ↦ (1 - 1 / (p m : ℝ)) ^ ⌊(p m : ℝ) * c⌋₊) atTop
      (𝓝 (Real.exp (-c))) := by
    have hlow_exp : Tendsto (fun m ↦
        -((⌊(p m : ℝ) * c⌋₊ : ℝ) / (p m : ℝ)) * (1 + 2 * (1 / (p m : ℝ)))) atTop (𝓝 (-c)) := by
      simpa using (hratio.neg).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hpinv))
    have hhigh_exp : Tendsto (fun m ↦ -((⌊(p m : ℝ) * c⌋₊ : ℝ) / (p m : ℝ))) atTop
        (𝓝 (-c)) := hratio.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (Real.continuous_exp.continuousAt.tendsto.comp hlow_exp)
      (Real.continuous_exp.continuousAt.tendsto.comp hhigh_exp) ?_ ?_
    · filter_upwards [hp2] with m hm
      have hu1 : 1 / (p m : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
      have hbd := (exp_pow_bounds_one_sub hu1 ⌊(p m : ℝ) * c⌋₊).1
      refine (le_of_eq ?_).trans hbd
      dsimp only [Function.comp_apply]
      congr 1
      ring
    · filter_upwards [hp2] with m hm
      have hu1 : 1 / (p m : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
      have hbd := (exp_pow_bounds_one_sub hu1 ⌊(p m : ℝ) * c⌋₊).2
      refine hbd.trans (le_of_eq ?_)
      dsimp only [Function.comp_apply]
      congr 1
      ring
  have hk_ev : ∀ᶠ m in atTop, k m = k₀ := by
    simpa [nhds_discrete, Filter.tendsto_pure] using hk
  have hbase : Tendsto (fun m ↦ (1 - (1 - 1 / (p m : ℝ)) ^ ⌊(p m : ℝ) * c⌋₊) ^ k₀) atTop
      (𝓝 ((1 - Real.exp (-c)) ^ k₀)) :=
    (tendsto_const_nhds.sub hexp_pow).pow k₀
  refine hbase.congr' ?_
  filter_upwards [hk_ev] with m hm
  rw [hm]

/-- Argument-order variant of `tendsto_geomMax_fixed` with `c * p m`. -/
theorem tendsto_geomMax_fixed' {p k : ℕ → ℕ} {k₀ : ℕ} {c : ℝ}
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop (𝓝 k₀)) (hc : 0 ≤ c) :
    Tendsto (fun m ↦ (1 - (1 - 1 / (p m : ℝ)) ^ ⌊c * (p m : ℝ)⌋₊) ^ k m) atTop
      (𝓝 ((1 - Real.exp (-c)) ^ k₀)) := by
  simpa only [mul_comm c] using tendsto_geomMax_fixed hp hk hc

/-- Generalized cutoff binomial limit (`\label{lem:Qlimit}`(2)): if $p_m \to \infty$,
$k_m \to \infty$, and $\log(k_m) / p_m \to 0$, then for every $c \in \mathbb{R}$,
$(1 - (1 - 1 / p_m)^{\lfloor p_m \log k_m + p_m c \rfloor})^{k_m} \to \exp(-e^{-c})$. -/
theorem tendsto_geomMax_diverging_of_log_div_tendsto_zero {p k : ℕ → ℕ} (c : ℝ)
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop atTop)
    (hlog : Tendsto (fun m ↦ Real.log (k m : ℝ) / (p m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦
        (1 - (1 - 1 / (p m : ℝ)) ^ ⌊(p m : ℝ) * Real.log (k m : ℝ) + (p m : ℝ) * c⌋₊) ^ k m)
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  have hpinv : Tendsto (fun m ↦ 1 / (p m : ℝ)) atTop (𝓝 0) := tendsto_natCast_inv_zero hp
  have hkinv : Tendsto (fun m ↦ 1 / (k m : ℝ)) atTop (𝓝 0) := tendsto_natCast_inv_zero hk
  have hk_log : Tendsto (fun m ↦ Real.log (k m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
  have hp2 : ∀ᶠ m in atTop, 2 ≤ p m := hp.eventually (eventually_ge_atTop 2)
  have hk1 : ∀ᶠ m in atTop, 1 ≤ k m := hk.eventually (eventually_ge_atTop 1)
  have hlog_c : ∀ᶠ m in atTop, 0 ≤ Real.log (k m : ℝ) + c := by
    filter_upwards [hk_log.eventually (eventually_ge_atTop (-c))] with m hm
    linarith
  let L : ℕ → ℝ := fun m ↦
    Real.exp (-(c + 2 * (Real.log (k m : ℝ) / (p m : ℝ)) + 2 * c * (1 / (p m : ℝ))))
  let U : ℕ → ℝ := fun m ↦ Real.exp (-(c - 1 / (p m : ℝ)))
  have hL_lim : Tendsto L atTop (𝓝 (Real.exp (-c))) := by
    have hexp : Tendsto (fun m ↦
        -(c + 2 * (Real.log (k m : ℝ) / (p m : ℝ)) + 2 * c * (1 / (p m : ℝ))))
        atTop (𝓝 (-c)) := by
      simpa using ((tendsto_const_nhds (x := c)).add (tendsto_const_nhds.mul hlog)).add
        (tendsto_const_nhds.mul hpinv) |>.neg
    exact Real.continuous_exp.continuousAt.tendsto.comp hexp
  have hU_lim : Tendsto U atTop (𝓝 (Real.exp (-c))) := by
    have hexp : Tendsto (fun m ↦ -(c - 1 / (p m : ℝ))) atTop (𝓝 (-c)) := by
      simpa using ((tendsto_const_nhds (x := c)).sub hpinv).neg
    exact Real.continuous_exp.continuousAt.tendsto.comp hexp
  have hU_le_half : ∀ᶠ m in atTop, U m / (k m : ℝ) ≤ 1 / 2 := by
    have hU_div : Tendsto (fun m ↦ U m * (1 / (k m : ℝ))) atTop (𝓝 0) := by
      simpa using hU_lim.mul hkinv
    filter_upwards [hU_div.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with m hm
    simpa [div_eq_mul_inv] using hm
  have h_inner_bounds : ∀ᶠ m in atTop,
      L m / (k m : ℝ) ≤
          (1 - 1 / (p m : ℝ)) ^ ⌊(p m : ℝ) * Real.log (k m : ℝ) + (p m : ℝ) * c⌋₊ ∧
        (1 - 1 / (p m : ℝ)) ^ ⌊(p m : ℝ) * Real.log (k m : ℝ) + (p m : ℝ) * c⌋₊ ≤
          U m / (k m : ℝ) := by
    filter_upwards [hp2, hk1, hlog_c] with m hpm hkm hlc
    have hp_pos : (0 : ℝ) < (p m : ℝ) := by exact_mod_cast (by omega : 0 < p m)
    have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast (by omega : 0 < k m)
    set x : ℝ := (p m : ℝ) * Real.log (k m : ℝ) + (p m : ℝ) * c
    have hx_nonneg : 0 ≤ x := by
      have : x = (p m : ℝ) * (Real.log (k m : ℝ) + c) := by ring
      rw [this]
      exact mul_nonneg hp_pos.le hlc
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have hfl_gt : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hu1 : 1 / (p m : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpm)
    have hsq := exp_pow_bounds_one_sub hu1 ⌊x⌋₊
    have hL_le : L m / (k m : ℝ) ≤
        Real.exp (-(⌊x⌋₊ : ℝ) * (1 / (p m : ℝ) + 2 * (1 / (p m : ℝ)) ^ 2)) := by
      dsimp only [L]
      rw [div_eq_mul_inv (Real.exp _),
        show (k m : ℝ)⁻¹ = Real.exp (-Real.log (k m : ℝ)) by rw [Real.exp_neg, Real.exp_log hk_pos],
        ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hx_div : (⌊x⌋₊ : ℝ) * (1 / (p m : ℝ) + 2 * (1 / (p m : ℝ)) ^ 2) ≤
          Real.log (k m : ℝ) + c + 2 * (Real.log (k m : ℝ) / (p m : ℝ)) +
            2 * c * (1 / (p m : ℝ)) := by
        have h1 : (⌊x⌋₊ : ℝ) / (p m : ℝ) ≤ Real.log (k m : ℝ) + c := by
          rw [div_le_iff₀ hp_pos]
          linarith
        have h2 : 2 * (⌊x⌋₊ : ℝ) / (p m : ℝ) ^ 2 ≤
            2 * (Real.log (k m : ℝ) / (p m : ℝ)) + 2 * c * (1 / (p m : ℝ)) := by
          have hpos2 : 0 < (p m : ℝ) ^ 2 := sq_pos_of_pos hp_pos
          rw [div_le_iff₀ hpos2]
          calc 2 * (⌊x⌋₊ : ℝ) ≤ 2 * ((p m : ℝ) * Real.log (k m : ℝ) + (p m : ℝ) * c) := by
                linarith
            _ = (2 * (Real.log (k m : ℝ) / (p m : ℝ)) + 2 * c * (1 / (p m : ℝ))) *
                  (p m : ℝ) ^ 2 := by
                field_simp [hp_pos.ne']
        have hsplit : (⌊x⌋₊ : ℝ) * (1 / (p m : ℝ) + 2 * (1 / (p m : ℝ)) ^ 2) =
            (⌊x⌋₊ : ℝ) / (p m : ℝ) + 2 * (⌊x⌋₊ : ℝ) / (p m : ℝ) ^ 2 := by ring
        rw [hsplit]
        linarith
      linarith
    have hU_ge : Real.exp (-(⌊x⌋₊ : ℝ) * (1 / (p m : ℝ))) ≤ U m / (k m : ℝ) := by
      dsimp only [U]
      rw [div_eq_mul_inv (Real.exp _),
        show (k m : ℝ)⁻¹ = Real.exp (-Real.log (k m : ℝ)) by rw [Real.exp_neg, Real.exp_log hk_pos],
        ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hx_div : Real.log (k m : ℝ) + c - 1 / (p m : ℝ) ≤ (⌊x⌋₊ : ℝ) * (1 / (p m : ℝ)) := by
        rw [mul_one_div, le_div_iff₀ hp_pos, sub_mul, add_mul, div_mul_cancel₀ _ hp_pos.ne']
        linarith
      linarith
    exact ⟨hL_le.trans hsq.1, hsq.2.trans hU_ge⟩
  have hlow_lim : Tendsto (fun m ↦ Real.exp (-(U m + 2 * U m ^ 2 * (1 / (k m : ℝ))))) atTop
      (𝓝 (Real.exp (-Real.exp (-c)))) := by
    have hexp : Tendsto (fun m ↦ -(U m + 2 * U m ^ 2 * (1 / (k m : ℝ)))) atTop
        (𝓝 (-Real.exp (-c))) := by
      simpa using (hU_lim.add ((tendsto_const_nhds.mul (hU_lim.pow 2)).mul hkinv)).neg
    exact Real.continuous_exp.continuousAt.tendsto.comp hexp
  have hhigh_lim : Tendsto (fun m ↦ Real.exp (-L m)) atTop (𝓝 (Real.exp (-Real.exp (-c)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hL_lim.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [hk1, hU_le_half, h_inner_bounds] with m hkm hUh ⟨_, ha_hi⟩
    have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast (by omega : 0 < k m)
    have hbd := (exp_pow_bounds_one_sub hUh (k m)).1
    have hpow : (1 - U m / (k m : ℝ)) ^ k m ≤
        (1 - (1 - 1 / (p m : ℝ)) ^ ⌊(p m : ℝ) * Real.log (k m : ℝ) + (p m : ℝ) * c⌋₊) ^ k m :=
      pow_le_pow_left₀ (by linarith) (by linarith) (k m)
    refine (le_of_eq ?_).trans (hbd.trans hpow)
    congr 1
    field_simp [hk_pos.ne']
  · filter_upwards [hk1, hU_le_half, h_inner_bounds] with m hkm hUh ⟨ha_lo, ha_hi⟩
    have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast (by omega : 0 < k m)
    have hw1 : L m / (k m : ℝ) ≤ 1 / 2 := (div_le_div_iff_of_pos_right hk_pos |>.mpr
      (by
        have hLU : L m ≤ U m := (div_le_div_iff_of_pos_right hk_pos).mp (ha_lo.trans ha_hi)
        exact hLU)).trans hUh
    have hbd := (exp_pow_bounds_one_sub hw1 (k m)).2
    have h1a_nonneg : 0 ≤ 1 - (1 - 1 / (p m : ℝ)) ^
        ⌊(p m : ℝ) * Real.log (k m : ℝ) + (p m : ℝ) * c⌋₊ := by linarith
    have hpow :
        (1 - (1 - 1 / (p m : ℝ)) ^ ⌊(p m : ℝ) * Real.log (k m : ℝ) + (p m : ℝ) * c⌋₊) ^ k m ≤
          (1 - L m / (k m : ℝ)) ^ k m :=
      pow_le_pow_left₀ h1a_nonneg (by linarith) (k m)
    refine hpow.trans (hbd.trans (le_of_eq ?_))
    congr 1
    field_simp [hk_pos.ne']

/-- Cutoff-window binomial limit (`\label{lem:Qlimit}`(2)): if $p_m \to \infty$, $k_m \to \infty$,
and $k_m < p_m$ eventually, then for every $c \in \mathbb{R}$,
$(1 - (1 - 1 / p_m)^{\lfloor p_m \log k_m + p_m c \rfloor})^{k_m} \to \exp(-e^{-c})$. -/
theorem tendsto_geomMax_diverging {p k : ℕ → ℕ} (c : ℝ)
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop atTop)
    (hkp : ∀ᶠ m in atTop, k m < p m) :
    Tendsto (fun m ↦
        (1 - (1 - 1 / (p m : ℝ)) ^ ⌊(p m : ℝ) * Real.log (k m : ℝ) + (p m : ℝ) * c⌋₊) ^ k m)
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  have hk1 : ∀ᶠ m in atTop, 1 ≤ k m := hk.eventually (eventually_ge_atTop 1)
  have hsqrt_inv : Tendsto (fun m ↦ 2 / Real.sqrt (p m : ℝ)) atTop (𝓝 0) := by
    have hsqrt_atTop : Tendsto (fun m ↦ Real.sqrt (p m : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_natCast_atTop_atTop.comp hp)
        (max M 0 ^ 2)
      refine ⟨N, fun m hm ↦ ?_⟩
      have hM : max M 0 ≤ Real.sqrt (p m : ℝ) :=
        Real.le_sqrt_of_sq_le (hN m hm)
      exact (le_max_left M 0).trans hM
    exact tendsto_const_nhds.div_atTop hsqrt_atTop
  have hlog_zero : Tendsto (fun m ↦ Real.log (k m : ℝ) / (p m : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_inv ?_ ?_
    · filter_upwards [hk1, hkp] with m hkm hlt
      have hp_pos : (0 : ℝ) < (p m : ℝ) := by exact_mod_cast (by omega : 0 < p m)
      have hk_ge1 : (1 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hkm
      exact div_nonneg (Real.log_nonneg hk_ge1) hp_pos.le
    · filter_upwards [hk1, hkp] with m hkm hlt
      have hk_pos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast (by omega : 0 < k m)
      have hp_pos : (0 : ℝ) < (p m : ℝ) := by exact_mod_cast (by omega : 0 < p m)
      have hkpR : (k m : ℝ) ≤ (p m : ℝ) := by exact_mod_cast hlt.le
      have hs_pos : 0 < Real.sqrt (p m : ℝ) := Real.sqrt_pos.mpr hp_pos
      have hlog_le : Real.log (k m : ℝ) ≤ 2 * Real.sqrt (p m : ℝ) := by
        calc Real.log (k m : ℝ) ≤ Real.log (p m : ℝ) := Real.log_le_log hk_pos hkpR
          _ = Real.log (Real.sqrt (p m : ℝ) ^ 2) := by rw [Real.sq_sqrt hp_pos.le]
          _ = 2 * Real.log (Real.sqrt (p m : ℝ)) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * (Real.sqrt (p m : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs_pos) (by norm_num)
          _ ≤ 2 * Real.sqrt (p m : ℝ) := by linarith
      rw [div_le_div_iff₀ hp_pos hs_pos]
      calc Real.log (k m : ℝ) * Real.sqrt (p m : ℝ)
          ≤ (2 * Real.sqrt (p m : ℝ)) * Real.sqrt (p m : ℝ) :=
            mul_le_mul_of_nonneg_right hlog_le hs_pos.le
        _ = 2 * (Real.sqrt (p m : ℝ) * Real.sqrt (p m : ℝ)) := by ring
        _ = 2 * (p m : ℝ) := by rw [Real.mul_self_sqrt hp_pos.le]
  exact tendsto_geomMax_diverging_of_log_div_tendsto_zero c hp hk hlog_zero

/-- Argument-order variant of `tendsto_geomMax_diverging` with `c * p m`. -/
theorem tendsto_geomMax_diverging' {p k : ℕ → ℕ} (c : ℝ)
    (hp : Tendsto p atTop atTop) (hk : Tendsto k atTop atTop)
    (hkp : ∀ᶠ m in atTop, k m < p m) :
    Tendsto (fun m ↦
        (1 - (1 - 1 / (p m : ℝ)) ^ ⌊(p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ)⌋₊) ^ k m)
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  simpa only [mul_comm c] using tendsto_geomMax_diverging c hp hk hkp

private lemma sub_pow_le_factorial : ∀ (m A : ℕ), m ≤ A → (A - m) ^ m ≤ Nat.factorial A
  | 0, A, _ => Nat.succ_le_of_lt (Nat.factorial_pos A)
  | m + 1, A, h => by
    have ih := sub_pow_le_factorial m (A - 1) (by omega)
    rw [show A - 1 - m = A - (m + 1) by omega] at ih
    have hmul : (A - (m + 1)) ^ (m + 1) ≤ A * Nat.factorial (A - 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le A (m + 1)) ih
    rwa [Nat.mul_factorial_pred (by omega)] at hmul

/-- Super-exponential factorial dominance: for any `d s : ℕ` and diverging `p_m → ∞`,
`p_m ^ d / (p_m - s)! → 0`. -/
theorem tendsto_pow_div_factorial_sub {p : ℕ → ℕ} (d s : ℕ) (hp : Tendsto p atTop atTop) :
    Tendsto (fun m ↦ (p m : ℝ) ^ d / (Nat.factorial (p m - s) : ℝ)) atTop (𝓝 0) := by
  have hdom : Tendsto (fun m ↦ (2 : ℝ) ^ (d + 1) / (p m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards with m
    positivity
  · filter_upwards [hp.eventually (eventually_ge_atTop (2 * (s + d + 1)))] with m hm
    have hnat : p m ^ (d + 1) ≤ 2 ^ (d + 1) * Nat.factorial (p m - s) := by
      have h1 : p m ≤ 2 * (p m - s - (d + 1)) := by omega
      calc p m ^ (d + 1) ≤ (2 * (p m - s - (d + 1))) ^ (d + 1) := Nat.pow_le_pow_left h1 _
        _ = 2 ^ (d + 1) * (p m - s - (d + 1)) ^ (d + 1) := Nat.mul_pow _ _ _
        _ ≤ 2 ^ (d + 1) * Nat.factorial (p m - s) :=
            Nat.mul_le_mul_left _ (sub_pow_le_factorial (d + 1) (p m - s) (by omega))
    have hreal : (p m : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) * (Nat.factorial (p m - s) : ℝ) := by
      exact_mod_cast hnat
    have hp_pos : (0 : ℝ) < (p m : ℝ) := by exact_mod_cast (by omega : 0 < p m)
    have hfac_pos : (0 : ℝ) < (Nat.factorial (p m - s) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [div_le_div_iff₀ hfac_pos hp_pos]
    calc (p m : ℝ) ^ d * (p m : ℝ) = (p m : ℝ) ^ (d + 1) := (pow_succ (p m : ℝ) d).symm
      _ ≤ (2 : ℝ) ^ (d + 1) * (Nat.factorial (p m - s) : ℝ) := hreal

private lemma natFloor_le_max_zero_mul {x y : ℝ} (hy : 0 ≤ y) :
    (⌊x * y⌋₊ : ℝ) ≤ max x 0 * y := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    exact Nat.floor_le (mul_nonneg hx hy)
  · have hxy : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hy
    rw [Nat.floor_of_nonpos hxy, Nat.cast_zero, max_eq_right (le_of_not_ge hx), zero_mul]

/-- Super-exponential Burnside error decay along linear steps `t_m = ⌊c * p_m⌋₊`. -/
theorem tendsto_burnsideError_linear {p : ℕ → ℕ} (c : ℝ) (hp : Tendsto p atTop atTop) :
    Tendsto (fun m ↦ 4 * (p m : ℝ) ^ 4 / (Nat.factorial (p m - 1) : ℝ) +
        (⌊c * (p m : ℝ)⌋₊ : ℝ) / (Nat.factorial (p m - 2) : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun m ↦ 4 * (p m : ℝ) ^ 4 / (Nat.factorial (p m - 1) : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_pow_div_factorial_sub 4 1 hp).const_mul 4
  have h2_dom : Tendsto (fun m ↦ max c 0 * ((p m : ℝ) ^ 1 / (Nat.factorial (p m - 2) : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_div_factorial_sub 1 2 hp).const_mul (max c 0)
  have h2 : Tendsto (fun m ↦ (⌊c * (p m : ℝ)⌋₊ : ℝ) / (Nat.factorial (p m - 2) : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_dom ?_ ?_
    · filter_upwards with m
      positivity
    · filter_upwards with m
      have hfl : (⌊c * (p m : ℝ)⌋₊ : ℝ) ≤ max c 0 * (p m : ℝ) :=
        natFloor_le_max_zero_mul (Nat.cast_nonneg (p m))
      have hfac_nonneg : (0 : ℝ) ≤ (Nat.factorial (p m - 2) : ℝ) := Nat.cast_nonneg _
      simpa [pow_one, mul_div_assoc] using div_le_div_of_nonneg_right hfl hfac_nonneg
  simpa using h1.add h2

/-- Super-exponential Burnside error decay along cutoff steps `t_m = ⌊p_m log k_m + c * p_m⌋₊`
when `k_m < p_m` eventually. -/
theorem tendsto_burnsideError_cutoff {p k : ℕ → ℕ} (c : ℝ) (hp : Tendsto p atTop atTop)
    (hkp : ∀ᶠ m in atTop, k m < p m) :
    Tendsto (fun m ↦ 4 * (p m : ℝ) ^ 4 / (Nat.factorial (p m - 1) : ℝ) +
        (⌊(p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ)⌋₊ : ℝ) /
          (Nat.factorial (p m - 2) : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun m ↦ 4 * (p m : ℝ) ^ 4 / (Nat.factorial (p m - 1) : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_pow_div_factorial_sub 4 1 hp).const_mul 4
  have h2_dom : Tendsto (fun m ↦ (1 + max c 0) * ((p m : ℝ) ^ 2 / (Nat.factorial (p m - 2) : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_div_factorial_sub 2 2 hp).const_mul (1 + max c 0)
  have h2 : Tendsto (fun m ↦ (⌊(p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ)⌋₊ : ℝ) /
      (Nat.factorial (p m - 2) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_dom ?_ ?_
    · filter_upwards with m
      positivity
    · filter_upwards [hp.eventually (eventually_ge_atTop 1), hkp] with m hp1 hlt
      have hp_ge1 : (1 : ℝ) ≤ (p m : ℝ) := by exact_mod_cast hp1
      have hlog_le : Real.log (k m : ℝ) ≤ (p m : ℝ) := by
        rcases eq_or_ne (k m) 0 with hk0 | hkne
        · rw [hk0, Nat.cast_zero, Real.log_zero]
          exact Nat.cast_nonneg _
        · have hk_pos : (0 : ℝ) < (k m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkne)
          have hkpR : (k m : ℝ) ≤ (p m : ℝ) := by exact_mod_cast hlt.le
          calc Real.log (k m : ℝ) ≤ Real.log (p m : ℝ) := Real.log_le_log hk_pos hkpR
            _ ≤ (p m : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
            _ ≤ (p m : ℝ) := by linarith
      have harg_le : (p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ) ≤
          (1 + max c 0) * (p m : ℝ) ^ 2 := by
        have hpm2 : (p m : ℝ) ≤ (p m : ℝ) ^ 2 := by nlinarith
        have hc_le : c * (p m : ℝ) ≤ max c 0 * (p m : ℝ) ^ 2 := by
          calc c * (p m : ℝ) ≤ max c 0 * (p m : ℝ) :=
                mul_le_mul_of_nonneg_right (le_max_left c 0) (by linarith)
            _ ≤ max c 0 * (p m : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hpm2 (le_max_right c 0)
        have hplog : (p m : ℝ) * Real.log (k m : ℝ) ≤ (p m : ℝ) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left hlog_le (by linarith)
        linarith
      have hfl_le : (⌊(p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ)⌋₊ : ℝ) ≤
          (1 + max c 0) * (p m : ℝ) ^ 2 := by
        have hfl1 : (⌊(p m : ℝ) * Real.log (k m : ℝ) + c * (p m : ℝ)⌋₊ : ℝ) ≤
            ⌊(1 + max c 0) * (p m : ℝ) ^ 2⌋₊ := by
          exact_mod_cast Nat.floor_mono harg_le
        have hnonneg : 0 ≤ (1 + max c 0) * (p m : ℝ) ^ 2 := by
          have : 0 ≤ max c 0 := le_max_right c 0
          positivity
        exact hfl1.trans (Nat.floor_le hnonneg)
      have hfac_nonneg : (0 : ℝ) ≤ (Nat.factorial (p m - 2) : ℝ) := Nat.cast_nonneg _
      simpa [mul_div_assoc] using div_le_div_of_nonneg_right hfl_le hfac_nonneg
  simpa using h1.add h2

/-- Generalized polynomial-step Burnside error decay when `t_m ≤ C * (p m) ^ d` eventually. -/
theorem tendsto_burnsideError_of_le {p t : ℕ → ℕ} (d : ℕ) {C : ℝ}
    (hp : Tendsto p atTop atTop) (ht : ∀ᶠ m in atTop, (t m : ℝ) ≤ C * (p m : ℝ) ^ d) :
    Tendsto (fun m ↦ 4 * (p m : ℝ) ^ 4 / (Nat.factorial (p m - 1) : ℝ) +
        (t m : ℝ) / (Nat.factorial (p m - 2) : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun m ↦ 4 * (p m : ℝ) ^ 4 / (Nat.factorial (p m - 1) : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_pow_div_factorial_sub 4 1 hp).const_mul 4
  have h2_dom : Tendsto (fun m ↦ C * ((p m : ℝ) ^ d / (Nat.factorial (p m - 2) : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_div_factorial_sub d 2 hp).const_mul C
  have h2 : Tendsto (fun m ↦ (t m : ℝ) / (Nat.factorial (p m - 2) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_dom ?_ ?_
    · filter_upwards with m; positivity
    · filter_upwards [ht] with m hm
      have hfac : (0 : ℝ) ≤ (Nat.factorial (p m - 2) : ℝ) := Nat.cast_nonneg _
      simpa [mul_div_assoc] using div_le_div_of_nonneg_right hm hfac
  simpa using h1.add h2

end LimitProfiles

end Papers.arxiv_2511_01058
