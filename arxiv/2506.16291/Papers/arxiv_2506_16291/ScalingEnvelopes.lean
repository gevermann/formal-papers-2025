module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Scaling Envelope Constructions

Sequence envelope constructions and root-versus-ratio growth inequalities for scaling functions
`ψ : ℕ → ℝ`, used to obtain lower bounds for the upper and lower fast Lyapunov spectra.

## Main declarations

* `isScalingFunction_mul_nat`, `smallBPsi_mul_nat`, `bigBPsi_mul_nat`: multiplying a scaling
  function `ψ` by `n` preserves `IsScalingFunction` and both growth constants `b_ψ` and `B_ψ`.
* `bigBPsi_le_betaPsi`: root-versus-ratio inequality `B_ψ ≤ β_ψ` for positive sequences.
* `infEnvTerm`, `infEnvelope`, `infEnvelopeMinIdx`, `exists_lower_envelope_smallBPsi`: infimum
  envelope `g_ψ` of Subsection 4.1.2 approximating `ψ` from below with controlled growth `b_ψ + ε`.
* `supEnvTerm`, `supEnvelope`, `exists_upper_envelope_bigBPsi`: supremum envelope `h_ψ` of
  Subsection 4.2.2 (after Fang–Shang–Wu) approximating `ψ` from above with controlled growth
  `B_ψ + ε`.

## Source correspondence

* Section 1.3 (`MR_FMWZ.tex`, L331): `bigBPsi_le_betaPsi`.
* Section 4.1.2 (`MR_FMWZ.tex`, L1628–1839): `infEnvTerm`, `infEnvelope`, `infEnvelopeMinIdx`,
  `exists_lower_envelope_smallBPsi`, `isScalingFunction_mul_nat`, `smallBPsi_mul_nat`.
* Section 4.2.2 (`MR_FMWZ.tex`, L1937–1984): `supEnvTerm`, `supEnvelope`,
  `exists_upper_envelope_bigBPsi`, `bigBPsi_mul_nat`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology
open scoped ENNReal

/-! ### Elementary power limits and `ℝ≥0∞` scaling of `limsup` / `liminf` -/

private lemma quadratic_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbern : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) n
    have hpow : (1 + δ) ^ (n + 1) = (1 + δ) ^ n * (1 + δ) := pow_succ (1 + δ) n
    push_cast
    nlinarith

private lemma div_pow_mul_pow_eq {a q : ℝ} (hq : q ≠ 0) {k n : ℕ} (hkn : k ≤ n) :
    a / q ^ k * q ^ n = a * q ^ (n - k) := by
  have hpow : q ^ n = q ^ k * q ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hpow, div_mul_eq_mul_div, mul_comm a, mul_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero k hq), mul_comm]

private lemma tendsto_pow_div_nat_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ q ^ n / (n : ℝ)) atTop atTop := by
  let δ : ℝ := q - 1
  have hδ : 0 < δ := sub_pos.mpr hq
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨Nat.ceil (2 * max M 0 / δ ^ 2) + 2, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquad : (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ q ^ n := by
    simpa [δ] using quadratic_le_one_add_pow hδ.le n
  have hdiv : ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ q ^ n / (n : ℝ) :=
    (le_div_iff₀ hn0).mpr (by linarith)
  have hceil : 2 * max M 0 / δ ^ 2 ≤ (n : ℝ) - 1 := by
    have hcast : (Nat.ceil (2 * max M 0 / δ ^ 2) + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.le_ceil (2 * max M 0 / δ ^ 2)]
  have hM : max M 0 ≤ ((n : ℝ) - 1) / 2 * δ ^ 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hceil
    linarith
  exact (le_max_left M 0).trans (hM.trans hdiv)

private lemma tendsto_nat_rpow_inv :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  refine ⟨Nat.ceil (2 / δ ^ 2) + 2, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hge1 : 1 ≤ (n : ℝ) ^ ((n : ℝ)⁻¹) := Real.one_le_rpow hn1 (inv_nonneg.mpr hn0.le)
  have hquad := quadratic_le_one_add_pow hδ.le n
  have hceil : 2 / δ ^ 2 ≤ (n : ℝ) - 1 := by
    have hcast : (Nat.ceil (2 / δ ^ 2) + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.le_ceil (2 / δ ^ 2)]
  have hcoeff : 1 ≤ ((n : ℝ) - 1) / 2 * δ ^ 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hceil
    linarith
  have hn_le : (n : ℝ) ≤ (1 + δ) ^ n := by nlinarith
  have hle : (n : ℝ) ^ ((n : ℝ)⁻¹) ≤ 1 + δ := by
    calc (n : ℝ) ^ ((n : ℝ)⁻¹)
        ≤ ((1 + δ) ^ n) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow hn0.le hn_le (inv_nonneg.mpr hn0.le)
      _ = ((1 + δ) ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ = 1 + δ := Real.rpow_rpow_inv (by linarith) hn0.ne'
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge1)]
  dsimp only [δ] at hle
  linarith

private lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ Real.log c * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log c)
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log c * (n : ℝ)⁻¹)) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp h0
  exact hexp.congr fun n ↦ (Real.rpow_def_of_pos hc _).symm

private lemma isScalingFunction_tendsto_atTop {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    Tendsto ψ atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hψ.2
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_le_self (hψ.1 n hn).le (by exact_mod_cast hn)

private noncomputable def ennrealMulLeftIso {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ⊤) :
    ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun := (r * ·)
  invFun := (r⁻¹ * ·)
  left_inv y := by dsimp only; rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrtop, one_mul]
  right_inv y := by dsimp only; rw [← mul_assoc, ENNReal.mul_inv_cancel hr0 hrtop, one_mul]
  map_rel_iff' := ENNReal.mul_le_mul_iff_right hr0 hrtop

private lemma ennreal_le_of_forall_gt_one_mul {y z : ℝ≥0∞}
    (h : ∀ r : ℝ≥0∞, 1 < r → r ≠ ⊤ → y ≤ r * z) : y ≤ z := by
  rcases eq_or_ne z ⊤ with rfl | hztop
  · exact le_top
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using h 2 (by norm_num) (by norm_num)
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ≥0∞) + ENNReal.ofReal ((k + 1 : ℝ)⁻¹)) atTop (𝓝 1) := by
    have ht : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((k + 1 : ℝ)⁻¹)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [ENNReal.ofReal_zero] using tendsto_const_nhds.add ht
  have htend : Tendsto (fun k : ℕ ↦ (1 + ENNReal.ofReal ((k + 1 : ℝ)⁻¹)) * z) atTop (𝓝 z) := by
    simpa [one_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hztop)
  refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  have hkpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hgt : (1 : ℝ≥0∞) < 1 + ENNReal.ofReal ((k + 1 : ℝ)⁻¹) := by
    simpa using ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hkpos)
  exact h _ hgt (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)

private lemma ennreal_limsup_mul_le_of_tendsto_one {a x : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 1)) : limsup (fun n ↦ a n * x n) atTop ≤ limsup x atTop := by
  refine ennreal_le_of_forall_gt_one_mul fun r hr1 hrtop ↦ ?_
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hmul : r * limsup x atTop = limsup (fun n ↦ r * x n) atTop :=
    (ennrealMulLeftIso hr0 hrtop).limsup_apply (f := atTop) (u := x)
  rw [hmul]
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [ha.eventually (Iio_mem_nhds hr1)] with n hn
  exact mul_le_mul_left hn.le (x n)

private lemma ennreal_liminf_mul_le_of_tendsto_one {a x : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 1)) : liminf (fun n ↦ a n * x n) atTop ≤ liminf x atTop := by
  refine ennreal_le_of_forall_gt_one_mul fun r hr1 hrtop ↦ ?_
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hmul : r * liminf x atTop = liminf (fun n ↦ r * x n) atTop :=
    (ennrealMulLeftIso hr0 hrtop).liminf_apply (f := atTop) (u := x)
  rw [hmul]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [ha.eventually (Iio_mem_nhds hr1)] with n hn
  exact mul_le_mul_left hn.le (x n)

private lemma ennreal_tendsto_inv_one {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n ↦ (a n)⁻¹) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have h1u : (1 : ℝ≥0∞) < u⁻¹ := by rw [← inv_one, ENNReal.inv_lt_inv]; exact hu
    filter_upwards [ha.eventually (Iio_mem_nhds h1u)] with n hn
    simpa [inv_inv] using ENNReal.inv_lt_inv.mpr hn
  · have hu1 : u⁻¹ < (1 : ℝ≥0∞) := by rw [← inv_one, ENNReal.inv_lt_inv]; exact hu
    filter_upwards [ha.eventually (Ioi_mem_nhds hu1)] with n hn
    simpa [inv_inv] using ENNReal.inv_lt_inv.mpr hn

private lemma ennreal_inv_mul_eventually_eq {a x : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 1)) :
    (fun n ↦ (a n)⁻¹ * (a n * x n)) =ᶠ[atTop] x := by
  filter_upwards [ha.eventually (Ioo_mem_nhds zero_lt_one ENNReal.one_lt_top)] with n ⟨h0, ht⟩
  rw [← mul_assoc, ENNReal.inv_mul_cancel h0.ne' ht.ne, one_mul]

private lemma ennreal_limsup_mul_of_tendsto_one {a x : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 1)) : limsup (fun n ↦ a n * x n) atTop = limsup x atTop := by
  refine le_antisymm (ennreal_limsup_mul_le_of_tendsto_one ha) ?_
  rw [← limsup_congr (ennreal_inv_mul_eventually_eq ha)]
  exact ennreal_limsup_mul_le_of_tendsto_one (ennreal_tendsto_inv_one ha)

private lemma ennreal_liminf_mul_of_tendsto_one {a x : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 1)) : liminf (fun n ↦ a n * x n) atTop = liminf x atTop := by
  refine le_antisymm (ennreal_liminf_mul_le_of_tendsto_one ha) ?_
  rw [← liminf_congr (ennreal_inv_mul_eventually_eq ha)]
  exact ennreal_liminf_mul_le_of_tendsto_one (ennreal_tendsto_inv_one ha)

private lemma ofReal_mul_nat_rpow_inv_eventually {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) * ψ n) ^ ((n : ℝ)⁻¹))) =ᶠ[atTop]
      fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ)⁻¹)) * ENNReal.ofReal ((ψ n) ^ ((n : ℝ)⁻¹)) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.mul_rpow hn0 (hψ.1 n hn).le, ENNReal.ofReal_mul (Real.rpow_nonneg hn0 _)]

private lemma tendsto_ofReal_nat_rpow_inv :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ)⁻¹))) atTop (𝓝 1) := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.continuous_ofReal.tendsto 1).comp tendsto_nat_rpow_inv

/-- Multiplying a scaling function `ψ` by `n` yields a scaling function `ψ*(n) = n * ψ(n)`
(Subsections 4.1.2 and 4.2.2 of `arXiv:2506.16291v1`). -/
theorem isScalingFunction_mul_nat {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    IsScalingFunction (fun n : ℕ ↦ (n : ℝ) * ψ n) := by
  refine ⟨fun n hn ↦ mul_pos (Nat.cast_pos.mpr (by omega)) (hψ.1 n hn), ?_⟩
  refine (isScalingFunction_tendsto_atTop hψ).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (mul_div_cancel_left₀ (ψ n) (Nat.cast_ne_zero.mpr (by omega))).symm

/-- Multiplying a scaling function `ψ` by `n` preserves `b_ψ = smallBPsi ψ`
(Subsection 4.1.2 of `arXiv:2506.16291v1`, L1832–1835). -/
theorem smallBPsi_mul_nat {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    smallBPsi (fun n : ℕ ↦ (n : ℝ) * ψ n) = smallBPsi ψ := by
  rw [smallBPsi_def, smallBPsi_def, liminf_congr (ofReal_mul_nat_rpow_inv_eventually hψ)]
  exact ennreal_liminf_mul_of_tendsto_one tendsto_ofReal_nat_rpow_inv

/-- Multiplying a scaling function `ψ` by `n` preserves `B_ψ = bigBPsi ψ`
(Subsection 4.2.2 of `arXiv:2506.16291v1`, L1977–1980). -/
theorem bigBPsi_mul_nat {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    bigBPsi (fun n : ℕ ↦ (n : ℝ) * ψ n) = bigBPsi ψ := by
  rw [bigBPsi_def, bigBPsi_def, limsup_congr (ofReal_mul_nat_rpow_inv_eventually hψ)]
  exact ennreal_limsup_mul_of_tendsto_one tendsto_ofReal_nat_rpow_inv

/-! ### Comparison inequality `B_ψ ≤ β_ψ` (Section 1.3, L331) -/

private lemma bigBPsi_le_of_betaPsi_lt {ψ : ℕ → ℝ} (hψ : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    {R : ℝ} (hR : 0 < R) (hlt : betaPsi ψ < ENNReal.ofReal R) :
    bigBPsi ψ ≤ ENNReal.ofReal R := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlt (by isBoundedDefault))
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hstep : ∀ n ≥ N, ψ (n + 1) ≤ R * ψ n := fun n hn ↦ by
    have hlt' := (ENNReal.ofReal_lt_ofReal_iff hR).mp (hN₀ n (le_trans (le_max_left N₀ 1) hn))
    exact ((div_lt_iff₀ (hψ n (le_trans hN1 hn))).mp hlt').le
  have hbound_shift : ∀ d : ℕ, ψ (N + d) ≤ ψ N * R ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hstep (N + d) (Nat.le_add_right N d)
      calc ψ (N + (d + 1)) = ψ (N + d + 1) := by rw [Nat.add_assoc]
        _ ≤ R * ψ (N + d) := h1
        _ ≤ R * (ψ N * R ^ d) := mul_le_mul_of_nonneg_left ih hR.le
        _ = ψ N * R ^ (d + 1) := by rw [pow_succ']; ring
  let C : ℝ := ψ N / R ^ N
  have hCpos : 0 < C := div_pos (hψ N hN1) (pow_pos hR N)
  have hbound : ∀ n ≥ N, ψ n ≤ C * R ^ n := fun n hn ↦ by
    have h1 := hbound_shift (n - N)
    rw [Nat.add_sub_of_le hn] at h1
    rw [show C * R ^ n = ψ N * R ^ (n - N) from div_pow_mul_pow_eq hR.ne' hn]
    exact h1
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C ^ ((n : ℝ)⁻¹) * R))
      atTop (𝓝 (ENNReal.ofReal R)) := by
    have h1 : Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * R) atTop (𝓝 R) := by
      simpa [one_mul] using (tendsto_const_rpow_inv hCpos).mul_const R
    exact (ENNReal.continuous_ofReal.tendsto R).comp h1
  rw [bigBPsi_def, ← hlim_rhs.limsup_eq]
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (ψ n) ^ ((n : ℝ)⁻¹) ≤ C ^ ((n : ℝ)⁻¹) * R := by
    calc (ψ n) ^ ((n : ℝ)⁻¹)
        ≤ (C * R ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (hψ n (le_trans hN1 hn)).le (hbound n hn) (inv_nonneg.mpr hn0.le)
      _ = C ^ ((n : ℝ)⁻¹) * (R ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.mul_rpow hCpos.le (pow_nonneg hR.le n)
      _ = C ^ ((n : ℝ)⁻¹) * R := by
          rw [← Real.rpow_natCast, Real.rpow_rpow_inv hR.le hn0.ne']
  exact ENNReal.ofReal_le_ofReal hle

/-- Root-versus-ratio comparison `B_ψ ≤ β_ψ` for every positive sequence `ψ`
(`MR_FMWZ.tex`, Section 1.3, L331). -/
theorem bigBPsi_le_betaPsi {ψ : ℕ → ℝ} (hψ : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) :
    bigBPsi ψ ≤ betaPsi ψ := by
  rcases eq_or_ne (betaPsi ψ) ⊤ with htop | hne
  · rw [htop]; exact le_top
  let b : ℝ := (betaPsi ψ).toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hbeq : betaPsi ψ = ENNReal.ofReal b := (ENNReal.ofReal_toReal hne).symm
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (b + (k + 1 : ℝ)⁻¹))
      atTop (𝓝 (ENNReal.ofReal b)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ b + (k + 1 : ℝ)⁻¹) atTop (𝓝 b) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := b)).add h0
    exact (ENNReal.continuous_ofReal.tendsto b).comp h1
  rw [hbeq]
  refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  have hkpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hRpos : 0 < b + (k + 1 : ℝ)⁻¹ := by linarith
  have hlt : betaPsi ψ < ENNReal.ofReal (b + (k + 1 : ℝ)⁻¹) := by
    rw [hbeq]; exact (ENNReal.ofReal_lt_ofReal_iff hRpos).mpr (by linarith)
  exact bigBPsi_le_of_betaPsi_lt hψ hRpos hlt

/-! ### Subsection 4.1.2: Infimum envelope `g_ψ` (`MR_FMWZ.tex`, L1628–1830) -/

/-- Auxiliary matrix `c_{n, k}` of Section 4.1.2 (Equation (54)):
`ψ(k) * q^(n - k)` for `k ≤ n`, and `ψ(k)` for `k > n`. -/
def infEnvTerm (ψ : ℕ → ℝ) (q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then ψ k * q ^ (n - k) else ψ k

/-- Infimum envelope `g_ψ(n) = inf_{k ≥ 1} c_{n, k}` of Section 4.1.2 (Equation (55)). -/
noncomputable def infEnvelope (ψ : ℕ → ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  sInf (infEnvTerm ψ q n '' Ici 1)

/-- Smallest index `k_n = min {k ≥ 1 : c_{n, k} = g_ψ(n)}` attaining the infimum in `infEnvelope`
(Section 4.1.2, L1685–1687). Defaults to `1` if the infimum is not attained. -/
noncomputable def infEnvelopeMinIdx (ψ : ℕ → ℝ) (q : ℝ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ infEnvTerm ψ q n k = infEnvelope ψ q n then Nat.find h else 1

lemma infEnvTerm_eq_mul_pow (ψ : ℕ → ℝ) (q : ℝ) (n k : ℕ) :
    infEnvTerm ψ q n k = ψ k * q ^ (n - k) := by
  unfold infEnvTerm
  split_ifs with h
  · rfl
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), pow_zero, mul_one]

lemma infEnvTerm_self (ψ : ℕ → ℝ) (q : ℝ) (n : ℕ) : infEnvTerm ψ q n n = ψ n := by
  rw [infEnvTerm_eq_mul_pow, Nat.sub_self, pow_zero, mul_one]

lemma infEnvTerm_pos {ψ : ℕ → ℝ} (hψ : ∀ n ≥ 1, 0 < ψ n) {q : ℝ} (hq : 0 < q)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : 0 < infEnvTerm ψ q n k := by
  rw [infEnvTerm_eq_mul_pow]
  exact mul_pos (hψ k hk) (pow_pos hq _)

/-- Property (1) at the term level: `c_{n, k} ≤ c_{n+1, k} ≤ q * c_{n, k}`. -/
lemma infEnvTerm_step_bounds {ψ : ℕ → ℝ} (hψ : ∀ n ≥ 1, 0 < ψ n) {q : ℝ} (hq : 1 < q)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    infEnvTerm ψ q n k ≤ infEnvTerm ψ q (n + 1) k ∧
      infEnvTerm ψ q (n + 1) k ≤ q * infEnvTerm ψ q n k := by
  rw [infEnvTerm_eq_mul_pow, infEnvTerm_eq_mul_pow]
  have hψpos : 0 < ψ k := hψ k hk
  by_cases hkn : k ≤ n
  · rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']
    have hpos : 0 < ψ k * q ^ (n - k) := mul_pos hψpos (pow_pos (by linarith) _)
    exact ⟨by nlinarith, by linarith⟩
  · rw [show n - k = 0 by omega, show n + 1 - k = 0 by omega, pow_zero, mul_one]
    exact ⟨le_rfl, by nlinarith⟩

/-- For any scaling function `ψ`, the infimum defining `infEnvelope ψ q n` is attained at some
`k ≥ 1`. -/
lemma infEnvelope_exists_min {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) (q : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ infEnvelope ψ q n = infEnvTerm ψ q n k ∧
      ∀ j : ℕ, 1 ≤ j → infEnvelope ψ q n ≤ infEnvTerm ψ q n j := by
  obtain ⟨K₀, hK₀⟩ := tendsto_atTop_atTop.mp (isScalingFunction_tendsto_atTop hψ) (ψ n + 1)
  let K : ℕ := max K₀ n
  have hnK : n ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hn, le_max_right K₀ n⟩
  obtain ⟨k₀, hk₀mem, hk₀min⟩ :=
    Finset.exists_min_image (Finset.Icc 1 K) (infEnvTerm ψ q n) ⟨n, hnK⟩
  have hk₀1 : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀mem).1
  have hglobal : ∀ j : ℕ, 1 ≤ j → infEnvTerm ψ q n k₀ ≤ infEnvTerm ψ q n j := fun j hj ↦ by
    by_cases hjK : j ≤ K
    · exact hk₀min j (Finset.mem_Icc.mpr ⟨hj, hjK⟩)
    · have hterm : infEnvTerm ψ q n j = ψ j := by simp [infEnvTerm, show ¬ (j ≤ n) by omega]
      have hle_n : infEnvTerm ψ q n k₀ ≤ ψ n := by simpa [infEnvTerm_self] using hk₀min n hnK
      linarith [hK₀ j (by omega : K₀ ≤ j)]
  have hlb : infEnvTerm ψ q n k₀ ∈ lowerBounds (infEnvTerm ψ q n '' Ici 1) := by
    rintro _ ⟨j, hj, rfl⟩; exact hglobal j hj
  have hmem : infEnvTerm ψ q n k₀ ∈ infEnvTerm ψ q n '' Ici 1 := ⟨k₀, hk₀1, rfl⟩
  have heq : infEnvelope ψ q n = infEnvTerm ψ q n k₀ :=
    le_antisymm (csInf_le ⟨infEnvTerm ψ q n k₀, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)
  exact ⟨k₀, hk₀1, heq, fun j hj ↦ heq ▸ hglobal j hj⟩

lemma infEnvelope_le_term {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) (q : ℝ)
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    infEnvelope ψ q n ≤ infEnvTerm ψ q n k :=
  (infEnvelope_exists_min hψ q hn).choose_spec.2.2 k hk

lemma infEnvelopeMinIdx_spec {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) (q : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ infEnvelopeMinIdx ψ q n ∧
      infEnvTerm ψ q n (infEnvelopeMinIdx ψ q n) = infEnvelope ψ q n ∧
      ∀ k : ℕ, 1 ≤ k → k < infEnvelopeMinIdx ψ q n → infEnvelope ψ q n < infEnvTerm ψ q n k := by
  obtain ⟨k₀, hk₀1, heq, hle⟩ := infEnvelope_exists_min hψ q hn
  have hex : ∃ k : ℕ, 1 ≤ k ∧ infEnvTerm ψ q n k = infEnvelope ψ q n := ⟨k₀, hk₀1, heq.symm⟩
  classical
  rw [show infEnvelopeMinIdx ψ q n = Nat.find hex by simp [infEnvelopeMinIdx, hex]]
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨h1, h2, fun k hk1 hklt ↦ lt_of_le_of_ne (hle k hk1) fun hcontra ↦ ?_⟩
  exact Nat.find_min hex hklt ⟨hk1, hcontra.symm⟩

lemma infEnvelope_pos {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) {q : ℝ} (hq : 0 < q)
    {n : ℕ} (hn : 1 ≤ n) : 0 < infEnvelope ψ q n := by
  obtain ⟨hk1, heq, _⟩ := infEnvelopeMinIdx_spec hψ q hn
  rw [← heq]
  exact infEnvTerm_pos hψ.1 hq n hk1

/-- Property (1) of Section 4.1.2: `g_ψ(n) ≤ g_ψ(n + 1) ≤ q * g_ψ(n)`. -/
lemma infEnvelope_step_bounds {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) {q : ℝ} (hq : 1 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    infEnvelope ψ q n ≤ infEnvelope ψ q (n + 1) ∧
      infEnvelope ψ q (n + 1) ≤ q * infEnvelope ψ q n := by
  obtain ⟨hkn1, hkn_eq, _⟩ := infEnvelopeMinIdx_spec hψ q hn
  obtain ⟨hkn1', hkn_eq', _⟩ := infEnvelopeMinIdx_spec hψ q (by omega : 1 ≤ n + 1)
  constructor
  · calc infEnvelope ψ q n
        ≤ infEnvTerm ψ q n (infEnvelopeMinIdx ψ q (n + 1)) := infEnvelope_le_term hψ q hn hkn1'
      _ ≤ infEnvTerm ψ q (n + 1) (infEnvelopeMinIdx ψ q (n + 1)) :=
          (infEnvTerm_step_bounds hψ.1 hq n hkn1').1
      _ = infEnvelope ψ q (n + 1) := hkn_eq'
  · calc infEnvelope ψ q (n + 1)
        ≤ infEnvTerm ψ q (n + 1) (infEnvelopeMinIdx ψ q n) :=
          infEnvelope_le_term hψ q (by omega) hkn1
      _ ≤ q * infEnvTerm ψ q n (infEnvelopeMinIdx ψ q n) :=
          (infEnvTerm_step_bounds hψ.1 hq n hkn1).2
      _ = q * infEnvelope ψ q n := by rw [hkn_eq]

/-- Property (2a) of Section 4.1.2: the minimal index `k_n` is monotone in `n ≥ 1`. -/
lemma infEnvelopeMinIdx_step_mono {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) {q : ℝ} (hq : 1 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    infEnvelopeMinIdx ψ q n ≤ infEnvelopeMinIdx ψ q (n + 1) := by
  by_contra hlt
  push Not at hlt
  set k := infEnvelopeMinIdx ψ q (n + 1)
  set m := infEnvelopeMinIdx ψ q n
  obtain ⟨hm1, hm_eq, hm_lt⟩ := infEnvelopeMinIdx_spec hψ q hn
  obtain ⟨hk1, hk_eq, _⟩ := infEnvelopeMinIdx_spec hψ q (by omega : 1 ≤ n + 1)
  have hstrict : infEnvTerm ψ q n m < infEnvTerm ψ q n k := by rw [hm_eq]; exact hm_lt k hk1 hlt
  have hle_next : infEnvTerm ψ q (n + 1) k ≤ infEnvTerm ψ q (n + 1) m := by
    rw [hk_eq]; exact infEnvelope_le_term hψ q (by omega) hm1
  by_cases hmn : m ≤ n
  · have hcm : infEnvTerm ψ q (n + 1) m = q * infEnvTerm ψ q n m := by
      rw [infEnvTerm_eq_mul_pow, infEnvTerm_eq_mul_pow, show n + 1 - m = (n - m) + 1 by omega,
        pow_succ']; ring
    have hck : infEnvTerm ψ q (n + 1) k = q * infEnvTerm ψ q n k := by
      rw [infEnvTerm_eq_mul_pow, infEnvTerm_eq_mul_pow, show n + 1 - k = (n - k) + 1 by omega,
        pow_succ']; ring
    rw [hcm, hck] at hle_next; nlinarith
  · have hcm : infEnvTerm ψ q (n + 1) m = infEnvTerm ψ q n m := by
      rw [infEnvTerm_eq_mul_pow, infEnvTerm_eq_mul_pow, show n - m = 0 by omega,
        show n + 1 - m = 0 by omega]
    linarith [(infEnvTerm_step_bounds hψ.1 hq n hk1).1]

lemma infEnvelopeMinIdx_mono {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) {q : ℝ} (hq : 1 < q)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    infEnvelopeMinIdx ψ q n₁ ≤ infEnvelopeMinIdx ψ q n₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (Nat.le_add_right n₁ d)).trans
      (infEnvelopeMinIdx_step_mono hψ hq (by omega : 1 ≤ n₁ + d))

/-- Property (2b) of Section 4.1.2: `k_n → ∞` whenever `b_ψ < q`. -/
lemma infEnvelopeMinIdx_tendsto_atTop {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {b q : ℝ} (hb : 1 ≤ b) (hsmall : smallBPsi ψ = ENNReal.ofReal b) (hbq : b < q) :
    Tendsto (infEnvelopeMinIdx ψ q) atTop atTop := by
  have hq1 : 1 < q := lt_of_le_of_lt hb hbq
  have hq0 : 0 < q := by linarith
  rw [tendsto_atTop_atTop]
  intro M
  by_contra hnot
  push Not at hnot
  have hbdd : ∀ n ≥ 1, infEnvelopeMinIdx ψ q n ≤ M := fun n hn ↦ by
    obtain ⟨m, hmn, hmM⟩ := hnot n
    exact le_trans (infEnvelopeMinIdx_mono hψ hq1 hn hmn) (le_of_lt hmM)
  have hM1 : 1 ≤ M := le_trans (infEnvelopeMinIdx_spec hψ q le_rfl).1 (hbdd 1 le_rfl)
  obtain ⟨j₀, hj₀mem, hj₀min⟩ :=
    Finset.exists_min_image (Finset.Icc 1 M) (fun j ↦ ψ j / q ^ j)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩
  set C : ℝ := ψ j₀ / q ^ j₀
  have hCpos : 0 < C := div_pos (hψ.1 j₀ (Finset.mem_Icc.mp hj₀mem).1) (pow_pos hq0 j₀)
  have hlow : ∀ n ≥ M, C * q ^ n ≤ ψ n := fun n hn ↦ by
    have hn1 : 1 ≤ n := le_trans hM1 hn
    set k := infEnvelopeMinIdx ψ q n
    obtain ⟨hk1, hkeq, _⟩ := infEnvelopeMinIdx_spec hψ q hn1
    have hkM : k ≤ M := hbdd n hn1
    have hC_le : C ≤ ψ k / q ^ k := hj₀min k (Finset.mem_Icc.mpr ⟨hk1, hkM⟩)
    have hterm_eq : ψ k / q ^ k * q ^ n = infEnvTerm ψ q n k := by
      rw [infEnvTerm_eq_mul_pow, div_pow_mul_pow_eq hq0.ne' (le_trans hkM hn)]
    have hle_psi : infEnvTerm ψ q n k ≤ ψ n := by
      rw [hkeq, ← infEnvTerm_self ψ q n]; exact infEnvelope_le_term hψ q hn1 hn1
    calc C * q ^ n ≤ ψ k / q ^ k * q ^ n := mul_le_mul_of_nonneg_right hC_le (pow_nonneg hq0.le n)
      _ = infEnvTerm ψ q n k := hterm_eq
      _ ≤ ψ n := hle_psi
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C ^ ((n : ℝ)⁻¹) * q))
      atTop (𝓝 (ENNReal.ofReal q)) := by
    have h1 : Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * q) atTop (𝓝 q) := by
      simpa [one_mul] using (tendsto_const_rpow_inv hCpos).mul_const q
    exact (ENNReal.continuous_ofReal.tendsto q).comp h1
  have hq_le : ENNReal.ofReal q ≤ smallBPsi ψ := by
    rw [smallBPsi_def, ← hlim_lhs.liminf_eq]
    refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop M] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : C ^ ((n : ℝ)⁻¹) * q ≤ (ψ n) ^ ((n : ℝ)⁻¹) := by
      calc C ^ ((n : ℝ)⁻¹) * q
          = C ^ ((n : ℝ)⁻¹) * (q ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) := by
            rw [Real.rpow_rpow_inv hq0.le hn0.ne']
        _ = (C * q ^ n) ^ ((n : ℝ)⁻¹) := by
            rw [Real.rpow_natCast, ← Real.mul_rpow hCpos.le (pow_nonneg hq0.le n)]
        _ ≤ (ψ n) ^ ((n : ℝ)⁻¹) :=
            Real.rpow_le_rpow (mul_nonneg hCpos.le (pow_nonneg hq0.le n)) (hlow n hn)
              (inv_nonneg.mpr hn0.le)
    exact ENNReal.ofReal_le_ofReal hle
  rw [hsmall] at hq_le
  exact not_lt_of_ge hq_le ((ENNReal.ofReal_lt_ofReal_iff hq0).mpr hbq)

/-- Property (3a) of Section 4.1.2: `g_ψ(n) ≤ ψ(n)`. -/
lemma infEnvelope_le_self {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) (q : ℝ)
    {n : ℕ} (hn : 1 ≤ n) : infEnvelope ψ q n ≤ ψ n := by
  simpa [infEnvTerm_self] using infEnvelope_le_term hψ q hn hn

/-- Property (3b) of Section 4.1.2: `g_ψ(k_n) = ψ(k_n)`. -/
lemma infEnvelope_eq_at_minIdx {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) {q : ℝ} (hq : 1 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    infEnvelope ψ q (infEnvelopeMinIdx ψ q n) = ψ (infEnvelopeMinIdx ψ q n) := by
  set m := infEnvelopeMinIdx ψ q n
  obtain ⟨hm1, hmeq, _⟩ := infEnvelopeMinIdx_spec hψ q hn
  refine le_antisymm (infEnvelope_le_self hψ q hm1) ?_
  obtain ⟨k₀, hk₀1, hgm_eq, _⟩ := infEnvelope_exists_min hψ q hm1
  rw [hgm_eq, infEnvTerm_eq_mul_pow]
  have hle_n : ψ m * q ^ (n - m) ≤ ψ k₀ * q ^ (n - k₀) := by
    rw [← infEnvTerm_eq_mul_pow, ← infEnvTerm_eq_mul_pow, hmeq]
    exact infEnvelope_le_term hψ q hn hk₀1
  have hpow : q ^ (n - k₀) ≤ q ^ (m - k₀) * q ^ (n - m) := by
    calc q ^ (n - k₀) ≤ q ^ ((n - m) + (m - k₀)) := pow_le_pow_right₀ hq.le (by omega)
      _ = q ^ (m - k₀) * q ^ (n - m) := by rw [pow_add, mul_comm]
  have h1 : ψ m * q ^ (n - m) ≤ (ψ k₀ * q ^ (m - k₀)) * q ^ (n - m) := by
    calc ψ m * q ^ (n - m) ≤ ψ k₀ * q ^ (n - k₀) := hle_n
      _ ≤ ψ k₀ * (q ^ (m - k₀) * q ^ (n - m)) := mul_le_mul_of_nonneg_left hpow (hψ.1 k₀ hk₀1).le
      _ = (ψ k₀ * q ^ (m - k₀)) * q ^ (n - m) := by ring
  exact le_of_mul_le_mul_right h1 (pow_pos (by linarith : 0 < q) (n - m))

/-- Property (4) of Section 4.1.2: `g_ψ(n) / n → ∞`. -/
lemma infEnvelope_div_nat_tendsto {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ infEnvelope ψ q n / (n : ℝ)) atTop atTop := by
  have hq0 : 0 < q := by linarith
  have hδ : 0 < q - 1 := sub_pos.mpr hq
  rw [tendsto_atTop_atTop]
  intro M
  set M' : ℝ := max M 1
  have hM'pos : 0 < M' := by positivity
  obtain ⟨K₀, hK₀⟩ := tendsto_atTop_atTop.mp hψ.2 M'
  let K₁ : ℕ := max (max K₀ 1) (Nat.ceil ((q - 1)⁻¹) + 1)
  have hK₁1 : 1 ≤ K₁ := le_trans (le_max_right K₀ 1) (le_max_left _ _)
  obtain ⟨j₀, hj₀mem, hj₀min⟩ :=
    Finset.exists_min_image (Finset.Icc 1 K₁) (fun j ↦ ψ j / q ^ j)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK₁1⟩⟩
  set cmin : ℝ := ψ j₀ / q ^ j₀
  have hcmin : 0 < cmin := div_pos (hψ.1 j₀ (Finset.mem_Icc.mp hj₀mem).1) (pow_pos hq0 j₀)
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp (tendsto_pow_div_nat_atTop hq) (M' / cmin)
  refine ⟨max N₀ K₁, fun n hn ↦ ?_⟩
  have hnK₁ : K₁ ≤ n := le_trans (le_max_right N₀ K₁) hn
  have hn1 : 1 ≤ n := le_trans hK₁1 hnK₁
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨k, hk1, hgeq, _⟩ := infEnvelope_exists_min hψ q hn1
  rw [hgeq, infEnvTerm_eq_mul_pow]
  have hterm : M' * (n : ℝ) ≤ ψ k * q ^ (n - k) := by
    by_cases hkK₁ : K₁ ≤ k
    · have hkK₀ : K₀ ≤ k := le_trans (le_trans (le_max_left K₀ 1) (le_max_left _ _)) hkK₁
      have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hψk : M' * (k : ℝ) ≤ ψ k := (le_div_iff₀ hk0).mp (hK₀ k hkK₀)
      by_cases hkn : k ≤ n
      · have hbern : 1 + ((n - k : ℕ) : ℝ) * (q - 1) ≤ q ^ (n - k) := by
          simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q - 1) (n - k)
        have hkδ : 1 ≤ (k : ℝ) * (q - 1) := by
          have h1 : (q - 1)⁻¹ ≤ (k : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((q - 1)⁻¹) ≤ k by omega))
          linarith [(inv_le_iff_one_le_mul₀' hδ).mp h1]
        have hkn_cast : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.cast_sub hkn]; ring
        have hkq : (n : ℝ) ≤ (k : ℝ) * q ^ (n - k) := by
          calc (n : ℝ) = (k : ℝ) + 1 * ((n - k : ℕ) : ℝ) := by linarith
            _ ≤ (k : ℝ) + ((k : ℝ) * (q - 1)) * ((n - k : ℕ) : ℝ) := by
                nlinarith [Nat.cast_nonneg (α := ℝ) (n - k)]
            _ = (k : ℝ) * (1 + ((n - k : ℕ) : ℝ) * (q - 1)) := by ring
            _ ≤ (k : ℝ) * q ^ (n - k) := mul_le_mul_of_nonneg_left hbern hk0.le
        calc M' * (n : ℝ) ≤ M' * ((k : ℝ) * q ^ (n - k)) :=
              mul_le_mul_of_nonneg_left hkq hM'pos.le
          _ = (M' * (k : ℝ)) * q ^ (n - k) := by ring
          _ ≤ ψ k * q ^ (n - k) := mul_le_mul_of_nonneg_right hψk (pow_nonneg hq0.le _)
      · have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show n ≤ k by omega)
        rw [show n - k = 0 by omega, pow_zero, mul_one]
        exact (mul_le_mul_of_nonneg_left hnk hM'pos.le).trans hψk
    · have hk_le_K₁ : k ≤ K₁ := by omega
      have hc_le : cmin ≤ ψ k / q ^ k := hj₀min k (Finset.mem_Icc.mpr ⟨hk1, hk_le_K₁⟩)
      have hq_ge : M' / cmin * (n : ℝ) ≤ q ^ n :=
        (le_div_iff₀ hn0).mp (hN₀ n (le_trans (le_max_left N₀ K₁) hn))
      calc M' * (n : ℝ) = cmin * (M' / cmin * (n : ℝ)) := by field_simp
        _ ≤ cmin * q ^ n := mul_le_mul_of_nonneg_left hq_ge hcmin.le
        _ ≤ ψ k / q ^ k * q ^ n := mul_le_mul_of_nonneg_right hc_le (pow_nonneg hq0.le n)
        _ = ψ k * q ^ (n - k) := div_pow_mul_pow_eq hq0.ne' (le_trans hk_le_K₁ hnK₁)
  exact (le_max_left M 1).trans ((le_div_iff₀ hn0).mpr hterm)

/-- Main infimum envelope theorem of Subsection 4.1.2 (`MR_FMWZ.tex`, L1628–1830): for any scaling
function `ψ` with `b_ψ = ENNReal.ofReal b` (`1 ≤ b`) and any `ε > 0`, there exists a positive
increasing envelope `g ≤ ψ` with step growth `g(n + 1) ≤ (b + ε) * g(n)`, touching `ψ`
infinitely often (`limsup (g n / ψ n) = 1`), and satisfying `g(n) / n → ∞`. -/
theorem exists_lower_envelope_smallBPsi {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {b ε : ℝ} (hb : 1 ≤ b) (hsmall : smallBPsi ψ = ENNReal.ofReal b) (hε : 0 < ε) :
    ∃ g : ℕ → ℝ,
      (∀ n ≥ 1, 0 < g n) ∧
      (∀ n ≥ 1, g n ≤ g (n + 1)) ∧
      (∀ n ≥ 1, g (n + 1) ≤ (b + ε) * g n) ∧
      (∀ n ≥ 1, g n ≤ ψ n) ∧
      (∀ N : ℕ, ∃ m ≥ N, 1 ≤ m ∧ g m = ψ m) ∧
      limsup (fun n : ℕ ↦ ((g n / ψ n : ℝ) : EReal)) atTop = 1 ∧
      Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop atTop := by
  set q : ℝ := b + ε
  have hbq : b < q := by linarith
  have hq : 1 < q := lt_of_le_of_lt hb hbq
  have hinf_eq : ∀ N : ℕ, ∃ m ≥ N, 1 ≤ m ∧ infEnvelope ψ q m = ψ m := fun N ↦ by
    obtain ⟨n₀, hn₀⟩ :=
      tendsto_atTop_atTop.mp (infEnvelopeMinIdx_tendsto_atTop hψ hb hsmall hbq) (max N 1)
    have hge : max N 1 ≤ infEnvelopeMinIdx ψ q (max n₀ 1) := hn₀ (max n₀ 1) (le_max_left n₀ 1)
    exact ⟨infEnvelopeMinIdx ψ q (max n₀ 1), le_trans (le_max_left N 1) hge,
      le_trans (le_max_right N 1) hge, infEnvelope_eq_at_minIdx hψ hq (le_max_right n₀ 1)⟩
  have hlimsup : limsup (fun n : ℕ ↦ ((infEnvelope ψ q n / ψ n : ℝ) : EReal)) atTop = 1 := by
    refine le_antisymm ?_ ?_
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact_mod_cast (div_le_one (hψ.1 n hn)).mpr (infEnvelope_le_self hψ q hn)
    · refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      rw [frequently_atTop]
      intro N
      obtain ⟨m, hmN, hm1, hmeq⟩ := hinf_eq N
      exact ⟨m, hmN, by rw [hmeq, div_self (hψ.1 m hm1).ne']; norm_cast⟩
  exact ⟨infEnvelope ψ q,
    fun n hn ↦ infEnvelope_pos hψ (by linarith) hn,
    fun n hn ↦ (infEnvelope_step_bounds hψ hq hn).1,
    fun n hn ↦ (infEnvelope_step_bounds hψ hq hn).2,
    fun n hn ↦ infEnvelope_le_self hψ q hn,
    hinf_eq,
    hlimsup,
    infEnvelope_div_nat_tendsto hψ hq⟩

/-! ### Subsection 4.2.2: Supremum envelope `h_ψ` (`MR_FMWZ.tex`, L1937–1958) -/

/-- Log-scale auxiliary matrix `h_{n, k}` of Section 4.2.2 (corresponding to
`d_{n, k} = exp(α * h_{n, k})`): `ψ(k)` for `k ≤ n`, and `ψ(k) * q^(n - k)` for `k > n`. -/
noncomputable def supEnvTerm (ψ : ℕ → ℝ) (q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then ψ k else ψ k * q ^ ((n : ℤ) - (k : ℤ))

/-- Log-scale supremum envelope `h_ψ(n) = sup_{k ≥ 1} h_{n, k}` of Section 4.2.2 (corresponding
to `T_n = exp(α * h_ψ(n))`). -/
noncomputable def supEnvelope (ψ : ℕ → ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  sSup (supEnvTerm ψ q n '' Ici 1)

lemma supEnvTerm_eq_div_pow (ψ : ℕ → ℝ) (q : ℝ) (n k : ℕ) :
    supEnvTerm ψ q n k = ψ k / q ^ (k - n) := by
  unfold supEnvTerm
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, div_one]
  · have hsub : (n : ℤ) - (k : ℤ) = -((k - n : ℕ) : ℤ) := by omega
    rw [hsub, zpow_neg, zpow_natCast, div_eq_mul_inv]

lemma supEnvTerm_self (ψ : ℕ → ℝ) (q : ℝ) (n : ℕ) : supEnvTerm ψ q n n = ψ n := by
  simp [supEnvTerm]

/-- Pointwise step bounds for `h_{n, k}`: `h_{n, k} ≤ h_{n+1, k} ≤ q * h_{n, k}`. -/
lemma supEnvTerm_step_bounds {ψ : ℕ → ℝ} (hψ : ∀ n ≥ 1, 0 < ψ n) {q : ℝ} (hq : 1 < q)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    supEnvTerm ψ q n k ≤ supEnvTerm ψ q (n + 1) k ∧
      supEnvTerm ψ q (n + 1) k ≤ q * supEnvTerm ψ q n k := by
  have hq0 : 0 < q := by linarith
  rw [supEnvTerm_eq_div_pow, supEnvTerm_eq_div_pow]
  have hψpos : 0 < ψ k := hψ k hk
  by_cases hkn : k ≤ n
  · rw [show k - n = 0 by omega, show k - (n + 1) = 0 by omega, pow_zero, div_one]
    exact ⟨le_rfl, by nlinarith⟩
  · rw [show k - n = (k - (n + 1)) + 1 by omega, pow_succ]
    have hqpow : 0 < q ^ (k - (n + 1)) := pow_pos hq0 _
    have heq : q * (ψ k / (q ^ (k - (n + 1)) * q)) = ψ k / q ^ (k - (n + 1)) := by field_simp
    have hpos : 0 < ψ k / (q ^ (k - (n + 1)) * q) := div_pos hψpos (mul_pos hqpow hq0)
    rw [← heq]
    exact ⟨by nlinarith, le_rfl⟩

/-- When `B_ψ = ENNReal.ofReal B < ENNReal.ofReal q`, the ratio `ψ(k) / q^k` decays to `0`. -/
lemma tendsto_div_pow_zero_of_bigBPsi_lt {ψ : ℕ → ℝ} (hψ : ∀ n ≥ 1, 0 < ψ n)
    {B q : ℝ} (hB : 0 ≤ B) (hbig : bigBPsi ψ = ENNReal.ofReal B) (hBq : B < q) :
    Tendsto (fun k : ℕ ↦ ψ k / q ^ k) atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  let r : ℝ := (B + q) / 2
  have hrpos : 0 < r := by dsimp only [r]; linarith
  have hBr : B < r := by dsimp only [r]; linarith
  have hrq : r < q := by dsimp only [r]; linarith
  have hlt : bigBPsi ψ < ENNReal.ofReal r := by
    rw [hbig]; exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr hBr
  have hev := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
  have hgeom : Tendsto (fun k : ℕ ↦ (r / q) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hrpos.le hq0.le) ((div_lt_one hq0).mpr hrq)
  refine squeeze_zero' ?_ ?_ hgeom
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact div_nonneg (hψ k hk).le (pow_nonneg hq0.le k)
  · filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
    have hkr : (ψ k) ^ ((k : ℝ)⁻¹) < r := (ENNReal.ofReal_lt_ofReal_iff hrpos).mp hk
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hψle : ψ k ≤ r ^ k := by
      calc ψ k = ((ψ k) ^ ((k : ℝ)⁻¹)) ^ (k : ℝ) :=
            (Real.rpow_inv_rpow (hψ k hk1).le hk0.ne').symm
        _ ≤ r ^ (k : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (hψ k hk1).le _) hkr.le hk0.le
        _ = r ^ k := Real.rpow_natCast r k
    rw [div_pow]
    exact div_le_div_of_nonneg_right hψle (pow_nonneg hq0.le k)

/-- For `bigBPsi ψ = ENNReal.ofReal B < ENNReal.ofReal q`, the supremum `supEnvelope ψ q n` is
finite and attained at some index `m ≥ 1`. -/
lemma supEnvelope_exists_max {ψ : ℕ → ℝ} (hψ : ∀ n ≥ 1, 0 < ψ n)
    {B q : ℝ} (hB : 0 ≤ B) (hbig : bigBPsi ψ = ENNReal.ofReal B) (hBq : B < q)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ supEnvelope ψ q n = supEnvTerm ψ q n m ∧
      ∀ k : ℕ, 1 ≤ k → supEnvTerm ψ q n k ≤ supEnvelope ψ q n := by
  have hq0 : 0 < q := by linarith
  have hdecay : Tendsto (fun k : ℕ ↦ q ^ n * (ψ k / q ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_div_pow_zero_of_bigBPsi_lt hψ hB hbig hBq).const_mul (q ^ n)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hdecay.eventually (Iio_mem_nhds (hψ n hn)))
  let K : ℕ := max K₀ n
  have hnK : n ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hn, le_max_right K₀ n⟩
  obtain ⟨m₀, hm₀mem, hm₀max⟩ :=
    Finset.exists_max_image (Finset.Icc 1 K) (supEnvTerm ψ q n) ⟨n, hnK⟩
  have hm₀1 : 1 ≤ m₀ := (Finset.mem_Icc.mp hm₀mem).1
  have hglobal : ∀ k : ℕ, 1 ≤ k → supEnvTerm ψ q n k ≤ supEnvTerm ψ q n m₀ := fun k hk ↦ by
    by_cases hkK : k ≤ K
    · exact hm₀max k (Finset.mem_Icc.mpr ⟨hk, hkK⟩)
    · have hpow : q ^ k = q ^ n * q ^ (k - n) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : n ≤ k)]
      have hterm : supEnvTerm ψ q n k = q ^ n * (ψ k / q ^ k) := by
        rw [supEnvTerm_eq_div_pow, hpow]
        have hqn : q ^ n ≠ 0 := (pow_pos hq0 n).ne'
        have hqkn : q ^ (k - n) ≠ 0 := (pow_pos hq0 (k - n)).ne'
        field_simp
      have hle_m : ψ n ≤ supEnvTerm ψ q n m₀ := by simpa [supEnvTerm_self] using hm₀max n hnK
      linarith [hK₀ k (by omega : K₀ ≤ k)]
  have hub : supEnvTerm ψ q n m₀ ∈ upperBounds (supEnvTerm ψ q n '' Ici 1) := by
    rintro _ ⟨k, hk, rfl⟩; exact hglobal k hk
  have hmem : supEnvTerm ψ q n m₀ ∈ supEnvTerm ψ q n '' Ici 1 := ⟨m₀, hm₀1, rfl⟩
  have heq : supEnvelope ψ q n = supEnvTerm ψ q n m₀ :=
    le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨supEnvTerm ψ q n m₀, hub⟩ hmem)
  exact ⟨m₀, hm₀1, heq, fun k hk ↦ heq ▸ hglobal k hk⟩

lemma supEnvelope_ge_self {ψ : ℕ → ℝ} (hψ : ∀ n ≥ 1, 0 < ψ n)
    {B q : ℝ} (hB : 0 ≤ B) (hbig : bigBPsi ψ = ENNReal.ofReal B) (hBq : B < q)
    {n : ℕ} (hn : 1 ≤ n) : ψ n ≤ supEnvelope ψ q n := by
  simpa [supEnvTerm_self] using (supEnvelope_exists_max hψ hB hbig hBq hn).choose_spec.2.2 n hn

/-- At any maximizer `m` of `supEnvelope ψ q n`, the envelope touches `ψ`: `h_ψ(m) = ψ(m)`. -/
lemma supEnvelope_eq_at_max {ψ : ℕ → ℝ} (hψ : ∀ n ≥ 1, 0 < ψ n)
    {B q : ℝ} (hB : 1 ≤ B) (hbig : bigBPsi ψ = ENNReal.ofReal B) (hBq : B < q)
    {n m : ℕ} (hm : 1 ≤ m) (hmax : ∀ k : ℕ, 1 ≤ k → supEnvTerm ψ q n k ≤ supEnvTerm ψ q n m) :
    supEnvelope ψ q m = ψ m := by
  have hq1 : 1 < q := lt_of_le_of_lt hB hBq
  have hq0 : 0 < q := by linarith
  have hB0 : 0 ≤ B := by linarith
  refine le_antisymm ?_ (supEnvelope_ge_self hψ hB0 hbig hBq hm)
  obtain ⟨k₀, hk₀1, hgm_eq, _⟩ := supEnvelope_exists_max hψ hB0 hbig hBq hm
  rw [hgm_eq, supEnvTerm_eq_div_pow]
  have hle_n := hmax k₀ hk₀1
  rw [supEnvTerm_eq_div_pow, supEnvTerm_eq_div_pow] at hle_n
  have hpow : q ^ (k₀ - n) ≤ q ^ (k₀ - m) * q ^ (m - n) := by
    calc q ^ (k₀ - n) ≤ q ^ ((k₀ - m) + (m - n)) := pow_le_pow_right₀ hq1.le (by omega)
      _ = q ^ (k₀ - m) * q ^ (m - n) := pow_add q (k₀ - m) (m - n)
  have h1 : ψ k₀ / (q ^ (k₀ - m) * q ^ (m - n)) ≤ ψ m / q ^ (m - n) :=
    (div_le_div_of_nonneg_left (hψ k₀ hk₀1).le (pow_pos hq0 _) hpow).trans hle_n
  rw [div_mul_eq_div_div] at h1
  exact (div_le_div_iff_of_pos_right (pow_pos hq0 (m - n))).mp h1

/-- Step bounds for `h_ψ`: `h_ψ(n) ≤ h_ψ(n + 1) ≤ q * h_ψ(n)`. -/
lemma supEnvelope_step_bounds {ψ : ℕ → ℝ} (hψ : ∀ n ≥ 1, 0 < ψ n)
    {B q : ℝ} (hB : 1 ≤ B) (hbig : bigBPsi ψ = ENNReal.ofReal B) (hBq : B < q)
    {n : ℕ} (hn : 1 ≤ n) :
    supEnvelope ψ q n ≤ supEnvelope ψ q (n + 1) ∧
      supEnvelope ψ q (n + 1) ≤ q * supEnvelope ψ q n := by
  have hq1 : 1 < q := lt_of_le_of_lt hB hBq
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨m, hm1, hm_eq, hm_max⟩ := supEnvelope_exists_max hψ hB0 hbig hBq hn
  obtain ⟨m', hm'1, hm'_eq, hm'_max⟩ :=
    supEnvelope_exists_max hψ hB0 hbig hBq (by omega : 1 ≤ n + 1)
  constructor
  · calc supEnvelope ψ q n = supEnvTerm ψ q n m := hm_eq
      _ ≤ supEnvTerm ψ q (n + 1) m := (supEnvTerm_step_bounds hψ hq1 n hm1).1
      _ ≤ supEnvelope ψ q (n + 1) := hm'_max m hm1
  · calc supEnvelope ψ q (n + 1) = supEnvTerm ψ q (n + 1) m' := hm'_eq
      _ ≤ q * supEnvTerm ψ q n m' := (supEnvTerm_step_bounds hψ hq1 n hm'1).2
      _ ≤ q * supEnvelope ψ q n := mul_le_mul_of_nonneg_left (hm_max m' hm'1) (by linarith)

/-- Main supremum envelope theorem of Subsection 4.2.2 (`MR_FMWZ.tex`, L1937–1958, after
Fang–Shang–Wu): for any scaling function `ψ` with `B_ψ = ENNReal.ofReal B` (`1 ≤ B`) and any
`ε > 0`, there exists a positive increasing envelope `h ≥ ψ` with step growth
`h(n + 1) ≤ (B + ε) * h(n)`, touching `ψ` infinitely often (`liminf (h n / ψ n) = 1`), and
satisfying `h(n) / n → ∞`. -/
theorem exists_upper_envelope_bigBPsi {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {B ε : ℝ} (hB : 1 ≤ B) (hbig : bigBPsi ψ = ENNReal.ofReal B) (hε : 0 < ε) :
    ∃ h : ℕ → ℝ,
      (∀ n ≥ 1, 0 < h n) ∧
      (∀ n ≥ 1, h n ≤ h (n + 1)) ∧
      (∀ n ≥ 1, h (n + 1) ≤ (B + ε) * h n) ∧
      (∀ n ≥ 1, ψ n ≤ h n) ∧
      (∀ N : ℕ, ∃ m ≥ N, 1 ≤ m ∧ h m = ψ m) ∧
      liminf (fun n : ℕ ↦ ((h n / ψ n : ℝ) : EReal)) atTop = 1 ∧
      Tendsto (fun n : ℕ ↦ h n / (n : ℝ)) atTop atTop := by
  set q : ℝ := B + ε
  have hBq : B < q := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hinf_eq : ∀ N : ℕ, ∃ m ≥ N, 1 ≤ m ∧ supEnvelope ψ q m = ψ m := fun N ↦ by
    let N' : ℕ := max N 1
    have hN'1 : 1 ≤ N' := le_max_right N 1
    obtain ⟨j₀, _, hj₀max⟩ :=
      Finset.exists_max_image (Finset.Icc 1 N') ψ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN'1⟩⟩
    obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atTop.mp (isScalingFunction_tendsto_atTop hψ) (ψ j₀ + 1)
    let n : ℕ := max n₀ N'
    have hnN' : N' ≤ n := le_max_right n₀ N'
    have hn1 : 1 ≤ n := le_trans hN'1 hnN'
    have hψn_gt : ψ j₀ < ψ n := by linarith [hn₀ n (le_max_left n₀ N')]
    obtain ⟨m, hm1, hmeq, hmax⟩ := supEnvelope_exists_max hψ.1 hB0 hbig hBq hn1
    have hmN' : N' < m := by
      by_contra hle
      push Not at hle
      have hterm : supEnvTerm ψ q n m = ψ m := by simp [supEnvTerm, le_trans hle hnN']
      have hψm_le : ψ m ≤ ψ j₀ := hj₀max m (Finset.mem_Icc.mpr ⟨hm1, hle⟩)
      have hge : ψ n ≤ supEnvelope ψ q n := supEnvelope_ge_self hψ.1 hB0 hbig hBq hn1
      linarith
    have hm_at : supEnvelope ψ q m = ψ m :=
      supEnvelope_eq_at_max hψ.1 hB hbig hBq hm1 (fun k hk ↦ hmeq ▸ hmax k hk)
    exact ⟨m, le_trans (le_max_left N 1) (le_of_lt hmN'), hm1, hm_at⟩
  have hliminf : liminf (fun n : ℕ ↦ ((supEnvelope ψ q n / ψ n : ℝ) : EReal)) atTop = 1 := by
    refine le_antisymm ?_ ?_
    · refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
      rw [frequently_atTop]
      intro N
      obtain ⟨m, hmN, hm1, hmeq⟩ := hinf_eq N
      exact ⟨m, hmN, by rw [hmeq, div_self (hψ.1 m hm1).ne']; norm_cast⟩
    · refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact_mod_cast (one_le_div (hψ.1 n hn)).mpr (supEnvelope_ge_self hψ.1 hB0 hbig hBq hn)
  have htend : Tendsto (fun n : ℕ ↦ supEnvelope ψ q n / (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hψ.2
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (supEnvelope_ge_self hψ.1 hB0 hbig hBq hn) (Nat.cast_nonneg n)
  exact ⟨supEnvelope ψ q,
    fun n hn ↦ lt_of_lt_of_le (hψ.1 n hn) (supEnvelope_ge_self hψ.1 hB0 hbig hBq hn),
    fun n hn ↦ (supEnvelope_step_bounds hψ.1 hB hbig hBq hn).1,
    fun n hn ↦ (supEnvelope_step_bounds hψ.1 hB hbig hBq hn).2,
    fun n hn ↦ supEnvelope_ge_self hψ.1 hB0 hbig hBq hn,
    hinf_eq,
    hliminf,
    htend⟩

end Papers.arxiv_2506_16291
