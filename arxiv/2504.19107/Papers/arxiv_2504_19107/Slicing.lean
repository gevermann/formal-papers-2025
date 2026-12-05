module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takiko Sasaki, Kerun Shao, Hiroyuki Takamura, "Slicing method for nonlinear integral inequalities
related to critical nonlinear wave equations", arXiv:2504.19107 (published in AIMS Mathematics,
10(7) (2025), 16796-16803, DOI: 10.3934/math.2025754), https://arxiv.org/abs/2504.19107.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_19107.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Slicing Method and Main Lifespan Upper Bound

Proves the main lifespan upper bound (Theorem 2.1 of Sasaki, Shao, and Takamura,
`arXiv:2504.19107`, AIMS Mathematics 10(7) (2025), 16796–16803) together with the
critical-wave specialization (Remark 2.1) and a concrete non-vacuity witness showing joint
satisfiability of all hypotheses on a genuine non-trivial solution.

## Proof structure

To obtain the exact limiting radius `R_∞ = R * ∏_{k=1}^∞ (1 + 2^{-k})` and exact constant `D`
of the paper (resolving the `k = 0` vs `k = 1` product-index shift in the paper's proof), we use
the slicing radii `R_{j+1} = (1 + 2^{-(j+1)}) * R_j` together with an elementary tangent-line
lower bound for the exponentially weighted power integral
`∫_0^{a+W} exp(-v) * (a + W - v)^α dv ≥ (1 - exp(-2a)) * W^α` (valid for all `a > 0`, `W ≥ 0`,
`α ≥ 1`), which gives `(1 - exp(-2a_j)) ≥ 2^{-(j+1)}` at every step.

## Main declarations

- `Papers.arxiv_2504_19107.exp_weighted_rpow_integral_lower`: elementary lower bound
  `(1 - exp (-2 * a)) * W ^ α ≤ ∫ v in 0..(a + W), exp (-v) * (a + W - v) ^ α` for `a > 0`,
  `W ≥ 0`, `1 ≤ α`.
- `Papers.arxiv_2504_19107.integral_log_div_rpow_eq`: change-of-variables identity
  for `∫ s in R₀..t, (log (s / R₀)) ^ α`.
- `Papers.arxiv_2504_19107.integral_inv_mul_log_div_rpow`: exact evaluation
  `∫ r in R₀..s, r⁻¹ * (log (r / R₀)) ^ α = (log (s / R₀)) ^ (α + 1) / (α + 1)` for `α ≥ 0`.
- `Papers.arxiv_2504_19107.slicing_step`: one-step induction upgrading a lower bound
  on `[R₀, T)` with `(A₀, b₀, c₀)` to `[(1 + 2^{-(j+1)}) * R₀, T)` with `(A₁, b₁, c₁)`.
- `Papers.arxiv_2504_19107.slicing_lifespan_bound`: repaired Theorem 2.1 under
  `SatisfiesNII`, `ExponentCond`, `0 ≤ z`, and `0 < lifespanExponent b c x z p`.
- `Papers.arxiv_2504_19107.slicing_lifespan_bound_critical`: Remark 2.1 specialization
  (`a = 1`, `b = 0`, `c = 1`, `x = -p`, `y = -p - 1`, `z = 1`).
- `Papers.arxiv_2504_19107.exists_nontrivial_critical_solution`: non-vacuity witness
  showing that all hypotheses of both `slicing_lifespan_bound` and
  `slicing_lifespan_bound_critical` are jointly inhabited on a genuine continuous function
  `H : ℝ → ℝ` on `[R, T)`.

## Source correspondence

All references are to `arXiv:2504.19107`:
- Theorem 2.1 and Eq. (2.1): `slicing_lifespan_bound`.
- Remark 2.1: `slicing_lifespan_bound_critical`.

Two hypotheses omitted from Eq. (1.2) in the paper are required for Theorem 2.1: `0 ≤ z` and
`0 < x + z + 1 + (c - b) * (p - 1)`. Counterexamples when either hypothesis fails are proved in
`Papers.arxiv_2504_19107.Counterexamples` and documented in `README.md#formalization-notes`.
-/

open MeasureTheory Set Real Filter
open scoped Topology

namespace Papers.arxiv_2504_19107

section Auxiliary

private lemma aux_exp_ineq (a : ℝ) (ha : 0 < a) :
    0 ≤ a - 1 + (a + 1) * exp (-2 * a) := by
  have h1 : 0 ≤ exp (2 * a) * (a - 1) + (a + 1) := by
    let g : ℝ → ℝ := fun u ↦ exp (2 * u) * (u - 1) + (u + 1)
    let g' : ℝ → ℝ := fun u ↦ exp (2 * u) * (2 * u - 1) + 1
    have hg'_deriv : ∀ u : ℝ, HasDerivAt g' (4 * u * exp (2 * u)) u := by
      intro u
      have h1' : HasDerivAt (fun t ↦ exp (2 * t)) (exp (2 * u) * 2) u := by
        simpa using ((hasDerivAt_id u).const_mul 2).exp
      have h2' : HasDerivAt (fun t ↦ 2 * t - 1) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
      have h3' := (h1'.mul h2').add_const 1
      convert h3' using 1
      ring
    have hg'_nonneg : ∀ u ≥ 0, 0 ≤ g' u := by
      intro u hu
      have hmono : MonotoneOn g' (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hg'_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [(hg'_deriv t).deriv]
            have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
            positivity)
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]
      exact hmono (by simp) hu hu
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
      intro u
      have h1' : HasDerivAt (fun t ↦ exp (2 * t)) (exp (2 * u) * 2) u := by
        simpa using ((hasDerivAt_id u).const_mul 2).exp
      have h2' : HasDerivAt (fun t ↦ t - 1) 1 u := (hasDerivAt_id u).sub_const 1
      have h3' : HasDerivAt (fun t ↦ t + 1) 1 u := (hasDerivAt_id u).add_const 1
      convert (h1'.mul h2').add h3' using 1
      dsimp [g']
      ring
    have hg_mono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hg_deriv t).deriv]
          exact hg'_nonneg t (le_of_lt (by simpa using ht)))
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono (by simp) ha.le ha.le
  have hmul : a - 1 + (a + 1) * exp (-2 * a) =
      exp (-2 * a) * (exp (2 * a) * (a - 1) + (a + 1)) := by
    rw [mul_add, ← mul_assoc, ← Real.exp_add]
    have : -2 * a + 2 * a = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
    ring
  rw [hmul]
  exact mul_nonneg (Real.exp_pos _).le h1

private lemma rpow_tangent_lower {y W α : ℝ} (hy : 0 ≤ y) (hW : 0 < W) (hα : 1 ≤ α) :
    W ^ α + α * W ^ (α - 1) * (y - W) ≤ y ^ α := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ α) := convexOn_rpow hα
  have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * W ^ (α - 1)) W :=
    Real.hasDerivAt_rpow_const (Or.inl hW.ne')
  by_cases hyW : y = W
  · subst hyW; simp
  · rcases lt_or_gt_of_ne hyW with hlt | hgt
    · have hslope : slope (fun t : ℝ ↦ t ^ α) y W ≤ α * W ^ (α - 1) := by
        have h1 := hconv.slope_le_deriv hy hW.le hlt hderiv.differentiableAt
        simpa [hderiv.deriv] using h1
      rw [slope_def_field] at hslope
      have hsub : 0 < W - y := sub_pos.mpr hlt
      have hmul := (div_le_iff₀ hsub).mp hslope
      linarith
    · have hslope : α * W ^ (α - 1) ≤ slope (fun t : ℝ ↦ t ^ α) W y := by
        have h1 := hconv.deriv_le_slope hW.le hy hgt hderiv.differentiableAt
        simpa [hderiv.deriv] using h1
      rw [slope_def_field] at hslope
      have hsub : 0 < y - W := sub_pos.mpr hgt
      have hmul := (le_div_iff₀ hsub).mp hslope
      linarith

private lemma integral_exp_neg (b : ℝ) :
    ∫ v in (0 : ℝ)..b, exp (-v) = 1 - exp (-b) := by
  have h : ∀ v ∈ uIcc (0 : ℝ) b, HasDerivAt (fun t ↦ -exp (-t)) (exp (-v)) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun t ↦ exp (-t)) (-exp (-v)) v := by
      simpa using (hasDerivAt_neg v).exp
    have h2 : HasDerivAt (fun t ↦ -exp (-t)) (-(-exp (-v))) v := h1.neg
    simpa using h2
  have hint : IntervalIntegrable (fun v : ℝ ↦ exp (-v)) volume 0 b :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hint]
  simp
  ring

private lemma integral_exp_neg_mul_linear (a b : ℝ) :
    ∫ v in (0 : ℝ)..b, exp (-v) * (a - v) =
      a * (1 - exp (-b)) - (1 - (1 + b) * exp (-b)) := by
  have h : ∀ v ∈ uIcc (0 : ℝ) b,
      HasDerivAt (fun t ↦ (t + 1 - a) * exp (-t)) (exp (-v) * (a - v)) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun t ↦ t + 1 - a) 1 v := ((hasDerivAt_id v).add_const 1).sub_const a
    have h2 : HasDerivAt (fun t ↦ exp (-t)) (-exp (-v)) v := by
      simpa using (hasDerivAt_neg v).exp
    convert h1.mul h2 using 1
    ring
  have hint : IntervalIntegrable (fun v : ℝ ↦ exp (-v) * (a - v)) volume 0 b :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hint]
  simp
  ring

private lemma linear_exp_term_nonneg {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hb2a : b ≤ 2 * a) :
    0 ≤ a * (1 - exp (-b)) - (1 - (1 + b) * exp (-b)) := by
  let f : ℝ → ℝ := fun u ↦ a * (1 - exp (-u)) - (1 - (1 + u) * exp (-u))
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (exp (-u) * (a - u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t ↦ a * (1 - exp (-t))) (a * exp (-u)) u := by
      have := ((hasDerivAt_neg u).exp).const_sub 1 |>.const_mul a
      convert this using 1; ring
    have h2 : HasDerivAt (fun t ↦ 1 - (1 + t) * exp (-t)) (u * exp (-u)) u := by
      have ha' : HasDerivAt (fun t ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add 1
      have hb' : HasDerivAt (fun t ↦ exp (-t)) (-exp (-u)) u := by
        simpa using (hasDerivAt_neg u).exp
      have hm := (ha'.mul hb').const_sub 1
      convert hm using 1; ring
    convert h1.sub h2 using 1; ring
  by_cases hba : b ≤ a
  · have hmono : MonotoneOn f (Icc 0 a) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
        (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hf_deriv t).deriv]
          rw [interior_Icc] at ht
          exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ht.2.le))
    have h0 : f 0 = 0 := by simp [f]
    rw [← h0]
    exact hmono ⟨le_rfl, ha.le⟩ ⟨hb0, hba⟩ hb0
  · push Not at hba
    have hanti : AntitoneOn f (Icc a (2 * a)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a (2 * a))
        (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hf_deriv t).deriv]
          rw [interior_Icc] at ht
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr ht.1.le))
    have h2a : 0 ≤ f (2 * a) := by
      have h := aux_exp_ineq a ha
      dsimp [f]
      rw [show -(2 * a) = -2 * a by ring]
      linarith
    exact h2a.trans (hanti ⟨hba.le, hb2a⟩ ⟨by linarith, le_rfl⟩ hb2a)

private lemma case2_exp_ineq {a W : ℝ} (ha : 0 < a) (hW0 : 0 ≤ W) (hWa : W ≤ a) :
    (1 - exp (-2 * a)) * W ≤ a + W - 1 + exp (-(a + W)) := by
  let h : ℝ → ℝ := fun u ↦ u - 1 + exp (-u) - (1 - exp (-2 * a)) * (u - a)
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (exp (-2 * a) - exp (-u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t ↦ t - 1 + exp (-t)) (1 - exp (-u)) u := by
      have ha' : HasDerivAt (fun t ↦ t - 1) 1 u := (hasDerivAt_id u).sub_const 1
      have hb' : HasDerivAt (fun t ↦ exp (-t)) (-exp (-u)) u := by
        simpa using (hasDerivAt_neg u).exp
      simpa [sub_eq_add_neg] using ha'.fun_add hb'
    have h2 : HasDerivAt (fun t ↦ (1 - exp (-2 * a)) * (t - a)) (1 - exp (-2 * a)) u := by
      simpa using ((hasDerivAt_id u).sub_const a).const_mul (1 - exp (-2 * a))
    have hsub := h1.sub h2
    convert hsub using 1
    ring
  have hanti : AntitoneOn h (Icc a (2 * a)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a (2 * a))
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hh_deriv t).deriv]
        rw [interior_Icc] at ht
        exact sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith [ht.2])))
  have h2a : 0 ≤ h (2 * a) := by
    have haux := aux_exp_ineq a ha
    dsimp [h]
    rw [show -(2 * a) = -2 * a by ring]
    linarith
  have hx : h (2 * a) ≤ h (a + W) :=
    hanti ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hres : 0 ≤ h (a + W) := h2a.trans hx
  dsimp [h] at hres
  linarith

private lemma one_sub_exp_neg_two_log_ge (k : ℕ) :
    (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤ 1 - exp (-2 * log (1 + (2 : ℝ) ^ (-(k + 1 : ℤ)))) := by
  set N : ℝ := (2 : ℝ) ^ (k + 1)
  have hN2 : (2 : ℝ) ≤ N := by
    have hk : (1 : ℕ) ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hk
  have hNpos : 0 < N := by linarith
  have hinv : (2 : ℝ) ^ (-(k + 1 : ℤ)) = N⁻¹ := by
    have hcast : (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hcast, zpow_neg, zpow_natCast]
  rw [hinv]
  have hlog_pos : 0 < 1 + N⁻¹ := by positivity
  have hexp : exp (-2 * log (1 + N⁻¹)) = (1 + N⁻¹) ^ (-(2 : ℤ)) := by
    rw [show -2 * log (1 + N⁻¹) = ((-2 : ℤ) : ℝ) * log (1 + N⁻¹) by norm_num,
      mul_comm, ← Real.rpow_def_of_pos hlog_pos, Real.rpow_intCast]
  rw [hexp, zpow_neg, show (1 + N⁻¹) ^ (2 : ℤ) = (1 + N⁻¹) ^ (2 : ℕ) by norm_cast]
  have h1N : 1 + N⁻¹ = (N + 1) / N := by field_simp
  rw [h1N, div_pow, inv_div]
  have hden : 0 < (N + 1) ^ 2 := by positivity
  rw [le_sub_iff_add_le, inv_eq_one_div, div_add_div _ _ hNpos.ne' hden.ne',
    div_le_one (by positivity)]
  nlinarith

private lemma nonneg_c_of_continuousOn {H : ℝ → ℝ} {A R T a b c : ℝ}
    (hA : 0 < A) (hR : 1 < R) (hRT : R < T)
    (hcont : ContinuousOn H (Ico R T))
    (hlower : ∀ t ∈ Ico R T, A * t ^ a * (log t) ^ (-b) * (log (t / R)) ^ c ≤ H t) :
    0 ≤ c := by
  by_contra hc
  push Not at hc
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hlogR : 0 < log R := Real.log_pos hR
  let m : ℝ := (R + T) / 2
  have hRm : R < m := by dsimp [m]; linarith
  have hmT : m < T := by dsimp [m]; linarith
  have hsub : Icc R m ⊆ Ico R T := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hmT⟩
  have hbdd : BddAbove (H '' Icc R m) :=
    (isCompact_Icc.image_of_continuousOn (hcont.mono hsub)).bddAbove
  rcases hbdd with ⟨M, hM⟩
  have hK : 0 < A * R ^ a * (log R) ^ (-b) := by positivity
  have htend_log : Tendsto (fun t : ℝ ↦ log (t / R)) (𝓝[>] R) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc0 : ContinuousAt (fun t : ℝ ↦ log (t / R)) R :=
        (continuousAt_id.div_const R).log (div_ne_zero hRpos.ne' hRpos.ne')
      simpa [div_self hRpos.ne', Real.log_one] using hc0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.log_pos ((one_lt_div hRpos).mpr ht)
  have htend_rpow : Tendsto (fun u : ℝ ↦ u ^ c) (𝓝[>] 0) atTop := by
    have hneg : 0 < -c := neg_pos.mpr hc
    have hpos : Tendsto (fun u : ℝ ↦ u ^ (-c)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun u : ℝ ↦ u ^ (-c)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (-c))) :=
          (continuous_rpow_const hneg.le).continuousAt.tendsto
        rw [Real.zero_rpow hneg.ne'] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact Real.rpow_pos_of_pos hu _
    have hinv := tendsto_inv_nhdsGT_zero.comp hpos
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp [Real.rpow_neg (le_of_lt hu)]
  have htend_pref : Tendsto (fun t : ℝ ↦ A * t ^ a * (log t) ^ (-b)) (𝓝[>] R)
      (𝓝 (A * R ^ a * (log R) ^ (-b))) := by
    have hc1 : ContinuousAt (fun t : ℝ ↦ A * t ^ a * (log t) ^ (-b)) R := by
      refine (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hRpos.ne'))).mul ?_
      exact (continuousAt_id.log hRpos.ne').rpow_const (Or.inl hlogR.ne')
    exact hc1.tendsto.mono_left nhdsWithin_le_nhds
  have htend_prod : Tendsto (fun t : ℝ ↦ A * t ^ a * (log t) ^ (-b) * (log (t / R)) ^ c)
      (𝓝[>] R) atTop :=
    Filter.Tendsto.pos_mul_atTop hK htend_pref (htend_rpow.comp htend_log)
  have hev1 : ∀ᶠ t in 𝓝[>] R, M + 1 ≤ A * t ^ a * (log t) ^ (-b) * (log (t / R)) ^ c :=
    htend_prod.eventually (Filter.eventually_ge_atTop (M + 1))
  have hev2 : ∀ᶠ t in 𝓝[>] R, t < m :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hRm)
  rcases ((hev1.and hev2).and self_mem_nhdsWithin).exists with ⟨t, ⟨hbig, htm⟩, hRt⟩
  have ht_Icc : t ∈ Icc R m := ⟨hRt.le, htm.le⟩
  have hHt_le : H t ≤ M := hM ⟨t, ht_Icc, rfl⟩
  have hHt_ge : A * t ^ a * (log t) ^ (-b) * (log (t / R)) ^ c ≤ H t :=
    hlower t (hsub ht_Icc)
  linarith

end Auxiliary

public section

/-- Elementary tangent-line lower bound for the exponentially weighted power integral:
for all `a > 0`, `W ≥ 0`, and `α ≥ 1`,
`(1 - exp (-2 * a)) * W ^ α ≤ ∫ v in 0..(a + W), exp (-v) * (a + W - v) ^ α`. -/
theorem exp_weighted_rpow_integral_lower {a W α : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (hα : 1 ≤ α) :
    (1 - exp (-2 * a)) * W ^ α ≤
      ∫ v in (0 : ℝ)..(a + W), exp (-v) * (a + W - v) ^ α := by
  have hαpos : 0 < α := by linarith
  by_cases hW0 : W = 0
  · subst hW0
    rw [Real.zero_rpow hαpos.ne', mul_zero, add_zero]
    exact intervalIntegral.integral_nonneg ha.le fun v hv ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (sub_nonneg.mpr hv.2) _)
  · have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
    have hcont : ContinuousOn (fun v ↦ exp (-v) * (a + W - v) ^ α) (uIcc 0 (a + W)) := by
      apply ContinuousOn.mul (by fun_prop)
      exact (continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ ↦ Or.inr hαpos.le)
    by_cases hWa : a ≤ W
    · have h2a_le : 2 * a ≤ a + W := by linarith
      have hsplit : ∫ v in (0 : ℝ)..(a + W), exp (-v) * (a + W - v) ^ α =
          (∫ v in (0 : ℝ)..(2 * a), exp (-v) * (a + W - v) ^ α) +
          (∫ v in (2 * a)..(a + W), exp (-v) * (a + W - v) ^ α) := by
        symm
        apply intervalIntegral.integral_add_adjacent_intervals
        · exact (hcont.mono (uIcc_subset_uIcc_left (by
            rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, h2a_le⟩))).intervalIntegrable
        · exact (hcont.mono (uIcc_subset_uIcc_right (by
            rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, h2a_le⟩))).intervalIntegrable
      have htail : 0 ≤ ∫ v in (2 * a)..(a + W), exp (-v) * (a + W - v) ^ α :=
        intervalIntegral.integral_nonneg h2a_le fun v hv ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (sub_nonneg.mpr hv.2) _)
      have hhead : (1 - exp (-2 * a)) * W ^ α ≤
          ∫ v in (0 : ℝ)..(2 * a), exp (-v) * (a + W - v) ^ α := by
        have hint1 : IntervalIntegrable
            (fun v ↦ exp (-v) * (W ^ α + α * W ^ (α - 1) * (a - v))) volume 0 (2 * a) :=
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        have hint2 : IntervalIntegrable
            (fun v ↦ exp (-v) * (a + W - v) ^ α) volume 0 (2 * a) :=
          (hcont.mono (uIcc_subset_uIcc_left (by
            rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, h2a_le⟩))).intervalIntegrable
        have hmono := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ 2 * a)
          hint1 hint2 fun v hv ↦ by
            have hy : 0 ≤ a + W - v := by linarith [hv.2]
            have htan := rpow_tangent_lower hy hWpos hα
            have heq : a + W - v - W = a - v := by ring
            rw [heq] at htan
            exact mul_le_mul_of_nonneg_left htan (Real.exp_pos _).le
        have hcalc : ∫ v in (0 : ℝ)..(2 * a),
            exp (-v) * (W ^ α + α * W ^ (α - 1) * (a - v)) =
            W ^ α * (1 - exp (-2 * a)) +
            α * W ^ (α - 1) * (a * (1 - exp (-2 * a)) - (1 - (1 + 2 * a) * exp (-2 * a))) := by
          have hrew : (fun v ↦ exp (-v) * (W ^ α + α * W ^ (α - 1) * (a - v))) =
              fun v ↦ W ^ α * exp (-v) + α * W ^ (α - 1) * (exp (-v) * (a - v)) := by
            ext v; ring
          have hintA : IntervalIntegrable (fun v ↦ W ^ α * exp (-v)) volume 0 (2 * a) :=
            (Continuous.continuousOn (by fun_prop)).intervalIntegrable
          have hintB : IntervalIntegrable
              (fun v ↦ α * W ^ (α - 1) * (exp (-v) * (a - v))) volume 0 (2 * a) :=
            (Continuous.continuousOn (by fun_prop)).intervalIntegrable
          rw [hrew, intervalIntegral.integral_add hintA hintB,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_exp_neg, integral_exp_neg_mul_linear,
            show -(2 * a) = -2 * a by ring]
        have hlin : 0 ≤ a * (1 - exp (-2 * a)) - (1 - (1 + 2 * a) * exp (-2 * a)) := by
          have h := linear_exp_term_nonneg ha (by linarith : (0 : ℝ) ≤ 2 * a) le_rfl
          rwa [show -(2 * a) = -2 * a by ring] at h
        have hpos_coeff : 0 ≤ α * W ^ (α - 1) := by positivity
        nlinarith [hmono, hcalc, mul_nonneg hpos_coeff hlin]
      linarith
    · push Not at hWa
      have hint1 : IntervalIntegrable
          (fun v ↦ exp (-v) * (W ^ α + α * W ^ (α - 1) * (a - v))) volume 0 (a + W) :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      have hint2 : IntervalIntegrable
          (fun v ↦ exp (-v) * (a + W - v) ^ α) volume 0 (a + W) := hcont.intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ a + W)
        hint1 hint2 fun v hv ↦ by
          have hy : 0 ≤ a + W - v := sub_nonneg.mpr hv.2
          have htan := rpow_tangent_lower hy hWpos hα
          have heq : a + W - v - W = a - v := by ring
          rw [heq] at htan
          exact mul_le_mul_of_nonneg_left htan (Real.exp_pos _).le
      have hcalc : ∫ v in (0 : ℝ)..(a + W),
          exp (-v) * (W ^ α + α * W ^ (α - 1) * (a - v)) =
          W ^ α * (1 - exp (-(a + W))) +
          α * W ^ (α - 1) *
            (a * (1 - exp (-(a + W))) - (1 - (1 + (a + W)) * exp (-(a + W)))) := by
        have hrew : (fun v ↦ exp (-v) * (W ^ α + α * W ^ (α - 1) * (a - v))) =
            fun v ↦ W ^ α * exp (-v) + α * W ^ (α - 1) * (exp (-v) * (a - v)) := by
          ext v; ring
        have hintA : IntervalIntegrable (fun v ↦ W ^ α * exp (-v)) volume 0 (a + W) :=
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        have hintB : IntervalIntegrable
            (fun v ↦ α * W ^ (α - 1) * (exp (-v) * (a - v))) volume 0 (a + W) :=
          (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        rw [hrew, intervalIntegral.integral_add hintA hintB,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_exp_neg, integral_exp_neg_mul_linear]
      have hlin : 0 ≤ a * (1 - exp (-(a + W))) - (1 - (1 + (a + W)) * exp (-(a + W))) :=
        linear_exp_term_nonneg ha (by linarith) (by linarith)
      have hWpow : W ^ α = W ^ (α - 1) * W := by
        rw [← Real.rpow_add_one hWpos.ne', sub_add_cancel]
      have hW1pos : 0 < W ^ (α - 1) := Real.rpow_pos_of_pos hWpos _
      have hstep : W ^ (α - 1) * (a + W - 1 + exp (-(a + W))) ≤
          W ^ α * (1 - exp (-(a + W))) +
          α * W ^ (α - 1) *
            (a * (1 - exp (-(a + W))) - (1 - (1 + (a + W)) * exp (-(a + W)))) := by
        have hge1 : 1 * (W ^ (α - 1) *
            (a * (1 - exp (-(a + W))) - (1 - (1 + (a + W)) * exp (-(a + W))))) ≤
            α * (W ^ (α - 1) *
            (a * (1 - exp (-(a + W))) - (1 - (1 + (a + W)) * exp (-(a + W))))) :=
          mul_le_mul_of_nonneg_right hα (mul_nonneg hW1pos.le hlin)
        rw [one_mul] at hge1
        rw [hWpow]
        have halg : W ^ (α - 1) * (a + W - 1 + exp (-(a + W))) =
            W ^ (α - 1) * W * (1 - exp (-(a + W))) +
            W ^ (α - 1) *
              (a * (1 - exp (-(a + W))) - (1 - (1 + (a + W)) * exp (-(a + W)))) := by
          ring
        rw [halg]
        linarith
      have hcase2 := case2_exp_ineq ha hW hWa.le
      have hfin : (1 - exp (-2 * a)) * W ^ α ≤ W ^ (α - 1) * (a + W - 1 + exp (-(a + W))) := by
        rw [hWpow]
        have : (1 - exp (-2 * a)) * (W ^ (α - 1) * W) =
            W ^ (α - 1) * ((1 - exp (-2 * a)) * W) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hcase2 hW1pos.le
      linarith

/-- Change-of-variables identity: for `0 < R₀ ≤ t` and `0 < α`,
`∫ s in R₀..t, (log (s / R₀)) ^ α =
  t * ∫ v in 0..(log (t / R₀)), exp (-v) * (log (t / R₀) - v) ^ α`. -/
lemma integral_log_div_rpow_eq {R₀ t α : ℝ} (hR₀ : 0 < R₀) (ht : R₀ ≤ t) (hα : 0 < α) :
    ∫ s in R₀..t, (log (s / R₀)) ^ α =
      t * ∫ v in (0 : ℝ)..(log (t / R₀)), exp (-v) * (log (t / R₀) - v) ^ α := by
  have htpos : 0 < t := lt_of_lt_of_le hR₀ ht
  set U : ℝ := log (t / R₀)
  have hU : 0 ≤ U := Real.log_nonneg ((one_le_div hR₀).mpr ht)
  let φ : ℝ → ℝ := fun v ↦ t * exp (-v)
  let φ' : ℝ → ℝ := fun v ↦ -(t * exp (-v))
  have hφ_deriv : ∀ v ∈ uIcc (0 : ℝ) U, HasDerivAt φ (φ' v) v := fun v _ ↦ by
    have h1 : HasDerivAt (fun x ↦ exp (-x)) (-exp (-v)) v := by
      simpa using (hasDerivAt_neg v).exp
    convert h1.const_mul t using 1
    dsimp [φ']
    ring
  have hφ'_cont : ContinuousOn φ' (uIcc 0 U) := by fun_prop
  have hφ_maps : MapsTo φ (uIcc 0 U) (Icc R₀ t) := by
    intro v hv
    rw [uIcc_of_le hU] at hv
    constructor
    · have h1 : exp (-U) ≤ exp (-v) := Real.exp_le_exp.mpr (neg_le_neg hv.2)
      have h2 : t * exp (-U) = R₀ := by
        rw [Real.exp_neg, Real.exp_log (div_pos htpos hR₀), inv_div]
        field_simp
      dsimp [φ]
      nlinarith [mul_le_mul_of_nonneg_left h1 htpos.le]
    · have h1 : exp (-v) ≤ exp 0 := Real.exp_le_exp.mpr (by linarith [hv.1])
      rw [Real.exp_zero] at h1
      dsimp [φ]
      nlinarith
  have hg_cont : ContinuousOn (fun s ↦ (log (s / R₀)) ^ α) (Icc R₀ t) := by
    apply ContinuousOn.rpow_const
    · intro s hs
      have hs0 : s ≠ 0 := (lt_of_lt_of_le hR₀ hs.1).ne'
      exact ((continuousAt_id.div_const R₀).log (div_ne_zero hs0 hR₀.ne')).continuousWithinAt
    · intro _ _; exact Or.inr hα.le
  have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont
    (hg_cont.mono (by
      intro s hs
      rcases hs with ⟨v, hv, rfl⟩
      exact hφ_maps hv))
  have hφ0 : φ 0 = t := by simp [φ]
  have hφU : φ U = R₀ := by
    dsimp [φ]
    rw [Real.exp_neg, Real.exp_log (div_pos htpos hR₀), inv_div]
    field_simp
  rw [hφ0, hφU] at hsub
  have hsymm : ∫ s in t..R₀, (log (s / R₀)) ^ α = -(∫ s in R₀..t, (log (s / R₀)) ^ α) :=
    intervalIntegral.integral_symm R₀ t
  have hintegrand : ∀ v ∈ uIcc (0 : ℝ) U,
      ((fun s ↦ (log (s / R₀)) ^ α) ∘ φ) v * φ' v = -(t * (exp (-v) * (U - v) ^ α)) := by
    intro v _
    have hlog : log (φ v / R₀) = U - v := by
      dsimp [φ, U]
      rw [show t * exp (-v) / R₀ = (t / R₀) * exp (-v) by ring,
        Real.log_mul (div_pos htpos hR₀).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    simp only [Function.comp_apply, hlog]
    dsimp [φ']
    ring
  have heq : ∫ v in (0 : ℝ)..U, ((fun s ↦ (log (s / R₀)) ^ α) ∘ φ) v * φ' v =
      -(t * ∫ v in (0 : ℝ)..U, exp (-v) * (U - v) ^ α) := by
    rw [intervalIntegral.integral_congr hintegrand, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul]
  linarith

/-- Exact evaluation of the inner logarithmic power integral: for `0 < R₀ ≤ s` and `0 ≤ α`,
`∫ r in R₀..s, r⁻¹ * (log (r / R₀)) ^ α = (log (s / R₀)) ^ (α + 1) / (α + 1)`. -/
lemma integral_inv_mul_log_div_rpow {R₀ s α : ℝ} (hR₀ : 0 < R₀) (hs : R₀ ≤ s) (hα : 0 ≤ α) :
    ∫ r in R₀..s, r⁻¹ * (log (r / R₀)) ^ α = (log (s / R₀)) ^ (α + 1) / (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  by_cases hEq : R₀ = s
  · subst hEq
    simp [Real.zero_rpow hα1.ne']
  · have hlt : R₀ < s := lt_of_le_of_ne hs hEq
    let F : ℝ → ℝ := fun r ↦ (log (r / R₀)) ^ (α + 1) / (α + 1)
    have hF_deriv : ∀ r ∈ Ioo R₀ s,
        HasDerivAt F (r⁻¹ * (log (r / R₀)) ^ α) r := by
      intro r hr
      have hrpos : 0 < r := hR₀.trans hr.1
      have hlogpos : 0 < log (r / R₀) := Real.log_pos ((one_lt_div hR₀).mpr hr.1)
      have h1 : HasDerivAt (fun x ↦ log (x / R₀)) r⁻¹ r := by
        have hdiv : HasDerivAt (fun x ↦ x / R₀) (1 / R₀) r := (hasDerivAt_id r).div_const R₀
        have := hdiv.log (div_pos hrpos hR₀).ne'
        convert this using 1
        field_simp
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (α + 1))
          ((α + 1) * (log (r / R₀)) ^ ((α + 1) - 1)) (log (r / R₀)) :=
        Real.hasDerivAt_rpow_const (Or.inl hlogpos.ne')
      have h2 : HasDerivAt (fun x ↦ (log (x / R₀)) ^ (α + 1))
          ((α + 1) * (log (r / R₀)) ^ ((α + 1) - 1) * r⁻¹) r := by
        simpa [Function.comp_def] using hpow.comp r h1
      have h3 := h2.div_const (α + 1)
      convert h3 using 1
      rw [add_sub_cancel_right]
      field_simp [hα1.ne']
    have hF_cont : ContinuousOn F (Icc R₀ s) := by
      apply ContinuousOn.div_const
      apply ContinuousOn.rpow_const
      · intro r hr
        have hrpos : 0 < r := lt_of_lt_of_le hR₀ hr.1
        exact ((continuousAt_id.div_const R₀).log (div_pos hrpos hR₀).ne').continuousWithinAt
      · intro _ _; exact Or.inr hα1.le
    have hint : IntervalIntegrable (fun r ↦ r⁻¹ * (log (r / R₀)) ^ α) volume R₀ s := by
      by_cases hα0 : α = 0
      · subst hα0
        simp only [Real.rpow_zero, mul_one]
        have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (uIcc R₀ s) := by
          intro r hr
          rw [uIcc_of_le hs] at hr
          exact (continuousAt_inv₀ (lt_of_lt_of_le hR₀ hr.1).ne').continuousWithinAt
        exact hcont.intervalIntegrable
      · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        have hcont : ContinuousOn (fun r ↦ r⁻¹ * (log (r / R₀)) ^ α) (uIcc R₀ s) := by
          rw [uIcc_of_le hs]
          apply ContinuousOn.mul
          · intro r hr
            exact (continuousAt_inv₀ (lt_of_lt_of_le hR₀ hr.1).ne').continuousWithinAt
          · apply ContinuousOn.rpow_const
            · intro r hr
              have hrpos : 0 < r := lt_of_lt_of_le hR₀ hr.1
              exact ((continuousAt_id.div_const R₀).log
                (div_pos hrpos hR₀).ne').continuousWithinAt
            · intro _ _; exact Or.inr hαpos.le
        exact hcont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF_cont hF_deriv hint
    have hFR₀ : F R₀ = 0 := by
      dsimp [F]
      rw [div_self hR₀.ne', Real.log_one, Real.zero_rpow hα1.ne', zero_div]
    rw [hftc, hFR₀, sub_zero]

end

section SlicingStepAux

private lemma slicing_step_inner_lower {H : ℝ → ℝ} {R T a y z p A₀ b₀ c₀ R₀ s t : ℝ}
    (hR : 1 < R) (hRR₀ : R ≤ R₀) (hp : 1 < p) (hypa : y + p * a = -1) (hz : 0 ≤ z)
    (hA₀ : 0 < A₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀)
    (hs : s ∈ Icc R₀ t) (htT : t < T)
    (hInt_s : IntervalIntegrable
      (fun r ↦ r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R s)
    (hstep : ∀ r ∈ Ico R₀ T,
      A₀ * r ^ a * (log r) ^ (-b₀) * (log (r / R₀)) ^ c₀ ≤ H r) :
    A₀ ^ p * (log t) ^ (-p * b₀) *
        ((log (s / R₀)) ^ (p * c₀ + z + 1) / (p * c₀ + z + 1)) ≤
      ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hR₀gt1 : 1 < R₀ := lt_of_lt_of_le hR hRR₀
  have hR₀pos : 0 < R₀ := zero_lt_one.trans hR₀gt1
  have hpc₀z : 0 ≤ p * c₀ + z := by nlinarith
  have hRs : R ≤ s := hRR₀.trans hs.1
  have h1 : IntervalIntegrable
      (fun r ↦ r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R R₀ :=
    hInt_s.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hRs]; exact ⟨hRR₀, hs.1⟩))
  have h2 : IntervalIntegrable
      (fun r ↦ r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R₀ s :=
    hInt_s.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hRs]; exact ⟨hRR₀, hs.1⟩))
  have hhead : 0 ≤ ∫ r in R..R₀, r ^ y * (log (r / R)) ^ z * |H r| ^ p :=
    intervalIntegral.integral_nonneg hRR₀ fun r hr ↦ by
      have hrpos : 0 < r := lt_of_lt_of_le hRpos hr.1
      have hlogr : 0 ≤ log (r / R) := Real.log_nonneg ((one_le_div hRpos).mpr hr.1)
      positivity
  have hsplit : ∫ r in R₀..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p ≤
      ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    linarith
  have hlow_int : IntervalIntegrable
      (fun r ↦ A₀ ^ p * (log t) ^ (-p * b₀) * (r⁻¹ * (log (r / R₀)) ^ (p * c₀ + z)))
      volume R₀ s := by
    apply IntervalIntegrable.const_mul
    by_cases h0 : p * c₀ + z = 0
    · simp only [h0, Real.rpow_zero, mul_one]
      have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (uIcc R₀ s) := by
        intro r hr
        rw [uIcc_of_le hs.1] at hr
        exact (continuousAt_inv₀ (lt_of_lt_of_le hR₀pos hr.1).ne').continuousWithinAt
      exact hcont.intervalIntegrable
    · have hpos : 0 < p * c₀ + z := lt_of_le_of_ne hpc₀z (Ne.symm h0)
      have hcont : ContinuousOn (fun r ↦ r⁻¹ * (log (r / R₀)) ^ (p * c₀ + z)) (uIcc R₀ s) := by
        rw [uIcc_of_le hs.1]
        apply ContinuousOn.mul
        · intro r hr
          exact (continuousAt_inv₀ (lt_of_lt_of_le hR₀pos hr.1).ne').continuousWithinAt
        · apply ContinuousOn.rpow_const
          · intro r hr
            have hrpos : 0 < r := lt_of_lt_of_le hR₀pos hr.1
            exact ((continuousAt_id.div_const R₀).log
              (div_pos hrpos hR₀pos).ne').continuousWithinAt
          · intro _ _; exact Or.inr hpos.le
      exact hcont.intervalIntegrable
  have hpt : ∀ r ∈ Icc R₀ s,
      A₀ ^ p * (log t) ^ (-p * b₀) * (r⁻¹ * (log (r / R₀)) ^ (p * c₀ + z)) ≤
        r ^ y * (log (r / R)) ^ z * |H r| ^ p := by
    intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le hR₀pos hr.1
    have hrgt1 : 1 < r := lt_of_lt_of_le hR₀gt1 hr.1
    have hlogr_pos : 0 < log r := Real.log_pos hrgt1
    have hrt : r ≤ t := hr.2.trans hs.2
    have hlogr_le_t : log r ≤ log t := Real.log_le_log hrpos hrt
    have hlogt_pos : 0 < log t := hlogr_pos.trans_le hlogr_le_t
    have hlogr0_nonneg : 0 ≤ log (r / R₀) := Real.log_nonneg ((one_le_div hR₀pos).mpr hr.1)
    have hlogr_ge_r0 : log (r / R₀) ≤ log (r / R) :=
      Real.log_le_log (div_pos hrpos hR₀pos) (div_le_div_of_nonneg_left hrpos.le hRpos hRR₀)
    have hHr_ge : A₀ * r ^ a * (log r) ^ (-b₀) * (log (r / R₀)) ^ c₀ ≤ H r :=
      hstep r ⟨hr.1, lt_of_le_of_lt hrt htT⟩
    have hHr_nonneg : 0 ≤ A₀ * r ^ a * (log r) ^ (-b₀) * (log (r / R₀)) ^ c₀ := by positivity
    have habs : A₀ * r ^ a * (log r) ^ (-b₀) * (log (r / R₀)) ^ c₀ ≤ |H r| :=
      hHr_ge.trans (le_abs_self _)
    have hpow_H : (A₀ * r ^ a * (log r) ^ (-b₀) * (log (r / R₀)) ^ c₀) ^ p ≤ |H r| ^ p :=
      Real.rpow_le_rpow hHr_nonneg habs hp0.le
    have hpow_expand : (A₀ * r ^ a * (log r) ^ (-b₀) * (log (r / R₀)) ^ c₀) ^ p =
        A₀ ^ p * r ^ (p * a) * (log r) ^ (-p * b₀) * (log (r / R₀)) ^ (p * c₀) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hrpos.le, ← Real.rpow_mul hlogr_pos.le,
        ← Real.rpow_mul hlogr0_nonneg,
        show a * p = p * a by ring,
        show -b₀ * p = -p * b₀ by ring,
        show c₀ * p = p * c₀ by ring]
    have hlog_dec : (log t) ^ (-p * b₀) ≤ (log r) ^ (-p * b₀) := by
      have hneg : -p * b₀ ≤ 0 := by nlinarith
      exact Real.rpow_le_rpow_of_nonpos hlogr_pos hlogr_le_t hneg
    have hz_mono : (log (r / R₀)) ^ z ≤ (log (r / R)) ^ z :=
      Real.rpow_le_rpow hlogr0_nonneg hlogr_ge_r0 hz
    have hry : r ^ y * r ^ (p * a) = r⁻¹ := by
      rw [← Real.rpow_add hrpos, hypa, Real.rpow_neg_one]
    have hlog_mul : (log (r / R₀)) ^ z * (log (r / R₀)) ^ (p * c₀) =
        (log (r / R₀)) ^ (p * c₀ + z) := by
      by_cases h0 : log (r / R₀) = 0
      · rw [h0]
        by_cases hz0 : z = 0 <;> by_cases hc0 : c₀ = 0
        · simp [hz0, hc0]
        · have hpc0 : p * c₀ ≠ 0 := mul_ne_zero hp0.ne' hc0
          simp [hz0, Real.zero_rpow hpc0]
        · simp [hc0, Real.zero_rpow hz0]
        · have hpc0 : p * c₀ ≠ 0 := mul_ne_zero hp0.ne' hc0
          have hsum : p * c₀ + z ≠ 0 := by
            have : 0 < p * c₀ := mul_pos hp0 (lt_of_le_of_ne hc₀ (Ne.symm hc0))
            linarith
          simp [Real.zero_rpow hz0, Real.zero_rpow hpc0, Real.zero_rpow hsum]
      · have hpos : 0 < log (r / R₀) := lt_of_le_of_ne hlogr0_nonneg (Ne.symm h0)
        rw [← Real.rpow_add hpos, add_comm]
    calc
      A₀ ^ p * (log t) ^ (-p * b₀) * (r⁻¹ * (log (r / R₀)) ^ (p * c₀ + z))
          = A₀ ^ p * r⁻¹ * (log t) ^ (-p * b₀) *
              ((log (r / R₀)) ^ z * (log (r / R₀)) ^ (p * c₀)) := by
            rw [hlog_mul]; ring
      _ = (r ^ y * (log (r / R₀)) ^ z) *
            (A₀ ^ p * r ^ (p * a) * (log t) ^ (-p * b₀) * (log (r / R₀)) ^ (p * c₀)) := by
            rw [← hry]; ring
      _ ≤ (r ^ y * (log (r / R)) ^ z) *
            (A₀ ^ p * r ^ (p * a) * (log r) ^ (-p * b₀) * (log (r / R₀)) ^ (p * c₀)) := by
            have hA0r : 0 ≤ A₀ ^ p * r ^ (p * a) :=
              mul_nonneg (Real.rpow_nonneg hA₀.le _) (Real.rpow_nonneg hrpos.le _)
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hz_mono (Real.rpow_nonneg hrpos.le _)
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_dec hA0r)
                (Real.rpow_nonneg hlogr0_nonneg _)
            · exact mul_nonneg (mul_nonneg hA0r (Real.rpow_nonneg hlogt_pos.le _))
                (Real.rpow_nonneg hlogr0_nonneg _)
            · exact mul_nonneg (Real.rpow_nonneg hrpos.le _)
                (Real.rpow_nonneg (hlogr0_nonneg.trans hlogr_ge_r0) _)
      _ = r ^ y * (log (r / R)) ^ z *
            (A₀ * r ^ a * (log r) ^ (-b₀) * (log (r / R₀)) ^ c₀) ^ p := by
            rw [hpow_expand]
      _ ≤ r ^ y * (log (r / R)) ^ z * |H r| ^ p := by
            exact mul_le_mul_of_nonneg_left hpow_H
              (mul_nonneg (Real.rpow_nonneg hrpos.le _)
                (Real.rpow_nonneg (hlogr0_nonneg.trans hlogr_ge_r0) _))
  have hmono := intervalIntegral.integral_mono_on hs.1 hlow_int h2 hpt
  rw [intervalIntegral.integral_const_mul,
    integral_inv_mul_log_div_rpow hR₀pos hs.1 hpc₀z] at hmono
  exact hmono.trans hsplit

end SlicingStepAux

public section

/-- One step of the slicing iteration: if `H` satisfies the second inequality of `SatisfiesNII`
and obeys the lower bound `H(t) ≥ A₀ * t^a * (log t)^{-b₀} * (log (t / R₀))^{c₀}` on `[R₀, T)`
with `R ≤ R₀`, `0 < A₀`, `0 ≤ b₀`, `0 ≤ c₀`, `0 ≤ z`, then on `[R₁, T)` with
`R₁ = (1 + 2^{-(j+1)}) * R₀`, `H` obeys the upgraded bound with
`b₁ = p * b₀ - x`, `c₁ = p * c₀ + z + 1`, and `A₁ = 2^{-(j+1)} * A₀^p * B / c₁`. -/
theorem slicing_step {H : ℝ → ℝ} {B R T a x y z p : ℝ}
    {A₀ b₀ c₀ R₀ : ℝ} {j : ℕ}
    (hB : 0 < B) (hR : 1 < R) (hRR₀ : R ≤ R₀)
    (hp : 1 < p) (ha : a ≤ 1) (hypa : y + p * a = -1) (hz : 0 ≤ z)
    (hA₀ : 0 < A₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀)
    (hInt : ∀ t ∈ Ico R T,
      (∀ s ∈ Icc R t, IntervalIntegrable
        (fun r ↦ r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R s) ∧
      IntervalIntegrable
        (fun s ↦ ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R t ∧
      B * (log t) ^ x *
        (∫ s in R..t, ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) ≤ H t)
    (hstep : ∀ t ∈ Ico R₀ T,
      A₀ * t ^ a * (log t) ^ (-b₀) * (log (t / R₀)) ^ c₀ ≤ H t) :
    let δ : ℝ := (2 : ℝ) ^ (-(j + 1 : ℤ))
    let R₁ : ℝ := (1 + δ) * R₀
    let b₁ : ℝ := p * b₀ - x
    let c₁ : ℝ := p * c₀ + z + 1
    let A₁ : ℝ := δ * A₀ ^ p * B / c₁
    ∀ t ∈ Ico R₁ T,
      A₁ * t ^ a * (log t) ^ (-b₁) * (log (t / R₁)) ^ c₁ ≤ H t := by
  intro δ R₁ b₁ c₁ A₁ t ht
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hR₀gt1 : 1 < R₀ := lt_of_lt_of_le hR hRR₀
  have hR₀pos : 0 < R₀ := zero_lt_one.trans hR₀gt1
  have hδpos : 0 < δ := zpow_pos (by norm_num) _
  have hR₀R₁ : R₀ < R₁ := by dsimp [R₁]; nlinarith
  have hR₀t : R₀ ≤ t := hR₀R₁.le.trans ht.1
  have hRt : R ≤ t := hRR₀.trans hR₀t
  have htgt1 : 1 < t := lt_of_lt_of_le hR hRt
  have htpos : 0 < t := zero_lt_one.trans htgt1
  have hlogt : 0 < log t := Real.log_pos htgt1
  have hc₁_ge1 : 1 ≤ c₁ := by dsimp [c₁]; nlinarith
  have hc₁_pos : 0 < c₁ := by linarith
  rcases hInt t ⟨hRt, ht.2⟩ with ⟨hInnerInt, hOuterInt, hH_ge⟩
  have hInner_nonneg : ∀ s ∈ Icc R t,
      0 ≤ ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p := fun s hs ↦
    intervalIntegral.integral_nonneg hs.1 fun r hr ↦ by
      have hrpos : 0 < r := lt_of_lt_of_le hRpos hr.1
      have hlogr : 0 ≤ log (r / R) := Real.log_nonneg ((one_le_div hRpos).mpr hr.1)
      positivity
  have hOuter_split :
      ∫ s in R₀..t, (∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) ≤
      ∫ s in R..t, (∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) := by
    have h1 : IntervalIntegrable
        (fun s ↦ ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R R₀ :=
      hOuterInt.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hRt]; exact ⟨hRR₀, hR₀t⟩))
    have h2 : IntervalIntegrable
        (fun s ↦ ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R₀ t :=
      hOuterInt.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hRt]; exact ⟨hRR₀, hR₀t⟩))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hhead : 0 ≤ ∫ s in R..R₀,
        (∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) :=
      intervalIntegral.integral_nonneg hRR₀ fun s hs ↦ hInner_nonneg s ⟨hs.1, hs.2.trans hR₀t⟩
    linarith
  have hInner_lower : ∀ s ∈ Icc R₀ t,
      A₀ ^ p * (log t) ^ (-p * b₀) * ((log (s / R₀)) ^ c₁ / c₁) ≤
        ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p := fun s hs ↦
    slicing_step_inner_lower hR hRR₀ hp hypa hz hA₀ hb₀ hc₀ hs ht.2
      (hInnerInt s ⟨hRR₀.trans hs.1, hs.2⟩) hstep
  have hOuter_low_int : IntervalIntegrable
      (fun s ↦ A₀ ^ p * (log t) ^ (-p * b₀) * ((log (s / R₀)) ^ c₁ / c₁)) volume R₀ t := by
    apply IntervalIntegrable.const_mul
    apply IntervalIntegrable.div_const
    have hcont : ContinuousOn (fun s ↦ (log (s / R₀)) ^ c₁) (uIcc R₀ t) := by
      rw [uIcc_of_le hR₀t]
      apply ContinuousOn.rpow_const
      · intro s hs
        have hspos : 0 < s := lt_of_lt_of_le hR₀pos hs.1
        exact ((continuousAt_id.div_const R₀).log (div_pos hspos hR₀pos).ne').continuousWithinAt
      · intro _ _; exact Or.inr hc₁_pos.le
    exact hcont.intervalIntegrable
  have hOuter_int_R0t : IntervalIntegrable
      (fun s ↦ ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) volume R₀ t :=
    hOuterInt.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hRt]; exact ⟨hRR₀, hR₀t⟩))
  have hOuter_mono :=
    intervalIntegral.integral_mono_on hR₀t hOuter_low_int hOuter_int_R0t hInner_lower
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    integral_log_div_rpow_eq hR₀pos hR₀t hc₁_pos] at hOuter_mono
  set a_j : ℝ := log (1 + δ)
  set W : ℝ := log (t / R₁)
  have ha_j_pos : 0 < a_j := Real.log_pos (by linarith)
  have hW_nonneg : 0 ≤ W := Real.log_nonneg ((one_le_div (by positivity)).mpr ht.1)
  have haW : log (t / R₀) = a_j + W := by
    dsimp [a_j, W, R₁]
    have h1 : t / R₀ = (1 + δ) * (t / ((1 + δ) * R₀)) := by
      field_simp [(by positivity : (1 + δ) ≠ 0), hR₀pos.ne']
    rw [h1, Real.log_mul (by positivity) (div_pos htpos (by positivity)).ne']
  have hExp_low : δ * W ^ c₁ ≤
      ∫ v in (0 : ℝ)..(log (t / R₀)), exp (-v) * (log (t / R₀) - v) ^ c₁ := by
    rw [haW]
    have h1 := exp_weighted_rpow_integral_lower ha_j_pos hW_nonneg hc₁_ge1
    have h2 : δ ≤ 1 - exp (-2 * a_j) := one_sub_exp_neg_two_log_ge j
    exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hW_nonneg _)).trans h1
  have hta : t ^ a ≤ t := by
    calc t ^ a ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le htgt1.le ha
      _ = t := Real.rpow_one t
  have hlog_comb : (log t) ^ x * (log t) ^ (-p * b₀) = (log t) ^ (-b₁) := by
    rw [← Real.rpow_add hlogt]
    congr 1
    dsimp [b₁]
    ring
  calc
    A₁ * t ^ a * (log t) ^ (-b₁) * (log (t / R₁)) ^ c₁
        = B * (log t) ^ x *
            (A₀ ^ p * (log t) ^ (-p * b₀) * ((t ^ a * (δ * W ^ c₁)) / c₁)) := by
          rw [← hlog_comb]; dsimp [A₁, W]; ring
    _ ≤ B * (log t) ^ x *
            (A₀ ^ p * (log t) ^ (-p * b₀) *
              ((t * ∫ v in (0 : ℝ)..(log (t / R₀)),
                exp (-v) * (log (t / R₀) - v) ^ c₁) / c₁)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ hc₁_pos.le
          exact mul_le_mul hta hExp_low (by positivity) htpos.le
    _ ≤ B * (log t) ^ x *
            (∫ s in R₀..t, ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) :=
          mul_le_mul_of_nonneg_left hOuter_mono (by positivity)
    _ ≤ B * (log t) ^ x *
            (∫ s in R..t, ∫ r in R..s, r ^ y * (log (r / R)) ^ z * |H r| ^ p) :=
          mul_le_mul_of_nonneg_left hOuter_split (by positivity)
    _ ≤ H t := hH_ge

end

section Iteration

private noncomputable def iterB (b x p : ℝ) : ℕ → ℝ
  | 0 => b
  | j + 1 => p * iterB b x p j - x

private noncomputable def iterC (c z p : ℝ) : ℕ → ℝ
  | 0 => c
  | j + 1 => p * iterC c z p j + z + 1

private noncomputable def iterR (R : ℝ) : ℕ → ℝ
  | 0 => R
  | j + 1 => (1 + (2 : ℝ) ^ (-(j + 1 : ℤ))) * iterR R j

private noncomputable def iterA (A B c z p : ℝ) : ℕ → ℝ
  | 0 => A
  | j + 1 => (2 : ℝ) ^ (-(j + 1 : ℤ)) * (iterA A B c z p j) ^ p * B / iterC c z p (j + 1)

private lemma iterB_eq {b x p : ℝ} (hp : 1 < p) (j : ℕ) :
    iterB b x p j = p ^ j * (b - x / (p - 1)) + x / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  induction j with
  | zero => simp [iterB]
  | succ j ih =>
    simp only [iterB, ih, pow_succ']
    field_simp [hp1]
    ring

private lemma iterC_eq {c z p : ℝ} (hp : 1 < p) (j : ℕ) :
    iterC c z p j = p ^ j * (c + (z + 1) / (p - 1)) - (z + 1) / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  induction j with
  | zero => simp [iterC]
  | succ j ih =>
    simp only [iterC, ih, pow_succ']
    field_simp [hp1]
    ring

private lemma iterR_eq (R : ℝ) (j : ℕ) :
    iterR R j = R * ∏ k ∈ Finset.range j, (1 + (2 : ℝ) ^ (-(k + 1 : ℤ))) := by
  induction j with
  | zero => simp [iterR]
  | succ j ih =>
    rw [iterR, ih, Finset.prod_range_succ]
    ring

private lemma iterR_ge (R : ℝ) (hR : 0 < R) (j : ℕ) : R ≤ iterR R j := by
  induction j with
  | zero => simp [iterR]
  | succ j ih =>
    simp only [iterR]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j + 1 : ℤ)) := zpow_pos (by norm_num) _
    nlinarith

private lemma iterR_le_slicingRadius (R : ℝ) (hR : 0 < R) (j : ℕ) :
    iterR R j ≤ slicingRadius R := by
  rw [iterR_eq, slicingRadius_def]
  exact mul_le_mul_of_nonneg_left (prod_range_le_slicingProd j) hR.le

private lemma iterB_nonneg {b x p : ℝ} (hp : 1 < p) (hb : max 0 (x / (p - 1)) ≤ b) (j : ℕ) :
    0 ≤ iterB b x p j := by
  have hb0 : 0 ≤ b := le_trans (le_max_left _ _) hb
  have hbx : x / (p - 1) ≤ b := le_trans (le_max_right _ _) hb
  rw [iterB_eq hp]
  have hpj : 1 ≤ p ^ j := one_le_pow₀ hp.le
  nlinarith

private lemma iterC_nonneg {c z p : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (hz : 0 ≤ z) (j : ℕ) :
    0 ≤ iterC c z p j := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    simp only [iterC]
    nlinarith

private lemma iterC_succ_pos {c z p : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (hz : 0 ≤ z) (j : ℕ) :
    0 < iterC c z p (j + 1) := by
  simp only [iterC]
  have ih := iterC_nonneg hp hc hz j
  nlinarith

private lemma iterC_succ_le {B c z p : ℝ} (hB : 0 < B) (hp : 1 < p) (hz : 0 ≤ z) (j : ℕ) :
    iterC c z p (j + 1) ≤ p ^ (j + 1) * (B * slicingConstC B c z p) := by
  rw [iterC_eq hp, slicingConstC_def]
  have hBC : B * (B⁻¹ * max (c + (z + 1) / (p - 1)) (c + (z + 1) / p)) =
      max (c + (z + 1) / (p - 1)) (c + (z + 1) / p) := by
    field_simp [hB.ne']
  rw [hBC]
  have h1 : 0 ≤ (z + 1) / (p - 1) := div_nonneg (by linarith) (by linarith)
  have h2 : c + (z + 1) / (p - 1) ≤ max (c + (z + 1) / (p - 1)) (c + (z + 1) / p) :=
    le_max_left _ _
  have hpj : 0 ≤ p ^ (j + 1) := pow_nonneg (zero_lt_one.trans hp).le _
  nlinarith

private lemma iterA_pos {A B c z p : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 1 < p)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (j : ℕ) :
    0 < iterA A B c z p j := by
  induction j with
  | zero => exact hA
  | succ j ih =>
    simp only [iterA]
    have hc1 := iterC_succ_pos hp hc hz j
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(j + 1 : ℤ)) := zpow_pos (by norm_num) _
    exact div_pos (mul_pos (mul_pos h2 (Real.rpow_pos_of_pos ih p)) hB) hc1

private lemma log_iterA_step {A B c z p : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 1 < p)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hzcp : -1 < z + c * p) (j : ℕ) :
    p * log (iterA A B c z p j) - ((j : ℝ) + 1) * log (2 * p) - log (slicingConstC B c z p) ≤
      log (iterA A B c z p (j + 1)) := by
  have hAj : 0 < iterA A B c z p j := iterA_pos hA hB hp hc hz j
  have hc1 : 0 < iterC c z p (j + 1) := iterC_succ_pos hp hc hz j
  have hCpos : 0 < slicingConstC B c z p := slicingConstC_pos hB hp hzcp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA_eq : iterA A B c z p (j + 1) =
      (2 : ℝ) ^ (-(j + 1 : ℤ)) * (iterA A B c z p j) ^ p * B / iterC c z p (j + 1) := rfl
  rw [hA_eq, Real.log_div (by positivity) hc1.ne',
    Real.log_mul (by positivity) hB.ne',
    Real.log_mul (zpow_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos hAj p).ne',
    Real.log_zpow, Real.log_rpow hAj]
  have hcast : ((-(j + 1 : ℤ) : ℤ) : ℝ) = -((j : ℝ) + 1) := by push_cast; ring
  rw [hcast]
  have hc_log : log (iterC c z p (j + 1)) ≤
      ((j : ℝ) + 1) * log p + log B + log (slicingConstC B c z p) := by
    have hle := iterC_succ_le (c := c) hB hp hz j
    have h1 := Real.log_le_log hc1 hle
    rw [Real.log_mul (pow_pos hp0 _).ne' (mul_pos hB hCpos).ne',
      Real.log_pow, Real.log_mul hB.ne' hCpos.ne'] at h1
    push_cast at h1
    linarith
  have hlog2p : log (2 * p) = log 2 + log p := Real.log_mul (by norm_num) hp0.ne'
  rw [hlog2p]
  linarith

private lemma log_iterA_lower {A B c z p : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 1 < p)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hzcp : -1 < z + c * p) (j : ℕ) :
    p ^ j * (log A - p / (p - 1) ^ 2 * log (2 * p) - 1 / (p - 1) * log (slicingConstC B c z p)) +
      (j : ℝ) * (log (2 * p) / (p - 1)) +
      (p / (p - 1) ^ 2 * log (2 * p) + 1 / (p - 1) * log (slicingConstC B c z p)) ≤
        log (iterA A B c z p j) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  set L : ℝ := log (2 * p)
  set K : ℝ := log (slicingConstC B c z p)
  set α : ℝ := L / (p - 1)
  set β : ℝ := p / (p - 1) ^ 2 * L + 1 / (p - 1) * K
  let d : ℕ → ℝ := fun k ↦ log (iterA A B c z p k) - (k : ℝ) * α - β
  have hd_step : ∀ k : ℕ, p * d k ≤ d (k + 1) := by
    intro k
    have hstep := log_iterA_step hA hB hp hc hz hzcp k
    dsimp [d, α, β, L, K] at hstep ⊢
    have halg : p * (log (iterA A B c z p k) - (k : ℝ) * (log (2 * p) / (p - 1)) -
        (p / (p - 1) ^ 2 * log (2 * p) + 1 / (p - 1) * log (slicingConstC B c z p))) =
        (p * log (iterA A B c z p k) - ((k : ℝ) + 1) * log (2 * p) - log (slicingConstC B c z p)) -
        ((k + 1 : ℕ) : ℝ) * (log (2 * p) / (p - 1)) -
        (p / (p - 1) ^ 2 * log (2 * p) + 1 / (p - 1) * log (slicingConstC B c z p)) := by
      push_cast
      field_simp [hp1.ne']
      ring
    rw [halg]
    linarith
  have hd_ge : ∀ k : ℕ, p ^ k * d 0 ≤ d k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc p ^ (k + 1) * d 0 = p * (p ^ k * d 0) := by rw [pow_succ']; ring
        _ ≤ p * d k := mul_le_mul_of_nonneg_left ih hp0.le
        _ ≤ d (k + 1) := hd_step k
  have hdj := hd_ge j
  dsimp [d, α, β, L, K] at hdj
  simp only [Nat.cast_zero, zero_mul, sub_zero, iterA] at hdj
  linarith

private lemma log_slicingConstD {B c z p : ℝ} (hB : 0 < B) (hp : 1 < p) (hzcp : -1 < z + c * p) :
    log (slicingConstD B c z p) =
      (c + (z + 1) / (p - 1)) * log 2 + p / (p - 1) ^ 2 * log (2 * p) +
        1 / (p - 1) * log (slicingConstC B c z p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hCpos : 0 < slicingConstC B c z p := slicingConstC_pos hB hp hzcp
  rw [slicingConstD_def,
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hCpos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos hp0 _).ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    Real.log_rpow hp0, Real.log_rpow hCpos,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp0.ne']
  field_simp [hp1.ne']
  ring

end Iteration

public section

/-- Main lifespan upper bound for the nonlinear integral inequality system: if `H : ℝ → ℝ`
satisfies `SatisfiesNII H A B R T a b c x y z p` with `0 < A`, `0 < B`, `1 < R < T`, under the
exponent conditions `ExponentCond a b c x y z p` together with `0 ≤ z` and
`0 < lifespanExponent b c x z p`, then `T ≤ lifespanBound A B R b c x z p`. -/
theorem slicing_lifespan_bound {H : ℝ → ℝ} {A B R T a b c x y z p : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 1 < R) (hRT : R < T)
    (hExp : ExponentCond a b c x y z p)
    (hz : 0 ≤ z)
    (hEff : 0 < lifespanExponent b c x z p)
    (hNII : SatisfiesNII H A B R T a b c x y z p) :
    T ≤ lifespanBound A B R b c x z p := by
  rcases hExp with ⟨hp, ha, hb, hypa, hzcp, _hzc⟩
  rcases hNII with ⟨hcont, hlower0, hInt⟩
  have hc : 0 ≤ c := nonneg_c_of_continuousOn hA hR hRT hcont hlower0
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hIter : ∀ j : ℕ, ∀ t ∈ Ico (iterR R j) T,
      iterA A B c z p j * t ^ a * (log t) ^ (-iterB b x p j) *
        (log (t / iterR R j)) ^ (iterC c z p j) ≤ H t := by
    intro j
    induction j with
    | zero =>
      intro t ht
      simpa [iterA, iterB, iterC, iterR] using hlower0 t ht
    | succ j ih =>
      exact slicing_step hB hR (iterR_ge R hRpos j) hp ha hypa hz
        (iterA_pos hA hB hp hc hz j) (iterB_nonneg hp hb j) (iterC_nonneg hp hc hz j)
        hInt ih
  by_contra hTgt
  push Not at hTgt
  let M_bound : ℝ := lifespanBound A B R b c x z p
  let t₀ : ℝ := (M_bound + T) / 2
  have hMlt_t₀ : M_bound < t₀ := by dsimp [t₀, M_bound]; linarith
  have ht₀_lt_T : t₀ < T := by dsimp [t₀, M_bound]; linarith
  have hRinf_gt1 : 1 < slicingRadius R := one_lt_slicingRadius hR
  have hRinf_pos : 0 < slicingRadius R := zero_lt_one.trans hRinf_gt1
  have hlogRinf_pos : 0 < log (slicingRadius R) := Real.log_pos hRinf_gt1
  have hDpos : 0 < slicingConstD B c z p := slicingConstD_pos hB hp hzcp
  have hM_pos : 0 < M_bound := by
    dsimp [M_bound]; rw [lifespanBound_def]; exact Real.exp_pos _
  have ht₀_pos : 0 < t₀ := hM_pos.trans hMlt_t₀
  have hlog_t₀_gt : max (2 * log (slicingRadius R))
      ((A⁻¹ * slicingConstD B c z p) ^ ((p - 1) / lifespanExponent b c x z p)) < log t₀ := by
    rw [← Real.exp_lt_exp, Real.exp_log ht₀_pos]
    simpa [M_bound, lifespanBound_def] using hMlt_t₀
  have hlog_t₀_gt_Rinf : 2 * log (slicingRadius R) < log t₀ :=
    lt_of_le_of_lt (le_max_left _ _) hlog_t₀_gt
  have hlog_t₀_gt_D :
      (A⁻¹ * slicingConstD B c z p) ^ ((p - 1) / lifespanExponent b c x z p) < log t₀ :=
    lt_of_le_of_lt (le_max_right _ _) hlog_t₀_gt
  have hlog_t₀_pos : 0 < log t₀ := by linarith
  have hRinf_lt_t₀ : slicingRadius R < t₀ :=
    (Real.log_lt_log_iff hRinf_pos ht₀_pos).mp (by linarith)
  have hhalf_log : ∀ j : ℕ, (1 / 2 : ℝ) * log t₀ ≤ log (t₀ / iterR R j) := fun j ↦ by
    have hRj_pos : 0 < iterR R j := lt_of_lt_of_le hRpos (iterR_ge R hRpos j)
    rw [Real.log_div ht₀_pos.ne' hRj_pos.ne']
    linarith [Real.log_le_log hRj_pos (iterR_le_slicingRadius R hRpos j)]
  set E : ℝ := lifespanExponent b c x z p
  have hE_eq : E = x + z + 1 + (c - b) * (p - 1) := rfl
  have hbase_gt1 : 0 < log A + (E / (p - 1)) * log (log t₀) - log (slicingConstD B c z p) := by
    have hAD_pos : 0 < A⁻¹ * slicingConstD B c z p := by positivity
    have h1 : ((A⁻¹ * slicingConstD B c z p) ^ ((p - 1) / E)) ^ (E / (p - 1)) <
        (log t₀) ^ (E / (p - 1)) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hAD_pos.le _) hlog_t₀_gt_D (div_pos hEff hp1)
    rw [← Real.rpow_mul hAD_pos.le,
      show (p - 1) / E * (E / (p - 1)) = 1 by field_simp [hEff.ne', hp1.ne'], Real.rpow_one] at h1
    have hlog1 := Real.log_lt_log hAD_pos h1
    rw [Real.log_mul (inv_pos.mpr hA).ne' hDpos.ne', Real.log_inv,
      Real.log_rpow hlog_t₀_pos] at hlog1
    linarith
  have hlogD := log_slicingConstD hB hp hzcp
  set γ : ℝ := log A + (E / (p - 1)) * log (log t₀) - log (slicingConstD B c z p)
  set K₀ : ℝ := p / (p - 1) ^ 2 * log (2 * p) + 1 / (p - 1) * log (slicingConstC B c z p) +
      a * log t₀ - (x + z + 1) / (p - 1) * log (log t₀) + (z + 1) / (p - 1) * log 2
  have hHt₀_ge_exp : ∀ j : ℕ, exp (p ^ j * γ + K₀) ≤ H t₀ := by
    intro j
    have ht₀_mem : t₀ ∈ Ico (iterR R j) T :=
      ⟨(iterR_le_slicingRadius R hRpos j).trans hRinf_lt_t₀.le, ht₀_lt_T⟩
    have hstep_j := hIter j t₀ ht₀_mem
    have hAj_pos : 0 < iterA A B c z p j := iterA_pos hA hB hp hc hz j
    have hc_j_nonneg : 0 ≤ iterC c z p j := iterC_nonneg hp hc hz j
    have hhalf_pos : 0 < (1 / 2 : ℝ) * log t₀ := by linarith
    have hpow_half : ((1 / 2 : ℝ) * log t₀) ^ (iterC c z p j) ≤
        (log (t₀ / iterR R j)) ^ (iterC c z p j) :=
      Real.rpow_le_rpow hhalf_pos.le (hhalf_log j) hc_j_nonneg
    have hprod_pos : 0 < iterA A B c z p j * t₀ ^ a * (log t₀) ^ (-iterB b x p j) *
        ((1 / 2 : ℝ) * log t₀) ^ (iterC c z p j) := by positivity
    have hprod_le : iterA A B c z p j * t₀ ^ a * (log t₀) ^ (-iterB b x p j) *
        ((1 / 2 : ℝ) * log t₀) ^ (iterC c z p j) ≤ H t₀ :=
      (mul_le_mul_of_nonneg_left hpow_half (by positivity)).trans hstep_j
    have hlog_prod : p ^ j * γ + K₀ ≤
        log (iterA A B c z p j * t₀ ^ a * (log t₀) ^ (-iterB b x p j) *
          ((1 / 2 : ℝ) * log t₀) ^ (iterC c z p j)) := by
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hhalf_pos _).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hlog_t₀_pos _).ne',
        Real.log_mul hAj_pos.ne' (Real.rpow_pos_of_pos ht₀_pos _).ne',
        Real.log_rpow ht₀_pos, Real.log_rpow hlog_t₀_pos, Real.log_rpow hhalf_pos,
        Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) hlog_t₀_pos.ne',
        one_div, Real.log_inv, iterB_eq hp j, iterC_eq hp j]
      have hAj_log := log_iterA_lower hA hB hp hc hz hzcp j
      have hlog2p_nonneg : 0 ≤ log (2 * p) := Real.log_nonneg (by linarith)
      have hj_term : 0 ≤ (j : ℝ) * (log (2 * p) / (p - 1)) := by positivity
      have halg : p ^ j * γ + K₀ =
          (p ^ j * (log A - p / (p - 1) ^ 2 * log (2 * p) -
            1 / (p - 1) * log (slicingConstC B c z p)) +
            (p / (p - 1) ^ 2 * log (2 * p) + 1 / (p - 1) * log (slicingConstC B c z p))) +
          a * log t₀ +
          -(p ^ j * (b - x / (p - 1)) + x / (p - 1)) * log (log t₀) +
          (p ^ j * (c + (z + 1) / (p - 1)) - (z + 1) / (p - 1)) * (-log 2 + log (log t₀)) := by
        dsimp [γ, K₀]; rw [hlogD, hE_eq]; field_simp [hp1.ne']; ring
      linarith
    calc exp (p ^ j * γ + K₀)
        ≤ exp (log (iterA A B c z p j * t₀ ^ a * (log t₀) ^ (-iterB b x p j) *
            ((1 / 2 : ℝ) * log t₀) ^ (iterC c z p j))) := Real.exp_le_exp.mpr hlog_prod
      _ = iterA A B c z p j * t₀ ^ a * (log t₀) ^ (-iterB b x p j) *
            ((1 / 2 : ℝ) * log t₀) ^ (iterC c z p j) := Real.exp_log hprod_pos
      _ ≤ H t₀ := hprod_le
  have htend_exp : Tendsto (fun j : ℕ ↦ exp (p ^ j * γ + K₀)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_pow_atTop_atTop_of_one_lt hp).atTop_mul_const hbase_gt1).atTop_add
        tendsto_const_nhds)
  rcases (htend_exp.eventually (Filter.eventually_gt_atTop (H t₀))).exists with ⟨j, hj⟩
  linarith [hHt₀_ge_exp j]

/-- Specialization of `slicing_lifespan_bound` to the critical nonlinear wave equation parameters
`a = 1`, `b = 0`, `c = 1`, `x = -p`, `y = -p - 1`, `z = 1` (for any `p > 1`), yielding
`T ≤ exp (max (2 * log (slicingRadius R)) ((A⁻¹ * slicingConstD B 1 1 p) ^ (p - 1)))`. -/
theorem slicing_lifespan_bound_critical {H : ℝ → ℝ} {A B R T p : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 1 < R) (hRT : R < T) (hp : 1 < p)
    (hNII : SatisfiesNII H A B R T 1 0 1 (-p) (-p - 1) 1 p) :
    T ≤ exp (max (2 * log (slicingRadius R))
      ((A⁻¹ * slicingConstD B 1 1 p) ^ (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hExp : ExponentCond 1 0 1 (-p) (-p - 1) 1 p := by
    refine ⟨hp, le_rfl, ?_, by ring, by linarith, by linarith⟩
    have hneg : -p / (p - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp1.le
    exact max_le le_rfl hneg
  have hEff : lifespanExponent 0 1 (-p) 1 p = 1 := by
    rw [lifespanExponent_def]
    ring
  have hmain := slicing_lifespan_bound hA hB hR hRT hExp (by norm_num) (by linarith) hNII
  rw [lifespanBound_def, hEff, div_one] at hmain
  exact hmain

/-- Non-vacuity witness on the intended critical-wave domain (`a = 1`, `b = 0`, `c = 1`,
`x = -p`, `y = -p - 1`, `z = 1`, with `p = 2` corresponding to spatial dimension `n = 3`
where `p_G(3) = 2`): there exist `A > 0`, `B > 0`, `1 < R < T` and a continuous function
`H : ℝ → ℝ` on `[R, T)` satisfying all hypotheses of `slicing_lifespan_bound` and
`slicing_lifespan_bound_critical`. -/
theorem exists_nontrivial_critical_solution :
    ∃ (H : ℝ → ℝ) (A B R T : ℝ),
      0 < A ∧ 0 < B ∧ 1 < R ∧ R < T ∧
      SatisfiesNII H A B R T 1 0 1 (-2) (-3) 1 2 := by
  refine ⟨fun t ↦ t * log (t / exp 1), 1, 1, exp 1, exp 2, by norm_num, by norm_num,
    Real.one_lt_exp_iff.mpr (by norm_num), Real.exp_lt_exp.mpr (by norm_num), ?_⟩
  have he : 1 < exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hepos : 0 < exp 1 := zero_lt_one.trans he
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
    exact (continuousAt_id.mul ((continuousAt_id.div_const (exp 1)).log
      (div_pos htpos hepos).ne')).continuousWithinAt
  · intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
    simp [Real.rpow_one, Real.rpow_zero]
  · intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hepos ht.1
    have hlogt_ge1 : 1 ≤ log t := by
      have := Real.log_le_log hepos ht.1
      simpa using this
    have hlogt_lt2 : log t < 2 := by
      have := Real.log_lt_log htpos ht.2
      simpa using this
    have hlog_tr : log (t / exp 1) = log t - 1 := by
      rw [Real.log_div htpos.ne' hepos.ne', Real.log_exp]
    have hlog_tr_le1 : log (t / exp 1) ≤ 1 := by linarith
    have hlog_tr_nonneg : 0 ≤ log (t / exp 1) := by linarith
    have hsimp_integrand : ∀ r ∈ Icc (exp 1) t,
        r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (1 : ℝ) * |r * log (r / exp 1)| ^ (2 : ℝ) =
          r⁻¹ * (log (r / exp 1)) ^ (3 : ℝ) := by
      intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le hepos hr.1
      have hlogr : 0 ≤ log (r / exp 1) := Real.log_nonneg ((one_le_div hepos).mpr hr.1)
      rw [abs_of_nonneg (mul_nonneg hrpos.le hlogr),
        Real.mul_rpow hrpos.le hlogr, Real.rpow_one]
      have hr1 : r ^ (-3 : ℝ) * r ^ (2 : ℝ) = r⁻¹ := by
        rw [← Real.rpow_add hrpos, show (-3 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one]
      have hl1 : log (r / exp 1) * (log (r / exp 1)) ^ (2 : ℝ) = (log (r / exp 1)) ^ (3 : ℝ) := by
        rw [mul_comm, ← Real.rpow_add_one' hlogr (by norm_num)]
        norm_num
      calc r ^ (-3 : ℝ) * log (r / exp 1) * (r ^ (2 : ℝ) * (log (r / exp 1)) ^ (2 : ℝ))
          = (r ^ (-3 : ℝ) * r ^ (2 : ℝ)) * (log (r / exp 1) * (log (r / exp 1)) ^ (2 : ℝ)) := by
            ring
        _ = r⁻¹ * (log (r / exp 1)) ^ (3 : ℝ) := by rw [hr1, hl1]
    have hInnerInt : ∀ s ∈ Icc (exp 1) t,
        IntervalIntegrable
          (fun r ↦ r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (1 : ℝ) * |r * log (r / exp 1)| ^ (2 : ℝ))
          volume (exp 1) s := by
      intro s hs
      have hcont : ContinuousOn
          (fun r ↦ r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (1 : ℝ) * |r * log (r / exp 1)| ^ (2 : ℝ))
          (uIcc (exp 1) s) := by
        rw [uIcc_of_le hs.1]
        intro r hr
        have hrpos : 0 < r := lt_of_lt_of_le hepos hr.1
        have h1 : ContinuousAt (fun x : ℝ ↦ x ^ (-3 : ℝ)) r :=
          continuousAt_id.rpow_const (Or.inl hrpos.ne')
        have h2 : ContinuousAt (fun x : ℝ ↦ (log (x / exp 1)) ^ (1 : ℝ)) r :=
          ((continuousAt_id.div_const (exp 1)).log (div_pos hrpos hepos).ne').rpow_const
            (Or.inr (by norm_num))
        have h3 : ContinuousAt (fun x : ℝ ↦ |x * log (x / exp 1)| ^ (2 : ℝ)) r :=
          ((continuousAt_id.mul ((continuousAt_id.div_const (exp 1)).log
            (div_pos hrpos hepos).ne')).abs).rpow_const (Or.inr (by norm_num))
        exact ((h1.mul h2).mul h3).continuousWithinAt
      exact hcont.intervalIntegrable
    have hInner_eval : ∀ s ∈ Icc (exp 1) t,
        ∫ r in (exp 1)..s,
          r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (1 : ℝ) * |r * log (r / exp 1)| ^ (2 : ℝ) =
        (log (s / exp 1)) ^ (4 : ℝ) / 4 := by
      intro s hs
      have hcongr : ∫ r in (exp 1)..s,
          r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (1 : ℝ) * |r * log (r / exp 1)| ^ (2 : ℝ) =
          ∫ r in (exp 1)..s, r⁻¹ * (log (r / exp 1)) ^ (3 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hs.1] at hr
        exact hsimp_integrand r ⟨hr.1, hr.2.trans hs.2⟩
      rw [hcongr, integral_inv_mul_log_div_rpow hepos hs.1 (by norm_num)]
      norm_num
    have hOuter_cont : ContinuousOn (fun s ↦ (log (s / exp 1)) ^ (4 : ℝ) / 4) (uIcc (exp 1) t) := by
      rw [uIcc_of_le ht.1]
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le hepos hs.1
      exact (((continuousAt_id.div_const (exp 1)).log (div_pos hspos hepos).ne').rpow_const
        (Or.inr (by norm_num)) |>.div_const 4).continuousWithinAt
    have hOuterInt : IntervalIntegrable
        (fun s ↦ ∫ r in (exp 1)..s,
          r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (1 : ℝ) * |r * log (r / exp 1)| ^ (2 : ℝ))
        volume (exp 1) t := by
      refine hOuter_cont.intervalIntegrable.congr fun s hs ↦ ?_
      rw [uIoc_of_le ht.1] at hs
      exact (hInner_eval s ⟨hs.1.le, hs.2⟩).symm
    refine ⟨hInnerInt, hOuterInt, ?_⟩
    have hOuter_eq :
        ∫ s in (exp 1)..t,
          (∫ r in (exp 1)..s,
            r ^ (-3 : ℝ) * (log (r / exp 1)) ^ (1 : ℝ) * |r * log (r / exp 1)| ^ (2 : ℝ)) =
        ∫ s in (exp 1)..t, (log (s / exp 1)) ^ (4 : ℝ) / 4 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hInner_eval s hs
    rw [hOuter_eq]
    have hbound_outer :
        ∫ s in (exp 1)..t, (log (s / exp 1)) ^ (4 : ℝ) / 4 ≤
          ∫ _s in (exp 1)..t, log (t / exp 1) := by
      apply intervalIntegral.integral_mono_on ht.1 hOuter_cont.intervalIntegrable
        intervalIntegrable_const
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le hepos hs.1
      have hlogs_nn : 0 ≤ log (s / exp 1) := Real.log_nonneg ((one_le_div hepos).mpr hs.1)
      have hlogs_le : log (s / exp 1) ≤ log (t / exp 1) :=
        Real.log_le_log (div_pos hspos hepos) (div_le_div_of_nonneg_right hs.2 hepos.le)
      have hlogs_le1 : log (s / exp 1) ≤ 1 := hlogs_le.trans hlog_tr_le1
      have hpow4 : (log (s / exp 1)) ^ (4 : ℝ) ≤ log (s / exp 1) := by
        calc (log (s / exp 1)) ^ (4 : ℝ)
            ≤ (log (s / exp 1)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' hlogs_nn hlogs_le1 (by norm_num) (by norm_num)
          _ = log (s / exp 1) := Real.rpow_one _
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound_outer
    have hlogt_pow : (log t) ^ (-2 : ℝ) ≤ 1 := by
      calc (log t) ^ (-2 : ℝ) ≤ (log t) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogt_ge1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    have hRHS_le : (1 : ℝ) * (log t) ^ (-2 : ℝ) *
        (∫ s in (exp 1)..t, (log (s / exp 1)) ^ (4 : ℝ) / 4) ≤
        (t - exp 1) * log (t / exp 1) := by
      calc (1 : ℝ) * (log t) ^ (-2 : ℝ) *
            (∫ s in (exp 1)..t, (log (s / exp 1)) ^ (4 : ℝ) / 4)
          = (log t) ^ (-2 : ℝ) * (∫ s in (exp 1)..t, (log (s / exp 1)) ^ (4 : ℝ) / 4) := by ring
        _ ≤ 1 * ((t - exp 1) * log (t / exp 1)) :=
            mul_le_mul hlogt_pow hbound_outer
              (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ by
                have hlogs_nn : 0 ≤ log (s / exp 1) :=
                  Real.log_nonneg ((one_le_div hepos).mpr hs.1)
                positivity)
              zero_le_one
        _ = (t - exp 1) * log (t / exp 1) := one_mul _
    nlinarith [mul_nonneg hepos.le hlog_tr_nonneg]

end

end Papers.arxiv_2504_19107
