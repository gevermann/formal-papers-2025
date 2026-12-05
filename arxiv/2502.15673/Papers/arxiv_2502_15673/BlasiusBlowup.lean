module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, Alice Contat, "Blow-up
   rate of solution to generalised Blasius equation", arXiv:2502.15673,
   https://arxiv.org/abs/2502.15673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15673.BlasiusCauchy

/-!
# Finite-Time Blow-Up, Upper Rate, and Rough Bounds for the Generalised Blasius Problem

Proves finite-time blow-up (`d ≥ 1`) for the generalised Blasius Cauchy problem
`y^(d+1) = y * y^(d)`, the upper rate `limsup_{t → T⁻} (∫_0^t y) / ln(1/(T-t)) ≤ d + 1`,
and rough blow-up bounds near `T⁻` (`y^(k) → ∞` for `k ≤ d`, `2 ≤ liminf (T - t) * y(t)`,
`limsup y^(k) / (y * y^(k-1)) ≤ 1`, and uniform bounds on `[t₀, T)`).

## Main declarations

- **Blow-up & upper rate**: `ODE.not_exists_isBlasiusSolGlobal`,
  `ODE.exists_isMaximalBlasiusSol`, `ODE.IsMaximalBlasiusSol.exists_exp_integral_div_le`,
  `ODE.IsMaximalBlasiusSol.forall_eventually_integral_div_log_le`,
  `ODE.IsMaximalBlasiusSol.isBoundedUnder_ge_integral_div_log`,
  `ODE.IsMaximalBlasiusSol.isBoundedUnder_le_integral_div_log`, `ODE.blasiusBlowup_limsup_le`.
- **Rough bounds near `T⁻`**: `ODE.IsMaximalBlasiusSol.tendsto_iteratedDerivWithin_atTop`,
  `ODE.IsMaximalBlasiusSol.tendsto_iteratedDeriv_atTop`,
  `ODE.IsMaximalBlasiusSol.forall_eventually_mul_sub_ge`,
  `ODE.IsMaximalBlasiusSol.isBoundedUnder_ge_mul_sub`,
  `ODE.IsMaximalBlasiusSol.isCoboundedUnder_ge_mul_sub`,
  `ODE.IsMaximalBlasiusSol.two_le_liminf_mul_sub`,
  `ODE.IsMaximalBlasiusSol.forall_eventually_ratio_le`,
  `ODE.IsMaximalBlasiusSol.isBoundedUnder_le_ratio`,
  `ODE.IsMaximalBlasiusSol.isBoundedUnder_ge_ratio`,
  `ODE.IsMaximalBlasiusSol.limsup_ratio_le_one`,
  `ODE.IsMaximalBlasiusSol.exists_uniform_bound_on_Ico`.

## Source correspondence

`blasiusVbis.tex`: `\label{prop:blowup}`, `\label{prop:roughbounds}`.
-/

@[expose] public section
noncomputable section
open Filter Function intervalIntegral MeasureTheory Set ODE
open scoped Interval Nat Topology
namespace Papers.arxiv_2502_15673.ODE

/-! ## 1. Private Integration and Monotonicity Helpers -/
section Helpers

private lemma cont_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := (hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable

private lemma mono_Icc_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Icc a b, HasDerivWithinAt f (f' r) (Icc a b) r)
    (hnn : ∀ r ∈ Ioo a b, 0 ≤ f' r) {u : ℝ} (hu : u ∈ Icc a b) : f a ≤ f u :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (fun r hr ↦ (hd r hr).continuousWithinAt)
    (fun r hr ↦ (hd r (interior_subset hr)).mono interior_subset)
    (fun r hr ↦ by rw [interior_Icc] at hr; exact hnn r hr) ⟨le_rfl, hab⟩ hu hu.1

private lemma tendsto_nhdsLT_atTop_of_monotoneOn {f : ℝ → ℝ} {T : ℝ}
    (hmono : MonotoneOn f (Ico 0 T)) (hunb : ¬ BddAbove (f '' Ico 0 T)) :
    Tendsto f (𝓝[<] T) atTop := by
  rw [Filter.tendsto_atTop]; intro R; rw [not_bddAbove_iff] at hunb
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hR⟩ := hunb R
  filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
  exact hR.le.trans (hmono ht₀ ⟨ht₀.1.trans ht.1.le, ht.2⟩ ht.1.le)

private lemma hasDerivAt_sub_pow_div_fact_exp (a : ℝ) (k n : ℕ) (r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u - a) ^ (k + 1) / ((k + 1)! : ℝ) * Real.exp n)
      ((r - a) ^ k / (k ! : ℝ) * Real.exp n) r := by
  refine ((((hasDerivAt_id' r).sub_const a).fun_pow (k + 1)).div_const (((k + 1)! : ℝ)) |>.mul_const
    (Real.exp n)).congr_deriv ?_
  rw [Nat.factorial_succ k, Nat.cast_mul, Nat.add_sub_cancel]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  field_simp [hk1, hkf]

private lemma eqOn_iteratedDerivWithin_Ioo (T : ℝ) (y : ℝ → ℝ) (k : ℕ) :
    EqOn (iteratedDerivWithin k y (Ico 0 T)) (iteratedDeriv k y) (Ioo 0 T) := fun t ht ↦ by
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo ht]
  simp only [iteratedDerivWithin]
  rw [← inter_eq_right.mpr Ioo_subset_Ico_self, iteratedFDerivWithin_inter_open isOpen_Ioo ht]

end Helpers

/-! ## 2. Finite-Time Blow-Up and Upper Rate Bound (`prop:blowup`) -/
section BlowUp

private lemma blasius_x_gap_bound {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {x : ℝ → ℝ}
    (hx : IsBlasiusXSolIco d T x) {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Ico 0 T)
    (hx_deriv_nonneg : ∀ k, 1 ≤ k → k ≤ d → 0 ≤ iteratedDerivWithin k x (Ico 0 T) a)
    {n : ℕ} (hxn : ∀ u ∈ Icc a b, (n : ℝ) ≤ x u) :
    (b - a) ^ (d + 1) / ((d + 1)! : ℝ) * Real.exp n ≤ x b - x a := by
  have hdiff : ∀ k ≤ d, ∀ u ∈ Icc a b, HasDerivWithinAt (iteratedDerivWithin k x (Ico 0 T))
      (iteratedDerivWithin (k + 1) x (Ico 0 T) u) (Icc a b) u := fun k hk u hu ↦ by
    rw [iteratedDerivWithin_succ]; exact (hx.2.1 k hk u (hsub hu)).hasDerivWithinAt.mono hsub
  have hlow : ∀ m < d, ∀ u ∈ Icc a b,
      (u - a) ^ (m + 1) / ((m + 1)! : ℝ) * Real.exp n ≤
        iteratedDerivWithin (d - m) x (Ico 0 T) u := by
    intro m; induction m with
    | zero =>
      intro _ u hu; simp only [Nat.sub_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
        div_one]
      have hmono := mono_Icc_of_deriv_nonneg hab.le (fun r hr ↦ (hdiff d le_rfl r hr).fun_sub
        (((hasDerivAt_id' r).sub_const a).mul_const (Real.exp n)).hasDerivWithinAt) (fun r hr ↦ by
          rw [hx.2.2.1 r (hsub (Ioo_subset_Icc_self hr))]
          simpa using sub_nonneg.mpr (Real.exp_le_exp.mpr (hxn r (Ioo_subset_Icc_self hr)))) hu
      linarith [(by simpa using hx_deriv_nonneg d hd le_rfl :
        0 ≤ iteratedDerivWithin d x (Ico 0 T) a - (a - a) * Real.exp n).trans hmono]
    | succ m ih =>
      intro hm u hu; have hih := ih (Nat.lt_of_succ_lt hm)
      have hmono := mono_Icc_of_deriv_nonneg hab.le (fun r hr ↦ by
        have hd0 := (hdiff (d - (m + 1)) (Nat.sub_le d _) r hr).fun_sub
          (hasDerivAt_sub_pow_div_fact_exp a (m + 1) n r).hasDerivWithinAt
        rwa [show d - (m + 1) + 1 = d - m by omega] at hd0)
        (fun r hr ↦ sub_nonneg.mpr (hih r (Ioo_subset_Icc_self hr))) hu
      have ha0 : 0 ≤ iteratedDerivWithin (d - (m + 1)) x (Ico 0 T) a -
          (a - a) ^ (m + 2) / ((m + 2)! : ℝ) * Real.exp n := by
        rw [sub_self, zero_pow (by omega), zero_div, zero_mul, sub_zero]
        exact hx_deriv_nonneg (d - (m + 1)) (by omega) (Nat.sub_le d _)
      linarith [ha0.trans hmono]
  have hmono := mono_Icc_of_deriv_nonneg hab.le (fun r hr ↦ by
    have hd0 := (hdiff 0 (Nat.zero_le d) r hr).fun_sub
      (hasDerivAt_sub_pow_div_fact_exp a d n r).hasDerivWithinAt
    simpa [iteratedDerivWithin_zero, zero_add] using hd0) (fun r hr ↦ sub_nonneg.mpr (by
      have h := hlow (d - 1) (Nat.sub_lt hd zero_lt_one) r (Ioo_subset_Icc_self hr)
      rwa [show d - 1 + 1 = d by omega, show d - (d - 1) = 1 by omega,
        iteratedDerivWithin_one] at h)) ⟨hab.le, le_rfl⟩
  simp only [sub_self, zero_pow (Nat.succ_ne_zero d), zero_div, zero_mul, sub_zero] at hmono
  linarith

private lemma blasius_step_gap_exp {d n : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbT : b < T)
    (hsub_n : ∀ u ∈ Icc a b, (n : ℝ) ≤ ∫ s in (0 : ℝ)..u, y s)
    (hdiff_x : (∫ s in (0 : ℝ)..b, y s) - ∫ s in (0 : ℝ)..a, y s ≤ 1) :
    b - a ≤ ((d + 1)! : ℝ) ^ (1 / (d + 1 : ℝ)) * (Real.exp (-(1 / (d + 1 : ℝ)))) ^ n := by
  have hx_nonneg : ∀ k, 1 ≤ k → k ≤ d →
      0 ≤ iteratedDerivWithin k (fun u ↦ ∫ s in (0 : ℝ)..u, y s) (Ico 0 T) a := by
    intro k hk1 hkd; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (n := k') (fun u hu ↦
      (hy.hasDerivWithinAt_integral u hu).derivWithin (uniqueDiffOn_Ico 0 T u hu))
      ⟨ha0, hab.trans hbT⟩]
    exact hy.iteratedDerivWithin_nonneg_of_lt (by omega) ⟨ha0, hab.trans hbT⟩
  have h1 := (blasius_x_gap_bound hd hy.to_isBlasiusXSolIco hab
    (fun u hu ↦ ⟨ha0.trans hu.1, lt_of_le_of_lt hu.2 hbT⟩) hx_nonneg hsub_n).trans hdiff_x
  let c : ℝ := 1 / (d + 1 : ℝ)
  have h2 : (b - a) ^ (d + 1) / ((d + 1)! : ℝ) ≤ Real.exp (-(n : ℝ)) := by
    calc (b - a) ^ (d + 1) / ((d + 1)! : ℝ)
        = ((b - a) ^ (d + 1) / ((d + 1)! : ℝ) * Real.exp n) * Real.exp (-(n : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ)) := one_mul _
  have hpow_le : (b - a) ^ (d + 1) ≤ ((d + 1)! : ℝ) * Real.exp (-(n : ℝ)) := by
    calc (b - a) ^ (d + 1) = ((b - a) ^ (d + 1) / ((d + 1)! : ℝ)) * ((d + 1)! : ℝ) := by
          field_simp [show ((d + 1)! : ℝ) ≠ 0 by positivity]
      _ ≤ Real.exp (-(n : ℝ)) * ((d + 1)! : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((d + 1)! : ℝ) * Real.exp (-(n : ℝ)) := mul_comm _ _
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : 0 ≤ c)
  have hleft : ((b - a) ^ (d + 1)) ^ c = b - a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hab.le)]
    simp [c, show (d + 1 : ℝ) ≠ 0 by positivity]
  rw [hleft, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul] at hrpow
  simpa [c, ← Real.exp_nat_mul, mul_comm, mul_neg] using hrpow

private lemma sum_Ico_exp_le {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (n m : ℕ) :
    ∑ k ∈ Finset.Ico n m, C * (Real.exp (-c)) ^ k ≤
      C * Real.exp (-c * n) / (1 - Real.exp (-c)) := by
  have hr_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hsub_pos : 0 < 1 - Real.exp (-c) := sub_pos.mpr hr_lt
  have hshift : ∑ k ∈ Finset.Ico n m, C * (Real.exp (-c)) ^ k =
      C * (Real.exp (-c)) ^ n * ∑ j ∈ Finset.range (m - n), (Real.exp (-c)) ^ j := by
    rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring
  have hgeom : ∑ j ∈ Finset.range (m - n), (Real.exp (-c)) ^ j ≤ 1 / (1 - Real.exp (-c)) := by
    rw [geom_sum_eq hr_lt.ne]
    have hdiv : (Real.exp (-c) ^ (m - n) - 1) / (Real.exp (-c) - 1) =
        (1 - Real.exp (-c) ^ (m - n)) / (1 - Real.exp (-c)) := by
      have h1 : Real.exp (-c) - 1 ≠ 0 := by linarith
      have h2 : 1 - Real.exp (-c) ≠ 0 := hsub_pos.ne'
      field_simp; ring
    rw [hdiv, div_le_div_iff_of_pos_right hsub_pos]
    linarith [pow_nonneg (Real.exp_pos (-c)).le (m - n)]
  calc ∑ k ∈ Finset.Ico n m, C * (Real.exp (-c)) ^ k
      = C * (Real.exp (-c)) ^ n * ∑ j ∈ Finset.range (m - n), (Real.exp (-c)) ^ j := hshift
    _ ≤ C * (Real.exp (-c)) ^ n * (1 / (1 - Real.exp (-c))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C * Real.exp (-c * n) / (1 - Real.exp (-c)) := by
        rw [← Real.exp_nat_mul, mul_div_assoc']; ring_nf

/-- **Nonexistence of global solutions**: for every `d ≥ 1`, no global solution of the generalised
Blasius Cauchy problem exists on `[0, ∞)`. -/
theorem not_exists_isBlasiusSolGlobal {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ y : ℝ → ℝ, IsBlasiusSolGlobal d y := by
  rintro ⟨y, hy⟩; let x : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, y s
  have hy_cont := hy.continuousOn; have hx_deriv := hy.hasDerivWithinAt_integral
  have hy1_pos : 0 < y 1 :=
    (hy.restrict_Ico (by norm_num : (0 : ℝ) < 2)).pos_of_mem_Ioo ⟨zero_lt_one, one_lt_two⟩
  have hx_mono : StrictMonoOn x (Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun t ht ↦ (hx_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hx_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
      rw [interior_Ici] at ht; have ht0 : 0 < t := ht
      exact (hy.restrict_Ico (by linarith : (0 : ℝ) < t + 1)).pos_of_mem_Ioo ⟨ht0, by linarith⟩
  have hx_top : Tendsto x atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [Filter.eventually_ge_atTop (max 1 (M / y 1 + 1))] with t ht
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (cont_int zero_le_one (hy_cont.mono Icc_subset_Ici_self))
      (cont_int ht1 (hy_cont.mono fun _ h ↦ le_trans zero_le_one h.1))
    have h01 : 0 ≤ ∫ s in (0 : ℝ)..1, y s :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ by
        simpa [iteratedDerivWithin_zero] using
          (hy.restrict_Ico zero_lt_two).iteratedDerivWithin_nonneg_of_lt hd
            ⟨hs.1, lt_of_le_of_lt hs.2 one_lt_two⟩
    have h1t : (t - 1) * y 1 ≤ ∫ s in (1 : ℝ)..t, y s := by
      have hle := intervalIntegral.integral_mono_on ht1 (intervalIntegrable_const (μ := volume))
        (cont_int ht1 (hy_cont.mono fun _ h ↦ le_trans zero_le_one h.1))
        fun s hs ↦ (hy.restrict_Ico (by linarith : (0 : ℝ) < t + 1)).monotoneOn
          ⟨zero_le_one, by linarith⟩ ⟨le_trans zero_le_one hs.1, by linarith [hs.2]⟩ hs.1
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
    have hMy : M ≤ (t - 1) * y 1 := by
      have : M / y 1 ≤ t - 1 := by linarith [(le_max_right 1 (M / y 1 + 1)).trans ht]
      calc M = (M / y 1) * y 1 := by field_simp [hy1_pos.ne']
        _ ≤ (t - 1) * y 1 := mul_le_mul_of_nonneg_right this hy1_pos.le
    dsimp [x]; rw [← hsplit]; linarith
  choose tn htn_mem htn_eq using fun n : ℕ ↦ intermediate_value_Ici
    (fun t ht ↦ (hx_deriv t ht).continuousWithinAt) hx_top (by simp [x] : (n : ℝ) ∈ Ici (x 0))
  have htn_eq' : ∀ n : ℕ, x (tn n) = n := htn_eq
  have htn_strict : ∀ n : ℕ, tn n < tn (n + 1) := fun n ↦ by
    by_contra hle; have := hx_mono.monotoneOn (htn_mem (n + 1)) (htn_mem n) (not_lt.mp hle)
    rw [htn_eq', htn_eq'] at this; norm_cast at this; omega
  have htn0 : tn 0 = 0 := by
    by_contra hne
    have hlt := hx_mono le_rfl (htn_mem 0) (lt_of_le_of_ne (htn_mem 0) (Ne.symm hne))
    rw [htn_eq' 0] at hlt; simp [x] at hlt
  let c : ℝ := 1 / (d + 1 : ℝ); let C : ℝ := ((d + 1)! : ℝ) ^ c
  have hc_pos : 0 < c := by positivity
  have hgap : ∀ n : ℕ, tn (n + 1) - tn n ≤ C * (Real.exp (-c)) ^ n := fun n ↦ by
    have htn1 : (0 : ℝ) ≤ tn (n + 1) := htn_mem (n + 1)
    exact blasius_step_gap_exp hd (hy.restrict_Ico (by linarith : (0 : ℝ) < tn (n + 1) + 1))
      (htn_mem n) (htn_strict n) (by linarith)
      (fun u hu ↦ by
        have := hx_mono.monotoneOn (htn_mem n) ((htn_mem n).trans hu.1) hu.1
        change x (tn n) ≤ x u at this; rw [htn_eq' n] at this; exact this)
      (by change x (tn (n + 1)) - x (tn n) ≤ 1; rw [htn_eq' (n + 1), htn_eq' n]; norm_num)
  have hsub_pos : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))
  have hsum_bd : ∀ N : ℕ, tn N ≤ C / (1 - Real.exp (-c)) := fun N ↦ by
    have htel : tn N = ∑ n ∈ Finset.Ico 0 N, (tn (n + 1) - tn n) := by
      rw [Nat.Ico_zero_eq_range, Finset.sum_range_sub tn N, htn0, sub_zero]
    rw [htel]
    simpa [mul_zero] using (Finset.sum_le_sum fun n _ ↦ hgap n).trans
      (sum_Ico_exp_le (by positivity) hc_pos 0 N)
  obtain ⟨N, hN⟩ := exists_nat_gt (x (C / (1 - Real.exp (-c))))
  have hle_x : (N : ℝ) ≤ x (C / (1 - Real.exp (-c))) := by
    rw [← htn_eq' N]
    exact hx_mono.monotoneOn (htn_mem N) (div_nonneg (by positivity) hsub_pos.le) (hsum_bd N)
  linarith

/-- **Finite-time blow-up**: for every `d ≥ 1`, there exists a finite maximal horizon `T > 0`
and maximal solution `y` on `[0, T)` with `y(t) → ∞` as `t → T⁻`. -/
theorem exists_isMaximalBlasiusSol {d : ℕ} (hd : 1 ≤ d) :
    ∃ T > (0 : ℝ), ∃ y : ℝ → ℝ, IsMaximalBlasiusSol d T y ∧ Tendsto y (𝓝[<] T) atTop := by
  rcases exists_isBlasiusSolGlobal_or_isMaximalBlasiusSol d with
    ⟨y, hy, _⟩ | ⟨T, hT, y, hy, hlim, _⟩
  · exact False.elim (not_exists_isBlasiusSolGlobal hd ⟨y, hy⟩)
  · exact ⟨T, hT, y, hy, hlim⟩

/-- **Explicit exponential upper bound**: for any maximal solution `(T, y)` with `d ≥ 1`,
there exists `A > 0` such that `exp ((∫_0^t y) / (d + 1)) ≤ A / (T - t)` on `[0, T)`. -/
theorem IsMaximalBlasiusSol.exists_exp_integral_div_le {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) : ∃ A > (0 : ℝ), ∀ t ∈ Ico 0 T,
      Real.exp ((∫ s in (0 : ℝ)..t, y s) / (d + 1 : ℝ)) ≤ A / (T - t) := by
  let x : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, y s
  have hx_deriv := hy.1.hasDerivWithinAt_integral
  have hx_mono : StrictMonoOn x (Ico 0 T) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T)
    (fun t ht ↦ (hx_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hx_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact hy.1.pos_of_mem_Ioo ht)
  have hx_top : Tendsto x (𝓝[<] T) atTop := by
    refine tendsto_nhdsLT_atTop_of_monotoneOn hx_mono.monotoneOn ?_; rintro ⟨M, hM⟩
    have hrev := hy.1.iteratedDerivWithin_le_of_bound le_rfl (Real.exp_pos M).le fun t ht ↦ by
      rw [iteratedDerivWithin_blasius_last_eq_exp_integral hy.1 ht, Real.exp_le_exp]
      exact hM ⟨t, ht, rfl⟩
    obtain ⟨t, ht_gt, ht_ico⟩ := ((hy.tendsto_atTop.eventually_ge_atTop
      (Real.exp M * (max T 1) ^ d + 1)).and (Ico_mem_nhdsLT hy.1.pos)).exists
    have hbd := (hrev d le_rfl t ht_ico).2; rw [Nat.sub_self, iteratedDerivWithin_zero] at hbd
    linarith
  have hex : ∀ n : ℕ, ∃ t ∈ Ico 0 T, x t = n := fun n ↦ by
    obtain ⟨u, hu_ge, hu_ico⟩ := ((hx_top.eventually_ge_atTop (n : ℝ)).and
      (Ico_mem_nhdsLT hy.1.pos)).exists
    have hcont_u : ContinuousOn x (Icc 0 u) := fun r hr ↦
      (hx_deriv r ⟨hr.1, lt_of_le_of_lt hr.2 hu_ico.2⟩).continuousWithinAt.mono
        (Icc_subset_Ico_right hu_ico.2)
    obtain ⟨t, ht, hxt⟩ := intermediate_value_Icc hu_ico.1 hcont_u ⟨by simp [x], hu_ge⟩
    exact ⟨t, ⟨ht.1, lt_of_le_of_lt ht.2 hu_ico.2⟩, hxt⟩
  choose tn htn_mem htn_eq using hex
  have htn_strict : ∀ n : ℕ, tn n < tn (n + 1) := fun n ↦ by
    by_contra hle; have := hx_mono.monotoneOn (htn_mem (n + 1)) (htn_mem n) (not_lt.mp hle)
    rw [htn_eq, htn_eq] at this; norm_cast at this; omega
  let c : ℝ := 1 / (d + 1 : ℝ); let C : ℝ := ((d + 1)! : ℝ) ^ c
  have hc_pos : 0 < c := by positivity
  have hgap : ∀ n : ℕ, tn (n + 1) - tn n ≤ C * (Real.exp (-c)) ^ n := fun n ↦
    blasius_step_gap_exp hd hy.1 (htn_mem n).1 (htn_strict n) (htn_mem (n + 1)).2
      (fun u hu ↦ by
        have := hx_mono.monotoneOn (htn_mem n) ⟨(htn_mem n).1.trans hu.1,
          lt_of_le_of_lt hu.2 (htn_mem (n + 1)).2⟩ hu.1
        change x (tn n) ≤ x u at this; rw [htn_eq n] at this; exact this)
      (by change x (tn (n + 1)) - x (tn n) ≤ 1; rw [htn_eq (n + 1), htn_eq n]; norm_num)
  have hT_sub_le : ∀ n : ℕ, T - tn n ≤ C * Real.exp (-c * n) / (1 - Real.exp (-c)) := fun n ↦ by
    have hlim : Tendsto (fun t : ℝ ↦ t - tn n) (𝓝[<] T) (𝓝 (T - tn n)) :=
      ((continuous_id.sub continuous_const).tendsto T).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_; filter_upwards [Ioo_mem_nhdsLT (htn_mem n).2] with t ht
    obtain ⟨m, hm⟩ := exists_nat_gt (max (x t) (n : ℝ))
    have hnm : n ≤ m := by exact_mod_cast (le_max_right (x t) n |>.trans_lt hm).le
    have htm : t < tn m := by
      by_contra hle
      have hxm := hx_mono.monotoneOn (htn_mem m) ⟨(htn_mem n).1.trans ht.1.le, ht.2⟩ (not_lt.mp hle)
      rw [htn_eq m] at hxm; linarith [le_max_left (x t) (n : ℝ)]
    have htel : tn m - tn n = ∑ k ∈ Finset.Ico n m, (tn (k + 1) - tn k) := by
      have := Finset.sum_Ico_consecutive (fun k ↦ tn (k + 1) - tn k) (Nat.zero_le n) hnm
      simp only [Nat.Ico_zero_eq_range, Finset.sum_range_sub] at this; linarith
    have hsum := (Finset.sum_le_sum fun k _ ↦ hgap k).trans
      (sum_Ico_exp_le (by positivity) hc_pos n m)
    linarith
  have hsub_pos : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))
  let A : ℝ := C * Real.exp c / (1 - Real.exp (-c)); refine ⟨A, by positivity, fun t ht ↦ ?_⟩
  have hx0 : 0 ≤ x t := by simpa [x] using hx_mono.monotoneOn ⟨le_rfl, hy.1.pos⟩ ht ht.1
  let n : ℕ := ⌊x t⌋₊
  have htn_le : tn n ≤ t := by
    by_contra hlt; have := hx_mono ht (htn_mem n) (not_le.mp hlt)
    rw [htn_eq n] at this; linarith [Nat.floor_le hx0]
  have h1 : Real.exp (c * n) ≤ (C / (1 - Real.exp (-c))) / (T - t) := by
    rw [le_div_iff₀ (sub_pos.mpr ht.2)]
    have hmul := mul_le_mul_of_nonneg_left ((sub_le_sub_left htn_le T).trans (hT_sub_le n))
      (Real.exp_pos (c * n)).le
    have hcancel : Real.exp (c * n) * (C * Real.exp (-c * n) / (1 - Real.exp (-c))) =
        C / (1 - Real.exp (-c)) := by rw [mul_div_assoc', mul_left_comm, ← Real.exp_add]; simp
    linarith [hmul, hcancel]
  calc Real.exp (x t / (d + 1 : ℝ)) = Real.exp (c * x t) := by simp [c, div_eq_inv_mul]
    _ ≤ Real.exp (c * (n + 1)) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (x t)).le hc_pos.le)
    _ = Real.exp c * Real.exp (c * n) := by rw [mul_add, mul_one, Real.exp_add, mul_comm]
    _ ≤ Real.exp c * ((C / (1 - Real.exp (-c))) / (T - t)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos c).le
    _ = A / (T - t) := by dsimp [A]; ring

private lemma tendsto_log_inv_sub_atTop (T : ℝ) :
    Tendsto (fun t ↦ Real.log (1 / (T - t))) (𝓝[<] T) atTop := by
  have hinv : Tendsto (fun t ↦ (T - t)⁻¹) (𝓝[<] T) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : Tendsto (fun t : ℝ ↦ T - t) (𝓝 T) (𝓝 (T - T)) :=
        (continuous_const.sub continuous_id).tendsto T
      rw [sub_self] at hc; exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < T); exact sub_pos.mpr ht
  simp only [one_div]; exact Real.tendsto_log_atTop.comp hinv

/-- Eventually in `𝓝[<] T`, `(∫_0^t y) / ln(1/(T-t)) ≤ (d + 1) + ε`. -/
theorem IsMaximalBlasiusSol.forall_eventually_integral_div_log_le {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[<] T,
      (∫ s in (0 : ℝ)..t, y s) / Real.log (1 / (T - t)) ≤ (d + 1 : ℝ) + ε := by
  obtain ⟨A, hA_pos, hA⟩ := hy.exists_exp_integral_div_le hd
  have hL := tendsto_log_inv_sub_atTop T; intro ε hε
  have hdiv0 : Tendsto (fun t ↦ (d + 1 : ℝ) * Real.log A / Real.log (1 / (T - t)))
      (𝓝[<] T) (𝓝 0) := tendsto_const_nhds.div_atTop hL
  filter_upwards [Ico_mem_nhdsLT hy.1.pos, hL.eventually_ge_atTop 1,
    hdiv0.eventually_le_const hε] with t ht hL1 hε_le
  have hLpos : 0 < Real.log (1 / (T - t)) := lt_of_lt_of_le zero_lt_one hL1
  have hlog : (∫ s in (0 : ℝ)..t, y s) / (d + 1 : ℝ) ≤ Real.log A + Real.log (1 / (T - t)) := by
    have h1 := Real.log_le_log (Real.exp_pos _) (hA t ht)
    rwa [Real.log_exp, Real.log_div hA_pos.ne' (sub_pos.mpr ht.2).ne', sub_eq_add_neg,
      ← Real.log_inv, ← one_div] at h1
  have hmul : ∫ s in (0 : ℝ)..t, y s ≤
      (d + 1 : ℝ) * Real.log (1 / (T - t)) + (d + 1 : ℝ) * Real.log A := by
    have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ d + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at this; linarith
  calc (∫ s in (0 : ℝ)..t, y s) / Real.log (1 / (T - t))
      ≤ ((d + 1 : ℝ) * Real.log (1 / (T - t)) + (d + 1 : ℝ) * Real.log A) /
          Real.log (1 / (T - t)) := div_le_div_of_nonneg_right hmul hLpos.le
    _ = (d + 1 : ℝ) + (d + 1 : ℝ) * Real.log A / Real.log (1 / (T - t)) := by
        rw [add_div, mul_div_cancel_right₀ _ hLpos.ne']
    _ ≤ (d + 1 : ℝ) + ε := add_le_add_right hε_le _

/-- Lower boundedness of `(∫_0^t y) / ln(1/(T-t))` as `t → T⁻`. -/
theorem IsMaximalBlasiusSol.isBoundedUnder_ge_integral_div_log {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) : IsBoundedUnder (· ≥ ·) (𝓝[<] T)
      (fun t ↦ (∫ s in (0 : ℝ)..t, y s) / Real.log (1 / (T - t))) := by
  refine ⟨0, ?_⟩; rw [Filter.eventually_map]
  filter_upwards [Ico_mem_nhdsLT hy.1.pos,
    (tendsto_log_inv_sub_atTop T).eventually_ge_atTop 1] with t ht hL1
  refine div_nonneg (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_) (zero_le_one.trans hL1)
  simpa [iteratedDerivWithin_zero] using
    hy.1.iteratedDerivWithin_nonneg_of_lt hd ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩

/-- Upper boundedness of `(∫_0^t y) / ln(1/(T-t))` as `t → T⁻`. -/
theorem IsMaximalBlasiusSol.isBoundedUnder_le_integral_div_log {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) : IsBoundedUnder (· ≤ ·) (𝓝[<] T)
      (fun t ↦ (∫ s in (0 : ℝ)..t, y s) / Real.log (1 / (T - t))) :=
  ⟨(d + 1 : ℝ) + 1, hy.forall_eventually_integral_div_log_le hd 1 zero_lt_one⟩

/-- **Upper blow-up rate**:
`limsup_{t → T⁻} (∫_0^t y(s) ds) / ln (1 / (T - t)) ≤ d + 1`. -/
theorem blasiusBlowup_limsup_le {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) :
    limsup (fun t ↦ (∫ s in (0 : ℝ)..t, y s) / Real.log (1 / (T - t))) (𝓝[<] T) ≤ d + 1 := by
  have : (𝓝[<] T).NeBot := nhdsLT_neBot T
  exact le_of_forall_pos_le_add fun ε hε ↦
    limsup_le_of_le (hy.isBoundedUnder_ge_integral_div_log hd).isCoboundedUnder_le
      (hy.forall_eventually_integral_div_log_le hd ε hε)

end BlowUp

/-! ## 3. Rough Bounds Near the Explosion Time (`prop:roughbounds`) -/
section RoughBounds

/-- Every derivative `y^(k)` (`k ≤ d`) blows up to `+∞` as `t → T⁻`. -/
theorem IsMaximalBlasiusSol.tendsto_iteratedDerivWithin_atTop {d : ℕ}
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) {k : ℕ} (hk : k ≤ d) :
    Tendsto (iteratedDerivWithin k y (Ico 0 T)) (𝓝[<] T) atTop := by
  refine tendsto_nhdsLT_atTop_of_monotoneOn (hy.1.strictMonoOn_iteratedDerivWithin hk).monotoneOn ?_
  rintro ⟨M, hM⟩
  have hy_le : ∀ t ∈ Ico 0 T, iteratedDerivWithin k y (Ico 0 T) t ≤ M := fun t ht ↦ hM ⟨t, ht, rfl⟩
  have hM0 : 0 ≤ M := by
    have hk0 : 0 ≤ iteratedDerivWithin k y (Ico 0 T) 0 := by
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact (hy.1.init_lt hlt).ge
      · exact zero_le_one.trans hy.1.init_last.ge
    exact hk0.trans (hy_le 0 ⟨le_rfl, hy.1.pos⟩)
  have hrev := hy.1.iteratedDerivWithin_le_of_bound hk hM0 hy_le
  obtain ⟨t, ht_gt, ht_ico⟩ := ((hy.tendsto_atTop.eventually_ge_atTop
    (M * (max T 1) ^ k + 1)).and (Ico_mem_nhdsLT hy.1.pos)).exists
  have hbd := (hrev k le_rfl t ht_ico).2; rw [Nat.sub_self, iteratedDerivWithin_zero] at hbd
  linarith

/-- Un-relativized `iteratedDeriv` blow-up for `k ≤ d`. -/
theorem IsMaximalBlasiusSol.tendsto_iteratedDeriv_atTop {d : ℕ}
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) {k : ℕ} (hk : k ≤ d) :
    Tendsto (iteratedDeriv k y) (𝓝[<] T) atTop := by
  refine (hy.tendsto_iteratedDerivWithin_atTop hk).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hy.1.pos] with t ht
  exact eqOn_iteratedDerivWithin_Ioo T y k ht

private lemma iteratedDerivWithin_le_add_mul {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) : ∀ k, 1 ≤ k → k ≤ d → ∀ t ∈ Ico 0 T,
      iteratedDerivWithin k y (Ico 0 T) t ≤
        t ^ (d - k) / ((d - k)! : ℝ) + y t * iteratedDerivWithin (k - 1) y (Ico 0 T) t := by
  have hind : ∀ m ≤ d - 1, ∀ t ∈ Ico 0 T, iteratedDerivWithin (d - m) y (Ico 0 T) t ≤
      t ^ m / (m ! : ℝ) + y t * iteratedDerivWithin (d - m - 1) y (Ico 0 T) t := by
    intro m; induction m with
    | zero =>
      intro _ t ht; have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
      have hcd := (hy.continuousOn_iteratedDerivWithin (Nat.le_succ d)).mono hsub
      have hint_d := hy.integral_iteratedDerivWithin_succ le_rfl ht; rw [hy.init_last] at hint_d
      have hint_prev := hy.integral_iteratedDerivWithin_succ (show d - 1 ≤ d by omega) ht
      rw [show d - 1 + 1 = d by omega, hy.init_lt (show d - 1 < d by omega), sub_zero] at hint_prev
      have hle' := intervalIntegral.integral_mono_on ht.1
        (cont_int ht.1 ((hy.continuousOn.mono hsub).mul hcd))
        (cont_int ht.1 (continuousOn_const.mul hcd)) fun s hs ↦
          mul_le_mul_of_nonneg_right (hy.monotoneOn (hsub hs) ht hs.2)
            (zero_le_one.trans (hy.one_le_iteratedDerivWithin_last (hsub hs)))
      have heq : ∫ s in (0 : ℝ)..t, y s * iteratedDerivWithin d y (Ico 0 T) s =
          ∫ s in (0 : ℝ)..t, iteratedDerivWithin (d + 1) y (Ico 0 T) s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs; exact (hy.ode (hsub hs)).symm
      have hc : ∫ s in (0 : ℝ)..t, y t * iteratedDerivWithin d y (Ico 0 T) s =
          y t * ∫ s in (0 : ℝ)..t, iteratedDerivWithin d y (Ico 0 T) s :=
        intervalIntegral.integral_const_mul _ _
      change ∫ s in (0 : ℝ)..t, y s * iteratedDerivWithin d y (Ico 0 T) s ≤
        ∫ s in (0 : ℝ)..t, y t * iteratedDerivWithin d y (Ico 0 T) s at hle'
      rw [heq, hint_d, hc, hint_prev] at hle'
      simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith
    | succ m ih =>
      intro hm t ht; have hkd : d - (m + 1) < d := by omega
      have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
      have hck := (hy.continuousOn_iteratedDerivWithin (hkd.le.trans (Nat.le_succ d))).mono hsub
      have hint_k := hy.integral_iteratedDerivWithin_succ hkd.le ht
      rw [show d - (m + 1) + 1 = d - m by omega, hy.init_lt hkd, sub_zero] at hint_k
      have hint_prev := hy.integral_iteratedDerivWithin_succ (show d - (m + 1) - 1 ≤ d by omega) ht
      rw [show d - (m + 1) - 1 + 1 = d - (m + 1) by omega,
        hy.init_lt (show d - (m + 1) - 1 < d by omega), sub_zero] at hint_prev
      have hpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ m / (m ! : ℝ)) volume 0 t :=
        cont_int ht.1 ((continuousOn_id.pow m).div_const _)
      have hmul_int : IntervalIntegrable
          (fun s ↦ y s * iteratedDerivWithin (d - (m + 1)) y (Ico 0 T) s) volume 0 t :=
        cont_int ht.1 ((hy.continuousOn.mono hsub).mul hck)
      have hle1 := intervalIntegral.integral_mono_on ht.1 (cont_int ht.1
        ((hy.continuousOn_iteratedDerivWithin (show d - m ≤ d + 1 by omega)).mono hsub))
        (hpow_int.add hmul_int) fun s hs ↦ by
          have hih := ih (Nat.le_of_succ_le hm) s (hsub hs)
          rw [show d - m - 1 = d - (m + 1) by omega] at hih; exact hih
      rw [hint_k, intervalIntegral.integral_add hpow_int hmul_int] at hle1
      have hpow_eq : ∫ s in (0 : ℝ)..t, s ^ m / (m ! : ℝ) = t ^ (m + 1) / ((m + 1)! : ℝ) := by
        rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero,
          div_div, Nat.factorial_succ m, Nat.cast_mul, Nat.cast_add_one]
      have hle2 : ∫ s in (0 : ℝ)..t, y s * iteratedDerivWithin (d - (m + 1)) y (Ico 0 T) s ≤
          y t * iteratedDerivWithin (d - (m + 1) - 1) y (Ico 0 T) t := by
        have hle' := intervalIntegral.integral_mono_on ht.1 hmul_int
          (cont_int ht.1 (continuousOn_const.mul hck)) fun s hs ↦
            mul_le_mul_of_nonneg_right (hy.monotoneOn (hsub hs) ht hs.2)
              (hy.iteratedDerivWithin_nonneg_of_lt hkd (hsub hs))
        have hc : ∫ s in (0 : ℝ)..t, y t * iteratedDerivWithin (d - (m + 1)) y (Ico 0 T) s =
            y t * ∫ s in (0 : ℝ)..t, iteratedDerivWithin (d - (m + 1)) y (Ico 0 T) s :=
          intervalIntegral.integral_const_mul _ _
        change _ ≤ ∫ s in (0 : ℝ)..t, y t * iteratedDerivWithin (d - (m + 1)) y (Ico 0 T) s at hle'
        rw [hc, hint_prev] at hle'; exact hle'
      linarith
  intro k hk1 hkd t ht; have := hind (d - k) (by omega) t ht; rwa [Nat.sub_sub_self hkd] at this

private lemma iteratedDerivWithin_one_le_sq_half {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ico 0 T) :
    iteratedDerivWithin 1 y (Ico 0 T) t ≤ T ^ (d - 1) / ((d - 1)! : ℝ) + y t ^ 2 / 2 := by
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hint_sq := hy.integral_self_mul_deriv_eq hd ht
  rcases eq_or_lt_of_le hd with rfl | h2d
  · have hint1 := hy.integral_iteratedDerivWithin_succ le_rfl ht; rw [hy.init_last] at hint1
    have hint_eq : ∫ s in (0 : ℝ)..t, iteratedDerivWithin 2 y (Ico 0 T) s =
        ∫ s in (0 : ℝ)..t, y s * iteratedDerivWithin 1 y (Ico 0 T) s :=
      integral_congr fun s hs ↦ by rw [uIcc_of_le ht.1] at hs; exact hy.ode (hsub hs)
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith
  · have hint1 := hy.integral_iteratedDerivWithin_succ (by omega : 1 ≤ d) ht
    rw [hy.init_lt h2d, sub_zero] at hint1
    have hpow_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (d - 2) / ((d - 2)! : ℝ)) volume 0 t :=
      cont_int ht.1 ((continuousOn_id.pow (d - 2)).div_const _)
    have hmul_int : IntervalIntegrable (fun s ↦ y s * iteratedDerivWithin 1 y (Ico 0 T) s)
        volume 0 t := cont_int ht.1 ((hy.continuousOn.mono hsub).mul
          ((hy.continuousOn_iteratedDerivWithin (by omega : 1 ≤ d + 1)).mono hsub))
    have hle' := intervalIntegral.integral_mono_on ht.1
      (cont_int ht.1 ((hy.continuousOn_iteratedDerivWithin (by omega : 2 ≤ d + 1)).mono hsub))
      (hpow_int.add hmul_int) fun s hs ↦ by
        simpa using iteratedDerivWithin_le_add_mul hd hy 2 (by omega) h2d s (hsub hs)
    rw [hint1, intervalIntegral.integral_add hpow_int hmul_int, hint_sq] at hle'
    have hpow_eq : ∫ s in (0 : ℝ)..t, s ^ (d - 2) / ((d - 2)! : ℝ) =
        t ^ (d - 1) / ((d - 1)! : ℝ) := by
      have hdm1 : d - 2 + 1 = d - 1 := by omega
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        hdm1, div_div, ← hdm1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have ht_pow := div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2.le (d - 1))
      (by positivity : (0 : ℝ) ≤ ((d - 1)! : ℝ))
    linarith

/-- Lower bound near `T⁻`: `∀ ε > 0, ∀ᶠ t in 𝓝[<] T, 2 - ε ≤ (T - t) * y t`. -/
theorem IsMaximalBlasiusSol.forall_eventually_mul_sub_ge {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, 2 - ε ≤ (T - t) * y t := by
  let c : ℝ := T ^ (d - 1) / ((d - 1)! : ℝ)
  have hc_pos : 0 < c := div_pos (pow_pos hy.1.pos _) (by positivity)
  let r : ℝ := Real.sqrt (2 * c); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
  let f : ℝ → ℝ := fun t ↦ Real.arctan (y t / r)
  have hf_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt f
      (iteratedDerivWithin 1 y (Ico 0 T) t / r / (1 + (y t / r) ^ 2)) (Ico 0 T) t := fun t ht ↦ by
    have hy0 : HasDerivWithinAt y (iteratedDerivWithin 1 y (Ico 0 T) t) (Ico 0 T) t := by
      simpa [iteratedDerivWithin_zero] using
        hy.1.hasDerivWithinAt_iteratedDerivWithin (Nat.zero_le d) ht
    refine ((hy0.div_const r).arctan).congr_deriv ?_; ring
  have hf_le : ∀ t ∈ Ico 0 T,
      iteratedDerivWithin 1 y (Ico 0 T) t / r / (1 + (y t / r) ^ 2) ≤ r / 2 := fun t ht ↦ by
    have h1 := iteratedDerivWithin_one_le_sq_half hd hy.1 ht
    rw [div_le_iff₀ (by positivity : 0 < 1 + (y t / r) ^ 2), div_le_iff₀ hr_pos]
    have hmul : (r / 2) * (1 + (y t / r) ^ 2) * r = c + y t ^ 2 / 2 := by
      field_simp [hr_pos.ne']; rw [hr_sq]
    linarith
  have hg_anti : AntitoneOn (fun t ↦ f t - (r / 2) * t) (Ico 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (fun t ht ↦ ((hf_deriv t ht).continuousWithinAt).sub
        ((continuous_const.mul continuous_id).continuousWithinAt))
      (fun t ht ↦ ((hf_deriv t (interior_subset ht)).sub
        (((hasDerivAt_id' t).const_mul (r / 2)).hasDerivWithinAt)).mono interior_subset)
      (fun t ht ↦ by simpa using sub_nonpos.mpr (hf_le t (interior_subset ht)))
  have hf_lim : Tendsto f (𝓝[<] T) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (hy.tendsto_atTop.atTop_div_const hr_pos)
  have hbound : ∀ t ∈ Ioo 0 T, Real.arctan (r / y t) ≤ (r / 2) * (T - t) := fun t ht ↦ by
    have hsub_lim : Tendsto (fun u : ℝ ↦ (r / 2) * (u - t)) (𝓝[<] T) (𝓝 ((r / 2) * (T - t))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto T).mono_left
        nhdsWithin_le_nhds
    have hpi := le_of_tendsto_of_tendsto (hf_lim.sub_const (f t)) hsub_lim
      (by filter_upwards [Ico_mem_nhdsLT ht.2] with u hu
          have := hg_anti (Ioo_subset_Ico_self ht) ⟨ht.1.le.trans hu.1, hu.2⟩ hu.1
          dsimp only at this; linarith)
    rwa [← inv_div, Real.arctan_inv_of_pos (div_pos (hy.1.pos_of_mem_Ioo ht) hr_pos)]
  have harctan_div : Tendsto (fun u : ℝ ↦ Real.arctan u / u) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_arctan 0)).congr
      fun _ ↦ by simp [slope_def_field]
  have hu_ne : Tendsto (fun t ↦ r / y t) (𝓝[<] T) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop hy.tendsto_atTop, by
      filter_upwards [Ioo_mem_nhdsLT hy.1.pos] with t ht
      exact (div_pos hr_pos (hy.1.pos_of_mem_Ioo ht)).ne'⟩
  have h2_lim : Tendsto (fun t ↦ 2 * (Real.arctan (r / y t) / (r / y t))) (𝓝[<] T) (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (harctan_div.comp hu_ne)
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT hy.1.pos, h2_lim.eventually_const_le (by linarith : 2 - ε < 2)]
    with t ht hge
  have hypos := hy.1.pos_of_mem_Ioo ht
  have hdiv := div_le_div_of_nonneg_right (hbound t ht) (div_pos hr_pos hypos).le
  have hrhs : 2 * ((r / 2) * (T - t) / (r / y t)) = (T - t) * y t := by
    field_simp [hr_pos.ne', hypos.ne']
  exact le_trans hge (by linarith [mul_le_mul_of_nonneg_left hdiv zero_le_two])

/-- Lower boundedness of `(T - t) * y(t)` near `T⁻`. -/
theorem IsMaximalBlasiusSol.isBoundedUnder_ge_mul_sub {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) :
    IsBoundedUnder (· ≥ ·) (𝓝[<] T) (fun t ↦ (T - t) * y t) :=
  ⟨1, (hy.forall_eventually_mul_sub_ge hd 1 zero_lt_one).mono fun _ h ↦ by norm_num at h; exact h⟩

/-- Coboundedness of `(T - t) * y(t)` from below near `T⁻` (`liminf ≤ d + 2`). -/
theorem IsMaximalBlasiusSol.isCoboundedUnder_ge_mul_sub {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) :
    IsCoboundedUnder (· ≥ ·) (𝓝[<] T) (fun t ↦ (T - t) * y t) := by
  refine ⟨(d + 2 : ℝ), fun a ha ↦ ?_⟩; by_contra hlt
  have ha_gt : (d + 2 : ℝ) < a := not_le.mp hlt
  have hev : ∀ᶠ t in 𝓝[<] T, (d + 2 : ℝ) ≤ (T - t) * y t := ha.mono fun _ ht ↦ ha_gt.le.trans ht
  rw [Filter.eventually_iff_exists_mem] at hev; obtain ⟨U, hU, hU_sub⟩ := hev
  obtain ⟨t₀, ht₀_lt, ht₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  have ht₀T : t₀ < T := ht₀_lt; let t₁ : ℝ := (max t₀ 0 + T) / 2
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith [le_max_right t₀ 0, ht₀T, hy.1.pos]
  have ht₀_t₁ : t₀ < t₁ := by dsimp [t₁]; linarith [le_max_left t₀ 0, ht₀T]
  have ht₁_T : t₁ < T := by dsimp [t₁]; linarith [max_lt ht₀T hy.1.pos]
  have hL := tendsto_log_inv_sub_atTop T
  have hdiv0 : Tendsto (fun t ↦ (d + 2 : ℝ) * Real.log (1 / (T - t₁)) /
      Real.log (1 / (T - t))) (𝓝[<] T) (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have hcomb : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo t₁ T ∧ 1 ≤ Real.log (1 / (T - t)) ∧
      (d + 2 : ℝ) * Real.log (1 / (T - t₁)) / Real.log (1 / (T - t)) ≤ 1 / 2 ∧
      (∫ s in (0 : ℝ)..t, y s) / Real.log (1 / (T - t)) ≤ (d + 1 : ℝ) + 1 / 4 := by
    filter_upwards [Ioo_mem_nhdsLT ht₁_T, hL.eventually_ge_atTop 1,
      hdiv0.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      hy.forall_eventually_integral_div_log_le hd (1 / 4) (by norm_num)] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨t, ht_ioo, hL1, hsmall, hup⟩ := hcomb.exists
  have hsub_t : Icc t₁ t ⊆ Ico 0 T := fun s hs ↦
    ⟨ht₁_pos.le.trans hs.1, lt_of_le_of_lt hs.2 ht_ioo.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (cont_int ht₁_pos.le (hy.1.continuousOn.mono (Icc_subset_Ico_right ht₁_T)))
    (cont_int ht_ioo.1.le (hy.1.continuousOn.mono hsub_t))
  have h01 : 0 ≤ ∫ s in (0 : ℝ)..t₁, y s := intervalIntegral.integral_nonneg ht₁_pos.le fun s hs ↦
    by simpa [iteratedDerivWithin_zero] using
      hy.1.iteratedDerivWithin_nonneg_of_lt hd ⟨hs.1, lt_of_le_of_lt hs.2 ht₁_T⟩
  have hinv_cont : ContinuousOn (fun s : ℝ ↦ (d + 2 : ℝ) / (T - s)) (Icc t₁ t) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ (sub_pos.mpr (hsub_t hs).2).ne'
  have hinv_int : ∫ s in t₁..t, (d + 2 : ℝ) / (T - s) =
      (d + 2 : ℝ) * Real.log (1 / (T - t)) - (d + 2 : ℝ) * Real.log (1 / (T - t₁)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₁) (b := t)
      (f := fun s ↦ -(d + 2 : ℝ) * Real.log (T - s)) (fun s hs ↦ by
        rw [uIcc_of_le ht_ioo.1.le] at hs
        have hTs : T - s ≠ 0 := (sub_pos.mpr (hsub_t hs).2).ne'
        refine ((((hasDerivAt_id' s).const_sub T).log hTs).const_mul (-(d + 2 : ℝ))).congr_deriv ?_
        field_simp [hTs])
      (cont_int ht_ioo.1.le hinv_cont)
    rw [hftc, one_div, one_div, Real.log_inv, Real.log_inv]; ring
  have h1t : ∫ s in t₁..t, (d + 2 : ℝ) / (T - s) ≤ ∫ s in t₁..t, y s :=
    intervalIntegral.integral_mono_on ht_ioo.1.le (cont_int ht_ioo.1.le hinv_cont)
      (cont_int ht_ioo.1.le (hy.1.continuousOn.mono hsub_t)) fun s hs ↦ by
        rw [div_le_iff₀ (sub_pos.mpr (hsub_t hs).2), mul_comm]
        exact hU_sub s (ht₀_sub ⟨lt_of_lt_of_le ht₀_t₁ hs.1, (hsub_t hs).2⟩)
  have hLpos : 0 < Real.log (1 / (T - t)) := lt_of_lt_of_le zero_lt_one hL1
  have hmul : (d + 2 : ℝ) * Real.log (1 / (T - t)) - (d + 2 : ℝ) * Real.log (1 / (T - t₁)) ≤
      ∫ s in (0 : ℝ)..t, y s := by linarith
  have hdiv := div_le_div_of_nonneg_right hmul hLpos.le
  rw [sub_div, mul_div_cancel_right₀ _ hLpos.ne'] at hdiv; linarith

/-- `2 ≤ liminf_{t → T⁻} (T - t) * y(t)`. -/
theorem IsMaximalBlasiusSol.two_le_liminf_mul_sub {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) :
    2 ≤ liminf (fun t ↦ (T - t) * y t) (𝓝[<] T) := by
  have hcob := hy.isCoboundedUnder_ge_mul_sub hd
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  linarith [le_liminf_of_le hcob (hy.forall_eventually_mul_sub_ge hd ε hε)]

/-- Upper ratio bound near `T⁻`: for `1 ≤ k ≤ d`,
`∀ ε > 0, ∀ᶠ t in 𝓝[<] T, y^(k)(t) / (y(t) * y^(k-1)(t)) ≤ 1 + ε`. -/
theorem IsMaximalBlasiusSol.forall_eventually_ratio_le {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[<] T,
      iteratedDeriv k y t / (y t * iteratedDeriv (k - 1) y t) ≤ 1 + ε := by
  have hprod := hy.tendsto_atTop.atTop_mul_atTop₀
    (hy.tendsto_iteratedDeriv_atTop (by omega : k - 1 ≤ d))
  have hdiv0 : Tendsto (fun t ↦ (T ^ (d - k) / ((d - k)! : ℝ)) /
      (y t * iteratedDeriv (k - 1) y t)) (𝓝[<] T) (𝓝 0) := tendsto_const_nhds.div_atTop hprod
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT hy.1.pos, hdiv0.eventually_le_const hε] with t ht hε_le
  have hden := mul_pos (hy.1.pos_of_mem_Ioo ht)
    (hy.1.iteratedDeriv_pos_of_mem_Ioo (by omega : k - 1 ≤ d) ht)
  have hbd := iteratedDerivWithin_le_add_mul hd hy.1 k hk1 hkd t (Ioo_subset_Ico_self ht)
  rw [eqOn_iteratedDerivWithin_Ioo T y k ht, eqOn_iteratedDerivWithin_Ioo T y (k - 1) ht] at hbd
  have ht_pow := div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2.le (d - k))
    (by positivity : (0 : ℝ) ≤ ((d - k)! : ℝ))
  calc iteratedDeriv k y t / (y t * iteratedDeriv (k - 1) y t)
      ≤ (T ^ (d - k) / ((d - k)! : ℝ) + y t * iteratedDeriv (k - 1) y t) /
          (y t * iteratedDeriv (k - 1) y t) := div_le_div_of_nonneg_right (by linarith) hden.le
    _ = (T ^ (d - k) / ((d - k)! : ℝ)) / (y t * iteratedDeriv (k - 1) y t) + 1 := by
        rw [add_div, div_self hden.ne']
    _ ≤ 1 + ε := by linarith

/-- Upper boundedness of `y^(k) / (y * y^(k-1))` near `T⁻`. -/
theorem IsMaximalBlasiusSol.isBoundedUnder_le_ratio {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    IsBoundedUnder (· ≤ ·) (𝓝[<] T)
      (fun t ↦ iteratedDeriv k y t / (y t * iteratedDeriv (k - 1) y t)) :=
  ⟨1 + 1, hy.forall_eventually_ratio_le hd hk1 hkd 1 zero_lt_one⟩

/-- Lower boundedness (by `0`) of `y^(k) / (y * y^(k-1))` near `T⁻`. -/
theorem IsMaximalBlasiusSol.isBoundedUnder_ge_ratio {d : ℕ}
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) {k : ℕ} (hkd : k ≤ d) :
    IsBoundedUnder (· ≥ ·) (𝓝[<] T)
      (fun t ↦ iteratedDeriv k y t / (y t * iteratedDeriv (k - 1) y t)) := by
  refine ⟨0, ?_⟩; rw [Filter.eventually_map]
  filter_upwards [Ioo_mem_nhdsLT hy.1.pos] with t ht
  exact div_nonneg (hy.1.iteratedDeriv_pos_of_mem_Ioo hkd ht).le (mul_pos (hy.1.pos_of_mem_Ioo ht)
    (hy.1.iteratedDeriv_pos_of_mem_Ioo (by omega : k - 1 ≤ d) ht)).le

/-- `limsup_{t → T⁻} y^(k)(t) / (y(t) * y^(k-1)(t)) ≤ 1` for `1 ≤ k ≤ d`. -/
theorem IsMaximalBlasiusSol.limsup_ratio_le_one {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    limsup (fun t ↦ iteratedDeriv k y t / (y t * iteratedDeriv (k - 1) y t)) (𝓝[<] T) ≤ 1 := by
  have : (𝓝[<] T).NeBot := nhdsLT_neBot T
  exact le_of_forall_pos_le_add fun ε hε ↦
    limsup_le_of_le (hy.isBoundedUnder_ge_ratio hkd).isCoboundedUnder_le
      (hy.forall_eventually_ratio_le hd hk1 hkd ε hε)

/-- Uniform boundedness on `[t₀, T)` for `((T - t) * y t)⁻¹` and all derivative ratios
`y^(k) / (y * y^(k-1))` (`1 ≤ k ≤ d`). -/
theorem IsMaximalBlasiusSol.exists_uniform_bound_on_Ico {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} {y : ℝ → ℝ} (hy : IsMaximalBlasiusSol d T y) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    ∃ C > (0 : ℝ), ∀ t ∈ Ico t₀ T, ((T - t) * y t)⁻¹ ≤ C ∧
        ∀ k, 1 ≤ k → k ≤ d → iteratedDeriv k y t / (y t * iteratedDeriv (k - 1) y t) ≤ C := by
  have hev := hy.forall_eventually_mul_sub_ge hd 1 zero_lt_one
  rw [Filter.eventually_iff_exists_mem] at hev; obtain ⟨U, hU, hU_sub⟩ := hev
  obtain ⟨t₁', ht₁'_lt, ht₁'_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  have ht₁'T : t₁' < T := ht₁'_lt; let t₁ : ℝ := max ((t₀ + T) / 2) ((t₁' + T) / 2)
  have ht₁_lt : t₁ < T := max_lt (by linarith [ht₀.2]) (by linarith [ht₁'T])
  have hy₀_pos := hy.1.pos_of_mem_Ioo ht₀; let C₁ : ℝ := ((T - t₁) * y t₀)⁻¹
  let C₂ : ℝ := 1 + ∑ k ∈ Finset.Icc 1 d,
    (T ^ (d - k) / ((d - k)! : ℝ)) / (y t₀ * iteratedDeriv (k - 1) y t₀)
  refine ⟨max 1 (max C₁ C₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun t ht ↦ ⟨?_, fun k hk1 hkd ↦ ?_⟩⟩
  · by_cases hlt : t < t₁
    · have hprod_le : (T - t₁) * y t₀ ≤ (T - t) * y t :=
        mul_le_mul (by linarith) (hy.1.monotoneOn (Ioo_subset_Ico_self ht₀)
          ⟨ht₀.1.le.trans ht.1, ht.2⟩ ht.1) hy₀_pos.le (by linarith)
      have hpos : 0 < (T - t₁) * y t₀ := mul_pos (sub_pos.mpr ht₁_lt) hy₀_pos
      exact ((inv_anti₀ hpos hprod_le).trans (le_max_left C₁ C₂)).trans (le_max_right 1 _)
    · have ht_mem : t ∈ Ioo t₁' T := ⟨lt_of_lt_of_le (by linarith [ht₁'T])
        ((le_max_right _ _).trans (not_lt.mp hlt)), ht.2⟩
      exact (inv_le_one_of_one_le₀ (by linarith [hU_sub t (ht₁'_sub ht_mem)])).trans
        (le_max_left 1 _)
  · have ht_ioo : t ∈ Ioo 0 T := ⟨ht₀.1.trans_le ht.1, ht.2⟩
    have hy_pos := hy.1.pos_of_mem_Ioo ht_ioo
    have hk₀_pos : 0 < iteratedDeriv (k - 1) y t₀ :=
      hy.1.iteratedDeriv_pos_of_mem_Ioo (by omega : k - 1 ≤ d) ht₀
    have hden_le : y t₀ * iteratedDeriv (k - 1) y t₀ ≤ y t * iteratedDeriv (k - 1) y t :=
      mul_le_mul (hy.1.monotoneOn (Ioo_subset_Ico_self ht₀) (Ioo_subset_Ico_self ht_ioo) ht.1)
        ((hy.1.strictMonoOn_iteratedDeriv (by omega : k - 1 ≤ d)).monotoneOn ht₀ ht_ioo ht.1)
        hk₀_pos.le hy_pos.le
    have hden₀_pos : 0 < y t₀ * iteratedDeriv (k - 1) y t₀ := mul_pos hy₀_pos hk₀_pos
    have hbd := iteratedDerivWithin_le_add_mul hd hy.1 k hk1 hkd t (Ioo_subset_Ico_self ht_ioo)
    rw [eqOn_iteratedDerivWithin_Ioo T y k ht_ioo,
      eqOn_iteratedDerivWithin_Ioo T y (k - 1) ht_ioo] at hbd
    have hT0 : 0 ≤ T := hy.1.pos.le
    have ht_pow := div_le_div_of_nonneg_right (pow_le_pow_left₀ ht_ioo.1.le ht.2.le (d - k))
      (by positivity : (0 : ℝ) ≤ ((d - k)! : ℝ))
    have h1 : iteratedDeriv k y t / (y t * iteratedDeriv (k - 1) y t) ≤
        (T ^ (d - k) / ((d - k)! : ℝ)) / (y t * iteratedDeriv (k - 1) y t) + 1 := by
      rw [← div_self (hden₀_pos.trans_le hden_le).ne', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (hden₀_pos.trans_le hden_le).le
    have h2 : (T ^ (d - k) / ((d - k)! : ℝ)) / (y t * iteratedDeriv (k - 1) y t) ≤
        (T ^ (d - k) / ((d - k)! : ℝ)) / (y t₀ * iteratedDeriv (k - 1) y t₀) :=
      div_le_div_of_nonneg_left (div_nonneg (pow_nonneg hT0 _) (by positivity)) hden₀_pos hden_le
    have hterm_le : (T ^ (d - k) / ((d - k)! : ℝ)) / (y t₀ * iteratedDeriv (k - 1) y t₀) ≤
        ∑ j ∈ Finset.Icc 1 d,
          (T ^ (d - j) / ((d - j)! : ℝ)) / (y t₀ * iteratedDeriv (j - 1) y t₀) :=
      Finset.single_le_sum
        (fun j hj ↦ div_nonneg (div_nonneg (pow_nonneg hT0 (d - j)) (Nat.cast_nonneg ((d - j)!)))
          (mul_pos hy₀_pos (hy.1.iteratedDeriv_pos_of_mem_Ioo
            (by have := (Finset.mem_Icc.mp hj).2; omega : j - 1 ≤ d) ht₀)).le)
        (Finset.mem_Icc.mpr ⟨hk1, hkd⟩)
    exact ((by linarith : iteratedDeriv k y t / (y t * iteratedDeriv (k - 1) y t) ≤
      1 + (T ^ (d - k) / ((d - k)! : ℝ)) / (y t₀ * iteratedDeriv (k - 1) y t₀)).trans
      (add_le_add_right hterm_le 1)).trans ((le_max_right C₁ C₂).trans (le_max_right 1 _))

end RoughBounds
end Papers.arxiv_2502_15673.ODE
