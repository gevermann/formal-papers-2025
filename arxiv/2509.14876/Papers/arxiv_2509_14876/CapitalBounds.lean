module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14876.Model

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_14876.AlleePopulation
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Comparison Theorem and Capital Bounds for the Ramsey–Allee Model

Formalization of Theorem 3.1 and Section 3.1
(`\label{ss:bound-capital}`–`\label{k1-stability-}`) of `arXiv:2509.14876v1`:
- Forward scalar ODE comparison on `[t₀, ∞)` (`ode_comparison_le_Ici`) and shared barrier,
  decay (`tendsto_exp_neg_mul_sub`), Allee-growth-rate, and Solow-type ODE comparison helpers.
- Ramsey–Allee capital bounds (`capital_le_solowUpper`, `solowAllee_le_constSolow`,
  `lowerCap_le_capital`), steady-state convergence & instability (`solowAllee_tendsto_steadyState`,
  `solowAllee_tendsto_atTop_of_le`, `solowAllee_stability_iff_r_lt_delta`), regime upper bounds,
  and zero-saving lower bound decay (`lowerCap_eq_exp`, `lowerCap_tendsto_zero`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2509_14876

/-! ## Forward Scalar ODE Comparison on Half-Lines and Barrier Lemmas -/

/-- Local compact-interval version of forward scalar ODE comparison on `[t₀, ∞)`. -/
private theorem ode_comparison_le_Ici_local {t₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Ici t₀)) (hu₂ : ContinuousOn u₂ (Ici t₀))
    (hlocal : ∀ T > t₀, ∃ (Φ₁ Φ₂ : ℝ → ℝ → ℝ) (K : ℝ), 0 ≤ K ∧
      (∀ t ∈ Ioo t₀ T, HasDerivAt u₁ (Φ₁ t (u₁ t)) t) ∧
      (∀ t ∈ Ioo t₀ T, HasDerivAt u₂ (Φ₂ t (u₂ t)) t) ∧
      (∀ t ∈ Ioo t₀ T, ∀ y, Φ₁ t y ≤ Φ₂ t y) ∧
      (∀ t ∈ Ioo t₀ T, ∀ y₁ y₂, y₂ ≤ y₁ → Φ₁ t y₁ - Φ₁ t y₂ ≤ K * (y₁ - y₂)))
    (hinit : u₁ t₀ ≤ u₂ t₀) :
    ∀ t ≥ t₀, u₁ t ≤ u₂ t := fun t ht ↦ by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hinit
  obtain ⟨Φ₁, Φ₂, K, hK, hu₁', hu₂', hle, hLip⟩ := hlocal t hlt
  exact ODE.ode_comparison_le_of_le hK (hu₁.mono Icc_subset_Ici_self)
    (hu₂.mono Icc_subset_Ici_self) hu₁' hu₂' hLip (fun _ _ ↦ le_rfl)
    (fun s hs ↦ hle s hs (u₂ s)) hinit t (right_mem_Icc.mpr ht)

/-- **Forward Scalar ODE Comparison on `[t₀, ∞)`**: if `u₁, u₂` are continuous on `[t₀, ∞)` and
satisfy `u₁'(t) = φ₁(t, u₁(t))` and `u₂'(t) = φ₂(t, u₂(t))` for `t > t₀` with `φ₁ ≤ φ₂`,
`u₁(t₀) ≤ u₂(t₀)`, and a one-sided upper Lipschitz bound on `φ₁(t, ·)` over every `[t₀, T]`,
then `u₁(t) ≤ u₂(t)` for all `t ≥ t₀`. -/
theorem ode_comparison_le_Ici {t₀ : ℝ} {u₁ u₂ : ℝ → ℝ} {φ₁ φ₂ : ℝ → ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Ici t₀)) (hu₂ : ContinuousOn u₂ (Ici t₀))
    (hu₁' : ∀ t ∈ Ioi t₀, HasDerivAt u₁ (φ₁ t (u₁ t)) t)
    (hu₂' : ∀ t ∈ Ioi t₀, HasDerivAt u₂ (φ₂ t (u₂ t)) t)
    (hφ_le : ∀ t ∈ Ioi t₀, ∀ y, φ₁ t y ≤ φ₂ t y)
    (hLip : ∀ T > t₀, ∃ K ≥ 0, ∀ t ∈ Ioo t₀ T, ∀ y₁ y₂, y₂ ≤ y₁ →
      φ₁ t y₁ - φ₁ t y₂ ≤ K * (y₁ - y₂))
    (hinit : u₁ t₀ ≤ u₂ t₀) :
    ∀ t ≥ t₀, u₁ t ≤ u₂ t :=
  ode_comparison_le_Ici_local hu₁ hu₂ (fun T hT ↦ let ⟨K, hK, hLipT⟩ := hLip T hT
    ⟨φ₁, φ₂, K, hK, fun t ht ↦ hu₁' t ht.1, fun t ht ↦ hu₂' t ht.1,
      fun t ht ↦ hφ_le t ht.1, hLipT⟩) hinit

/-- Forward scalar ODE comparison on `[t₀, ∞)` with the one-sided Lipschitz bound on `φ₂`. -/
theorem ode_comparison_le_Ici_right {t₀ : ℝ} {u₁ u₂ : ℝ → ℝ} {φ₁ φ₂ : ℝ → ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Ici t₀)) (hu₂ : ContinuousOn u₂ (Ici t₀))
    (hu₁' : ∀ t ∈ Ioi t₀, HasDerivAt u₁ (φ₁ t (u₁ t)) t)
    (hu₂' : ∀ t ∈ Ioi t₀, HasDerivAt u₂ (φ₂ t (u₂ t)) t)
    (hφ_le : ∀ t ∈ Ioi t₀, ∀ y, φ₁ t y ≤ φ₂ t y)
    (hLip : ∀ T > t₀, ∃ K ≥ 0, ∀ t ∈ Ioo t₀ T, ∀ y₁ y₂, y₂ ≤ y₁ →
      φ₂ t y₁ - φ₂ t y₂ ≤ K * (y₁ - y₂))
    (hinit : u₁ t₀ ≤ u₂ t₀) :
    ∀ t ≥ t₀, u₁ t ≤ u₂ t := fun t ht ↦ by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hinit
  obtain ⟨K, hK, hLipT⟩ := hLip t hlt
  exact ODE.ode_comparison_le_of_le hK (hu₁.mono Icc_subset_Ici_self)
    (hu₂.mono Icc_subset_Ici_self) (fun s hs ↦ hu₁' s hs.1) (fun s hs ↦ hu₂' s hs.1)
    hLipT (fun s hs ↦ hφ_le s hs.1 (u₁ s)) (fun _ _ ↦ le_rfl) hinit t (right_mem_Icc.mpr ht)

/-- Upper barrier lemma on `[T, ∞)` without Lipschitz assumptions: if `u T ≤ B` and `u' s ≤ 0`
whenever `s > T` and `u s > B`, then `u t ≤ B` for all `t ≥ T`. -/
theorem le_const_of_deriv_nonpos_above {T B : ℝ} {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Ici T)) (hu' : ∀ s ∈ Ioi T, HasDerivAt u (u' s) s)
    (hinit : u T ≤ B) (hbar : ∀ s ∈ Ioi T, B < u s → u' s ≤ 0) :
    ∀ t ≥ T, u t ≤ B := by
  intro t ht; by_contra! hgt
  have hTt : T < t := lt_of_le_of_ne ht (by rintro rfl; linarith)
  let S : Set ℝ := Icc T t ∩ u ⁻¹' Iic B
  have hS_closed : IsClosed S :=
    (hu.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t, fun _ hx ↦ hx.1.2⟩
  let s₀ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨T, ⟨le_rfl, hTt.le⟩, hinit⟩ hS_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
    rw [heq] at hs₀_mem; have hle : u t ≤ B := hs₀_mem.2; linarith
  have habove : ∀ s ∈ Ioo s₀ t, B < u s := fun s hs ↦ by
    by_contra! hle
    exact (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hle⟩).not_gt hs.1
  have hus₀_eq : u s₀ = B := by
    refine le_antisymm hs₀_mem.2 ?_; by_contra! hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousWithinAt_iff.mp
      ((hu.mono Icc_subset_Ici_self) s₀ hs₀_mem.1)) (B - u s₀) (sub_pos.mpr hlt)
    let s₁ := min t (s₀ + δ / 2)
    have hs₁_gt : s₀ < s₁ := lt_min hs₀_lt (by linarith)
    have hus₁_lt : u s₁ < B := by
      have hd := hδ ⟨hs₀_mem.1.1.trans hs₁_gt.le, min_le_left _ _⟩ <| by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_gt)]; linarith [min_le_right t (s₀ + δ / 2)]
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    rcases eq_or_lt_of_le (min_le_left t (s₀ + δ / 2)) with hs₁_eq | hs₁_lt_t
    · change s₁ = t at hs₁_eq; rw [hs₁_eq] at hus₁_lt; linarith
    · linarith [habove s₁ ⟨hs₁_gt, hs₁_lt_t⟩]
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope u hs₀_lt
    (hu.mono fun s hs ↦ hs₀_mem.1.1.trans hs.1)
    (fun s hs ↦ (hu' s (hs₀_mem.1.1.trans_lt hs.1)).differentiableAt.differentiableWithinAt)
  have hu'c : deriv u c ≤ 0 := by
    rw [(hu' c (hs₀_mem.1.1.trans_lt hc.1)).deriv]
    exact hbar c (hs₀_mem.1.1.trans_lt hc.1) (habove c hc)
  rw [hslope, div_le_iff₀ (sub_pos.mpr hs₀_lt), zero_mul] at hu'c; linarith

/-- Lower barrier lemma on `[T, ∞)` without Lipschitz assumptions. -/
private theorem const_le_of_deriv_nonneg_above {T B : ℝ} {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Ici T)) (hu' : ∀ s ∈ Ioi T, HasDerivAt u (u' s) s)
    (hinit : B ≤ u T) (hbar : ∀ s ∈ Ioi T, u s < B → 0 ≤ u' s) :
    ∀ t ≥ T, B ≤ u t :=
  have h := le_const_of_deriv_nonpos_above (B := -B) (u := fun s ↦ -u s) (u' := fun s ↦ -u' s)
    hu.neg (fun s hs ↦ (hu' s hs).neg) (neg_le_neg hinit)
    (fun s hs hlt ↦ neg_nonpos.mpr (hbar s hs (neg_lt_neg_iff.mp hlt)))
  fun t ht ↦ neg_le_neg_iff.mp (h t ht)

/-- MVT hitting-time helper: if `u' s ≤ -c` (`c > 0`) on `u s > B`, `u` reaches `(-∞, B]`. -/
private theorem exists_le_of_deriv_le_neg_const {T B c : ℝ} {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Ici T)) (hu' : ∀ s ∈ Ioi T, HasDerivAt u (u' s) s)
    (hc : 0 < c) (hbar : ∀ s ≥ T, B < u s → u' s ≤ -c) : ∃ s₁ ≥ T, u s₁ ≤ B := by
  by_contra! hno
  let s := T + (u T - B) / c + 1
  have hs_gt : T < s := by linarith [div_nonneg (sub_nonneg.mpr (hno T le_rfl).le) hc.le]
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hs_gt (hu.mono Icc_subset_Ici_self)
    (fun x hx ↦ (hu' x hx.1).differentiableAt.differentiableWithinAt)
  have hu'ξ : deriv u ξ ≤ -c := (hu' ξ hξ.1).deriv.symm ▸ hbar ξ hξ.1.le (hno ξ hξ.1.le)
  rw [hslope, div_le_iff₀ (sub_pos.mpr hs_gt)] at hu'ξ
  have hcs : -c * (s - T) = -(u T - B) - c := by dsimp [s]; field_simp [hc.ne']; ring
  linarith [hno s hs_gt.le]

/-- Dual MVT hitting-time helper: if `c ≤ u' s` (`c > 0`) on `u s < B`, `u` reaches `[B, ∞)`. -/
private theorem exists_ge_of_deriv_ge_pos_const {T B c : ℝ} {u u' : ℝ → ℝ}
    (hu : ContinuousOn u (Ici T)) (hu' : ∀ s ∈ Ioi T, HasDerivAt u (u' s) s)
    (hc : 0 < c) (hbar : ∀ s ≥ T, u s < B → c ≤ u' s) : ∃ s₂ ≥ T, B ≤ u s₂ := by
  obtain ⟨s₂, hs₂, hle⟩ := exists_le_of_deriv_le_neg_const (B := -B) (u := fun s ↦ -u s)
    (u' := fun s ↦ -u' s) hu.neg (fun s hs ↦ (hu' s hs).neg) hc
    (fun s hs hlt ↦ neg_le_neg (hbar s hs (neg_lt_neg_iff.mp hlt)))
  exact ⟨s₂, hs₂, neg_le_neg_iff.mp hle⟩

/-- Exponential decay `exp (-c * (t - t₀)) → 0` as `t → ∞` for `c > 0`. -/
theorem tendsto_exp_neg_mul_sub {c : ℝ} (hc : 0 < c) (t₀ : ℝ) :
    Tendsto (fun t ↦ Real.exp (-c * (t - t₀))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <| Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hc)
    (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)

/-! ## Allee Population Trajectory Properties -/

/-- Continuity of `t ↦ alleeGrowthRate A (L t)` on `[t₀, ∞)`. -/
theorem continuousOn_alleeGrowthRate {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) :
    ContinuousOn (fun t ↦ alleeGrowthRate A (L t)) (Ici t₀) :=
  (by rw [alleeGrowthRate_def]; fun_prop : Continuous (alleeGrowthRate A)).comp_continuousOn
    ((isAlleePopulationOn_iff A L t₀).mp hL).1

/-- Integrating-factor identity on `[a, b]`: if `u` and `q` are continuous on `[a, b]` and
`u'(t) = q(t) * u(t)` on `(a, b)`, then `u(b) = u(a) * exp (∫_a^b q(t) dt)`. -/
theorem eq_mul_exp_integral_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) {u q : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (q t * u t) t) :
    u b = u a * Real.exp (∫ t in a..b, q t) := by
  have hqInt : IntervalIntegrable q volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  have hup := TauCeti.le_mul_exp_integral_of_deriv_le_mul hab (f := u) (f' := fun t ↦ q t * u t)
    (q := q) hu (hq.mono Ioo_subset_Icc_self) hqInt hu' (fun _ _ ↦ le_rfl)
  have hlo := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hab (f := u)
    (f' := fun t ↦ q t * u t) (q := fun t ↦ -q t) hu (hq.neg.mono Ioo_subset_Icc_self) hqInt.neg
    hu' (fun t _ ↦ by ring_nf; exact le_rfl)
  rw [intervalIntegral.integral_neg, neg_neg] at hlo
  exact le_antisymm hup hlo

/-- Exponential integral representation `L(t) = L(t₀) * exp (∫_{t₀}^t n(τ) dτ)` for any
Allee population trajectory on `[t₀, ∞)`. -/
theorem alleePopulation_eq_exp {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) :
    ∀ t ≥ t₀, L t = L t₀ * Real.exp (∫ τ in t₀..t, alleeGrowthRate A (L τ)) := by
  rcases (isAlleePopulationOn_iff A L t₀).mp hL with ⟨hLC, hL', _⟩
  exact fun t ht ↦ eq_mul_exp_integral_of_hasDerivAt ht (hLC.mono Icc_subset_Ici_self)
    ((continuousOn_alleeGrowthRate hL).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hL' s hs.1).congr_deriv (mul_comm _ _))

/-- General asymptotic convergence of the Allee growth rate `n(t) → n_∞` with `-r ≤ n_∞` for any
positive initial population `L(t₀) > 0`. -/
theorem alleePopulation_exists_tendsto {A : AlleeParams} {L : ℝ → ℝ} {t₀ : ℝ}
    (hL : IsAlleePopulationOn A L t₀) :
    ∃ n_inf : ℝ, -A.r ≤ n_inf ∧ Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 n_inf) := by
  rcases lt_trichotomy (L t₀) A.N with hltN | heqN | hgtN
  · exact ⟨-A.r, le_rfl, (alleeGrowthRate_of_lt_N hL hltN).2.2.2⟩
  · exact ⟨0, neg_nonpos.mpr A.r_pos.le, tendsto_const_nhds.congr'
      (EventuallyEq.symm ((eventually_ge_atTop t₀).mono
        fun t ht ↦ alleeGrowthRate_of_eq_N_or_eq_M hL (Or.inl heqN) t ht))⟩
  · rcases lt_trichotomy (L t₀) A.M with hltM | heqM | hgtM
    · rcases le_or_gt (L t₀) ((A.N + A.M) / 2) with hm | hm
      · exact ⟨0, neg_nonpos.mpr A.r_pos.le, (alleeGrowthRate_of_N_lt_le_midpoint hL hgtN hm).2.2⟩
      · exact ⟨0, neg_nonpos.mpr A.r_pos.le, (alleeGrowthRate_of_midpoint_lt_lt_M hL hm hltM).2.2⟩
    · exact ⟨0, neg_nonpos.mpr A.r_pos.le, tendsto_const_nhds.congr'
        (EventuallyEq.symm ((eventually_ge_atTop t₀).mono
          fun t ht ↦ alleeGrowthRate_of_eq_N_or_eq_M hL (Or.inr heqM) t ht))⟩
    · exact ⟨0, neg_nonpos.mpr A.r_pos.le, (alleeGrowthRate_of_M_lt hL hgtM).2.2.2⟩

/-! ## Section 3.1: Solow–Swan Upper Bound and Zero-Saving Lower Capital Bound -/

/-- Piecewise-linear tangent extension of `perCapitaOutput P` below `a > 0`. -/
private def piecewiseLinearOutput (P : NeoclassicalProduction) (a u : ℝ) : ℝ :=
  if a ≤ u then perCapitaOutput P u
  else perCapitaOutput P a + deriv (perCapitaOutput P) a * (u - a)

private theorem piecewiseLinearOutput_eq_of_le (P : NeoclassicalProduction) {a u : ℝ} (hu : a ≤ u) :
    piecewiseLinearOutput P a u = perCapitaOutput P u := by
  dsimp [piecewiseLinearOutput]; split_ifs; rfl

/-- Global one-sided upper Lipschitz bound for `piecewiseLinearOutput P a`. -/
private theorem piecewiseLinearOutput_upperLip (P : NeoclassicalProduction) {a : ℝ} (ha : 0 < a) :
    ∀ y₁ y₂ : ℝ, y₂ ≤ y₁ →
      piecewiseLinearOutput P a y₁ - piecewiseLinearOutput P a y₂ ≤
        deriv (perCapitaOutput P) a * (y₁ - y₂) := by
  have hsec : ∀ x y : ℝ, a ≤ x → x ≤ y →
      perCapitaOutput P y - perCapitaOutput P x ≤ deriv (perCapitaOutput P) a * (y - x) := by
    intro x y hax hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    have hx_pos : 0 < x := lt_of_lt_of_le ha hax
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (perCapitaOutput P) hlt
      ((continuousOn_perCapitaOutput P).mono fun z hz ↦ hx_pos.le.trans hz.1)
      (fun z hz ↦ (hasDerivAt_perCapitaOutput P (hx_pos.trans hz.1)).differentiableAt
        |>.differentiableWithinAt)
    have hder : deriv (perCapitaOutput P) c ≤ deriv (perCapitaOutput P) a :=
      (strictAntiOn_deriv_perCapitaOutput P ha (ha.trans (lt_of_le_of_lt hax hc.1))
        (lt_of_le_of_lt hax hc.1)).le
    rwa [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hder
  intro y₁ y₂ hy
  dsimp [piecewiseLinearOutput]
  by_cases h1 : a ≤ y₁ <;> by_cases h2 : a ≤ y₂
  · simp only [h1, h2, ↓reduceIte]; exact hsec y₂ y₁ h2 hy
  · simp only [h1, h2, ↓reduceIte]
    have hsec' := hsec a y₁ le_rfl h1
    rw [perCapitaOutput_apply, perCapitaOutput_apply] at hsec'
    linarith
  · exact absurd (h2.trans hy) h1
  · simp only [h1, h2, ↓reduceIte]; linarith

/-- Shared comparison lemma for Solow-type ODEs `u₁' = f(u₁) - q₁(t) * u₁ - c₁(t)` and
`u₂' = f(u₂) - q₂(t) * u₂` with `q₂(t) ≤ q₁(t)` and `0 ≤ c₁(t)`. -/
theorem solow_type_ode_comparison {P : NeoclassicalProduction} {t₀ : ℝ}
    {u₁ u₂ q₁ q₂ c₁ : ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Ici t₀)) (hu₂ : ContinuousOn u₂ (Ici t₀))
    (hu₁_pos : ∀ t ∈ Ici t₀, 0 < u₁ t) (hu₂_pos : ∀ t ∈ Ici t₀, 0 < u₂ t)
    (hq₁ : ContinuousOn q₁ (Ici t₀)) (hc₁ : ∀ t ∈ Ici t₀, 0 ≤ c₁ t)
    (hu₁' : ∀ t ∈ Ioi t₀, HasDerivAt u₁ (perCapitaOutput P (u₁ t) - q₁ t * u₁ t - c₁ t) t)
    (hu₂' : ∀ t ∈ Ioi t₀, HasDerivAt u₂ (perCapitaOutput P (u₂ t) - q₂ t * u₂ t) t)
    (hq_le : ∀ t ∈ Ioi t₀, q₂ t ≤ q₁ t) (hinit : u₁ t₀ ≤ u₂ t₀) :
    ∀ t ≥ t₀, u₁ t ≤ u₂ t := by
  refine ode_comparison_le_Ici_local hu₁ hu₂ (fun T hT ↦ ?_) hinit
  have hm_cont : ContinuousOn (fun s ↦ min (u₁ s) (u₂ s)) (Icc t₀ T) :=
    continuous_min.comp_continuousOn
      ((hu₁.mono Icc_subset_Ici_self).prodMk (hu₂.mono Icc_subset_Ici_self))
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨t₀, left_mem_Icc.mpr hT.le⟩ hm_cont
  let a := min (u₁ s₀) (u₂ s₀)
  have ha_pos : 0 < a := lt_min (hu₁_pos s₀ hs₀_mem.1) (hu₂_pos s₀ hs₀_mem.1)
  obtain ⟨s₁, _, hs₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, left_mem_Icc.mpr hT.le⟩ (hq₁.neg.mono Icc_subset_Ici_self)
  let M_q := max (-q₁ s₁) 0
  have hMq_nonneg : 0 ≤ M_q := le_max_right _ _
  refine ⟨fun s y ↦ piecewiseLinearOutput P a y - q₁ s * max y 0 - c₁ s,
    fun s y ↦ piecewiseLinearOutput P a y - q₂ s * max y 0,
    deriv (perCapitaOutput P) a + M_q,
    add_nonneg (deriv_perCapitaOutput_pos P ha_pos).le hMq_nonneg, ?_, ?_, ?_, ?_⟩
  · intro s hs; refine (hu₁' s hs.1).congr_deriv ?_; dsimp only
    rw [← piecewiseLinearOutput_eq_of_le P ((hs₀_min (Ioo_subset_Icc_self hs)).trans
      (min_le_left _ _)), max_eq_left (hu₁_pos s hs.1.le).le]
  · intro s hs; refine (hu₂' s hs.1).congr_deriv ?_; dsimp only
    rw [← piecewiseLinearOutput_eq_of_le P ((hs₀_min (Ioo_subset_Icc_self hs)).trans
      (min_le_right _ _)), max_eq_left (hu₂_pos s hs.1.le).le]
  · intro s hs y
    linarith [mul_le_mul_of_nonneg_right (hq_le s hs.1) (le_max_right y 0), hc₁ s hs.1.le]
  · intro s hs y₁ y₂ hy
    have hg_sub := piecewiseLinearOutput_upperLip P ha_pos y₁ y₂ hy
    have hmax_nonneg : 0 ≤ max y₁ 0 - max y₂ 0 := sub_nonneg.mpr (max_le_max hy le_rfl)
    have hmax_le : max y₁ 0 - max y₂ 0 ≤ y₁ - y₂ := by
      rcases le_total 0 y₁ with h1 | h1
      · rw [max_eq_left h1]; exact sub_le_sub_left (le_max_left y₂ 0) y₁
      · rw [max_eq_right h1]; linarith [le_max_right y₂ 0]
    have hq_sub : -q₁ s * (max y₁ 0 - max y₂ 0) ≤ M_q * (y₁ - y₂) :=
      (mul_le_mul_of_nonneg_right ((hs₁_max (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
        hmax_nonneg).trans (mul_le_mul_of_nonneg_left hmax_le hMq_nonneg)
    linarith

/-- **Upper capital comparison (`k(t) ≤ k²(t)`)**: any Ramsey–Allee trajectory `k(t)` is
bounded above on `[t₀, ∞)` by `k²(t)` with the same `L(t)` whenever `k(t₀) ≤ k²(t₀)`. -/
theorem capital_le_solowUpper {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k c k₂ L : ℝ → ℝ} {t₀ : ℝ}
    (hram : IsRamseyAlleeSolOn P R A k c L t₀) (hsol : IsSolowAlleeSolOn P R A k₂ L t₀)
    (hinit : k t₀ ≤ k₂ t₀) : ∀ t ≥ t₀, k t ≤ k₂ t := by
  rcases (isRamseyAlleeSolOn_iff P R A k c L t₀).mp hram with
    ⟨hL, hkC, _, hk_pos, hc_nonneg, hk', _⟩
  rcases (isSolowAlleeSolOn_iff P R A k₂ L t₀).mp hsol with ⟨_, hk₂C, hk₂_pos, hk₂'⟩
  have hqC : ContinuousOn (fun t ↦ R.δ + alleeGrowthRate A (L t)) (Ici t₀) :=
    continuousOn_const.add (continuousOn_alleeGrowthRate hL)
  exact solow_type_ode_comparison hkC hk₂C hk_pos hk₂_pos hqC hc_nonneg hk' hk₂'
    (fun _ _ ↦ le_rfl) hinit

/-- Comparison of `k²(t)` against a constant-growth-rate Solow–Swan trajectory `k_ν(t)` when
`ν ≤ alleeGrowthRate A (L t)` on `[t₀, ∞)`. -/
theorem solowAllee_le_constSolow {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k₂ L k_nu : ℝ → ℝ} {ν t₀ : ℝ}
    (hsol : IsSolowAlleeSolOn P R A k₂ L t₀) (hconst : IsConstSolowSolOn P R ν k_nu t₀)
    (hnu : ∀ t ≥ t₀, ν ≤ alleeGrowthRate A (L t)) (hinit : k₂ t₀ ≤ k_nu t₀) :
    ∀ t ≥ t₀, k₂ t ≤ k_nu t := by
  rcases (isSolowAlleeSolOn_iff P R A k₂ L t₀).mp hsol with ⟨hL, hk₂C, hk₂_pos, hk₂'⟩
  rcases (isConstSolowSolOn_iff P R ν k_nu t₀).mp hconst with ⟨hknuC, hknu_pos, hknu'⟩
  have hqC : ContinuousOn (fun t ↦ R.δ + alleeGrowthRate A (L t)) (Ici t₀) :=
    continuousOn_const.add (continuousOn_alleeGrowthRate hL)
  exact solow_type_ode_comparison hk₂C hknuC hk₂_pos hknu_pos hqC (fun _ _ ↦ le_rfl)
    (fun t ht ↦ by simpa only [sub_zero] using hk₂' t ht) hknu'
    (fun t ht ↦ add_le_add_right (hnu t ht.le) R.δ) hinit

/-- **Lower capital comparison (`k¹(t) ≤ k(t)`)**: `k¹(t) ≤ k(t)` on `[t₀, ∞)` whenever
`k¹(t₀) ≤ k(t₀)` and `c(t) ≤ f(k(t))`. -/
theorem lowerCap_le_capital {P : NeoclassicalProduction} {R : RamseyParams} {A : AlleeParams}
    {k₁ k c L : ℝ → ℝ} {t₀ : ℝ}
    (hlow : IsLowerCapSolOn R A k₁ L t₀) (hram : IsRamseyAlleeSolOn P R A k c L t₀)
    (hinv : ∀ t ∈ Ici t₀, c t ≤ perCapitaOutput P (k t)) (hinit : k₁ t₀ ≤ k t₀) :
    ∀ t ≥ t₀, k₁ t ≤ k t := by
  rcases (isLowerCapSolOn_iff R A k₁ L t₀).mp hlow with ⟨hL, hk₁C, _, hk₁'⟩
  rcases (isRamseyAlleeSolOn_iff P R A k c L t₀).mp hram with ⟨_, hkC, _, _, _, hk', _⟩
  have hqC : ContinuousOn (fun t ↦ -(R.δ + alleeGrowthRate A (L t))) (Ici t₀) :=
    (continuousOn_const.add (continuousOn_alleeGrowthRate hL)).neg
  refine ode_comparison_le_Ici
    (φ₁ := fun t y ↦ -(R.δ + alleeGrowthRate A (L t)) * y)
    (φ₂ := fun t y ↦ (perCapitaOutput P (k t) - c t) - (R.δ + alleeGrowthRate A (L t)) * y)
    hk₁C hkC hk₁' (fun t ht ↦ (hk' t ht).congr_deriv (by ring))
    (fun t ht y ↦ by linarith [hinv t ht.le]) (fun T hT ↦ ?_) hinit
  obtain ⟨s₁, _, hs₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, left_mem_Icc.mpr hT.le⟩ (hqC.mono Icc_subset_Ici_self)
  refine ⟨max (-(R.δ + alleeGrowthRate A (L s₁))) 0, le_max_right _ _, fun t ht y₁ y₂ hy ↦ ?_⟩
  have hcoeff : -(R.δ + alleeGrowthRate A (L t)) ≤ max (-(R.δ + alleeGrowthRate A (L s₁))) 0 :=
    (hs₁_max (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
  linarith [mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hy)]

/-! ## Section 3.1.1: Convergence and Regime Upper Bounds for `k²(t)` -/

/-- Global asymptotic stability of `k*_{n_∞}` for `k²(t)` when `n(t) → n_inf` and an equilibrium
`f(k) / k = δ + n_inf` exists on `(0, ∞)`. -/
theorem solowAllee_tendsto_steadyState_of_exists {P : NeoclassicalProduction}
    {R : RamseyParams} {A : AlleeParams} {k₂ L : ℝ → ℝ} {t₀ n_inf : ℝ}
    (hsol : IsSolowAlleeSolOn P R A k₂ L t₀)
    (htend : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 n_inf))
    (hex : ∃ k > 0, perCapitaOutput P k / k = R.δ + n_inf) :
    Tendsto k₂ atTop (𝓝 (solowSteadyState P R.δ n_inf)) := by
  rcases (isSolowAlleeSolOn_iff P R A k₂ L t₀).mp hsol with ⟨_, hk₂C, hk₂_pos, hk₂'⟩
  let kStar := solowSteadyState P R.δ n_inf
  obtain ⟨hkStar_pos, hkStar_eq⟩ := solowSteadyState_spec_of_exists P hex
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε₁ := min (ε / 2) (kStar / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) (half_pos hkStar_pos)
  let k_lo := kStar - ε₁; let k_hi := kStar + ε₁
  have hk_lo_pos : 0 < k_lo := by linarith [min_le_right (ε / 2) (kStar / 2)]
  have hk_hi_pos : 0 < k_hi := hkStar_pos.trans (lt_add_of_pos_right kStar hε₁_pos)
  let η₁ := (R.δ + n_inf) - perCapitaOutput P k_hi / k_hi
  let η₂ := perCapitaOutput P k_lo / k_lo - (R.δ + n_inf)
  have hη₁_pos : 0 < η₁ := sub_pos.mpr
    (hkStar_eq ▸ strictAntiOn_perCapitaOutput_div P hkStar_pos hk_hi_pos (by linarith))
  have hη₂_pos : 0 < η₂ := sub_pos.mpr
    (hkStar_eq ▸ strictAntiOn_perCapitaOutput_div P hk_lo_pos hkStar_pos (by linarith))
  let η := min (η₁ / 2) (η₂ / 2)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend η (lt_min (half_pos hη₁_pos) (half_pos hη₂_pos))
  let T₁ := max t₀ T₀
  have hT₁_ge_t0 : t₀ ≤ T₁ := le_max_left _ _
  have hn_band : ∀ t ≥ T₁, n_inf - η ≤ alleeGrowthRate A (L t) ∧
      alleeGrowthRate A (L t) ≤ n_inf + η := fun t ht ↦ by
    have hmem := hT₀ t (le_trans (le_max_right _ _) ht)
    rw [Real.dist_eq, abs_lt] at hmem; exact ⟨by linarith, by linarith⟩
  have hη₁_sub : 0 < η₁ - η := by linarith [min_le_left (η₁ / 2) (η₂ / 2)]
  have hη₂_sub : 0 < η₂ - η := by linarith [min_le_right (η₁ / 2) (η₂ / 2)]
  let c_hi := (η₁ - η) * k_hi
  have hc_hi_pos : 0 < c_hi := mul_pos hη₁_sub hk_hi_pos
  have hderiv_above_hi : ∀ t ≥ T₁, ∀ y ≥ k_hi,
      perCapitaOutput P y - (R.δ + alleeGrowthRate A (L t)) * y ≤ -c_hi := fun t ht y hy ↦ by
    have hy_pos : 0 < y := hk_hi_pos.trans_le hy
    have hdiv_le := (strictAntiOn_perCapitaOutput_div P).antitoneOn hk_hi_pos hy_pos hy
    have hfy_le : perCapitaOutput P y ≤ (R.δ + n_inf - η₁) * y := (div_le_iff₀ hy_pos).mp (by
      change perCapitaOutput P y / y ≤
        R.δ + n_inf - (R.δ + n_inf - perCapitaOutput P k_hi / k_hi)
      linarith)
    have hprod_ge : (R.δ + n_inf - η) * y ≤ (R.δ + alleeGrowthRate A (L t)) * y :=
      mul_le_mul_of_nonneg_right (by linarith [(hn_band t ht).1]) hy_pos.le
    linarith [mul_le_mul_of_nonneg_left hy hη₁_sub.le]
  obtain ⟨s₁, hs₁_ge, hs₁_le⟩ := exists_le_of_deriv_le_neg_const
    (hk₂C.mono fun x hx ↦ hT₁_ge_t0.trans hx)
    (fun x hx ↦ hk₂' x (hT₁_ge_t0.trans_lt hx)) hc_hi_pos
    (fun s hs hgt ↦ hderiv_above_hi s hs (k₂ s) hgt.le)
  have hk₂_le_hi : ∀ t ≥ s₁, k₂ t ≤ k_hi := le_const_of_deriv_nonpos_above
    (hk₂C.mono fun x hx ↦ (hT₁_ge_t0.trans hs₁_ge).trans hx)
    (fun x hx ↦ hk₂' x ((hT₁_ge_t0.trans hs₁_ge).trans_lt hx)) hs₁_le
    (fun x hx hgt ↦ (hderiv_above_hi x (hs₁_ge.trans hx.le) (k₂ x) hgt.le).trans
      (neg_nonpos.mpr hc_hi_pos.le))
  let k_min := min (k₂ T₁) k_lo
  have hk_min_pos : 0 < k_min := lt_min (hk₂_pos T₁ hT₁_ge_t0) hk_lo_pos
  have hderiv_below_lo : ∀ t ≥ T₁, ∀ y : ℝ, 0 < y → y ≤ k_lo →
      (η₂ - η) * y ≤ perCapitaOutput P y - (R.δ + alleeGrowthRate A (L t)) * y :=
    fun t ht y hy_pos hy_le ↦ by
      have hdiv_ge := (strictAntiOn_perCapitaOutput_div P).antitoneOn hy_pos hk_lo_pos hy_le
      have hfy_ge : (R.δ + n_inf + η₂) * y ≤ perCapitaOutput P y := (le_div_iff₀ hy_pos).mp (by
        change R.δ + n_inf + (perCapitaOutput P k_lo / k_lo - (R.δ + n_inf)) ≤
          perCapitaOutput P y / y
        linarith)
      have hprod_le : (R.δ + alleeGrowthRate A (L t)) * y ≤ (R.δ + n_inf + η) * y :=
        mul_le_mul_of_nonneg_right (by linarith [(hn_band t ht).2]) hy_pos.le
      linarith
  have hk₂_ge_min : ∀ t ≥ T₁, k_min ≤ k₂ t := const_le_of_deriv_nonneg_above
    (hk₂C.mono fun x hx ↦ hT₁_ge_t0.trans hx)
    (fun x hx ↦ hk₂' x (hT₁_ge_t0.trans_lt hx)) (min_le_left _ _)
    (fun x hx hlt ↦ (mul_nonneg hη₂_sub.le (hk₂_pos x (hT₁_ge_t0.trans hx.le)).le).trans
      (hderiv_below_lo x hx.le (k₂ x) (hk₂_pos x (hT₁_ge_t0.trans hx.le))
        (hlt.le.trans (min_le_right _ _))))
  obtain ⟨s₂, hs₂_ge, hs₂_ge_lo⟩ := exists_ge_of_deriv_ge_pos_const
    (hk₂C.mono fun x hx ↦ hT₁_ge_t0.trans hx)
    (fun x hx ↦ hk₂' x (hT₁_ge_t0.trans_lt hx)) (mul_pos hη₂_sub hk_min_pos)
    (fun s hs hlt ↦ (mul_le_mul_of_nonneg_left (hk₂_ge_min s hs) hη₂_sub.le).trans
      (hderiv_below_lo s hs (k₂ s) (hk₂_pos s (hT₁_ge_t0.trans hs)) hlt.le))
  have hk₂_ge_lo : ∀ t ≥ s₂, k_lo ≤ k₂ t := const_le_of_deriv_nonneg_above
    (hk₂C.mono fun x hx ↦ (hT₁_ge_t0.trans hs₂_ge).trans hx)
    (fun x hx ↦ hk₂' x ((hT₁_ge_t0.trans hs₂_ge).trans_lt hx)) hs₂_ge_lo
    (fun x hx hlt ↦ (mul_nonneg hη₂_sub.le
      (hk₂_pos x ((hT₁_ge_t0.trans hs₂_ge).trans hx.le)).le).trans
      (hderiv_below_lo x (hs₂_ge.trans hx.le) (k₂ x)
        (hk₂_pos x ((hT₁_ge_t0.trans hs₂_ge).trans hx.le)) hlt.le))
  refine ⟨max s₁ s₂, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hk₂_ge_lo t (le_trans (le_max_right _ _) ht),
    min_le_left (ε / 2) (kStar / 2)],
    by linarith [hk₂_le_hi t (le_trans (le_max_left _ _) ht), min_le_left (ε / 2) (kStar / 2)]⟩

/-- Under Inada conditions and `0 < δ + n_∞`, any Solow–Allee trajectory `k²(t)` converges to
`solowSteadyState P R.δ n_inf` as `t → ∞`. -/
theorem solowAllee_tendsto_steadyState {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} {k₂ L : ℝ → ℝ} {t₀ n_inf : ℝ}
    (hsol : IsSolowAlleeSolOn P R A k₂ L t₀)
    (htend : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 n_inf))
    (hpos : 0 < R.δ + n_inf) :
    Tendsto k₂ atTop (𝓝 (solowSteadyState P R.δ n_inf)) :=
  solowAllee_tendsto_steadyState_of_exists hsol htend
    (existsUnique_solowSteadyState P hIn hpos).exists

/-- **Sub-threshold regime (`L₀ ∈ (0, N)`)**: under `δ > r` and Inada conditions, `k²(t) → k*_{-r}`
and `k²(t) ≤ k_{-r}(t)` when `k²(t₀) ≤ k_{-r}(t₀)`. -/
theorem solowAllee_regime_one {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} (hdr : A.r < R.δ)
    {k₂ L k_neg_r : ℝ → ℝ} {t₀ : ℝ}
    (hsol : IsSolowAlleeSolOn P R A k₂ L t₀) (h0_lt : L t₀ < A.N)
    (hconst : IsConstSolowSolOn P R (-A.r) k_neg_r t₀) (hinit : k₂ t₀ ≤ k_neg_r t₀) :
    Tendsto k₂ atTop (𝓝 (solowSteadyState P R.δ (-A.r))) ∧ (∀ t ≥ t₀, k₂ t ≤ k_neg_r t) := by
  have hL : IsAlleePopulationOn A L t₀ := ((isSolowAlleeSolOn_iff P R A k₂ L t₀).mp hsol).1
  obtain ⟨hn_bounds, _, _, hn_tend⟩ := alleeGrowthRate_of_lt_N hL h0_lt
  exact ⟨solowAllee_tendsto_steadyState hIn hsol hn_tend (by linarith),
    solowAllee_le_constSolow hsol hconst (fun t ht ↦ (hn_bounds t ht).1.le) hinit⟩

/-- **Intermediate regime (`L₀ ∈ (N, M)`)**: under Inada conditions, `k²(t) → k*_0` and
`k²(t) ≤ k_0(t)` when `k²(t₀) ≤ k_0(t₀)`. -/
theorem solowAllee_regime_two {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} {k₂ L k_zero : ℝ → ℝ} {t₀ : ℝ}
    (hsol : IsSolowAlleeSolOn P R A k₂ L t₀) (h0_gt : A.N < L t₀) (h0_lt : L t₀ < A.M)
    (hconst : IsConstSolowSolOn P R 0 k_zero t₀) (hinit : k₂ t₀ ≤ k_zero t₀) :
    Tendsto k₂ atTop (𝓝 (solowSteadyState P R.δ 0)) ∧ (∀ t ≥ t₀, k₂ t ≤ k_zero t) := by
  have hL : IsAlleePopulationOn A L t₀ := ((isSolowAlleeSolOn_iff P R A k₂ L t₀).mp hsol).1
  have hn_tend : Tendsto (fun t ↦ alleeGrowthRate A (L t)) atTop (𝓝 0) := by
    rcases le_or_gt (L t₀) ((A.N + A.M) / 2) with hm | hm
    · exact (alleeGrowthRate_of_N_lt_le_midpoint hL h0_gt hm).2.2
    · exact (alleeGrowthRate_of_midpoint_lt_lt_M hL hm h0_lt).2.2
  exact ⟨solowAllee_tendsto_steadyState hIn hsol hn_tend (by linarith [R.δ_pos]),
    solowAllee_le_constSolow hsol hconst
      (fun t ht ↦ (alleeGrowthRate_pos_of_Ioo (alleePopulation_gt_N_of_gt hL h0_gt t ht)
        (alleePopulation_lt_M_of_lt hL h0_lt t ht)).le) hinit⟩

/-- **Super-carrying-capacity regime (`L₀ ∈ (M, ∞)`)**: under Inada conditions, `k²(t) → k*_0`
and `k²(t) ≤ k_{n(t₀)}(t)` when `k²(t₀) ≤ k_{n(t₀)}(t₀)`. -/
theorem solowAllee_regime_three {P : NeoclassicalProduction} (hIn : HasInadaConditions P)
    {R : RamseyParams} {A : AlleeParams} {k₂ L k_nt0 : ℝ → ℝ} {t₀ : ℝ}
    (hsol : IsSolowAlleeSolOn P R A k₂ L t₀) (h0_gt : A.M < L t₀)
    (hconst : IsConstSolowSolOn P R (alleeGrowthRate A (L t₀)) k_nt0 t₀)
    (hinit : k₂ t₀ ≤ k_nt0 t₀) :
    Tendsto k₂ atTop (𝓝 (solowSteadyState P R.δ 0)) ∧ (∀ t ≥ t₀, k₂ t ≤ k_nt0 t) := by
  have hL : IsAlleePopulationOn A L t₀ := ((isSolowAlleeSolOn_iff P R A k₂ L t₀).mp hsol).1
  obtain ⟨_, _, hn_mono, hn_tend⟩ := alleeGrowthRate_of_M_lt hL h0_gt
  have hnu : ∀ t ≥ t₀, alleeGrowthRate A (L t₀) ≤ alleeGrowthRate A (L t) := fun t ht ↦
    (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hn_mono le_rfl ht h).le)
  exact ⟨solowAllee_tendsto_steadyState hIn hsol hn_tend (by linarith [R.δ_pos]),
    solowAllee_le_constSolow hsol hconst hnu hinit⟩

/-- **Solow–Allee instability below the Allee threshold when `δ ≤ r`**: if `δ ≤ r` and
`L(t₀) < N`, then any Solow–Allee trajectory `k²(t)` diverges to `+∞` as `t → ∞`. -/
theorem solowAllee_tendsto_atTop_of_le {P : NeoclassicalProduction}
    {R : RamseyParams} {A : AlleeParams} (hdr : R.δ ≤ A.r) {k₂ L : ℝ → ℝ} {t₀ : ℝ}
    (hsol : IsSolowAlleeSolOn P R A k₂ L t₀) (h0_lt : L t₀ < A.N) :
    Tendsto k₂ atTop atTop := by
  rcases (isSolowAlleeSolOn_iff P R A k₂ L t₀).mp hsol with ⟨hL, hk₂C, hk₂_pos, hk₂'⟩
  rcases (isAlleePopulationOn_iff A L t₀).mp hL with ⟨hLC, hL', hL_pos⟩
  obtain ⟨hn_bounds, _, hn_anti, hn_tend⟩ := alleeGrowthRate_of_lt_N hL h0_lt
  have hL_ltN := alleePopulation_lt_N_of_lt hL h0_lt
  let n : ℝ → ℝ := fun τ ↦ alleeGrowthRate A (L τ)
  let E : ℝ → ℝ := fun t ↦ Real.exp (∫ τ in t₀..t, (R.δ + n τ))
  let w : ℝ → ℝ := fun t ↦ k₂ t * E t
  have hqC : ContinuousOn (fun τ ↦ R.δ + n τ) (Ici t₀) :=
    continuousOn_const.add (continuousOn_alleeGrowthRate hL)
  have hE_pos : ∀ t : ℝ, 0 < E t := fun t ↦ Real.exp_pos _
  have hE_deriv : ∀ t > t₀, HasDerivAt E ((R.δ + n t) * E t) t := fun t ht ↦ by
    have hInt : IntervalIntegrable (fun τ ↦ R.δ + n τ) volume t₀ t :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.le]; exact hqC.mono Icc_subset_Ici_self)
    have hq_Ioi := hqC.mono fun _ (hx : _ ∈ Ioi t₀) ↦ hx.le
    exact (intervalIntegral.integral_hasDerivAt_right hInt
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hq_Ioi t ht)
      (hq_Ioi.continuousAt (Ioi_mem_nhds ht))).exp.congr_deriv (by ring)
  have hwC : ContinuousOn w (Ici t₀) := hk₂C.mul fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
    · have hcont : ContinuousOn (fun τ ↦ R.δ + n (max τ t₀)) (Icc (t₀ - 1) (t₀ + 1)) :=
        hqC.comp (continuous_id.max continuous_const).continuousOn fun _ _ ↦ le_max_right _ _
      have hInt : IntervalIntegrable (fun τ ↦ R.δ + n (max τ t₀)) volume (t₀ - 1) (t₀ + 1) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hcont.integrableOn_Icc
      have hprim := intervalIntegral.continuousOn_primitive_interval' hInt
        (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩ :
          t₀ ∈ uIcc (t₀ - 1) (t₀ + 1))
      rw [uIcc_of_le (by linarith)] at hprim
      refine ((Real.continuous_exp.comp_continuousOn hprim).continuousAt
        (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun τ (hτ : t₀ ≤ τ) ↦ ?_) (by simp [E])
      dsimp [E]; congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hτ] at hs; rw [max_eq_left hs.1]
    · exact (hE_deriv t hgt).continuousAt.continuousWithinAt
  have hw_deriv : ∀ t > t₀, HasDerivAt w (E t * perCapitaOutput P (k₂ t)) t := fun t ht ↦
    ((hk₂' t ht).mul (hE_deriv t ht)).congr_deriv (by ring)
  have hw_mono : MonotoneOn w (Ici t₀) := monotoneOn_of_deriv_nonneg (convex_Ici t₀) hwC
    (fun t ht ↦ (hw_deriv t (by rwa [interior_Ici] at ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hw_deriv t ht).deriv]
      exact mul_nonneg (hE_pos t).le (perCapitaOutput_pos P (hk₂_pos t ht.le)).le
  have hw_ge0 : ∀ t ≥ t₀, k₂ t₀ ≤ w t := fun t ht ↦ by
    have h0 : w t₀ = k₂ t₀ := by simp [w, E]
    simpa [h0] using hw_mono self_mem_Ici ht ht
  let ν₀ := -n t₀
  have hν₀_pos : 0 < ν₀ := neg_pos.mpr (hn_bounds t₀ le_rfl).2
  have hL_decay : ∀ t ≥ t₀, L t ≤ L t₀ * Real.exp (-ν₀ * (t - t₀)) := fun t ht ↦ by
    have hle := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht
      (hLC.mono Icc_subset_Ici_self) continuousOn_const intervalIntegrable_const
      (fun s hs ↦ hL' s hs.1) fun s hs ↦ by
        have h1 := mul_le_mul_of_nonneg_left
          (hn_anti self_mem_Ici hs.1.le hs.1).le (hL_pos s hs.1.le).le
        have h2 : n t₀ = -ν₀ := (neg_neg _).symm
        change L s * n s ≤ -ν₀ * L s; rw [← h2, mul_comm _ (L s)]; exact h1
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀) (-ν₀)] using hle
  have hM_pos : 0 < A.M := A.N_pos.trans A.N_lt_M
  let C : ℝ := A.r * L t₀ * (A.M + A.N) / (A.M * A.N)
  have hC_pos : 0 < C := div_pos
    (mul_pos (mul_pos A.r_pos (hL_pos t₀ le_rfl)) (add_pos hM_pos A.N_pos)) (mul_pos hM_pos A.N_pos)
  have hn_add_le : ∀ t ≥ t₀, n t + A.r ≤ C * Real.exp (-ν₀ * (t - t₀)) := fun t ht ↦ by
    have hadd : n t + A.r = A.r * L t * (A.M + A.N - L t) / (A.M * A.N) := by
      change A.r * (1 - L t / A.M) * (L t / A.N - 1) + A.r = _
      field_simp [hM_pos.ne', A.N_pos.ne']; ring
    have h1 : A.r * L t * (A.M + A.N - L t) ≤
        A.r * (L t₀ * Real.exp (-ν₀ * (t - t₀))) * (A.M + A.N) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hL_decay t ht) A.r_pos.le)
        (by linarith [hL_pos t ht]) (by linarith [hL_ltN t ht, A.N_lt_M])
        (mul_nonneg A.r_pos.le (mul_nonneg (hL_pos t₀ le_rfl).le (Real.exp_pos _).le))
    rw [hadd]
    exact (div_le_div_of_nonneg_right h1 (mul_pos hM_pos A.N_pos).le).trans_eq (by dsimp [C]; ring)
  let M_E : ℝ := Real.exp (C / ν₀)
  have hME_pos : 0 < M_E := Real.exp_pos _
  have hE_le : ∀ t ≥ t₀, E t ≤ M_E := fun t ht ↦ Real.exp_le_exp.mpr <| by
    have hqInt : IntervalIntegrable (fun τ ↦ R.δ + n τ) volume t₀ t :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hqC.mono Icc_subset_Ici_self)
    have hexpInt : IntervalIntegrable (fun τ ↦ C * Real.exp (-ν₀ * (τ - t₀))) volume t₀ t :=
      Continuous.intervalIntegrable (by fun_prop) t₀ t
    have hmono := intervalIntegral.integral_mono_on ht hqInt hexpInt fun τ hτ ↦ by
      linarith [hn_add_le τ hτ.1]
    have hint_eval : (∫ τ in t₀..t, C * Real.exp (-ν₀ * (τ - t₀))) =
        (C / ν₀) * (1 - Real.exp (-ν₀ * (t - t₀))) := by
      have hd : ∀ τ ∈ uIcc t₀ t, HasDerivAt (fun s ↦ -(C / ν₀) * Real.exp (-ν₀ * (s - t₀)))
          (C * Real.exp (-ν₀ * (τ - t₀))) τ := fun τ _ ↦
        ((((hasDerivAt_id τ).sub_const t₀).const_mul (-ν₀)).exp.const_mul
          (-(C / ν₀))).congr_deriv (by simp; field_simp [hν₀_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hexpInt]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; ring
    rw [hint_eval] at hmono
    have hpos_exp := Real.exp_pos (-ν₀ * (t - t₀))
    exact hmono.trans (by nlinarith [div_pos hC_pos hν₀_pos])
  rcases lt_or_eq_of_le hdr with hlt | heq
  · have hE_tend : Tendsto E atTop (𝓝 0) := by
      let γ := (A.r - R.δ) / 2
      have hγ_pos : 0 < γ := half_pos (sub_pos.mpr hlt)
      obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hn_tend γ hγ_pos
      let T := max t₀ T₀
      have ht₀T : t₀ ≤ T := le_max_left _ _
      have hrate_le : ∀ τ ≥ T, R.δ + n τ ≤ -γ := fun τ hτ ↦ by
        have hmem := hT₀ τ (le_trans (le_max_right _ _) hτ); rw [Real.dist_eq] at hmem
        have hlt_n : n τ < -A.r + γ := by linarith [(abs_lt.mp hmem).2]
        have hγ_eq : -A.r + γ ≤ -R.δ - γ := by dsimp [γ]; linarith
        linarith
      let I₀ := ∫ τ in t₀..T, (R.δ + n τ)
      have hbound : ∀ t ≥ T, E t ≤ Real.exp I₀ * Real.exp (-γ * (t - T)) := fun t ht ↦ by
        have hInt0T : IntervalIntegrable (fun τ ↦ R.δ + n τ) volume t₀ T :=
          ContinuousOn.intervalIntegrable
            (by rw [uIcc_of_le ht₀T]; exact hqC.mono Icc_subset_Ici_self)
        have hIntTt : IntervalIntegrable (fun τ ↦ R.δ + n τ) volume T t :=
          ContinuousOn.intervalIntegrable
            (by rw [uIcc_of_le ht]; exact hqC.mono fun x hx ↦ ht₀T.trans hx.1)
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals hInt0T hIntTt).symm
        have h1 := intervalIntegral.integral_mono_on ht hIntTt intervalIntegrable_const
          fun τ hτ ↦ hrate_le τ hτ.1
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - T) (-γ)] at h1
        dsimp [E]; rw [hsplit, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using (tendsto_exp_neg_mul_sub hγ_pos T).const_mul (Real.exp I₀))
        ((eventually_ge_atTop T).mono fun t _ ↦ (hE_pos t).le)
        ((eventually_ge_atTop T).mono hbound)
    have hE_inv : Tendsto (fun t ↦ (E t)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hE_tend, Eventually.of_forall hE_pos⟩)
    have hk_lb : ∀ t ≥ t₀, k₂ t₀ * (E t)⁻¹ ≤ k₂ t := fun t ht ↦ by
      have h1 := mul_le_mul_of_nonneg_right (hw_ge0 t ht) (inv_pos.mpr (hE_pos t)).le
      have h2 : w t * (E t)⁻¹ = k₂ t := by
        dsimp [w]; rw [mul_assoc, mul_inv_cancel₀ (hE_pos t).ne', mul_one]
      linarith
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop t₀).mono hk_lb)
      (hE_inv.const_mul_atTop (hk₂_pos t₀ le_rfl))
  · have hE_ge1 : ∀ t ≥ t₀, 1 ≤ E t := fun t ht ↦ Real.one_le_exp <| by
      have hqInt : IntervalIntegrable (fun τ ↦ R.δ + n τ) volume t₀ t :=
        ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hqC.mono Icc_subset_Ici_self)
      simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on ht
        intervalIntegrable_const hqInt fun τ hτ ↦ (by linarith [(hn_bounds τ hτ.1).1] : 0 ≤
          R.δ + n τ)
    let k_min := k₂ t₀ / M_E
    have hk_min_pos : 0 < k_min := div_pos (hk₂_pos t₀ le_rfl) hME_pos
    have hk_ge_min : ∀ t ≥ t₀, k_min ≤ k₂ t := fun t ht ↦ (div_le_iff₀ hME_pos).mpr
      ((hw_ge0 t ht).trans (mul_le_mul_of_nonneg_left (hE_le t ht) (hk₂_pos t ht).le))
    let c₀ := perCapitaOutput P k_min
    have hc₀_pos : 0 < c₀ := perCapitaOutput_pos P hk_min_pos
    have hw_lin : ∀ t ≥ t₀, k₂ t₀ + c₀ * (t - t₀) ≤ w t := fun t ht ↦ by
      let g : ℝ → ℝ := fun s ↦ w s - (k₂ t₀ + c₀ * (s - t₀))
      have hgC : ContinuousOn g (Ici t₀) := hwC.sub (by fun_prop)
      have hg_deriv : ∀ s ∈ Ioi t₀, HasDerivAt g (E s * perCapitaOutput P (k₂ s) - c₀) s :=
        fun s hs ↦ (hw_deriv s hs).sub
          (by simpa using ((hasDerivAt_id s).sub_const t₀).const_mul c₀ |>.const_add (k₂ t₀))
      have hg_mono : MonotoneOn g (Ici t₀) := monotoneOn_of_deriv_nonneg (convex_Ici t₀) hgC
        (fun s hs ↦
          (hg_deriv s (by rwa [interior_Ici] at hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hg_deriv s hs).deriv]
          have hf_ge := (strictMonoOn_perCapitaOutput P).monotoneOn
            hk_min_pos.le (hk₂_pos s hs.le).le (hk_ge_min s hs.le)
          linarith [mul_le_mul (hE_ge1 s hs.le) hf_ge hc₀_pos.le (hE_pos s).le]
      have hge := hg_mono self_mem_Ici ht ht
      simp only [g, w, E, sub_self, intervalIntegral.integral_same, Real.exp_zero, mul_one,
        mul_zero, add_zero] at hge
      linarith
    have hw_tend : Tendsto w atTop atTop :=
      tendsto_atTop_mono' atTop ((eventually_ge_atTop t₀).mono hw_lin)
        (tendsto_const_nhds.add_atTop ((tendsto_atTop_add_const_right atTop (-t₀)
          tendsto_id).const_mul_atTop hc₀_pos))
    exact tendsto_atTop_mono' atTop
      ((eventually_ge_atTop t₀).mono fun t ht ↦ (div_le_iff₀ hME_pos).mpr
        (mul_le_mul_of_nonneg_left (hE_le t ht) (hk₂_pos t ht).le))
      (hw_tend.atTop_div_const hME_pos)

/-- **Solow–Allee sub-threshold stability characterization (`L(t₀) < N`)**: under Inada
conditions, `k²(t)` converges to `k*_{-r}` as `t → ∞` if and only if `δ > r`. -/
theorem solowAllee_stability_iff_r_lt_delta {P : NeoclassicalProduction}
    (hIn : HasInadaConditions P) {R : RamseyParams} {A : AlleeParams}
    {k₂ L : ℝ → ℝ} {t₀ : ℝ}
    (hsol : IsSolowAlleeSolOn P R A k₂ L t₀) (h0_lt : L t₀ < A.N) :
    Tendsto k₂ atTop (𝓝 (solowSteadyState P R.δ (-A.r))) ↔ A.r < R.δ := by
  constructor
  · intro htend
    by_contra! hdr
    exact not_tendsto_nhds_of_tendsto_atTop
      (solowAllee_tendsto_atTop_of_le hdr hsol h0_lt) _ htend
  · intro hdr
    have hL : IsAlleePopulationOn A L t₀ := ((isSolowAlleeSolOn_iff P R A k₂ L t₀).mp hsol).1
    exact solowAllee_tendsto_steadyState hIn hsol
      (alleeGrowthRate_of_lt_N hL h0_lt).2.2.2 (by linarith)

/-! ## Section 3.1.2: Explicit Formula and Stability of Lower Capital Bound `k¹(t)` -/

/-- Explicit exponential representation `k¹(t) = k¹(0) * exp (-∫_0^t (δ + n(τ)) dτ)` for the
zero-investment lower capital trajectory. -/
theorem lowerCap_eq_exp {R : RamseyParams} {A : AlleeParams} {k₁ L : ℝ → ℝ}
    (hlow : IsLowerCapSolOn R A k₁ L 0) : ∀ t ≥ (0 : ℝ),
      k₁ t = k₁ 0 * Real.exp (-∫ τ in (0 : ℝ)..t, (R.δ + alleeGrowthRate A (L τ))) := by
  rcases (isLowerCapSolOn_iff R A k₁ L 0).mp hlow with ⟨hL, hk₁C, _, hk₁'⟩
  have hqC : ContinuousOn (fun τ ↦ -(R.δ + alleeGrowthRate A (L τ))) (Ici 0) :=
    (continuousOn_const.add (continuousOn_alleeGrowthRate hL)).neg
  intro t ht; rw [← intervalIntegral.integral_neg]
  exact eq_mul_exp_integral_of_hasDerivAt ht (hk₁C.mono Icc_subset_Ici_self)
    (hqC.mono Icc_subset_Ici_self) (fun s hs ↦ hk₁' s hs.1)

/-- Shared exponential-decay sandwich helper on `[T, ∞)`. -/
private theorem tendsto_zero_of_exp_decay_tail {f : ℝ → ℝ} {T C γ : ℝ} (hγ : 0 < γ)
    (hnonneg : ∀ t ≥ T, 0 ≤ f t) (hle : ∀ t ≥ T, f t ≤ C * Real.exp (-γ * (t - T))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_exp_neg_mul_sub hγ T).const_mul C)
    ((eventually_ge_atTop T).mono hnonneg) ((eventually_ge_atTop T).mono hle)

/-- Global decay `lim_{t → ∞} k¹(t) = 0` under `δ > r` for any `L(0) > 0`. -/
theorem lowerCap_tendsto_zero {R : RamseyParams} {A : AlleeParams} {k₁ L : ℝ → ℝ}
    (hlow : IsLowerCapSolOn R A k₁ L 0) (hdr : A.r < R.δ) : Tendsto k₁ atTop (𝓝 0) := by
  rcases (isLowerCapSolOn_iff R A k₁ L 0).mp hlow with ⟨hL, _, hk₁_pos, _⟩
  have hqC : ContinuousOn (fun τ ↦ R.δ + alleeGrowthRate A (L τ)) (Ici 0) :=
    continuousOn_const.add (continuousOn_alleeGrowthRate hL)
  obtain ⟨_, _, hn_tend⟩ := alleePopulation_exists_tendsto hL
  let γ := (R.δ - A.r) / 2
  have hγ_pos : 0 < γ := half_pos (sub_pos.mpr hdr)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hn_tend γ hγ_pos
  let T := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hrate_ge : ∀ τ ≥ T, γ ≤ R.δ + alleeGrowthRate A (L τ) := fun τ hτ ↦ by
    have hmem := hT₀ τ (le_trans (le_max_left _ _) hτ); rw [Real.dist_eq] at hmem
    have h2 : R.δ - A.r - γ = γ := by dsimp [γ]; ring
    linarith [(abs_lt.mp hmem).1]
  let I₀ := ∫ τ in (0 : ℝ)..T, (R.δ + alleeGrowthRate A (L τ))
  refine tendsto_zero_of_exp_decay_tail (C := k₁ 0 * Real.exp (-I₀)) hγ_pos
    (fun t ht ↦ (hk₁_pos t (hT_nonneg.trans ht)).le) fun t ht ↦ ?_
  rw [lowerCap_eq_exp hlow t (hT_nonneg.trans ht)]
  have hqInt0T : IntervalIntegrable (fun τ ↦ R.δ + alleeGrowthRate A (L τ)) volume 0 T :=
    ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le hT_nonneg]; exact hqC.mono Icc_subset_Ici_self)
  have hqIntTt : IntervalIntegrable (fun τ ↦ R.δ + alleeGrowthRate A (L τ)) volume T t :=
    ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le ht]; exact hqC.mono fun x hx ↦ hT_nonneg.trans hx.1)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hqInt0T hqIntTt).symm
  have hmono_int := intervalIntegral.integral_mono_on ht intervalIntegrable_const hqIntTt
    (fun τ hτ ↦ hrate_ge τ hτ.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - T) γ] at hmono_int
  have hexp_le : Real.exp (-∫ τ in (0 : ℝ)..t, (R.δ + alleeGrowthRate A (L τ))) ≤
      Real.exp (-I₀) * Real.exp (-γ * (t - T)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_le (hk₁_pos 0 le_rfl).le

end Papers.arxiv_2509_14876

end
