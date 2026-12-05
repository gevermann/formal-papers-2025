module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Dat Khuu, Trung-Hieu Huynh, Hoang-Hung
   Vo, "Liouville--Type Results for Infinity Elliptic Equations Involving Gradient and
   Hardy--Hénon Nonlinearities", arXiv:2511.16116, https://arxiv.org/abs/2511.16116. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2511_16116.Defs
public import Papers.arxiv_2511_16116.RadialParameters
public import Papers.arxiv_2511_16116.RegularityComparison

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Hardy–Hénon Liouville Comparison Engine and Radial Dead-Core Barriers

This module formalizes the Hardy–Hénon Liouville comparison engine and radial dead-core
barrier constructions for Section 5 (`\label{sec: 5}`, lines 1861–2020 and Table 1, lines 810–836)
of Khuu–Huynh–Vo (`arXiv:2511.16116v1`) on finite-dimensional real inner product spaces under
standard Lean axioms; Theorems 7 & 11, Corollaries 8–13, Formalization Note 4, and witnesses live in
`Papers.«arxiv-2511.16116».LiouvilleHardyHenonMain`:

1. **Junk-free asymptotic growth conditions (`EReal` + `Bornology.cobounded E`)**:
   `limsup_div_norm_rpow_lt_iff` and `exists_factor_sphere_le_of_limsup_lt` characterize strict
   asymptotic growth bounds in `EReal` (`CompleteLinearOrder`), avoiding totalized `sInf ∅ = 0`
   pitfalls on `ℝ`, and transfer `cobounded` bounds to arbitrary shifted spheres `sphere x₀ R`.
2. **Direct annular comparison engine (`eq_zero_of_annular_deadCore_barrier`)**: combines Lemma 3
   global continuity (`continuous_of_nonneg_fracInftySubsolOn_zero`), shifted annular comparison
   (`comparison_of_strictMonoOn_nonneg`), the weak maximum principle
   (`le_sup_frontier_of_fracInftySubsolOn_zero`), and strict quadratic upper touching to eliminate
   positive values of nonnegative entire viscosity subsolutions across all `-1 - γ < α`.
3. **Dead-core supersolution barriers across `0 ≤ α` and `-1 - γ < α < 0`**: closed-form
   `deadCoreBarrier` supersolutions (`radial_deadCore_barrier_exists`,
   `radial_deadCore_potential_le`, `radial_deadCore_grad_le`) for gradient-dominated regimes
   (all `α ∈ ℝ`) and `0 ≤ α` potential regimes, together with finite monotone integral iterates
   (`radial_iterate_barrier_exists_neg`) boosting the unweighted `α = 0` power profile up to the
   critical `potentialCoeff` threshold when `-1 - γ < α < 0`.

## Main declarations

* `limsup_div_norm_rpow_lt_iff`, `exists_factor_sphere_le_of_limsup_lt`,
  `limsup_const_div_norm_rpow`.
* `IsActiveModelCoeff`, `continuous_of_nonneg_fracInftySubsolOn_zero`,
  `eq_zero_of_annular_deadCore_barrier`.
* `radial_deadCore_barrier_exists`, `radial_deadCore_potential_le`,
  `radial_deadCore_grad_le`, `radial_iterate_barrier_exists_neg`.

## Source correspondence

* `\label{Table_1}` (lines 810–836): `IsActiveModelCoeff`, asymptotic and radial barrier engine
  for Theorems 7 and 11 (proved in `LiouvilleHardyHenonMain`).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2511_16116

/-! ### Section 1: `EReal` Asymptotic Growth Guard and Shifted-Sphere Bounds -/

section AsymptoticLimsup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Characterization of strict `EReal` asymptotic power-growth bounds along `Bornology.cobounded E`
without `ConditionallyCompleteLinearOrder` junk values. -/
theorem limsup_div_norm_rpow_lt_iff {u : E → ℝ} {ν Λ : ℝ} :
    Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ ν : ℝ) : EReal)) (Bornology.cobounded E) <
        (Λ : EReal) ↔
      ∃ b < Λ, ∀ᶠ x in Bornology.cobounded E, u x / ‖x‖ ^ ν ≤ b := by
  have hne : NeBot (Bornology.cobounded E) := NormedSpace.cobounded_neBot ℝ E
  rw [Filter.limsup_eq, sInf_lt_iff]; constructor
  · rintro ⟨a, ha_ev, ha_lt⟩; induction a using EReal.rec with
    | bot => exact absurd (le_bot_iff.mp ha_ev.exists.choose_spec) (EReal.coe_ne_bot _)
    | coe b =>
      exact ⟨b, EReal.coe_lt_coe_iff.mp ha_lt, ha_ev.mono fun _ hx ↦ EReal.coe_le_coe_iff.mp hx⟩
    | top => exact absurd ha_lt not_top_lt
  · rintro ⟨b, hb_lt, hb_ev⟩
    exact ⟨(b : EReal), hb_ev.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx,
      EReal.coe_lt_coe_iff.mpr hb_lt⟩

/-- Transfer of a strict `EReal` asymptotic growth bound centered at `0` to a uniform `< 1` factor
bound on concentric spheres `Metric.sphere x₀ R` for large `R`. -/
theorem exists_factor_sphere_le_of_limsup_lt (x₀ : E) {u : E → ℝ} {ν Λ : ℝ}
    (hΛ : 0 < Λ) (hν : 0 < ν)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ ν : ℝ) : EReal))
      (Bornology.cobounded E) < (Λ : EReal)) :
    ∃ Φ ∈ Ioo (0 : ℝ) 1, ∀ᶠ R : ℝ in atTop, ∀ x ∈ Metric.sphere x₀ R,
      u x ≤ Φ * Λ * R ^ ν := by
  obtain ⟨b, hb_lt, hb_ev⟩ := limsup_div_norm_rpow_lt_iff.mp hlim
  set b' : ℝ := max b (Λ / 2); set Φ : ℝ := (b' / Λ + 1) / 2
  have hb'_pos : 0 < b' := (half_pos hΛ).trans_le (le_max_right _ _)
  have hb'_lt : b' < Λ := max_lt hb_lt (half_lt_self hΛ)
  have hdiv_lt : b' / Λ < 1 := (div_lt_one hΛ).mpr hb'_lt
  have hΦ_mem : Φ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [Φ]; positivity, by dsimp [Φ]; linarith⟩
  have hb'_lt_ΦΛ : b' < Φ * Λ := (div_lt_iff₀ hΛ).mp (by dsimp [Φ]; linarith)
  have hcont : ContinuousAt (fun t : ℝ ↦ b' * t ^ ν) 1 :=
    continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont (Φ * Λ - b') (sub_pos.mpr hb'_lt_ΦΛ)
  set ε : ℝ := δ / 2; have hε_pos : 0 < ε := half_pos hδ_pos
  have h1ε : b' * (1 + ε) ^ ν ≤ Φ * Λ := by
    have hlt := hδ (show dist (1 + ε) 1 < δ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
    rw [Real.one_rpow, mul_one, Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).2]
  obtain ⟨R₀, -, hR₀⟩ := (Filter.hasBasis_cobounded_norm.eventually_iff).mp hb_ev
  refine ⟨Φ, hΦ_mem, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max (max R₀ 0 + ‖x₀‖ + 1) (‖x₀‖ / ε + 1)))]
    with R hR x hx
  have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hR_lo : max R₀ 0 + ‖x₀‖ + 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR_ε : ‖x₀‖ / ε + 1 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hx_norm : ‖x - x₀‖ = R := mem_sphere_iff_norm.mp hx
  have hx_ge : max R₀ 0 + 1 ≤ ‖x‖ := by
    have h3 : ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := by
      simpa [sub_eq_add_neg, norm_neg] using norm_add_le x (-x₀)
    linarith
  have hx_pos : 0 < ‖x‖ := by linarith [le_max_right R₀ 0]
  have hu_le_b' : u x ≤ b' * ‖x‖ ^ ν := (div_le_iff₀ (Real.rpow_pos_of_pos hx_pos ν)).mp <|
    (hR₀ (by linarith [le_max_left R₀ 0] : R₀ ≤ ‖x‖)).trans (le_max_left _ _)
  have hx_le : ‖x‖ ≤ R * (1 + ε) := by
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
    have hεR : ‖x₀‖ ≤ ε * R := by
      linarith [(div_le_iff₀ hε_pos).mp (by linarith : ‖x₀‖ / ε ≤ R)]
    linarith
  calc u x ≤ b' * ‖x‖ ^ ν := hu_le_b'
    _ ≤ b' * (R * (1 + ε)) ^ ν :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx_pos.le hx_le hν.le) hb'_pos.le
    _ = (b' * (1 + ε) ^ ν) * R ^ ν := by rw [Real.mul_rpow hR_pos.le (by positivity)]; ring
    _ ≤ (Φ * Λ) * R ^ ν := mul_le_mul_of_nonneg_right h1ε (Real.rpow_nonneg hR_pos.le ν)

/-- Any constant function has `EReal` asymptotic ratio `0` against `‖x‖ ^ ν` when `0 < ν`. -/
theorem limsup_const_div_norm_rpow (c : ℝ) {ν : ℝ} (hν : 0 < ν) :
    Filter.limsup (fun x : E ↦ ((c / ‖x‖ ^ ν : ℝ) : EReal)) (Bornology.cobounded E) = 0 := by
  have hne : NeBot (Bornology.cobounded E) := NormedSpace.cobounded_neBot ℝ E
  simpa [Function.comp_def] using ((continuous_coe_real_ereal.tendsto (0 : ℝ)).comp
    (tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hν).comp tendsto_norm_cobounded_atTop))).limsup_eq

end AsymptoticLimsup

/-! ### Section 2: Active Model Coefficients and Direct Annular Comparison Engine -/

section AnnularComparisonEngine

/-- Active sign and value-exponent matching condition on `(kind, c, q)` for the three gradient
models in `\eqref{gradient_term_1}`–`\eqref{gradient_term_3}` and Table 1 (`\label{Table_1}`). -/
def IsActiveModelCoeff (kind : HamiltonianKind) (c q : ℝ) : Prop :=
  match kind with
  | .gradPower => q = 0 ∧ 0 < c
  | .negValueGrad q' => q' = q ∧ c < 0
  | .posValueGrad q' => q' = q ∧ 0 < c

theorem isActiveModelCoeff_def (kind : HamiltonianKind) (c q : ℝ) :
    IsActiveModelCoeff kind c q =
      match kind with
      | .gradPower => q = 0 ∧ 0 < c
      | .negValueGrad q' => q' = q ∧ c < 0
      | .posValueGrad q' => q' = q ∧ 0 < c := by
  cases kind <;> simp [IsActiveModelCoeff]

@[simp] theorem isActiveModelCoeff_gradPower (c q : ℝ) :
    IsActiveModelCoeff .gradPower c q ↔ q = 0 ∧ 0 < c := by simp [IsActiveModelCoeff]

@[simp] theorem isActiveModelCoeff_negValueGrad (q' c q : ℝ) :
    IsActiveModelCoeff (.negValueGrad q') c q ↔ q' = q ∧ c < 0 := by simp [IsActiveModelCoeff]

@[simp] theorem isActiveModelCoeff_posValueGrad (q' c q : ℝ) :
    IsActiveModelCoeff (.posValueGrad q') c q ↔ q' = q ∧ 0 < c := by simp [IsActiveModelCoeff]

theorem IsActiveModelCoeff.isProperModelCoeff {kind : HamiltonianKind} {c q : ℝ}
    (h : IsActiveModelCoeff kind c q) (hq : 0 ≤ q) : IsProperModelCoeff kind c := by
  cases kind with
  | gradPower => simp
  | negValueGrad q' =>
    rcases (isActiveModelCoeff_negValueGrad q' c q).mp h with ⟨rfl, hc⟩
    exact (isProperModelCoeff_negValueGrad q' c).mpr ⟨hq, hc.le⟩
  | posValueGrad q' =>
    rcases (isActiveModelCoeff_posValueGrad q' c q).mp h with ⟨rfl, hc⟩
    exact (isProperModelCoeff_posValueGrad q' c).mpr ⟨hq, hc.le⟩

theorem IsActiveModelCoeff.gradPower_nonneg {kind : HamiltonianKind} {c q : ℝ}
    (h : IsActiveModelCoeff kind c q) : kind = .gradPower → 0 ≤ c := by
  rintro rfl; exact ((isActiveModelCoeff_gradPower c q).mp h).2.le

theorem IsActiveModelCoeff.abs_coeff_pos {kind : HamiltonianKind} {c q : ℝ}
    (h : IsActiveModelCoeff kind c q) : 0 < |c| := by
  cases kind with
  | gradPower => exact abs_pos.mpr ((isActiveModelCoeff_gradPower c q).mp h).2.ne'
  | negValueGrad q' => exact abs_pos.mpr ((isActiveModelCoeff_negValueGrad q' c q).mp h).2.ne
  | posValueGrad q' => exact abs_pos.mpr ((isActiveModelCoeff_posValueGrad q' c q).mp h).2.ne'

theorem IsActiveModelCoeff.mul_modelHamiltonian_eq {E : Type*} [NormedAddCommGroup E]
    {kind : HamiltonianKind} {c q : ℝ} (h : IsActiveModelCoeff kind c q) (m : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (p : E) :
    c * modelHamiltonian kind m r p = |c| * r ^ q * ‖p‖ ^ m := by
  cases kind with
  | gradPower =>
    rcases (isActiveModelCoeff_gradPower c q).mp h with ⟨rfl, hc⟩
    simp [gradPowerHamiltonian_def, abs_of_pos hc]
  | negValueGrad q' =>
    rcases (isActiveModelCoeff_negValueGrad q' c q).mp h with ⟨rfl, hc⟩
    simp only [modelHamiltonian_negValueGrad, negValueGradHamiltonian_of_nonneg _ _ hr,
      abs_of_neg hc]
    ring
  | posValueGrad q' =>
    rcases (isActiveModelCoeff_posValueGrad q' c q).mp h with ⟨rfl, hc⟩
    simp only [modelHamiltonian_posValueGrad, posValueGradHamiltonian_of_nonneg _ _ hr,
      abs_of_pos hc]
    ring

section InnerProductHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma isFracInftySubsolOn_sub_const {Ω : Set E} {β M : ℝ} (hM : 0 ≤ M)
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : IsFracInftySubsolOn Ω β F u)
    (hmono : ∀ x ∈ Ω, ∀ p : E, Monotone (fun r ↦ F x r p)) :
    IsFracInftySubsolOn Ω β F (fun x ↦ u x - M) := by
  rw [isFracInftySubsolOn_iff] at hu ⊢
  refine ⟨by simpa only [sub_eq_add_neg] using hu.1.add continuousOn_const.upperSemicontinuousOn,
    fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  set ψ : E → ℝ := fun y ↦ φ y + M
  have ht_ψ : TauCeti.PDE.StrictTouchesFromAboveOn Ω u ψ x₀ := by
    rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at ht ⊢
    exact ⟨ht.1, by dsimp [ψ]; linarith [ht.2.1],
      ht.2.2.mono fun y hy hne ↦ by dsimp [ψ]; linarith [hy hne]⟩
  have hgrad_eq : ∇ ψ = ∇ φ := by funext y; simp [ψ, gradient, fderiv_add_const]
  have hhess_eq : TauCeti.hessianOperator ψ x₀ = TauCeti.hessianOperator φ x₀ := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_eq]
  have hjet := hu.2 x₀ hx₀ ψ (hφ.add contDiffAt_const) ht_ψ
  rw [congrFun hgrad_eq x₀, hhess_eq] at hjet
  exact (hmono x₀ hx₀ (∇ φ x₀) (by linarith)).trans hjet

private lemma quad_upper_touch_jet_le [Nontrivial E] (β M₁ : ℝ) {η : ℝ} (hη : 0 ≤ η) (y₁ : E) :
    let φ : E → ℝ := fun x ↦ M₁ + η * ‖x - y₁‖ ^ 2
    ContDiff ℝ ⊤ φ ∧ ∇ φ y₁ = 0 ∧
      TauCeti.hessianOperator φ y₁ = (2 * η) • ContinuousLinearMap.id ℝ E ∧
      fracInftyUpperJet β (∇ φ y₁) (TauCeti.hessianOperator φ y₁) ≤ 2 * η := by
  intro φ
  have hφ_eq : φ = fun x ↦ M₁ + η * ⟪x - y₁, x - y₁⟫_ℝ := by ext x; simp [φ]
  have hφ_cd : ContDiff ℝ ⊤ φ := by
    rw [hφ_eq]; exact contDiff_const.add (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)))
  have hgrad_all : ∀ x : E, ∇ φ x = (2 * η) • (x - y₁) := fun x ↦ by
    have hg : HasFDerivAt (fun z : E ↦ z - y₁) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const y₁
    have hfd : HasFDerivAt φ (innerSL ℝ ((2 * η) • (x - y₁))) x := by
      rw [hφ_eq]
      exact ((hasFDerivAt_const M₁ x).add ((hg.inner ℝ hg).const_mul η)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
            innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, real_inner_comm v (x - y₁)]
          ring)
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (hfd.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp))).gradient
  have hgrad_y₁ : ∇ φ y₁ = 0 := by simp [hgrad_all y₁]
  have hhess_y₁ : TauCeti.hessianOperator φ y₁ = (2 * η) • ContinuousLinearMap.id ℝ E := by
    rw [← TauCeti.fderiv_gradient,
      show ∇ φ = fun x : E ↦ (2 * η) • (x - y₁) from funext hgrad_all]
    exact (((hasFDerivAt_id y₁).sub_const y₁).const_smul (2 * η)).fderiv
  refine ⟨hφ_cd, hgrad_y₁, hhess_y₁, ?_⟩
  rw [hgrad_y₁, hhess_y₁]; rcases eq_or_ne β 2 with rfl | hβ
  · simp
  · rw [fracInftyUpperJet_eq_fracInftyJet_of_ne hβ, fracInftyJet_zero_left]; linarith

omit [CompleteSpace E] in
private lemma fracInftyLowerJet_zero_nonpos [Nontrivial E] (β : ℝ) {X : E →L[ℝ] E}
    (hX : ∀ v : E, ⟪v, X v⟫_ℝ ≤ 0) : fracInftyLowerJet β (0 : E) X ≤ 0 := by
  rcases eq_or_ne β 2 with rfl | hβ
  · rw [fracInftyLowerJet_two_zero]
    exact (minRayleigh_le_maxRayleigh X).trans (maxRayleigh_nonpos_of_inner_nonpos hX)
  · rw [fracInftyLowerJet_eq_fracInftyJet_of_ne hβ, fracInftyJet_zero_left]

end InnerProductHelpers

section FiniteDimEngine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every nonnegative entire viscosity subsolution of $\Delta_\infty^\beta u \ge 0$ (`0 ≤ β ≤ 2`)
on a finite-dimensional real inner product space is globally continuous (via Lemma 3). -/
theorem continuous_of_nonneg_fracInftySubsolOn_zero {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    {u : E → ℝ} (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_sub0 : IsFracInftySubsolOn Set.univ β (fun _ _ _ ↦ 0) u) :
    Continuous u := by
  rw [continuous_iff_continuousAt]; intro x
  set R : ℝ := ‖x‖ + 1; have hR : 0 < R := by positivity
  obtain ⟨x_max, -, hmax⟩ :=
    ((isFracInftySubsolOn_iff.mp hu_sub0).1.mono (subset_univ _)).exists_isMaxOn
      ⟨0, mem_closedBall_self hR.le⟩ (isCompact_closedBall (0 : E) R)
  have hsub_ball : IsFracInftySubsolOn (ball (0 : E) R) β
      (fun _ _ p ↦ -(0 * ‖p‖ ^ (0 : ℝ) + 0 * (0 : ℝ))) u := by
    simp only [zero_mul, add_zero, neg_zero]
    exact hu_sub0.mono isOpen_ball (subset_univ (ball (0 : E) R))
  exact (continuousOn_of_fracInftySubsolOn isOpen_ball hβ0 hβ2 le_rfl le_rfl le_rfl (by linarith)
      le_rfl (by linarith [hu_nn x_max] : 0 < u x_max + 1) (f := fun _ _ ↦ 0)
      (fun z hz ↦ abs_le.mpr ⟨by linarith [hu_nn z, hu_nn x_max],
        by linarith [isMaxOn_iff.mp hmax z (ball_subset_closedBall hz)]⟩)
      (fun _ _ ↦ le_rfl) hsub_ball).continuousAt
    (isOpen_ball.mem_nhds (by simp [R, mem_ball]))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma frontier_ball_subset_sphere (x₀ : E) (r : ℝ) :
    frontier (ball x₀ r) ⊆ Metric.sphere x₀ r := fun x hx ↦ by
  rw [frontier, isOpen_ball.interior_eq] at hx; rw [mem_sphere_iff_norm]
  exact le_antisymm (mem_closedBall_iff_norm.mp
      (closure_minimal ball_subset_closedBall isClosed_closedBall hx.1))
    (not_lt.mp fun hlt ↦ hx.2 (mem_ball_iff_norm.mpr hlt))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma frontier_annulus_subset {x₀ : E} {ρ₁ R : ℝ} :
    frontier (ball x₀ R \ closedBall x₀ ρ₁) ⊆
      Metric.sphere x₀ R ∪ Metric.sphere x₀ ρ₁ := fun x hx ↦ by
  set Ω := ball x₀ R \ closedBall x₀ ρ₁
  have hcl_R := closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall hx.1
  have hcl_lo := closure_minimal
    (show Ω ⊆ (ball x₀ ρ₁)ᶜ from fun _ hy hyb ↦ hy.2 (ball_subset_closedBall hyb))
    isOpen_ball.isClosed_compl hx.1
  rw [frontier, (isOpen_ball.sdiff isClosed_closedBall).interior_eq] at hx
  rcases eq_or_lt_of_le (mem_closedBall_iff_norm.mp hcl_R) with heqR | hltR
  · exact Or.inl (mem_sphere_iff_norm.mpr heqR)
  · rcases eq_or_lt_of_le (not_lt.mp (mem_ball_iff_norm.not.mp hcl_lo)) with heqρ₁ | hgtρ₁
    · exact Or.inr (mem_sphere_iff_norm.mpr heqρ₁.symm)
    · exact absurd ⟨mem_ball_iff_norm.mpr hltR,
        fun hcb ↦ (mem_closedBall_iff_norm.mp hcb).not_gt hgtρ₁⟩ hx.2

/-- **Annular Dead-Core Elimination Engine**: if a nonnegative entire subsolution `u` is dominated
on arbitrarily deep outer annuli `ball x₀ R \ closedBall x₀ ρ₁` by nonnegative supersolutions `V_R`
that vanish on `closedBall x₀ ρ_R` (`ρ₁ + 1 < ρ_R < R`) and dominate `u` on `sphere x₀ R`, then
`u ≡ 0` throughout `E`. -/
theorem eq_zero_of_annular_deadCore_barrier [Nontrivial E]
    {kind : HamiltonianKind} {β c m lam γ α ρ : ℝ} {x₀ : E} {u : E → ℝ}
    (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β)
    (hlam : 0 < lam) (hγ : 0 < γ) (hρ : 0 < ρ)
    (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_sub0 : IsFracInftySubsolOn Set.univ β (fun _ _ _ ↦ 0) u)
    (hu_ann : IsFracInftySubsolOn {x : E | ρ < ‖x - x₀‖} β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * (‖x - x₀‖ - ρ) ^ α * (max r 0) ^ γ) u)
    (hbarrier : ∀ ρ₁ : ℝ, ρ < ρ₁ → ∃ ρ_R R : ℝ, ∃ V_R : E → ℝ,
      ρ₁ + 1 < ρ_R ∧ ρ_R < R ∧
      ContinuousOn V_R (closedBall x₀ R) ∧
      (∀ x ∈ closedBall x₀ R, 0 ≤ V_R x) ∧
      (∀ x ∈ closedBall x₀ ρ_R, V_R x = 0) ∧
      (∀ x ∈ Metric.sphere x₀ R, u x ≤ V_R x) ∧
      IsFracInftySupersolOn (ball x₀ R \ closedBall x₀ ρ₁) β
        (fun x r p ↦ c * modelHamiltonian kind m r p +
          lam * (‖x - x₀‖ - ρ) ^ α * (max r 0) ^ γ) V_R) :
    ∀ x : E, u x = 0 := fun x_star ↦ by
  by_contra hx_ne
  have hx_pos : 0 < u x_star := lt_of_le_of_ne (hu_nn x_star) (Ne.symm hx_ne)
  have hu_cont : Continuous u := continuous_of_nonneg_fracInftySubsolOn_zero hβ0 hβ2 hu_nn hu_sub0
  set ρ₁ : ℝ := max ρ ‖x_star - x₀‖ + 1
  have hρ_lt_ρ₁ : ρ < ρ₁ := by dsimp [ρ₁]; linarith [le_max_left ρ ‖x_star - x₀‖]
  have hρ₁_pos : 0 < ρ₁ := hρ.trans hρ_lt_ρ₁
  obtain ⟨ρ_R, R, V_R, hρ₁_lt_ρR, hρR_lt_R, hVR_cont, hVR_nn, hVR_zero, hVR_sph, hVR_sup⟩ :=
    hbarrier ρ₁ hρ_lt_ρ₁
  set ρ₂ : ℝ := (ρ₁ + ρ_R) / 2
  have hρ₁_lt_ρ₂ : ρ₁ < ρ₂ := by dsimp [ρ₂]; linarith
  have hρ₂_lt_ρR : ρ₂ < ρ_R := by dsimp [ρ₂]; linarith
  have hsph_ne : (Metric.sphere x₀ ρ₁).Nonempty := by
    obtain ⟨e, he⟩ := sphere_zero_one_nonempty (E := E)
    have he1 : ‖e‖ = 1 := by simpa [mem_sphere_iff_norm] using he
    exact ⟨x₀ + ρ₁ • e, by simp [mem_sphere_iff_norm, norm_smul, abs_of_pos hρ₁_pos, he1]⟩
  obtain ⟨y₁, hy₁_sph, hy₁_max⟩ :=
    (isCompact_sphere x₀ ρ₁).exists_isMaxOn hsph_ne hu_cont.continuousOn
  set M₁ : ℝ := u y₁
  have hu_le_M₁_cb : ∀ z ∈ closedBall x₀ ρ₁, u z ≤ M₁ := fun z hz ↦ by
    rcases eq_or_lt_of_le (mem_closedBall_iff_norm.mp hz) with heq | hlt
    · exact isMaxOn_iff.mp hy₁_max z (mem_sphere_iff_norm.mpr heq)
    · exact le_sup_frontier_of_fracInftySubsolOn_zero isOpen_ball isBounded_ball
        hu_cont.continuousOn.upperSemicontinuousOn (hu_sub0.mono isOpen_ball (subset_univ _))
        (fun w hw ↦ isMaxOn_iff.mp hy₁_max w (frontier_ball_subset_sphere x₀ ρ₁ hw))
        z (subset_closure (mem_ball_iff_norm.mpr hlt))
  have hM₁_pos : 0 < M₁ := hx_pos.trans_le <| hu_le_M₁_cb x_star <|
    ball_subset_closedBall (mem_ball_iff_norm.mpr (by
      dsimp [ρ₁]; linarith [le_max_right ρ ‖x_star - x₀‖]))
  set Ω_ann : Set E := ball x₀ R \ closedBall x₀ ρ₁
  have hΩ_open : IsOpen Ω_ann := isOpen_ball.sdiff isClosed_closedBall
  have hΩ_sub_U : Ω_ann ⊆ {x : E | ρ < ‖x - x₀‖} := fun z hz ↦
    hρ_lt_ρ₁.trans (not_le.mp (mem_closedBall_iff_norm.not.mp hz.2))
  set u_shift : E → ℝ := fun z ↦ u z - M₁
  set F₀ : E → ℝ → ℝ := fun z r ↦ lam * (‖z - x₀‖ - ρ) ^ α * (max r 0) ^ γ
  have hF₀_cont : ContinuousOn (Function.uncurry F₀) (Ω_ann ×ˢ Set.univ) := fun ⟨z, r⟩ hzr ↦ by
    have hz_pos : 0 < ‖z - x₀‖ - ρ := sub_pos.mpr (hΩ_sub_U hzr.1)
    exact ((continuousAt_const.mul ((((continuous_norm.comp
      (continuous_fst.sub continuous_const)).sub continuous_const).continuousAt).rpow
      continuousAt_const (Or.inl (show ‖(z, r).1 - x₀‖ - ρ ≠ 0 from hz_pos.ne')))).mul
      ((continuous_snd.max continuous_const).rpow_const fun _ ↦
        Or.inr hγ.le).continuousAt).continuousWithinAt
  have hF₀_strict : ∀ z ∈ Ω_ann, StrictMonoOn (F₀ z) (Ici 0) := fun z hz r₁ hr₁ r₂ hr₂ hlt ↦ by
    dsimp [F₀]; rw [max_eq_left hr₁, max_eq_left hr₂]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr₁ hlt hγ)
      (mul_pos hlam (Real.rpow_pos_of_pos (sub_pos.mpr (hΩ_sub_U hz)) α))
  have hu_shift_sub : IsFracInftySubsolOn Ω_ann β
      (fun z r p ↦ c * modelHamiltonian kind m r p + F₀ z r + 0) u_shift := by
    simpa only [add_zero] using isFracInftySubsolOn_sub_const hM₁_pos.le
      (hu_ann.mono hΩ_open hΩ_sub_U) fun z hz p r₁ r₂ hr ↦ add_le_add
        (monotone_mul_modelHamiltonian hc m p hr) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_max_right r₁ 0) (max_le_max_right 0 hr) hγ.le)
          (mul_nonneg hlam.le (Real.rpow_nonneg (sub_pos.mpr (hΩ_sub_U hz)).le α)))
  have hcl_sub : closure Ω_ann ⊆ closedBall x₀ R :=
    closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
  have hcomp : ∀ z ∈ closure Ω_ann, u_shift z ≤ V_R z :=
    comparison_of_strictMonoOn_nonneg hΩ_open (isBounded_ball.subset sdiff_subset) hc
      hβ0 hβ2 hm0 hm_lt hF₀_cont hF₀_strict continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl)
      (hu_cont.sub continuous_const).continuousOn.upperSemicontinuousOn
      (hVR_cont.mono hcl_sub).lowerSemicontinuousOn
      hu_shift_sub (by simpa only [add_zero] using hVR_sup)
      (fun z hz ↦ hVR_nn z (ball_subset_closedBall hz.1)) fun z hz ↦ by
        rcases frontier_annulus_subset hz with hzR | hzρ₁
        · dsimp [u_shift]; linarith [hVR_sph z hzR]
        · have hu_z := hu_le_M₁_cb z (sphere_subset_closedBall hzρ₁)
          have hVR_z := hVR_zero z (mem_closedBall_iff_norm.mpr
            ((mem_sphere_iff_norm.mp hzρ₁).trans_le (by linarith : ρ₁ ≤ ρ_R)))
          dsimp [u_shift]; linarith
  have hu_le_M₁_ball₂ : ∀ z ∈ ball x₀ ρ₂, u z ≤ M₁ := fun z hz ↦
    le_sup_frontier_of_fracInftySubsolOn_zero isOpen_ball isBounded_ball
      hu_cont.continuousOn.upperSemicontinuousOn (hu_sub0.mono isOpen_ball (subset_univ _))
      (fun w hw ↦ by
        have hwn : ‖w - x₀‖ = ρ₂ :=
          mem_sphere_iff_norm.mp (frontier_ball_subset_sphere x₀ ρ₂ hw)
        have hle := hcomp w (subset_closure
          ⟨mem_ball_iff_norm.mpr (hwn.trans_lt (hρ₂_lt_ρR.trans hρR_lt_R)),
            fun hcb ↦ (mem_closedBall_iff_norm.mp hcb).not_gt (hwn ▸ hρ₁_lt_ρ₂)⟩)
        have hVR_w := hVR_zero w (mem_closedBall_iff_norm.mpr (hwn.trans_le hρ₂_lt_ρR.le))
        dsimp [u_shift] at hle; linarith)
      z (subset_closure hz)
  set K_pos : ℝ := lam * (ρ₁ - ρ) ^ α * M₁ ^ γ
  have hK_pos : 0 < K_pos := mul_pos (mul_pos hlam (Real.rpow_pos_of_pos (sub_pos.mpr hρ_lt_ρ₁) α))
    (Real.rpow_pos_of_pos hM₁_pos γ)
  set η : ℝ := K_pos / 4; have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨hφ_cd, hφ_grad, -, hφ_jet⟩ := quad_upper_touch_jet_le β M₁ hη_pos.le y₁
  have hy₁_norm : ‖y₁ - x₀‖ = ρ₁ := mem_sphere_iff_norm.mp hy₁_sph
  have hy₁_mid : y₁ ∈ ball x₀ ρ₂ \ closedBall x₀ ρ :=
    ⟨mem_ball_iff_norm.mpr (hy₁_norm.trans_lt hρ₁_lt_ρ₂),
      fun hcb ↦ (mem_closedBall_iff_norm.mp hcb).not_gt (hy₁_norm ▸ hρ_lt_ρ₁)⟩
  have htouch : TauCeti.PDE.StrictTouchesFromAboveOn {x : E | ρ < ‖x - x₀‖} u
      (fun x ↦ M₁ + η * ‖x - y₁‖ ^ 2) y₁ := by
    refine TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr
      ⟨by simp [hy₁_norm, hρ_lt_ρ₁], by simp [M₁], ?_⟩
    filter_upwards [nhdsWithin_le_nhds ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hy₁_mid)]
      with z hz hne
    linarith [hu_le_M₁_ball₂ z hz.1,
      mul_pos hη_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]
  have hjet := ((isFracInftySubsolOn_iff.mp hu_ann).2 y₁ (by simp [hy₁_norm, hρ_lt_ρ₁])
    _ (hφ_cd.contDiffAt.of_le (by simp)) htouch).trans hφ_jet
  rw [hφ_grad] at hjet
  have hmod_nn := nonneg_mul_modelHamiltonian hc hgrad m (u y₁) (0 : E)
  have heq_pot : lam * (‖y₁ - x₀‖ - ρ) ^ α * (max (u y₁) 0) ^ γ = K_pos := by
    dsimp [K_pos, M₁]; rw [hy₁_norm, max_eq_left hM₁_pos.le]
  dsimp [η] at hjet; linarith

end FiniteDimEngine

end AnnularComparisonEngine

/-! ### Section 3: Radial Dead-Core Barriers Across All `-1 - γ < α` -/

section BarrierConstruction

section RadialSupersolGlue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Nontrivial E]

private lemma isFracInftySupersolOn_radial_deadCore {x₀ : E} {ρ₁ ρ_R R β : ℝ}
    (hρ_R : 0 < ρ_R) {H : ℝ → ℝ} {F : E → ℝ → E → ℝ}
    (hH_cont : Continuous H) (hH_zero : ∀ s : ℝ, s ≤ 0 → H s = 0)
    (hH_top : ∃ C_top : ℝ, 0 < C_top ∧ ∃ ν_top : ℝ, 1 < ν_top ∧
      ∀ s : ℝ, s < R - ρ_R → H s ≤ C_top * (max s 0) ^ ν_top)
    (hH_reg : ∀ s ∈ Ioo 0 (R - ρ_R), ContDiffAt ℝ 2 H s ∧ 0 < deriv H s)
    (hF_zero : ∀ x ∈ ball x₀ R \ closedBall x₀ ρ₁, 0 ≤ F x (H (‖x - x₀‖ - ρ_R)) 0)
    (hH_ode : ∀ x ∈ ball x₀ R \ closedBall x₀ ρ₁, ρ_R < ‖x - x₀‖ →
      (deriv H (‖x - x₀‖ - ρ_R)) ^ (2 - β) * iteratedDeriv 2 H (‖x - x₀‖ - ρ_R) ≤
        F x (H (‖x - x₀‖ - ρ_R)) (∇ (fun y : E ↦ H (‖y - x₀‖ - ρ_R)) x)) :
    IsFracInftySupersolOn (ball x₀ R \ closedBall x₀ ρ₁) β F
      (fun x : E ↦ H (‖x - x₀‖ - ρ_R)) := by
  set Ω := ball x₀ R \ closedBall x₀ ρ₁
  have hΩ_open : IsOpen Ω := isOpen_ball.sdiff isClosed_closedBall
  set V : E → ℝ := fun x ↦ H (‖x - x₀‖ - ρ_R)
  have hV_cont : Continuous V :=
    hH_cont.comp ((continuous_norm.comp (continuous_id.sub continuous_const)).sub continuous_const)
  refine isFracInftySupersolOn_iff.mpr
    ⟨hV_cont.continuousOn.lowerSemicontinuousOn, fun x_c hx_c φ hφ ht ↦ ?_⟩
  have ht_nb := TauCeti.PDE.touchesFromBelowOn_iff.mp ht.touchesFromBelowOn
  rw [hΩ_open.nhdsWithin_eq hx_c] at ht_nb
  have hneg_hess : ∀ g : E → ℝ, TauCeti.hessianOperator (fun y ↦ -g y) x_c =
      -TauCeti.hessianOperator g x_c := fun g ↦ by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ (fun y ↦ -g y) = -∇ g from funext fun y ↦ TauCeti.gradient_neg (f := g) (x := y),
      fderiv_neg]
  have ht_up_of : ContDiffAt ℝ 2 V x_c →
      (∇ φ x_c = ∇ V x_c ∧
        ∀ v : E, ⟪v, TauCeti.hessianOperator φ x_c v⟫_ℝ ≤
          ⟪v, TauCeti.hessianOperator V x_c v⟫_ℝ) := fun hV₀ ↦ by
    obtain ⟨hg, hh⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ_open
      hV₀.neg (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ.neg <|
        TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx_c, neg_inj.mpr ht_nb.2.1,
          (ht_nb.2.2.mono fun y hy ↦ neg_le_neg hy).filter_mono nhdsWithin_le_nhds⟩)
    change ∇ (-φ) x_c = ∇ (-V) x_c at hg
    rw [TauCeti.gradient_neg, TauCeti.gradient_neg, neg_inj] at hg
    exact ⟨hg, fun v ↦ by
      have hv := hh v; rw [hneg_hess V, hneg_hess φ] at hv; simpa [real_inner_comm] using hv⟩
  rcases lt_trichotomy ‖x_c - x₀‖ ρ_R with hlt | heq | hgt
  · have hV_ev0 : V =ᶠ[𝓝 x_c] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hlt)] with _ hy
      exact hH_zero _ (sub_nonpos.mpr (mem_ball_iff_norm.mp hy).le)
    obtain ⟨hgrad_φ, hhess_φ⟩ := ht_up_of (contDiffAt_const.congr_of_eventuallyEq hV_ev0)
    have hgrad_V0 : ∇ V x_c = 0 := by
      simp only [gradient, ((hasFDerivAt_const (0 : ℝ) x_c).congr_of_eventuallyEq hV_ev0).fderiv,
        map_zero]
    have hhess_V0 : TauCeti.hessianOperator V x_c = 0 := by
      rw [← TauCeti.fderiv_gradient]
      exact ((hasFDerivAt_const (0 : E) x_c).congr_of_eventuallyEq
        ((eventually_eventually_nhds.mpr hV_ev0).mono fun y hy ↦ by
          simp only [gradient, ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hy).fderiv,
            map_zero])).fderiv
    rw [hgrad_φ, hgrad_V0]
    exact (fracInftyLowerJet_zero_nonpos β fun v ↦ by simpa [hhess_V0] using hhess_φ v).trans
      (hF_zero x_c hx_c)
  · obtain ⟨C_top, hC_pos, ν_top, hν_top, hH_le_top⟩ := hH_top
    have hrad_eq : (ρ_R + 1) - (C_top / C_top) ^ (1 / ν_top) = ρ_R := by
      rw [div_self hC_pos.ne', Real.one_rpow]; ring
    obtain ⟨hgrad_φ0, hhess_φ_le⟩ :=
      gradient_eq_zero_and_inner_hessianOperator_nonpos_of_le_deadCoreBarrier hν_top
        (by rw [hrad_eq]; exact hρ_R) (by rw [hrad_eq]; exact heq)
        hφ (ht_nb.2.1.symm.trans (hH_zero _ (by simp [heq]))) <| by
          filter_upwards [ht_nb.2.2, isOpen_ball.mem_nhds hx_c.1] with y hy hy_ball
          calc φ y ≤ V y := hy
            _ ≤ C_top * (max (‖y - x₀‖ - ρ_R) 0) ^ ν_top :=
                hH_le_top _ (sub_lt_sub_right (mem_ball_iff_norm.mp hy_ball) ρ_R)
            _ = deadCoreBarrier C_top ν_top (ρ_R + 1) C_top x₀ y := by
                rw [deadCoreBarrier_eq_deadCoreProfile, deadCoreProfile_def, hrad_eq]
    rw [hgrad_φ0]
    exact (fracInftyLowerJet_zero_nonpos β fun v ↦ by
      simpa [real_inner_comm] using hhess_φ_le v).trans (hF_zero x_c hx_c)
  · set s := ‖x_c - x₀‖ - ρ_R
    obtain ⟨hH_cd2, hH_d_pos⟩ :=
      hH_reg s ⟨sub_pos.mpr hgt, sub_lt_sub_right (mem_ball_iff_norm.mp hx_c.1) ρ_R⟩
    set h_sh : ℝ → ℝ := fun r ↦ H (r - ρ_R)
    have hsh_eq : h_sh = fun r ↦ H (-ρ_R + r) := funext fun r ↦ by dsimp [h_sh]; ring_nf
    have hsh_d1 : deriv h_sh ‖x_c - x₀‖ = deriv H s := by
      rw [hsh_eq, deriv_comp_const_add]; dsimp [s]; ring_nf
    have hsh_d2 : iteratedDeriv 2 h_sh ‖x_c - x₀‖ = iteratedDeriv 2 H s := by
      rw [hsh_eq, congrFun (iteratedDeriv_comp_const_add 2 H (-ρ_R)) ‖x_c - x₀‖]
      dsimp [s]; ring_nf
    obtain ⟨hV_cd2, -, hV_gn, hV_lap⟩ := radial_gradient_and_fracInftyLaplacian
      (sub_ne_zero.mp (norm_pos_iff.mp (hρ_R.trans hgt)))
      (show ContDiffAt ℝ 2 h_sh ‖x_c - x₀‖ from
        hH_cd2.fun_comp ‖x_c - x₀‖ (contDiffAt_id.sub contDiffAt_const))
      (Or.inr (by rw [hsh_d1]; exact hH_d_pos.ne'))
    change ContDiffAt ℝ 2 V x_c at hV_cd2
    change ‖∇ V x_c‖ = |deriv h_sh ‖x_c - x₀‖| at hV_gn
    change ‖∇ V x_c‖ ^ (-β) * TauCeti.PDE.infinityLaplacian V x_c =
      |deriv h_sh ‖x_c - x₀‖| ^ (2 - β) * iteratedDeriv 2 h_sh ‖x_c - x₀‖ at hV_lap
    rw [hsh_d1, abs_of_pos hH_d_pos] at hV_gn
    rw [hsh_d1, hsh_d2, abs_of_pos hH_d_pos] at hV_lap
    obtain ⟨hgrad_eq, hhess_le⟩ := ht_up_of hV_cd2
    have hp_ne : ∇ V x_c ≠ 0 := norm_pos_iff.mp (by rw [hV_gn]; exact hH_d_pos)
    rw [hgrad_eq]
    calc fracInftyLowerJet β (∇ V x_c) (TauCeti.hessianOperator φ x_c)
        ≤ fracInftyLowerJet β (∇ V x_c) (TauCeti.hessianOperator V x_c) :=
          fracInftyLowerJet_mono β (∇ V x_c) hhess_le
      _ = ‖∇ V x_c‖ ^ (-β) * TauCeti.PDE.infinityLaplacian V x_c := by
          rw [fracInftyLowerJet_eq_fracInftyJet_of_ne_zero β hp_ne, fracInftyJet_def,
            TauCeti.PDE.infinityLaplacian_def]
      _ = (deriv H s) ^ (2 - β) * iteratedDeriv 2 H s := hV_lap
      _ ≤ F x_c (V x_c) (∇ V x_c) := hH_ode x_c hx_c hgt

end RadialSupersolGlue

section MonotoneIntegralIterates

private def iterIntegrand (B α γ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (max (t + B) (B / 2)) ^ α * (max (h t) 0) ^ γ

private def iterInnerInt (B α γ : ℝ) (h : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, iterIntegrand B α γ h t

private def iterDerivProfile (B lam β γ α : ℝ) (h : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (max ((3 - β) * lam * iterInnerInt B α γ h τ) 0) ^ (1 / (3 - β))

private def iterOp (B lam β γ α : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s, iterDerivProfile B lam β γ α h τ

private lemma continuous_iterIntegrand {B γ : ℝ} (α : ℝ) (hB : 0 < B) (hγ : 0 ≤ γ)
    {h : ℝ → ℝ} (hh : Continuous h) : Continuous (iterIntegrand B α γ h) :=
  (((continuous_id.add continuous_const).max continuous_const).rpow_const fun _ ↦
    Or.inl ((half_pos hB).trans_le (le_max_right _ _)).ne').mul
    ((hh.max continuous_const).rpow_const fun _ ↦ Or.inr hγ)

private lemma iterIntegrand_nonneg (B α γ : ℝ) (h : ℝ → ℝ) (t : ℝ) (hB : 0 ≤ B) :
    0 ≤ iterIntegrand B α γ h t :=
  mul_nonneg (Real.rpow_nonneg ((div_nonneg hB (by norm_num)).trans (le_max_right _ _)) α)
    (Real.rpow_nonneg (le_max_right _ 0) γ)

private lemma iterIntegrand_eq_of_nonneg {B α γ : ℝ} (hB : 0 < B) {h : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hht : 0 ≤ h t) : iterIntegrand B α γ h t = (t + B) ^ α * (h t) ^ γ := by
  simp only [iterIntegrand, max_eq_left (by linarith : B / 2 ≤ t + B), max_eq_left hht]

private lemma hasDerivAt_primitive_zero {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, f x) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
    (hf.stronglyMeasurableAtFilter volume (𝓝 s)) hf.continuousAt

private lemma continuous_iterDerivProfile {B lam β γ : ℝ} (α : ℝ) (hB : 0 < B)
    (hβ3 : 0 < 3 - β) (hγ : 0 ≤ γ) {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (iterDerivProfile B lam β γ α h) :=
  ((continuous_const.mul (continuous_iff_continuousAt.mpr fun τ ↦
    (hasDerivAt_primitive_zero (continuous_iterIntegrand α hB hγ hh) τ).continuousAt)).max
    continuous_const).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hβ3).le

private lemma iterOp_basic_props {B lam β γ : ℝ} (α : ℝ) (hB : 0 < B) (hβ3 : 0 < 3 - β)
    (hγ : 0 < γ) {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_zero : ∀ t : ℝ, t ≤ 0 → h t = 0) :
    Continuous (iterOp B lam β γ α h) ∧
      (∀ s : ℝ, HasDerivAt (iterOp B lam β γ α h) (iterDerivProfile B lam β γ α h s) s) ∧
      (∀ s : ℝ, 0 ≤ iterOp B lam β γ α h s) ∧ (∀ s : ℝ, s ≤ 0 → iterOp B lam β γ α h s = 0) := by
  have hd_op := hasDerivAt_primitive_zero
    (continuous_iterDerivProfile (lam := lam) α hB hβ3 hγ.le hh_cont)
  have hop_zero : ∀ s : ℝ, s ≤ 0 → iterOp B lam β γ α h s = 0 := fun s hs ↦ by
    dsimp [iterOp]; rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_ge hs] at hτ
    have hint0 : iterInnerInt B α γ h τ = 0 := by
      dsimp [iterInnerInt]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_ge hτ.2] at ht; simp [iterIntegrand, hh_zero t ht.2, Real.zero_rpow hγ.ne']
    simp only [iterDerivProfile, hint0, mul_zero, max_self,
      Real.zero_rpow (one_div_pos.mpr hβ3).ne']
  exact ⟨continuous_iff_continuousAt.mpr fun s ↦ (hd_op s).continuousAt, hd_op,
    fun s ↦ (le_or_gt s 0).elim (fun hs ↦ (hop_zero s hs).ge) fun hs ↦
      intervalIntegral.integral_nonneg hs.le fun _ _ ↦ Real.rpow_nonneg (le_max_right _ 0) _,
    hop_zero⟩

private lemma iterOp_mono_on {B lam β γ S : ℝ} (α : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hβ3 : 0 < 3 - β) (hγ : 0 < γ) {h₁ h₂ : ℝ → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hh_le : ∀ t ∈ Icc 0 S, h₁ t ≤ h₂ t) :
    ∀ s ∈ Icc 0 S, iterOp B lam β γ α h₁ s ≤ iterOp B lam β γ α h₂ s := fun s hs ↦ by
  refine intervalIntegral.integral_mono_on hs.1
    ((continuous_iterDerivProfile (lam := lam) α hB hβ3 hγ.le hh₁).intervalIntegrable 0 s)
    ((continuous_iterDerivProfile (lam := lam) α hB hβ3 hγ.le hh₂).intervalIntegrable 0 s)
    fun τ hτ ↦ Real.rpow_le_rpow (le_max_right _ 0) (max_le_max_right 0
      (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hτ.1
        ((continuous_iterIntegrand α hB hγ.le hh₁).intervalIntegrable 0 τ)
        ((continuous_iterIntegrand α hB hγ.le hh₂).intervalIntegrable 0 τ) fun t ht ↦
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ 0)
          (max_le_max_right 0 (hh_le t ⟨ht.1, ht.2.trans (hτ.2.trans hs.2)⟩)) hγ.le)
          (Real.rpow_nonneg ((half_pos hB).le.trans (le_max_right _ _)) α))
      (mul_pos hβ3 hlam).le)) (one_div_pos.mpr hβ3).le

private lemma iterOp_upper_bound {B lam β γ α S : ℝ} (hB : 0 < B) (hlam : 0 < lam)
    (hβ3 : 0 < 3 - β) (hγ : 0 < γ) (hα : α < 0) (hS : 0 < S) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_zero : ∀ t : ℝ, t ≤ 0 → h t = 0) :
    ∃ C_top : ℝ, 0 < C_top ∧ ∃ ν_top : ℝ, 1 < ν_top ∧ ∀ s : ℝ, s < S →
      iterOp B lam β γ α h s ≤ C_top * (max s 0) ^ ν_top := by
  obtain ⟨-, -, -, hop_zero⟩ := iterOp_basic_props (lam := lam) α hB hβ3 hγ hh_cont hh_zero
  have hg_cont := continuous_iterIntegrand α hB hγ.le hh_cont
  have hcont_K := continuous_iterDerivProfile (lam := lam) α hB hβ3 hγ.le hh_cont
  obtain ⟨t_m, -, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hS.le⟩
    hh_cont.continuousOn
  set M_h : ℝ := max (h t_m) 1; have hM_h : 0 < M_h := zero_lt_one.trans_le (le_max_right _ _)
  set C₀ : ℝ := B ^ α * M_h ^ γ
  have hC₀ : 0 < C₀ := mul_pos (Real.rpow_pos_of_pos hB α) (Real.rpow_pos_of_pos hM_h γ)
  set C₁ : ℝ := ((3 - β) * lam * C₀) ^ (1 / (3 - β)); set ν_top : ℝ := 1 + 1 / (3 - β)
  have hν_top : 1 < ν_top := by dsimp [ν_top]; linarith [one_div_pos.mpr hβ3]
  refine ⟨C₁, Real.rpow_pos_of_pos (mul_pos (mul_pos hβ3 hlam) hC₀) _, ν_top, hν_top, fun s hs ↦ ?_⟩
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [hop_zero s hs0, max_eq_right hs0, Real.zero_rpow (zero_lt_one.trans hν_top).ne', mul_zero]
  · rw [max_eq_left hs0.le]
    have hK_le : ∀ τ ∈ Icc 0 s, iterDerivProfile B lam β γ α h τ ≤ C₁ * s ^ (1 / (3 - β)) :=
        fun τ hτ ↦ by
      have hin_le : iterInnerInt B α γ h τ ≤ C₀ * s := calc
        iterInnerInt B α γ h τ ≤ ∫ _ in (0 : ℝ)..τ, C₀ :=
            intervalIntegral.integral_mono_on hτ.1 (hg_cont.intervalIntegrable 0 τ)
              intervalIntegrable_const fun t ht ↦ mul_le_mul
                (Real.rpow_le_rpow_of_nonpos hB
                  ((by linarith [ht.1] : B ≤ t + B).trans (le_max_left _ _)) hα.le)
                (Real.rpow_le_rpow (le_max_right _ 0) (max_le ((isMaxOn_iff.mp ht_max t
                  ⟨ht.1, (ht.2.trans hτ.2).trans hs.le⟩).trans (le_max_left _ _)) hM_h.le) hγ.le)
                (Real.rpow_nonneg (le_max_right _ 0) γ) (Real.rpow_pos_of_pos hB α).le
        _ = C₀ * τ := by simp [intervalIntegral.integral_const, mul_comm]
        _ ≤ C₀ * s := mul_le_mul_of_nonneg_left hτ.2 hC₀.le
      have hin_mul : (3 - β) * lam * iterInnerInt B α γ h τ ≤ ((3 - β) * lam * C₀) * s := by
        rw [mul_assoc ((3 - β) * lam) C₀ s]
        exact mul_le_mul_of_nonneg_left hin_le (mul_pos hβ3 hlam).le
      calc iterDerivProfile B lam β γ α h τ
          ≤ (((3 - β) * lam * C₀) * s) ^ (1 / (3 - β)) :=
            Real.rpow_le_rpow (le_max_right _ 0) (max_le hin_mul (by positivity))
              (one_div_pos.mpr hβ3).le
        _ = C₁ * s ^ (1 / (3 - β)) := Real.mul_rpow (mul_pos (mul_pos hβ3 hlam) hC₀).le hs0.le
    calc iterOp B lam β γ α h s ≤ ∫ _ in (0 : ℝ)..s, (C₁ * s ^ (1 / (3 - β))) :=
          intervalIntegral.integral_mono_on hs0.le (hcont_K.intervalIntegrable 0 s)
            intervalIntegrable_const hK_le
      _ = C₁ * (s ^ (1 : ℝ) * s ^ (1 / (3 - β))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.rpow_one]; ring
      _ = C₁ * s ^ ν_top := by rw [← Real.rpow_add hs0]

private lemma iterOp_ode_on_pos {B lam β γ S : ℝ} (α : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hβ3 : 0 < 3 - β) (hγ : 0 < γ) {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_nn : ∀ t : ℝ, 0 ≤ h t) (hh_zero : ∀ t : ℝ, t ≤ 0 → h t = 0)
    (hh_pos : ∀ t ∈ Ioo 0 S, 0 < h t) :
    ∀ s ∈ Ioo 0 S, ContDiffAt ℝ 2 (iterOp B lam β γ α h) s ∧
      0 < deriv (iterOp B lam β γ α h) s ∧
      (deriv (iterOp B lam β γ α h) s) ^ (2 - β) *
        iteratedDeriv 2 (iterOp B lam β γ α h) s = lam * (s + B) ^ α * (h s) ^ γ := by
  obtain ⟨-, hd_op, -, -⟩ := iterOp_basic_props (lam := lam) α hB hβ3 hγ hh_cont hh_zero
  have hg_cont := continuous_iterIntegrand α hB hγ.le hh_cont
  have hd_in := hasDerivAt_primitive_zero hg_cont
  have hcd1_in : ContDiff ℝ 1 (iterInnerInt B α γ h) :=
    contDiff_one_iff_deriv.mpr ⟨fun τ ↦ (hd_in τ).differentiableAt,
      by rw [show deriv (iterInnerInt B α γ h) = iterIntegrand B α γ h from
          funext fun τ ↦ (hd_in τ).deriv]; exact hg_cont⟩
  have hderiv_op_eq : deriv (iterOp B lam β γ α h) = iterDerivProfile B lam β γ α h :=
    funext fun τ ↦ (hd_op τ).deriv
  intro s hs
  have hin_pos : 0 < iterInnerInt B α γ h s := intervalIntegral.integral_pos hs.1
    hg_cont.continuousOn (fun t _ ↦ iterIntegrand_nonneg B α γ h t hB.le)
    ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.1]⟩, by
      rw [iterIntegrand_eq_of_nonneg hB (by linarith [hs.1]) (hh_nn _)]
      exact mul_pos (Real.rpow_pos_of_pos (by linarith [hs.1]) α)
        (Real.rpow_pos_of_pos (hh_pos _ ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩) γ)⟩
  set U : Set ℝ := {τ : ℝ | 0 < (3 - β) * lam * iterInnerInt B α γ h τ}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.mul
    (continuous_iff_continuousAt.mpr fun τ ↦ (hd_in τ).continuousAt))
  have hs_U : s ∈ U := mul_pos (mul_pos hβ3 hlam) hin_pos
  have hK_eq_U : EqOn (iterDerivProfile B lam β γ α h)
      (fun τ : ℝ ↦ ((3 - β) * lam * iterInnerInt B α γ h τ) ^ (1 / (3 - β))) U :=
    fun τ hτ ↦ by
      have hτ' : 0 < (3 - β) * lam * iterInnerInt B α γ h τ := hτ
      simp only [iterDerivProfile, max_eq_left hτ'.le]
  have hop_cd2_U : ContDiffOn ℝ 2 (iterOp B lam β γ α h) U := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun τ _ ↦ (hd_op τ).differentiableAt.differentiableWithinAt, fun hω ↦ by simp at hω, ?_⟩
    rw [hderiv_op_eq]
    exact ContDiffOn.congr (fun τ (hτ : 0 < (3 - β) * lam * iterInnerInt B α γ h τ) ↦
      ((contDiffAt_const.mul hcd1_in.contDiffAt).rpow_const_of_ne hτ.ne').contDiffWithinAt)
      hK_eq_U
  have hd_K_s : HasDerivAt (iterDerivProfile B lam β γ α h)
      ((1 / (3 - β)) * ((3 - β) * lam * iterInnerInt B α γ h s) ^ (1 / (3 - β) - 1) *
        ((3 - β) * lam * iterIntegrand B α γ h s)) s := by
    have hev : iterDerivProfile B lam β γ α h =ᶠ[𝓝 s]
        fun τ ↦ ((3 - β) * lam * iterInnerInt B α γ h τ) ^ (1 / (3 - β)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hs_U, fun τ hτ ↦ hK_eq_U hτ⟩
    simpa [Function.comp_def, mul_assoc] using
      ((Real.hasDerivAt_rpow_const (p := 1 / (3 - β)) (Or.inl (ne_of_gt hs_U))).comp s
        ((hd_in s).const_mul ((3 - β) * lam))).congr_of_eventuallyEq hev
  refine ⟨hop_cd2_U.contDiffAt (hU_open.mem_nhds hs_U),
    by rw [hderiv_op_eq, hK_eq_U hs_U]; exact Real.rpow_pos_of_pos hs_U _, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_op_eq, hd_K_s.deriv, hK_eq_U hs_U,
    iterIntegrand_eq_of_nonneg hB hs.1.le (hh_nn s)]
  set A : ℝ := (3 - β) * lam * iterInnerInt B α γ h s
  have hpow1 : (A ^ (1 / (3 - β))) ^ (2 - β) = A ^ ((2 - β) / (3 - β)) := by
    rw [← Real.rpow_mul hs_U.le, one_div_mul_eq_div]
  have hpow2 : A ^ ((2 - β) / (3 - β)) * A ^ (1 / (3 - β) - 1) = 1 := by
    rw [← Real.rpow_add hs_U, show (2 - β) / (3 - β) + (1 / (3 - β) - 1) = 0 by
      field_simp [hβ3.ne']; ring, Real.rpow_zero]
  calc (A ^ (1 / (3 - β))) ^ (2 - β) *
        (1 / (3 - β) * A ^ (1 / (3 - β) - 1) * ((3 - β) * lam * ((s + B) ^ α * (h s) ^ γ)))
      = (A ^ ((2 - β) / (3 - β)) * A ^ (1 / (3 - β) - 1)) *
          ((1 / (3 - β) * (3 - β)) * (lam * (s + B) ^ α * (h s) ^ γ)) := by rw [hpow1]; ring
    _ = lam * (s + B) ^ α * (h s) ^ γ := by rw [hpow2, one_div_mul_cancel hβ3.ne']; ring

private lemma integral_posPart_rpow_eq {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) :
    ∫ t in (0 : ℝ)..s, t ^ (p - 1) = s ^ p / p := by
  have hF : ∀ t ∈ uIcc 0 s,
      HasDerivAt (fun x : ℝ ↦ (max x 0) ^ p / p) (t ^ (p - 1)) t := fun t ht ↦ by
    rw [uIcc_of_le hs] at ht
    have hd := (hasDerivAt_posPart_rpow hp t).div_const p
    rwa [max_eq_left ht.1, mul_div_cancel_left₀ _ (zero_lt_one.trans hp).ne'] at hd
  simpa [max_eq_left hs, max_self, Real.zero_rpow (zero_lt_one.trans hp).ne'] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).intervalIntegrable 0 s)

private lemma integral_rpow_Icc {p a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p + 1 ≠ 0) :
    ∫ t in a..b, t ^ p = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  have hF : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ x ^ (p + 1) / (p + 1)) (t ^ p) t := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    simpa [add_sub_cancel_right, mul_div_cancel_left₀ _ hp] using
      (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl (ha.trans_le ht.1).ne')).div_const (p + 1)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc a b) := fun t ht ↦
    (continuousAt_id.rpow continuousAt_const (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt
  simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (hcont.intervalIntegrable_of_Icc hab)

private lemma baseProfile_le_iterOp {B R S lam β γ α : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hSB : S + B ≤ R) (hlam : 0 < lam) (hβ3 : 0 < 3 - β) (hγ : 0 < γ)
    (hβγ : β + γ < 3) (hα : α < 0) :
    let c₀ := potentialCoeff lam γ β 0; let μ := potentialExp β γ 0
    let h₀ : ℝ → ℝ := fun s ↦ c₀ * R ^ (α / (3 - β - γ)) * (max s 0) ^ μ
    ∀ s ∈ Icc 0 S, h₀ s ≤ iterOp B lam β γ α h₀ s := by
  intro c₀ μ h₀ s hs
  have hden : 0 < 3 - β - γ := by linarith
  have hc₀ : 0 < c₀ := potentialCoeff_pos hlam hβγ (by linarith)
  have hμ1 : 1 < μ := one_lt_potentialExp hβγ (by linarith)
  have hμ0 : 0 < μ := zero_lt_one.trans hμ1
  have hh₀_cont : Continuous h₀ :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hμ0.le)
  have hh₀_nn : ∀ t : ℝ, 0 ≤ h₀ t := fun t ↦ by dsimp [h₀]; positivity
  obtain ⟨-, -, -, hop_zero⟩ := iterOp_basic_props (lam := lam) α hB hβ3 hγ hh₀_cont fun t ht ↦ by
    simp [h₀, max_eq_right ht, Real.zero_rpow hμ0.ne']
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp [h₀, Real.zero_rpow hμ0.ne', hop_zero 0 le_rfl]
  · have hexp_id : μ * γ + 1 = (μ - 1) * (3 - β) := by
      have hb := potentialExp_balance (α := 0) hβγ
      change (μ - 2) + (μ - 1) * (2 - β) = μ * γ + 0 at hb; linarith
    have hμ_sub_pos : 0 < μ - 1 := sub_pos.mpr hμ1
    have hcoeff_id : (3 - β) * lam * c₀ ^ γ / (μ * γ + 1) = c₀ ^ (3 - β) * μ ^ (3 - β) := by
      have hcb := potentialCoeff_balance (α := 0) hlam hβγ (by linarith)
      change c₀ ^ (3 - β) * μ ^ (3 - β) * (μ - 1) = lam * c₀ ^ γ at hcb
      rw [hexp_id]; field_simp [hμ_sub_pos.ne', hβ3.ne']; linarith
    have hK_ge : ∀ τ ∈ Icc 0 s, c₀ * μ * R ^ (α / (3 - β - γ)) * τ ^ (μ - 1) ≤
        iterDerivProfile B lam β γ α h₀ τ := fun τ hτ ↦ by
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · rw [Real.zero_rpow hμ_sub_pos.ne', mul_zero]; exact Real.rpow_nonneg (le_max_right _ 0) _
      · set C_in : ℝ := R ^ α * (c₀ * R ^ (α / (3 - β - γ))) ^ γ
        have hftc : ∫ t in (0 : ℝ)..τ, t ^ (μ * γ) = τ ^ (μ * γ + 1) / (μ * γ + 1) := by
          simpa [add_sub_cancel_right] using
            integral_posPart_rpow_eq (p := μ * γ + 1) (by linarith [mul_pos hμ0 hγ]) hτ_pos.le
        have hin_ge : C_in * (τ ^ (μ * γ + 1) / (μ * γ + 1)) ≤ iterInnerInt B α γ h₀ τ := by
          rw [← hftc, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hτ_pos.le
            (((continuous_id.rpow_const fun _ ↦ Or.inr (mul_pos hμ0 hγ).le).const_mul
              C_in).intervalIntegrable 0 τ)
            ((continuous_iterIntegrand α hB hγ.le hh₀_cont).intervalIntegrable 0 τ) fun t ht ↦ ?_
          rw [iterIntegrand_eq_of_nonneg hB ht.1 (hh₀_nn t)]
          have htR := Real.rpow_le_rpow_of_nonpos (by linarith [ht.1] : 0 < t + B)
            (by linarith [ht.2, hτ.2, hs.2] : t + B ≤ R) hα.le
          have hh₀_pow : (h₀ t) ^ γ = (c₀ * R ^ (α / (3 - β - γ))) ^ γ * t ^ (μ * γ) := by
            dsimp [h₀]; rw [max_eq_left ht.1, Real.mul_rpow (by positivity)
              (Real.rpow_nonneg ht.1 μ), ← Real.rpow_mul ht.1]
          rw [hh₀_pow]; dsimp only [C_in]
          calc R ^ α * (c₀ * R ^ (α / (3 - β - γ))) ^ γ * t ^ (μ * γ)
              ≤ (t + B) ^ α * (c₀ * R ^ (α / (3 - β - γ))) ^ γ * t ^ (μ * γ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htR (by positivity))
                  (Real.rpow_nonneg ht.1 (μ * γ))
            _ = (t + B) ^ α * ((c₀ * R ^ (α / (3 - β - γ))) ^ γ * t ^ (μ * γ)) := by ring
        have hR_exp : C_in = c₀ ^ γ * R ^ (α * (3 - β) / (3 - β - γ)) := by
          dsimp only [C_in]; rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hR.le _),
            ← Real.rpow_mul hR.le, mul_comm (R ^ α), mul_assoc, ← Real.rpow_add hR]
          congr 2; field_simp [hden.ne']; ring
        have hlhs_eq : (3 - β) * lam * (C_in * (τ ^ (μ * γ + 1) / (μ * γ + 1))) =
            (c₀ * μ * R ^ (α / (3 - β - γ)) * τ ^ (μ - 1)) ^ (3 - β) := by
          rw [hR_exp, show (3 - β) * lam * (c₀ ^ γ * R ^ (α * (3 - β) / (3 - β - γ)) *
              (τ ^ (μ * γ + 1) / (μ * γ + 1))) =
              ((3 - β) * lam * c₀ ^ γ / (μ * γ + 1)) * R ^ (α * (3 - β) / (3 - β - γ)) *
              τ ^ (μ * γ + 1) by ring, hcoeff_id, hexp_id,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ_pos.le _),
            Real.mul_rpow (mul_pos hc₀ hμ0).le (Real.rpow_nonneg hR.le _),
            Real.mul_rpow hc₀.le hμ0.le, ← Real.rpow_mul hR.le, ← Real.rpow_mul hτ_pos.le,
            show α / (3 - β - γ) * (3 - β) = α * (3 - β) / (3 - β - γ) by ring]
        have hbase_nn : 0 ≤ c₀ * μ * R ^ (α / (3 - β - γ)) * τ ^ (μ - 1) := by positivity
        calc c₀ * μ * R ^ (α / (3 - β - γ)) * τ ^ (μ - 1)
            = ((c₀ * μ * R ^ (α / (3 - β - γ)) * τ ^ (μ - 1)) ^ (3 - β)) ^ (1 / (3 - β)) := by
              rw [one_div, Real.rpow_rpow_inv hbase_nn hβ3.ne']
          _ ≤ iterDerivProfile B lam β γ α h₀ τ := Real.rpow_le_rpow
              (Real.rpow_nonneg hbase_nn _) ((hlhs_eq.symm.trans_le
                (mul_le_mul_of_nonneg_left hin_ge (mul_pos hβ3 hlam).le)).trans (le_max_left _ 0))
              (one_div_pos.mpr hβ3).le
    have hftc_out : ∫ τ in (0 : ℝ)..s, c₀ * μ * R ^ (α / (3 - β - γ)) * τ ^ (μ - 1) = h₀ s := by
      rw [intervalIntegral.integral_const_mul, integral_posPart_rpow_eq hμ1 hs_pos.le]
      dsimp [h₀]; rw [max_eq_left hs_pos.le]; field_simp [hμ0.ne']
    rw [← hftc_out]
    exact intervalIntegral.integral_mono_on hs_pos.le
      (((continuous_id.rpow_const fun _ ↦ Or.inr hμ_sub_pos.le).const_mul
        (c₀ * μ * R ^ (α / (3 - β - γ)))).intervalIntegrable 0 s)
      ((continuous_iterDerivProfile (lam := lam) α hB hβ3
        hγ.le hh₀_cont).intervalIntegrable 0 s) hK_ge

private lemma iterOp_rpow_boost {B S lam β γ α ε r a : ℝ} (hB : 0 < B) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (hBr : B ≤ ε * r) (hr_pos : 0 < r) (hlam : 0 < lam) (hβ3 : 0 < 3 - β)
    (hγ : 0 < γ) (hβγ : β + γ < 3) (hαγ : -1 < α + γ) (hα : α < 0) (ha : 0 < a) :
    let ν := potentialExp β γ α; let θ := potentialCoeff lam γ β α
    let σ := α + ν * γ; let qExp := γ / (3 - β)
    let M := ε ^ (-1 / (σ + 1) - 1 / ν)
    let κ := (1 - ε) * ((1 + ε) ^ α * (1 - ε)) ^ (1 / (3 - β))
    M * r ≤ S → ∀ {h : ℝ → ℝ}, Continuous h → (∀ t : ℝ, 0 ≤ h t) →
      (∀ t ∈ Icc r S, a * t ^ ν ≤ h t) →
      ∀ s ∈ Icc (M * r) S, (κ * θ ^ (1 - qExp) * a ^ qExp) * s ^ ν ≤ iterOp B lam β γ α h s := by
  intro ν θ σ qExp M κ hMS h hh_cont hh_nn hh_lb s hs
  have hν1 : 1 < ν := one_lt_potentialExp hβγ hαγ; have hν0 : 0 < ν := zero_lt_one.trans hν1
  have hθ0 : 0 < θ := potentialCoeff_pos hlam hβγ hαγ
  have hσ_eq : σ + 1 = (ν - 1) * (3 - β) := by
    have hb := potentialExp_balance (α := α) hβγ
    change (ν - 2) + (ν - 1) * (2 - β) = ν * γ + α at hb; dsimp [σ]; linarith
  have hσ1_pos : 0 < σ + 1 := by rw [hσ_eq]; exact mul_pos (sub_pos.mpr hν1) hβ3
  set q := ε ^ (-1 / (σ + 1)) * r; have hε_lt1 : ε < 1 := by linarith
  have hr_lt_q : r < q := lt_mul_of_one_lt_left hr_pos <| by
    rw [show -1 / (σ + 1) = -(1 / (σ + 1)) by ring, Real.rpow_neg hε0.le]
    exact (one_lt_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr
      (Real.rpow_lt_one hε0.le hε_lt1 (one_div_pos.mpr hσ1_pos))
  have hM_eq : M * r = ε ^ (-1 / ν) * q := by
    dsimp [M, q]; rw [← mul_assoc, ← Real.rpow_add hε0]; ring_nf
  have hq_lt_Mr : q < M * r := by
    rw [hM_eq]; refine lt_mul_of_one_lt_left (mul_pos (by positivity) hr_pos) ?_
    rw [show -1 / ν = -(1 / ν) by ring, Real.rpow_neg hε0.le]
    exact (one_lt_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr
      (Real.rpow_lt_one hε0.le hε_lt1 (one_div_pos.mpr hν0))
  have hg_cont := continuous_iterIntegrand α hB hγ.le hh_cont
  have hcont_K := continuous_iterDerivProfile (lam := lam) α hB hβ3 hγ.le hh_cont
  have hcoeff_θ : (3 - β) * lam / (σ + 1) = θ ^ (3 - β - γ) * ν ^ (3 - β) := by
    have hcb := potentialCoeff_balance hlam hβγ hαγ
    change θ ^ (3 - β) * ν ^ (3 - β) * (ν - 1) = lam * θ ^ γ at hcb
    have hθ_split : θ ^ (3 - β) = θ ^ (3 - β - γ) * θ ^ γ := by
      rw [← Real.rpow_add hθ0]; congr 1; ring
    have hcb' : θ ^ (3 - β - γ) * ν ^ (3 - β) * (ν - 1) = lam :=
      mul_right_cancel₀ (Real.rpow_pos_of_pos hθ0 γ).ne' (by rw [← hcb, hθ_split]; ring)
    rw [hσ_eq]; field_simp [(sub_pos.mpr hν1).ne', hβ3.ne']; linarith
  set C_K : ℝ := ((1 + ε) ^ α * (1 - ε)) ^ (1 / (3 - β)) * θ ^ (1 - qExp) * a ^ qExp
  have hC_K_pos : 0 < C_K := mul_pos (mul_pos (Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos (by linarith) α) (by linarith)) _) (Real.rpow_pos_of_pos hθ0 _))
    (Real.rpow_pos_of_pos ha _)
  have hK_ge : ∀ τ ∈ Icc q s, C_K * (ν * τ ^ (ν - 1)) ≤
      iterDerivProfile B lam β γ α h τ := fun τ hτ ↦ by
    have hr_lt_τ : r < τ := hr_lt_q.trans_le hτ.1; have hτ_pos : 0 < τ := hr_pos.trans hr_lt_τ
    have hsplit_in := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 r) (hg_cont.intervalIntegrable r τ)
    have hin_nn : 0 ≤ ∫ t in (0 : ℝ)..r, iterIntegrand B α γ h t :=
      intervalIntegral.integral_nonneg hr_pos.le fun t _ ↦ iterIntegrand_nonneg B α γ h t hB.le
    have hint_ge : (1 + ε) ^ α * a ^ γ * ((τ ^ (σ + 1) - r ^ (σ + 1)) / (σ + 1)) ≤
        iterInnerInt B α γ h τ := by
      have hcont_pow : ContinuousOn (fun t : ℝ ↦ (1 + ε) ^ α * a ^ γ * t ^ σ) (Icc r τ) :=
        continuousOn_const.mul fun t ht ↦ (continuousAt_id.rpow continuousAt_const
          (Or.inl (hr_pos.trans_le ht.1).ne')).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hr_lt_τ.le
        (hcont_pow.intervalIntegrable_of_Icc hr_lt_τ.le) (hg_cont.intervalIntegrable r τ)
        fun t ht ↦ by
          have ht0 : 0 < t := hr_pos.trans_le ht.1
          rw [iterIntegrand_eq_of_nonneg hB ht0.le (hh_nn t)]
          have htB_pow : (1 + ε) ^ α * t ^ α ≤ (t + B) ^ α := by
            rw [← Real.mul_rpow (by linarith) ht0.le]
            exact Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith [ht.1]) hα.le
          have hh_pow : a ^ γ * t ^ (ν * γ) ≤ (h t) ^ γ := by
            have hle := Real.rpow_le_rpow (by positivity)
              (hh_lb t ⟨ht.1, (ht.2.trans hτ.2).trans hs.2⟩) hγ.le
            rwa [Real.mul_rpow ha.le (Real.rpow_nonneg ht0.le ν), ← Real.rpow_mul ht0.le] at hle
          calc (1 + ε) ^ α * a ^ γ * t ^ σ
              = ((1 + ε) ^ α * t ^ α) * (a ^ γ * t ^ (ν * γ)) := by
                dsimp [σ]; rw [Real.rpow_add ht0]; ring
            _ ≤ (t + B) ^ α * (h t) ^ γ := mul_le_mul htB_pow hh_pow (by positivity) (by positivity)
      rw [intervalIntegral.integral_const_mul,
        integral_rpow_Icc hr_pos hr_lt_τ.le hσ1_pos.ne'] at hmono
      change _ ≤ ∫ t in (0 : ℝ)..τ, iterIntegrand B α γ h t; linarith
    have hrem_small : r ^ (σ + 1) ≤ ε * τ ^ (σ + 1) := by
      have hq_pow : q ^ (σ + 1) = ε⁻¹ * r ^ (σ + 1) := by
        dsimp [q]; rw [Real.mul_rpow (by positivity) hr_pos.le, ← Real.rpow_mul hε0.le,
          show -1 / (σ + 1) * (σ + 1) = -1 by field_simp [hσ1_pos.ne'], Real.rpow_neg_one]
      have hle := Real.rpow_le_rpow (hr_pos.trans hr_lt_q).le hτ.1 hσ1_pos.le
      rw [hq_pow] at hle; have hmul := mul_le_mul_of_nonneg_left hle hε0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul] at hmul
    have hlhs : (C_K * (ν * τ ^ (ν - 1))) ^ (3 - β) =
        (1 + ε) ^ α * (1 - ε) * (θ ^ (3 - β - γ) * ν ^ (3 - β)) * a ^ γ * τ ^ (σ + 1) := by
      dsimp [C_K, qExp]
      rw [Real.mul_rpow hC_K_pos.le (by positivity),
        Real.mul_rpow hν0.le (Real.rpow_nonneg hτ_pos.le _), ← Real.rpow_mul hτ_pos.le, ← hσ_eq,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg ha.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hθ0.le _), one_div,
        Real.rpow_inv_rpow (by positivity) hβ3.ne', ← Real.rpow_mul hθ0.le, ← Real.rpow_mul ha.le,
        show (1 - γ / (3 - β)) * (3 - β) = 3 - β - γ by field_simp [hβ3.ne'],
        div_mul_cancel₀ γ hβ3.ne']; ring
    have hprod_ge : (C_K * (ν * τ ^ (ν - 1))) ^ (3 - β) ≤
        (3 - β) * lam * iterInnerInt B α γ h τ := by
      rw [hlhs, ← hcoeff_θ]
      calc (1 + ε) ^ α * (1 - ε) * ((3 - β) * lam / (σ + 1)) * a ^ γ * τ ^ (σ + 1)
          = (3 - β) * lam * ((1 + ε) ^ α * a ^ γ * ((1 - ε) * τ ^ (σ + 1) / (σ + 1))) := by ring
        _ ≤ (3 - β) * lam * ((1 + ε) ^ α * a ^ γ * ((τ ^ (σ + 1) - r ^ (σ + 1)) / (σ + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by linarith) hσ1_pos.le) (by positivity))
              (mul_pos hβ3 hlam).le
        _ ≤ (3 - β) * lam * iterInnerInt B α γ h τ :=
            mul_le_mul_of_nonneg_left hint_ge (mul_pos hβ3 hlam).le
    have hbase_nn : 0 ≤ C_K * (ν * τ ^ (ν - 1)) := by positivity
    calc C_K * (ν * τ ^ (ν - 1)) = ((C_K * (ν * τ ^ (ν - 1))) ^ (3 - β)) ^ (1 / (3 - β)) := by
          rw [one_div, Real.rpow_rpow_inv hbase_nn hβ3.ne']
      _ ≤ iterDerivProfile B lam β γ α h τ := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _)
          (hprod_ge.trans (le_max_left _ 0)) (one_div_pos.mpr hβ3).le
  have hq_lt_s : q < s := hq_lt_Mr.trans_le hs.1
  have hsplit_out := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_K.intervalIntegrable 0 q) (hcont_K.intervalIntegrable q s)
  have hout_nn : 0 ≤ ∫ τ in (0 : ℝ)..q, iterDerivProfile B lam β γ α h τ :=
    intervalIntegral.integral_nonneg (hr_pos.trans hr_lt_q).le fun _ _ ↦
      Real.rpow_nonneg (le_max_right _ 0) _
  have hout_ge : C_K * (s ^ ν - q ^ ν) ≤ iterOp B lam β γ α h s := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hq_lt_s.le
      ((((continuous_id.rpow_const fun _ ↦
        Or.inr (sub_pos.mpr hν1).le).const_mul ν).const_mul C_K).intervalIntegrable q s)
      (hcont_K.intervalIntegrable q s) hK_ge
    simp only [id_eq] at hmono
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow_Icc (hr_pos.trans hr_lt_q) hq_lt_s.le (by linarith [hν0] : ν - 1 + 1 ≠ 0)]
      at hmono
    rw [show ν * ((s ^ (ν - 1 + 1) - q ^ (ν - 1 + 1)) / (ν - 1 + 1)) = s ^ ν - q ^ ν by
      rw [sub_add_cancel]; field_simp [hν0.ne']] at hmono
    change _ ≤ ∫ τ in (0 : ℝ)..s, iterDerivProfile B lam β γ α h τ; linarith
  have hrem_out : q ^ ν ≤ ε * s ^ ν := by
    have hMr_pow : (M * r) ^ ν = ε⁻¹ * q ^ ν := by
      rw [hM_eq, Real.mul_rpow (by positivity) (hr_pos.trans hr_lt_q).le,
        ← Real.rpow_mul hε0.le, show -1 / ν * ν = -1 by field_simp [hν0.ne'], Real.rpow_neg_one]
    have hmul := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_pos (by positivity) hr_pos).le hs.1 hν0.le) hε0.le
    rw [hMr_pow] at hmul; rwa [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul] at hmul
  calc (κ * θ ^ (1 - qExp) * a ^ qExp) * s ^ ν = C_K * ((1 - ε) * s ^ ν) := by
        dsimp [κ, C_K]; ring
    _ ≤ C_K * (s ^ ν - q ^ ν) := mul_le_mul_of_nonneg_left (by linarith) hC_K_pos.le
    _ ≤ iterOp B lam β γ α h s := hout_ge

/-- Radial dead-core barrier existence on arbitrarily deep outer annuli from any power-law ODE
supersolution inequality for `deadCoreProfile`. -/
theorem radial_deadCore_barrier_exists {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {kind : HamiltonianKind}
    {β c m lam γ α ρ Λ ν : ℝ} (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c)
    (hΛ : 0 < Λ) (hν1 : 1 < ν) (hlam : 0 < lam) (hρ : 0 < ρ) {x₀ : E} {u : E → ℝ}
    (hlim : Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ ν : ℝ) : EReal))
      (Bornology.cobounded E) < (Λ : EReal))
    (hode : ∀ x ∈ {y : E | 0 < ‖y - x₀‖}, ∀ ρ_R : ℝ, ρ ≤ ρ_R → ρ_R < ‖x - x₀‖ →
      let V := deadCoreProfile Λ ν ρ_R ‖x - x₀‖
      let dV := deriv (deadCoreProfile Λ ν ρ_R) ‖x - x₀‖
      let ddV := iteratedDeriv 2 (deadCoreProfile Λ ν ρ_R) ‖x - x₀‖
      dV ^ (2 - β) * ddV ≤
        c * modelHamiltonian kind m V (∇ (fun y ↦ deadCoreProfile Λ ν ρ_R ‖y - x₀‖) x) +
          lam * (‖x - x₀‖ - ρ) ^ α * (max V 0) ^ γ) :
    ∀ ρ₁ : ℝ, ρ < ρ₁ → ∃ ρ_R R : ℝ, ∃ V_R : E → ℝ,
      ρ₁ + 1 < ρ_R ∧ ρ_R < R ∧ ContinuousOn V_R (closedBall x₀ R) ∧
      (∀ x ∈ closedBall x₀ R, 0 ≤ V_R x) ∧ (∀ x ∈ closedBall x₀ ρ_R, V_R x = 0) ∧
      (∀ x ∈ Metric.sphere x₀ R, u x ≤ V_R x) ∧
      IsFracInftySupersolOn (ball x₀ R \ closedBall x₀ ρ₁) β
        (fun x r p ↦ c * modelHamiltonian kind m r p +
          lam * (‖x - x₀‖ - ρ) ^ α * (max r 0) ^ γ) V_R := by
  have hν0 : 0 < ν := zero_lt_one.trans hν1
  obtain ⟨Φ, hΦ, hsph⟩ := exists_factor_sphere_le_of_limsup_lt x₀ hΛ hν0 hlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hsph
  set θ₀ : ℝ := 1 - Φ ^ (1 / ν)
  have hθ₀_pos : 0 < θ₀ := sub_pos.mpr (Real.rpow_lt_one hΦ.1.le hΦ.2 (one_div_pos.mpr hν0))
  have hθ₀_lt1 : θ₀ < 1 := by dsimp [θ₀]; linarith [Real.rpow_pos_of_pos hΦ.1 (1 / ν)]
  intro ρ₁ hρ₁
  set R : ℝ := max (max R₀ 1) ((ρ₁ + 2) / θ₀)
  have hR_pos : 0 < R := (zero_lt_one.trans_le (le_max_right R₀ 1)).trans_le (le_max_left _ _)
  set d : ℝ := Φ * Λ * R ^ ν; set ρ_R : ℝ := R - (d / Λ) ^ (1 / ν)
  have hd_nn : 0 ≤ d := mul_nonneg (mul_nonneg hΦ.1.le hΛ.le) (Real.rpow_nonneg hR_pos.le ν)
  have hρ_R_eq : ρ_R = θ₀ * R := by
    dsimp [ρ_R, d, θ₀]
    rw [show Φ * Λ * R ^ ν / Λ = Φ * R ^ ν by field_simp [hΛ.ne'],
      Real.mul_rpow hΦ.1.le (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le,
      mul_one_div_cancel hν0.ne', Real.rpow_one]; ring
  have hρ₁_lt_ρR : ρ₁ + 1 < ρ_R := by
    have hmul : ρ₁ + 2 ≤ R * θ₀ := (div_le_iff₀ hθ₀_pos).mp (le_max_right _ _); linarith
  have hρ_R_pos : 0 < ρ_R := by linarith [hρ.trans hρ₁]
  set H : ℝ → ℝ := deadCoreProfile Λ ν 0; set V_R : E → ℝ := fun x ↦ H (‖x - x₀‖ - ρ_R)
  have hVR_eq : V_R = deadCoreBarrier Λ ν R d x₀ := by
    ext x; rw [deadCoreBarrier_eq_deadCoreProfile, deadCoreProfile_def]
    dsimp [V_R, H]; rw [deadCoreProfile_def, sub_zero]
  have hH_cont : Continuous H := deadCoreProfile_continuous Λ hν0 0
  have hH_zero : ∀ s : ℝ, s ≤ 0 → H s = 0 := fun s hs ↦ deadCoreProfile_eq_zero_of_le Λ hν0.ne' hs
  refine ⟨ρ_R, R, V_R, hρ₁_lt_ρR, by rw [hρ_R_eq]; nlinarith,
    hH_cont.continuousOn.comp ((continuous_norm.comp (continuous_id.sub continuous_const)).sub
      continuous_const).continuousOn (mapsTo_univ _ _),
    fun x _ ↦ deadCoreProfile_nonneg hΛ.le ν 0 _,
    fun x hx ↦ hH_zero _ (sub_nonpos.mpr (mem_closedBall_iff_norm.mp hx)),
    fun x hx ↦ ?_, ?_⟩
  · rw [hVR_eq, deadCoreBarrier_eq_on_sphere hΛ hν0.ne' hd_nn hx]
    exact hR₀ R ((le_max_left R₀ 1).trans (le_max_left _ _)) x hx
  · refine isFracInftySupersolOn_radial_deadCore hρ_R_pos hH_cont hH_zero
      ⟨Λ, hΛ, ν, hν1, fun s _ ↦ by dsimp [H]; rw [deadCoreProfile_def, sub_zero]⟩
      (fun s hs ↦ ?_) (fun x hx ↦ ?_) (fun x hx hgt ↦ ?_)
    · have hs_eq : H =ᶠ[𝓝 s] powerProfile Λ ν :=
        Filter.Eventually.mono (Ioi_mem_nhds hs.1) fun t ht ↦ by
          dsimp [H]; rw [deadCoreProfile_def, powerProfile_def, sub_zero, max_eq_left ht.le]
      exact ⟨(powerProfile_contDiffAt Λ ν hs.1).congr_of_eventuallyEq hs_eq,
        by rw [hs_eq.deriv_eq]; exact powerProfile_deriv_pos hΛ hν0 hs.1⟩
    · have h1 := nonneg_mul_modelHamiltonian hc hgrad m (H (‖x - x₀‖ - ρ_R)) (0 : E)
      have h2 : 0 ≤ lam * (‖x - x₀‖ - ρ) ^ α * (max (H (‖x - x₀‖ - ρ_R)) 0) ^ γ :=
        mul_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg
          (sub_pos.mpr (hρ₁.trans (not_le.mp (mem_closedBall_iff_norm.not.mp hx.2)))).le α))
          (Real.rpow_nonneg (le_max_right _ 0) γ)
      linarith
    · have hV_fun : (fun y : E ↦ H (‖y - x₀‖ - ρ_R)) =
          fun y : E ↦ deadCoreProfile Λ ν ρ_R ‖y - x₀‖ :=
        funext fun y ↦ by dsimp [H]; rw [deadCoreProfile_def, deadCoreProfile_def, sub_zero]
      have hH_ev : H =ᶠ[𝓝 (‖x - x₀‖ - ρ_R)] fun t ↦ deadCoreProfile Λ ν ρ_R (t + ρ_R) :=
        .of_forall fun t ↦ by
          dsimp [H]; rw [deadCoreProfile_def, deadCoreProfile_def, sub_zero, add_sub_cancel_right]
      have hd1 : deriv H (‖x - x₀‖ - ρ_R) = deriv (deadCoreProfile Λ ν ρ_R) ‖x - x₀‖ := by
        rw [hH_ev.deriv_eq, deriv_comp_add_const]; ring_nf
      have hd2 : iteratedDeriv 2 H (‖x - x₀‖ - ρ_R) =
          iteratedDeriv 2 (deadCoreProfile Λ ν ρ_R) ‖x - x₀‖ := by
        rw [hH_ev.iteratedDeriv_eq 2,
          congrFun (iteratedDeriv_comp_add_const 2 (deadCoreProfile Λ ν ρ_R) ρ_R) _]
        ring_nf
      have hH_eq : H (‖x - x₀‖ - ρ_R) = deadCoreProfile Λ ν ρ_R ‖x - x₀‖ := by
        dsimp [H]; rw [deadCoreProfile_def, deadCoreProfile_def, sub_zero]
      rw [hd1, hd2, hV_fun, hH_eq]
      exact hode x (hρ_R_pos.trans hgt) ρ_R (by linarith : ρ ≤ ρ_R) hgt

private lemma radial_deadCore_derivs {Λ ν ρ_R r : ℝ} (hgt : ρ_R < r) :
    deadCoreProfile Λ ν ρ_R r = powerProfile Λ ν (r - ρ_R) ∧
      deriv (deadCoreProfile Λ ν ρ_R) r = deriv (powerProfile Λ ν) (r - ρ_R) ∧
      iteratedDeriv 2 (deadCoreProfile Λ ν ρ_R) r = iteratedDeriv 2 (powerProfile Λ ν) (r - ρ_R) ∧
      ContDiffAt ℝ 2 (deadCoreProfile Λ ν ρ_R) r := by
  have hs : 0 < r - ρ_R := sub_pos.mpr hgt
  have hprof_ev : deadCoreProfile Λ ν ρ_R =ᶠ[𝓝 r] fun t ↦ powerProfile Λ ν (t - ρ_R) :=
    Filter.Eventually.mono (Ioi_mem_nhds hgt) fun t ht ↦ by
      dsimp only
      rw [deadCoreProfile_def, powerProfile_def, max_eq_left (sub_nonneg.mpr ht.le)]
  have hsub : (fun t : ℝ ↦ powerProfile Λ ν (t - ρ_R)) =
      fun t : ℝ ↦ powerProfile Λ ν (t + (-ρ_R)) := funext fun t ↦ by ring_nf
  refine ⟨by rw [deadCoreProfile_def, powerProfile_def, max_eq_left hs.le],
    by rw [hprof_ev.deriv_eq, hsub, deriv_comp_add_const]; rfl,
    by rw [hprof_ev.iteratedDeriv_eq 2, hsub,
      congrFun (iteratedDeriv_comp_add_const 2 (powerProfile Λ ν) (-ρ_R)) r]; rfl,
    ((powerProfile_contDiffAt Λ ν hs).fun_comp r
      (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq hprof_ev⟩

/-- Radial ODE supersolution inequality for the potential-dominated `deadCoreProfile` (`0 ≤ α`). -/
theorem radial_deadCore_potential_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {kind : HamiltonianKind} {β c m lam γ α ρ : ℝ}
    (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c) (hlam : 0 < lam)
    (hβγ : β + γ < 3) (hαγ : -1 < α + γ) (hα0 : 0 ≤ α) {x₀ x : E} {ρ_R : ℝ}
    (hρ_le : ρ ≤ ρ_R) (hgt : ρ_R < ‖x - x₀‖) :
    let Λ := potentialCoeff lam γ β α; let ν := potentialExp β γ α
    let V := deadCoreProfile Λ ν ρ_R ‖x - x₀‖
    let dV := deriv (deadCoreProfile Λ ν ρ_R) ‖x - x₀‖
    let ddV := iteratedDeriv 2 (deadCoreProfile Λ ν ρ_R) ‖x - x₀‖
    dV ^ (2 - β) * ddV ≤
      c * modelHamiltonian kind m V (∇ (fun y ↦ deadCoreProfile Λ ν ρ_R ‖y - x₀‖) x) +
        lam * (‖x - x₀‖ - ρ) ^ α * (max V 0) ^ γ := by
  intro Λ ν V dV ddV; set s := ‖x - x₀‖ - ρ_R; have hs : 0 < s := sub_pos.mpr hgt
  obtain ⟨hV_eq, hd1, hd2, -⟩ := radial_deadCore_derivs (Λ := Λ) (ν := ν) hgt
  have hV_nn : 0 ≤ V := deadCoreProfile_nonneg (potentialCoeff_pos hlam hβγ hαγ).le ν ρ_R _
  have hode := potentialProfile_ode hlam hβγ hαγ hs
  change iteratedDeriv 2 (powerProfile Λ ν) s * (deriv (powerProfile Λ ν) s) ^ (2 - β) =
    lam * s ^ α * (powerProfile Λ ν s) ^ γ at hode
  have hrpow_le := Real.rpow_le_rpow hs.le (by dsimp [s]; linarith : s ≤ ‖x - x₀‖ - ρ) hα0
  have hmod := nonneg_mul_modelHamiltonian hc hgrad m V
    (∇ (fun y ↦ deadCoreProfile Λ ν ρ_R ‖y - x₀‖) x)
  dsimp only [dV, ddV]; rw [hd1, hd2, mul_comm ((deriv (powerProfile Λ ν) s) ^ (2 - β)), hode]
  change lam * s ^ α * (powerProfile Λ ν s) ^ γ ≤ _; rw [← hV_eq, max_eq_left hV_nn]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hlam.le)
    (Real.rpow_nonneg hV_nn γ)]

/-- Radial ODE supersolution inequality for the gradient-dominated `deadCoreProfile`. -/
theorem radial_deadCore_grad_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {kind : HamiltonianKind} {β c m q lam γ α ρ : ℝ}
    (hc : IsActiveModelCoeff kind c q) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hlam : 0 < lam)
    {x₀ x : E} {ρ_R : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ ρ_R) (hgt : ρ_R < ‖x - x₀‖) :
    let Λ := gradCoeff |c| β m q; let ν := gradExp β m q
    let V := deadCoreProfile Λ ν ρ_R ‖x - x₀‖
    let dV := deriv (deadCoreProfile Λ ν ρ_R) ‖x - x₀‖
    let ddV := iteratedDeriv 2 (deadCoreProfile Λ ν ρ_R) ‖x - x₀‖
    dV ^ (2 - β) * ddV ≤
      c * modelHamiltonian kind m V (∇ (fun y ↦ deadCoreProfile Λ ν ρ_R ‖y - x₀‖) x) +
        lam * (‖x - x₀‖ - ρ) ^ α * (max V 0) ^ γ := by
  intro Λ ν V dV ddV; set s := ‖x - x₀‖ - ρ_R; have hs : 0 < s := sub_pos.mpr hgt
  have hΛ : 0 < Λ := gradCoeff_pos hc.abs_coeff_pos hq hmqβ
  obtain ⟨hV_eq, hd1, hd2, hcd_prof⟩ := radial_deadCore_derivs (Λ := Λ) (ν := ν) hgt
  have hV_nn : 0 ≤ V := deadCoreProfile_nonneg hΛ.le ν ρ_R _
  have hd1_pos : 0 < dV := by
    dsimp only [dV]; rw [hd1]; exact powerProfile_deriv_pos hΛ (gradExp_pos hq hmqβ) hs
  have hgn := (radial_gradient_and_fracInftyLaplacian_of_deriv_nonneg (β := β)
    (sub_ne_zero.mp (norm_pos_iff.mp ((hρ_pos.trans_le hρ_le).trans hgt))) hcd_prof
    hd1_pos.le (Or.inr hd1_pos.ne')).1
  change ‖∇ (fun y ↦ deadCoreProfile Λ ν ρ_R ‖y - x₀‖) x‖ = dV at hgn
  have hode := gradProfile_ode hc.abs_coeff_pos hq hmqβ hs
  change iteratedDeriv 2 (powerProfile Λ ν) s * (deriv (powerProfile Λ ν) s) ^ (2 - β) =
    |c| * (powerProfile Λ ν s) ^ q * (deriv (powerProfile Λ ν) s) ^ m at hode
  dsimp only [dV, ddV]; rw [hc.mul_modelHamiltonian_eq m hV_nn, hgn, hd1, hd2,
    mul_comm ((deriv (powerProfile Λ ν) s) ^ (2 - β)), hode]
  change |c| * (powerProfile Λ ν s) ^ q * (deriv (powerProfile Λ ν) s) ^ m ≤
    |c| * V ^ q * (deriv (deadCoreProfile Λ ν ρ_R) ‖x - x₀‖) ^ m + _
  rw [← hV_eq, ← hd1]
  linarith [mul_nonneg
    (mul_nonneg hlam.le (Real.rpow_nonneg (sub_pos.mpr (hρ_le.trans_lt hgt)).le α))
    (Real.rpow_nonneg (le_max_right (V : ℝ) 0) γ)]

/-- Radial dead-core barrier construction via monotone integral iterates in the `-1 - γ < α < 0`
potential-dominated regime. -/
theorem radial_iterate_barrier_exists_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {kind : HamiltonianKind}
    {β c m lam γ α ρ : ℝ} (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c)
    (hlam : 0 < lam) (hγ : 0 < γ) (hβγ : β + γ < 3) (hαγ : -1 < α + γ) (hα : α < 0) (hρ : 0 < ρ)
    {x₀ : E} {u : E → ℝ}
    (hlim : Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ potentialExp β γ α : ℝ) : EReal))
      (Bornology.cobounded E) < (potentialCoeff lam γ β α : EReal)) :
    ∀ ρ₁ : ℝ, ρ < ρ₁ → ∃ ρ_R R : ℝ, ∃ V_R : E → ℝ,
      ρ₁ + 1 < ρ_R ∧ ρ_R < R ∧ ContinuousOn V_R (closedBall x₀ R) ∧
      (∀ x ∈ closedBall x₀ R, 0 ≤ V_R x) ∧ (∀ x ∈ closedBall x₀ ρ_R, V_R x = 0) ∧
      (∀ x ∈ Metric.sphere x₀ R, u x ≤ V_R x) ∧
      IsFracInftySupersolOn (ball x₀ R \ closedBall x₀ ρ₁) β
        (fun x r p ↦ c * modelHamiltonian kind m r p +
          lam * (‖x - x₀‖ - ρ) ^ α * (max r 0) ^ γ) V_R := by
  set ν := potentialExp β γ α; set θ := potentialCoeff lam γ β α
  set μ := potentialExp β γ 0; set c₀ := potentialCoeff lam γ β 0
  have hβ3 : 0 < 3 - β := by linarith
  have hden : 0 < 3 - β - γ := by linarith
  have hν1 : 1 < ν := one_lt_potentialExp hβγ hαγ; have hν0 : 0 < ν := zero_lt_one.trans hν1
  have hθ0 : 0 < θ := potentialCoeff_pos hlam hβγ hαγ
  have hμ1 : 1 < μ := one_lt_potentialExp hβγ (by linarith)
  have hμ0 : 0 < μ := zero_lt_one.trans hμ1
  have hc₀ : 0 < c₀ := potentialCoeff_pos hlam hβγ (by linarith)
  have hν_lt_μ : ν < μ := div_lt_div_of_pos_right (by linarith) hden
  obtain ⟨Φ, hΦ, hsph⟩ := exists_factor_sphere_le_of_limsup_lt x₀ hθ0 hν0 hlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hsph
  set qExp : ℝ := γ / (3 - β)
  have hq0 : 0 < qExp := div_pos hγ hβ3; have hq1 : qExp < 1 := (div_lt_one hβ3).mpr (by linarith)
  have h1q : 0 < 1 - qExp := sub_pos.mpr hq1
  set κ_fn : ℝ → ℝ := fun ε ↦ (1 - ε) * ((1 + ε) ^ α * (1 - ε)) ^ (1 / (3 - β))
  have hκ_cont : ContinuousAt κ_fn 0 :=
    ((continuousAt_const.sub continuousAt_id).mul
      ((((continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).mul
        (continuousAt_const.sub continuousAt_id)).rpow continuousAt_const
        (Or.inl (by norm_num : ((1 + (0 : ℝ)) ^ α * (1 - 0)) ≠ 0))))
  have hL_tend : Tendsto (fun ε : ℝ ↦ κ_fn ε ^ (1 / (1 - qExp))) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hκ0 : κ_fn 0 = 1 := by simp [κ_fn]
    simpa [κ_fn] using (hκ_cont.rpow continuousAt_const (Or.inl (by simp [hκ0]))).tendsto
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ :=
    Metric.mem_nhds_iff.mp ((Metric.tendsto_nhds.mp hL_tend) (1 - Φ) (sub_pos.mpr hΦ.2))
  set ε : ℝ := min (ε₁ / 2) (1 / 4)
  have hε0 : 0 < ε := lt_min (half_pos hε₁_pos) (by norm_num)
  have hε_lt : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hΦ_lt_κ : Φ < κ_fn ε ^ (1 / (1 - qExp)) := by
    have hlt := hε₁_ball (show dist ε 0 < ε₁ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt (half_lt_self hε₁_pos))
    change dist (κ_fn ε ^ (1 / (1 - qExp))) 1 < 1 - Φ at hlt
    rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]
  set κ : ℝ := κ_fn ε
  have hκ_pos : 0 < κ := mul_pos (by linarith) (Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos (by linarith) α) (by linarith)) _)
  set L : ℝ := κ ^ (1 / (1 - qExp)) * θ
  have hL_pos : 0 < L := mul_pos (Real.rpow_pos_of_pos hκ_pos _) hθ0
  have hL_fix : κ * θ ^ (1 - qExp) * L ^ qExp = L := by
    dsimp [L]; rw [Real.mul_rpow (Real.rpow_nonneg hκ_pos.le _) hθ0.le, ← Real.rpow_mul hκ_pos.le]
    calc κ * θ ^ (1 - qExp) * (κ ^ (1 / (1 - qExp) * qExp) * θ ^ qExp)
        = (κ ^ (1 : ℝ) * κ ^ (1 / (1 - qExp) * qExp)) * (θ ^ (1 - qExp) * θ ^ qExp) := by
          rw [Real.rpow_one]; ring
      _ = κ ^ (1 / (1 - qExp)) * θ := by
          rw [← Real.rpow_add hκ_pos, ← Real.rpow_add hθ0,
            show 1 + 1 / (1 - qExp) * qExp = 1 / (1 - qExp) by field_simp [h1q.ne']; ring,
            show 1 - qExp + qExp = 1 by ring, Real.rpow_one]
  set σ : ℝ := α + ν * γ
  have hσ1_pos : 0 < σ + 1 := by
    have hb := potentialExp_balance (α := α) hβγ
    change (ν - 2) + (ν - 1) * (2 - β) = ν * γ + α at hb
    rw [show σ + 1 = (ν - 1) * (3 - β) by dsimp [σ]; linarith]
    exact mul_pos (sub_pos.mpr hν1) hβ3
  set M : ℝ := ε ^ (-1 / (σ + 1) - 1 / ν)
  have hM_gt1 : 1 < M := by
    dsimp [M]
    rw [show -1 / (σ + 1) - 1 / ν = -(1 / (σ + 1) + 1 / ν) by ring, Real.rpow_neg hε0.le]
    exact (one_lt_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr
      (Real.rpow_lt_one hε0.le (by linarith)
        (add_pos (one_div_pos.mpr hσ1_pos) (one_div_pos.mpr hν0)))
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  set A₀ : ℝ := c₀ * (1 / 2 : ℝ) ^ (μ - ν); set m_neg : ℝ := M ^ (-(μ - ν))
  have hA₀_pos : 0 < A₀ := mul_pos hc₀ (Real.rpow_pos_of_pos (by norm_num) _)
  have hm_neg_pos : 0 < m_neg := Real.rpow_pos_of_pos hM_pos _
  set η_fn : ℕ → ℝ := fun n ↦ (ε / 2) * M ^ (-(n : ℝ))
  set r0_fn : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * M ^ (-(n : ℝ))
  set a_base : ℕ → ℝ := fun n ↦ (A₀ / L) * m_neg ^ n
  set coeff_fn : ℕ → ℝ := fun n ↦ (1 - η_fn n) ^ ν * (L * (a_base n) ^ (qExp ^ n))
  have hη_lim : Tendsto η_fn atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ (ε / 2) * (M⁻¹) ^ n) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr hM_pos.le) (inv_lt_one_of_one_lt₀ hM_gt1)).const_mul (ε / 2)
    exact ht.congr fun n ↦ by
      dsimp [η_fn]; rw [Real.rpow_neg hM_pos.le, Real.rpow_natCast, inv_pow]
  have hpow_lim : Tendsto (fun n : ℕ ↦ (a_base n) ^ (qExp ^ n)) atTop (𝓝 1) := by
    have hlog_eq : ∀ n : ℕ, Real.log ((a_base n) ^ (qExp ^ n)) =
        Real.log (A₀ / L) * qExp ^ n + Real.log m_neg * ((n : ℝ) * qExp ^ n) := fun n ↦ by
      rw [Real.log_rpow (mul_pos (div_pos hA₀_pos hL_pos) (pow_pos hm_neg_pos n)),
        Real.log_mul (div_pos hA₀_pos hL_pos).ne' (pow_pos hm_neg_pos n).ne', Real.log_pow]; ring
    have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log ((a_base n) ^ (qExp ^ n))) atTop (𝓝 0) := by
      simp_rw [hlog_eq]
      simpa using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)).add
        (tendsto_const_nhds.mul (tendsto_self_mul_const_pow_of_lt_one hq0.le hq1))
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim; rw [Real.exp_zero] at hexp
    exact hexp.congr fun n ↦ Real.exp_log
      (Real.rpow_pos_of_pos (mul_pos (div_pos hA₀_pos hL_pos) (pow_pos hm_neg_pos n)) (qExp ^ n))
  have hcoeff_lim : Tendsto coeff_fn atTop (𝓝 L) := by
    have hcont1 : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ ν) 0 :=
      (continuous_const.sub continuous_id).continuousAt.rpow continuousAt_const
        (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
    have h1 : Tendsto (fun n : ℕ ↦ (1 - η_fn n) ^ ν) atTop (𝓝 1) := by
      simpa only [Function.comp_def, sub_zero, Real.one_rpow] using hcont1.tendsto.comp hη_lim
    simpa [coeff_fn] using h1.mul (tendsto_const_nhds.mul hpow_lim)
  obtain ⟨N, hN_le⟩ := eventually_atTop.mp
    (hcoeff_lim.eventually (Ioi_mem_nhds (mul_lt_mul_of_pos_right hΦ_lt_κ hθ0)))
  have hcoeff_gt : Φ * θ < coeff_fn N := hN_le N le_rfl
  set η : ℝ := η_fn N; set r₀_sc : ℝ := r0_fn N
  have hM_neg_le1 : M ^ (-(N : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hM_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hM_gt1.le (Nat.cast_nonneg N))
  have hη_pos : 0 < η := mul_pos (half_pos hε0) (Real.rpow_pos_of_pos hM_pos _)
  have hη_lt : η < 1 / 4 := ((mul_le_of_le_one_right (half_pos hε0).le hM_neg_le1).trans
    (by linarith [min_le_right (ε₁ / 2) (1 / 4)] : ε / 2 ≤ 1 / 8)).trans_lt (by norm_num)
  have hM_N_r0 : M ^ (N : ℝ) * r₀_sc = 1 / 2 := by
    dsimp [r₀_sc, r0_fn]; rw [mul_comm (1 / 2 : ℝ), ← mul_assoc, ← Real.rpow_add hM_pos,
      add_neg_cancel, Real.rpow_zero, one_mul]
  intro ρ₁ hρ₁
  set R : ℝ := max (max R₀ 1) ((ρ₁ + 2) / η)
  have hR_pos : 0 < R := (zero_lt_one.trans_le (le_max_right R₀ 1)).trans_le (le_max_left _ _)
  have hR_ge : R₀ ≤ R := (le_max_left R₀ 1).trans (le_max_left _ _)
  set ρ_R : ℝ := η * R; set S : ℝ := (1 - η) * R; set B : ℝ := ρ_R - ρ
  have hρ₁_lt_ρR : ρ₁ + 1 < ρ_R := by
    have hmul : ρ₁ + 2 ≤ R * η := (div_le_iff₀ hη_pos).mp (le_max_right _ _); linarith
  have hρ_lt_ρR : ρ < ρ_R := by linarith [hρ.trans hρ₁]
  have hB_pos : 0 < B := sub_pos.mpr hρ_lt_ρR; have hS_pos : 0 < S := mul_pos (by linarith) hR_pos
  have hSB : S + B ≤ R := by dsimp [S, B, ρ_R]; linarith
  have hR_sub_ρR : R - ρ_R = S := by dsimp [S, ρ_R]; ring
  set h₀ : ℝ → ℝ := fun s ↦ c₀ * R ^ (α / (3 - β - γ)) * (max s 0) ^ μ
  set h_seq : ℕ → (ℝ → ℝ) := fun k ↦ Nat.iterate (iterOp B lam β γ α) k h₀
  have hseq_succ : ∀ k : ℕ, h_seq (k + 1) = iterOp B lam β γ α (h_seq k) := fun k ↦
    Function.iterate_succ_apply' (iterOp B lam β γ α) k h₀
  have hh₀_cont : Continuous h₀ :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hμ0.le)
  have hseq_props : ∀ k : ℕ, Continuous (h_seq k) ∧ (∀ t : ℝ, 0 ≤ h_seq k t) ∧
      (∀ t : ℝ, t ≤ 0 → h_seq k t = 0) ∧ (∀ t ∈ Icc 0 S, h_seq k t ≤ h_seq (k + 1) t) := fun k ↦ by
    induction k with
    | zero =>
      simp only [h_seq, Function.iterate_zero, id_eq]
      refine ⟨hh₀_cont, fun t ↦ by dsimp only [h₀]; positivity,
        fun t ht ↦ by dsimp only [h₀]; rw [max_eq_right ht, Real.zero_rpow hμ0.ne', mul_zero],
        fun t ht ↦ ?_⟩
      change h₀ t ≤ h_seq (0 + 1) t; rw [hseq_succ 0]
      exact baseProfile_le_iterOp hB_pos hR_pos hSB hlam hβ3 hγ hβγ hα t ht
    | succ k ih =>
      rcases ih with ⟨hk_cont, _, hk_zero, hk_mono⟩
      obtain ⟨h1, -, h3, h4⟩ := iterOp_basic_props (lam := lam) α hB_pos hβ3 hγ hk_cont hk_zero
      refine ⟨hseq_succ k ▸ h1, fun t ↦ (hseq_succ k).symm ▸ h3 t,
        fun t ht ↦ (hseq_succ k).symm ▸ h4 t ht, fun t ht ↦ ?_⟩
      rw [hseq_succ (k + 1), hseq_succ k]
      exact iterOp_mono_on α hB_pos hlam hβ3 hγ hk_cont h1
        (fun u hu ↦ (hseq_succ k).symm ▸ hk_mono u hu) t ht
  have hseq_pos : ∀ k : ℕ, ∀ t ∈ Ioo 0 S, 0 < h_seq k t := fun k t ht ↦ by
    induction k with
    | zero =>
      simp only [h_seq, Function.iterate_zero, id_eq]; dsimp only [h₀]
      have ht0 : 0 < t := ht.1; rw [max_eq_left ht0.le]; positivity
    | succ k ih => exact ih.trans_le ((hseq_props k).2.2.2 t ⟨ht.1.le, ht.2.le⟩)
  set r_seq : ℕ → ℝ := fun k ↦ M ^ (k : ℝ) * (r₀_sc * R)
  have hr_seq_pos : ∀ k : ℕ, 0 < r_seq k := fun k ↦ by dsimp [r_seq]; positivity
  have hB_le_r0 : B ≤ ε * r_seq 0 := by
    dsimp [B, ρ_R, r_seq, r₀_sc, r0_fn, η, η_fn]; rw [Nat.cast_zero, Real.rpow_zero, one_mul]
    have hmul : (ε / 2) * M ^ (-(N : ℝ)) * R ≤ ε * ((1 / 2) * M ^ (-(N : ℝ)) * R) := by
      ring_nf; rfl
    linarith
  have hr_seq_mono : ∀ k : ℕ, r_seq 0 ≤ r_seq k := fun k ↦ by
    dsimp [r_seq]; rw [Nat.cast_zero, Real.rpow_zero, one_mul]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hM_gt1.le k.cast_nonneg)
  have hR_exp_id : α / (3 - β - γ) + (μ - ν) = 0 := by
    dsimp [μ, ν]; rw [potentialExp_def, potentialExp_def]; field_simp [hden.ne']; ring
  set c_start : ℝ := A₀ * m_neg ^ N; set c_seq : ℕ → ℝ := fun k ↦ L * ((c_start / L) ^ (qExp ^ k))
  have hc_start_pos : 0 < c_start := mul_pos hA₀_pos (pow_pos hm_neg_pos N)
  have hc_seq_0 : c_seq 0 = c_start := by
    dsimp [c_seq]; rw [pow_zero, Real.rpow_one]; field_simp [hL_pos.ne']
  have hc_seq_step : ∀ k : ℕ, κ * θ ^ (1 - qExp) * (c_seq k) ^ qExp = c_seq (k + 1) := fun k ↦ by
    have hcs_pos : 0 < c_start / L := div_pos hc_start_pos hL_pos
    dsimp [c_seq]; rw [Real.mul_rpow hL_pos.le (Real.rpow_nonneg hcs_pos.le _),
      ← Real.rpow_mul hcs_pos.le, pow_succ', mul_comm (qExp ^ k) qExp,
      ← mul_assoc (κ * θ ^ (1 - qExp)), hL_fix]
  have hstep_lb : ∀ k : ℕ, ∀ t ∈ Icc (r_seq k) S, c_seq k * t ^ ν ≤ h_seq k t := fun k ↦ by
    induction k with
    | zero =>
      intro t ht; have ht_pos : 0 < t := (hr_seq_pos 0).trans_le ht.1; rw [hc_seq_0]
      have hr0_ge : (1 / 2 : ℝ) * M ^ (-(N : ℝ)) * R ≤ t := by
        have hr0_eq : r_seq 0 = (1 / 2 : ℝ) * M ^ (-(N : ℝ)) * R := by
          dsimp [r_seq, r₀_sc, r0_fn]; rw [Nat.cast_zero, Real.rpow_zero, one_mul]
        linarith [ht.1]
      have hpow : (1 / 2 : ℝ) ^ (μ - ν) * m_neg ^ N ≤ (t / R) ^ (μ - ν) := by
        have hm_pow : m_neg ^ N = (M ^ (-(N : ℝ))) ^ (μ - ν) := by
          dsimp [m_neg]; rw [← Real.rpow_natCast (M ^ (-(μ - ν))) N, ← Real.rpow_mul hM_pos.le,
            ← Real.rpow_mul hM_pos.le, show -(μ - ν) * N = -(N : ℝ) * (μ - ν) by ring]
        rw [hm_pow, ← Real.mul_rpow (by norm_num) (Real.rpow_nonneg hM_pos.le _)]
        exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hR_pos).mpr hr0_ge)
          (sub_pos.mpr hν_lt_μ).le
      calc c_start * t ^ ν = c₀ * ((1 / 2 : ℝ) ^ (μ - ν) * m_neg ^ N) * t ^ ν := by
            dsimp [c_start, A₀]; ring
        _ ≤ c₀ * (t / R) ^ (μ - ν) * t ^ ν := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hc₀.le) (Real.rpow_nonneg ht_pos.le ν)
        _ = h₀ t := by
            dsimp [h₀]; rw [max_eq_left ht_pos.le, Real.div_rpow ht_pos.le hR_pos.le]
            have ht_id : t ^ (μ - ν) * t ^ ν = t ^ μ := by
              rw [← Real.rpow_add ht_pos]; congr 1; ring
            have hR_id : R ^ (-(μ - ν)) = R ^ (α / (3 - β - γ)) := by congr 1; linarith [hR_exp_id]
            calc c₀ * (t ^ (μ - ν) / R ^ (μ - ν)) * t ^ ν
                = c₀ * R ^ (-(μ - ν)) * (t ^ (μ - ν) * t ^ ν) := by
                  rw [Real.rpow_neg hR_pos.le]; ring
              _ = c₀ * R ^ (α / (3 - β - γ)) * t ^ μ := by rw [hR_id, ht_id]
    | succ k ih =>
      intro t ht
      have hMr_eq : M * r_seq k = r_seq (k + 1) := by
        dsimp [r_seq]; rw [← mul_assoc, Nat.cast_succ, Real.rpow_add hM_pos, Real.rpow_one,
          mul_comm M]
      have hboost := iterOp_rpow_boost hB_pos hε0 hε_lt
        (hB_le_r0.trans (mul_le_mul_of_nonneg_left (hr_seq_mono k) hε0.le))
        (hr_seq_pos k) hlam hβ3 hγ hβγ hαγ hα
        (mul_pos hL_pos (Real.rpow_pos_of_pos (div_pos hc_start_pos hL_pos) _))
        (by rw [hMr_eq]; exact ht.1.trans ht.2) (hseq_props k).1 (hseq_props k).2.1 ih t
        (by rw [hMr_eq]; exact ht)
      rw [hc_seq_step, ← hseq_succ k] at hboost; exact hboost
  set H : ℝ → ℝ := h_seq (N + 1); set V_R : E → ℝ := fun x ↦ H (‖x - x₀‖ - ρ_R)
  have hH_cont : Continuous H := (hseq_props (N + 1)).1
  have hH_zero : ∀ s : ℝ, s ≤ 0 → H s = 0 := (hseq_props (N + 1)).2.2.1
  refine ⟨ρ_R, R, V_R, hρ₁_lt_ρR, by dsimp [ρ_R]; nlinarith,
    hH_cont.continuousOn.comp ((continuous_norm.comp (continuous_id.sub continuous_const)).sub
      continuous_const).continuousOn (mapsTo_univ _ _),
    fun x _ ↦ (hseq_props (N + 1)).2.1 _,
    fun x hx ↦ hH_zero _ (sub_nonpos.mpr (mem_closedBall_iff_norm.mp hx)),
    fun x hx ↦ ?_, ?_⟩
  · have hS_mem : S ∈ Icc (r_seq N) S :=
      ⟨by rw [show r_seq N = (1 / 2 : ℝ) * R by dsimp [r_seq]; rw [← mul_assoc, hM_N_r0]]
          exact mul_le_mul_of_nonneg_right (by linarith) hR_pos.le, le_rfl⟩
    rw [show V_R x = H S by dsimp [V_R]; rw [mem_sphere_iff_norm.mp hx, hR_sub_ρR]]
    calc u x ≤ Φ * θ * R ^ ν := hR₀ R hR_ge x hx
      _ ≤ coeff_fn N * R ^ ν :=
          mul_le_mul_of_nonneg_right hcoeff_gt.le (Real.rpow_nonneg hR_pos.le ν)
      _ = c_seq N * S ^ ν := by
          dsimp only [coeff_fn, c_seq, c_start, a_base, S, η]
          rw [Real.mul_rpow (by linarith) hR_pos.le, div_mul_eq_mul_div]; ring
      _ ≤ h_seq N S := hstep_lb N S hS_mem
      _ ≤ H S := (hseq_props N).2.2.2 S ⟨hS_pos.le, le_rfl⟩
  · obtain ⟨C_top, hC_pos, ν_top, hν_top, htop⟩ :=
      iterOp_upper_bound hB_pos hlam hβ3 hγ hα hS_pos (hseq_props N).1 (hseq_props N).2.2.1
    refine isFracInftySupersolOn_radial_deadCore
        (hρ.trans (hρ₁.trans (by linarith : ρ₁ < ρ_R)))
        hH_cont hH_zero ⟨C_top, hC_pos, ν_top, hν_top, fun s hs ↦ by
          dsimp [H]; rw [hseq_succ N]; exact htop s (by linarith)⟩
        (fun s hs ↦ ?_) (fun x hx ↦ ?_) (fun x hx hgt ↦ ?_)
    · obtain ⟨hcd, hd_pos, _⟩ := iterOp_ode_on_pos α hB_pos hlam hβ3 hγ (hseq_props N).1
        (hseq_props N).2.1 (hseq_props N).2.2.1 (hseq_pos N) s (by rw [hR_sub_ρR] at hs; exact hs)
      rw [← hseq_succ N] at hcd hd_pos; exact ⟨hcd, hd_pos⟩
    · have h1 := nonneg_mul_modelHamiltonian hc hgrad m (H (‖x - x₀‖ - ρ_R)) (0 : E)
      have h2 : 0 ≤ lam * (‖x - x₀‖ - ρ) ^ α * (max (H (‖x - x₀‖ - ρ_R)) 0) ^ γ :=
        mul_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg
          (sub_pos.mpr (hρ₁.trans (not_le.mp (mem_closedBall_iff_norm.not.mp hx.2)))).le α))
          (Real.rpow_nonneg (le_max_right _ 0) γ)
      linarith
    · set s := ‖x - x₀‖ - ρ_R
      have hs_mem : s ∈ Ioo 0 S := ⟨sub_pos.mpr hgt, by
        rw [← hR_sub_ρR]; exact sub_lt_sub_right (mem_ball_iff_norm.mp hx.1) ρ_R⟩
      obtain ⟨_, _, hode_N⟩ := iterOp_ode_on_pos α hB_pos hlam hβ3 hγ (hseq_props N).1
        (hseq_props N).2.1 (hseq_props N).2.2.1 (hseq_pos N) s hs_mem
      rw [← hseq_succ N] at hode_N
      have hle_N : h_seq N s ≤ H s := (hseq_props N).2.2.2 s ⟨hs_mem.1.le, hs_mem.2.le⟩
      have hpow_le : (h_seq N s) ^ γ ≤ (max (H s) 0) ^ γ := by
        rw [max_eq_left ((hseq_props (N + 1)).2.1 s)]
        exact Real.rpow_le_rpow ((hseq_props N).2.1 s) hle_N hγ.le
      have hmod := nonneg_mul_modelHamiltonian hc hgrad m (H s)
        (∇ (fun y ↦ H (‖y - x₀‖ - ρ_R)) x)
      have hB_s : s + B = ‖x - x₀‖ - ρ := by dsimp [s, B]; ring
      change (deriv (h_seq (N + 1)) s) ^ (2 - β) * iteratedDeriv 2 (h_seq (N + 1)) s =
        lam * (s + B) ^ α * (h_seq N s) ^ γ at hode_N
      change (deriv (h_seq (N + 1)) s) ^ (2 - β) * iteratedDeriv 2 (h_seq (N + 1)) s ≤ _
      rw [hode_N, hB_s]
      linarith [mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg hlam.le (Real.rpow_nonneg (sub_pos.mpr (hρ_lt_ρR.trans hgt)).le α))]

end MonotoneIntegralIterates

end BarrierConstruction

end Papers.arxiv_2511_16116
