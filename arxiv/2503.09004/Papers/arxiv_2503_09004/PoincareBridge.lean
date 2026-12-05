module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09004.Melnikov
public import Papers.arxiv_2503_09004.RiccatiZeros
public import Mathlib.Data.Set.Card

import PaperLib.Dynamics.Flow.IsochronousAveraging.IterateIsolation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Poincaré Return-Map Correspondence and Limit-Cycle Bounds for System `(1.6)`

This module bridges `poincareH` and `melnikovSlope` from `Melnikov` with planar periodic orbits and
isolated limit cycles of system `(1.6)_ε` in `{x < 0} \ {(-1, 0)}`, and lifts the
Abelian-integral zero bounds and simple-zero persistence to limit-cycle bounds:

1. **Planar periodic orbits and limit cycles**: `annulusStrip`, `isOpen_annulusIoo`,
   `IsPlanarPeriodicOrbit`, `IsLimitCycle`.
2. **Uniform angular velocity and return-map correspondence**:
   `exists_uniform_polar_bounds`, `orbitTrace`, `neg_uOfH_mem_orbitTrace`,
   `orbitH_oscillation_le`, `exists_periodicOrbit_of_fixedPt`, `periodicOrbit_correspondence`,
   `exists_unique_fixedPt_of_periodicOrbit`.
3. **Upper and lower bounds on limit cycles**:
   `iteratedDeriv_analyticOrderNatAt_ne_zero`, `card_zeros_melnikovSlope_le`,
   `limitCycles_upper_bound`, `limitCycles_upper_bound_le_two`, `limitCycles_upper_bound_odd`,
   `exists_limitCycles_of_simple_zeros`.

## Source correspondence

* `main.tex`: Section 1 (`(1.6)`–`(1.8)` and Theorem 1.1) and
  Section 3.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2503_09004

/-! ### 1. Planar Periodic Orbits and Limit Cycles on `{x < 0} \ {(-1, 0)}` -/

section PlanarOrbits

/-- Energy annulus strip `{(x, y) : x < 0 ∧ H(x, y) ∈ [h₁, h₂]}` in the left half-plane. -/
def annulusStrip (h₁ h₂ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 < 0 ∧ firstIntegralH p.1 p.2 ∈ Icc h₁ h₂}

lemma annulusStrip_def (h₁ h₂ : ℝ) :
    annulusStrip h₁ h₂ = {p : ℝ × ℝ | p.1 < 0 ∧ firstIntegralH p.1 p.2 ∈ Icc h₁ h₂} := by
  rw [annulusStrip]

@[simp]
lemma mem_annulusStrip {h₁ h₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ annulusStrip h₁ h₂ ↔ p.1 < 0 ∧ firstIntegralH p.1 p.2 ∈ Icc h₁ h₂ := by
  rw [annulusStrip_def]; rfl

/-- Open energy annulus `{(x, y) : x < 0 ∧ H(x, y) ∈ (a, b)}`. -/
lemma isOpen_annulusIoo (a b : ℝ) :
    IsOpen {p : ℝ × ℝ | p.1 < 0 ∧ firstIntegralH p.1 p.2 ∈ Ioo a b} := by
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ firstIntegralH p.1 p.2)
      {p : ℝ × ℝ | p.1 < 0} := by
    have heq : (fun p : ℝ × ℝ ↦ firstIntegralH p.1 p.2) = fun p ↦
        (1 / 16 : ℝ) * p.1 ^ (-2 : ℤ) * (p.1 - 1) ^ 2 * ((p.1 + 1) ^ 2 + 4 * p.2 ^ 2) := by
      ext p; exact firstIntegralH_def p.1 p.2
    rw [heq]
    exact ((continuousOn_const.mul (continuous_fst.continuousOn.zpow₀ (-2)
      fun (p : ℝ × ℝ) (hp : p.1 < 0) ↦ Or.inl hp.ne)).mul
      ((continuous_fst.sub continuous_const).continuousOn.pow 2)).mul
      (((continuous_fst.add continuous_const).pow 2).add
        (continuous_const.mul (continuous_snd.pow 2))).continuousOn
  exact hH_cont.isOpen_inter_preimage (isOpen_Iio.preimage continuous_fst) isOpen_Ioo

/-- A genuine `T`-periodic planar orbit of system `(1.6)_ε` lying in `{x < 0} \ {(-1, 0)}`. -/
def IsPlanarPeriodicOrbit (f : ℝ → ℝ) (ε T : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧
    (∀ t : ℝ, HasDerivAt γ (sys16Field f ε (γ t)) t) ∧
    (∀ t : ℝ, (γ t).1 < 0 ∧ γ t ≠ (-1, 0))

lemma isPlanarPeriodicOrbit_def (f : ℝ → ℝ) (ε T : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsPlanarPeriodicOrbit f ε T γ ↔
      0 < T ∧ Function.Periodic γ T ∧
        (∀ t : ℝ, HasDerivAt γ (sys16Field f ε (γ t)) t) ∧
        (∀ t : ℝ, (γ t).1 < 0 ∧ γ t ≠ (-1, 0)) := by
  rw [IsPlanarPeriodicOrbit]

/-- A genuine limit cycle of system `(1.6)_ε` in `{x < 0} \ {(-1, 0)}`: the trace of a planar
periodic orbit isolated among planar periodic-orbit traces by an open neighborhood `U`. -/
def IsLimitCycle (f : ℝ → ℝ) (ε : ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  (∃ T γ, IsPlanarPeriodicOrbit f ε T γ ∧ Set.range γ = Γ) ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧
      ∀ T' γ', IsPlanarPeriodicOrbit f ε T' γ' → Set.range γ' ⊆ U → Set.range γ' = Γ

lemma isLimitCycle_def (f : ℝ → ℝ) (ε : ℝ) (Γ : Set (ℝ × ℝ)) :
    IsLimitCycle f ε Γ ↔
      (∃ T γ, IsPlanarPeriodicOrbit f ε T γ ∧ Set.range γ = Γ) ∧
        ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧
          ∀ T' γ', IsPlanarPeriodicOrbit f ε T' γ' → Set.range γ' ⊆ U → Set.range γ' = Γ := by
  rw [IsLimitCycle]

private lemma range_add_const {α : Type*} (γ : ℝ → α) (t₀ : ℝ) :
    Set.range (fun t ↦ γ (t + t₀)) = Set.range γ := by
  ext p; simp only [Set.mem_range]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t + t₀, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t - t₀, by simpa [sub_add_cancel] using ht⟩⟩

private lemma isPlanarPeriodicOrbit_shift {f : ℝ → ℝ} {ε T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsPlanarPeriodicOrbit f ε T γ) (t₀ : ℝ) :
    IsPlanarPeriodicOrbit f ε T (fun t ↦ γ (t + t₀)) := by
  refine ⟨hγ.1, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ hγ.2.2.2 (t + t₀)⟩
  · dsimp only
    rw [show t + T + t₀ = (t + t₀) + T by ring]
    exact hγ.2.1 (t + t₀)
  · exact ((hγ.2.2.1 (t + t₀)).scomp t ((hasDerivAt_id' t).add_const t₀)).congr_deriv
      (one_smul ℝ _)

end PlanarOrbits

/-! ### 2. Uniform Polar Bounds and Poincaré Return-Map Correspondence -/

section Correspondence

private lemma polarThetaSpeed_periodic (f : ℝ → ℝ) (H ε : ℝ) :
    Function.Periodic (fun θ ↦ polarThetaSpeed f θ H ε) (2 * π) := fun θ ↦ by
  simp only [polarThetaSpeed_def, (polarPoint_periodic H) θ, Real.sin_add_two_pi,
    Real.cos_add_two_pi]

private lemma polarHSpeed_periodic (f : ℝ → ℝ) (H ε : ℝ) :
    Function.Periodic (fun θ ↦ polarHSpeed f θ H ε) (2 * π) := fun θ ↦ by
  simp only [polarHSpeed_def, (polarPoint_periodic H) θ, polarThetaSpeed_periodic f H ε θ]

private lemma polarHSpeedNorm_periodic (f : ℝ → ℝ) (H ε : ℝ) :
    Function.Periodic (fun θ ↦ polarHSpeedNorm f θ H ε) (2 * π) := fun θ ↦ by
  simp only [polarHSpeedNorm_def, (polarPoint_periodic H) θ, polarThetaSpeed_periodic f H ε θ]

private lemma polarThetaSpeed_add_int_mul (f : ℝ → ℝ) (θ H ε : ℝ) (k : ℤ) :
    polarThetaSpeed f (θ + (k : ℝ) * (2 * π)) H ε = polarThetaSpeed f θ H ε :=
  (polarThetaSpeed_periodic f H ε).int_mul k θ

private lemma polarHSpeed_add_int_mul (f : ℝ → ℝ) (θ H ε : ℝ) (k : ℤ) :
    polarHSpeed f (θ + (k : ℝ) * (2 * π)) H ε = polarHSpeed f θ H ε :=
  (polarHSpeed_periodic f H ε).int_mul k θ

private lemma polarHSpeedNorm_add_int_mul (f : ℝ → ℝ) (θ H ε : ℝ) (k : ℤ) :
    polarHSpeedNorm f (θ + (k : ℝ) * (2 * π)) H ε = polarHSpeedNorm f θ H ε :=
  (polarHSpeedNorm_periodic f H ε).int_mul k θ

private lemma polarPoint_add_int_mul (θ H : ℝ) (k : ℤ) :
    polarPoint (θ + (k : ℝ) * (2 * π)) H = polarPoint θ H :=
  (polarPoint_periodic H).int_mul k θ

private def wrapTwoPi (θ : ℝ) : ℝ := θ - (2 * π) * (⌊θ / (2 * π)⌋ : ℝ)

private lemma wrapTwoPi_eq_add_int (θ : ℝ) :
    θ = wrapTwoPi θ + (⌊θ / (2 * π)⌋ : ℤ) * (2 * π) := by
  dsimp only [wrapTwoPi]; ring

private lemma wrapTwoPi_shift_eq (θ : ℝ) :
    ∃ k : ℤ, θ = wrapTwoPi θ + (k : ℝ) * (2 * π) :=
  ⟨⌊θ / (2 * π)⌋, wrapTwoPi_eq_add_int θ⟩

private lemma wrapTwoPi_mem_Ico (θ : ℝ) : wrapTwoPi θ ∈ Ico 0 (2 * π) := by
  have h2pi := Real.two_pi_pos
  have heq : wrapTwoPi θ = (2 * π) * Int.fract (θ / (2 * π)) := by
    rw [wrapTwoPi, Int.fract, mul_sub, mul_div_cancel₀ _ h2pi.ne']
  rw [heq]
  exact ⟨mul_nonneg h2pi.le (Int.fract_nonneg _), by nlinarith [Int.fract_lt_one (θ / (2 * π))]⟩

private lemma wrapTwoPi_periodic : Function.Periodic wrapTwoPi (2 * π) := fun θ ↦ by
  rw [wrapTwoPi, wrapTwoPi, add_div, div_self Real.two_pi_pos.ne', Int.floor_add_one,
    Int.cast_add, Int.cast_one]
  ring

private lemma wrapTwoPi_eq_self {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * π)) : wrapTwoPi θ = θ := by
  have hfl : ⌊θ / (2 * π)⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg hθ.1 Real.two_pi_pos.le, (div_lt_one Real.two_pi_pos).mpr hθ.2⟩
  simp [wrapTwoPi, hfl]

private lemma tendsto_atTop_atBot_of_hasDerivAt_ge {f f' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, c ≤ f' x) :
    Tendsto f atTop atTop ∧ Tendsto f atBot atBot := by
  have hderiv : ∀ x, c ≤ deriv f x := fun x ↦ by rw [(hf x).deriv]; exact hf' x
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hdiff : Differentiable ℝ f := fun x ↦ (hf x).differentiableAt
  refine ⟨?_, ?_⟩
  · refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      ((tendsto_const_nhds.pos_mul_atTop hc tendsto_id).atTop_add (tendsto_const_nhds (x := f 0)))
    have hm := convex_univ.mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
      hdiff.differentiableOn (fun y _ ↦ hderiv y) 0 trivial x trivial hx
    change c * x + f 0 ≤ f x; linarith
  · refine tendsto_atBot_mono' atBot ((eventually_le_atBot (0 : ℝ)).mono fun x hx ↦ ?_)
      ((tendsto_const_nhds.pos_mul_atBot hc tendsto_id).atBot_add (tendsto_const_nhds (x := f 0)))
    have hm := convex_univ.mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
      hdiff.differentiableOn (fun y _ ↦ hderiv y) x trivial 0 trivial hx
    change f x ≤ c * x + f 0; linarith

/-- Uniform bounds on the weighted polar angular velocity `polarThetaSpeed`, normalized energy speed
`polarHSpeedNorm`, and planar angular velocity `polarThetaSpeedXY` over `annulusStrip h₁ h₂` for
all sufficiently small perturbations `|ε| < ε₁`. -/
theorem exists_uniform_polar_bounds {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (_hh₁₂ : h₁ ≤ h₂) :
    ∃ ε₁ Mθ CH : ℝ, 0 < ε₁ ∧ ε₁ ≤ poincareEps f h₁ h₂ ∧ 0 < Mθ ∧ 0 ≤ CH ∧
      (∀ ε, |ε| < ε₁ → ∀ θ : ℝ, ∀ H ∈ Icc (h₁ / 2) (h₂ + 1),
        1 / 4 ≤ polarThetaSpeed f θ H ε ∧ polarThetaSpeed f θ H ε ≤ Mθ ∧
        |polarHSpeedNorm f θ H ε| ≤ CH) ∧
      (∀ p ∈ annulusStrip h₁ h₂, ∀ ε, |ε| < ε₁ →
        1 / 4 ≤ polarThetaSpeedXY f ε p) := by
  let K₀ : Set (ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc (h₁ / 2) (h₂ + 1)
  have hK₀ : IsCompact K₀ := isCompact_Icc.prod isCompact_Icc
  have hpert_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      f (polarPoint p.1 p.2).1 * Real.sin p.1 * Real.cos p.1) K₀ := by
    have hpt : ContinuousOn (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) K₀ :=
      (contDiffOn_polarPoint (m := 0)).continuousOn.comp
        (continuous_fst.prodMk
          (continuous_snd.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
        fun p hp ↦ ⟨trivial, (half_pos hh₁).trans_le hp.2.1, trivial⟩
    exact ((hf.continuous.comp_continuousOn hpt.fst).mul
      (Real.continuous_sin.comp continuous_fst).continuousOn).mul
      (Real.continuous_cos.comp continuous_fst).continuousOn
  obtain ⟨M₀, hM₀⟩ := hK₀.exists_bound_of_continuousOn hpert_cont
  let ε₁ : ℝ := min (poincareEps f h₁ h₂) (1 / (4 * (|M₀| + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (poincareEps_pos f h₁ h₂) (by positivity)
  let K_full : Set (ℝ × ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc (h₁ / 2) (h₂ + 1) ×ˢ Icc (-ε₁) ε₁
  have hK_full : IsCompact K_full := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have htheta_lb_full : ∀ z ∈ K_full, (1 / 4 : ℝ) ≤ polarThetaSpeed f z.1 z.2.1 z.2.2 := by
    rintro ⟨θ, H, ε⟩ ⟨hθ, hH, hε⟩
    rw [polarThetaSpeed_def]
    have hΩ_ge : 1 / 2 ≤ polarOmega0 (polarPoint θ H).1 := half_le_polarOmega0 _
    have hM_le : |f (polarPoint θ H).1 * Real.sin θ * Real.cos θ| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using hM₀ (θ, H) ⟨hθ, hH⟩
    have hε_le : |ε| ≤ 1 / (4 * (|M₀| + 1)) := (abs_le.mpr hε).trans (min_le_right _ _)
    have hprod_le : |ε * f (polarPoint θ H).1 * Real.sin θ * Real.cos θ| ≤ 1 / 4 := by
      rw [show ε * f (polarPoint θ H).1 * Real.sin θ * Real.cos θ =
          ε * (f (polarPoint θ H).1 * Real.sin θ * Real.cos θ) by ring, abs_mul]
      have hne : (|M₀| + 1 : ℝ) ≠ 0 := by positivity
      calc |ε| * |f (polarPoint θ H).1 * Real.sin θ * Real.cos θ|
          ≤ (1 / (4 * (|M₀| + 1))) * (|M₀| + 1) := mul_le_mul hε_le
              (hM_le.trans (by linarith [le_abs_self M₀])) (abs_nonneg _) (by positivity)
        _ = 1 / 4 := by field_simp [hne]
    linarith [(abs_le.mp hprod_le).1]
  have hK_sub : K_full ⊆ polarOdeDomain f := fun z hz ↦ by
    rw [polarOdeDomain_def]
    exact ⟨(half_pos hh₁).trans_le hz.2.1.1, by linarith [htheta_lb_full z hz]⟩
  obtain ⟨Mθ₀, hMθ₀⟩ := hK_full.exists_bound_of_continuousOn
    (((contDiffOn_polarThetaSpeed (m := 0) (contDiff_zero.mpr hf.continuous)).continuousOn).mono
      fun z hz ↦ ⟨trivial, (half_pos hh₁).trans_le hz.2.1.1, trivial⟩)
  obtain ⟨CH₀, hCH₀⟩ := hK_full.exists_bound_of_continuousOn
    (((contDiffOn_polarHSpeedNorm (m := 0) (contDiff_zero.mpr hf.continuous)).continuousOn).mono
      hK_sub)
  let Mθ : ℝ := max Mθ₀ 1; let CH : ℝ := max CH₀ 0
  have hbounds : ∀ ε, |ε| < ε₁ → ∀ θ : ℝ, ∀ H ∈ Icc (h₁ / 2) (h₂ + 1),
      1 / 4 ≤ polarThetaSpeed f θ H ε ∧ polarThetaSpeed f θ H ε ≤ Mθ ∧
        |polarHSpeedNorm f θ H ε| ≤ CH := by
    intro ε hε θ H hH
    let θ' := wrapTwoPi θ
    obtain ⟨k, hk⟩ := wrapTwoPi_shift_eq θ
    have hz_mem : (θ', H, ε) ∈ K_full :=
      ⟨Ico_subset_Icc_self (wrapTwoPi_mem_Ico θ), hH, abs_le.mp hε.le⟩
    have hθ_eq : polarThetaSpeed f θ H ε = polarThetaSpeed f θ' H ε := by
      conv_lhs => rw [hk]
      exact polarThetaSpeed_add_int_mul f θ' H ε k
    have hN_eq : polarHSpeedNorm f θ H ε = polarHSpeedNorm f θ' H ε := by
      conv_lhs => rw [hk]
      exact polarHSpeedNorm_add_int_mul f θ' H ε k
    rw [hθ_eq, hN_eq]
    have h2 : |polarThetaSpeed f θ' H ε| ≤ Mθ₀ := by
      simpa [Real.norm_eq_abs] using hMθ₀ (θ', H, ε) hz_mem
    have h3 : |polarHSpeedNorm f θ' H ε| ≤ CH₀ := by
      simpa [Real.norm_eq_abs] using hCH₀ (θ', H, ε) hz_mem
    exact ⟨htheta_lb_full (θ', H, ε) hz_mem,
      (le_abs_self _).trans (h2.trans (le_max_left _ _)), h3.trans (le_max_left _ _)⟩
  refine ⟨ε₁, Mθ, CH, hε₁_pos, min_le_left _ _, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    le_max_right _ _, hbounds, fun p hp ε hε ↦ ?_⟩
  rw [mem_annulusStrip] at hp
  set H := firstIntegralH p.1 p.2
  have hH_pos : 0 < H := hh₁.trans_le hp.2.1
  obtain ⟨θ, ⟨_, hθ_pt⟩, _⟩ := exists_unique_polarPoint_of_firstIntegralH hH_pos hp.1 rfl
  have hbd := (hbounds ε hε θ H ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩).1
  rwa [show p = polarPoint θ H from hθ_pt.symm, polarThetaSpeedXY_polarPoint f ε θ hH_pos]

/-- Canonical closed curve in `{x < 0} \ {(-1, 0)}` traced by `orbitH f h₁ h₂ h₀ ε` over
`θ ∈ [0, 2π]`. -/
def orbitTrace (f : ℝ → ℝ) (h₁ h₂ h₀ ε : ℝ) : Set (ℝ × ℝ) :=
  (fun θ ↦ polarPoint θ (orbitH f h₁ h₂ h₀ ε θ)) '' Icc 0 (2 * π)

lemma orbitTrace_def (f : ℝ → ℝ) (h₁ h₂ h₀ ε : ℝ) :
    orbitTrace f h₁ h₂ h₀ ε =
      (fun θ ↦ polarPoint θ (orbitH f h₁ h₂ h₀ ε θ)) '' Icc 0 (2 * π) := by
  rw [orbitTrace]

/-- The point `(-u(h₀), 0)` at `θ = 0` always lies on `orbitTrace f h₁ h₂ h₀ ε`. -/
lemma neg_uOfH_mem_orbitTrace {f : ℝ → ℝ} {h₁ h₂ h₀ ε : ℝ} (hh₁ : 0 < h₁)
    (hh₀ : h₀ ∈ poincareDomain f h₁ h₂) (hε : |ε| < poincareEps f h₁ h₂) :
    (-uOfH h₀, 0) ∈ orbitTrace f h₁ h₂ h₀ ε := by
  have hh₀_pos : 0 < h₀ := by linarith [hh₁, (poincareDomain_subset f h₁ h₂ hh₀).1]
  refine ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, ?_⟩
  dsimp only; rw [orbitH_zero hh₀ hε, polarPoint_zero hh₀_pos]

/-- Uniform `O(|ε|)` energy oscillation bound along `orbitH` on `[0, 2π]`. -/
lemma orbitH_oscillation_le {f : ℝ → ℝ} {h₁ h₂ h₀ ε CH : ℝ}
    (hh₀ : h₀ ∈ poincareDomain f h₁ h₂) (hε : |ε| < poincareEps f h₁ h₂) (hCH : 0 ≤ CH)
    (hbd : ∀ θ ∈ Icc 0 (2 * π), |polarHSpeedNorm f θ (orbitH f h₁ h₂ h₀ ε θ) ε| ≤ CH) :
    ∀ θ ∈ Icc 0 (2 * π), |orbitH f h₁ h₂ h₀ ε θ - h₀| ≤ |ε| * (2 * π * CH) := by
  let φ := orbitH f h₁ h₂ h₀ ε
  have hcont : ContinuousOn φ (Icc 0 (2 * π)) := (orbitH_continuous hh₀ hε).continuousOn
  have hdiff : DifferentiableOn ℝ φ (interior (Icc 0 (2 * π))) := fun u hu ↦ by
    rw [interior_Icc] at hu
    exact (orbitH_hasDerivAt hh₀ hε hu).differentiableAt.differentiableWithinAt
  have hle : ∀ u ∈ interior (Icc 0 (2 * π)), deriv φ u ≤ |ε| * CH := fun u hu ↦ by
    rw [interior_Icc] at hu
    rw [(orbitH_hasDerivAt hh₀ hε hu).deriv, polarHSpeed_eq_mul]
    exact (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd u (Ioo_subset_Icc_self hu)) (abs_nonneg _)
  have hge : ∀ u ∈ interior (Icc (0 : ℝ) (2 * π)), -(|ε| * CH) ≤ deriv φ u := fun u hu ↦ by
    rw [interior_Icc] at hu
    rw [(orbitH_hasDerivAt hh₀ hε hu).deriv, polarHSpeed_eq_mul]
    exact (neg_le_neg <| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbd u (Ioo_subset_Icc_self hu)) (abs_nonneg _)).trans
      (neg_abs_le _)
  intro θ hθ
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := left_mem_Icc.mpr Real.two_pi_pos.le
  have hub := (convex_Icc (0 : ℝ) (2 * π)).image_sub_le_mul_sub_of_deriv_le hcont hdiff hle 0 h0
    θ hθ hθ.1
  have hlb := (convex_Icc (0 : ℝ) (2 * π)).mul_sub_le_image_sub_of_le_deriv hcont hdiff hge 0 h0
    θ hθ hθ.1
  dsimp only [φ] at hub hlb
  rw [orbitH_zero hh₀ hε, sub_zero] at hub hlb
  have hmul : |ε| * CH * θ ≤ |ε| * (2 * π * CH) := by
    calc |ε| * CH * θ ≤ |ε| * CH * (2 * π) :=
          mul_le_mul_of_nonneg_left hθ.2 (mul_nonneg (abs_nonneg _) hCH)
      _ = |ε| * (2 * π * CH) := by ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Forward correspondence: every fixed point `poincareH f h₁ h₂ h₀ ε = h₀` generates a genuine
planar periodic orbit `γ` solving system `(1.6)_ε` whose image equals `orbitTrace f h₁ h₂ h₀ ε`. -/
theorem exists_periodicOrbit_of_fixedPt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {h₁ h₂ h₀ ε : ℝ}
    (hh₁ : 0 < h₁) (_hh₁₂ : h₁ ≤ h₂) (hh₀ : h₀ ∈ poincareDomain f h₁ h₂)
    (hε : |ε| < poincareEps f h₁ h₂) (hfix : poincareH f h₁ h₂ h₀ ε = h₀) :
    ∃ T γ, IsPlanarPeriodicOrbit f ε T γ ∧ Set.range γ = orbitTrace f h₁ h₂ h₀ ε ∧
      ∀ t : ℝ, firstIntegralH (γ t).1 (γ t).2 ∈
        (fun θ ↦ orbitH f h₁ h₂ h₀ ε θ) '' Icc 0 (2 * π) := by
  let φ := orbitH f h₁ h₂ h₀ ε
  let Hext : ℝ → ℝ := fun θ ↦ φ (wrapTwoPi θ)
  have hHext_per : Function.Periodic Hext (2 * π) := fun θ ↦ by
    dsimp only [Hext]; rw [wrapTwoPi_periodic θ]
  have hHext_on_Icc : EqOn Hext φ (Icc 0 (2 * π)) := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · have h0 : Hext (2 * π) = Hext 0 := by simpa using hHext_per 0
      rw [h0]; dsimp only [Hext]
      rw [wrapTwoPi_eq_self ⟨le_rfl, Real.two_pi_pos⟩]
      change φ 0 = φ (2 * π); dsimp only [φ]; rw [orbitH_zero hh₀ hε, orbitH_two_pi, hfix]
    · dsimp only [Hext]; rw [wrapTwoPi_eq_self ⟨hθ.1, hlt⟩]
  have hHext_deriv_0 : HasDerivAt Hext (polarHSpeed f 0 (Hext 0) ε) 0 := by
    have hφ0 : φ 0 = h₀ := orbitH_zero hh₀ hε
    have h0_eq : Hext 0 = h₀ :=
      (hHext_on_Icc (left_mem_Icc.mpr Real.two_pi_pos.le)).trans hφ0
    have hd0 : HasDerivWithinAt φ (polarHSpeed f 0 (Hext 0) ε) (Icc 0 (2 * π)) 0 := by
      simpa only [φ, hφ0, h0_eq] using
        orbitH_hasDerivWithinAt hh₀ hε (left_mem_Icc.mpr Real.two_pi_pos.le)
    have hright : HasDerivWithinAt Hext (polarHSpeed f 0 (Hext 0) ε) (Ici 0) 0 :=
      (hd0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE Real.two_pi_pos)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhdsGE Real.two_pi_pos) fun θ hθ ↦ hHext_on_Icc hθ)
        (by rw [h0_eq, hφ0])
    have hleft : HasDerivWithinAt Hext (polarHSpeed f 0 (Hext 0) ε) (Iic 0) 0 := by
      have hd2pi : HasDerivWithinAt φ (polarHSpeed f (0 + 2 * π) (φ (0 + 2 * π)) ε)
          (Icc 0 (2 * π)) (0 + 2 * π) := by
        simpa only [zero_add] using
          orbitH_hasDerivWithinAt hh₀ hε (right_mem_Icc.mpr Real.two_pi_pos.le)
      have hmaps : MapsTo (fun θ ↦ θ + 2 * π) (Icc (-(2 * π)) 0) (Icc 0 (2 * π)) :=
        fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hcomp := (hd2pi.comp 0 ((hasDerivAt_id' 0).add_const (2 * π)).hasDerivWithinAt
        hmaps).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (neg_lt_zero.mpr Real.two_pi_pos))
      have hev : Hext =ᶠ[𝓝[≤] 0] (φ ∘ fun θ ↦ θ + 2 * π) :=
        Filter.eventually_of_mem (Icc_mem_nhdsLE (neg_lt_zero.mpr Real.two_pi_pos)) fun θ hθ ↦ by
          change Hext θ = φ (θ + 2 * π)
          rw [← hHext_per θ]; exact hHext_on_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hval : φ (0 + 2 * π) = Hext 0 := by
        rw [zero_add]; change orbitH f h₁ h₂ h₀ ε (2 * π) = Hext 0
        rw [orbitH_two_pi, hfix, h0_eq]
      have hspd_eq : polarHSpeed f (0 + 2 * π) (φ (0 + 2 * π)) ε * 1 =
          polarHSpeed f 0 (Hext 0) ε := by
        rw [mul_one, hval, zero_add]
        simpa using polarHSpeed_periodic f (Hext 0) ε 0
      rw [hspd_eq] at hcomp
      exact hcomp.congr_of_eventuallyEq hev hval.symm
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hleft.union hright
  have hHext_deriv : ∀ θ : ℝ, HasDerivAt Hext (polarHSpeed f θ (Hext θ) ε) θ := fun θ ↦ by
    let α : ℝ := wrapTwoPi θ
    obtain ⟨k, hk⟩ := wrapTwoPi_shift_eq θ
    have hα_mem := wrapTwoPi_mem_Ico θ
    have hα_deriv : HasDerivAt Hext (polarHSpeed f α (Hext α) ε) α := by
      rcases eq_or_lt_of_le hα_mem.1 with h0 | hpos
      · rw [show α = 0 from h0.symm]; exact hHext_deriv_0
      · have hev : Hext =ᶠ[𝓝 α] φ :=
          Filter.eventually_of_mem (Ioo_mem_nhds hpos hα_mem.2) fun u hu ↦
            hHext_on_Icc (Ioo_subset_Icc_self hu)
        have hval : Hext α = φ α := hHext_on_Icc ⟨hpos.le, hα_mem.2.le⟩
        exact ((orbitH_hasDerivAt hh₀ hε ⟨hpos, hα_mem.2⟩).congr_of_eventuallyEq hev).congr_deriv
          (by rw [hval])
    have hcomp := (hα_deriv.comp_of_eq θ ((hasDerivAt_id' θ).sub_const ((k : ℝ) * (2 * π)))
      (by linarith [hk])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (hHext_per.sub_int_mul_eq k).symm)
    refine hcomp.congr_deriv ?_
    have hH_eq : Hext α = Hext θ := by dsimp only [Hext]; rw [wrapTwoPi_eq_self hα_mem]
    rw [mul_one, hH_eq]
    have hspd_eq : polarHSpeed f θ (Hext θ) ε = polarHSpeed f α (Hext θ) ε :=
      (congrArg (fun x ↦ polarHSpeed f x (Hext θ) ε) hk).trans
        (polarHSpeed_add_int_mul f α (Hext θ) ε k)
    exact hspd_eq.symm
  have hHext_cont : Continuous Hext := continuous_iff_continuousAt.mpr fun θ ↦
    (hHext_deriv θ).continuousAt
  have hHext_pos : ∀ θ : ℝ, 0 < Hext θ := fun θ ↦
    (half_pos hh₁).trans (orbitH_pos_and_speed_pos hh₀ hε
      (Ico_subset_Icc_self (wrapTwoPi_mem_Ico θ))).1.1
  have hspd_pos : ∀ θ : ℝ, 0 < polarThetaSpeed f θ (Hext θ) ε := fun θ ↦ by
    obtain ⟨k, hk⟩ := wrapTwoPi_shift_eq θ
    have hH_eq : Hext θ = φ (wrapTwoPi θ) := rfl
    rw [hH_eq]
    have hspd_eq : polarThetaSpeed f θ (φ (wrapTwoPi θ)) ε =
        polarThetaSpeed f (wrapTwoPi θ) (φ (wrapTwoPi θ)) ε :=
      (congrArg (fun x ↦ polarThetaSpeed f x (φ (wrapTwoPi θ)) ε) hk).trans
        (polarThetaSpeed_add_int_mul f (wrapTwoPi θ) (φ (wrapTwoPi θ)) ε k)
    rw [hspd_eq]
    exact (orbitH_pos_and_speed_pos hh₀ hε (Ico_subset_Icc_self (wrapTwoPi_mem_Ico θ))).2
  have hspd_cont : Continuous (fun θ ↦ polarThetaSpeed f θ (Hext θ) ε) :=
    (contDiffOn_polarThetaSpeed (m := 0) (contDiff_zero.mpr hf.continuous)
      ).continuousOn.comp_continuous (continuous_id.prodMk (hHext_cont.prodMk continuous_const))
      fun θ ↦ ⟨trivial, hHext_pos θ, trivial⟩
  obtain ⟨θmax, _, hθmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩ hspd_cont.continuousOn
  let Mθ : ℝ := polarThetaSpeed f θmax (Hext θmax) ε
  have hMθ_pos : 0 < Mθ := hspd_pos θmax
  have hspd_le : ∀ θ : ℝ, polarThetaSpeed f θ (Hext θ) ε ≤ Mθ := fun θ ↦ by
    obtain ⟨k, hk⟩ := wrapTwoPi_shift_eq θ
    have hH_eq : Hext θ = Hext (wrapTwoPi θ) := by
      dsimp only [Hext]; rw [wrapTwoPi_eq_self (wrapTwoPi_mem_Ico θ)]
    rw [hH_eq]
    have hspd_eq : polarThetaSpeed f θ (Hext (wrapTwoPi θ)) ε =
        polarThetaSpeed f (wrapTwoPi θ) (Hext (wrapTwoPi θ)) ε :=
      (congrArg (fun x ↦ polarThetaSpeed f x (Hext (wrapTwoPi θ)) ε) hk).trans
        (polarThetaSpeed_add_int_mul f (wrapTwoPi θ) (Hext (wrapTwoPi θ)) ε k)
    rw [hspd_eq]
    exact hθmax (Ico_subset_Icc_self (wrapTwoPi_mem_Ico θ))
  let ψ : ℝ → ℝ := fun u ↦ (polarThetaSpeed f u (Hext u) ε)⁻¹
  have hψ_cont : Continuous ψ := hspd_cont.inv₀ fun u ↦ (hspd_pos u).ne'
  have hψ_per : Function.Periodic ψ (2 * π) := fun u ↦ by
    dsimp only [ψ]
    rw [hHext_per u, show polarThetaSpeed f (u + 2 * π) (Hext u) ε =
      polarThetaSpeed f u (Hext u) ε from polarThetaSpeed_periodic f (Hext u) ε u]
  let τ : ℝ → ℝ := fun α ↦ ∫ u in (0 : ℝ)..α, ψ u
  have hτ_deriv : ∀ α : ℝ, HasDerivAt τ (ψ α) α := fun α ↦
    intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 α)
      (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 α)) hψ_cont.continuousAt
  have hτ_mono : StrictMono τ :=
    strictMono_of_hasDerivAt_pos hτ_deriv fun α ↦ inv_pos.mpr (hspd_pos α)
  have hτ_cont : Continuous τ := continuous_iff_continuousAt.mpr fun α ↦ (hτ_deriv α).continuousAt
  obtain ⟨hτ_top, hτ_bot⟩ := tendsto_atTop_atBot_of_hasDerivAt_ge (inv_pos.mpr hMθ_pos)
    hτ_deriv fun u ↦ (inv_le_inv₀ hMθ_pos (hspd_pos u)).mpr (hspd_le u)
  let e : ℝ ≃o ℝ := hτ_mono.orderIsoOfSurjective τ (hτ_cont.surjective hτ_top hτ_bot)
  let θ_of : ℝ → ℝ := e.symm
  have hτ_θ : ∀ t : ℝ, τ (θ_of t) = t := fun t ↦ e.apply_symm_apply t
  have hθ_τ : ∀ α : ℝ, θ_of (τ α) = α := fun α ↦ e.symm_apply_apply α
  let T : ℝ := τ (2 * π)
  have hT_pos : 0 < T := by
    have h0 : τ 0 = 0 := intervalIntegral.integral_same
    rw [← h0]; exact hτ_mono Real.two_pi_pos
  have hτ_shift : ∀ α : ℝ, τ (α + 2 * π) = τ α + T := fun α ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun s ↦ τ (s + 2 * π) - τ s) 0 x := fun x ↦ by
      have h1 := (hτ_deriv (x + 2 * π)).comp x ((hasDerivAt_id x).add_const (2 * π))
      rw [mul_one, hψ_per x] at h1
      simpa using h1.fun_sub (hτ_deriv x)
    have hc := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ (hd x).deriv) α 0
    have h0 : τ 0 = 0 := intervalIntegral.integral_same
    rw [zero_add, h0, sub_zero] at hc
    linarith
  have hθ_shift : ∀ t : ℝ, θ_of (t + T) = θ_of t + 2 * π := fun t ↦
    hτ_mono.injective (by rw [hτ_θ, hτ_shift, hτ_θ])
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θ_of (polarThetaSpeed f (θ_of t) (Hext (θ_of t)) ε) t :=
    fun t ↦ by
    have hd := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (hτ_deriv (θ_of t)) (inv_ne_zero (hspd_pos (θ_of t)).ne') (Filter.Eventually.of_forall hτ_θ)
    simpa [ψ, inv_inv] using hd
  let γ : ℝ → ℝ × ℝ := fun t ↦ polarPoint (θ_of t) (Hext (θ_of t))
  refine ⟨T, γ, ⟨hT_pos, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩, ?_, fun t ↦ ?_⟩
  · dsimp only [γ]; rw [hθ_shift t, hHext_per (θ_of t)]; exact polarPoint_periodic _ _
  · exact (hasDerivAt_sys16_iff_polar (H := fun s ↦ Hext (θ_of s)) (t := t)
      (hHext_pos (θ_of t)) (hθ_deriv t) ((hHext_deriv (θ_of t)).comp t (hθ_deriv t))
      (hspd_pos (θ_of t)).ne').mpr ⟨rfl, rfl⟩
  · exact ⟨polarPoint_fst_neg (hHext_pos (θ_of t)), polarPoint_ne_center (hHext_pos (θ_of t))⟩
  · ext p; simp only [Set.mem_range, orbitTrace_def, Set.mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨k, hk⟩ := wrapTwoPi_shift_eq (θ_of t)
      refine ⟨wrapTwoPi (θ_of t), Ico_subset_Icc_self (wrapTwoPi_mem_Ico _), ?_⟩
      have hH_eq : Hext (θ_of t) = φ (wrapTwoPi (θ_of t)) := rfl
      have hpt_eq : polarPoint (θ_of t) (φ (wrapTwoPi (θ_of t))) =
          polarPoint (wrapTwoPi (θ_of t)) (φ (wrapTwoPi (θ_of t))) :=
        (congrArg (fun x ↦ polarPoint x (φ (wrapTwoPi (θ_of t)))) hk).trans
          (polarPoint_add_int_mul (wrapTwoPi (θ_of t)) (φ (wrapTwoPi (θ_of t))) k)
      dsimp only [γ]
      rw [hH_eq, hpt_eq]
    · rintro ⟨α, hα, rfl⟩
      refine ⟨τ α, ?_⟩
      dsimp only [γ]; rw [hθ_τ α, hHext_on_Icc hα]
  · obtain ⟨k, hk⟩ := wrapTwoPi_shift_eq (θ_of t)
    refine ⟨wrapTwoPi (θ_of t), Ico_subset_Icc_self (wrapTwoPi_mem_Ico _), ?_⟩
    have hH_pos : 0 < φ (wrapTwoPi (θ_of t)) := by
      rw [← hHext_on_Icc (Ico_subset_Icc_self (wrapTwoPi_mem_Ico _))]; exact hHext_pos _
    have hH_eq : Hext (θ_of t) = φ (wrapTwoPi (θ_of t)) := rfl
    have hpt_eq : polarPoint (θ_of t) (φ (wrapTwoPi (θ_of t))) =
        polarPoint (wrapTwoPi (θ_of t)) (φ (wrapTwoPi (θ_of t))) :=
      (congrArg (fun x ↦ polarPoint x (φ (wrapTwoPi (θ_of t)))) hk).trans
        (polarPoint_add_int_mul (wrapTwoPi (θ_of t)) (φ (wrapTwoPi (θ_of t))) k)
    dsimp only [γ]
    rw [hH_eq, hpt_eq]
    exact (firstIntegralH_polarPoint hH_pos).symm

/-- Backward classification: every planar periodic orbit of system `(1.6)_ε` lying inside
`annulusStrip h₁ h₂` (for `|ε| < poincareEps f h₁ h₂` with uniform positive angular velocity
`polarThetaSpeedXY ≥ 1 / 4`) corresponds to a fixed point `hStar ∈ [h₁, h₂]` of `poincareH`, with
`Set.range γ = orbitTrace f h₁ h₂ hStar ε`. -/
theorem periodicOrbit_correspondence {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {h₁ h₂ ε T : ℝ}
    (hh₁ : 0 < h₁) (hh₁₂ : h₁ ≤ h₂) (hε : |ε| < poincareEps f h₁ h₂)
    (hspd : ∀ p ∈ annulusStrip h₁ h₂, (1 / 4 : ℝ) ≤ polarThetaSpeedXY f ε p)
    {γ : ℝ → ℝ × ℝ} (hγ : IsPlanarPeriodicOrbit f ε T γ)
    (hγ_strip : ∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) :
    ∃ hStar ∈ Icc h₁ h₂, poincareH f h₁ h₂ hStar ε = hStar ∧
      Set.range γ = orbitTrace f h₁ h₂ hStar ε := by
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ.2.2.1 t).continuousAt
  have hH_pos0 : 0 < firstIntegralH (γ 0).1 (γ 0).2 :=
    hh₁.trans_le (mem_annulusStrip.mp (hγ_strip 0)).2.1
  obtain ⟨θ₀, ⟨hθ₀_mem, hθ₀_pt⟩, _⟩ :=
    exists_unique_polarPoint_of_firstIntegralH hH_pos0 (hγ.2.2.2 0).1 rfl
  have hxy_spd_cont : Continuous (fun s ↦ polarThetaSpeedXY f ε (γ s)) := by
    have heq : (fun s ↦ polarThetaSpeedXY f ε (γ s)) = fun s ↦
        polarOmega0 (γ s).1 + ε * f (γ s).1 * (((γ s).1 + 1) / 2) * (γ s).2 /
          ((((γ s).1 + 1) / 2) ^ 2 + (γ s).2 ^ 2) := by
      ext s; exact polarThetaSpeedXY_def f ε (γ s)
    rw [heq]
    have hΩ_cont : Continuous (fun s ↦ polarOmega0 (γ s).1) := by
      rw [show (fun s ↦ polarOmega0 (γ s).1) = fun s ↦ ((γ s).1 ^ 2 + 1) / 2 from
        funext fun s ↦ polarOmega0_eq (γ s).1]; fun_prop
    refine hΩ_cont.add (Continuous.div (((continuous_const.mul
        (hf.continuous.comp hγ_cont.fst)).mul
        ((hγ_cont.fst.add continuous_const).div_const 2)).mul hγ_cont.snd)
      (((hγ_cont.fst.add continuous_const).div_const 2).pow 2 |>.add (hγ_cont.snd.pow 2))
      fun s h0 ↦ ?_)
    have h1 : (((γ s).1 + 1) / 2) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (γ s).2]) (sq_nonneg _)
    have h2 : (γ s).2 ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (((γ s).1 + 1) / 2)]) (sq_nonneg _)
    exact (hγ.2.2.2 s).2 (Prod.ext (by linarith [sq_eq_zero_iff.mp h1]) (sq_eq_zero_iff.mp h2))
  let θ_lift : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, polarThetaSpeedXY f ε (γ s)
  have hθ_lift_0 : θ_lift 0 = θ₀ := by simp [θ_lift]
  have hθ_lift_deriv : ∀ t : ℝ, HasDerivAt θ_lift (polarThetaSpeedXY f ε (γ t)) t := fun t ↦ by
    simpa [θ_lift] using (intervalIntegral.integral_hasDerivAt_right
      (hxy_spd_cont.intervalIntegrable 0 t)
      (hxy_spd_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hxy_spd_cont.continuousAt).const_add θ₀
  have hγ_polar : ∀ t : ℝ, γ t = polarPoint (θ_lift t) (firstIntegralH (γ t).1 (γ t).2) :=
    fun t ↦ polarPoint_eq_of_hasDerivAt_sys16 convex_univ (mem_univ 0) hH_pos0 hθ₀_pt.symm
      hθ_lift_0 (fun s _ ↦ (hγ.2.2.2 s).1) (fun s _ ↦ (hγ.2.2.2 s).2)
      (fun s _ ↦ hγ.2.2.1 s) (fun s _ ↦ hθ_lift_deriv s) t (mem_univ t)
  have hθ_lb : ∀ t : ℝ, (1 / 4 : ℝ) ≤ polarThetaSpeedXY f ε (γ t) := fun t ↦
    hspd (γ t) (hγ_strip t)
  have hθ_lift_mono : StrictMono θ_lift :=
    strictMono_of_hasDerivAt_pos hθ_lift_deriv fun t ↦ by linarith [hθ_lb t]
  obtain ⟨hθ_top, hθ_bot⟩ := tendsto_atTop_atBot_of_hasDerivAt_ge (by norm_num : (0 : ℝ) < 1 / 4)
    hθ_lift_deriv hθ_lb
  obtain ⟨t₀, ht₀⟩ := ((continuous_iff_continuousAt.mpr fun t ↦
    (hθ_lift_deriv t).continuousAt).surjective hθ_top hθ_bot) (2 * π)
  have hγT : γ T = γ 0 := by simpa using hγ.2.1 0
  have hT_polar : polarPoint (θ_lift T) (firstIntegralH (γ 0).1 (γ 0).2) = γ 0 := by
    have h := hγ_polar T; rw [hγT] at h; exact h.symm
  let kℤ : ℤ := ⌊θ_lift T / (2 * π)⌋; let αT : ℝ := wrapTwoPi (θ_lift T)
  have hαT_mem : αT ∈ Ico 0 (2 * π) := wrapTwoPi_mem_Ico (θ_lift T)
  have hαT_pt : polarPoint αT (firstIntegralH (γ 0).1 (γ 0).2) = γ 0 := by
    have hT := hT_polar
    conv_lhs at hT => rw [wrapTwoPi_eq_add_int (θ_lift T), polarPoint_add_int_mul]
    exact hT
  have hαT_eq : αT = θ₀ := by
    obtain ⟨θ', _, huniq⟩ := exists_unique_polarPoint_of_firstIntegralH hH_pos0 (hγ.2.2.2 0).1 rfl
    exact (huniq αT ⟨hαT_mem, hαT_pt⟩).trans (huniq θ₀ ⟨hθ₀_mem, hθ₀_pt⟩).symm
  have hkℤ_pos : 0 < kℤ := by
    have hlt : θ_lift 0 < θ_lift T := hθ_lift_mono hγ.1
    rw [hθ_lift_0] at hlt
    conv_rhs at hlt =>
      rw [wrapTwoPi_eq_add_int (θ_lift T), show wrapTwoPi (θ_lift T) = θ₀ from hαT_eq]
    exact Int.cast_pos.mp (pos_of_mul_pos_left (by linarith) Real.two_pi_pos.le)
  let k : ℕ := kℤ.toNat
  have hk_pos : 1 ≤ k := by omega
  have hk_cast : (k : ℝ) = (kℤ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkℤ_pos.le
  have hθ_shift_T : ∀ t : ℝ, θ_lift (t + T) = θ_lift t + (k : ℝ) * (2 * π) := fun t ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ θ_lift (x + T) - θ_lift x) 0 s := fun s ↦ by
      have h1 := (hθ_lift_deriv (s + T)).comp s ((hasDerivAt_id s).add_const T)
      rw [mul_one, hγ.2.1 s] at h1
      simpa using h1.fun_sub (hθ_lift_deriv s)
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    have hθ_T : θ_lift T = θ₀ + (k : ℝ) * (2 * π) := by
      have h1 := wrapTwoPi_eq_add_int (θ_lift T)
      rw [show wrapTwoPi (θ_lift T) = θ₀ from hαT_eq, ← hk_cast] at h1
      exact h1
    rw [zero_add, hθ_lift_0, hθ_T] at hc
    linarith
  let γ₁ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₀)
  let θ₁ : ℝ → ℝ := fun s ↦ θ_lift (s + t₀) - 2 * π
  let H₁ : ℝ → ℝ := fun s ↦ firstIntegralH (γ₁ s).1 (γ₁ s).2
  have hγ₁_orb : IsPlanarPeriodicOrbit f ε T γ₁ := isPlanarPeriodicOrbit_shift hγ t₀
  have hγ₁_strip : ∀ s : ℝ, γ₁ s ∈ annulusStrip h₁ h₂ := fun s ↦ hγ_strip (s + t₀)
  have hθ₁_0 : θ₁ 0 = 0 := by simp [θ₁, ht₀]
  have hθ₁_deriv : ∀ s : ℝ, HasDerivAt θ₁ (polarThetaSpeedXY f ε (γ₁ s)) s := fun s ↦ by
    have h1 := (hθ_lift_deriv (s + t₀)).comp s ((hasDerivAt_id s).add_const t₀)
    rw [mul_one] at h1; exact h1.sub_const (2 * π)
  have hθ₁_mono : StrictMono θ₁ :=
    strictMono_of_hasDerivAt_pos hθ₁_deriv fun s ↦ by linarith [hspd (γ₁ s) (hγ₁_strip s)]
  obtain ⟨hθ₁_top, hθ₁_bot⟩ := tendsto_atTop_atBot_of_hasDerivAt_ge
    (by norm_num : (0 : ℝ) < 1 / 4) hθ₁_deriv fun s ↦ hspd (γ₁ s) (hγ₁_strip s)
  let e₁ : ℝ ≃o ℝ := hθ₁_mono.orderIsoOfSurjective θ₁
    ((continuous_iff_continuousAt.mpr fun s ↦
      (hθ₁_deriv s).continuousAt).surjective hθ₁_top hθ₁_bot)
  let τ₁ : ℝ → ℝ := e₁.symm
  have hθ₁_τ₁ : ∀ α : ℝ, θ₁ (τ₁ α) = α := fun α ↦ e₁.apply_symm_apply α
  have hτ₁_θ₁ : ∀ s : ℝ, τ₁ (θ₁ s) = s := fun s ↦ e₁.symm_apply_apply s
  have hγ₁_polar : ∀ s : ℝ, γ₁ s = polarPoint (θ₁ s) (H₁ s) := fun s ↦ by
    have hshift : θ₁ s + (1 : ℤ) * (2 * π) = θ_lift (s + t₀) := by dsimp only [θ₁]; ring
    rw [← polarPoint_add_int_mul (θ₁ s) (H₁ s) 1, hshift]
    exact hγ_polar (s + t₀)
  have hτ₁_shift : ∀ α : ℝ, τ₁ (α + (k : ℝ) * (2 * π)) = τ₁ α + T := fun α ↦
    hθ₁_mono.injective (by
      rw [hθ₁_τ₁, show θ₁ (τ₁ α + T) = θ_lift ((τ₁ α + t₀) + T) - 2 * π from by
        simp only [θ₁, add_assoc, add_comm T t₀], hθ_shift_T]
      have hα : θ_lift (τ₁ α + t₀) - 2 * π = α := hθ₁_τ₁ α
      linarith)
  let E : ℝ → ℝ := fun α ↦ H₁ (τ₁ α)
  have hE_Icc : ∀ α : ℝ, E α ∈ Icc h₁ h₂ := fun α ↦ (mem_annulusStrip.mp (hγ₁_strip (τ₁ α))).2
  have hE_pos : ∀ α : ℝ, 0 < E α := fun α ↦ hh₁.trans_le (hE_Icc α).1
  have hγ₁_τ₁ : ∀ α : ℝ, γ₁ (τ₁ α) = polarPoint α (E α) := fun α ↦ by
    have h := hγ₁_polar (τ₁ α); rwa [hθ₁_τ₁ α] at h
  have hτ₁_deriv : ∀ α : ℝ, HasDerivAt τ₁ (polarThetaSpeed f α (E α) ε)⁻¹ α := fun α ↦ by
    have hspd_eq : polarThetaSpeedXY f ε (γ₁ (τ₁ α)) = polarThetaSpeed f α (E α) ε := by
      rw [hγ₁_τ₁ α, polarThetaSpeedXY_polarPoint f ε α (hE_pos α)]
    have hspd_ne : polarThetaSpeed f α (E α) ε ≠ 0 := by
      have h14 := hspd (γ₁ (τ₁ α)) (hγ₁_strip (τ₁ α)); linarith [hspd_eq]
    exact HasDerivAt.of_local_left_inverse e₁.symm.continuous.continuousAt
      ((hθ₁_deriv (τ₁ α)).congr_deriv hspd_eq) hspd_ne (Filter.Eventually.of_forall hθ₁_τ₁)
  have hE_deriv : ∀ α : ℝ, HasDerivAt E (polarHSpeed f α (E α) ε) α := fun α ↦ by
    have hc := (firstIntegralH_deriv_along_sys16 (hγ₁_orb.2.2.2 (τ₁ α)).1.ne
      (hγ₁_orb.2.2.1 (τ₁ α))).comp α (hτ₁_deriv α)
    refine hc.congr_deriv ?_
    rw [hγ₁_τ₁ α, polarHSpeed_def, div_eq_mul_inv]; ring
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun α ↦ (hE_deriv α).continuousAt
  have hE_per_all : ∀ α : ℝ, E (α + (k : ℝ) * (2 * π)) = E α := fun α ↦ by
    change H₁ (τ₁ (α + (k : ℝ) * (2 * π))) = H₁ (τ₁ α)
    rw [hτ₁_shift α]
    exact congrArg (fun p : ℝ × ℝ ↦ firstIntegralH p.1 p.2) (hγ₁_orb.2.1 (τ₁ α))
  let P : ℝ → ℝ := fun h ↦ poincareH f h₁ h₂ h ε
  let hStar : ℝ := E 0
  have hW_sub := Icc_subset_poincareDomain hf hh₁ hh₁₂
  have hE_step : ∀ j : ℕ, ∀ θ ∈ Icc 0 (2 * π),
      E ((j : ℝ) * (2 * π) + θ) = orbitH f h₁ h₂ (E ((j : ℝ) * (2 * π))) ε θ := fun j θ hθ ↦ by
    have hj_mem := hW_sub (hE_Icc ((j : ℝ) * (2 * π)))
    refine orbitH_unique hj_mem hε (hE_cont.comp (continuous_const.add continuous_id)).continuousOn
      (by change E ((j : ℝ) * (2 * π) + 0) = E ((j : ℝ) * (2 * π)); rw [add_zero])
      (fun α _ ↦ ?_) hθ
    have hd := (hE_deriv ((j : ℝ) * (2 * π) + α)).comp α
      ((hasDerivAt_id α).const_add ((j : ℝ) * (2 * π)))
    have hspd_eq : polarHSpeed f ((j : ℝ) * (2 * π) + α) (E ((j : ℝ) * (2 * π) + α)) ε * 1 =
        polarHSpeed f α (E ((j : ℝ) * (2 * π) + α)) ε := by
      rw [mul_one, add_comm, ← Int.cast_natCast j, polarHSpeed_add_int_mul]
    exact (hd.congr_deriv hspd_eq).hasDerivWithinAt
  have hE_iter : ∀ j : ℕ, E ((j : ℝ) * (2 * π)) = P^[j] hStar := fun j ↦ by
    induction j with
    | zero => simp [hStar]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        hE_step j (2 * π) (right_mem_Icc.mpr Real.two_pi_pos.le)]
      exact orbitH_two_pi f h₁ h₂ (E ((j : ℝ) * (2 * π))) ε
  have hP_per : P^[k] hStar = hStar := by
    rw [← hE_iter k, ← zero_add ((k : ℝ) * (2 * π)), hE_per_all 0]
  have hfix : P hStar = hStar := (PaperLib.Dynamics.iterate_eq_iff_fix_of_strictMonoOn
    (strictMonoOn_poincareH hε) hk_pos fun j _ ↦ by
      rw [← hE_iter j]; exact hW_sub (hE_Icc ((j : ℝ) * (2 * π)))).mp hP_per
  have hE_eq_orb : ∀ (j : ℕ) (θ : ℝ), θ ∈ Icc 0 (2 * π) →
      E ((j : ℝ) * (2 * π) + θ) = orbitH f h₁ h₂ hStar ε θ := fun j θ hθ ↦ by
    rw [hE_step j θ hθ, hE_iter j, Function.iterate_fixed hfix]
  refine ⟨hStar, hE_Icc 0, hfix, ?_⟩
  rw [← range_add_const γ t₀]
  ext p; simp only [Set.mem_range, orbitTrace_def, Set.mem_image]
  constructor
  · rintro ⟨s, rfl⟩
    let α := θ₁ s
    have hs_eq : γ₁ s = polarPoint α (E α) := by have h := hγ₁_τ₁ α; rwa [hτ₁_θ₁ s] at h
    let P_per : ℝ := (k : ℝ) * (2 * π)
    have hP_per_pos : 0 < P_per := mul_pos (Nat.cast_pos.mpr hk_pos) Real.two_pi_pos
    let m : ℤ := ⌊α / P_per⌋; let α' : ℝ := α - (m : ℝ) * P_per
    have hα'_mem : α' ∈ Ico 0 P_per := by
      have heq : α' = P_per * Int.fract (α / P_per) := by
        rw [show α' = α - (m : ℝ) * P_per from rfl, Int.fract, mul_sub,
          mul_div_cancel₀ _ hP_per_pos.ne']; ring
      rw [heq]; exact ⟨mul_nonneg hP_per_pos.le (Int.fract_nonneg _),
        by nlinarith [Int.fract_lt_one (α / P_per)]⟩
    let j : ℕ := ⌊α' / (2 * π)⌋.toNat; let θ := wrapTwoPi α'
    have hθ_mem := wrapTwoPi_mem_Ico α'
    have hj_eq : (j : ℝ) = (⌊α' / (2 * π)⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg hα'_mem.1
        Real.two_pi_pos.le))
    have hα'_split : α' = (j : ℝ) * (2 * π) + θ := by dsimp only [θ, wrapTwoPi]; rw [hj_eq]; ring
    have hE_eq : E α = orbitH f h₁ h₂ hStar ε θ := by
      have hE_per_fun : Function.Periodic E P_per := hE_per_all
      rw [show α = α' + (m : ℝ) * P_per by dsimp only [α']; ring, (hE_per_fun.int_mul m) α',
        hα'_split]
      exact hE_eq_orb j θ (Ico_subset_Icc_self hθ_mem)
    have hpt_eq : polarPoint α (E α) = polarPoint θ (orbitH f h₁ h₂ hStar ε θ) := by
      rw [hE_eq, show α = θ + ((m * (k : ℤ) + (j : ℤ) : ℤ) : ℝ) * (2 * π) by
        dsimp only [α', P_per] at hα'_split; push_cast; linarith [hα'_split],
        polarPoint_add_int_mul]
    exact ⟨θ, Ico_subset_Icc_self hθ_mem, hpt_eq.symm.trans hs_eq.symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨τ₁ θ, ?_⟩
    change γ₁ (τ₁ θ) = _
    rw [hγ₁_τ₁ θ]
    have hE0 := hE_eq_orb 0 θ hθ
    simp only [Nat.cast_zero, zero_mul, zero_add] at hE0
    rw [hE0]

/-- Uniqueness refinement of `periodicOrbit_correspondence`: the section energy `hStar` is
uniquely characterized among positive energies by `(-u(hStar), 0) ∈ Set.range γ`. -/
theorem exists_unique_fixedPt_of_periodicOrbit {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {h₁ h₂ ε T : ℝ}
    (hh₁ : 0 < h₁) (hh₁₂ : h₁ ≤ h₂) (hε : |ε| < poincareEps f h₁ h₂)
    (hspd : ∀ p ∈ annulusStrip h₁ h₂, (1 / 4 : ℝ) ≤ polarThetaSpeedXY f ε p)
    {γ : ℝ → ℝ × ℝ} (hγ : IsPlanarPeriodicOrbit f ε T γ)
    (hγ_strip : ∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) :
    ∃ hStar ∈ Icc h₁ h₂, poincareH f h₁ h₂ hStar ε = hStar ∧
      Set.range γ = orbitTrace f h₁ h₂ hStar ε ∧ (-uOfH hStar, 0) ∈ Set.range γ ∧
      ∀ h' : ℝ, 0 < h' → (-uOfH h', 0) ∈ Set.range γ → h' = hStar := by
  obtain ⟨hStar, hhStar_Icc, hfix, hrange⟩ :=
    periodicOrbit_correspondence hf hh₁ hh₁₂ hε hspd hγ hγ_strip
  have hhStar_dom := Icc_subset_poincareDomain hf hh₁ hh₁₂ hhStar_Icc
  have hmem : (-uOfH hStar, 0) ∈ Set.range γ := by
    rw [hrange]; exact neg_uOfH_mem_orbitTrace hh₁ hhStar_dom hε
  refine ⟨hStar, hhStar_Icc, hfix, hrange, hmem, fun h' hh' hmem' ↦ ?_⟩
  rw [hrange, orbitTrace_def, Set.mem_image] at hmem'
  obtain ⟨θ, hθ, hpt⟩ := hmem'
  have hH_pos : 0 < orbitH f h₁ h₂ hStar ε θ :=
    (half_pos hh₁).trans (orbitH_pos_and_speed_pos hhStar_dom hε hθ).1.1
  have hy0 : (polarPoint θ (orbitH f h₁ h₂ hStar ε θ)).2 = 0 := congrArg Prod.snd hpt
  rw [polarPoint_def] at hy0
  have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp hy0).resolve_left (polarRadius_pos hH_pos).ne'
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by
    have h0 : ((-1 : ℤ) : ℝ) < (k : ℝ) := by norm_num; nlinarith [hk, hθ.1, Real.pi_pos]
    have h2 : (k : ℝ) < ((3 : ℤ) : ℝ) := by norm_num; nlinarith [hk, hθ.2, Real.pi_pos]
    have hk0 : (-1 : ℤ) < k := Int.cast_lt.mp h0
    have hk2 : k < (3 : ℤ) := Int.cast_lt.mp h2
    omega
  have hu_eq : uOfH h' = uOfH hStar := by
    rcases hcases with rfl | rfl | rfl
    · have hθ0 : θ = 0 := by norm_num at hk; linarith
      rw [hθ0, orbitH_zero hhStar_dom hε, polarPoint_zero (hh₁.trans_le hhStar_Icc.1)] at hpt
      linarith [congrArg Prod.fst hpt]
    · exfalso
      have hθpi : θ = π := by norm_num at hk; linarith
      have hHpi_pos : 0 < orbitH f h₁ h₂ hStar ε π := by rwa [← hθpi]
      rw [hθpi, polarPoint_pi hHpi_pos] at hpt
      have hfst := congrArg Prod.fst hpt; dsimp only at hfst
      have hinv_gt : 1 < (uOfH (orbitH f h₁ h₂ hStar ε π))⁻¹ :=
        (one_lt_inv₀ (uOfH_pos hHpi_pos)).mpr (uOfH_lt_one hHpi_pos)
      linarith [uOfH_lt_one hh']
    · have hθ2pi : θ = 2 * π := by norm_num at hk; linarith
      rw [hθ2pi, orbitH_two_pi, hfix, show polarPoint (2 * π) hStar =
        polarPoint (0 + (1 : ℤ) * (2 * π)) hStar by ring_nf, polarPoint_add_int_mul,
        polarPoint_zero (hh₁.trans_le hhStar_Icc.1)] at hpt
      linarith [congrArg Prod.fst hpt]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictAntiOn_uOfH hh' (hh₁.trans_le hhStar_Icc.1) hlt).ne hu_eq.symm
  · exact (strictAntiOn_uOfH (hh₁.trans_le hhStar_Icc.1) hh' hgt).ne hu_eq

end Correspondence

/-! ### 3. Upper and Lower Bounds on Limit Cycles -/

section LimitCycleBounds

private lemma orderEmb_rolle_gap_inj {k : ℕ} (e : Fin k ↪o ℝ) {ξ : Fin (k - 1) → ℝ}
    (hξ : ∀ j : Fin (k - 1), ξ j ∈ Ioo (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩)) :
    Function.Injective ξ := fun j₁ j₂ heq ↦ by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := e.monotone
      (Fin.mk_le_mk.mpr (by omega) : (⟨j₁.1 + 1, by omega⟩ : Fin k) ≤ ⟨j₂.1, by omega⟩)
    linarith [(hξ j₁).2, (hξ j₂).1, heq]
  · have hle := e.monotone
      (Fin.mk_le_mk.mpr (by omega) : (⟨j₂.1 + 1, by omega⟩ : Fin k) ≤ ⟨j₁.1, by omega⟩)
    linarith [(hξ j₂).2, (hξ j₁).1, heq]

private lemma card_zeros_Icc_le_of_iteratedDeriv_ne_zero {m : ℕ} {g : ℝ → ℝ} {a b : ℝ}
    (hcont : ∀ k < m, ContinuousOn (iteratedDeriv k g) (Icc a b))
    (hm : ∀ x ∈ Icc a b, iteratedDeriv m g x ≠ 0) :
    ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Icc a b ∧ g x = 0) → S.card ≤ m := by
  induction m generalizing g with
  | zero =>
    intro S hS
    have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hm x (hS x hx).1 (by simpa using (hS x hx).2)
    subst hS0; simp
  | succ m ih =>
    intro S hS
    by_cases hS1 : S.card ≤ 1
    · omega
    let k := S.card; let e : Fin k ↪o ℝ := S.orderEmbOfFin rfl
    have hrolle : ∀ j : Fin (k - 1),
        ∃ ξ ∈ Ioo (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩), deriv g ξ = 0 := fun j ↦ by
      have haS := S.orderEmbOfFin_mem rfl ⟨j.1, by omega⟩
      have hbS := S.orderEmbOfFin_mem rfl ⟨j.1 + 1, by omega⟩
      have hlt : e ⟨j.1, by omega⟩ < e ⟨j.1 + 1, by omega⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact exists_deriv_eq_zero hlt
        ((hcont 0 (Nat.succ_pos m)).mono fun t ht ↦
          ⟨(hS _ haS).1.1.trans ht.1, ht.2.trans (hS _ hbS).1.2⟩)
        ((hS _ haS).2.trans (hS _ hbS).2.symm)
    choose ξ hξ_mem hξ_deriv using hrolle
    let R : Finset ℝ := Finset.univ.image ξ
    have hR_card : R.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (orderEmb_rolle_gap_inj e hξ_mem), Finset.card_fin]
    have hih := ih (g := deriv g)
      (fun j hj ↦ by simpa [← iteratedDeriv_succ'] using hcont (j + 1) (by omega))
      (fun x hx ↦ by simpa [← iteratedDeriv_succ'] using hm x hx) R fun y hy ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨⟨(hS _ (S.orderEmbOfFin_mem rfl ⟨j.1, by omega⟩)).1.1.trans (hξ_mem j).1.le,
          (hξ_mem j).2.le.trans (hS _ (S.orderEmbOfFin_mem rfl ⟨j.1 + 1, by omega⟩)).1.2⟩,
          hξ_deriv j⟩
    omega

/-- At a zero of finite analytic order `m`, the `m`-th iterated derivative is nonzero. -/
theorem iteratedDeriv_analyticOrderNatAt_ne_zero {f : ℝ → ℝ} {z₀ : ℝ} (hf : AnalyticAt ℝ f z₀)
    (hfin : analyticOrderAt f z₀ ≠ ⊤) :
    iteratedDeriv (analyticOrderNatAt f z₀) f z₀ ≠ 0 :=
  ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp
    ((Nat.cast_analyticOrderNatAt hfin).symm)).2

private lemma continuousOn_iteratedDeriv_of_contDiffOn {g : ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) (k : ℕ) : ContinuousOn (iteratedDeriv k g) W := by
  have hDF : ContinuousOn (iteratedFDeriv ℝ k g) W :=
    ContinuousOn.continuousOn_iteratedFDeriv hg hW (by simp)
  let ev : (ℝ [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)
  rw [show iteratedDeriv k g = fun x ↦ ev (iteratedFDeriv ℝ k g x) by ext x; rfl]
  exact ev.continuous.comp_continuousOn hDF

private lemma finite_ncard_le_of_finset_card_le {T : Set ℝ} {B : ℕ}
    (hB : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ T → S.card ≤ B) :
    T.Finite ∧ T.ncard ≤ B := by
  have hfin : T.Finite := by
    by_contra hinf
    obtain ⟨S, hST, hSc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := hB S hST; omega
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset]
  rw [Set.ncard_coe_finset]
  exact hB hfin.toFinset fun x hx ↦ hfin.mem_toFinset.mp hx

/-- Multiplicity-aware zero bound for `h ↦ melnikovSlope (fPoly a n) h₁ h₂ (h, ε)` on
`[h₁, h₂]` for all sufficiently small `|ε|`. -/
theorem card_zeros_melnikovSlope_le (a : ℕ → ℝ) (n : ℕ)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₁₂ : h₁ ≤ h₂) (M : ℕ)
    (hM : ∀ S : Finset ℝ, (∀ h ∈ S, h ∈ Ioi (0 : ℝ) ∧ abelianIntegral a n h = 0) →
      ∑ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h ≤ M) :
    ∃ ε₀ > 0, ∀ ε, |ε| < ε₀ →
      {h ∈ Icc h₁ h₂ | melnikovSlope (fPoly a n) h₁ h₂ (h, ε) = 0}.Finite ∧
      {h ∈ Icc h₁ h₂ | melnikovSlope (fPoly a n) h₁ h₂ (h, ε) = 0}.ncard ≤ M := by
  classical
  let I : ℝ → ℝ := abelianIntegral a n; let G0 : ℝ → ℝ := fun h ↦ -I h
  have han : AnalyticOnNhd ℝ I (Ioi 0) := analyticOnNhd_abelianIntegral a n
  have hG0_cd : ContDiffOn ℝ ∞ G0 (Ioi 0) := fun h hh ↦
    (han h hh).neg.contDiffAt.contDiffWithinAt
  obtain ⟨h_nz, hh_nz, hI_nz⟩ := hne
  have hZ_fin : {h ∈ Icc h₁ h₂ | I h = 0}.Finite :=
    han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_Ioi hh_nz hI_nz isCompact_Icc
      fun h hh ↦ hh₁.trans_le hh.1
  let Z₀ : Finset ℝ := hZ_fin.toFinset
  have hZ₀_mem : ∀ z ∈ Z₀, z ∈ Icc h₁ h₂ ∧ I z = 0 := fun z hz ↦ hZ_fin.mem_toFinset.mp hz
  have hZ₀_Ioi : ∀ z ∈ Z₀, z ∈ Ioi (0 : ℝ) := fun z hz ↦ hh₁.trans_le (hZ₀_mem z hz).1.1
  let k : ℝ → ℕ := fun z ↦ analyticOrderNatAt I z
  have hk_sum : ∑ z ∈ Z₀, k z ≤ M := hM Z₀ fun z hz ↦ ⟨hZ₀_Ioi z hz, (hZ₀_mem z hz).2⟩
  have hk_ne : ∀ z ∈ Z₀, iteratedDeriv (k z) G0 z ≠ 0 := fun z hz ↦ by
    have hfin := analyticOrderAt_ne_top_of_analyticOnNhd han isPreconnected_Ioi
      ⟨h_nz, hh_nz, hI_nz⟩ (hZ₀_Ioi z hz)
    simpa [G0] using iteratedDeriv_analyticOrderNatAt_ne_zero (han z (hZ₀_Ioi z hz)) hfin
  have hbox_z : ∀ z : ℝ, ∃ r > 0, z ∈ Z₀ →
      ∀ h ∈ Icc (z - r) (z + r), |iteratedDeriv (k z) G0 z| / 2 ≤
        |iteratedDeriv (k z) G0 h| := fun z ↦ by
    by_cases hz : z ∈ Z₀
    · have hcont_k : ContinuousAt (iteratedDeriv (k z) G0) z :=
        (continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioi hG0_cd (k z)).continuousAt
          (isOpen_Ioi.mem_nhds (hZ₀_Ioi z hz))
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont_k _
        (half_pos (abs_pos.mpr (hk_ne z hz)))
      refine ⟨ρ / 2, half_pos hρ_pos, fun _ h hh ↦ ?_⟩
      have h1 := (Real.dist_eq _ _) ▸ hρ ((Real.dist_eq h z).symm ▸
        abs_lt.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩)
      rw [abs_sub_comm] at h1
      have h2 : |iteratedDeriv (k z) G0 z| - |iteratedDeriv (k z) G0 h| ≤
          |iteratedDeriv (k z) G0 z - iteratedDeriv (k z) G0 h| :=
        abs_sub_abs_le_abs_sub (iteratedDeriv (k z) G0 z) (iteratedDeriv (k z) G0 h)
      linarith
    · exact ⟨1, zero_lt_one, fun h' ↦ absurd h' hz⟩
  choose r hr_pos hr_lb using hbox_z
  let U_cov : Set ℝ := ⋃ z ∈ Z₀, Ioo (z - r z) (z + r z)
  let K_rem : Set ℝ := Icc h₁ h₂ \ U_cov
  have hK_rem : IsCompact K_rem := isCompact_Icc.diff (isOpen_biUnion fun z _ ↦ isOpen_Ioo)
  obtain ⟨η_rem, hη_rem_pos, hη_rem⟩ : ∃ η_rem > 0, ∀ h ∈ K_rem, η_rem ≤ |G0 h| := by
    rcases K_rem.eq_empty_or_nonempty with h_emp | h_ne
    · exact ⟨1, zero_lt_one, fun h hh ↦ by rw [h_emp] at hh; exact hh.elim⟩
    · obtain ⟨hmin, hhmin_mem, hhmin⟩ := hK_rem.exists_isMinOn h_ne
        ((hG0_cd.continuousOn.mono fun (h : ℝ) (hh : h ∈ Icc h₁ h₂) ↦
          hh₁.trans_le hh.1).abs.mono Set.sdiff_subset)
      have hne_0 : I hmin ≠ 0 := fun h0 ↦ hhmin_mem.2 <| mem_biUnion
        (hZ_fin.mem_toFinset.mpr ⟨hhmin_mem.1, h0⟩)
        ⟨by linarith [hr_pos hmin], by linarith [hr_pos hmin]⟩
      exact ⟨|G0 hmin|, abs_pos.mpr (by simpa [G0] using hne_0), fun h hh ↦ hhmin hh⟩
  let N : ℕ := Z₀.sup k
  let η : ℝ := if hne_Z : Z₀.Nonempty then
    min (η_rem / 2) ((Z₀.inf' hne_Z fun z ↦ |iteratedDeriv (k z) G0 z|) / 4)
  else η_rem / 2
  have hη_pos : 0 < η := by
    dsimp only [η]; split_ifs with hne_Z
    · exact lt_min (half_pos hη_rem_pos) (div_pos ((Finset.lt_inf'_iff hne_Z).mpr
        fun z hz ↦ abs_pos.mpr (hk_ne z hz)) (by norm_num))
    · exact half_pos hη_rem_pos
  have hη_rem_le : η ≤ η_rem / 2 := by
    dsimp only [η]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hη_z_le : ∀ z ∈ Z₀, η ≤ |iteratedDeriv (k z) G0 z| / 4 := fun z hz ↦ by
    have hne_Z : Z₀.Nonempty := ⟨z, hz⟩
    dsimp only [η]; rw [dite_eq_left hne_Z]
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hz) (by norm_num))
  obtain ⟨δ, hδ_pos, hδ⟩ := tendsto_iteratedDeriv_le_melnikovSlope a n N hh₁ hh₁₂ η hη_pos
  refine ⟨min δ (poincareEps (fPoly a n) h₁ h₂),
    lt_min hδ_pos (poincareEps_pos (fPoly a n) h₁ h₂), fun ε hε ↦ ?_⟩
  have hε_δ : |ε| < δ := hε.trans_le (min_le_left _ _)
  have hε_eps : |ε| < poincareEps (fPoly a n) h₁ h₂ := hε.trans_le (min_le_right _ _)
  let Gε : ℝ → ℝ := fun h' ↦ melnikovSlope (fPoly a n) h₁ h₂ (h', ε)
  let W := poincareDomain (fPoly a n) h₁ h₂
  have hW_open : IsOpen W := isOpen_poincareDomain (fPoly a n) h₁ h₂
  have hIcc_W : Icc h₁ h₂ ⊆ W := Icc_subset_poincareDomain (contDiff_fPoly a n) hh₁ hh₁₂
  have hGε_cd : ContDiffOn ℝ ∞ Gε W :=
    (contDiffOn_melnikovSlope (fPoly a n) h₁ h₂).comp (contDiffOn_id.prodMk contDiffOn_const)
      fun h hh ↦ ⟨hh, abs_lt.mp hε_eps⟩
  let J : ℝ → Set ℝ := fun z ↦ Icc (max h₁ (z - r z)) (min h₂ (z + r z))
  let Zε : Set ℝ := {h ∈ Icc h₁ h₂ | Gε h = 0}
  have hZε_cov : Zε ⊆ ⋃ z ∈ Z₀, Zε ∩ J z := fun h hh ↦ by
    have hh_U : h ∈ U_cov := by
      by_contra hnot
      have h1 := hη_rem h ⟨hh.1, hnot⟩
      have h2 := hδ ε hε_δ 0 (Nat.zero_le N) h hh.1
      have hh0 : Gε h = 0 := hh.2
      dsimp only [Gε] at hh0
      rw [iteratedDeriv_zero, iteratedDeriv_zero, hh0, zero_sub, abs_neg] at h2
      linarith
    obtain ⟨z, hz, hhz⟩ := mem_iUnion₂.mp hh_U
    exact mem_iUnion₂.mpr ⟨z, hz, hh, max_le hh.1.1 hhz.1.le, le_min hh.1.2 hhz.2.le⟩
  have hJz_bound : ∀ z ∈ Z₀, (Zε ∩ J z).Finite ∧ (Zε ∩ J z).ncard ≤ k z := fun z hz ↦ by
    have hJz_sub_Icc : J z ⊆ Icc h₁ h₂ := fun h hh ↦
      ⟨(le_max_left _ _).trans hh.1, hh.2.trans (min_le_left _ _)⟩
    have hJz_sub_r : J z ⊆ Icc (z - r z) (z + r z) := fun h hh ↦
      ⟨(le_max_right _ _).trans hh.1, hh.2.trans (min_le_right _ _)⟩
    refine finite_ncard_le_of_finset_card_le fun S hS ↦
      card_zeros_Icc_le_of_iteratedDeriv_ne_zero
        (fun j _ ↦ (continuousOn_iteratedDeriv_of_contDiffOn hW_open hGε_cd j).mono
          (hJz_sub_Icc.trans hIcc_W))
        (fun h hh ↦ by
          have h1 := hr_lb z hz h (hJz_sub_r hh)
          have h2 := hδ ε hε_δ (k z) (Finset.le_sup hz) h (hJz_sub_Icc hh)
          have h3 := hη_z_le z hz
          have h4 := abs_sub_abs_le_abs_sub (iteratedDeriv (k z) G0 h) (iteratedDeriv (k z) Gε h)
          rw [abs_sub_comm] at h2
          exact abs_pos.mp (by linarith))
        S fun h hh ↦ ⟨(hS hh).2, (hS hh).1.2⟩
  choose hJz_fin hJz_ncard using hJz_bound
  have hZε_fin : Zε.Finite := (Z₀.finite_toSet.biUnion fun z hz ↦ hJz_fin z hz).subset hZε_cov
  refine ⟨hZε_fin, ?_⟩
  have hS_sub : hZε_fin.toFinset ⊆ Z₀.biUnion (fun z ↦ if hz : z ∈ Z₀ then
      (hJz_fin z hz).toFinset else ∅) := fun h hh ↦ by
    obtain ⟨z, hz, hmem⟩ := mem_iUnion₂.mp (hZε_cov (hZε_fin.mem_toFinset.mp hh))
    exact Finset.mem_biUnion.mpr ⟨z, hz, by
      rw [dite_eq_left hz]; exact (hJz_fin z hz).mem_toFinset.mpr hmem⟩
  calc Zε.ncard = (hZε_fin.toFinset : Set ℝ).ncard := by rw [hZε_fin.coe_toFinset]
    _ = hZε_fin.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (Z₀.biUnion (fun z ↦ if hz : z ∈ Z₀ then (hJz_fin z hz).toFinset else ∅)).card :=
        Finset.card_le_card hS_sub
    _ ≤ ∑ z ∈ Z₀, (if hz : z ∈ Z₀ then (hJz_fin z hz).toFinset else ∅).card :=
        Finset.card_biUnion_le
    _ = ∑ z ∈ Z₀, (Zε ∩ J z).ncard := Finset.sum_congr rfl fun z hz ↦ by
        rw [dite_eq_left hz, ← Set.ncard_coe_finset, (hJz_fin z hz).coe_toFinset]
    _ ≤ ∑ z ∈ Z₀, k z := Finset.sum_le_sum fun z hz ↦ hJz_ncard z hz
    _ ≤ M := hk_sum

private lemma limitCycles_upper_bound_of_sum_le (a : ℕ → ℝ) (n : ℕ)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₁₂ : h₁ ≤ h₂) (M : ℕ)
    (hM : ∀ S : Finset ℝ, (∀ h ∈ S, h ∈ Ioi (0 : ℝ) ∧ abelianIntegral a n h = 0) →
      ∑ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h ≤ M) :
    ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
      let P := {Γ : Set (ℝ × ℝ) | ∃ T γ, IsPlanarPeriodicOrbit (fPoly a n) ε T γ ∧
        (∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) ∧ Set.range γ = Γ}
      let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
      P.Finite ∧ L.Finite ∧ L.ncard ≤ P.ncard ∧ P.ncard ≤ M := by
  obtain ⟨ε₁, _, _, hε₁_pos, hε₁_le, _, _, _, hspd⟩ :=
    exists_uniform_polar_bounds (contDiff_fPoly a n) hh₁ hh₁₂
  obtain ⟨ε₂, hε₂_pos, hZ⟩ := card_zeros_melnikovSlope_le a n hne hh₁ hh₁₂ M hM
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun ε hε_pos hε ↦ ?_⟩
  have hε₁ : |ε| < ε₁ := hε.trans_le (min_le_left _ _)
  have hε_poinc : |ε| < poincareEps (fPoly a n) h₁ h₂ := hε₁.trans_le hε₁_le
  obtain ⟨hZ_fin, hZ_card⟩ := hZ ε (hε.trans_le (min_le_right _ _))
  let Zε : Set ℝ := {h ∈ Icc h₁ h₂ | melnikovSlope (fPoly a n) h₁ h₂ (h, ε) = 0}
  let P := {Γ : Set (ℝ × ℝ) | ∃ T γ, IsPlanarPeriodicOrbit (fPoly a n) ε T γ ∧
    (∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) ∧ Set.range γ = Γ}
  let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
  have hP_sub : P ⊆ (fun h ↦ orbitTrace (fPoly a n) h₁ h₂ h ε) '' Zε := by
    rintro Γ ⟨T, γ, hγ, hγ_strip, rfl⟩
    obtain ⟨hStar, hhStar_Icc, hfix, hrange⟩ :=
      periodicOrbit_correspondence (contDiff_fPoly a n) hh₁ hh₁₂ hε_poinc
        (fun p hp ↦ hspd p hp ε hε₁) hγ hγ_strip
    have hhStar_dom := Icc_subset_poincareDomain (contDiff_fPoly a n) hh₁ hh₁₂ hhStar_Icc
    have hmul0 : ε * melnikovSlope (fPoly a n) h₁ h₂ (hStar, ε) = 0 := by
      rw [smul_melnikovSlope_eq hhStar_dom hε_poinc, hfix, sub_self]
    have hG0 : melnikovSlope (fPoly a n) h₁ h₂ (hStar, ε) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (abs_pos.mp hε_pos)
    exact ⟨hStar, ⟨hhStar_Icc, hG0⟩, hrange.symm⟩
  have hP_fin : P.Finite := (hZ_fin.image _).subset hP_sub
  have hLP : L ⊆ P := fun Γ ⟨⟨⟨T, γ, hγ, hΓ⟩, _⟩, hsub⟩ ↦
    ⟨T, γ, hγ, fun t ↦ hsub (hΓ ▸ Set.mem_range_self t), hΓ⟩
  exact ⟨hP_fin, hP_fin.subset hLP, Set.ncard_le_ncard hLP hP_fin,
    ((Set.ncard_le_ncard hP_sub (hZ_fin.image _)).trans (Set.ncard_image_le hZ_fin)).trans
      hZ_card⟩

/-- General upper bound on periodic orbits and limit cycles in `annulusStrip h₁ h₂` for `n ≥ 1`:
both `P.ncard` and `L.ncard` are finite and bounded by `10 * n + 5` (hence `22 * n + 6`). -/
theorem limitCycles_upper_bound (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₁₂ : h₁ ≤ h₂) :
    ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
      let P := {Γ : Set (ℝ × ℝ) | ∃ T γ, IsPlanarPeriodicOrbit (fPoly a n) ε T γ ∧
        (∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) ∧ Set.range γ = Γ}
      let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
      P.Finite ∧ L.Finite ∧ L.ncard ≤ P.ncard ∧ P.ncard ≤ 10 * n + 5 ∧ P.ncard ≤ 22 * n + 6 := by
  obtain ⟨ε₀, hε₀, hbd⟩ := limitCycles_upper_bound_of_sum_le a n hne hh₁ hh₁₂ (10 * n + 5)
    (abelianIntegral_zeros_bound a hn hne).2
  refine ⟨ε₀, hε₀, fun ε hε_pos hε ↦ ?_⟩
  obtain ⟨hP, hL, hLP, h10⟩ := hbd ε hε_pos hε
  exact ⟨hP, hL, hLP, h10, h10.trans (by omega)⟩

/-- Sharp upper bound (`≤ 1`) on periodic orbits and limit cycles in `annulusStrip h₁ h₂` for
`n ≤ 2`. -/
theorem limitCycles_upper_bound_le_two (a : ℕ → ℝ) {n : ℕ} (hn : n ≤ 2)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₁₂ : h₁ ≤ h₂) :
    ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
      let P := {Γ : Set (ℝ × ℝ) | ∃ T γ, IsPlanarPeriodicOrbit (fPoly a n) ε T γ ∧
        (∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) ∧ Set.range γ = Γ}
      let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
      P.Finite ∧ L.Finite ∧ L.ncard ≤ P.ncard ∧ P.ncard ≤ 1 :=
  limitCycles_upper_bound_of_sum_le a n hne hh₁ hh₁₂ 1
    (abelianIntegral_zeros_bound_le_two a hn hne).2

/-- Sharp upper bound (`≤ 10 * n + 1`) on periodic orbits and limit cycles in `annulusStrip h₁ h₂`
for odd `n ≥ 3`. -/
theorem limitCycles_upper_bound_odd (a : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) (hnOdd : Odd n)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₁₂ : h₁ ≤ h₂) :
    ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
      let P := {Γ : Set (ℝ × ℝ) | ∃ T γ, IsPlanarPeriodicOrbit (fPoly a n) ε T γ ∧
        (∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) ∧ Set.range γ = Γ}
      let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
      P.Finite ∧ L.Finite ∧ L.ncard ≤ P.ncard ∧ P.ncard ≤ 10 * n + 1 :=
  limitCycles_upper_bound_of_sum_le a n hne hh₁ hh₁₂ (10 * n + 1)
    (abelianIntegral_zeros_bound_odd a hn hnOdd hne).2

private lemma exists_unique_zero_near_simple_zero {G0 Gε : ℝ → ℝ} {z r : ℝ} (hr : 0 < r)
    (hG0_z : G0 z = 0) (hd0_ne : deriv G0 z ≠ 0) (hGε_cont : ContinuousOn Gε (Icc (z - r) (z + r)))
    (hd0_bd : ∀ h ∈ Icc (z - r) (z + r), |deriv G0 h - deriv G0 z| < |deriv G0 z| / 2)
    (hG0_cd : ContDiffOn ℝ ∞ G0 (Icc (z - r) (z + r)))
    (hclose0 : ∀ h ∈ Icc (z - r) (z + r), |Gε h - G0 h| < |deriv G0 z| * r / 4)
    (hclose1 : ∀ h ∈ Icc (z - r) (z + r), |deriv Gε h - deriv G0 h| < |deriv G0 z| / 4) :
    (∃ hStar ∈ Icc (z - r / 2) (z + r / 2), Gε hStar = 0) ∧
      ∀ a b : ℝ, a ∈ Icc (z - r) (z + r) → b ∈ Icc (z - r) (z + r) →
        Gε a = 0 → Gε b = 0 → a = b := by
  have hcont0 : ContinuousOn G0 (Icc (z - r) (z + r)) := hG0_cd.continuousOn
  have hdiff0 : DifferentiableOn ℝ G0 (interior (Icc (z - r) (z + r))) :=
    (hG0_cd.mono interior_subset).differentiableOn (by simp)
  have hsub_l : Icc (z - r / 2) z ⊆ Icc (z - r) (z + r) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub_r : Icc z (z + r / 2) ⊆ Icc (z - r) (z + r) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub_h : Icc (z - r / 2) (z + r / 2) ⊆ Icc (z - r) (z + r) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hex : ∃ hStar ∈ Icc (z - r / 2) (z + r / 2), Gε hStar = 0 := by
    rcases lt_or_gt_of_ne hd0_ne with hd_neg | hd_pos
    · have hd_le : ∀ x ∈ interior (Icc (z - r) (z + r)), deriv G0 x ≤ deriv G0 z / 2 :=
        fun x hx ↦ by
          have h1 := hd0_bd x (interior_subset hx)
          rw [abs_of_neg hd_neg, abs_lt] at h1; linarith
      have hr0 := (convex_Icc (z - r) (z + r)).image_sub_le_mul_sub_of_deriv_le hcont0 hdiff0 hd_le
        z ⟨by linarith, by linarith⟩ (z + r / 2) (hsub_r ⟨by linarith, le_rfl⟩) (by linarith)
      have hl0 := (convex_Icc (z - r) (z + r)).image_sub_le_mul_sub_of_deriv_le hcont0 hdiff0 hd_le
        (z - r / 2) (hsub_l ⟨le_rfl, by linarith⟩) z ⟨by linarith, by linarith⟩ (by linarith)
      have hc_l := hclose0 (z - r / 2) (hsub_h ⟨le_rfl, by linarith⟩)
      have hc_r := hclose0 (z + r / 2) (hsub_h ⟨by linarith, le_rfl⟩)
      rw [abs_of_neg hd_neg] at hc_l hc_r
      rw [hG0_z, sub_zero] at hr0; rw [hG0_z, zero_sub] at hl0
      have hGa : 0 < Gε (z - r / 2) := by linarith [(abs_lt.mp hc_l).1]
      have hGb : Gε (z + r / 2) < 0 := by linarith [(abs_lt.mp hc_r).2]
      exact intermediate_value_Icc' (by linarith) (hGε_cont.mono hsub_h) ⟨hGb.le, hGa.le⟩
    · have hd_ge : ∀ x ∈ interior (Icc (z - r) (z + r)), deriv G0 z / 2 ≤ deriv G0 x :=
        fun x hx ↦ by
          have h1 := hd0_bd x (interior_subset hx)
          rw [abs_of_pos hd_pos, abs_lt] at h1; linarith
      have hr0 := (convex_Icc (z - r) (z + r)).mul_sub_le_image_sub_of_le_deriv hcont0 hdiff0 hd_ge
        z ⟨by linarith, by linarith⟩ (z + r / 2) (hsub_r ⟨by linarith, le_rfl⟩) (by linarith)
      have hl0 := (convex_Icc (z - r) (z + r)).mul_sub_le_image_sub_of_le_deriv hcont0 hdiff0 hd_ge
        (z - r / 2) (hsub_l ⟨le_rfl, by linarith⟩) z ⟨by linarith, by linarith⟩ (by linarith)
      have hc_l := hclose0 (z - r / 2) (hsub_h ⟨le_rfl, by linarith⟩)
      have hc_r := hclose0 (z + r / 2) (hsub_h ⟨by linarith, le_rfl⟩)
      rw [abs_of_pos hd_pos] at hc_l hc_r
      rw [hG0_z, sub_zero] at hr0; rw [hG0_z, zero_sub] at hl0
      have hGa : Gε (z - r / 2) < 0 := by linarith [(abs_lt.mp hc_l).2]
      have hGb : 0 < Gε (z + r / 2) := by linarith [(abs_lt.mp hc_r).1]
      exact intermediate_value_Icc (by linarith) (hGε_cont.mono hsub_h) ⟨hGa.le, hGb.le⟩
  refine ⟨hex, fun a b ha hb hGa hGb ↦ ?_⟩
  by_contra hne
  have hlt : ∀ x y : ℝ, x ∈ Icc (z - r) (z + r) → y ∈ Icc (z - r) (z + r) →
      x < y → Gε x = 0 → Gε y = 0 → False := fun x y hx hy hxy hGx hGy ↦ by
    obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_deriv_eq_zero hxy
      (hGε_cont.mono fun t ht ↦ ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩) (hGx.trans hGy.symm)
    have hξ_Icc : ξ ∈ Icc (z - r) (z + r) := ⟨hx.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hy.2⟩
    have h1 := hclose1 ξ hξ_Icc
    have h2 := hd0_bd ξ hξ_Icc
    rw [hξ_d, zero_sub, abs_neg] at h1
    have htri : |deriv G0 z| ≤ |deriv G0 ξ - deriv G0 z| + |deriv G0 ξ| := by
      have hsum : deriv G0 ξ - deriv G0 z + -deriv G0 ξ = -deriv G0 z := by ring
      simpa [hsum, abs_neg] using abs_add_le (deriv G0 ξ - deriv G0 z) (-deriv G0 ξ)
    linarith [abs_pos.mpr hd0_ne]
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact hlt a b ha hb hab hGa hGb
  · exact hlt b a hb ha hba hGb hGa

/-- Persistence and mutual isolation of `m` genuine planar limit cycles from `m` simple positive
zeros of `abelianIntegral a n`. -/
theorem exists_limitCycles_of_simple_zeros (a : ℕ → ℝ) (n m : ℕ) (z : Fin m → ℝ)
    (hz_mono : StrictMono z)
    (hz : ∀ i : Fin m, 0 < z i ∧ abelianIntegral a n (z i) = 0 ∧
      deriv (abelianIntegral a n) (z i) ≠ 0) :
    ∃ h₁ h₂ : ℝ, 0 < h₁ ∧ h₁ < h₂ ∧ (∀ i : Fin m, z i ∈ Ioo h₁ h₂) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
        ∃ Γ : Fin m → Set (ℝ × ℝ),
          Pairwise (fun i j ↦ Disjoint (Γ i) (Γ j)) ∧
          (∀ i : Fin m, Γ i ⊆ annulusStrip h₁ h₂ ∧ IsLimitCycle (fPoly a n) ε (Γ i)) := by
  cases m with
  | zero =>
    exact ⟨1, 2, zero_lt_one, one_lt_two, fun i ↦ i.elim0, 1, zero_lt_one,
      fun _ _ _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  | succ m' =>
    let i₀ : Fin (m' + 1) := ⟨0, Nat.succ_pos m'⟩
    let i₁ : Fin (m' + 1) := ⟨m', Nat.lt_succ_self m'⟩
    let h₁ : ℝ := z i₀ / 2; let h₂ : ℝ := z i₁ + 1
    have hh₁ : 0 < h₁ := half_pos (hz i₀).1
    have hzi_Ioo : ∀ i : Fin (m' + 1), z i ∈ Ioo h₁ h₂ := fun i ↦ by
      have h0i : z i₀ ≤ z i := hz_mono.monotone (Fin.zero_le i)
      have hii : z i ≤ z i₁ := hz_mono.monotone (Fin.le_last i)
      exact ⟨by linarith [(hz i₀).1, show h₁ = z i₀ / 2 from rfl],
        by linarith [show h₂ = z i₁ + 1 from rfl]⟩
    have hh₁₂ : h₁ < h₂ := (hzi_Ioo i₀).1.trans (hzi_Ioo i₀).2
    let I : ℝ → ℝ := abelianIntegral a n; let G0 : ℝ → ℝ := fun h ↦ -I h
    have han : AnalyticOnNhd ℝ I (Ioi 0) := analyticOnNhd_abelianIntegral a n
    have hG0_cd : ContDiffOn ℝ ∞ G0 (Ioi 0) := fun h hh ↦
      (han h hh).neg.contDiffAt.contDiffWithinAt
    have hd0_ne : ∀ i : Fin (m' + 1), deriv G0 (z i) ≠ 0 := fun i ↦ by
      have hd : HasDerivAt G0 (-deriv I (z i)) (z i) :=
        ((han (z i) (hz i).1).differentiableAt.hasDerivAt).neg
      rw [hd.deriv]; exact neg_ne_zero.mpr (hz i).2.2
    have hrho : ∀ i : Fin (m' + 1), ∃ ρ > 0, ∀ h : ℝ, dist h (z i) < ρ →
        |deriv G0 h - deriv G0 (z i)| < |deriv G0 (z i)| / 2 := fun i ↦ by
      have hcont1 : ContinuousAt (deriv G0) (z i) := by
        rw [← iteratedDeriv_one]
        exact (continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioi hG0_cd 1).continuousAt
          (isOpen_Ioi.mem_nhds (hz i).1)
      exact Metric.continuousAt_iff.mp hcont1 _ (half_pos (abs_pos.mpr (hd0_ne i)))
    choose ρ hρ_pos hρ using hrho
    let r₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin (m' + 1) ↦
      min ((z i - h₁) / 2) (min ((h₂ - z i) / 2) (ρ i / 2))
    let r₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin (m' + 1) × Fin (m' + 1) ↦
      if p.1 = p.2 then (1 : ℝ) else |z p.1 - z p.2| / 3
    let r : ℝ := min r₁ r₂
    have hr₁_pos : 0 < r₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      lt_min (half_pos (sub_pos.mpr (hzi_Ioo i).1))
        (lt_min (half_pos (sub_pos.mpr (hzi_Ioo i).2)) (half_pos (hρ_pos i)))
    have hr₂_pos : 0 < r₂ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ by
      split_ifs with hp
      · exact zero_lt_one
      · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hz_mono.injective.ne hp))) (by norm_num)
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    have hr_sub : ∀ i : Fin (m' + 1), Icc (z i - r) (z i + r) ⊆ Ioo h₁ h₂ := fun i h hh ↦ by
      have hle := (min_le_left r₁ r₂).trans (Finset.inf'_le (f := fun i ↦
        min ((z i - h₁) / 2) (min ((h₂ - z i) / 2) (ρ i / 2))) (Finset.mem_univ i))
      have h1 : r ≤ (z i - h₁) / 2 := hle.trans (min_le_left _ _)
      have h2 : r ≤ (h₂ - z i) / 2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact ⟨by linarith [hh.1, (hzi_Ioo i).1], by linarith [hh.2, (hzi_Ioo i).2]⟩
    have hr_deriv : ∀ i : Fin (m' + 1), ∀ h ∈ Icc (z i - r) (z i + r),
        |deriv G0 h - deriv G0 (z i)| < |deriv G0 (z i)| / 2 := fun i h hh ↦ by
      have hle : r ≤ ρ i / 2 := (min_le_left r₁ r₂).trans ((Finset.inf'_le (f := fun i ↦
        min ((z i - h₁) / 2) (min ((h₂ - z i) / 2) (ρ i / 2))) (Finset.mem_univ i)).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
      exact hρ i h (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hh.1, hh.2, hρ_pos i])
    have hr_disj : Pairwise fun i j : Fin (m' + 1) ↦
        Disjoint (Icc (z i - r) (z i + r)) (Icc (z j - r) (z j + r)) := fun i j hij ↦
      Set.disjoint_left.mpr fun x hxi hxj ↦ by
        have hle : r ≤ |z i - z j| / 3 := by
          have hmem : (i, j) ∈ (Finset.univ : Finset (Fin (m' + 1) × Fin (m' + 1))) :=
            Finset.mem_univ _
          have hinf := Finset.inf'_le (f := fun p : Fin (m' + 1) × Fin (m' + 1) ↦
            if p.1 = p.2 then (1 : ℝ) else |z p.1 - z p.2| / 3) hmem
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij] at hinf
          exact (min_le_right r₁ r₂).trans hinf
        have hd1 : |z i - x| ≤ r := abs_le.mpr ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
        have hd2 : |x - z j| ≤ r := abs_le.mpr ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
        have htri : |z i - z j| ≤ |z i - x| + |x - z j| := by
          simpa [sub_add_sub_cancel] using abs_add_le (z i - x) (x - z j)
        linarith [abs_pos.mpr (sub_ne_zero.mpr (hz_mono.injective.ne hij))]
    let η : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin (m' + 1) ↦
      min (|deriv G0 (z i)| * r / 4) (|deriv G0 (z i)| / 4)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      lt_min (div_pos (mul_pos (abs_pos.mpr (hd0_ne i)) hr_pos) (by norm_num))
        (div_pos (abs_pos.mpr (hd0_ne i)) (by norm_num))
    obtain ⟨δ, hδ_pos, hδ⟩ := tendsto_iteratedDeriv_le_melnikovSlope a n 1 hh₁ hh₁₂.le η hη_pos
    obtain ⟨ε₁, _, CH, hε₁_pos, hε₁_le, _, hCH_nonneg, hCH_bd, hspd⟩ :=
      exists_uniform_polar_bounds (contDiff_fPoly a n) hh₁ hh₁₂.le
    let ε₀ : ℝ := min (min δ ε₁) (r / (4 * (2 * π * CH + 1)))
    have hε₀_pos : 0 < ε₀ := lt_min (lt_min hδ_pos hε₁_pos) (div_pos hr_pos (by positivity))
    refine ⟨h₁, h₂, hh₁, hh₁₂, hzi_Ioo, ε₀, hε₀_pos, fun ε hε_pos hε ↦ ?_⟩
    have hε_δ : |ε| < δ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε₁ : |ε| < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε_poinc : |ε| < poincareEps (fPoly a n) h₁ h₂ := hε₁.trans_le hε₁_le
    have hosc_lt : |ε| * (2 * π * CH) < r / 4 := by
      have h1 : |ε| * (2 * π * CH) ≤ |ε| * (2 * π * CH + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
      have h2 : |ε| * (2 * π * CH + 1) < ε₀ * (2 * π * CH + 1) :=
        mul_lt_mul_of_pos_right hε (by positivity)
      have h3 : ε₀ * (2 * π * CH + 1) ≤ (r / (4 * (2 * π * CH + 1))) * (2 * π * CH + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have h4 : (r / (4 * (2 * π * CH + 1))) * (2 * π * CH + 1) = r / 4 := by
        have hne : (2 * π * CH + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      linarith
    let Gε : ℝ → ℝ := fun h' ↦ melnikovSlope (fPoly a n) h₁ h₂ (h', ε)
    have hGε_cd : ContDiffOn ℝ ∞ Gε (poincareDomain (fPoly a n) h₁ h₂) :=
      (contDiffOn_melnikovSlope (fPoly a n) h₁ h₂).comp (contDiffOn_id.prodMk contDiffOn_const)
        fun h hh ↦ ⟨hh, abs_lt.mp hε_poinc⟩
    have hIcc_W := Icc_subset_poincareDomain (contDiff_fPoly a n) hh₁ hh₁₂.le
    have hroot : ∀ i : Fin (m' + 1), ∃ hStar ∈ Icc (z i - r / 2) (z i + r / 2),
        Gε hStar = 0 ∧ ∀ h' ∈ Icc (z i - r) (z i + r), Gε h' = 0 → h' = hStar := fun i ↦ by
      have hsub_Icc : Icc (z i - r) (z i + r) ⊆ Icc h₁ h₂ := fun h hh ↦
        Ioo_subset_Icc_self (hr_sub i hh)
      have hη_i : η ≤ min (|deriv G0 (z i)| * r / 4) (|deriv G0 (z i)| / 4) :=
        Finset.inf'_le _ (Finset.mem_univ i)
      have hG0_zi : G0 (z i) = 0 := by
        change -abelianIntegral a n (z i) = 0; rw [(hz i).2.1, neg_zero]
      have hc0 : ∀ h ∈ Icc (z i - r) (z i + r), |Gε h - G0 h| < |deriv G0 (z i)| * r / 4 :=
        fun h hh ↦ by
          have hd0 := hδ ε hε_δ 0 zero_le_one h (hsub_Icc hh)
          rw [iteratedDeriv_zero, iteratedDeriv_zero] at hd0
          exact hd0.trans_le (hη_i.trans (min_le_left _ _))
      have hc1 : ∀ h ∈ Icc (z i - r) (z i + r),
          |deriv Gε h - deriv G0 h| < |deriv G0 (z i)| / 4 := fun h hh ↦ by
        have hd1 := hδ ε hε_δ 1 le_rfl h (hsub_Icc hh)
        rw [iteratedDeriv_one, iteratedDeriv_one] at hd1
        exact hd1.trans_le (hη_i.trans (min_le_right _ _))
      obtain ⟨⟨hStar, hhStar_mem, hhStar_eq⟩, huniq⟩ := exists_unique_zero_near_simple_zero hr_pos
        hG0_zi (hd0_ne i) (hGε_cd.continuousOn.mono (hsub_Icc.trans hIcc_W)) (hr_deriv i)
        (hG0_cd.mono fun h hh ↦ hh₁.trans_le (hsub_Icc hh).1) hc0 hc1
      exact ⟨hStar, hhStar_mem, hhStar_eq, fun h' hh' hG' ↦
        huniq h' hStar hh' ⟨by linarith [hhStar_mem.1], by linarith [hhStar_mem.2]⟩ hG' hhStar_eq⟩
    choose hStar hhStar_mem hhStar_eq hhStar_uniq using hroot
    let Γ : Fin (m' + 1) → Set (ℝ × ℝ) := fun i ↦ orbitTrace (fPoly a n) h₁ h₂ (hStar i) ε
    let U : Fin (m' + 1) → Set (ℝ × ℝ) := fun i ↦
      {p : ℝ × ℝ | p.1 < 0 ∧ firstIntegralH p.1 p.2 ∈ Ioo (z i - r) (z i + r)}
    have hΓ_sub_U : ∀ i : Fin (m' + 1), Γ i ⊆ U i := fun i p hp ↦ by
      dsimp only [Γ] at hp; rw [orbitTrace_def, Set.mem_image] at hp
      obtain ⟨θ, hθ, rfl⟩ := hp
      have hhStar_Icc : hStar i ∈ Icc h₁ h₂ := Ioo_subset_Icc_self
        (hr_sub i ⟨by linarith [(hhStar_mem i).1], by linarith [(hhStar_mem i).2]⟩)
      have hhStar_dom := hIcc_W hhStar_Icc
      have hH_pos : 0 < orbitH (fPoly a n) h₁ h₂ (hStar i) ε θ :=
        (half_pos hh₁).trans (orbitH_pos_and_speed_pos hhStar_dom hε_poinc hθ).1.1
      have hosc := orbitH_oscillation_le hhStar_dom hε_poinc hCH_nonneg (fun α hα ↦
        (hCH_bd ε hε₁ α _ (Ioo_subset_Icc_self
          (orbitH_pos_and_speed_pos hhStar_dom hε_poinc hα).1)).2.2) θ hθ
      refine ⟨polarPoint_fst_neg hH_pos, ?_⟩
      rw [firstIntegralH_polarPoint hH_pos]
      have habs := abs_lt.mp (hosc.trans_lt hosc_lt)
      exact ⟨by linarith [(hhStar_mem i).1, habs.1], by linarith [(hhStar_mem i).2, habs.2]⟩
    have hU_sub_strip : ∀ i : Fin (m' + 1), U i ⊆ annulusStrip h₁ h₂ := fun i p hp ↦
      mem_annulusStrip.mpr ⟨hp.1, Ioo_subset_Icc_self (hr_sub i (Ioo_subset_Icc_self hp.2))⟩
    refine ⟨Γ, fun i j hij ↦ Set.disjoint_left.mpr fun p hpi hpj ↦ ?_, fun i ↦ ?_⟩
    · exact Set.disjoint_left.mp (hr_disj hij) (Ioo_subset_Icc_self (hΓ_sub_U i hpi).2)
        (Ioo_subset_Icc_self (hΓ_sub_U j hpj).2)
    · have hhStar_Icc : hStar i ∈ Icc h₁ h₂ := Ioo_subset_Icc_self
        (hr_sub i ⟨by linarith [(hhStar_mem i).1], by linarith [(hhStar_mem i).2]⟩)
      have hhStar_dom := hIcc_W hhStar_Icc
      have hfix : poincareH (fPoly a n) h₁ h₂ (hStar i) ε = hStar i := by
        have hm := smul_melnikovSlope_eq hhStar_dom hε_poinc
        have hGi := hhStar_eq i; dsimp only [Gε] at hGi
        rw [hGi, mul_zero] at hm; linarith
      obtain ⟨T, γ, hγ, hrange, _⟩ := exists_periodicOrbit_of_fixedPt (contDiff_fPoly a n)
        hh₁ hh₁₂.le hhStar_dom hε_poinc hfix
      refine ⟨(hΓ_sub_U i).trans (hU_sub_strip i), ⟨T, γ, hγ, hrange⟩, U i,
        isOpen_annulusIoo (z i - r) (z i + r), hΓ_sub_U i, fun T' γ' hγ' hγ'_U ↦ ?_⟩
      obtain ⟨h', hh'_Icc, hfix', hrange', hmem', _⟩ :=
        exists_unique_fixedPt_of_periodicOrbit (contDiff_fPoly a n) hh₁ hh₁₂.le hε_poinc
          (fun p hp ↦ hspd p hp ε hε₁) hγ' fun t ↦ hU_sub_strip i (hγ'_U (Set.mem_range_self t))
      have hh'_mem : h' ∈ Icc (z i - r) (z i + r) := by
        have hHu := (hγ'_U hmem').2
        have hh'_pos : 0 < h' := hh₁.trans_le hh'_Icc.1
        rw [← polarPoint_zero hh'_pos, firstIntegralH_polarPoint hh'_pos] at hHu
        exact Ioo_subset_Icc_self hHu
      have hG' : Gε h' = 0 := by
        have hm := smul_melnikovSlope_eq (hIcc_W hh'_Icc) hε_poinc
        rw [hfix', sub_self] at hm
        dsimp only [Gε]
        exact (mul_eq_zero.mp hm).resolve_left (abs_pos.mp hε_pos)
      rw [hrange', hhStar_uniq i h' hh'_mem hG']

end LimitCycleBounds

end Papers.arxiv_2503_09004
