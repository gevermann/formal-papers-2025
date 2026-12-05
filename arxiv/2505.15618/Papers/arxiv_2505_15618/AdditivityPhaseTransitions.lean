module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_15618.MacroscopicFluctuation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bodineau–Derrida Additivity Principle and Current Rate Expansions (`arXiv:2505.15618v1`)

Formalization of Section 16 of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms.

## Main declarations

- Section 16 (Bodineau–Derrida additivity principle, Beltrami integral, parametric rate, cumulants,
  and non-monotonic profiles): `SatisfiesBertiniConcavity`, `satisfiesBertiniConcavity_ssep`,
  `bertiniConcavity_eq_zrp`, `satisfiesBertiniConcavity_zrp`,
  `satisfiesBertiniConcavity_zrp_rwFreeEnergy`,
  `not_satisfiesBertiniConcavity_kmp`, `staticCurrentLagrangian`, `staticCurrentAction`,
  `deriv_spatial_current_eq_zero_of_timeIndep`, `timeIndep_current_eq_const`,
  `inv_mul_mftAction_timeIndep_eq`, `beltrami_legendre_staticCurrentLagrangian`,
  `beltrami_first_integral_staticCurrent`, `beltrami_ode_sq_staticCurrent`, `bdParamCurrent`,
  `bdParamRate`, `bdParamCurrent_and_rate_of_ode`, `bdParamCurrent_zero`, `bdParamRate_zero`,
  `bdMoment`, `bdQuadCubicApprox`, `bdQuadCubicApproxPrinted`, `bdCumulantApprox`,
  `bdParam_const_transport`, `bdQuadCubicApproxPrinted_ne_const_rate`,
  `bdQuadCubicApproxPrinted_counterexample`, `bdParam_jet_inversion_mod_fourth`,
  `bdLegendre_jet_duality_mod_fourth`, `bdCumulantApprox_derivs_zero`,
  `tendsto_bdMoment_fick_limits`, `bdNonMonotonicCurrent`, `bdNonMonotonicRate`,
  `bdNonMonotonic_current_and_rate_of_profile`, `bdNonMonotonic_freeParticle_witness`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`):
  - Section 16 (Bertini concavity criterion,
    lines 1771–1833).

## Formalization Notes

- `main.tex` (`arXiv:2505.15618v1`), Section 16, line 1800: the quadratic term in the expansion
  of $I(q)$ around $q = j^* = S_1$ is
  printed as $(q - j^*)^2 / (2 S_2)$, omitting a factor of $S_1$ in the numerator. Eliminating $K$
  between $q = S_1 - S_2 K + \frac{3}{2} S_3 K^2 + O(K^3)$ and
  $I = \frac{1}{2} S_1 S_2 K^2 - (S_1 S_3 + \frac{1}{2} S_2^2) K^3 + O(K^4)$ in `\label{Iq-add}`
  gives $I(q) = S_1 (q - j^*)^2 / (2 S_2) + (S_2^2 - S_1 S_3)(q - j^*)^3 / (2 S_2^3) +
  O((q - j^*)^4)$ (`bdQuadCubicApprox`, `bdParam_jet_inversion_mod_fourth`), matching the
  cumulant expansion on line 1806 (`bdLegendre_jet_duality_mod_fourth`). On $D = 1$, $\sigma = 1$,
  $\rho_1 = 3$, $\rho_2 = 1$ ($S_1 = S_2 = S_3 = 2$), the exact Bodineau–Derrida rate equals
  $(q - 2)^2 / 2 = \mathrm{bdQuadCubicApprox}$, whereas `\label{IIq-dev}` gives $(q - 2)^2 / 4$
  (`bdQuadCubicApproxPrinted_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

private lemma int_icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab hf

private lemma eq_const_of_deriv_eq_zero_on_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg_zero : ∀ x ∈ Ioo a b, deriv g x = 0) {x : ℝ} (hx : x ∈ Icc a b) : g x = g a := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hax
      (hg_cont.mono (Icc_subset_Icc_right hx.2))
      (hg_diff.mono (Ioo_subset_Ioo_right hx.2))
    have h0 : (g x - g a) / (x - a) = 0 := by rw [← hslope, hg_zero c ⟨hc.1, hc.2.trans_le hx.2⟩]
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hax.ne'))

/-! ### Section 16: Bodineau–Derrida Additivity Principle & Time-Independent Profiles -/

/-- Bertini et al. convexity/concavity criterion `D(ρ) σ''(ρ) ≤ D'(ρ) σ'(ρ)` on `U`, guaranteeing
time-independent optimal profiles in the current large-deviation variational problem. -/
def SatisfiesBertiniConcavity (D σ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ ρ ∈ U, D ρ * deriv (deriv σ) ρ ≤ deriv D ρ * deriv σ ρ

theorem satisfiesBertiniConcavity_def :
    SatisfiesBertiniConcavity = fun (D σ : ℝ → ℝ) (U : Set ℝ) ↦
      ∀ ρ ∈ U, D ρ * deriv (deriv σ) ρ ≤ deriv D ρ * deriv σ ρ := rfl

@[simp]
theorem satisfiesBertiniConcavity_iff {D σ : ℝ → ℝ} {U : Set ℝ} :
    SatisfiesBertiniConcavity D σ U ↔
      ∀ ρ ∈ U, D ρ * deriv (deriv σ) ρ ≤ deriv D ρ * deriv σ ρ := Iff.rfl

/-- SSEP satisfies Bertini's criterion everywhere (`D = 1`, `σ(ρ) = 2 ρ (1 - ρ)`,
`D σ'' = -4 ≤ 0 = D' σ'`). -/
theorem satisfiesBertiniConcavity_ssep :
    SatisfiesBertiniConcavity (fun _ ↦ (1 : ℝ)) (fun ρ ↦ 2 * ρ * (1 - ρ)) univ := by
  intro ρ _
  have h1 : (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ)) = fun ρ ↦ 2 * ρ - 2 * ρ ^ 2 := by ext r; ring
  have hd1 : deriv (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ)) = fun ρ ↦ 2 - 4 * ρ := by
    rw [h1]; ext r
    exact (((hasDerivAt_id r).const_mul 2).sub ((hasDerivAt_pow 2 r).const_mul 2)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ))) ρ = -4 := by
    rw [hd1]
    exact (((hasDerivAt_const ρ (2 : ℝ)).sub ((hasDerivAt_id ρ).const_mul 4))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)).deriv
  rw [hd2, deriv_const']; norm_num

/-- Zero Range Process (`D(ρ) = f''(ρ) exp(f'(ρ))`, `σ(ρ) = 2 exp(f'(ρ))`) saturates Bertini's
criterion with exact equality `D(ρ) σ''(ρ) = D'(ρ) σ'(ρ)` wherever `f` is `C^3` near `ρ`. -/
theorem bertiniConcavity_eq_zrp {f : ℝ → ℝ} {ρ : ℝ} (hf : ContDiffAt ℝ 3 f ρ) :
    (deriv (deriv f) ρ * Real.exp (deriv f ρ)) *
        deriv (deriv (fun r ↦ 2 * Real.exp (deriv f r))) ρ =
      deriv (fun r ↦ deriv (deriv f) r * Real.exp (deriv f r)) ρ *
        deriv (fun r ↦ 2 * Real.exp (deriv f r)) ρ := by
  have hc1 : ContDiffAt ℝ 2 (deriv f) ρ := hf.derivWithin (by decide)
  have hc2 : ContDiffAt ℝ 1 (deriv (deriv f)) ρ := hc1.derivWithin (by decide)
  have hd2_ev : ∀ᶠ r in 𝓝 ρ, DifferentiableAt ℝ (deriv f) r :=
    (hc1.eventually (by decide)).mono fun _ hr ↦ hr.differentiableAt (by decide)
  have hd2 : DifferentiableAt ℝ (deriv f) ρ := hd2_ev.self_of_nhds
  have hd3 : DifferentiableAt ℝ (deriv (deriv f)) ρ := hc2.differentiableAt (by decide)
  have hσ1_ev : deriv (fun r ↦ 2 * Real.exp (deriv f r)) =ᶠ[𝓝 ρ]
      fun r ↦ 2 * Real.exp (deriv f r) * deriv (deriv f) r :=
    hd2_ev.mono fun r hr ↦
      (((Real.hasDerivAt_exp (deriv f r)).comp r hr.hasDerivAt |>.const_mul 2)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)).deriv
  have hσ1 : deriv (fun r ↦ 2 * Real.exp (deriv f r)) ρ =
      2 * Real.exp (deriv f ρ) * deriv (deriv f) ρ := hσ1_ev.self_of_nhds
  have hσ2 : deriv (deriv (fun r ↦ 2 * Real.exp (deriv f r))) ρ =
      2 * Real.exp (deriv f ρ) * (deriv (deriv f) ρ) ^ 2 +
        2 * Real.exp (deriv f ρ) * deriv (deriv (deriv f)) ρ := by
    rw [hσ1_ev.deriv_eq]
    have hA : HasDerivAt (fun r ↦ 2 * Real.exp (deriv f r))
        (2 * Real.exp (deriv f ρ) * deriv (deriv f) ρ) ρ :=
      ((Real.hasDerivAt_exp (deriv f ρ)).comp ρ hd2.hasDerivAt |>.const_mul 2)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hB : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) ρ) ρ := hd3.hasDerivAt
    exact ((hA.mul hB).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by ring)).deriv
  have hD1 : deriv (fun r ↦ deriv (deriv f) r * Real.exp (deriv f r)) ρ =
      deriv (deriv (deriv f)) ρ * Real.exp (deriv f ρ) +
        (deriv (deriv f) ρ) ^ 2 * Real.exp (deriv f ρ) := by
    have hA : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) ρ) ρ := hd3.hasDerivAt
    have hB : HasDerivAt (fun r ↦ Real.exp (deriv f r))
        (Real.exp (deriv f ρ) * deriv (deriv f) ρ) ρ :=
      ((Real.hasDerivAt_exp (deriv f ρ)).comp ρ hd2.hasDerivAt)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ((hA.mul hB).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by ring)).deriv
  rw [hσ2, hD1, hσ1]; ring

/-- Zero Range Process satisfies Bertini's criterion on any open set `U` where the free energy `f`
is `C^3`. -/
theorem satisfiesBertiniConcavity_zrp {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 3 f U) :
    SatisfiesBertiniConcavity (fun r ↦ deriv (deriv f) r * Real.exp (deriv f r))
      (fun r ↦ 2 * Real.exp (deriv f r)) U :=
  fun _ hρ ↦ (bertiniConcavity_eq_zrp (hf.contDiffAt (hU.mem_nhds hρ))).le

/-- Direct instantiation of `satisfiesBertiniConcavity_zrp` on `(0, ∞)` for the free-particle
free energy `f(ρ) = ρ log ρ - ρ`. -/
theorem satisfiesBertiniConcavity_zrp_rwFreeEnergy :
    SatisfiesBertiniConcavity
      (fun r ↦ deriv (deriv (fun ρ ↦ ρ * Real.log ρ - ρ)) r *
        Real.exp (deriv (fun ρ ↦ ρ * Real.log ρ - ρ) r))
      (fun r ↦ 2 * Real.exp (deriv (fun ρ ↦ ρ * Real.log ρ - ρ) r)) (Ioi (0 : ℝ)) := by
  refine satisfiesBertiniConcavity_zrp isOpen_Ioi ?_
  have hlog : ContDiffOn ℝ 3 Real.log (Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx
  exact (contDiffOn_id.mul hlog).sub contDiffOn_id

/-- The KMP model (`D = 1`, `σ(ρ) = 2 ρ^2`) fails Bertini's criterion on `(0, ∞)`. -/
theorem not_satisfiesBertiniConcavity_kmp :
    ¬ SatisfiesBertiniConcavity (fun _ ↦ (1 : ℝ)) (fun ρ ↦ 2 * ρ ^ 2) (Ioi 0) := by
  intro h
  have h1 := h 1 zero_lt_one
  have hd1 : deriv (fun ρ : ℝ ↦ 2 * ρ ^ 2) = fun ρ ↦ 4 * ρ := by
    ext r
    exact (((hasDerivAt_pow 2 r).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv (fun ρ : ℝ ↦ 2 * ρ ^ 2)) 1 = 4 := by
    rw [hd1]
    exact (((hasDerivAt_id (1 : ℝ)).const_mul 4).congr_deriv (by ring)).deriv
  rw [hd2, deriv_const'] at h1; norm_num at h1

/-- Static current Lagrangian `(q + p D(r)) ^ 2 / (2 σ(r))` for time-independent profiles. -/
def staticCurrentLagrangian (D σ : ℝ → ℝ) (q r p : ℝ) : ℝ :=
  (q + p * D r) ^ 2 / (2 * σ r)

theorem staticCurrentLagrangian_def :
    staticCurrentLagrangian = fun (D σ : ℝ → ℝ) (q r p : ℝ) ↦
      (q + p * D r) ^ 2 / (2 * σ r) := rfl

@[simp, grind =]
theorem staticCurrentLagrangian_apply (D σ : ℝ → ℝ) (q r p : ℝ) :
    staticCurrentLagrangian D σ q r p = (q + p * D r) ^ 2 / (2 * σ r) := rfl

/-- Time-independent Bodineau–Derrida action functional
`∫_{0..1} (q + ρ'(x) D(ρ(x)))^2 / (2 σ(ρ(x)))`. -/
def staticCurrentAction (D σ : ℝ → ℝ) (q : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, staticCurrentLagrangian D σ q (ρ x) (deriv ρ x)

theorem staticCurrentAction_def :
    staticCurrentAction = fun (D σ : ℝ → ℝ) (q : ℝ) (ρ : ℝ → ℝ) ↦
      ∫ x in (0 : ℝ)..1, staticCurrentLagrangian D σ q (ρ x) (deriv ρ x) := rfl

@[simp, grind =]
theorem staticCurrentAction_apply (D σ : ℝ → ℝ) (q : ℝ) (ρ : ℝ → ℝ) :
    staticCurrentAction D σ q ρ =
      ∫ x in (0 : ℝ)..1, staticCurrentLagrangian D σ q (ρ x) (deriv ρ x) := rfl

/-- A time-independent density profile forces `∂_x j = 0` on `(0, 1) × (0, τ)`. -/
theorem deriv_spatial_current_eq_zero_of_timeIndep {ρ₀ : ℝ → ℝ} {j : ℝ → ℝ → ℝ} {τ : ℝ}
    (hcont : SatisfiesContinuity1D (fun x _ ↦ ρ₀ x) j 0 τ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    deriv (fun y ↦ j y t) x = 0 := by
  have h := hcont x hx t ht
  rw [deriv_const'] at h
  linarith

/-- For a time-independent density profile with constant-in-time boundary flux `j(0, t) = q`,
the macroscopic current is identically constant `j(x, t) = q` on `[0, 1] × (0, τ)`. -/
theorem timeIndep_current_eq_const {ρ₀ : ℝ → ℝ} {j : ℝ → ℝ → ℝ} {τ q : ℝ}
    (hcont : SatisfiesContinuity1D (fun x _ ↦ ρ₀ x) j 0 τ)
    (hj_cont : ∀ t ∈ Ioo 0 τ, ContinuousOn (fun x ↦ j x t) (Icc 0 1))
    (hj_diff : ∀ t ∈ Ioo 0 τ, DifferentiableOn ℝ (fun x ↦ j x t) (Ioo 0 1))
    (hj_left : ∀ t ∈ Ioo 0 τ, j 0 t = q)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo 0 τ) : j x t = q :=
  (eq_const_of_deriv_eq_zero_on_Icc (hj_cont t ht) (hj_diff t ht)
    (fun _ hy ↦ deriv_spatial_current_eq_zero_of_timeIndep hcont hy ht) hx).trans (hj_left t ht)

/-- For a time-independent profile `(ρ₀, q)` over `[0, τ]` (`τ > 0`), the time-averaged MFT
action equals `staticCurrentAction D σ q ρ₀`. -/
theorem inv_mul_mftAction_timeIndep_eq (D σ : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (q : ℝ) (ρ₀ : ℝ → ℝ) :
    τ⁻¹ * mftAction D σ 0 τ (fun x _ ↦ ρ₀ x) (fun _ _ ↦ q) =
      staticCurrentAction D σ q ρ₀ := by
  rw [mftAction_def, staticCurrentAction_apply]
  dsimp only
  have hinner : ∀ t : ℝ, (∫ x in (0 : ℝ)..1, mftLagrangian D σ (ρ₀ x) (deriv ρ₀ x) q) =
      ∫ x in (0 : ℝ)..1, staticCurrentLagrangian D σ q (ρ₀ x) (deriv ρ₀ x) := fun _ ↦ by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mftLagrangian_def, staticCurrentLagrangian_def]; ring_nf
  rw [intervalIntegral.integral_congr fun t _ ↦ hinner t, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  have hτne := hτ.ne'
  field_simp [hτne]

/-- Algebraic Legendre / Beltrami identity for `staticCurrentLagrangian`. -/
theorem beltrami_legendre_staticCurrentLagrangian (D σ : ℝ → ℝ) (q r p : ℝ)
    (hσ : σ r ≠ 0) :
    p * deriv (staticCurrentLagrangian D σ q r) p - staticCurrentLagrangian D σ q r p =
      ((p * D r) ^ 2 - q ^ 2) / (2 * σ r) := by
  have hd : HasDerivAt (staticCurrentLagrangian D σ q r)
      (2 * (q + p * D r) * D r / (2 * σ r)) p := by
    have hlin : HasDerivAt (fun x ↦ q + x * D r) (D r) p := by
      simpa using (hasDerivAt_id p).mul_const (D r) |>.const_add q
    simpa [staticCurrentLagrangian_def, mul_assoc] using (hlin.pow 2).div_const (2 * σ r)
  rw [hd.deriv, staticCurrentLagrangian_apply]
  field_simp [hσ]
  ring

/-- Beltrami's first-integral theorem: any `C^2` solution `ρ` of the Euler–Lagrange equation for
`staticCurrentLagrangian` has constant Hamiltonian `((ρ' D(ρ))^2 - q^2) / (2 σ(ρ)) = E` on
`[0, 1]`. -/
theorem beltrami_first_integral_staticCurrent {D σ ρ : ℝ → ℝ} {q : ℝ}
    (hσ_ne : ∀ x ∈ Icc (0 : ℝ) 1, σ (ρ x) ≠ 0)
    (hD_diff : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ D (ρ x))
    (hσ_diff : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ σ (ρ x))
    (hρ_diff : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ρ (deriv ρ x) x)
    (hρ'_diff : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (deriv ρ) (deriv (deriv ρ) x) x)
    (hρ'_c : ContinuousOn (deriv ρ) (Icc 0 1))
    (hEL : ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun y ↦ deriv (staticCurrentLagrangian D σ q (ρ y)) (deriv ρ y)) x =
        deriv (fun r ↦ staticCurrentLagrangian D σ q r (deriv ρ x)) (ρ x)) :
    ∃ E : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ((deriv ρ x * D (ρ x)) ^ 2 - q ^ 2) / (2 * σ (ρ x)) = E := by
  let H : ℝ → ℝ := fun x ↦
    deriv ρ x * deriv (staticCurrentLagrangian D σ q (ρ x)) (deriv ρ x) -
      staticCurrentLagrangian D σ q (ρ x) (deriv ρ x)
  have hH_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      H x = ((deriv ρ x * D (ρ x)) ^ 2 - q ^ 2) / (2 * σ (ρ x)) := fun x hx ↦
    beltrami_legendre_staticCurrentLagrangian D σ q (ρ x) (deriv ρ x) (hσ_ne x hx)
  have hDρ_c : ContinuousOn (fun x ↦ D (ρ x)) (Icc 0 1) := fun x hx ↦
    ((hD_diff x hx).continuousAt.comp (hρ_diff x hx).continuousAt).continuousWithinAt
  have hσρ_c : ContinuousOn (fun x ↦ σ (ρ x)) (Icc 0 1) := fun x hx ↦
    ((hσ_diff x hx).continuousAt.comp (hρ_diff x hx).continuousAt).continuousWithinAt
  have hH_cont : ContinuousOn H (Icc 0 1) := by
    have heq : EqOn H (fun x ↦ ((deriv ρ x * D (ρ x)) ^ 2 - q ^ 2) / (2 * σ (ρ x))) (Icc 0 1) :=
      hH_eq
    refine ContinuousOn.congr ?_ heq
    exact (((hρ'_c.mul hDρ_c).pow 2).sub continuousOn_const).div
      (continuousOn_const.mul hσρ_c) fun x hx ↦ mul_ne_zero two_ne_zero (hσ_ne x hx)
  have hLp : ∀ x ∈ Icc (0 : ℝ) 1, deriv (staticCurrentLagrangian D σ q (ρ x)) (deriv ρ x) =
      (q + deriv ρ x * D (ρ x)) * D (ρ x) / σ (ρ x) := by
    intro x hx
    have hd : HasDerivAt (staticCurrentLagrangian D σ q (ρ x))
        (2 * (q + deriv ρ x * D (ρ x)) * D (ρ x) / (2 * σ (ρ x))) (deriv ρ x) := by
      have hlin : HasDerivAt (fun p ↦ q + p * D (ρ x)) (D (ρ x)) (deriv ρ x) := by
        simpa using (hasDerivAt_id (deriv ρ x)).mul_const (D (ρ x)) |>.const_add q
      simpa [staticCurrentLagrangian_def, mul_assoc] using (hlin.pow 2).div_const (2 * σ (ρ x))
    rw [hd.deriv]; field_simp [hσ_ne x hx]
  have hLr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ p : ℝ,
      HasDerivAt (fun z ↦ staticCurrentLagrangian D σ q z p)
        ((2 * (q + p * D (ρ x)) * (p * deriv D (ρ x)) * (2 * σ (ρ x)) -
          (q + p * D (ρ x)) ^ 2 * (2 * deriv σ (ρ x))) / (2 * σ (ρ x)) ^ 2) (ρ x) := by
    intro x hx p
    have hnum : HasDerivAt (fun z ↦ (q + p * D z) ^ 2)
        (2 * (q + p * D (ρ x)) * (p * deriv D (ρ x))) (ρ x) := by
      have hlin : HasDerivAt (fun z ↦ q + p * D z) (p * deriv D (ρ x)) (ρ x) :=
        (((hD_diff x hx).hasDerivAt.const_mul p).const_add q).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
      exact (hlin.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by ring)
    have hden : HasDerivAt (fun z ↦ 2 * σ z) (2 * deriv σ (ρ x)) (ρ x) :=
      (hσ_diff x hx).hasDerivAt.const_mul 2
    exact (hnum.div hden (mul_ne_zero two_ne_zero (hσ_ne x hx))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hLp_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun y ↦ deriv (staticCurrentLagrangian D σ q (ρ y)) (deriv ρ y)) x := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have hev : (fun y ↦ deriv (staticCurrentLagrangian D σ q (ρ y)) (deriv ρ y)) =ᶠ[𝓝 x]
        fun y ↦ (q + deriv ρ y * D (ρ y)) * D (ρ y) / σ (ρ y) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hLp y (Ioo_subset_Icc_self hy)
    have hDρ : DifferentiableAt ℝ (fun y ↦ D (ρ y)) x :=
      ((hD_diff x hx').hasDerivAt.comp x (hρ_diff x hx')).differentiableAt
    have hσρ : DifferentiableAt ℝ (fun y ↦ σ (ρ y)) x :=
      ((hσ_diff x hx').hasDerivAt.comp x (hρ_diff x hx')).differentiableAt
    exact ((((differentiableAt_const q |>.add
      ((hρ'_diff x hx').differentiableAt.mul hDρ)).mul hDρ)).div
      hσρ (hσ_ne x hx')).congr_of_eventuallyEq hev
  have hH_deriv_zero : ∀ x ∈ Ioo (0 : ℝ) 1, deriv H x = 0 := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    let φ : ℝ → ℝ := fun y ↦ deriv (staticCurrentLagrangian D σ q (ρ y)) (deriv ρ y)
    have hφ : HasDerivAt φ (deriv φ x) x := (hLp_deriv x hx).hasDerivAt
    have h1 : HasDerivAt (fun y ↦ deriv ρ y * φ y)
        (deriv (deriv ρ) x * φ x + deriv ρ x * deriv φ x) x :=
      (hρ'_diff x hx').mul hφ
    have h2 : HasDerivAt (fun y ↦ staticCurrentLagrangian D σ q (ρ y) (deriv ρ y))
        ((deriv (fun r ↦ staticCurrentLagrangian D σ q r (deriv ρ x)) (ρ x)) * deriv ρ x +
          φ x * deriv (deriv ρ) x) x := by
      have hDρ := ((hD_diff x hx').hasDerivAt.comp x (hρ_diff x hx')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hσρ := ((hσ_diff x hx').hasDerivAt.comp x (hρ_diff x hx')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hnum := (((hasDerivAt_const x q).add ((hρ'_diff x hx').mul hDρ)).pow 2)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hdiv := (hnum.div (hσρ.const_mul 2) (mul_ne_zero two_ne_zero (hσ_ne x hx')))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      refine hdiv.congr_deriv ?_
      rw [(hLr x hx' (deriv ρ x)).deriv]
      rw [show φ x = (q + deriv ρ x * D (ρ x)) * D (ρ x) / σ (ρ x) from hLp x hx']
      simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      have hσne := hσ_ne x hx'
      field_simp [hσne]
      ring
    have hH_hd : HasDerivAt H (deriv ρ x * deriv φ x -
        deriv (fun r ↦ staticCurrentLagrangian D σ q r (deriv ρ x)) (ρ x) * deriv ρ x) x :=
      ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    rw [hH_hd.deriv, hEL x hx]; ring
  have hH_diff : DifferentiableOn ℝ H (Ioo 0 1) := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have hev : H =ᶠ[𝓝 x] fun y ↦ ((deriv ρ y * D (ρ y)) ^ 2 - q ^ 2) / (2 * σ (ρ y)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hH_eq y (Ioo_subset_Icc_self hy)
    have hDρ : DifferentiableAt ℝ (fun y ↦ D (ρ y)) x :=
      ((hD_diff x hx').hasDerivAt.comp x (hρ_diff x hx')).differentiableAt
    have hσρ : DifferentiableAt ℝ (fun y ↦ σ (ρ y)) x :=
      ((hσ_diff x hx').hasDerivAt.comp x (hρ_diff x hx')).differentiableAt
    exact ((((((hρ'_diff x hx').differentiableAt.mul hDρ).pow 2).sub
      (differentiableAt_const _)).div (hσρ.const_mul 2)
      (mul_ne_zero two_ne_zero (hσ_ne x hx'))).congr_of_eventuallyEq hev).differentiableWithinAt
  refine ⟨H 0, fun x hx ↦ ?_⟩
  rw [← hH_eq x hx]
  exact eq_const_of_deriv_eq_zero_on_Icc hH_cont hH_diff hH_deriv_zero hx

/-- Rearranged Bodineau–Derrida ODE `(D(ρ(x)) ρ'(x)) ^ 2 = q ^ 2 (1 + 2 K σ(ρ(x)))` when `q ≠
0`, setting `K = E / q ^ 2`. -/
theorem beltrami_ode_sq_staticCurrent {D σ ρ : ℝ → ℝ} {q E : ℝ} (hq : q ≠ 0)
    (hσ_ne : ∀ x ∈ Icc (0 : ℝ) 1, σ (ρ x) ≠ 0)
    (hE : ∀ x ∈ Icc (0 : ℝ) 1, ((deriv ρ x * D (ρ x)) ^ 2 - q ^ 2) / (2 * σ (ρ x)) = E) :
    ∀ x ∈ Icc (0 : ℝ) 1, (D (ρ x) * deriv ρ x) ^ 2 = q ^ 2 * (1 + 2 * (E / q ^ 2) * σ (ρ x)) := by
  intro x hx
  have h := hE x hx
  have hσne := hσ_ne x hx
  field_simp [hq, hσne] at h ⊢
  linarith

/-- Parametric Bodineau–Derrida current `q(K) = ∫_{ρ₂}^{ρ₁} D(ρ) / √(1 + 2 K σ(ρ)) dρ`. -/
def bdParamCurrent (D σ : ℝ → ℝ) (ρ₁ ρ₂ K : ℝ) : ℝ :=
  ∫ r in ρ₂..ρ₁, D r / Real.sqrt (1 + 2 * K * σ r)

theorem bdParamCurrent_def :
    bdParamCurrent = fun (D σ : ℝ → ℝ) (ρ₁ ρ₂ K : ℝ) ↦
      ∫ r in ρ₂..ρ₁, D r / Real.sqrt (1 + 2 * K * σ r) := rfl

@[simp, grind =]
theorem bdParamCurrent_apply (D σ : ℝ → ℝ) (ρ₁ ρ₂ K : ℝ) :
    bdParamCurrent D σ ρ₁ ρ₂ K = ∫ r in ρ₂..ρ₁, D r / Real.sqrt (1 + 2 * K * σ r) := rfl

/-- Parametric Bodineau–Derrida rate function
`I(q) = q ∫_{ρ₂}^{ρ₁} (D(ρ) / σ(ρ)) ((1 + K σ(ρ)) / √(1 + 2 K σ(ρ)) - 1) dρ`. -/
def bdParamRate (D σ : ℝ → ℝ) (ρ₁ ρ₂ K q : ℝ) : ℝ :=
  q * ∫ r in ρ₂..ρ₁, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r) - 1)

theorem bdParamRate_def :
    bdParamRate = fun (D σ : ℝ → ℝ) (ρ₁ ρ₂ K q : ℝ) ↦
      q * ∫ r in ρ₂..ρ₁, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r) - 1) := rfl

@[simp, grind =]
theorem bdParamRate_apply (D σ : ℝ → ℝ) (ρ₁ ρ₂ K q : ℝ) :
    bdParamRate D σ ρ₁ ρ₂ K q =
      q * ∫ r in ρ₂..ρ₁, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r) - 1) := rfl

/-- If `ρ` on `[0, 1]` solves `D(ρ) ρ' = -q √(1 + 2 K σ(ρ))` with `ρ(0) = ρ₁`, `ρ(1) = ρ₂`, then
`q = bdParamCurrent D σ ρ₁ ρ₂ K` and `staticCurrentAction D σ q ρ = bdParamRate D σ ρ₁ ρ₂ K q`. -/
theorem bdParamCurrent_and_rate_of_ode {D σ ρ : ℝ → ℝ} {ρ₁ ρ₂ K q : ℝ}
    (hD_c : Continuous D) (hσ_c : Continuous σ)
    (hρ_diff : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ρ (deriv ρ x) x)
    (hρ'_c : ContinuousOn (deriv ρ) (Icc 0 1))
    (hbc0 : ρ 0 = ρ₁) (hbc1 : ρ 1 = ρ₂)
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < σ (ρ x) ∧ 0 < 1 + 2 * K * σ (ρ x))
    (hode : ∀ x ∈ Icc (0 : ℝ) 1, D (ρ x) * deriv ρ x = -q * Real.sqrt (1 + 2 * K * σ (ρ x))) :
    q = bdParamCurrent D σ ρ₁ ρ₂ K ∧
      staticCurrentAction D σ q ρ = bdParamRate D σ ρ₁ ρ₂ K q := by
  have hsub_cur : (∫ x in (0 : ℝ)..1, D (ρ x) / Real.sqrt (1 + 2 * K * σ (ρ x)) * deriv ρ x) =
      ∫ r in ρ₁..ρ₂, D r / Real.sqrt (1 + 2 * K * σ r) := by
    have hρ_u : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt ρ (deriv ρ x) x := by
      rw [uIcc_of_le zero_le_one]; exact hρ_diff
    have hρ'_u : ContinuousOn (deriv ρ) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact hρ'_c
    have hg_c : ContinuousOn (fun r ↦ D r / Real.sqrt (1 + 2 * K * σ r)) (ρ '' uIcc 0 1) := by
      refine hD_c.continuousOn.div
        ((continuousOn_const.add (continuousOn_const.mul hσ_c.continuousOn)).sqrt) ?_
      rintro r ⟨x, hx, rfl⟩
      rw [uIcc_of_le zero_le_one] at hx
      exact (Real.sqrt_pos.mpr (hpos x hx).2).ne'
    simpa [hbc0, hbc1, Function.comp] using
      intervalIntegral.integral_comp_mul_deriv' hρ_u hρ'_u hg_c
  have hcur : q = bdParamCurrent D σ ρ₁ ρ₂ K := by
    rw [bdParamCurrent_apply, intervalIntegral.integral_symm ρ₁ ρ₂, ← hsub_cur]
    have hcongr : ∫ x in (0 : ℝ)..1, D (ρ x) / Real.sqrt (1 + 2 * K * σ (ρ x)) * deriv ρ x =
        ∫ _ in (0 : ℝ)..1, (-q) := by
      refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le zero_le_one]; intro x hx
      have hsq : Real.sqrt (1 + 2 * K * σ (ρ x)) ≠ 0 := (Real.sqrt_pos.mpr (hpos x hx).2).ne'
      calc D (ρ x) / Real.sqrt (1 + 2 * K * σ (ρ x)) * deriv ρ x
          = (D (ρ x) * deriv ρ x) / Real.sqrt (1 + 2 * K * σ (ρ x)) := by ring
        _ = (-q * Real.sqrt (1 + 2 * K * σ (ρ x))) / Real.sqrt (1 + 2 * K * σ (ρ x)) := by
            rw [hode x hx]
        _ = -q := by field_simp [hsq]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, neg_neg]
  have hg2_eq : ContinuousOn (fun r ↦ (D r / σ r) * ((1 + K * σ r) /
      Real.sqrt (1 + 2 * K * σ r) - 1)) (ρ '' uIcc 0 1) := by
    refine (hD_c.continuousOn.div hσ_c.continuousOn ?_).mul
      (((continuousOn_const.add (continuousOn_const.mul hσ_c.continuousOn)).div
        ((continuousOn_const.add (continuousOn_const.mul hσ_c.continuousOn)).sqrt) ?_).sub
        continuousOn_const)
    · rintro r ⟨x, hx, rfl⟩; rw [uIcc_of_le zero_le_one] at hx; exact (hpos x hx).1.ne'
    · rintro r ⟨x, hx, rfl⟩; rw [uIcc_of_le zero_le_one] at hx
      exact (Real.sqrt_pos.mpr (hpos x hx).2).ne'
  have hsub_rate : (∫ x in (0 : ℝ)..1,
      ((D (ρ x) / σ (ρ x)) * ((1 + K * σ (ρ x)) / Real.sqrt (1 + 2 * K * σ (ρ x)) - 1)) *
        deriv ρ x) =
      ∫ r in ρ₁..ρ₂, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r) - 1) := by
    have hρ_u : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt ρ (deriv ρ x) x := by
      rw [uIcc_of_le zero_le_one]; exact hρ_diff
    have hρ'_u : ContinuousOn (deriv ρ) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact hρ'_c
    simpa [hbc0, hbc1, Function.comp] using
      intervalIntegral.integral_comp_mul_deriv' hρ_u hρ'_u hg2_eq
  have hlag_pt : ∀ x ∈ Icc (0 : ℝ) 1,
      staticCurrentLagrangian D σ q (ρ x) (deriv ρ x) =
        q ^ 2 * (1 + K * σ (ρ x)) / σ (ρ x) + q * (D (ρ x) / σ (ρ x)) * deriv ρ x := by
    intro x hx
    have hσne := (hpos x hx).1.ne'
    have hsq : Real.sqrt (1 + 2 * K * σ (ρ x)) ^ 2 = 1 + 2 * K * σ (ρ x) :=
      Real.sq_sqrt (hpos x hx).2.le
    rw [staticCurrentLagrangian_apply]
    have hod := hode x hx
    have hid : (q + deriv ρ x * D (ρ x)) ^ 2 =
        q ^ 2 + 2 * q * (D (ρ x) * deriv ρ x) + (D (ρ x) * deriv ρ x) ^ 2 := by ring
    have hod2 : (D (ρ x) * deriv ρ x) ^ 2 = q ^ 2 * (1 + 2 * K * σ (ρ x)) := by
      rw [hod, mul_pow, neg_sq, hsq]
    rw [hid, hod2]
    field_simp [hσne]
    ring
  have hcongr_act : staticCurrentAction D σ q ρ =
      (-q) * ∫ x in (0 : ℝ)..1,
        ((D (ρ x) / σ (ρ x)) * ((1 + K * σ (ρ x)) / Real.sqrt (1 + 2 * K * σ (ρ x)) - 1)) *
          deriv ρ x := by
    rw [staticCurrentAction_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le zero_le_one]; intro x hx
    dsimp only
    have hσne := (hpos x hx).1.ne'
    set sq := Real.sqrt (1 + 2 * K * σ (ρ x))
    have hsq_ne : sq ≠ 0 := (Real.sqrt_pos.mpr (hpos x hx).2).ne'
    have hDρ : D (ρ x) * deriv ρ x = -q * sq := hode x hx
    rw [hlag_pt x hx]
    have hmul : -q * (D (ρ x) / σ (ρ x) * ((1 + K * σ (ρ x)) / sq - 1) * deriv ρ x) =
        ((1 + K * σ (ρ x)) / sq) * (-(q * (D (ρ x) * deriv ρ x)) / σ (ρ x)) +
          q * (D (ρ x) / σ (ρ x)) * deriv ρ x := by ring
    rw [hmul, hDρ]
    field_simp [hσne, hsq_ne]
  have hrate : staticCurrentAction D σ q ρ = bdParamRate D σ ρ₁ ρ₂ K q := by
    rw [hcongr_act, hsub_rate, bdParamRate_apply, intervalIntegral.integral_symm ρ₁ ρ₂]
    ring
  exact ⟨hcur, hrate⟩

/-- At `K = 0`, `bdParamCurrent` reduces to the steady-state Fick current `j^* = ∫_{ρ₂}^{ρ₁} D(ρ)`
and `bdParamRate` vanishes identically. -/
theorem bdParamCurrent_zero (D σ : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) :
    bdParamCurrent D σ ρ₁ ρ₂ 0 = ∫ r in ρ₂..ρ₁, D r := by
  simp [bdParamCurrent_apply]

theorem bdParamRate_zero (D σ : ℝ → ℝ) (ρ₁ ρ₂ q : ℝ) :
    bdParamRate D σ ρ₁ ρ₂ 0 q = 0 := by
  simp [bdParamRate_apply]

/-- Moment integrals `S_n = ∫_{ρ₂}^{ρ₁} σ(ρ) ^ (n - 1) * D(ρ) dρ` (so `S_1 = j^*`). -/
def bdMoment (D σ : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (n : ℕ) : ℝ :=
  ∫ r in ρ₂..ρ₁, σ r ^ (n - 1) * D r

theorem bdMoment_def :
    bdMoment = fun (D σ : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (n : ℕ) ↦
      ∫ r in ρ₂..ρ₁, σ r ^ (n - 1) * D r := rfl

@[simp, grind =]
theorem bdMoment_apply (D σ : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (n : ℕ) :
    bdMoment D σ ρ₁ ρ₂ n = ∫ r in ρ₂..ρ₁, σ r ^ (n - 1) * D r := rfl

/-- Repaired cubic Taylor expansion of `I(q)` around `j^* = S_1`:
`S_1 (q - S_1)^2 / (2 S_2) + (S_2^2 - S_1 S_3) (q - S_1)^3 / (2 S_2^3)`. -/
def bdQuadCubicApprox (S₁ S₂ S₃ q : ℝ) : ℝ :=
  S₁ * (q - S₁) ^ 2 / (2 * S₂) + (S₂ ^ 2 - S₁ * S₃) * (q - S₁) ^ 3 / (2 * S₂ ^ 3)

theorem bdQuadCubicApprox_def :
    bdQuadCubicApprox = fun S₁ S₂ S₃ q ↦
      S₁ * (q - S₁) ^ 2 / (2 * S₂) + (S₂ ^ 2 - S₁ * S₃) * (q - S₁) ^ 3 / (2 * S₂ ^ 3) := rfl

@[simp, grind =]
theorem bdQuadCubicApprox_apply (S₁ S₂ S₃ q : ℝ) :
    bdQuadCubicApprox S₁ S₂ S₃ q =
      S₁ * (q - S₁) ^ 2 / (2 * S₂) + (S₂ ^ 2 - S₁ * S₃) * (q - S₁) ^ 3 / (2 * S₂ ^ 3) := rfl

/-- Printed expression from `main.tex` line 1800, omitting `S_1` in the
quadratic numerator. -/
def bdQuadCubicApproxPrinted (S₁ S₂ S₃ q : ℝ) : ℝ :=
  (q - S₁) ^ 2 / (2 * S₂) + (S₂ ^ 2 - S₁ * S₃) * (q - S₁) ^ 3 / (2 * S₂ ^ 3)

theorem bdQuadCubicApproxPrinted_def :
    bdQuadCubicApproxPrinted = fun S₁ S₂ S₃ q ↦
      (q - S₁) ^ 2 / (2 * S₂) + (S₂ ^ 2 - S₁ * S₃) * (q - S₁) ^ 3 / (2 * S₂ ^ 3) := rfl

@[simp, grind =]
theorem bdQuadCubicApproxPrinted_apply (S₁ S₂ S₃ q : ℝ) :
    bdQuadCubicApproxPrinted S₁ S₂ S₃ q =
      (q - S₁) ^ 2 / (2 * S₂) + (S₂ ^ 2 - S₁ * S₃) * (q - S₁) ^ 3 / (2 * S₂ ^ 3) := rfl

/-- Cumulant generating function cubic expansion
`μ(λ) = S_1 λ + (S_2 / (2 S_1)) λ^2 + ((S_1 S_3 - S_2^2) / (2 S_1^3)) λ^3`. -/
def bdCumulantApprox (S₁ S₂ S₃ lam : ℝ) : ℝ :=
  S₁ * lam + (S₂ / (2 * S₁)) * lam ^ 2 + ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * lam ^ 3

theorem bdCumulantApprox_def :
    bdCumulantApprox = fun S₁ S₂ S₃ lam ↦
      S₁ * lam + (S₂ / (2 * S₁)) * lam ^ 2 + ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * lam ^ 3 := rfl

@[simp, grind =]
theorem bdCumulantApprox_apply (S₁ S₂ S₃ lam : ℝ) :
    bdCumulantApprox S₁ S₂ S₃ lam =
      S₁ * lam + (S₂ / (2 * S₁)) * lam ^ 2 + ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * lam ^ 3 := rfl

/-- Exact evaluation on constant transport coefficients `D = d₀`, `σ = s₀`:
eliminating `K = ((S_1 / q)^2 - 1) / (2 s₀)` makes `bdParamRate` equal `(q - S_1)^2 / (2 s₀)`,
which matches `bdQuadCubicApprox S₁ S₂ S₃ q` identically. -/
theorem bdParam_const_transport {d₀ s₀ ρ₁ ρ₂ q : ℝ} (hd₀ : 0 < d₀) (hs₀ : 0 < s₀)
    (hρ : ρ₂ < ρ₁) (hq : 0 < q) :
    let D : ℝ → ℝ := fun _ ↦ d₀
    let σ : ℝ → ℝ := fun _ ↦ s₀
    let S₁ := bdMoment D σ ρ₁ ρ₂ 1
    let S₂ := bdMoment D σ ρ₁ ρ₂ 2
    let S₃ := bdMoment D σ ρ₁ ρ₂ 3
    let K := ((S₁ / q) ^ 2 - 1) / (2 * s₀)
    S₁ = d₀ * (ρ₁ - ρ₂) ∧ S₂ = s₀ * S₁ ∧ S₃ = s₀ ^ 2 * S₁ ∧
      bdParamCurrent D σ ρ₁ ρ₂ K = q ∧
      bdParamRate D σ ρ₁ ρ₂ K q = (q - S₁) ^ 2 / (2 * s₀) ∧
      bdParamRate D σ ρ₁ ρ₂ K q = bdQuadCubicApprox S₁ S₂ S₃ q := by
  intro D σ S₁ S₂ S₃ K
  have hS1 : S₁ = d₀ * (ρ₁ - ρ₂) := by simp [S₁, bdMoment_apply, D]; ring
  have hS2 : S₂ = s₀ * S₁ := by simp [S₂, S₁, bdMoment_apply, D, σ]
  have hS3 : S₃ = s₀ ^ 2 * S₁ := by simp [S₃, S₁, bdMoment_apply, D, σ]
  have hS1_pos : 0 < S₁ := by rw [hS1]; exact mul_pos hd₀ (sub_pos.mpr hρ)
  have h1K : 1 + 2 * K * s₀ = (S₁ / q) ^ 2 := by
    have hs0ne := hs₀.ne'; simp only [K]; field_simp [hs0ne]; ring
  have hsq : Real.sqrt (1 + 2 * K * s₀) = S₁ / q := by
    rw [h1K, Real.sqrt_sq (div_pos hS1_pos hq).le]
  have hcur : bdParamCurrent D σ ρ₁ ρ₂ K = q := by
    rw [bdParamCurrent_apply]
    simp only [D, σ, intervalIntegral.integral_const, smul_eq_mul]
    rw [hsq]
    have hS1ne := hS1_pos.ne'
    have hqne := hq.ne'
    calc (ρ₁ - ρ₂) * (d₀ / (S₁ / q)) = S₁ / (S₁ / q) := by rw [hS1]; ring
      _ = q := by field_simp [hS1ne, hqne]
  have hrate : bdParamRate D σ ρ₁ ρ₂ K q = (q - S₁) ^ 2 / (2 * s₀) := by
    rw [bdParamRate_apply]
    simp only [D, σ, intervalIntegral.integral_const, smul_eq_mul]
    rw [hsq]
    have h1Ks : 1 + K * s₀ = ((S₁ / q) ^ 2 + 1) / 2 := by
      have hs0ne := hs₀.ne'; simp only [K]; field_simp [hs0ne]; ring
    rw [h1Ks]
    have hS1ne := hS1_pos.ne'; have hqne := hq.ne'; have hs0ne := hs₀.ne'
    calc q * ((ρ₁ - ρ₂) * (d₀ / s₀ * (((S₁ / q) ^ 2 + 1) / 2 / (S₁ / q) - 1)))
        = q * (S₁ / s₀ * (((S₁ / q) ^ 2 + 1) / 2 / (S₁ / q) - 1)) := by
          rw [hS1]; ring
      _ = (q - S₁) ^ 2 / (2 * s₀) := by field_simp [hS1ne, hqne, hs0ne]; ring
  have hquad : bdParamRate D σ ρ₁ ρ₂ K q = bdQuadCubicApprox S₁ S₂ S₃ q := by
    rw [hrate, bdQuadCubicApprox_apply, hS2, hS3]
    have hS1ne := hS1_pos.ne'; have hs0ne := hs₀.ne'
    field_simp [hS1ne, hs0ne]; ring
  exact ⟨hS1, hS2, hS3, hcur, hrate, hquad⟩

/-- For constant positive `(d₀, s₀)` with `S₁ ≠ 1` and `q ≠ S₁`, the printed quadratic expansion
`bdQuadCubicApproxPrinted` differs strictly from the exact rate `bdParamRate`. -/
theorem bdQuadCubicApproxPrinted_ne_const_rate {d₀ s₀ ρ₁ ρ₂ q : ℝ} (hd₀ : 0 < d₀) (hs₀ : 0 < s₀)
    (hρ : ρ₂ < ρ₁) (hq : 0 < q) (hS1_ne : d₀ * (ρ₁ - ρ₂) ≠ 1)
    (hq_ne : q ≠ d₀ * (ρ₁ - ρ₂)) :
    bdQuadCubicApproxPrinted (bdMoment (fun _ ↦ d₀) (fun _ ↦ s₀) ρ₁ ρ₂ 1)
        (bdMoment (fun _ ↦ d₀) (fun _ ↦ s₀) ρ₁ ρ₂ 2)
        (bdMoment (fun _ ↦ d₀) (fun _ ↦ s₀) ρ₁ ρ₂ 3) q ≠
      bdParamRate (fun _ ↦ d₀) (fun _ ↦ s₀) ρ₁ ρ₂
        (((bdMoment (fun _ ↦ d₀) (fun _ ↦ s₀) ρ₁ ρ₂ 1 / q) ^ 2 - 1) / (2 * s₀)) q := by
  obtain ⟨hS1, hS2, hS3, _, _, hquad⟩ := bdParam_const_transport hd₀ hs₀ hρ hq
  rw [hquad, bdQuadCubicApproxPrinted_apply, bdQuadCubicApprox_apply, hS2, hS3, hS1]
  have hS1pos : 0 < d₀ * (ρ₁ - ρ₂) := mul_pos hd₀ (sub_pos.mpr hρ)
  have hne : (q - d₀ * (ρ₁ - ρ₂)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq_ne)
  intro heq
  have hdiff : ((q - d₀ * (ρ₁ - ρ₂)) ^ 2) * (1 - d₀ * (ρ₁ - ρ₂)) /
      (2 * (s₀ * (d₀ * (ρ₁ - ρ₂)))) = 0 := by
    have h1 : (q - d₀ * (ρ₁ - ρ₂)) ^ 2 / (2 * (s₀ * (d₀ * (ρ₁ - ρ₂)))) -
        d₀ * (ρ₁ - ρ₂) * (q - d₀ * (ρ₁ - ρ₂)) ^ 2 / (2 * (s₀ * (d₀ * (ρ₁ - ρ₂)))) = 0 := by
      have hcubic : (s₀ * (d₀ * (ρ₁ - ρ₂))) ^ 2 -
          d₀ * (ρ₁ - ρ₂) * (s₀ ^ 2 * (d₀ * (ρ₁ - ρ₂))) = 0 := by ring
      simpa [hcubic] using sub_eq_zero.mpr heq
    rw [← sub_div] at h1; convert h1 using 1; ring
  have hden : 2 * (s₀ * (d₀ * (ρ₁ - ρ₂))) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero hs₀.ne' hS1pos.ne')
  have hmul := (div_eq_zero_iff.mp hdiff).resolve_right hden
  exact (sub_ne_zero.mpr hS1_ne.symm) ((mul_eq_zero.mp hmul).resolve_left hne)

/-- Concrete numerical counterexample to `\label{IIq-dev}` (`main.tex` line 1800):
for `D = 1`, `σ = 1`, `ρ₁ = 3`, `ρ₂ = 1`, we have `S₁ = S₂ = S₃ = 2`; at `q = 3` (with
`K = ((2 / 3)^2 - 1) / 2 = -5 / 18`), the exact rate is `1 / 2 = bdQuadCubicApprox 2 2 2 3`, whereas
`bdQuadCubicApproxPrinted 2 2 2 3 = 1 / 4`. -/
theorem bdQuadCubicApproxPrinted_counterexample :
    let D : ℝ → ℝ := fun _ ↦ 1
    let σ : ℝ → ℝ := fun _ ↦ 1
    let S₁ := bdMoment D σ 3 1 1
    let S₂ := bdMoment D σ 3 1 2
    let S₃ := bdMoment D σ 3 1 3
    let K := ((S₁ / 3) ^ 2 - 1) / 2
    S₁ = 2 ∧ S₂ = 2 ∧ S₃ = 2 ∧
      bdParamCurrent D σ 3 1 K = 3 ∧
      bdParamRate D σ 3 1 K 3 = (1 / 2 : ℝ) ∧
      bdQuadCubicApprox S₁ S₂ S₃ 3 = (1 / 2 : ℝ) ∧
      bdQuadCubicApproxPrinted S₁ S₂ S₃ 3 = (1 / 4 : ℝ) := by
  have h := bdParam_const_transport (d₀ := 1) (s₀ := 1) (ρ₁ := 3) (ρ₂ := 1) (q := 3)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num)
  dsimp only at h
  obtain ⟨hS1, hS2, hS3, hcur, hrate, _⟩ := h
  have hS1v : bdMoment (fun _ ↦ 1) (fun _ ↦ 1) 3 1 1 = 2 := by rw [hS1]; norm_num
  have hS2v : bdMoment (fun _ ↦ 1) (fun _ ↦ 1) 3 1 2 = 2 := by rw [hS2, hS1]; norm_num
  have hS3v : bdMoment (fun _ ↦ 1) (fun _ ↦ 1) 3 1 3 = 2 := by rw [hS3, hS1]; norm_num
  refine ⟨hS1v, hS2v, hS3v, ?_, ?_, ?_, ?_⟩
  · simpa using hcur
  · simpa [hS1v] using hrate.trans (by norm_num)
  · rw [hS1v, hS2v, hS3v, bdQuadCubicApprox_apply]; norm_num
  · rw [hS1v, hS2v, hS3v, bdQuadCubicApproxPrinted_apply]; norm_num

/-- Exact Taylor coefficients at `K = 0` of the parametric integrands (up to 3rd order for the
rate integrand) and fourth-order jet inversion between `q(K)` and `I(K)` for general
`(S₁, S₂, S₃)`: `I_jet(K) - bdQuadCubicApprox S₁ S₂ S₃ (q_jet(K))` is divisible by `K ^ 4`. -/
theorem bdParam_jet_inversion_mod_fourth (S₁ S₂ S₃ s q₀ q₁ K : ℝ) (hS2 : S₂ ≠ 0) :
    let fCur := fun k : ℝ ↦ (1 + 2 * k * s) ^ (-(1 / 2 : ℝ))
    let qJet := fun k : ℝ ↦ S₁ - S₂ * k + (3 / 2 : ℝ) * S₃ * k ^ 2
    let iJet := fun k : ℝ ↦ (1 / 2 : ℝ) * S₁ * S₂ * k ^ 2 - (S₁ * S₃ + (1 / 2 : ℝ) * S₂ ^ 2) * k ^ 3
    fCur 0 = 1 ∧ deriv fCur 0 = -s ∧ deriv (deriv fCur) 0 = 3 * s ^ 2 ∧
      deriv (fun k ↦ (q₀ + q₁ * k) * ((1 + k * s) * fCur k - 1)) 0 = 0 ∧
      deriv (deriv (fun k ↦ (q₀ + q₁ * k) * ((1 + k * s) * fCur k - 1))) 0 = q₀ * s ^ 2 ∧
      deriv (deriv (deriv (fun k ↦ (q₀ + q₁ * k) * ((1 + k * s) * fCur k - 1)))) 0 =
        3 * q₁ * s ^ 2 - 6 * q₀ * s ^ 3 ∧
      iJet K - bdQuadCubicApprox S₁ S₂ S₃ (qJet K) =
        K ^ 4 * (-(9 / 8 : ℝ) * S₁ * S₃ ^ 2 / S₂ -
          ((S₂ ^ 2 - S₁ * S₃) * ((9 / 2 : ℝ) * S₂ ^ 2 * S₃ -
            (27 / 4 : ℝ) * S₂ * S₃ ^ 2 * K + (27 / 8 : ℝ) * S₃ ^ 3 * K ^ 2)) / (2 * S₂ ^ 3)) := by
  intro fCur qJet iJet
  have hbase : ∀ᶠ k in 𝓝 (0 : ℝ), 0 < 1 + 2 * k * s :=
    (Continuous.continuousAt (by continuity)).eventually (lt_mem_nhds (by norm_num))
  have hrpow : ∀ (p : ℝ), ∀ᶠ k in 𝓝 (0 : ℝ),
      HasDerivAt (fun x ↦ (1 + 2 * x * s) ^ p) (2 * s * p * (1 + 2 * k * s) ^ (p - 1)) k := by
    intro p; filter_upwards [hbase] with k hk
    have h1 : HasDerivAt (fun x ↦ 1 + 2 * x * s) (2 * s) k := by
      simpa using ((hasDerivAt_id k).const_mul 2 |>.mul_const s).const_add 1
    have hc : HasDerivAt (fun x ↦ (1 + 2 * x * s) ^ p)
        (p * (1 + 2 * k * s) ^ (p - 1) * (2 * s)) k :=
      ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hk.ne')).comp k h1).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact hc.congr_deriv (by ring)
  have hfCur_ev : ∀ᶠ k in 𝓝 (0 : ℝ),
      HasDerivAt fCur (-s * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ))) k := by
    filter_upwards [hrpow (-(1 / 2 : ℝ))] with k hk
    refine hk.congr_deriv ?_
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
  have hfCur0 : fCur 0 = 1 := by simp [fCur]
  have hdfCur0 : deriv fCur 0 = -s := by simpa using hfCur_ev.self_of_nhds.deriv
  have hdfCur_ev : (deriv fCur) =ᶠ[𝓝 (0 : ℝ)] fun k ↦ -s * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ)) :=
    hfCur_ev.mono fun k hk ↦ hk.deriv
  have hd2fCur0 : deriv (deriv fCur) 0 = 3 * s ^ 2 := by
    rw [hdfCur_ev.deriv_eq]
    have h : HasDerivAt (fun k ↦ -s * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ))) (3 * s ^ 2) 0 :=
      ((hrpow (-(3 / 2 : ℝ))).self_of_nhds.const_mul (-s)).congr_deriv
        (by simp only [mul_zero, zero_mul, add_zero, Real.one_rpow]; ring)
    exact h.deriv
  let G : ℝ → ℝ := fun k ↦ (q₀ + q₁ * k) * ((1 + k * s) * fCur k - 1)
  have hG_ev : ∀ᶠ k in 𝓝 (0 : ℝ), HasDerivAt G
      (q₁ * ((1 + k * s) * fCur k - 1) +
        (q₀ + q₁ * k) * (s * fCur k - s * (1 + k * s) * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ)))) k := by
    filter_upwards [hfCur_ev] with k hk
    have hq : HasDerivAt (fun x ↦ q₀ + q₁ * x) q₁ k := by
      simpa using ((hasDerivAt_id k).const_mul q₁).const_add q₀
    have hlin : HasDerivAt (fun x ↦ 1 + x * s) s k := by
      simpa using ((hasDerivAt_id k).mul_const s).const_add 1
    exact ((hq.mul ((hlin.mul hk).sub_const 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hdG0 : deriv G 0 = 0 := by rw [hG_ev.self_of_nhds.deriv]; simp [fCur]
  have hdG_ev : (deriv G) =ᶠ[𝓝 (0 : ℝ)] fun k ↦
      q₁ * ((1 + k * s) * fCur k - 1) +
        (q₀ + q₁ * k) * (s * fCur k - s * (1 + k * s) * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ))) :=
    hG_ev.mono fun k hk ↦ hk.deriv
  have hd2G_ev : ∀ᶠ k in 𝓝 (0 : ℝ), HasDerivAt (deriv G)
      (2 * q₁ * (s * fCur k - s * (1 + k * s) * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ))) +
        (q₀ + q₁ * k) * (-2 * s ^ 2 * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ)) +
          3 * s ^ 2 * (1 + k * s) * (1 + 2 * k * s) ^ (-(5 / 2 : ℝ)))) k := by
    filter_upwards [hdG_ev.eventually_nhds, hfCur_ev, hrpow (-(3 / 2 : ℝ))] with k hevk hfk hp3
    have hq : HasDerivAt (fun x ↦ q₀ + q₁ * x) q₁ k := by
      simpa using ((hasDerivAt_id k).const_mul q₁).const_add q₀
    have hlin : HasDerivAt (fun x ↦ 1 + x * s) s k := by
      simpa using ((hasDerivAt_id k).mul_const s).const_add 1
    have hA : HasDerivAt (fun x ↦ q₁ * ((1 + x * s) * fCur x - 1))
        (q₁ * (s * fCur k - s * (1 + k * s) * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ)))) k :=
      (((hlin.mul hfk).sub_const 1).const_mul q₁).congr_deriv (by ring)
    have hB : HasDerivAt
        (fun x ↦ s * fCur x - s * (1 + x * s) * (1 + 2 * x * s) ^ (-(3 / 2 : ℝ)))
        (-2 * s ^ 2 * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ)) +
          3 * s ^ 2 * (1 + k * s) * (1 + 2 * k * s) ^ (-(5 / 2 : ℝ))) k := by
      refine ((hfk.const_mul s).sub ((hlin.const_mul s).mul hp3)).congr_deriv ?_
      rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
    have hev' : deriv G =ᶠ[𝓝 k] fun x ↦
        q₁ * ((1 + x * s) * fCur x - 1) +
          (q₀ + q₁ * x) * (s * fCur x - s * (1 + x * s) * (1 + 2 * x * s) ^ (-(3 / 2 : ℝ))) :=
      hevk
    exact ((hA.add (hq.mul hB)).congr_of_eventuallyEq hev').congr_deriv (by ring)
  have hd2G0 : deriv (deriv G) 0 = q₀ * s ^ 2 := by
    rw [hd2G_ev.self_of_nhds.deriv]
    simp only [fCur, mul_zero, zero_mul, add_zero, Real.one_rpow]
    ring
  have hd3G0 : deriv (deriv (deriv G)) 0 = 3 * q₁ * s ^ 2 - 6 * q₀ * s ^ 3 := by
    have hd2_ev : (deriv (deriv G)) =ᶠ[𝓝 (0 : ℝ)] fun k ↦
        2 * q₁ * (s * fCur k - s * (1 + k * s) * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ))) +
          (q₀ + q₁ * k) * (-2 * s ^ 2 * (1 + 2 * k * s) ^ (-(3 / 2 : ℝ)) +
            3 * s ^ 2 * (1 + k * s) * (1 + 2 * k * s) ^ (-(5 / 2 : ℝ))) :=
      hd2G_ev.mono fun k hk ↦ hk.deriv
    rw [hd2_ev.deriv_eq]
    have hfk := hfCur_ev.self_of_nhds
    have hp3 := (hrpow (-(3 / 2 : ℝ))).self_of_nhds
    have hp5 := (hrpow (-(5 / 2 : ℝ))).self_of_nhds
    have hq : HasDerivAt (fun x ↦ q₀ + q₁ * x) q₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul q₁).const_add q₀
    have hlin : HasDerivAt (fun x ↦ 1 + x * s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add 1
    have hA : HasDerivAt
        (fun x ↦ 2 * q₁ * (s * fCur x - s * (1 + x * s) * (1 + 2 * x * s) ^ (-(3 / 2 : ℝ))))
        (2 * q₁ * s ^ 2) 0 :=
      (((hfk.const_mul s).sub ((hlin.const_mul s).mul hp3)).const_mul (2 * q₁)).congr_deriv
        (by simp only [mul_zero, zero_mul, add_zero, Real.one_rpow]; ring)
    have hB : HasDerivAt
        (fun x ↦ -2 * s ^ 2 * (1 + 2 * x * s) ^ (-(3 / 2 : ℝ)) +
          3 * s ^ 2 * (1 + x * s) * (1 + 2 * x * s) ^ (-(5 / 2 : ℝ)))
        (-6 * s ^ 3) 0 :=
      ((hp3.const_mul (-2 * s ^ 2)).add ((hlin.const_mul (3 * s ^ 2)).mul hp5)).congr_deriv
        (by simp only [mul_zero, zero_mul, add_zero, Real.one_rpow]; ring)
    have htot : HasDerivAt
        (fun x ↦ 2 * q₁ * (s * fCur x - s * (1 + x * s) * (1 + 2 * x * s) ^ (-(3 / 2 : ℝ))) +
          (q₀ + q₁ * x) * (-2 * s ^ 2 * (1 + 2 * x * s) ^ (-(3 / 2 : ℝ)) +
            3 * s ^ 2 * (1 + x * s) * (1 + 2 * x * s) ^ (-(5 / 2 : ℝ))))
        (3 * q₁ * s ^ 2 - 6 * q₀ * s ^ 3) 0 :=
      (hA.add (hq.mul hB)).congr_deriv
        (by simp only [mul_zero, zero_mul, add_zero, Real.one_rpow]; ring)
    exact htot.deriv
  have hjet : iJet K - bdQuadCubicApprox S₁ S₂ S₃ (qJet K) =
      K ^ 4 * (-(9 / 8 : ℝ) * S₁ * S₃ ^ 2 / S₂ -
        ((S₂ ^ 2 - S₁ * S₃) * ((9 / 2 : ℝ) * S₂ ^ 2 * S₃ -
          (27 / 4 : ℝ) * S₂ * S₃ ^ 2 * K + (27 / 8 : ℝ) * S₃ ^ 3 * K ^ 2)) / (2 * S₂ ^ 3)) := by
    simp only [iJet, qJet, bdQuadCubicApprox_apply]
    field_simp [hS2]
    ring
  exact ⟨hfCur0, hdfCur0, hd2fCur0, hdG0, hd2G0, hd3G0, hjet⟩

/-- Legendre-jet duality between `bdQuadCubicApprox` and `bdCumulantApprox` (`main.tex` line 1806):
at the cubic saddle `q(λ) = S₁ + (S₂ / S₁) λ + (3 (S₁ S₃ - S₂²) / (2 S₁³)) λ²`,
(1) `λ q(λ) - bdQuadCubicApprox S₁ S₂ S₃ (q(λ)) - bdCumulantApprox S₁ S₂ S₃ λ` is a polynomial
divisible by `λ ^ 4`, (2) the Legendre stationarity residual
`deriv (fun q ↦ λ * q - bdQuadCubicApprox S₁ S₂ S₃ q) (q(λ))` is a polynomial divisible by `λ ^ 3`,
and (3) the second derivative of `-bdQuadCubicApprox S₁ S₂ S₃` at `S₁` equals `-S₁ / S₂`. -/
theorem bdLegendre_jet_duality_mod_fourth {S₁ S₂ S₃ : ℝ} (hS1 : S₁ ≠ 0) (hS2 : S₂ ≠ 0) :
    (∃ c₀ c₁ c₂ : ℝ, ∀ lam : ℝ,
      let qLam := S₁ + (S₂ / S₁) * lam + (3 * (S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * lam ^ 2
      lam * qLam - bdQuadCubicApprox S₁ S₂ S₃ qLam - bdCumulantApprox S₁ S₂ S₃ lam =
        lam ^ 4 * (c₀ + c₁ * lam + c₂ * lam ^ 2)) ∧
    (∃ d₀ d₁ : ℝ, ∀ lam : ℝ,
      let qLam := S₁ + (S₂ / S₁) * lam + (3 * (S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * lam ^ 2
      deriv (fun q ↦ lam * q - bdQuadCubicApprox S₁ S₂ S₃ q) qLam =
        lam ^ 3 * (d₀ + d₁ * lam)) ∧
    deriv (deriv (fun q ↦ -(bdQuadCubicApprox S₁ S₂ S₃ q))) S₁ = -(S₁ / S₂) := by
  have hdI : ∀ q : ℝ, HasDerivAt (bdQuadCubicApprox S₁ S₂ S₃)
      ((S₁ / S₂) * (q - S₁) + (3 * (S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)) * (q - S₁) ^ 2) q := by
    intro q
    have hs : HasDerivAt (fun x ↦ x - S₁) 1 q := (hasDerivAt_id q).sub_const S₁
    have h1 := ((hs.pow 2).const_mul S₁).div_const (2 * S₂)
    have h2 := ((hs.pow 3).const_mul (S₂ ^ 2 - S₁ * S₃)).div_const (2 * S₂ ^ 3)
    exact ((h1.add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (bdQuadCubicApprox_apply S₁ S₂ S₃ _).symm)).congr_deriv
      (by field_simp [hS2]; ring)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨-(9 * (S₂ ^ 2 - S₁ * S₃) ^ 2 / (8 * S₁ ^ 5 * S₂) +
        (S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3) *
          (3 * (S₂ / S₁) ^ 2 * (3 * (S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)))),
      -((S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3) *
        (3 * (S₂ / S₁) * (3 * (S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) ^ 2)),
      -((S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3) *
        (3 * (S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) ^ 3), fun lam ↦ ?_⟩
    intro qLam
    simp only [qLam, bdQuadCubicApprox_apply, bdCumulantApprox_apply]
    field_simp [hS1, hS2]
    ring
  · refine ⟨-(9 * (S₁ * S₃ - S₂ ^ 2) * (S₂ ^ 2 - S₁ * S₃) / (2 * S₁ ^ 4 * S₂ ^ 2)),
      -(27 * (S₂ ^ 2 - S₁ * S₃) * (S₁ * S₃ - S₂ ^ 2) ^ 2 / (8 * S₁ ^ 6 * S₂ ^ 3)), fun lam ↦ ?_⟩
    intro qLam
    have hL : HasDerivAt (fun q ↦ lam * q - bdQuadCubicApprox S₁ S₂ S₃ q)
        (lam - ((S₁ / S₂) * (qLam - S₁) +
          (3 * (S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)) * (qLam - S₁) ^ 2)) qLam :=
      (((hasDerivAt_id qLam).const_mul lam).sub (hdI qLam)).congr_deriv (by ring)
    rw [hL.deriv]
    dsimp only [qLam]
    field_simp [hS1, hS2]
    ring
  · have hneg : deriv (fun q ↦ -(bdQuadCubicApprox S₁ S₂ S₃ q)) = fun q ↦
        -((S₁ / S₂) * (q - S₁) + (3 * (S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)) * (q - S₁) ^ 2) :=
      funext fun q ↦ (hdI q).neg.deriv
    rw [hneg]
    have hs : HasDerivAt (fun x ↦ x - S₁) 1 S₁ := (hasDerivAt_id S₁).sub_const S₁
    have h2 : HasDerivAt
        (fun q ↦ -((S₁ / S₂) * (q - S₁) + (3 * (S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)) * (q - S₁) ^ 2))
        (-(S₁ / S₂)) S₁ :=
      (((hs.const_mul (S₁ / S₂)).add
        ((hs.pow 2).const_mul (3 * (S₂ ^ 2 - S₁ * S₃) / (2 * S₂ ^ 3)))).neg).congr_deriv
        (by simp)
    exact h2.deriv

/-- Derivatives of `bdCumulantApprox` at `λ = 0` recover the first three cumulant coefficients
(`\label{cumulants1}`, line 1808). -/
theorem bdCumulantApprox_derivs_zero (S₁ S₂ S₃ : ℝ) :
    deriv (bdCumulantApprox S₁ S₂ S₃) 0 = S₁ ∧
      deriv (deriv (bdCumulantApprox S₁ S₂ S₃)) 0 = S₂ / S₁ ∧
      deriv (deriv (deriv (bdCumulantApprox S₁ S₂ S₃))) 0 = 3 * (S₁ * S₃ - S₂ ^ 2) / S₁ ^ 3 := by
  have hd1 : deriv (bdCumulantApprox S₁ S₂ S₃) = fun lam ↦
      S₁ + 2 * (S₂ / (2 * S₁)) * lam + 3 * ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * lam ^ 2 := by
    ext lam
    have h : HasDerivAt (bdCumulantApprox S₁ S₂ S₃)
        (S₁ + 2 * (S₂ / (2 * S₁)) * lam + 3 * ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * lam ^ 2)
        lam :=
      ((((hasDerivAt_id lam).const_mul S₁).add
        ((hasDerivAt_pow 2 lam).const_mul (S₂ / (2 * S₁)))).add
        ((hasDerivAt_pow 3 lam).const_mul ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3))))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
          dsimp [Pi.add_apply])
        |>.congr_deriv (by ring)
    exact h.deriv
  have hd2 : deriv (deriv (bdCumulantApprox S₁ S₂ S₃)) = fun lam ↦
      2 * (S₂ / (2 * S₁)) + 6 * ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * lam := by
    rw [hd1]; ext lam
    have h : HasDerivAt (fun x ↦ S₁ + 2 * (S₂ / (2 * S₁)) * x +
          3 * ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * x ^ 2)
        (2 * (S₂ / (2 * S₁)) + 6 * ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * lam) lam :=
      (((hasDerivAt_const lam S₁).add
        ((hasDerivAt_id lam).const_mul (2 * (S₂ / (2 * S₁))))).add
        ((hasDerivAt_pow 2 lam).const_mul (3 * ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)))))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by ring)
    exact h.deriv
  have hd3 : deriv (deriv (deriv (bdCumulantApprox S₁ S₂ S₃))) 0 =
      3 * (S₁ * S₃ - S₂ ^ 2) / S₁ ^ 3 := by
    rw [hd2]
    have h : HasDerivAt (fun x ↦ 2 * (S₂ / (2 * S₁)) +
          6 * ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)) * x)
        (3 * (S₁ * S₃ - S₂ ^ 2) / S₁ ^ 3) 0 :=
      ((hasDerivAt_const (0 : ℝ) (2 * (S₂ / (2 * S₁)))).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (6 * ((S₁ * S₃ - S₂ ^ 2) / (2 * S₁ ^ 3)))))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by ring)
    exact h.deriv
  refine ⟨?_, ?_, hd3⟩
  · rw [hd1]; dsimp only; ring
  · rw [hd2]; dsimp only; ring

/-- Small-bias (`ρ₂ → ρ₁`) Fick limit of the Bodineau–Derrida moments (`\label{fick}`, line 1812):
`S_1 / (ρ₁ - ρ₂) → D(ρ₁)` and `S_2 / S_1 → σ(ρ₁)`. -/
theorem tendsto_bdMoment_fick_limits {D σ : ℝ → ℝ} {ρ₁ : ℝ}
    (hD_c : Continuous D) (hσ_c : Continuous σ) (hD_pos : 0 < D ρ₁) :
    Tendsto (fun ρ₂ ↦ bdMoment D σ ρ₁ ρ₂ 1 / (ρ₁ - ρ₂)) (𝓝[≠] ρ₁) (𝓝 (D ρ₁)) ∧
      Tendsto (fun ρ₂ ↦ bdMoment D σ ρ₁ ρ₂ 2 / bdMoment D σ ρ₁ ρ₂ 1) (𝓝[≠] ρ₁) (𝓝 (σ ρ₁)) := by
  have hF1 : HasDerivAt (fun x ↦ ∫ r in ρ₁..x, D r) (D ρ₁) ρ₁ :=
    (hD_c.integral_hasStrictDerivAt ρ₁ ρ₁).hasDerivAt
  have hF2 : HasDerivAt (fun x ↦ ∫ r in ρ₁..x, σ r * D r) (σ ρ₁ * D ρ₁) ρ₁ :=
    ((hσ_c.mul hD_c).integral_hasStrictDerivAt ρ₁ ρ₁).hasDerivAt
  have hlim1 : Tendsto (fun ρ₂ ↦ bdMoment D σ ρ₁ ρ₂ 1 / (ρ₁ - ρ₂)) (𝓝[≠] ρ₁) (𝓝 (D ρ₁)) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hF1
    have heq : EqOn (fun ρ₂ ↦ bdMoment D σ ρ₁ ρ₂ 1 / (ρ₁ - ρ₂))
        (slope (fun x ↦ ∫ r in ρ₁..x, D r) ρ₁) {ρ₁}ᶜ := by
      intro ρ₂ hne; dsimp only; rw [slope_def_field, bdMoment_apply]
      norm_num [intervalIntegral.integral_same]
      rw [intervalIntegral.integral_symm ρ₁ ρ₂]
      have h1 : ρ₁ - ρ₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have h2 : ρ₂ - ρ₁ ≠ 0 := sub_ne_zero.mpr hne
      field_simp [h1, h2]; ring
    exact hslope.congr' (eventually_nhdsWithin_of_forall fun _ h ↦ (heq h).symm)
  have hlim2_div : Tendsto (fun ρ₂ ↦ bdMoment D σ ρ₁ ρ₂ 2 / (ρ₁ - ρ₂))
      (𝓝[≠] ρ₁) (𝓝 (σ ρ₁ * D ρ₁)) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hF2
    have heq : EqOn (fun ρ₂ ↦ bdMoment D σ ρ₁ ρ₂ 2 / (ρ₁ - ρ₂))
        (slope (fun x ↦ ∫ r in ρ₁..x, σ r * D r) ρ₁) {ρ₁}ᶜ := by
      intro ρ₂ hne; dsimp only; rw [slope_def_field, bdMoment_apply]
      norm_num [intervalIntegral.integral_same]
      rw [intervalIntegral.integral_symm ρ₁ ρ₂]
      have h1 : ρ₁ - ρ₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have h2 : ρ₂ - ρ₁ ≠ 0 := sub_ne_zero.mpr hne
      field_simp [h1, h2]; ring
    exact hslope.congr' (eventually_nhdsWithin_of_forall fun _ h ↦ (heq h).symm)
  have hratio := hlim2_div.div hlim1 hD_pos.ne'
  rw [mul_div_cancel_right₀ _ hD_pos.ne'] at hratio
  have heq_ratio : (fun ρ₂ ↦ (bdMoment D σ ρ₁ ρ₂ 2 / (ρ₁ - ρ₂)) /
      (bdMoment D σ ρ₁ ρ₂ 1 / (ρ₁ - ρ₂))) =ᶠ[𝓝[≠] ρ₁]
      fun ρ₂ ↦ bdMoment D σ ρ₁ ρ₂ 2 / bdMoment D σ ρ₁ ρ₂ 1 := by
    filter_upwards [self_mem_nhdsWithin] with ρ₂ hne
    have hsub : ρ₁ - ρ₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    field_simp [hsub]
  exact ⟨hlim1, hratio.congr' heq_ratio⟩

/-- Parametric Bodineau–Derrida current for a non-monotonic profile attaining extremum `ρ₀`,
with `K = -1 / (2 σ(ρ₀))`. -/
def bdNonMonotonicCurrent (D σ : ℝ → ℝ) (ρ₁ ρ₂ ρ₀ : ℝ) : ℝ :=
  let K := -(1 / (2 * σ ρ₀))
  (∫ r in ρ₁..ρ₀, D r / Real.sqrt (1 + 2 * K * σ r)) +
    ∫ r in ρ₂..ρ₀, D r / Real.sqrt (1 + 2 * K * σ r)

theorem bdNonMonotonicCurrent_def :
    bdNonMonotonicCurrent = fun (D σ : ℝ → ℝ) (ρ₁ ρ₂ ρ₀ : ℝ) ↦
      let K := -(1 / (2 * σ ρ₀))
      (∫ r in ρ₁..ρ₀, D r / Real.sqrt (1 + 2 * K * σ r)) +
        ∫ r in ρ₂..ρ₀, D r / Real.sqrt (1 + 2 * K * σ r) := rfl

@[simp, grind =]
theorem bdNonMonotonicCurrent_apply (D σ : ℝ → ℝ) (ρ₁ ρ₂ ρ₀ : ℝ) :
    bdNonMonotonicCurrent D σ ρ₁ ρ₂ ρ₀ =
      let K := -(1 / (2 * σ ρ₀))
      (∫ r in ρ₁..ρ₀, D r / Real.sqrt (1 + 2 * K * σ r)) +
        ∫ r in ρ₂..ρ₀, D r / Real.sqrt (1 + 2 * K * σ r) := rfl

/-- Parametric Bodineau–Derrida rate function for a non-monotonic profile, with
`K = -1 / (2 σ(ρ₀))`. -/
def bdNonMonotonicRate (D σ : ℝ → ℝ) (ρ₁ ρ₂ ρ₀ q : ℝ) : ℝ :=
  let K := -(1 / (2 * σ ρ₀))
  q * ((∫ r in ρ₁..ρ₀, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r))) +
    (∫ r in ρ₂..ρ₀, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r))) -
    ∫ r in ρ₂..ρ₁, D r / σ r)

theorem bdNonMonotonicRate_def :
    bdNonMonotonicRate = fun (D σ : ℝ → ℝ) (ρ₁ ρ₂ ρ₀ q : ℝ) ↦
      let K := -(1 / (2 * σ ρ₀))
      q * ((∫ r in ρ₁..ρ₀, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r))) +
        (∫ r in ρ₂..ρ₀, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r))) -
        ∫ r in ρ₂..ρ₁, D r / σ r) := rfl

@[simp, grind =]
theorem bdNonMonotonicRate_apply (D σ : ℝ → ℝ) (ρ₁ ρ₂ ρ₀ q : ℝ) :
    bdNonMonotonicRate D σ ρ₁ ρ₂ ρ₀ q =
      let K := -(1 / (2 * σ ρ₀))
      q * ((∫ r in ρ₁..ρ₀, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r))) +
        (∫ r in ρ₂..ρ₀, (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r))) -
        ∫ r in ρ₂..ρ₁, D r / σ r) := rfl

private lemma intervalIntegral_comp_mul_deriv_pos {ρ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hρ_c : ContinuousOn ρ (Icc a b)) (hρ_diff : ∀ x ∈ Ioo a b, HasDerivAt ρ (deriv ρ x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < deriv ρ x) (g : ℝ → ℝ) :
    ∫ x in a..b, g (ρ x) * deriv ρ x = ∫ r in ρ a..ρ b, g r := by
  have hsm : StrictMonoOn ρ (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b) hρ_c
    fun x hx ↦ hpos x (by simpa [interior_Icc] using hx)
  have hρab : ρ a < ρ b := hsm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have him : ρ '' Ioo a b = Ioo (ρ a) (ρ b) := by
    refine Subset.antisymm ?_ (intermediate_value_Ioo hab.le hρ_c)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hsm ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self hx) hx.1,
      hsm (Ioo_subset_Icc_self hx) ⟨hab.le, le_rfl⟩ hx.2⟩
  have hinj : InjOn ρ (Ioo a b) := (hsm.mono Ioo_subset_Icc_self).injOn
  have heq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx ↦ (hρ_diff x hx).hasDerivWithinAt) hinj g
  rw [him] at heq
  have hcongr : ∫ x in Ioo a b, |deriv ρ x| • g (ρ x) = ∫ x in Ioo a b, g (ρ x) * deriv ρ x :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [smul_eq_mul, abs_of_pos (hpos x hx), mul_comm]
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hρab.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    heq, hcongr]

private lemma intervalIntegral_comp_mul_deriv_neg {ρ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hρ_c : ContinuousOn ρ (Icc a b)) (hρ_diff : ∀ x ∈ Ioo a b, HasDerivAt ρ (deriv ρ x) x)
    (hneg : ∀ x ∈ Ioo a b, deriv ρ x < 0) (g : ℝ → ℝ) :
    ∫ x in a..b, g (ρ x) * deriv ρ x = ∫ r in ρ a..ρ b, g r := by
  have hsa : StrictAntiOn ρ (Icc a b) := strictAntiOn_of_deriv_neg (convex_Icc a b) hρ_c
    fun x hx ↦ hneg x (by simpa [interior_Icc] using hx)
  have hρba : ρ b < ρ a := hsa ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have him : ρ '' Ioo a b = Ioo (ρ b) (ρ a) := by
    refine Subset.antisymm ?_ (intermediate_value_Ioo' hab.le hρ_c)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hsa (Ioo_subset_Icc_self hx) ⟨hab.le, le_rfl⟩ hx.2,
      hsa ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self hx) hx.1⟩
  have hinj : InjOn ρ (Ioo a b) := (hsa.mono Ioo_subset_Icc_self).injOn
  have heq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx ↦ (hρ_diff x hx).hasDerivWithinAt) hinj g
  rw [him] at heq
  have hcongr : ∫ x in Ioo a b, |deriv ρ x| • g (ρ x) = ∫ x in Ioo a b, -(g (ρ x) * deriv ρ x) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [smul_eq_mul, abs_of_neg (hneg x hx)]; ring
  rw [intervalIntegral.integral_symm (ρ b) (ρ a), intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hρba.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, heq, hcongr, MeasureTheory.integral_neg, neg_neg]

private lemma intervalIntegral_comp_mul_deriv_of_ne_zero {ρ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hρ_c : ContinuousOn ρ (Icc a b)) (hρ_diff : ∀ x ∈ Ioo a b, HasDerivAt ρ (deriv ρ x) x)
    (hρ'_c : ContinuousOn (deriv ρ) (Ioo a b)) (hne : ∀ x ∈ Ioo a b, deriv ρ x ≠ 0)
    (g : ℝ → ℝ) :
    ∫ x in a..b, g (ρ x) * deriv ρ x = ∫ r in ρ a..ρ b, g r := by
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  rcases lt_or_gt_of_ne (hne m hm) with hneg | hpos
  · refine intervalIntegral_comp_mul_deriv_neg hab hρ_c hρ_diff (fun x hx ↦ ?_) g
    by_contra hx0; push Not at hx0
    obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value hm hx hρ'_c ⟨hneg.le, hx0⟩
    exact hne z hz hz0
  · refine intervalIntegral_comp_mul_deriv_pos hab hρ_c hρ_diff (fun x hx ↦ ?_) g
    by_contra hx0; push Not at hx0
    obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value hx hm hρ'_c ⟨hx0, hpos.le⟩
    exact hne z hz hz0

/-- Piecewise-monotone current and rate identity:
for a profile with `D(ρ(x)) ρ'(x) = +q √(1 + 2 K σ(ρ(x)))` on `[0, x₀]` (`ρ(0) = ρ₁`,
`ρ(x₀) = ρ₀`) and `D(ρ(x)) ρ'(x) = -q √(1 + 2 K σ(ρ(x)))` on `[x₀, 1]` (`ρ(1) = ρ₂`), where
`K = -1 / (2 σ(ρ₀))` and `1 + 2 K σ(ρ(x)) > 0` away from the turning point `x₀`, `q` and
`staticCurrentAction` match `bdNonMonotonicCurrent` and `bdNonMonotonicRate`. -/
theorem bdNonMonotonic_current_and_rate_of_profile {D σ ρ : ℝ → ℝ} {x₀ ρ₁ ρ₂ ρ₀ q : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hD_c : Continuous D) (hσ_c : Continuous σ)
    (hρ_c : ContinuousOn ρ (Icc 0 1))
    (hρ_diff1 : ∀ x ∈ Icc 0 x₀, HasDerivAt ρ (deriv ρ x) x)
    (hρ'_c1 : ContinuousOn (deriv ρ) (Icc 0 x₀))
    (hρ_diff2 : ∀ x ∈ Icc x₀ 1, HasDerivAt ρ (deriv ρ x) x)
    (hρ'_c2 : ContinuousOn (deriv ρ) (Icc x₀ 1))
    (hbc0 : ρ 0 = ρ₁) (hbc_mid : ρ x₀ = ρ₀) (hbc1 : ρ 1 = ρ₂)
    (hD_ne : ∀ x ∈ Icc (0 : ℝ) 1, D (ρ x) ≠ 0)
    (hσ_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < σ (ρ x))
    (hrad_pos : ∀ x ∈ Icc (0 : ℝ) 1, x ≠ x₀ → 0 < 1 + 2 * (-(1 / (2 * σ ρ₀))) * σ (ρ x))
    (hode1 : ∀ x ∈ Icc 0 x₀,
      D (ρ x) * deriv ρ x = q * Real.sqrt (1 + 2 * (-(1 / (2 * σ ρ₀))) * σ (ρ x)))
    (hode2 : ∀ x ∈ Icc x₀ 1,
      D (ρ x) * deriv ρ x = -q * Real.sqrt (1 + 2 * (-(1 / (2 * σ ρ₀))) * σ (ρ x))) :
    q = bdNonMonotonicCurrent D σ ρ₁ ρ₂ ρ₀ ∧
      staticCurrentAction D σ q ρ = bdNonMonotonicRate D σ ρ₁ ρ₂ ρ₀ q := by
  let K : ℝ := -(1 / (2 * σ ρ₀))
  have h0x : 0 ≤ x₀ := hx₀.1.le
  have hx1 : x₀ ≤ 1 := hx₀.2.le
  have hlag1 :
      ContinuousOn (fun x ↦ staticCurrentLagrangian D σ q (ρ x) (deriv ρ x)) (Icc 0 x₀) := by
    refine ((continuousOn_const.add (hρ'_c1.mul (hD_c.comp_continuousOn
      (hρ_c.mono (Icc_subset_Icc_right hx1))))).pow 2).div
      (continuousOn_const.mul (hσ_c.comp_continuousOn (hρ_c.mono (Icc_subset_Icc_right hx1))))
      fun x hx ↦ mul_ne_zero two_ne_zero (hσ_pos x ⟨hx.1, hx.2.trans hx1⟩).ne'
  have hlag2 :
      ContinuousOn (fun x ↦ staticCurrentLagrangian D σ q (ρ x) (deriv ρ x)) (Icc x₀ 1) := by
    refine ((continuousOn_const.add (hρ'_c2.mul (hD_c.comp_continuousOn
      (hρ_c.mono (Icc_subset_Icc_left h0x))))).pow 2).div
      (continuousOn_const.mul (hσ_c.comp_continuousOn (hρ_c.mono (Icc_subset_Icc_left h0x))))
      fun x hx ↦ mul_ne_zero two_ne_zero (hσ_pos x ⟨h0x.trans hx.1, hx.2⟩).ne'
  have hact_split : staticCurrentAction D σ q ρ =
      (∫ x in (0 : ℝ)..x₀, staticCurrentLagrangian D σ q (ρ x) (deriv ρ x)) +
        ∫ x in x₀..1, staticCurrentLagrangian D σ q (ρ x) (deriv ρ x) := by
    rw [staticCurrentAction_def, intervalIntegral.integral_add_adjacent_intervals
      (int_icc h0x hlag1) (int_icc hx1 hlag2)]
  rcases eq_or_ne q 0 with rfl | hq_ne
  · have hd0_1 : ∀ x ∈ Icc 0 x₀, deriv ρ x = 0 := fun x hx ↦ by
      have h := hode1 x hx; rw [zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (hD_ne x ⟨hx.1, hx.2.trans hx1⟩)
    have hd0_2 : ∀ x ∈ Icc x₀ 1, deriv ρ x = 0 := fun x hx ↦ by
      have h := hode2 x hx; rw [neg_zero, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (hD_ne x ⟨h0x.trans hx.1, hx.2⟩)
    have hρ10 : ρ₀ = ρ₁ := by
      rw [← hbc_mid, ← hbc0]
      exact eq_const_of_deriv_eq_zero_on_Icc (hρ_c.mono (Icc_subset_Icc_right hx1))
        (fun x hx ↦ (hρ_diff1 x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ hd0_1 x (Ioo_subset_Icc_self hx)) ⟨h0x, le_rfl⟩
    have hρ20 : ρ₂ = ρ₀ := by
      rw [← hbc1, ← hbc_mid]
      exact eq_const_of_deriv_eq_zero_on_Icc (hρ_c.mono (Icc_subset_Icc_left h0x))
        (fun x hx ↦ (hρ_diff2 x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ hd0_2 x (Ioo_subset_Icc_self hx)) ⟨hx1, le_rfl⟩
    have hcur : (0 : ℝ) = bdNonMonotonicCurrent D σ ρ₁ ρ₂ ρ₀ := by
      simp [bdNonMonotonicCurrent_apply, hρ10, hρ20]
    have hact1 : ∫ x in (0 : ℝ)..x₀, staticCurrentLagrangian D σ 0 (ρ x) (deriv ρ x) = 0 :=
      intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le h0x] at hx
        simp [staticCurrentLagrangian_apply, hd0_1 x ⟨hx.1.le, hx.2⟩])
    have hact2 : ∫ x in x₀..1, staticCurrentLagrangian D σ 0 (ρ x) (deriv ρ x) = 0 :=
      intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le hx1] at hx
        simp [staticCurrentLagrangian_apply, hd0_2 x ⟨hx.1.le, hx.2⟩])
    exact ⟨hcur, by rw [hact_split, hact1, hact2, add_zero, bdNonMonotonicRate_apply, zero_mul]⟩
  · have hne1 : ∀ x ∈ Ioo 0 x₀, deriv ρ x ≠ 0 := fun x hx h0 ↦ by
      have h := hode1 x ⟨hx.1.le, hx.2.le⟩
      rw [h0, mul_zero] at h
      exact mul_ne_zero hq_ne
        (Real.sqrt_pos.mpr (hrad_pos x ⟨hx.1.le, hx.2.le.trans hx1⟩ hx.2.ne)).ne' h.symm
    have hne2 : ∀ x ∈ Ioo x₀ 1, deriv ρ x ≠ 0 := fun x hx h0 ↦ by
      have h := hode2 x ⟨hx.1.le, hx.2.le⟩
      rw [h0, mul_zero] at h
      exact mul_ne_zero (neg_ne_zero.mpr hq_ne)
        (Real.sqrt_pos.mpr (hrad_pos x ⟨h0x.trans hx.1.le, hx.2.le⟩ hx.1.ne')).ne' h.symm
    have hsub1 : ∀ g : ℝ → ℝ, ∫ x in (0 : ℝ)..x₀, g (ρ x) * deriv ρ x = ∫ r in ρ₁..ρ₀, g r :=
      fun g ↦ by
        rw [← hbc0, ← hbc_mid]
        exact intervalIntegral_comp_mul_deriv_of_ne_zero hx₀.1
          (hρ_c.mono (Icc_subset_Icc_right hx1))
          (fun x hx ↦ hρ_diff1 x (Ioo_subset_Icc_self hx))
          (hρ'_c1.mono Ioo_subset_Icc_self) hne1 g
    have hsub2 : ∀ g : ℝ → ℝ, ∫ x in x₀..1, g (ρ x) * deriv ρ x = ∫ r in ρ₀..ρ₂, g r :=
      fun g ↦ by
        rw [← hbc_mid, ← hbc1]
        exact intervalIntegral_comp_mul_deriv_of_ne_zero hx₀.2
          (hρ_c.mono (Icc_subset_Icc_left h0x))
          (fun x hx ↦ hρ_diff2 x (Ioo_subset_Icc_self hx))
          (hρ'_c2.mono Ioo_subset_Icc_self) hne2 g
    let gCur : ℝ → ℝ := fun r ↦ D r / Real.sqrt (1 + 2 * K * σ r)
    have hx_ne : ∀ᵐ x ∂volume, x ≠ x₀ := by simp [ae_iff]
    have hcur1 : ∫ r in ρ₁..ρ₀, gCur r = x₀ * q := by
      rw [← hsub1 gCur]
      have hae : ∀ᵐ x ∂volume, x ∈ uIoc 0 x₀ → gCur (ρ x) * deriv ρ x = q := by
        rw [uIoc_of_le h0x]
        refine hx_ne.mono fun x hne hx ↦ ?_
        have hsq : Real.sqrt (1 + 2 * K * σ (ρ x)) ≠ 0 :=
          (Real.sqrt_pos.mpr (hrad_pos x ⟨hx.1.le, hx.2.trans hx1⟩ hne)).ne'
        dsimp [gCur, K]
        calc D (ρ x) / Real.sqrt (1 + 2 * K * σ (ρ x)) * deriv ρ x
            = (D (ρ x) * deriv ρ x) / Real.sqrt (1 + 2 * K * σ (ρ x)) := by ring
          _ = (q * Real.sqrt (1 + 2 * K * σ (ρ x))) / Real.sqrt (1 + 2 * K * σ (ρ x)) := by
              rw [hode1 x ⟨hx.1.le, hx.2⟩]
          _ = q := by field_simp [hsq]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero]
    have hcur2 : ∫ r in ρ₂..ρ₀, gCur r = (1 - x₀) * q := by
      rw [intervalIntegral.integral_symm ρ₀ ρ₂, ← hsub2 gCur]
      have hae : ∀ᵐ x ∂volume, x ∈ uIoc x₀ 1 → gCur (ρ x) * deriv ρ x = -q := by
        rw [uIoc_of_le hx1]
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        have hsq : Real.sqrt (1 + 2 * K * σ (ρ x)) ≠ 0 :=
          (Real.sqrt_pos.mpr (hrad_pos x ⟨h0x.trans hx.1.le, hx.2⟩ hx.1.ne')).ne'
        dsimp [gCur, K]
        calc D (ρ x) / Real.sqrt (1 + 2 * K * σ (ρ x)) * deriv ρ x
            = (D (ρ x) * deriv ρ x) / Real.sqrt (1 + 2 * K * σ (ρ x)) := by ring
          _ = (-q * Real.sqrt (1 + 2 * K * σ (ρ x))) / Real.sqrt (1 + 2 * K * σ (ρ x)) := by
              rw [hode2 x ⟨hx.1.le, hx.2⟩]
          _ = -q := by field_simp [hsq]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
    have hcur : q = bdNonMonotonicCurrent D σ ρ₁ ρ₂ ρ₀ := by
      rw [bdNonMonotonicCurrent_apply]
      change q = (∫ r in ρ₁..ρ₀, gCur r) + ∫ r in ρ₂..ρ₀, gCur r
      rw [hcur1, hcur2]; ring
    let gRate : ℝ → ℝ := fun r ↦ (D r / σ r) * ((1 + K * σ r) / Real.sqrt (1 + 2 * K * σ r))
    let gFick : ℝ → ℝ := fun r ↦ D r / σ r
    have hgFick1_c : ContinuousOn (fun x ↦ gFick (ρ x) * deriv ρ x) (Icc 0 x₀) :=
      (((hD_c.comp_continuousOn (hρ_c.mono (Icc_subset_Icc_right hx1))).div
        (hσ_c.comp_continuousOn (hρ_c.mono (Icc_subset_Icc_right hx1)))
        fun x hx ↦ (hσ_pos x ⟨hx.1, hx.2.trans hx1⟩).ne').mul hρ'_c1)
    have hgFick2_c : ContinuousOn (fun x ↦ gFick (ρ x) * deriv ρ x) (Icc x₀ 1) :=
      (((hD_c.comp_continuousOn (hρ_c.mono (Icc_subset_Icc_left h0x))).div
        (hσ_c.comp_continuousOn (hρ_c.mono (Icc_subset_Icc_left h0x)))
        fun x hx ↦ (hσ_pos x ⟨h0x.trans hx.1, hx.2⟩).ne').mul hρ'_c2)
    have hae_rate1 : ∀ᵐ x ∂volume, x ∈ uIoc 0 x₀ →
        q * (gRate (ρ x) * deriv ρ x) =
          staticCurrentLagrangian D σ q (ρ x) (deriv ρ x) - q * (gFick (ρ x) * deriv ρ x) := by
      rw [uIoc_of_le h0x]
      refine hx_ne.mono fun x hne hx ↦ ?_
      have hσne := (hσ_pos x ⟨hx.1.le, hx.2.trans hx1⟩).ne'
      have hrad := hrad_pos x ⟨hx.1.le, hx.2.trans hx1⟩ hne
      set sq := Real.sqrt (1 + 2 * K * σ (ρ x))
      have hsq_ne : sq ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
      have hsq2 : sq ^ 2 = 1 + 2 * K * σ (ρ x) := Real.sq_sqrt hrad.le
      have hod : D (ρ x) * deriv ρ x = q * sq := hode1 x ⟨hx.1.le, hx.2⟩
      have hod2 : (D (ρ x) * deriv ρ x) ^ 2 = q ^ 2 * (1 + 2 * K * σ (ρ x)) := by
        rw [hod, mul_pow, hsq2]
      have hlhs : q * (gRate (ρ x) * deriv ρ x) = q ^ 2 * (1 + K * σ (ρ x)) / σ (ρ x) := by
        calc q * (gRate (ρ x) * deriv ρ x)
            = (1 + K * σ (ρ x)) * (q * (D (ρ x) * deriv ρ x)) / (σ (ρ x) * sq) := by
                dsimp [gRate]; ring
          _ = (1 + K * σ (ρ x)) * (q * (q * sq)) / (σ (ρ x) * sq) := by rw [hod]
          _ = q ^ 2 * (1 + K * σ (ρ x)) / σ (ρ x) := by field_simp [hσne, hsq_ne]
      have hrhs : staticCurrentLagrangian D σ q (ρ x) (deriv ρ x) -
          q * (gFick (ρ x) * deriv ρ x) = q ^ 2 * (1 + K * σ (ρ x)) / σ (ρ x) := by
        rw [staticCurrentLagrangian_apply]
        dsimp [gFick]
        have hid : (q + deriv ρ x * D (ρ x)) ^ 2 =
            q ^ 2 + 2 * q * (D (ρ x) * deriv ρ x) + (D (ρ x) * deriv ρ x) ^ 2 := by ring
        rw [hid, hod2]
        field_simp [hσne]
        ring
      exact hlhs.trans hrhs.symm
    have hae_rate2 : ∀ᵐ x ∂volume, x ∈ uIoc x₀ 1 →
        (-q) * (gRate (ρ x) * deriv ρ x) =
          staticCurrentLagrangian D σ q (ρ x) (deriv ρ x) - q * (gFick (ρ x) * deriv ρ x) := by
      rw [uIoc_of_le hx1]
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      have hσne := (hσ_pos x ⟨h0x.trans hx.1.le, hx.2⟩).ne'
      have hrad := hrad_pos x ⟨h0x.trans hx.1.le, hx.2⟩ hx.1.ne'
      set sq := Real.sqrt (1 + 2 * K * σ (ρ x))
      have hsq_ne : sq ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
      have hsq2 : sq ^ 2 = 1 + 2 * K * σ (ρ x) := Real.sq_sqrt hrad.le
      have hod : D (ρ x) * deriv ρ x = -q * sq := hode2 x ⟨hx.1.le, hx.2⟩
      have hod2 : (D (ρ x) * deriv ρ x) ^ 2 = q ^ 2 * (1 + 2 * K * σ (ρ x)) := by
        rw [hod, mul_pow, neg_sq, hsq2]
      have hlhs : (-q) * (gRate (ρ x) * deriv ρ x) = q ^ 2 * (1 + K * σ (ρ x)) / σ (ρ x) := by
        calc (-q) * (gRate (ρ x) * deriv ρ x)
            = (1 + K * σ (ρ x)) * ((-q) * (D (ρ x) * deriv ρ x)) / (σ (ρ x) * sq) := by
                dsimp [gRate]; ring
          _ = (1 + K * σ (ρ x)) * ((-q) * (-q * sq)) / (σ (ρ x) * sq) := by rw [hod]
          _ = q ^ 2 * (1 + K * σ (ρ x)) / σ (ρ x) := by field_simp [hσne, hsq_ne]
      have hrhs : staticCurrentLagrangian D σ q (ρ x) (deriv ρ x) -
          q * (gFick (ρ x) * deriv ρ x) = q ^ 2 * (1 + K * σ (ρ x)) / σ (ρ x) := by
        rw [staticCurrentLagrangian_apply]
        dsimp [gFick]
        have hid : (q + deriv ρ x * D (ρ x)) ^ 2 =
            q ^ 2 + 2 * q * (D (ρ x) * deriv ρ x) + (D (ρ x) * deriv ρ x) ^ 2 := by ring
        rw [hid, hod2]
        field_simp [hσne]
        ring
      exact hlhs.trans hrhs.symm
    have hrate1 : q * ∫ r in ρ₁..ρ₀, gRate r =
        (∫ x in (0 : ℝ)..x₀, staticCurrentLagrangian D σ q (ρ x) (deriv ρ x)) -
          q * ∫ r in ρ₁..ρ₀, gFick r := by
      rw [← hsub1 gRate, ← hsub1 gFick, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_congr_ae hae_rate1,
        intervalIntegral.integral_sub (int_icc h0x hlag1) ((int_icc h0x hgFick1_c).const_mul q),
        intervalIntegral.integral_const_mul]
    have hrate2 : q * ∫ r in ρ₂..ρ₀, gRate r =
        (∫ x in x₀..1, staticCurrentLagrangian D σ q (ρ x) (deriv ρ x)) -
          q * ∫ r in ρ₀..ρ₂, gFick r := by
      rw [intervalIntegral.integral_symm ρ₀ ρ₂, ← hsub2 gRate, ← hsub2 gFick]
      calc q * -∫ x in x₀..1, gRate (ρ x) * deriv ρ x
          = ∫ x in x₀..1, (-q) * (gRate (ρ x) * deriv ρ x) := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ = (∫ x in x₀..1, staticCurrentLagrangian D σ q (ρ x) (deriv ρ x)) -
              q * ∫ x in x₀..1, gFick (ρ x) * deriv ρ x := by
            rw [intervalIntegral.integral_congr_ae hae_rate2,
              intervalIntegral.integral_sub (int_icc hx1 hlag2)
                ((int_icc hx1 hgFick2_c).const_mul q),
              intervalIntegral.integral_const_mul]
    have hgFick_img : ContinuousOn gFick (ρ '' Icc 0 1) := by
      refine hD_c.continuousOn.div hσ_c.continuousOn ?_
      rintro _ ⟨x, hx, rfl⟩; exact (hσ_pos x hx).ne'
    have hfick_adj : (∫ r in ρ₁..ρ₀, gFick r) + ∫ r in ρ₀..ρ₂, gFick r =
        -∫ r in ρ₂..ρ₁, gFick r := by
      have hsub_a : uIcc ρ₁ ρ₀ ⊆ ρ '' Icc 0 1 := by
        have hc_a : ContinuousOn ρ (uIcc 0 x₀) := by
          rw [uIcc_of_le h0x]; exact hρ_c.mono (Icc_subset_Icc_right hx1)
        have hiv := intermediate_value_uIcc hc_a
        rw [uIcc_of_le h0x, hbc0, hbc_mid] at hiv
        exact hiv.trans (image_mono (Icc_subset_Icc_right hx1))
      have hsub_b : uIcc ρ₀ ρ₂ ⊆ ρ '' Icc 0 1 := by
        have hc_b : ContinuousOn ρ (uIcc x₀ 1) := by
          rw [uIcc_of_le hx1]; exact hρ_c.mono (Icc_subset_Icc_left h0x)
        have hiv := intermediate_value_uIcc hc_b
        rw [uIcc_of_le hx1, hbc_mid, hbc1] at hiv
        exact hiv.trans (image_mono (Icc_subset_Icc_left h0x))
      have hi_a : IntervalIntegrable gFick volume ρ₁ ρ₀ :=
        (hgFick_img.mono hsub_a).intervalIntegrable
      have hi_b : IntervalIntegrable gFick volume ρ₀ ρ₂ :=
        (hgFick_img.mono hsub_b).intervalIntegrable
      rw [intervalIntegral.integral_add_adjacent_intervals hi_a hi_b,
        intervalIntegral.integral_symm ρ₂ ρ₁]
    have hrate : staticCurrentAction D σ q ρ = bdNonMonotonicRate D σ ρ₁ ρ₂ ρ₀ q := by
      rw [bdNonMonotonicRate_apply]
      change staticCurrentAction D σ q ρ =
        q * ((∫ r in ρ₁..ρ₀, gRate r) + (∫ r in ρ₂..ρ₀, gRate r) - ∫ r in ρ₂..ρ₁, gFick r)
      have hsum_fick : q * (∫ r in ρ₁..ρ₀, gFick r) + q * (∫ r in ρ₀..ρ₂, gFick r) =
          -(q * ∫ r in ρ₂..ρ₁, gFick r) := by
        rw [← mul_add, hfick_adj, mul_neg]
      linarith [hact_split, hrate1, hrate2, hsum_fick]
    exact ⟨hcur, hrate⟩

/-- Concrete non-monotonic profile witness on non-interacting particles (`D = 1`, `σ(ρ) = 2 ρ`):
with `ρ₁ = 8`, `ρ₂ = 5`, and interior maximum `ρ₀ = 9 > ρ₁ > ρ₂` attained at `x₀ = 1 / 3`, the
quadratic profile `ρ(x) = 9 - (3 x - 1) ^ 2` satisfies all hypotheses of
`bdNonMonotonic_current_and_rate_of_profile` at current `q = 18`. -/
theorem bdNonMonotonic_freeParticle_witness :
    let D : ℝ → ℝ := fun _ ↦ 1
    let σ : ℝ → ℝ := fun r ↦ 2 * r
    let ρ : ℝ → ℝ := fun x ↦ 9 - (3 * x - 1) ^ 2
    ρ 0 = 8 ∧ ρ (1 / 3) = 9 ∧ ρ 1 = 5 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < σ (ρ x)) ∧
      bdNonMonotonicCurrent D σ 8 5 9 = 18 ∧
      staticCurrentAction D σ 18 ρ = bdNonMonotonicRate D σ 8 5 9 18 := by
  intro D σ ρ
  have hd : ∀ x : ℝ, HasDerivAt ρ (-6 * (3 * x - 1)) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 3 * y - 1) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).sub_const 1
    exact ((hasDerivAt_const x (9 : ℝ)).sub (hlin.pow 2)).congr_deriv (by ring)
  have hderiv : deriv ρ = fun x ↦ -6 * (3 * x - 1) := funext fun x ↦ (hd x).deriv
  have hσ_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < σ (ρ x) := fun x hx ↦ by
    dsimp [σ, ρ]; nlinarith [hx.1, hx.2]
  have hrad_eq : ∀ x : ℝ,
      1 + 2 * (-(1 / (2 * σ 9))) * σ (ρ x) = ((3 * x - 1) / 3) ^ 2 := fun x ↦ by
    dsimp [σ, ρ]; ring
  have hrad_pos : ∀ x ∈ Icc (0 : ℝ) 1, x ≠ 1 / 3 →
      0 < 1 + 2 * (-(1 / (2 * σ 9))) * σ (ρ x) := fun x _ hne ↦ by
    rw [hrad_eq x]
    have h3 : (3 * x - 1) / 3 ≠ 0 := by intro h0; apply hne; linarith
    exact sq_pos_of_ne_zero h3
  have hode1 : ∀ x ∈ Icc (0 : ℝ) (1 / 3),
      D (ρ x) * deriv ρ x = 18 * Real.sqrt (1 + 2 * (-(1 / (2 * σ 9))) * σ (ρ x)) := by
    intro x hx
    rw [hderiv, hrad_eq x]
    have hle : (3 * x - 1) / 3 ≤ 0 := by linarith [hx.2]
    have hsq : Real.sqrt (((3 * x - 1) / 3) ^ 2) = -((3 * x - 1) / 3) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hle]
    rw [hsq]; dsimp [D]; ring
  have hode2 : ∀ x ∈ Icc (1 / 3 : ℝ) 1,
      D (ρ x) * deriv ρ x = -18 * Real.sqrt (1 + 2 * (-(1 / (2 * σ 9))) * σ (ρ x)) := by
    intro x hx
    rw [hderiv, hrad_eq x]
    have hge : 0 ≤ (3 * x - 1) / 3 := by linarith [hx.1]
    have hsq : Real.sqrt (((3 * x - 1) / 3) ^ 2) = (3 * x - 1) / 3 := Real.sqrt_sq hge
    rw [hsq]; dsimp [D]; ring
  have hbd := bdNonMonotonic_current_and_rate_of_profile
    (D := D) (σ := σ) (ρ := ρ) (x₀ := 1 / 3) (ρ₁ := 8) (ρ₂ := 5) (ρ₀ := 9) (q := 18)
    ⟨by norm_num, by norm_num⟩ continuous_const (continuous_const.mul continuous_id)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hderiv ▸ hd x) (by rw [hderiv]; exact (by continuity : Continuous _).continuousOn)
    (fun x _ ↦ hderiv ▸ hd x) (by rw [hderiv]; exact (by continuity : Continuous _).continuousOn)
    (by dsimp [ρ]; norm_num) (by dsimp [ρ]; norm_num) (by dsimp [ρ]; norm_num)
    (fun _ _ ↦ by dsimp [D]; norm_num) hσ_pos hrad_pos hode1 hode2
  exact ⟨by dsimp [ρ]; norm_num, by dsimp [ρ]; norm_num, by dsimp [ρ]; norm_num,
    hσ_pos, hbd.1.symm, hbd.2⟩

end

end Papers.arxiv_2505_15618
