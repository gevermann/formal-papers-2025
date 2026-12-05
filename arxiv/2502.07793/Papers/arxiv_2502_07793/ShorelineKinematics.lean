module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Oleksandr Bobrovnikov, Noah
   Palmer, Daniel Abramowicz, Efim Pelinovsky, "Separation of the initial conditions in the
   inverse problem for 1D non-linear tsunami wave run-up theory", arXiv:2502.07793,
   https://arxiv.org/abs/2502.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2502_07793.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.Inverse

/-!
# Shoreline Kinematics, Real-Analytic Inversion, Physical Recovery, and Benchmark Waves

Formalizes the shoreline Carrier–Greenspan run-up relations of Section 3 (`\eqref{CGarshore1}`),
the shoreline pressure–velocity derivative identity of Section 4 (Proposition 1,
`\eqref{derivativeatshore}`), the global real-analytic shoreline inversion between vertical run-up
`R(t)` and hodograph shoreline data `(ψ(0, τ), φ(0, τ))` of Section 4, the exact physical
initial-condition recovery along the hodograph initial curve `γ(σ) = -φ(σ, γ(σ))` of Section 5,
the Gaussian-pulse analytic run-up approximation and grid curve-residual objective of Section 6,
and the three analytical verification benchmark profiles (Gaussian pulse, soliton wave, and
sign-changing N-wave with shoreward Riemann-invariant initial velocity) of Section 7 of Alexei
Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel Abramowicz, and Efim Pelinovsky, *Separation of
the initial conditions in the inverse problem for 1D non-linear tsunami wave run-up theory*
(`arXiv:2502.07793`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_07793.tauFromRunup`, `Papers.arxiv_2502_07793.phiShoreFromRunup`,
  `Papers.arxiv_2502_07793.psiShoreFromRunup`:
  delayed time `τ = t + ∂_t R(t)`, shoreline velocity `φ(0, τ) = -∂_t R(t)`, and shoreline
  Bernoulli pressure `ψ(0, τ) = R(t) + (∂_t R(t))² / 2` induced by vertical run-up `R(t)`, with
  equivalence theorems `cgtForward_at_shoreline`, `psiFromPhys_at_shoreline`, and
  `cgtInverse_at_shoreline`.
* `Papers.arxiv_2502_07793.phi_zero_eq_neg_deriv_psi_zero_of_hodograph`,
  `Papers.arxiv_2502_07793.phi_zero_eq_neg_deriv_psi_zero_of_runup`:
  shoreline identity `φ(0, τ) = -∂_τ ψ(0, τ)` derived both from the linear hyperbolic hodograph
  system at `σ = 0` and directly from `C²` shoreline run-up kinematics with non-breaking Jacobian
  `1 + ∂_t² R(t) ≠ 0`.
* `Papers.arxiv_2502_07793.strictMono_and_bijective_of_deriv_ge_pos`,
  `Papers.arxiv_2502_07793.analyticOnNhd_surjInv_of_bijective`,
  `Papers.arxiv_2502_07793.timeFromDelayedShore`,
  `Papers.arxiv_2502_07793.recoveredPsiShore`,
  `Papers.arxiv_2502_07793.recoveredPhiShore`,
  `Papers.arxiv_2502_07793.delayedShoreFromTime`,
  `Papers.arxiv_2502_07793.runupFromShoreFields`,
  `Papers.arxiv_2502_07793.analyticRunup_of_hodographShoreFields`,
  `Papers.arxiv_2502_07793.gaussianPulseSum`,
  `Papers.arxiv_2502_07793.analyticOnNhd_gaussianPulseSum`:
  bidirectional global real-analytic inversion between non-breaking run-up `R(t)` and shoreline
  hodograph fields `(ψ(0, τ), φ(0, τ))`, together with real-analyticity of finite Gaussian-pulse
  sums.
* `Papers.arxiv_2502_07793.initialCurveResidual`,
  `Papers.arxiv_2502_07793.exists_analyticAt_initialCurve_of_hodograph`,
  `Papers.arxiv_2502_07793.initialCurve`,
  `Papers.arxiv_2502_07793.recoveredInitialX`,
  `Papers.arxiv_2502_07793.recoveredInitialEta`,
  `Papers.arxiv_2502_07793.recoveredInitialU`,
  `Papers.arxiv_2502_07793.recover_initialConditions_of_cgtForward`:
  curve-residual minimization objective `|τ + φ(σ, τ)|`, local real-analytic implicit curve
  existence, global existence and uniqueness of `γ(σ) = -φ(σ, γ(σ))`, and exact recovery of
  `(x, η₀(x), u₀(x))` without Taylor projection error.
* `Papers.arxiv_2502_07793.gaussianInitialEta`,
  `Papers.arxiv_2502_07793.solitonInitialEta`,
  `Papers.arxiv_2502_07793.nWaveInitialEta`,
  `Papers.arxiv_2502_07793.shorewardInitialVelocity`,
  `Papers.arxiv_2502_07793.shorewardInitialVelocity_riemann_invariant`:
  analytical verification profiles, sign-constancy vs sign-changing wave properties, strict
  positivity of total water depth `η₀(x) + x > 0` on `[0, ∞)`, shoreward propagation sign, and
  Riemann-invariant identity.

## Source correspondence

* Section 3, `\eqref{CGarshore1}`: `tauFromRunup`, `phiShoreFromRunup`,
  `psiShoreFromRunup`, `cgtForward_at_shoreline`, `psiFromPhys_at_shoreline`,
  `cgtInverse_at_shoreline`, `shoreline_time_eq_delayed_add_phi`.
* Section 4, Proposition 1 (`\eqref{derivativeatshore}`) and real-analytic
  shoreline inversion: `phi_zero_eq_neg_deriv_psi_zero_of_hodograph`,
  `phi_zero_eq_neg_deriv_psi_zero_of_runup`, `timeFromDelayedShore`, `recoveredPsiShore`,
  `recoveredPhiShore`, `analyticOnNhd_recoveredPsiShore`, `analyticOnNhd_recoveredPhiShore`,
  `recoveredPhiShore_eq_neg_deriv_recoveredPsiShore`, `delayedShoreFromTime`,
  `runupFromShoreFields`, `analyticRunup_of_hodographShoreFields`.
* Section 5, exact physical initial-condition recovery: `initialCurve`,
  `exists_analyticAt_initialCurve_of_hodograph`, `existsUnique_initialCurve`, `initialCurve_spec`,
  `initialCurve_unique`, `recoveredInitialX`, `recoveredInitialEta`, `recoveredInitialU`,
  `recover_initialConditions_of_hodograph_link`, `recover_initialConditions_of_cgtForward`,
  `recover_initialConditions_of_deriv_pos`.
* Section 6, Gaussian-pulse run-up approximation and grid curve-residual
  minimization: `gaussianPulseSum`, `analyticOnNhd_gaussianPulseSum`, `initialCurveResidual`,
  `initialCurveResidual_eq_zero_iff`, `initialCurveResidual_minimizer_iff_of_injective`.
* Section 7, `\eqref{eq:initialdisplacement}` and
  `\eqref{velocityrelationship}`: `gaussianInitialEta`, `solitonInitialEta`, `nWaveInitialEta`,
  `shorewardInitialVelocity`, `gaussianInitialEta_pos`, `solitonInitialEta_pos`,
  `nWaveInitialEta_three_pos`, `nWaveInitialEta_six_neg`, `gaussianInitialEta_add_pos`,
  `solitonInitialEta_add_pos`, `nWaveInitialEta_add_pos`, `shorewardInitialVelocity_neg`,
  `shorewardInitialVelocity_riemann_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_07793

open Filter Set
open scoped ContDiff Topology

/-! ### Shoreline Carrier–Greenspan Run-Up Relations and Shoreline Velocity–Pressure Identity -/

section ShorelineRunupRelations

/-- Delayed hodograph time `τ(t) = t + R'(t)` along the moving shoreline induced by vertical
run-up `R(t)`. -/
noncomputable def tauFromRunup (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  t + deriv R t

theorem tauFromRunup_def (R : ℝ → ℝ) (t : ℝ) :
    tauFromRunup R t = t + deriv R t := rfl

/-- Hodograph shoreline velocity `φ(0, τ) = -R'(t)` induced by vertical run-up `R(t)` on a unit
dimensionless beach slope. -/
noncomputable def phiShoreFromRunup (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv R t

theorem phiShoreFromRunup_def (R : ℝ → ℝ) (t : ℝ) :
    phiShoreFromRunup R t = -deriv R t := rfl

/-- Hodograph shoreline Bernoulli pressure `ψ(0, τ) = R(t) + R'(t)² / 2` induced by vertical
run-up `R(t)`. -/
noncomputable def psiShoreFromRunup (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  R t + (deriv R t) ^ 2 / 2

theorem psiShoreFromRunup_def (R : ℝ → ℝ) (t : ℝ) :
    psiShoreFromRunup R t = R t + (deriv R t) ^ 2 / 2 := rfl

/-- For a constant run-up `R(t) = c`, the shoreline delayed time equals physical time `t`. -/
@[simp]
theorem tauFromRunup_const (c t : ℝ) :
    tauFromRunup (fun _ ↦ c) t = t := by
  simp [tauFromRunup_def]

/-- For a constant run-up `R(t) = c`, the shoreline velocity vanishes. -/
@[simp]
theorem phiShoreFromRunup_const (c t : ℝ) :
    phiShoreFromRunup (fun _ ↦ c) t = 0 := by
  simp [phiShoreFromRunup_def]

/-- For a constant run-up `R(t) = c`, the shoreline Bernoulli pressure equals `c`. -/
@[simp]
theorem psiShoreFromRunup_const (c t : ℝ) :
    psiShoreFromRunup (fun _ ↦ c) t = c := by
  simp [psiShoreFromRunup_def]

/-- Sum of shoreline delayed time `τ = t + R'(t)` and shoreline velocity `φ = -R'(t)` recovers
physical time `t`. -/
@[simp, grind =]
theorem tauFromRunup_add_phiShoreFromRunup (R : ℝ → ℝ) (t : ℝ) :
    tauFromRunup R t + phiShoreFromRunup R t = t := by
  rw [tauFromRunup_def, phiShoreFromRunup_def]
  ring

/-- Subtracting the kinetic energy `φ² / 2` from shoreline pressure `ψ` recovers the vertical
run-up `R(t)`. -/
@[simp, grind =]
theorem psiShoreFromRunup_sub_sq_phiShoreFromRunup (R : ℝ → ℝ) (t : ℝ) :
    psiShoreFromRunup R t - (phiShoreFromRunup R t) ^ 2 / 2 = R t := by
  rw [psiShoreFromRunup_def, phiShoreFromRunup_def]
  ring

/-- Along the horizontal shoreline position `x = -R(t)` on a unit dimensionless beach slope,
vanishing total water depth `x + η(x, t) = 0` is equivalent to `η(-R(t), t) = R(t)`. -/
theorem totalWaterDepth_shoreline_eq_zero_iff (η : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (t : ℝ) :
    totalWaterDepth η (-R t) t = 0 ↔ η (-R t) t = R t := by
  rw [totalWaterDepth_eq]
  constructor <;> intro h <;> linarith

/-- Time derivative of the horizontal shoreline coordinate `x_shore(t) = -R(t)` equals the
shoreline velocity `phiShoreFromRunup R t = -R'(t)`. -/
theorem deriv_neg_runup_eq_phiShoreFromRunup (R : ℝ → ℝ) (t : ℝ) :
    deriv (fun t' ↦ -R t') t = phiShoreFromRunup R t := by
  rw [deriv.fun_neg, phiShoreFromRunup_def]

/-- Forward Carrier–Greenspan coordinate map evaluated at the moving shoreline `(-R(t), t)` maps
the wet/dry free boundary to `(0, tauFromRunup R t)`. -/
theorem cgtForward_at_shoreline {η u : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {t : ℝ}
    (hη : η (-R t) t = R t) (hu : u (-R t) t = -deriv R t) :
    cgtForward η u (-R t, t) = (0, tauFromRunup R t) := by
  ext
  · simp only [cgtForward_fst]
    linarith
  · simp only [cgtForward_snd, tauFromRunup_def]
    linarith

/-- Physical Bernoulli pressure potential `psiFromPhys` evaluated at the moving shoreline
`(-R(t), t)` equals `psiShoreFromRunup R t`. -/
theorem psiFromPhys_at_shoreline {η u : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {t : ℝ}
    (hη : η (-R t) t = R t) (hu : u (-R t) t = -deriv R t) :
    psiFromPhys η u (-R t) t = psiShoreFromRunup R t := by
  rw [psiFromPhys_def, psiShoreFromRunup_def, hη, hu]
  ring

/-- Surface displacement `etaFromHodograph` along the shoreline `σ = 0` equals
`ψ(0, τ) - φ(0, τ)² / 2`. -/
@[simp, grind =]
theorem etaFromHodograph_zero (ψ φ : ℝ → ℝ → ℝ) (τ : ℝ) :
    etaFromHodograph ψ φ 0 τ = ψ 0 τ - (φ 0 τ) ^ 2 / 2 :=
  etaFromHodograph_def ψ φ 0 τ

/-- When shoreline hodograph fields `(ψ(0, τ), φ(0, τ))` match the run-up formulas at time `t`,
`etaFromHodograph` at `(0, τ)` recovers `R(t)`. -/
theorem etaFromHodograph_at_shoreline_eq_runup {ψ φ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {t τ : ℝ}
    (hφ : φ 0 τ = phiShoreFromRunup R t) (hψ : ψ 0 τ = psiShoreFromRunup R t) :
    etaFromHodograph ψ φ 0 τ = R t := by
  rw [etaFromHodograph_zero, hψ, hφ, psiShoreFromRunup_sub_sq_phiShoreFromRunup]

/-- Inverse Carrier–Greenspan coordinate map at `(0, τ)` recovers the physical shoreline point
`(-R(t), t)` whenever `τ = tauFromRunup R t`, `φ(0, τ) = phiShoreFromRunup R t`, and
`ψ(0, τ) = psiShoreFromRunup R t`. -/
theorem cgtInverse_at_shoreline {ψ φ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {t τ : ℝ}
    (hτ : τ = tauFromRunup R t) (hφ : φ 0 τ = phiShoreFromRunup R t)
    (hψ : ψ 0 τ = psiShoreFromRunup R t) :
    cgtInverse ψ φ (0, τ) = (-R t, t) := by
  ext
  · simp only [cgtInverse_fst]
    rw [hψ, hφ, psiShoreFromRunup_def, phiShoreFromRunup_def]
    ring
  · simp only [cgtInverse_snd]
    rw [hφ, hτ, tauFromRunup_add_phiShoreFromRunup]

/-- Along the shoreline `σ = 0`, physical time satisfies `t = τ + φ(0, τ) = τ - R'(t)` whenever
`τ = tauFromRunup R t` and `φ(0, τ) = phiShoreFromRunup R t`. -/
theorem shoreline_time_eq_delayed_add_phi {φ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {t τ : ℝ}
    (hτ : τ = tauFromRunup R t) (hφ : φ 0 τ = phiShoreFromRunup R t) :
    t = τ + φ 0 τ ∧ τ + φ 0 τ = τ - deriv R t := by
  refine ⟨?_, ?_⟩
  · rw [hφ, hτ, tauFromRunup_add_phiShoreFromRunup]
  · rw [hφ, phiShoreFromRunup_def]
    ring

/-- Derivative of `tauFromRunup R` at a `C²` point `t` is the shoreline non-breaking factor
`1 + R''(t)`. -/
theorem hasDerivAt_tauFromRunup {R : ℝ → ℝ} {t : ℝ} (hR : ContDiffAt ℝ 2 R t) :
    HasDerivAt (tauFromRunup R) (1 + deriv (deriv R) t) t := by
  have hR' : DifferentiableAt ℝ (deriv R) t :=
    (hR.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hasDerivAt_id t).fun_add hR'.hasDerivAt

/-- Pointwise formula `deriv (tauFromRunup R) t = 1 + deriv (deriv R) t` for `C²` run-up `R`. -/
theorem deriv_tauFromRunup {R : ℝ → ℝ} {t : ℝ} (hR : ContDiffAt ℝ 2 R t) :
    deriv (tauFromRunup R) t = 1 + deriv (deriv R) t :=
  (hasDerivAt_tauFromRunup hR).deriv

/-- Derivative of `psiShoreFromRunup R` at a `C²` point `t` factors as
`R'(t) * (1 + R''(t))`. -/
theorem hasDerivAt_psiShoreFromRunup {R : ℝ → ℝ} {t : ℝ} (hR : ContDiffAt ℝ 2 R t) :
    HasDerivAt (psiShoreFromRunup R) (deriv R t * (1 + deriv (deriv R) t)) t := by
  have hR0 : DifferentiableAt ℝ R t := hR.differentiableAt (by norm_num)
  have hR1 : DifferentiableAt ℝ (deriv R) t :=
    (hR.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsq : HasDerivAt (fun s ↦ (deriv R s) ^ 2 / 2) (deriv R t * deriv (deriv R) t) t := by
    have hpow := (hR1.hasDerivAt.pow 2).div_const 2
    convert hpow using 1
    simp only [Nat.cast_ofNat]
    ring
  have hsum : HasDerivAt (psiShoreFromRunup R)
      (deriv R t + deriv R t * deriv (deriv R) t) t :=
    hR0.hasDerivAt.fun_add hsq
  have hd : deriv R t + deriv R t * deriv (deriv R) t =
      deriv R t * (1 + deriv (deriv R) t) := by ring
  exact hd ▸ hsum

/-- Pointwise formula `deriv (psiShoreFromRunup R) t = deriv R t * (1 + deriv (deriv R) t)` for
`C²` run-up `R`. -/
theorem deriv_psiShoreFromRunup {R : ℝ → ℝ} {t : ℝ} (hR : ContDiffAt ℝ 2 R t) :
    deriv (psiShoreFromRunup R) t = deriv R t * (1 + deriv (deriv R) t) :=
  (hasDerivAt_psiShoreFromRunup hR).deriv

/-- Shoreline pressure–velocity identity from the linear hyperbolic hodograph system: evaluating
`∂_τ ψ + (m / (m + 1)) * σ * ∂_σ φ + φ = 0` at `σ = 0` yields `φ(0, τ) = -∂_τ ψ(0, τ)`. -/
theorem phi_zero_eq_neg_deriv_psi_zero_of_hodograph
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {τ : ℝ}
    (hhyp : SatisfiesHodographSystemAt m ψ φ 0 τ) :
    φ 0 τ = -deriv (fun τ' ↦ ψ 0 τ') τ := by
  have hmass := hhyp.1
  simp only [mul_zero, zero_mul, add_zero] at hmass
  linarith

/-- Kinematic shoreline pressure–velocity identity directly from `C²` vertical run-up `R(t)`:
when `1 + R''(t) ≠ 0` and `ψ_shore(tauFromRunup R s) = psiShoreFromRunup R s` near `t`, chain-rule
differentiation yields `phiShoreFromRunup R t = -deriv ψ_shore (tauFromRunup R t)`. -/
theorem phi_zero_eq_neg_deriv_psi_zero_of_runup
    {R ψ_shore : ℝ → ℝ} {t : ℝ}
    (hR : ContDiffAt ℝ 2 R t)
    (hjac : 1 + deriv (deriv R) t ≠ 0)
    (hψ_diff : DifferentiableAt ℝ ψ_shore (tauFromRunup R t))
    (hψ_eq : ψ_shore ∘ tauFromRunup R =ᶠ[𝓝 t] psiShoreFromRunup R) :
    phiShoreFromRunup R t = -deriv ψ_shore (tauFromRunup R t) := by
  have hcomp : HasDerivAt (ψ_shore ∘ tauFromRunup R)
      (deriv ψ_shore (tauFromRunup R t) * (1 + deriv (deriv R) t)) t :=
    hψ_diff.hasDerivAt.comp t (hasDerivAt_tauFromRunup hR)
  have hpsi : HasDerivAt (psiShoreFromRunup R)
      (deriv R t * (1 + deriv (deriv R) t)) t :=
    hasDerivAt_psiShoreFromRunup hR
  have heq : deriv ψ_shore (tauFromRunup R t) * (1 + deriv (deriv R) t) =
      deriv R t * (1 + deriv (deriv R) t) :=
    (hcomp.congr_of_eventuallyEq hψ_eq.symm).unique hpsi
  have hd : deriv ψ_shore (tauFromRunup R t) = deriv R t :=
    mul_right_cancel₀ hjac heq
  rw [phiShoreFromRunup_def, hd]

end ShorelineRunupRelations

/-! ### Global Real-Analytic Shoreline Inversion and Gaussian-Pulse Sums -/

section RealAnalyticShorelineInversion

/-- Uniformly positive derivative lower bound `0 < δ ≤ g'(x)` on `ℝ` implies both strict
monotonicity and global bijectivity of `g : ℝ → ℝ`. -/
theorem strictMono_and_bijective_of_deriv_ge_pos {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hcoerc : ∃ δ > 0, ∀ x, δ ≤ deriv g x) :
    StrictMono g ∧ Function.Bijective g := by
  rcases hcoerc with ⟨δ, hδ, hderiv⟩
  have hstrict : StrictMono g :=
    strictMono_of_deriv_pos fun x ↦ lt_of_lt_of_le hδ (hderiv x)
  have hlin_diff : Differentiable ℝ (fun x ↦ g x - δ * x) :=
    hg.sub (differentiable_id.const_mul δ)
  have hlin_mono : Monotone (fun x ↦ g x - δ * x) := by
    apply monotone_of_deriv_nonneg hlin_diff
    intro x
    have hd : deriv (fun y ↦ g y - δ * y) x = deriv g x - δ := by
      have h1 : HasDerivAt (fun y ↦ δ * y) δ x := by
        simpa [mul_one] using (hasDerivAt_id x).const_mul δ
      exact ((hg x).hasDerivAt.fun_sub h1).deriv
    linarith [hderiv x]
  have h_upper : ∀ x : ℝ, 0 ≤ x → g 0 + δ * x ≤ g x := by
    intro x hx
    have hm := hlin_mono hx
    simp only [mul_zero, sub_zero] at hm
    linarith
  have h_lower : ∀ x : ℝ, x ≤ 0 → g x ≤ g 0 + δ * x := by
    intro x hx
    have hm := hlin_mono hx
    simp only [mul_zero, sub_zero] at hm
    linarith
  have htop_lin : Tendsto (fun x ↦ g 0 + δ * x) atTop atTop :=
    tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hδ tendsto_id)
  have hbot_lin : Tendsto (fun x ↦ g 0 + δ * x) atBot atBot :=
    tendsto_const_nhds.add_atBot (Tendsto.const_mul_atBot hδ tendsto_id)
  have htop : Tendsto g atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono h_upper) htop_lin
  have hbot : Tendsto g atBot atBot :=
    tendsto_atBot_mono' atBot (eventually_le_atBot (0 : ℝ) |>.mono h_lower) hbot_lin
  exact ⟨hstrict, hstrict.injective, hg.continuous.surjective htop hbot⟩

/-- Global real-analytic inverse theorem on `ℝ`: if `g : ℝ → ℝ` is real-analytic on `Set.univ`,
bijective, and has nowhere-vanishing derivative, then `Function.surjInv g.surjective` is
real-analytic on `Set.univ`. -/
theorem analyticOnNhd_surjInv_of_bijective {g : ℝ → ℝ}
    (hg_anal : AnalyticOnNhd ℝ g Set.univ)
    (hg_bij : Function.Bijective g)
    (hg_deriv : ∀ x, deriv g x ≠ 0) :
    AnalyticOnNhd ℝ (Function.surjInv hg_bij.surjective) Set.univ := by
  intro y₀ _
  let x₀ : ℝ := Function.surjInv hg_bij.surjective y₀
  have hx₀ : g x₀ = y₀ := Function.surjInv_eq hg_bij.surjective y₀
  let F : ℝ × ℝ → ℝ := fun p ↦ g p.2 - p.1
  have hF_anal : AnalyticAt ℝ F (y₀, x₀) :=
    ((hg_anal x₀ (mem_univ x₀)).comp analyticAt_snd).sub analyticAt_fst
  have hF_zero : F (y₀, x₀) = 0 := by
    simp [F, hx₀]
  have hF_deriv : deriv (fun z ↦ F (y₀, z)) x₀ ≠ 0 := by
    have hd : deriv (fun z ↦ g z - y₀) x₀ = deriv g x₀ := deriv_sub_const y₀
    simpa [F, hd] using hg_deriv x₀
  obtain ⟨invLoc, hinv_anal, _, hinv_eq, _⟩ :=
    hF_anal.exists_analyticAt_eventually_eq_zero_iff hF_zero hF_deriv
  have hev : invLoc =ᶠ[𝓝 y₀] Function.surjInv hg_bij.surjective := by
    filter_upwards [hinv_eq] with y hy
    have hgy : g (invLoc y) = y := sub_eq_zero.mp hy
    exact hg_bij.injective (hgy.trans (Function.surjInv_eq hg_bij.surjective y).symm)
  exact hinv_anal.congr hev

/-- Derivative of the global inverse `Function.surjInv g.surjective` of a real-analytic bijection
`g : ℝ → ℝ` with nowhere-vanishing derivative equals `(deriv g (g⁻¹ y))⁻¹`. -/
theorem deriv_surjInv_of_bijective {g : ℝ → ℝ}
    (hg_anal : AnalyticOnNhd ℝ g Set.univ)
    (hg_bij : Function.Bijective g)
    (hg_deriv : ∀ x, deriv g x ≠ 0) (y : ℝ) :
    deriv (Function.surjInv hg_bij.surjective) y =
      (deriv g (Function.surjInv hg_bij.surjective y))⁻¹ := by
  let gInv := Function.surjInv hg_bij.surjective
  have hinv_anal := analyticOnNhd_surjInv_of_bijective hg_anal hg_bij hg_deriv
  have hg_diff : DifferentiableAt ℝ g (gInv y) :=
    (hg_anal (gInv y) (mem_univ _)).differentiableAt
  have hinv_diff : DifferentiableAt ℝ gInv y :=
    (hinv_anal y (mem_univ y)).differentiableAt
  have hcomp : HasDerivAt (fun y' ↦ g (gInv y')) (deriv g (gInv y) * deriv gInv y) y :=
    hg_diff.hasDerivAt.comp y hinv_diff.hasDerivAt
  have hid : (fun y' ↦ g (gInv y')) = id :=
    funext fun y' ↦ Function.surjInv_eq hg_bij.surjective y'
  have hmul : deriv g (gInv y) * deriv gInv y = 1 := by
    rw [hid] at hcomp
    exact hcomp.unique (hasDerivAt_id y)
  exact eq_inv_of_mul_eq_one_right hmul

/-- First derivative of a globally real-analytic function `R : ℝ → ℝ` is globally real-analytic. -/
theorem analyticOnNhd_deriv_of_analyticOnNhd {R : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ) :
    AnalyticOnNhd ℝ (deriv R) Set.univ :=
  hR.deriv

/-- Second derivative of a globally real-analytic function `R : ℝ → ℝ` is globally
real-analytic. -/
theorem analyticOnNhd_deriv_deriv_of_analyticOnNhd {R : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ) :
    AnalyticOnNhd ℝ (deriv (deriv R)) Set.univ :=
  hR.deriv.deriv

/-- Global real-analyticity of `tauFromRunup R` when `R` is globally real-analytic. -/
theorem analyticOnNhd_tauFromRunup {R : ℝ → ℝ} (hR : AnalyticOnNhd ℝ R Set.univ) :
    AnalyticOnNhd ℝ (tauFromRunup R) Set.univ :=
  fun t ht ↦ analyticAt_id.add (hR.deriv t ht)

/-- Global real-analyticity of `phiShoreFromRunup R` when `R` is globally real-analytic. -/
theorem analyticOnNhd_phiShoreFromRunup {R : ℝ → ℝ} (hR : AnalyticOnNhd ℝ R Set.univ) :
    AnalyticOnNhd ℝ (phiShoreFromRunup R) Set.univ :=
  fun t ht ↦ (hR.deriv t ht).neg

/-- Global real-analyticity of `psiShoreFromRunup R` when `R` is globally real-analytic. -/
theorem analyticOnNhd_psiShoreFromRunup {R : ℝ → ℝ} (hR : AnalyticOnNhd ℝ R Set.univ) :
    AnalyticOnNhd ℝ (psiShoreFromRunup R) Set.univ := by
  intro t ht
  have hd : AnalyticAt ℝ (deriv R) t := hR.deriv t ht
  have hsq : AnalyticAt ℝ (fun s ↦ (deriv R s) ^ 2 / 2) t := by
    have hmul : AnalyticAt ℝ (fun s ↦ (1 / 2 : ℝ) * (deriv R s) ^ 2) t :=
      analyticAt_const.mul (hd.pow 2)
    refine hmul.congr (Eventually.of_forall fun s ↦ ?_)
    ring
  exact (hR t ht).add hsq

/-- Physical shoreline time `t` recovered from delayed hodograph time `τ` by inverting
`tauFromRunup R t = τ` (defaulting to `0` if `τ` lies outside the range of `tauFromRunup R`). -/
noncomputable def timeFromDelayedShore (R : ℝ → ℝ) (τ : ℝ) : ℝ :=
  @dite ℝ (∃ t, tauFromRunup R t = τ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem timeFromDelayedShore_def (R : ℝ → ℝ) (τ : ℝ) :
    timeFromDelayedShore R τ =
      @dite ℝ (∃ t, tauFromRunup R t = τ) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Right-inverse specification of `timeFromDelayedShore` whenever `τ` is in the range of
`tauFromRunup R`. -/
theorem tauFromRunup_timeFromDelayedShore_of_exists {R : ℝ → ℝ} {τ : ℝ}
    (h : ∃ t, tauFromRunup R t = τ) :
    tauFromRunup R (timeFromDelayedShore R τ) = τ := by
  classical
  rw [timeFromDelayedShore_def]
  have hd : @dite ℝ (∃ t, tauFromRunup R t = τ) (Classical.propDecidable _)
      (fun h' ↦ Classical.choose h') (fun _ ↦ 0) = Classical.choose h := by
    split_ifs
    rfl
  rw [hd]
  exact Classical.choose_spec h

/-- Under global surjectivity of `tauFromRunup R`, `timeFromDelayedShore R` coincides with
`Function.surjInv`. -/
theorem timeFromDelayedShore_eq_surjInv {R : ℝ → ℝ}
    (hsurj : Function.Surjective (tauFromRunup R)) :
    timeFromDelayedShore R = Function.surjInv hsurj := by
  funext τ
  rw [timeFromDelayedShore_def, Function.surjInv]
  split_ifs with h
  · rfl
  · exact False.elim (h (hsurj τ))

/-- Exact two-sided inverse specification of `timeFromDelayedShore R` when `tauFromRunup R` is
bijective. -/
theorem timeFromDelayedShore_spec {R : ℝ → ℝ}
    (hbij : Function.Bijective (tauFromRunup R)) :
    (∀ τ, tauFromRunup R (timeFromDelayedShore R τ) = τ) ∧
      (∀ t, timeFromDelayedShore R (tauFromRunup R t) = t) := by
  refine ⟨fun τ ↦ tauFromRunup_timeFromDelayedShore_of_exists (hbij.surjective τ), fun t ↦ ?_⟩
  apply hbij.injective
  exact tauFromRunup_timeFromDelayedShore_of_exists ⟨t, rfl⟩

/-- Hodograph shoreline Bernoulli pressure `ψ(0, τ)` recovered from vertical run-up `R(t)` by
evaluating `psiShoreFromRunup R` at `timeFromDelayedShore R τ`. -/
noncomputable def recoveredPsiShore (R : ℝ → ℝ) (τ : ℝ) : ℝ :=
  psiShoreFromRunup R (timeFromDelayedShore R τ)

theorem recoveredPsiShore_def (R : ℝ → ℝ) (τ : ℝ) :
    recoveredPsiShore R τ = psiShoreFromRunup R (timeFromDelayedShore R τ) := rfl

/-- Hodograph shoreline velocity `φ(0, τ)` recovered from vertical run-up `R(t)` by evaluating
`phiShoreFromRunup R` at `timeFromDelayedShore R τ`. -/
noncomputable def recoveredPhiShore (R : ℝ → ℝ) (τ : ℝ) : ℝ :=
  phiShoreFromRunup R (timeFromDelayedShore R τ)

theorem recoveredPhiShore_def (R : ℝ → ℝ) (τ : ℝ) :
    recoveredPhiShore R τ = phiShoreFromRunup R (timeFromDelayedShore R τ) := rfl

/-- Evaluating `recoveredPsiShore R` at `tauFromRunup R t` recovers `psiShoreFromRunup R t` when
`tauFromRunup R` is bijective. -/
theorem recoveredPsiShore_tauFromRunup {R : ℝ → ℝ}
    (hbij : Function.Bijective (tauFromRunup R)) (t : ℝ) :
    recoveredPsiShore R (tauFromRunup R t) = psiShoreFromRunup R t := by
  rw [recoveredPsiShore_def, (timeFromDelayedShore_spec hbij).2 t]

/-- Evaluating `recoveredPhiShore R` at `tauFromRunup R t` recovers `phiShoreFromRunup R t` when
`tauFromRunup R` is bijective. -/
theorem recoveredPhiShore_tauFromRunup {R : ℝ → ℝ}
    (hbij : Function.Bijective (tauFromRunup R)) (t : ℝ) :
    recoveredPhiShore R (tauFromRunup R t) = phiShoreFromRunup R t := by
  rw [recoveredPhiShore_def, (timeFromDelayedShore_spec hbij).2 t]

/-- Delayed-time recovery relation `t = τ + φ(0, τ) = τ - R'(t)` for `timeFromDelayedShore R τ`
and `recoveredPhiShore R τ` when `tauFromRunup R` is bijective. -/
theorem timeFromDelayedShore_eq_add_recoveredPhiShore {R : ℝ → ℝ}
    (hbij : Function.Bijective (tauFromRunup R)) (τ : ℝ) :
    timeFromDelayedShore R τ = τ + recoveredPhiShore R τ ∧
      τ + recoveredPhiShore R τ = τ - deriv R (timeFromDelayedShore R τ) := by
  have hτ : τ = tauFromRunup R (timeFromDelayedShore R τ) :=
    ((timeFromDelayedShore_spec hbij).1 τ).symm
  exact shoreline_time_eq_delayed_add_phi (φ := fun _ ↦ recoveredPhiShore R) hτ
    (recoveredPhiShore_def R τ)

/-- Global real-analyticity of `timeFromDelayedShore R` when `R` is globally real-analytic,
`tauFromRunup R` is bijective, and the shoreline Jacobian `1 + R''(t)` never vanishes. -/
theorem analyticOnNhd_timeFromDelayedShore {R : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ)
    (hbij : Function.Bijective (tauFromRunup R))
    (hjac : ∀ t, 1 + deriv (deriv R) t ≠ 0) :
    AnalyticOnNhd ℝ (timeFromDelayedShore R) Set.univ := by
  rw [timeFromDelayedShore_eq_surjInv hbij.surjective]
  apply analyticOnNhd_surjInv_of_bijective (analyticOnNhd_tauFromRunup hR) hbij
  intro t
  have hC2 : ContDiffAt ℝ 2 R t := (hR t (mem_univ t)).contDiffAt.of_le le_top
  rw [deriv_tauFromRunup hC2]
  exact hjac t

/-- Derivative formula `∂_τ (timeFromDelayedShore R)(τ) = (1 + R''(t))⁻¹` at
`t = timeFromDelayedShore R τ`. -/
theorem deriv_timeFromDelayedShore {R : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ)
    (hbij : Function.Bijective (tauFromRunup R))
    (hjac : ∀ t, 1 + deriv (deriv R) t ≠ 0) (τ : ℝ) :
    deriv (timeFromDelayedShore R) τ =
      (1 + deriv (deriv R) (timeFromDelayedShore R τ))⁻¹ := by
  have hderiv_tau : ∀ t, deriv (tauFromRunup R) t = 1 + deriv (deriv R) t := fun t ↦
    deriv_tauFromRunup ((hR t (mem_univ t)).contDiffAt.of_le le_top)
  have hjac' : ∀ t, deriv (tauFromRunup R) t ≠ 0 := fun t ↦ (hderiv_tau t).symm ▸ hjac t
  have hsurj := timeFromDelayedShore_eq_surjInv hbij.surjective
  have hd := deriv_surjInv_of_bijective (analyticOnNhd_tauFromRunup hR) hbij hjac' τ
  rw [hsurj, hd, ← hsurj, hderiv_tau]

/-- Global real-analyticity of the shoreline pressure `recoveredPsiShore R` when `R` is globally
real-analytic and `tauFromRunup R` is a non-breaking bijection. -/
theorem analyticOnNhd_recoveredPsiShore {R : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ)
    (hbij : Function.Bijective (tauFromRunup R))
    (hjac : ∀ t, 1 + deriv (deriv R) t ≠ 0) :
    AnalyticOnNhd ℝ (recoveredPsiShore R) Set.univ := by
  intro τ hτ
  exact (analyticOnNhd_psiShoreFromRunup hR _ (mem_univ _)).comp
    (analyticOnNhd_timeFromDelayedShore hR hbij hjac τ hτ)

/-- Global real-analyticity of the shoreline velocity `recoveredPhiShore R` when `R` is globally
real-analytic and `tauFromRunup R` is a non-breaking bijection. -/
theorem analyticOnNhd_recoveredPhiShore {R : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ)
    (hbij : Function.Bijective (tauFromRunup R))
    (hjac : ∀ t, 1 + deriv (deriv R) t ≠ 0) :
    AnalyticOnNhd ℝ (recoveredPhiShore R) Set.univ := by
  intro τ hτ
  exact (analyticOnNhd_phiShoreFromRunup hR _ (mem_univ _)).comp
    (analyticOnNhd_timeFromDelayedShore hR hbij hjac τ hτ)

/-- Recovered shoreline fields satisfy `recoveredPhiShore R τ = -deriv (recoveredPsiShore R) τ`
for all `τ : ℝ`. -/
theorem recoveredPhiShore_eq_neg_deriv_recoveredPsiShore {R : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ)
    (hbij : Function.Bijective (tauFromRunup R))
    (hjac : ∀ t, 1 + deriv (deriv R) t ≠ 0) (τ : ℝ) :
    recoveredPhiShore R τ = -deriv (recoveredPsiShore R) τ := by
  let t := timeFromDelayedShore R τ
  have ht : tauFromRunup R t = τ := (timeFromDelayedShore_spec hbij).1 τ
  have hC2 : ContDiffAt ℝ 2 R t := (hR t (mem_univ t)).contDiffAt.of_le le_top
  have hψ_diff : DifferentiableAt ℝ (recoveredPsiShore R) (tauFromRunup R t) :=
    (analyticOnNhd_recoveredPsiShore hR hbij hjac _ (mem_univ _)).differentiableAt
  have hψ_eq : recoveredPsiShore R ∘ tauFromRunup R =ᶠ[𝓝 t] psiShoreFromRunup R :=
    Eventually.of_forall fun s ↦ recoveredPsiShore_tauFromRunup hbij s
  have hrel := phi_zero_eq_neg_deriv_psi_zero_of_runup hC2 (hjac t) hψ_diff hψ_eq
  rw [ht] at hrel
  exact (recoveredPhiShore_def R τ).trans hrel

/-- Uniform non-breaking lower bound `∃ δ > 0, ∀ t, δ ≤ 1 + R''(t)` on a `C²` run-up `R`
automatically guarantees strict monotonicity, global bijectivity of `tauFromRunup R`, and
non-vanishing shoreline Jacobian `1 + R''(t) ≠ 0`. -/
theorem bijective_tauFromRunup_of_coercive {R : ℝ → ℝ}
    (hR : ContDiff ℝ 2 R)
    (hcoerc : ∃ δ > 0, ∀ t, δ ≤ 1 + deriv (deriv R) t) :
    StrictMono (tauFromRunup R) ∧ Function.Bijective (tauFromRunup R) ∧
      ∀ t, 1 + deriv (deriv R) t ≠ 0 := by
  have hderiv : ∀ t, deriv (tauFromRunup R) t = 1 + deriv (deriv R) t := fun t ↦
    deriv_tauFromRunup hR.contDiffAt
  have hdiff : Differentiable ℝ (tauFromRunup R) := fun t ↦
    (hasDerivAt_tauFromRunup hR.contDiffAt).differentiableAt
  rcases hcoerc with ⟨δ, hδ, hge⟩
  have hcoerc' : ∃ δ > 0, ∀ t, δ ≤ deriv (tauFromRunup R) t :=
    ⟨δ, hδ, fun t ↦ (hderiv t).symm ▸ hge t⟩
  rcases strictMono_and_bijective_of_deriv_ge_pos hdiff hcoerc' with ⟨hstrict, hbij⟩
  exact ⟨hstrict, hbij, fun t ↦ (lt_of_lt_of_le hδ (hge t)).ne'⟩

/-- Complete real-analytic shoreline separation hypothesis package under uniform non-breaking
run-up coercivity `∃ δ > 0, ∀ t, δ ≤ 1 + R''(t)`. -/
theorem analyticOnNhd_recoveredShoreFields_of_coercive {R : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ)
    (hcoerc : ∃ δ > 0, ∀ t, δ ≤ 1 + deriv (deriv R) t) :
    Function.Bijective (tauFromRunup R) ∧
      AnalyticOnNhd ℝ (timeFromDelayedShore R) Set.univ ∧
      AnalyticOnNhd ℝ (recoveredPsiShore R) Set.univ ∧
      AnalyticOnNhd ℝ (recoveredPhiShore R) Set.univ ∧
      (∀ τ, timeFromDelayedShore R τ = τ + recoveredPhiShore R τ ∧
        τ + recoveredPhiShore R τ = τ - deriv R (timeFromDelayedShore R τ)) ∧
      (∀ τ, recoveredPhiShore R τ = -deriv (recoveredPsiShore R) τ) := by
  have hC2 : ContDiff ℝ 2 R := contDiff_iff_contDiffAt.mpr fun t ↦
    (hR t (mem_univ t)).contDiffAt.of_le le_top
  rcases bijective_tauFromRunup_of_coercive hC2 hcoerc with ⟨_, hbij, hjac⟩
  exact ⟨hbij,
    analyticOnNhd_timeFromDelayedShore hR hbij hjac,
    analyticOnNhd_recoveredPsiShore hR hbij hjac,
    analyticOnNhd_recoveredPhiShore hR hbij hjac,
    timeFromDelayedShore_eq_add_recoveredPhiShore hbij,
    recoveredPhiShore_eq_neg_deriv_recoveredPsiShore hR hbij hjac⟩

/-- Delayed hodograph time `τ` recovered from physical time `t` along the shoreline by inverting
`τ ↦ τ + φ_shore τ` (defaulting to `0` if `t` lies outside the range). -/
noncomputable def delayedShoreFromTime (φ_shore : ℝ → ℝ) (t : ℝ) : ℝ :=
  @dite ℝ (∃ τ, τ + φ_shore τ = t) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem delayedShoreFromTime_def (φ_shore : ℝ → ℝ) (t : ℝ) :
    delayedShoreFromTime φ_shore t =
      @dite ℝ (∃ τ, τ + φ_shore τ = t) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Physical shoreline vertical run-up `R(t) = ψ_shore(τ(t)) - φ_shore(τ(t))² / 2` constructed
from hodograph shoreline pressure `ψ_shore` and velocity `φ_shore`, where
`τ(t) = delayedShoreFromTime φ_shore t`. -/
noncomputable def runupFromShoreFields (ψ_shore φ_shore : ℝ → ℝ) (t : ℝ) : ℝ :=
  ψ_shore (delayedShoreFromTime φ_shore t) -
    (φ_shore (delayedShoreFromTime φ_shore t)) ^ 2 / 2

theorem runupFromShoreFields_def (ψ_shore φ_shore : ℝ → ℝ) (t : ℝ) :
    runupFromShoreFields ψ_shore φ_shore t =
      ψ_shore (delayedShoreFromTime φ_shore t) -
        (φ_shore (delayedShoreFromTime φ_shore t)) ^ 2 / 2 := rfl

/-- Forward real-analytic shoreline run-up theorem: if `ψ_shore` and `φ_shore` are globally
real-analytic on `ℝ`, satisfy `φ_shore τ = -deriv ψ_shore τ`, and obey the uniform non-breaking
bound `∃ δ > 0, ∀ τ, δ ≤ 1 + deriv φ_shore τ`, then `τ ↦ τ + φ_shore τ` is a real-analytic
bijection whose inverse `delayedShoreFromTime φ_shore` and induced run-up
`R = runupFromShoreFields ψ_shore φ_shore` are globally real-analytic and satisfy
`R'(t) = -φ_shore(τ(t))`, `tauFromRunup R t = τ(t)`, `recoveredPsiShore R τ = ψ_shore τ`,
`recoveredPhiShore R τ = φ_shore τ`, and `0 < 1 + R''(t)`. -/
theorem analyticRunup_of_hodographShoreFields {ψ_shore φ_shore : ℝ → ℝ}
    (hψ : AnalyticOnNhd ℝ ψ_shore Set.univ)
    (hφ : AnalyticOnNhd ℝ φ_shore Set.univ)
    (hrel : ∀ τ, φ_shore τ = -deriv ψ_shore τ)
    (hcoerc : ∃ δ > 0, ∀ τ, δ ≤ 1 + deriv φ_shore τ) :
    let τ_of_t := delayedShoreFromTime φ_shore
    let R := runupFromShoreFields ψ_shore φ_shore
    Function.Bijective (fun τ ↦ τ + φ_shore τ) ∧
      AnalyticOnNhd ℝ τ_of_t Set.univ ∧
      (∀ t, τ_of_t t + φ_shore (τ_of_t t) = t) ∧
      (∀ τ, τ_of_t (τ + φ_shore τ) = τ) ∧
      AnalyticOnNhd ℝ R Set.univ ∧
      (∀ t, deriv R t = -φ_shore (τ_of_t t)) ∧
      (∀ t, tauFromRunup R t = τ_of_t t) ∧
      Function.Bijective (tauFromRunup R) ∧
      (∀ τ, recoveredPsiShore R τ = ψ_shore τ) ∧
      (∀ τ, recoveredPhiShore R τ = φ_shore τ) ∧
      (∀ t, 0 < 1 + deriv (deriv R) t) := by
  intro τ_of_t R
  let T : ℝ → ℝ := fun τ ↦ τ + φ_shore τ
  have hT_anal : AnalyticOnNhd ℝ T Set.univ :=
    fun τ hτ ↦ analyticAt_id.add (hφ τ hτ)
  have hT_diff : Differentiable ℝ T :=
    fun τ ↦ (hT_anal τ (mem_univ τ)).differentiableAt
  have hT_deriv : ∀ τ, deriv T τ = 1 + deriv φ_shore τ := by
    intro τ
    exact ((hasDerivAt_id τ).fun_add (hφ τ (mem_univ τ)).differentiableAt.hasDerivAt).deriv
  rcases hcoerc with ⟨δ, hδ, hge⟩
  have hT_coerc : ∃ δ > 0, ∀ τ, δ ≤ deriv T τ :=
    ⟨δ, hδ, fun τ ↦ (hT_deriv τ).symm ▸ hge τ⟩
  rcases strictMono_and_bijective_of_deriv_ge_pos hT_diff hT_coerc with ⟨_, hT_bij⟩
  have hT_pos : ∀ τ, 0 < 1 + deriv φ_shore τ := fun τ ↦ lt_of_lt_of_le hδ (hge τ)
  have hT_ne : ∀ τ, deriv T τ ≠ 0 := fun τ ↦ (hT_deriv τ).symm ▸ (hT_pos τ).ne'
  have hτ_eq_surjInv : τ_of_t = Function.surjInv hT_bij.surjective := by
    funext t
    dsimp [τ_of_t, delayedShoreFromTime, Function.surjInv, T]
    split_ifs with h
    · rfl
    · exact False.elim (h (hT_bij.surjective t))
  have hτ_anal : AnalyticOnNhd ℝ τ_of_t Set.univ := by
    rw [hτ_eq_surjInv]
    exact analyticOnNhd_surjInv_of_bijective hT_anal hT_bij hT_ne
  have hτ_right : ∀ t, τ_of_t t + φ_shore (τ_of_t t) = t := by
    intro t
    change T (τ_of_t t) = t
    rw [hτ_eq_surjInv]
    exact Function.surjInv_eq hT_bij.surjective t
  have hτ_left : ∀ τ, τ_of_t (τ + φ_shore τ) = τ := by
    intro τ
    apply hT_bij.injective
    exact hτ_right (τ + φ_shore τ)
  have hτ_deriv : ∀ t, deriv τ_of_t t = (1 + deriv φ_shore (τ_of_t t))⁻¹ := by
    intro t
    have hd := deriv_surjInv_of_bijective hT_anal hT_bij hT_ne t
    rw [hτ_eq_surjInv, hd, ← hτ_eq_surjInv, hT_deriv]
  have hR_anal : AnalyticOnNhd ℝ R Set.univ := by
    intro t ht
    have hψ_comp : AnalyticAt ℝ (fun s ↦ ψ_shore (τ_of_t s)) t :=
      (hψ _ (mem_univ _)).comp (hτ_anal t ht)
    have hφ_comp : AnalyticAt ℝ (fun s ↦ φ_shore (τ_of_t s)) t :=
      (hφ _ (mem_univ _)).comp (hτ_anal t ht)
    have hsq : AnalyticAt ℝ (fun s ↦ (φ_shore (τ_of_t s)) ^ 2 / 2) t := by
      have hmul : AnalyticAt ℝ (fun s ↦ (1 / 2 : ℝ) * (φ_shore (τ_of_t s)) ^ 2) t :=
        analyticAt_const.mul (hφ_comp.pow 2)
      refine hmul.congr (Eventually.of_forall fun s ↦ ?_)
      ring
    exact hψ_comp.sub hsq
  have hR_deriv : ∀ t, deriv R t = -φ_shore (τ_of_t t) := by
    intro t
    have hd_τ := hτ_deriv t
    set τ := τ_of_t t
    have hτ_diff : DifferentiableAt ℝ τ_of_t t := (hτ_anal t (mem_univ t)).differentiableAt
    have hψ_diff : DifferentiableAt ℝ ψ_shore τ := (hψ τ (mem_univ τ)).differentiableAt
    have hφ_diff : DifferentiableAt ℝ φ_shore τ := (hφ τ (mem_univ τ)).differentiableAt
    have hd1 : HasDerivAt (fun s ↦ ψ_shore (τ_of_t s)) (deriv ψ_shore τ * deriv τ_of_t t) t :=
      hψ_diff.hasDerivAt.comp t hτ_diff.hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ (φ_shore (τ_of_t s)) ^ 2 / 2)
        (φ_shore τ * deriv φ_shore τ * deriv τ_of_t t) t := by
      have hcomp : HasDerivAt (fun s ↦ φ_shore (τ_of_t s)) (deriv φ_shore τ * deriv τ_of_t t) t :=
        hφ_diff.hasDerivAt.comp t hτ_diff.hasDerivAt
      have hpow := (hcomp.pow 2).div_const 2
      convert hpow using 1
      simp only [Nat.cast_ofNat]
      ring
    have hdR : deriv R t =
        (deriv ψ_shore τ - φ_shore τ * deriv φ_shore τ) * deriv τ_of_t t := by
      have hsub := (hd1.fun_sub hd2).deriv
      change deriv R t = _ at hsub
      rw [hsub]
      ring
    have hψ' : deriv ψ_shore τ = -φ_shore τ := by linarith [hrel τ]
    rw [hdR, hψ', hd_τ]
    have hne : 1 + deriv φ_shore τ ≠ 0 := (hT_pos τ).ne'
    field_simp [hne]
    ring
  have htau_eq : ∀ t, tauFromRunup R t = τ_of_t t := by
    intro t
    rw [tauFromRunup_def, hR_deriv t]
    linarith [hτ_right t]
  have htau_fun : tauFromRunup R = τ_of_t := funext htau_eq
  have htau_bij : Function.Bijective (tauFromRunup R) := by
    rw [htau_fun]
    refine ⟨fun t₁ t₂ h ↦ ?_, fun τ ↦ ⟨τ + φ_shore τ, hτ_left τ⟩⟩
    calc
      t₁ = τ_of_t t₁ + φ_shore (τ_of_t t₁) := (hτ_right t₁).symm
      _ = τ_of_t t₂ + φ_shore (τ_of_t t₂) := by rw [h]
      _ = t₂ := hτ_right t₂
  have htime_eq : ∀ τ, timeFromDelayedShore R τ = τ + φ_shore τ := by
    intro τ
    have hspec := (timeFromDelayedShore_spec htau_bij).2 (τ + φ_shore τ)
    rwa [htau_eq (τ + φ_shore τ), hτ_left τ] at hspec
  have hrec_psi : ∀ τ, recoveredPsiShore R τ = ψ_shore τ := by
    intro τ
    rw [recoveredPsiShore_def, htime_eq τ, psiShoreFromRunup_def]
    dsimp [R, runupFromShoreFields]
    change ψ_shore (τ_of_t (τ + φ_shore τ)) - (φ_shore (τ_of_t (τ + φ_shore τ))) ^ 2 / 2 +
        (deriv R (τ + φ_shore τ)) ^ 2 / 2 = ψ_shore τ
    rw [hR_deriv (τ + φ_shore τ), hτ_left τ]
    ring
  have hrec_phi : ∀ τ, recoveredPhiShore R τ = φ_shore τ := by
    intro τ
    rw [recoveredPhiShore_def, htime_eq τ, phiShoreFromRunup_def, hR_deriv (τ + φ_shore τ),
      hτ_left τ, neg_neg]
  have hjac_pos : ∀ t, 0 < 1 + deriv (deriv R) t := by
    intro t
    have hC2 : ContDiffAt ℝ 2 R t := (hR_anal t (mem_univ t)).contDiffAt.of_le le_top
    have hd : 1 + deriv (deriv R) t = deriv τ_of_t t := by
      rw [← deriv_tauFromRunup hC2, htau_fun]
    rw [hd, hτ_deriv t]
    exact inv_pos.mpr (hT_pos (τ_of_t t))
  exact ⟨hT_bij, hτ_anal, hτ_right, hτ_left, hR_anal, hR_deriv, htau_eq, htau_bij,
    hrec_psi, hrec_phi, hjac_pos⟩

/-- Finite sum of Gaussian pulses `R̄(t) = ∑ j ∈ s, a_j exp(-b_j (t - c_j)²)` used for analytic
approximation of discrete shoreline run-up measurements. -/
noncomputable def gaussianPulseSum {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ s, a j * Real.exp (-b j * (t - c j) ^ 2)

theorem gaussianPulseSum_def {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (t : ℝ) :
    gaussianPulseSum s a b c t = ∑ j ∈ s, a j * Real.exp (-b j * (t - c j) ^ 2) := rfl

/-- Empty Gaussian-pulse sum vanishes identically. -/
@[simp, grind =]
theorem gaussianPulseSum_empty {ι : Type*} (a b c : ι → ℝ) (t : ℝ) :
    gaussianPulseSum (∅ : Finset ι) a b c t = 0 := by
  simp [gaussianPulseSum_def]

/-- Single-term Gaussian-pulse sum evaluates to `a j * exp(-b j * (t - c j)²)`. -/
@[simp, grind =]
theorem gaussianPulseSum_singleton {ι : Type*} (j : ι) (a b c : ι → ℝ) (t : ℝ) :
    gaussianPulseSum ({j} : Finset ι) a b c t = a j * Real.exp (-b j * (t - c j) ^ 2) := by
  simp [gaussianPulseSum_def]

private lemma analyticAt_single_gaussianPulse (a b c t : ℝ) :
    AnalyticAt ℝ (fun s ↦ a * Real.exp (-b * (s - c) ^ 2)) t := by
  have hexp_arg : AnalyticAt ℝ (fun s ↦ -b * (s - c) ^ 2) t :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow 2)
  exact analyticAt_const.mul (analyticAt_rexp.comp hexp_arg)

/-- Pointwise real-analyticity of any finite sum of Gaussian pulses `gaussianPulseSum s a b c`. -/
theorem analyticAt_gaussianPulseSum {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (t : ℝ) :
    AnalyticAt ℝ (gaussianPulseSum s a b c) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : gaussianPulseSum (∅ : Finset ι) a b c = fun _ ↦ 0 :=
      funext (gaussianPulseSum_empty a b c)
    rw [heq]
    exact analyticAt_const
  | @insert j s' hj ih =>
    have heq : gaussianPulseSum (insert j s') a b c =
        fun u ↦ a j * Real.exp (-b j * (u - c j) ^ 2) + gaussianPulseSum s' a b c u := by
      funext u
      simp [gaussianPulseSum_def, Finset.sum_insert hj]
    rw [heq]
    exact (analyticAt_single_gaussianPulse (a j) (b j) (c j) t).add ih

/-- Global real-analyticity on `ℝ` of any finite sum of Gaussian pulses
`gaussianPulseSum s a b c`. -/
theorem analyticOnNhd_gaussianPulseSum {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) :
    AnalyticOnNhd ℝ (gaussianPulseSum s a b c) Set.univ :=
  fun t _ ↦ analyticAt_gaussianPulseSum s a b c t

end RealAnalyticShorelineInversion

/-! ### Exact Physical Initial-Condition Recovery and Curve-Residual Minimization -/

section PhysicalInitialRecovery

/-- Absolute residual `|τ + φ(σ, τ)|` whose zeros define the hodograph initial curve
`γ(σ) = -φ(σ, γ(σ))` corresponding to physical time `t = 0`. -/
def initialCurveResidual (φ : ℝ → ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  |τ + φ σ τ|

theorem initialCurveResidual_def (φ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    initialCurveResidual φ σ τ = |τ + φ σ τ| := rfl

/-- Non-negativity of the hodograph initial-curve residual `|τ + φ(σ, τ)|`. -/
theorem initialCurveResidual_nonneg (φ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    0 ≤ initialCurveResidual φ σ τ :=
  abs_nonneg (τ + φ σ τ)

/-- The initial-curve residual `|τ + φ(σ, τ)|` vanishes if and only if `τ = -φ(σ, τ)`. -/
@[simp, grind =]
theorem initialCurveResidual_eq_zero_iff (φ : ℝ → ℝ → ℝ) (σ τ : ℝ) :
    initialCurveResidual φ σ τ = 0 ↔ τ = -φ σ τ := by
  rw [initialCurveResidual_def, abs_eq_zero, add_eq_zero_iff_eq_neg]

/-- When `τ ↦ τ + φ(σ, τ)` is injective and `τ₀ = -φ(σ, τ₀)`, `τ₀` is the unique global minimizer
of `initialCurveResidual φ σ` over `ℝ`. -/
theorem initialCurveResidual_minimizer_iff_of_injective {φ : ℝ → ℝ → ℝ} {σ τ₀ τ : ℝ}
    (hinj : Function.Injective (fun τ' ↦ τ' + φ σ τ'))
    (hτ₀ : τ₀ = -φ σ τ₀) :
    (∀ τ', initialCurveResidual φ σ τ ≤ initialCurveResidual φ σ τ') ↔ τ = τ₀ := by
  have hzero : initialCurveResidual φ σ τ₀ = 0 :=
    (initialCurveResidual_eq_zero_iff φ σ τ₀).mpr hτ₀
  constructor
  · intro hmin
    have hle : initialCurveResidual φ σ τ ≤ 0 := hzero ▸ hmin τ₀
    have heq0 : initialCurveResidual φ σ τ = 0 :=
      le_antisymm hle (initialCurveResidual_nonneg φ σ τ)
    have hτ : τ = -φ σ τ := (initialCurveResidual_eq_zero_iff φ σ τ).mp heq0
    apply hinj
    dsimp
    linarith
  · rintro rfl τ'
    rw [hzero]
    exact initialCurveResidual_nonneg φ σ τ'

/-- Local real-analytic existence of the hodograph initial curve `γ(σ) = -φ(σ, γ(σ))` near a
root `(σ₀, τ₀)` whenever `Function.uncurry φ` is real-analytic at `(σ₀, τ₀)` and
`1 + ∂_τ φ(σ₀, τ₀) ≠ 0`. -/
theorem exists_analyticAt_initialCurve_of_deriv_ne_zero {φ : ℝ → ℝ → ℝ} {σ₀ τ₀ : ℝ}
    (hφ : AnalyticAt ℝ (Function.uncurry φ) (σ₀, τ₀))
    (hτ₀ : τ₀ = -φ σ₀ τ₀)
    (hderiv : 1 + deriv (fun τ' ↦ φ σ₀ τ') τ₀ ≠ 0) :
    ∃ γ : ℝ → ℝ, AnalyticAt ℝ γ σ₀ ∧ γ σ₀ = τ₀ ∧ ∀ᶠ σ in 𝓝 σ₀, γ σ = -φ σ (γ σ) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.2 + Function.uncurry φ p
  have hF_anal : AnalyticAt ℝ F (σ₀, τ₀) := analyticAt_snd.add hφ
  have hF_zero : F (σ₀, τ₀) = 0 := by
    dsimp [F]
    linarith
  have hφ_slice_diff : DifferentiableAt ℝ (fun τ' ↦ φ σ₀ τ') τ₀ :=
    (hφ.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hF_deriv : deriv (fun τ' ↦ F (σ₀, τ')) τ₀ ≠ 0 := by
    have hd : deriv (fun τ' ↦ τ' + φ σ₀ τ') τ₀ = 1 + deriv (fun τ' ↦ φ σ₀ τ') τ₀ :=
      ((hasDerivAt_id τ₀).add hφ_slice_diff.hasDerivAt).deriv
    simpa [F, hd] using hderiv
  obtain ⟨γ, hγ_anal, hγ_pt, hγ_eq, _⟩ :=
    hF_anal.exists_analyticAt_eventually_eq_zero_iff hF_zero hF_deriv
  refine ⟨γ, hγ_anal, hγ_pt, hγ_eq.mono fun σ hσ ↦ ?_⟩
  dsimp [F] at hσ
  linarith

/-- Local real-analytic existence of the hodograph initial curve `γ(σ) = -φ(σ, γ(σ))` at a wet
hodograph point `(σ₀, τ₀)` (`0 < m`, `0 ≤ σ₀`) whenever `(ψ, φ)` satisfies the linear hyperbolic
hodograph system and has positive inverse Carrier–Greenspan Jacobian. -/
theorem exists_analyticAt_initialCurve_of_hodograph {m : ℝ} (hm : 0 < m)
    {ψ φ : ℝ → ℝ → ℝ} {σ₀ τ₀ : ℝ} (hσ₀ : 0 ≤ σ₀)
    (hφ : AnalyticAt ℝ (Function.uncurry φ) (σ₀, τ₀))
    (hτ₀ : τ₀ = -φ σ₀ τ₀)
    (hhyp : SatisfiesHodographSystemAt m ψ φ σ₀ τ₀)
    (hjac : 0 < cgtInverseJacobian ψ φ σ₀ τ₀) :
    ∃ γ : ℝ → ℝ, AnalyticAt ℝ γ σ₀ ∧ γ σ₀ = τ₀ ∧ ∀ᶠ σ in 𝓝 σ₀, γ σ = -φ σ (γ σ) :=
  exists_analyticAt_initialCurve_of_deriv_ne_zero hφ hτ₀
    (one_add_deriv_tau_ne_zero_of_cgtInverseJacobian_pos hm hσ₀ hhyp hjac)

/-- Hodograph initial curve `γ(σ)` solving `γ(σ) = -φ(σ, γ(σ))` (defaulting to `0` if no root
exists at `σ`). -/
noncomputable def initialCurve (φ : ℝ → ℝ → ℝ) (σ : ℝ) : ℝ :=
  @dite ℝ (∃ τ, τ = -φ σ τ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem initialCurve_def (φ : ℝ → ℝ → ℝ) (σ : ℝ) :
    initialCurve φ σ =
      @dite ℝ (∃ τ, τ = -φ σ τ) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Whenever a solution to `τ = -φ(σ, τ)` exists, `initialCurve φ σ` satisfies
`initialCurve φ σ = -φ(σ, initialCurve φ σ)`. -/
theorem initialCurve_eq_neg_phi_of_exists {φ : ℝ → ℝ → ℝ} {σ : ℝ}
    (h : ∃ τ, τ = -φ σ τ) :
    initialCurve φ σ = -φ σ (initialCurve φ σ) := by
  classical
  rw [initialCurve_def]
  have hd : @dite ℝ (∃ τ, τ = -φ σ τ) (Classical.propDecidable _)
      (fun h' ↦ Classical.choose h') (fun _ ↦ 0) = Classical.choose h := by
    split_ifs
    rfl
  rw [hd]
  exact Classical.choose_spec h

/-- When `τ ↦ τ + φ(σ, τ)` is injective, any root `τ = -φ(σ, τ)` equals `initialCurve φ σ`. -/
theorem initialCurve_eq_of_injective {φ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hinj : Function.Injective (fun τ' ↦ τ' + φ σ τ'))
    (hτ : τ = -φ σ τ) :
    initialCurve φ σ = τ := by
  have hspec := initialCurve_eq_neg_phi_of_exists ⟨τ, hτ⟩
  apply hinj
  dsimp
  linarith

/-- Global existence and uniqueness of a root `τ = -φ(σ, τ)` when `τ ↦ φ(σ, τ)` is differentiable
and satisfies the uniform non-breaking bound `∃ δ > 0, ∀ τ, δ ≤ 1 + ∂_τ φ(σ, τ)`. -/
theorem existsUnique_initialCurve {φ : ℝ → ℝ → ℝ} {σ : ℝ}
    (hφ : Differentiable ℝ (fun τ ↦ φ σ τ))
    (hcoerc : ∃ δ > 0, ∀ τ, δ ≤ 1 + deriv (fun τ' ↦ φ σ τ') τ) :
    ∃! τ : ℝ, τ = -φ σ τ := by
  let g : ℝ → ℝ := fun τ ↦ τ + φ σ τ
  have hg_diff : Differentiable ℝ g := differentiable_id.add hφ
  have hg_deriv : ∀ τ, deriv g τ = 1 + deriv (fun τ' ↦ φ σ τ') τ := fun τ ↦
    ((hasDerivAt_id τ).add (hφ τ).hasDerivAt).deriv
  rcases hcoerc with ⟨δ, hδ, hge⟩
  have hg_coerc : ∃ δ > 0, ∀ τ, δ ≤ deriv g τ :=
    ⟨δ, hδ, fun τ ↦ (hg_deriv τ).symm ▸ hge τ⟩
  rcases strictMono_and_bijective_of_deriv_ge_pos hg_diff hg_coerc with ⟨_, hg_bij⟩
  obtain ⟨τ₀, hτ₀⟩ := hg_bij.surjective 0
  refine ⟨τ₀, ?_, fun τ hτ ↦ hg_bij.injective ?_⟩
  · dsimp [g] at hτ₀
    linarith
  · dsimp [g] at hτ₀ ⊢
    linarith

/-- Global fixed-point specification `initialCurve φ σ = -φ(σ, initialCurve φ σ)` under
differentiability and uniform non-breaking coercivity in `τ`. -/
theorem initialCurve_spec {φ : ℝ → ℝ → ℝ} {σ : ℝ}
    (hφ : Differentiable ℝ (fun τ ↦ φ σ τ))
    (hcoerc : ∃ δ > 0, ∀ τ, δ ≤ 1 + deriv (fun τ' ↦ φ σ τ') τ) :
    initialCurve φ σ = -φ σ (initialCurve φ σ) := by
  obtain ⟨τ, hτ, _⟩ := existsUnique_initialCurve hφ hcoerc
  exact initialCurve_eq_neg_phi_of_exists ⟨τ, hτ⟩

/-- Global uniqueness characterization `τ = -φ(σ, τ) ↔ τ = initialCurve φ σ` under
differentiability and uniform non-breaking coercivity in `τ`. -/
theorem initialCurve_unique {φ : ℝ → ℝ → ℝ} {σ : ℝ}
    (hφ : Differentiable ℝ (fun τ ↦ φ σ τ))
    (hcoerc : ∃ δ > 0, ∀ τ, δ ≤ 1 + deriv (fun τ' ↦ φ σ τ') τ) (τ : ℝ) :
    τ = -φ σ τ ↔ τ = initialCurve φ σ := by
  obtain ⟨τ₀, hτ₀, huniq⟩ := existsUnique_initialCurve hφ hcoerc
  have hic := initialCurve_spec hφ hcoerc
  have hic_eq : initialCurve φ σ = τ₀ := huniq _ hic
  exact ⟨fun h ↦ (huniq τ h).trans hic_eq.symm, fun h ↦ h ▸ hic⟩

/-- Global real-analyticity of `initialCurve φ` when `Function.uncurry φ` is real-analytic on
`ℝ × ℝ` and each `τ`-slice satisfies the uniform non-breaking bound. -/
theorem analyticOnNhd_initialCurve {φ : ℝ → ℝ → ℝ}
    (hφ : AnalyticOnNhd ℝ (Function.uncurry φ) Set.univ)
    (hcoerc : ∀ σ, ∃ δ > 0, ∀ τ, δ ≤ 1 + deriv (fun τ' ↦ φ σ τ') τ) :
    AnalyticOnNhd ℝ (initialCurve φ) Set.univ := by
  have hslice_diff : ∀ σ, Differentiable ℝ (fun τ ↦ φ σ τ) := fun σ τ ↦
    ((hφ (σ, τ) (mem_univ _)).comp (analyticAt_const.prod analyticAt_id)).differentiableAt
  intro σ₀ _
  let τ₀ := initialCurve φ σ₀
  have hτ₀ : τ₀ = -φ σ₀ τ₀ := initialCurve_spec (hslice_diff σ₀) (hcoerc σ₀)
  rcases hcoerc σ₀ with ⟨δ, hδ, hge⟩
  have hne : 1 + deriv (fun τ' ↦ φ σ₀ τ') τ₀ ≠ 0 := (lt_of_lt_of_le hδ (hge τ₀)).ne'
  obtain ⟨γ, hγ_anal, _, hγ_eq⟩ :=
    exists_analyticAt_initialCurve_of_deriv_ne_zero (hφ (σ₀, τ₀) (mem_univ _)) hτ₀ hne
  refine hγ_anal.congr (hγ_eq.mono fun σ hσ ↦ ?_)
  exact (initialCurve_unique (hslice_diff σ) (hcoerc σ) (γ σ)).mp hσ

/-- Physical spatial coordinate `x = σ - ψ(σ, γ(σ)) + φ(σ, γ(σ))² / 2` recovered along a
hodograph curve `γ`. -/
noncomputable def recoveredInitialX (ψ φ : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (σ : ℝ) : ℝ :=
  σ - ψ σ (γ σ) + (φ σ (γ σ)) ^ 2 / 2

theorem recoveredInitialX_def (ψ φ : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (σ : ℝ) :
    recoveredInitialX ψ φ γ σ = σ - ψ σ (γ σ) + (φ σ (γ σ)) ^ 2 / 2 := rfl

/-- Physical initial water displacement `η₀(x) = ψ(σ, γ(σ)) - φ(σ, γ(σ))² / 2` recovered along a
hodograph curve `γ`. -/
noncomputable def recoveredInitialEta (ψ φ : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ψ σ (γ σ) - (φ σ (γ σ)) ^ 2 / 2

theorem recoveredInitialEta_def (ψ φ : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (σ : ℝ) :
    recoveredInitialEta ψ φ γ σ = ψ σ (γ σ) - (φ σ (γ σ)) ^ 2 / 2 := rfl

/-- Physical initial flow velocity `u₀(x) = φ(σ, γ(σ))` recovered along a hodograph curve `γ`. -/
def recoveredInitialU (φ : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (σ : ℝ) : ℝ :=
  φ σ (γ σ)

theorem recoveredInitialU_def (φ : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (σ : ℝ) :
    recoveredInitialU φ γ σ = φ σ (γ σ) := rfl

/-- Sum of recovered physical position `x` and initial displacement `η₀` equals total height `σ`. -/
@[simp, grind =]
theorem recoveredInitialX_add_recoveredInitialEta (ψ φ : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (σ : ℝ) :
    recoveredInitialX ψ φ γ σ + recoveredInitialEta ψ φ γ σ = σ := by
  rw [recoveredInitialX_def, recoveredInitialEta_def]
  ring

/-- Along any curve satisfying `γ(σ) = -φ(σ, γ(σ))`, the inverse Carrier–Greenspan map sends
`(σ, γ(σ))` to `(recoveredInitialX ψ φ γ σ, 0)` on the physical initial slice `t = 0`. -/
theorem cgtInverse_on_initialCurve {ψ φ : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {σ : ℝ}
    (hγ : γ σ = -φ σ (γ σ)) :
    cgtInverse ψ φ (σ, γ σ) = (recoveredInitialX ψ φ γ σ, 0) := by
  ext
  · simp only [cgtInverse_fst, recoveredInitialX_def]
  · simp only [cgtInverse_snd]
    linarith

/-- Exact recovery and uniqueness of physical initial data `(x, η₀(x), u₀(x))` from hodograph
fields `(ψ, φ)` along `initialCurve φ` whenever `(ψ, φ)` matches the Carrier–Greenspan values of
`(η₀, u₀)` at `t = 0` and `τ ↦ τ + φ(σ, τ)` is injective for every `σ ∈ (x ↦ x + η₀ x) '' X₀`. -/
theorem recover_initialConditions_of_hodograph_link
    {ψ φ : ℝ → ℝ → ℝ} {η₀ u₀ : ℝ → ℝ} {X₀ : Set ℝ}
    (hlink : ∀ x ∈ X₀, φ (x + η₀ x) (-u₀ x) = u₀ x ∧
      ψ (x + η₀ x) (-u₀ x) = η₀ x + (u₀ x) ^ 2 / 2)
    (hinj : ∀ σ ∈ (fun x ↦ x + η₀ x) '' X₀, Function.Injective (fun τ ↦ τ + φ σ τ))
    {x : ℝ} (hx : x ∈ X₀) :
    let σ := x + η₀ x
    initialCurve φ σ = -u₀ x ∧
      recoveredInitialX ψ φ (initialCurve φ) σ = x ∧
      recoveredInitialEta ψ φ (initialCurve φ) σ = η₀ x ∧
      recoveredInitialU φ (initialCurve φ) σ = u₀ x := by
  intro σ
  rcases hlink x hx with ⟨hφ_val, hψ_val⟩
  have hσ_mem : σ ∈ (fun x' ↦ x' + η₀ x') '' X₀ := ⟨x, hx, rfl⟩
  have hroot : -u₀ x = -φ σ (-u₀ x) := by
    dsimp [σ]
    rw [hφ_val]
  have hγ : initialCurve φ σ = -u₀ x :=
    initialCurve_eq_of_injective (hinj σ hσ_mem) hroot
  refine ⟨hγ, ?_, ?_, ?_⟩
  · rw [recoveredInitialX_def, hγ]
    dsimp [σ]
    rw [hψ_val, hφ_val]
    ring
  · rw [recoveredInitialEta_def, hγ]
    dsimp [σ]
    rw [hψ_val, hφ_val]
    ring
  · rw [recoveredInitialU_def, hγ]
    exact hφ_val

/-- Exact recovery of physical initial conditions `(x, η₀(x), u₀(x))` for a physical shallow-water
state `(η, u)` satisfying `SatisfiesInitialConditionsOn η u η₀ u₀ X₀` and linked to `(ψ, φ)` at
`t = 0` via `cgtForward` and `psiFromPhys`. -/
theorem recover_initialConditions_of_cgtForward
    {η u ψ φ : ℝ → ℝ → ℝ} {η₀ u₀ : ℝ → ℝ} {X₀ : Set ℝ}
    (hic : SatisfiesInitialConditionsOn η u η₀ u₀ X₀)
    (hlink : ∀ x ∈ X₀,
      φ (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = u x 0 ∧
        ψ (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = psiFromPhys η u x 0)
    (hinj : ∀ σ ∈ (fun x ↦ x + η₀ x) '' X₀, Function.Injective (fun τ ↦ τ + φ σ τ))
    {x : ℝ} (hx : x ∈ X₀) :
    let σ := x + η₀ x
    initialCurve φ σ = -u₀ x ∧
      recoveredInitialX ψ φ (initialCurve φ) σ = x ∧
      recoveredInitialEta ψ φ (initialCurve φ) σ = η₀ x ∧
      recoveredInitialU φ (initialCurve φ) σ = u₀ x := by
  refine recover_initialConditions_of_hodograph_link (fun y hy ↦ ?_) hinj hx
  rcases hic y hy with ⟨hu0, hη0⟩
  rcases hlink y hy with ⟨hφ0, hψ0⟩
  simp only [cgtForward_fst, cgtForward_snd, zero_sub, psiFromPhys_def, hu0, hη0] at hφ0 hψ0
  exact ⟨hφ0, hψ0⟩

/-- Exact physical initial-condition recovery with `τ`-injectivity discharged automatically from
differentiability in `τ` and non-breaking positivity `0 < 1 + ∂_τ φ(σ, τ)`. -/
theorem recover_initialConditions_of_deriv_pos
    {η u ψ φ : ℝ → ℝ → ℝ} {η₀ u₀ : ℝ → ℝ} {X₀ : Set ℝ}
    (hic : SatisfiesInitialConditionsOn η u η₀ u₀ X₀)
    (hlink : ∀ x ∈ X₀,
      φ (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = u x 0 ∧
        ψ (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = psiFromPhys η u x 0)
    (hφ_diff : ∀ σ ∈ (fun x ↦ x + η₀ x) '' X₀, Differentiable ℝ (fun τ ↦ φ σ τ))
    (hderiv : ∀ σ ∈ (fun x ↦ x + η₀ x) '' X₀, ∀ τ, 0 < 1 + deriv (fun τ' ↦ φ σ τ') τ)
    {x : ℝ} (hx : x ∈ X₀) :
    let σ := x + η₀ x
    initialCurve φ σ = -u₀ x ∧
      recoveredInitialX ψ φ (initialCurve φ) σ = x ∧
      recoveredInitialEta ψ φ (initialCurve φ) σ = η₀ x ∧
      recoveredInitialU φ (initialCurve φ) σ = u₀ x := by
  refine recover_initialConditions_of_cgtForward hic hlink (fun σ hσ ↦ ?_) hx
  refine (strictMono_of_deriv_pos fun τ ↦ ?_).injective
  rw [((hasDerivAt_id' τ).fun_add (hφ_diff σ hσ τ).hasDerivAt).deriv]
  exact hderiv σ hσ τ

end PhysicalInitialRecovery

/-! ### Analytical Verification Benchmark Profiles and Shoreward Riemann-Invariant Velocity -/

section VerificationBenchmarks

/-- Gaussian pulse benchmark initial displacement
`η₀(x) = (5 / 100000) * exp(-3 * (x - 3)²)`. -/
noncomputable def gaussianInitialEta (x : ℝ) : ℝ :=
  (5 / 100000 : ℝ) * Real.exp (-3 * (x - 3) ^ 2)

theorem gaussianInitialEta_def (x : ℝ) :
    gaussianInitialEta x = (5 / 100000 : ℝ) * Real.exp (-3 * (x - 3) ^ 2) := rfl

/-- Soliton benchmark initial displacement
`η₀(x) = (5 / 100000) * sech²(2x - 6) = (5 / 100000) * (cosh(2x - 6))⁻¹ ^ 2`. -/
noncomputable def solitonInitialEta (x : ℝ) : ℝ :=
  (5 / 100000 : ℝ) * (Real.cosh (2 * x - 6))⁻¹ ^ 2

theorem solitonInitialEta_def (x : ℝ) :
    solitonInitialEta x = (5 / 100000 : ℝ) * (Real.cosh (2 * x - 6))⁻¹ ^ 2 := rfl

/-- Sign-changing N-wave benchmark initial displacement
`η₀(x) = (5 / 100000) * exp(-3 * (x - 3)²) - (25 / 1000000) * exp(-2 * (x - 4)²)`. -/
noncomputable def nWaveInitialEta (x : ℝ) : ℝ :=
  (5 / 100000 : ℝ) * Real.exp (-3 * (x - 3) ^ 2) -
    (25 / 1000000 : ℝ) * Real.exp (-2 * (x - 4) ^ 2)

theorem nWaveInitialEta_def (x : ℝ) :
    nWaveInitialEta x =
      (5 / 100000 : ℝ) * Real.exp (-3 * (x - 3) ^ 2) -
        (25 / 1000000 : ℝ) * Real.exp (-2 * (x - 4) ^ 2) := rfl

/-- Shoreward initial flow velocity
`u₀(x) = -2 * √((m + 1) / m) * (√(η₀(x) + x) - √x)` associated with an initial displacement
profile `η₀` in a parabolic bay of exponent `m`. -/
noncomputable def shorewardInitialVelocity (m : ℝ) (η₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -2 * Real.sqrt ((m + 1) / m) * (Real.sqrt (η₀ x + x) - Real.sqrt x)

theorem shorewardInitialVelocity_def (m : ℝ) (η₀ : ℝ → ℝ) (x : ℝ) :
    shorewardInitialVelocity m η₀ x =
      -2 * Real.sqrt ((m + 1) / m) * (Real.sqrt (η₀ x + x) - Real.sqrt x) := rfl

/-- Strict positivity of the Gaussian pulse initial displacement `gaussianInitialEta x > 0` for all
`x : ℝ` (sign-constant positive wave). -/
theorem gaussianInitialEta_pos (x : ℝ) : 0 < gaussianInitialEta x := by
  rw [gaussianInitialEta_def]
  positivity

/-- Strict positivity of the soliton initial displacement `solitonInitialEta x > 0` for all
`x : ℝ` (sign-constant positive wave). -/
theorem solitonInitialEta_pos (x : ℝ) : 0 < solitonInitialEta x := by
  rw [solitonInitialEta_def]
  have hcosh : 0 < Real.cosh (2 * x - 6) := Real.cosh_pos (2 * x - 6)
  positivity

/-- Positive crest of the N-wave benchmark displacement at `x = 3`:
`0 < nWaveInitialEta 3`. -/
theorem nWaveInitialEta_three_pos : 0 < nWaveInitialEta 3 := by
  rw [nWaveInitialEta_def]
  have h1 : (-3 : ℝ) * (3 - 3) ^ 2 = 0 := by ring
  have h2 : (-2 : ℝ) * (3 - 4) ^ 2 = -2 := by ring
  rw [h1, h2, Real.exp_zero]
  have hexp : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

/-- Negative trough of the N-wave benchmark displacement at `x = 6`:
`nWaveInitialEta 6 < 0`. -/
theorem nWaveInitialEta_six_neg : nWaveInitialEta 6 < 0 := by
  rw [nWaveInitialEta_def]
  have h1 : (-3 : ℝ) * (6 - 3) ^ 2 = -27 := by ring
  have h2 : (-2 : ℝ) * (6 - 4) ^ 2 = -27 + 19 := by ring
  rw [h1, h2, Real.exp_add]
  have he27 : 0 < Real.exp (-27) := Real.exp_pos (-27)
  have he19 : (20 : ℝ) ≤ Real.exp 19 := by
    linarith [Real.add_one_le_exp (19 : ℝ)]
  nlinarith

/-- Strictly positive total water depth `gaussianInitialEta x + x > 0` across the entire wet
half-line `0 ≤ x`. -/
theorem gaussianInitialEta_add_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < gaussianInitialEta x + x := by
  linarith [gaussianInitialEta_pos x]

/-- Strictly positive total water depth `solitonInitialEta x + x > 0` across the entire wet
half-line `0 ≤ x`. -/
theorem solitonInitialEta_add_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < solitonInitialEta x + x := by
  linarith [solitonInitialEta_pos x]

/-- Strictly positive total water depth `nWaveInitialEta x + x > 0` across the entire wet
half-line `0 ≤ x`. -/
theorem nWaveInitialEta_add_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < nWaveInitialEta x + x := by
  rw [nWaveInitialEta_def]
  by_cases hx1 : x ≤ 1
  · have hexp_lt : Real.exp (-2 * (x - 4) ^ 2) < Real.exp (-3 * (x - 3) ^ 2) := by
      apply Real.exp_lt_exp.mpr
      have hdiff : (-3 * (x - 3) ^ 2) - (-2 * (x - 4) ^ 2) = 6 - (x - 1) ^ 2 := by ring
      have hsq : (x - 1) ^ 2 ≤ 1 := by nlinarith
      linarith
    have he_pos : 0 < Real.exp (-2 * (x - 4) ^ 2) := Real.exp_pos _
    linarith
  · push Not at hx1
    have he1 : 0 < Real.exp (-3 * (x - 3) ^ 2) := Real.exp_pos _
    have he2 : Real.exp (-2 * (x - 4) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 4)])
    linarith

/-- Global real-analyticity of the Gaussian benchmark initial displacement `gaussianInitialEta`. -/
theorem analyticOnNhd_gaussianInitialEta :
    AnalyticOnNhd ℝ gaussianInitialEta Set.univ := by
  have heq : gaussianInitialEta =
      gaussianPulseSum ({0} : Finset ℕ) (fun _ ↦ 5 / 100000) (fun _ ↦ 3) (fun _ ↦ 3) := by
    funext x
    simp [gaussianInitialEta_def]
  rw [heq]
  exact analyticOnNhd_gaussianPulseSum _ _ _ _

/-- Global real-analyticity of the soliton benchmark initial displacement `solitonInitialEta`. -/
theorem analyticOnNhd_solitonInitialEta :
    AnalyticOnNhd ℝ solitonInitialEta Set.univ := by
  intro x _
  have hlin : AnalyticAt ℝ (fun y ↦ 2 * y - 6) x :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  have hcosh_eq : (fun y ↦ Real.cosh (2 * y - 6)) =
      fun y ↦ (1 / 2 : ℝ) * (Real.exp (2 * y - 6) + Real.exp (-(2 * y - 6))) := by
    funext y
    rw [Real.cosh_eq]
    ring
  have hcosh_anal : AnalyticAt ℝ (fun y ↦ Real.cosh (2 * y - 6)) x := by
    rw [hcosh_eq]
    exact analyticAt_const.mul ((analyticAt_rexp.comp hlin).add (analyticAt_rexp.comp hlin.neg))
  exact analyticAt_const.mul ((hcosh_anal.inv (Real.cosh_pos _).ne').pow 2)

/-- Global real-analyticity of the N-wave benchmark initial displacement `nWaveInitialEta`. -/
theorem analyticOnNhd_nWaveInitialEta :
    AnalyticOnNhd ℝ nWaveInitialEta Set.univ := by
  intro x _
  have h1 := analyticAt_single_gaussianPulse (5 / 100000) 3 3 x
  have h2 := analyticAt_single_gaussianPulse (25 / 1000000) 2 4 x
  exact h1.sub h2

/-- Strict shoreward sign `shorewardInitialVelocity m η₀ x < 0` whenever `m > 0`, `x ≥ 0`, and
`η₀ x > 0` (holding across `[0, ∞)` for both the Gaussian and soliton benchmark profiles). -/
theorem shorewardInitialVelocity_neg {m : ℝ} (hm : 0 < m) {η₀ : ℝ → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hη : 0 < η₀ x) :
    shorewardInitialVelocity m η₀ x < 0 := by
  rw [shorewardInitialVelocity_def]
  have hsqrt_lt : Real.sqrt x < Real.sqrt (η₀ x + x) :=
    Real.sqrt_lt_sqrt hx (by linarith)
  have hfac : 0 < Real.sqrt ((m + 1) / m) :=
    Real.sqrt_pos.mpr (by positivity)
  nlinarith

/-- Strict shoreward sign `shorewardInitialVelocity m gaussianInitialEta x < 0` on `0 ≤ x` for
`m > 0`. -/
theorem shorewardInitialVelocity_gaussian_neg {m : ℝ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    shorewardInitialVelocity m gaussianInitialEta x < 0 :=
  shorewardInitialVelocity_neg hm hx (gaussianInitialEta_pos x)

/-- Strict shoreward sign `shorewardInitialVelocity m solitonInitialEta x < 0` on `0 ≤ x` for
`m > 0`. -/
theorem shorewardInitialVelocity_soliton_neg {m : ℝ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    shorewardInitialVelocity m solitonInitialEta x < 0 :=
  shorewardInitialVelocity_neg hm hx (solitonInitialEta_pos x)

/-- Strictly seaward sign `0 < shorewardInitialVelocity m η₀ x` at any point where `η₀ x < 0` and
total water depth `η₀ x + x ≥ 0` (occurring in the N-wave trough). -/
theorem shorewardInitialVelocity_pos_of_neg {m : ℝ} (hm : 0 < m) {η₀ : ℝ → ℝ} {x : ℝ}
    (hdepth : 0 ≤ η₀ x + x) (hη : η₀ x < 0) :
    0 < shorewardInitialVelocity m η₀ x := by
  rw [shorewardInitialVelocity_def]
  have hsqrt_lt : Real.sqrt (η₀ x + x) < Real.sqrt x :=
    Real.sqrt_lt_sqrt hdepth (by linarith)
  have hfac : 0 < Real.sqrt ((m + 1) / m) :=
    Real.sqrt_pos.mpr (by positivity)
  nlinarith

/-- Riemann-invariant identity for the shoreward initial velocity: for `m > 0`,
`u₀(x) + (2 / ω) * √(η₀(x) + x) = (2 / ω) * √x`, where `ω = bayFreq m = √(m / (m + 1))`. -/
theorem shorewardInitialVelocity_riemann_invariant {m : ℝ} (hm : 0 < m)
    (η₀ : ℝ → ℝ) (x : ℝ) :
    shorewardInitialVelocity m η₀ x + (2 / bayFreq m) * Real.sqrt (η₀ x + x) =
      (2 / bayFreq m) * Real.sqrt x := by
  rw [shorewardInitialVelocity_def]
  have hω_pos : 0 < bayFreq m := bayFreq_pos hm
  have hprod : Real.sqrt ((m + 1) / m) * bayFreq m = 1 := by
    rw [bayFreq_def, ← Real.sqrt_mul (by positivity)]
    have hmul : (m + 1) / m * (m / (m + 1)) = 1 := by field_simp [hm.ne']
    rw [hmul, Real.sqrt_one]
  have hinv : Real.sqrt ((m + 1) / m) = (bayFreq m)⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod
  rw [hinv]
  field_simp [hω_pos.ne']
  ring

end VerificationBenchmarks

end Papers.arxiv_2502_07793
