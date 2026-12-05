module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isidora Rapajić, Srboljub Simić, Endre
   Süli, "Modelling Capillary Rise with a Slip Boundary Condition: Well-posedness and Long-time
   Dynamics of Solutions to Washburn's Equation", arXiv:2502.14312,
   https://arxiv.org/abs/2502.14312, DOI: https://doi.org/10.1016/j.physd.2025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Dynamics.Hyperbolic.FlowLinearization
public import Papers.arxiv_2502_14312.WellPosedness

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Stability and Long-Time Convergence for Washburn's Equation with Slip

Phase-plane stability, spectral linearization, local Hartman–Grobman conjugacy, Lyapunov basin
characterization, LaSalle global asymptotic stability, and global convergence to equilibrium for
Washburn's capillary rise equation with wall slip (`arXiv:2502.14312`, Section 5):

1. **Autonomous phase-plane system and linearization (`eq::sistem_U`, `eq::critical_U`,
   `eq::sistem_Ulinear`)**: state space `washburnOmega = {(u, v) | 0 ≤ u}`, vector field
   `washburnVecField ω β`, uniqueness of `washburnEquilibrium = (1 / 2, 0)`, equivalence with
   `IsTransformedWashburnSol`, smoothness and Fréchet derivative `ODE.prodMatrixCLM
   (washburnLinMatrix ω β)` at `(1 / 2, 0)`.
2. **Linear stability and Hartman–Grobman local linearization (`thm:lin`, `eq::crit`,
   `corr1`)**: Hurwitz stability for all `ω > 0`, `β > 0`, critical parameter
   `critOmega β = β^2 / 4`, explicit eigenvalue formulas and three-regime spectral trichotomy
   (stable node `ω < ω_*`, stable spiral `ω > ω_*`, stable inflected node `ω = ω_*` with
   unique eigenvalue `-1` and 1D eigenspace `span {(1, -1)}`), local asymptotic stability, and local
   continuous-time Hartman–Grobman conjugacy.
3. **Lyapunov function and dissipation identity (`lema::LyapunovFunction`, `eq:lyapunov`,
   `eq::EnergyFunction`, `eq::V_prime`)**: `washburnLyapunov u v = washburnEnergy u v + 1 / 6` and
   its globally `C¹` extension `posPartLyapunov`, positivity factorization on `Ω \ {(1 / 2, 0)}`,
   and orbital derivative `-(β / √ω) v^2 ≤ 0`.
4. **Basin of attraction, trajectory bounds, and global convergence (`thm:Lyapunov`,
   `eq::U_bounds`)**: level constant `washburnBasinConst α = (1 - α)^2 (2 α + 1) / 6 ≤ 1 / 6`,
   compact basin `washburnBasin α`, sharp interval bounds `[washburnBasinUMin α,
   washburnBasinUMax α]` on `v = 0`, positive invariance, global asymptotic stability via LaSalle's
   invariance principle, and global convergence `u(s) → 1 / 2`, `H(T) → 1`, and `h(t) → h_e`.
5. **Active witnesses**: spectral regime witnesses (`ω < ω_*`, `ω = ω_*`, `ω > ω_*`), boundary
   basin witnesses (`α = 0, 1, 3 / 2`), and global convergence of `transformedWashburnSol` and
   `dimensionlessWashburnSol`.

## Main declarations

- `CapillaryRiseWithSlip.washburnOmega`, `CapillaryRiseWithSlip.washburnEquilibrium`,
  `CapillaryRiseWithSlip.washburnVecField`,
  `CapillaryRiseWithSlip.washburnVecField_eq_zero_iff`,
  `CapillaryRiseWithSlip.isTransformedWashburnSol_iff_isGlobalForwardODESol`,
  `CapillaryRiseWithSlip.washburnLinMatrix`, `CapillaryRiseWithSlip.critOmega`,
  `CapillaryRiseWithSlip.contDiffAt_washburnVecField_equilibrium`,
  `CapillaryRiseWithSlip.hasFDerivAt_washburnVecField_equilibrium`.
- `CapillaryRiseWithSlip.washburnLin_isGloballyAsymptoticallyStableIn`,
  `CapillaryRiseWithSlip.washburnLin_isLocallyAsymptoticallyStable`,
  `CapillaryRiseWithSlip.washburnLin_spectral_trichotomy`,
  `CapillaryRiseWithSlip.washburnLin_crit_eigenspace_eq_span`,
  `CapillaryRiseWithSlip.washburnVecField_isLocallyAsymptoticallyStable`,
  `CapillaryRiseWithSlip.washburnVecField_local_hartmanGrobman`.
- `CapillaryRiseWithSlip.washburnLyapunov`, `CapillaryRiseWithSlip.posPartLyapunov`,
  `CapillaryRiseWithSlip.washburnLyapunov_equilibrium`,
  `CapillaryRiseWithSlip.washburnLyapunov_factorization`,
  `CapillaryRiseWithSlip.washburnLyapunov_pos_of_ne`,
  `CapillaryRiseWithSlip.hasDerivWithinAt_posPartLyapunov_of_sol`.
- `CapillaryRiseWithSlip.washburnBasinConst`, `CapillaryRiseWithSlip.washburnBasin`,
  `CapillaryRiseWithSlip.washburnBasinRoot`, `CapillaryRiseWithSlip.washburnBasinUMin`,
  `CapillaryRiseWithSlip.washburnBasinUMax`,
  `CapillaryRiseWithSlip.mem_washburnBasin_zero_iff`,
  `CapillaryRiseWithSlip.isCompact_washburnBasin`,
  `CapillaryRiseWithSlip.isPositivelyInvariant_washburnBasin`,
  `CapillaryRiseWithSlip.washburnEquilibrium_isGloballyAsymptoticallyStableIn`,
  `CapillaryRiseWithSlip.tendsto_transformedWashburnSol`,
  `CapillaryRiseWithSlip.tendsto_dimensionlessWashburnSol`,
  `CapillaryRiseWithSlip.tendsto_isDimensionalWashburnSol`.
- Witnesses: `CapillaryRiseWithSlip.washburn_spectral_regimes_witness`,
  `CapillaryRiseWithSlip.washburnBasin_and_convergence_witness`.

## Source correspondence

- `CapillaryRiseWithSlip.tex`:
  - `\label{eq::sistem_U}`, `\label{eq::critical_U}`: `washburnOmega`, `washburnVecField`,
    `washburnEquilibrium`, `washburnVecField_eq_zero_iff`,
    `isTransformedWashburnSol_iff_isGlobalForwardODESol`.
  - `\label{eq::sistem_Ulinear}`,
    `\label{eq::crit}`: `washburnLinMatrix`, `critOmega`,
    `washburnLin_isGloballyAsymptoticallyStableIn`, `washburnLin_spectral_trichotomy`,
    `washburnLin_crit_eigenspace_eq_span`.
  - `\label{corr1}`: `washburnVecField_isLocallyAsymptoticallyStable`,
    `washburnVecField_local_hartmanGrobman`.
  - `\label{lema::LyapunovFunction}`,
    `\label{eq::V_prime}`: `washburnLyapunov`, `posPartLyapunov`,
    `washburnLyapunov_equilibrium`, `washburnLyapunov_factorization`,
    `washburnLyapunov_pos_of_ne`, `hasDerivWithinAt_posPartLyapunov_of_sol`.
  - `\label{thm:Lyapunov}`, `\label{eq::U_bounds}`: `washburnBasinConst`, `washburnBasin`,
    `washburnBasinUMin`, `washburnBasinUMax`, `mem_washburnBasin_zero_iff`,
    `isCompact_washburnBasin`, `isPositivelyInvariant_washburnBasin`,
    `washburnEquilibrium_isGloballyAsymptoticallyStableIn`.
  - Lines 1072–1076 (Global convergence corollary): `tendsto_transformedWashburnSol`,
    `tendsto_dimensionlessWashburnSol`, `tendsto_isDimensionalWashburnSol`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set Topology

namespace CapillaryRiseWithSlip

/-! ### 1. Phase-Plane Autonomous System and Linearization -/

section PhasePlaneSystem

/-- Phase-plane domain `Ω = {(u, v) ∈ ℝ × ℝ | 0 ≤ u}` (`sec::Stability`). -/
def washburnOmega : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1}

/-- Defining formula for `washburnOmega`. -/
theorem washburnOmega_def : washburnOmega = {p : ℝ × ℝ | 0 ≤ p.1} := rfl

@[simp, grind =]
theorem mem_washburnOmega_iff {p : ℝ × ℝ} : p ∈ washburnOmega ↔ 0 ≤ p.1 := Iff.rfl

/-- Unique critical point `(u_cr, v_cr) = (1 / 2, 0)` of the phase-plane system
(`eq::critical_U`). -/
noncomputable def washburnEquilibrium : ℝ × ℝ := (1 / 2, 0)

/-- Defining formula for `washburnEquilibrium`. -/
theorem washburnEquilibrium_def : washburnEquilibrium = ((1 / 2 : ℝ), (0 : ℝ)) := rfl

theorem mem_washburnOmega_equilibrium : washburnEquilibrium ∈ washburnOmega := by
  rw [washburnEquilibrium_def, mem_washburnOmega_iff]; norm_num

/-- Autonomous phase-plane vector field `(v, 1 - (β / √ω) v - √(2 u))` (`eq::sistem_U`). -/
noncomputable def washburnVecField (ω β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, 1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * p.1))

/-- Defining formula for `washburnVecField`. -/
theorem washburnVecField_def (ω β : ℝ) (p : ℝ × ℝ) :
    washburnVecField ω β p = (p.2, 1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * p.1)) := rfl

@[simp, grind =]
theorem washburnVecField_apply (ω β : ℝ) (u v : ℝ) :
    washburnVecField ω β (u, v) = (v, 1 - (β / Real.sqrt ω) * v - Real.sqrt (2 * u)) := rfl

@[continuity, fun_prop]
theorem continuous_washburnVecField (ω β : ℝ) : Continuous (washburnVecField ω β) := by
  have h : washburnVecField ω β =
      fun p : ℝ × ℝ ↦ (p.2, 1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * p.1)) := rfl
  rw [h]; fun_prop

private lemma sqrt_two_max_eq_sqrt_two (x : ℝ) :
    Real.sqrt (2 * max x 0) = Real.sqrt (2 * x) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
  · rw [max_eq_right hx, mul_zero, Real.sqrt_zero, Real.sqrt_eq_zero'.mpr (by linarith)]

/-- Uniqueness of the critical point `washburnEquilibrium = (1 / 2, 0)` on `washburnOmega`
(`eq::critical_U`). -/
theorem washburnVecField_eq_zero_iff {ω β : ℝ} {p : ℝ × ℝ} (hp : p ∈ washburnOmega) :
    washburnVecField ω β p = 0 ↔ p = washburnEquilibrium := by
  constructor
  · intro h
    have h1 : p.2 = 0 := congrArg Prod.fst h
    have h2 : 1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * p.1) = 0 := congrArg Prod.snd h
    rw [h1, mul_zero, sub_zero, sub_eq_zero] at h2
    have hsq := congrArg (· ^ 2) h2
    rw [one_pow, Real.sq_sqrt (by linarith [mem_washburnOmega_iff.mp hp])] at hsq
    exact Prod.ext (by rw [washburnEquilibrium_def]; linarith) h1
  · rintro rfl
    rw [washburnEquilibrium_def, washburnVecField_apply]
    simp

/-- Uniqueness of `washburnEquilibrium` as a zero of `washburnVecField ω β` on all of `ℝ × ℝ`. -/
theorem washburnVecField_eq_zero_iff_univ (ω β : ℝ) (p : ℝ × ℝ) :
    washburnVecField ω β p = 0 ↔ p = washburnEquilibrium := by
  refine ⟨fun h ↦ ?_, fun hp ↦ (washburnVecField_eq_zero_iff
    (hp ▸ mem_washburnOmega_equilibrium)).mpr hp⟩
  by_cases hpΩ : p ∈ washburnOmega
  · exact (washburnVecField_eq_zero_iff hpΩ).mp h
  · have hneg : p.1 < 0 := not_le.mp hpΩ
    have h1 : p.2 = 0 := congrArg Prod.fst h
    have h2 : 1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * p.1) = 0 := congrArg Prod.snd h
    rw [h1, mul_zero, sub_zero, Real.sqrt_eq_zero'.mpr (by linarith)] at h2
    norm_num at h2

/-- Exact equivalence between `IsTransformedWashburnSol ω β α u` and
`ODE.IsGlobalForwardODESol (washburnVecField ω β) washburnOmega (α ^ 2 / 2, 0)` for `(u, u')`. -/
theorem isTransformedWashburnSol_iff_isGlobalForwardODESol {ω β α : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hα : 0 ≤ α) {u : ℝ → ℝ} :
    IsTransformedWashburnSol ω β α u ↔
      ODE.IsGlobalForwardODESol (washburnVecField ω β) washburnOmega (α ^ 2 / 2, 0)
        (fun s ↦ (u s, derivWithin u (Ici 0) s)) := by
  constructor
  · rintro ⟨_, _, _, hnonneg, hc2, hu0, hu'0, hode⟩
    refine ⟨Prod.ext hu0 hu'0, fun s hs ↦ hnonneg s hs, fun s hs ↦ ?_⟩
    have hd1 : DifferentiableOn ℝ u (Ici 0) := hc2.differentiableOn two_ne_zero
    have hu' : ContDiffOn ℝ 1 (derivWithin u (Ici 0)) (Ici 0) :=
      hc2.derivWithin (uniqueDiffOn_Ici 0) le_rfl
    have hd2 : DifferentiableOn ℝ (derivWithin u (Ici 0)) (Ici 0) :=
      hu'.differentiableOn one_ne_zero
    refine (hd1 s hs).hasDerivWithinAt.prodMk ((hd2 s hs).hasDerivWithinAt.congr_deriv ?_)
    have h1 := hode s hs
    rw [washburnVecField_apply]; linarith
  · rintro ⟨hx0, hmem, hderiv⟩
    have hu0 : u 0 = α ^ 2 / 2 := congrArg Prod.fst hx0
    have hu'0 : derivWithin u (Ici 0) 0 = 0 := congrArg Prod.snd hx0
    have hd1 : DifferentiableOn ℝ u (Ici 0) := fun s hs ↦
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hderiv s hs)).differentiableWithinAt
    have hd2_has : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (derivWithin u (Ici 0))
        (1 - (β / Real.sqrt ω) * derivWithin u (Ici 0) s - Real.sqrt (2 * u s)) (Ici 0) s :=
      fun s hs ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs)
    have hd2 : DifferentiableOn ℝ (derivWithin u (Ici 0)) (Ici 0) := fun s hs ↦
      (hd2_has s hs).differentiableWithinAt
    have hcont_u : ContinuousOn u (Ici 0) := hd1.continuousOn
    have hcont_u' : ContinuousOn (derivWithin u (Ici 0)) (Ici 0) := hd2.continuousOn
    have hu''_eq : ∀ s ∈ Ici (0 : ℝ), derivWithin (derivWithin u (Ici 0)) (Ici 0) s =
        1 - (β / Real.sqrt ω) * derivWithin u (Ici 0) s - Real.sqrt (2 * u s) := fun s hs ↦
      (hd2_has s hs).derivWithin (uniqueDiffOn_Ici 0 s hs)
    have hu''_cont : ContinuousOn (derivWithin (derivWithin u (Ici 0)) (Ici 0)) (Ici 0) := by
      have h_rhs : ContinuousOn
          (fun s ↦ 1 - (β / Real.sqrt ω) * derivWithin u (Ici 0) s - Real.sqrt (2 * u s))
          (Ici 0) :=
        (continuousOn_const.sub (continuousOn_const.mul hcont_u')).sub
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcont_u))
      exact h_rhs.congr fun s hs ↦ hu''_eq s hs
    have hu'_c1 : ContDiffOn ℝ 1 (derivWithin u (Ici 0)) (Ici 0) :=
      (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr ⟨hd2, hu''_cont⟩
    have hc2 : ContDiffOn ℝ 2 u (Ici 0) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
      exact ⟨hd1, by simp, hu'_c1⟩
    exact ⟨hω, hβ, hα, hmem, hc2, hu0, hu'0, fun s hs ↦ by rw [hu''_eq s hs]; ring⟩

/-- Linearization matrix `A = [[0, 1], [-1, -β / √ω]]` of `washburnVecField ω β` at `(1 / 2, 0)`
(`eq::sistem_Ulinear`). -/
noncomputable def washburnLinMatrix (ω β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0 else 1) else
    (if j = 0 then -1 else -(β / Real.sqrt ω))

/-- Defining formula for `washburnLinMatrix`. -/
theorem washburnLinMatrix_def (ω β : ℝ) :
    washburnLinMatrix ω β =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0 else 1) else
        (if j = 0 then -1 else -(β / Real.sqrt ω)) := rfl

@[simp, grind =]
theorem washburnLinMatrix_apply_zero_zero (ω β : ℝ) : washburnLinMatrix ω β 0 0 = 0 := rfl

@[simp, grind =]
theorem washburnLinMatrix_apply_zero_one (ω β : ℝ) : washburnLinMatrix ω β 0 1 = 1 := rfl

@[simp, grind =]
theorem washburnLinMatrix_apply_one_zero (ω β : ℝ) : washburnLinMatrix ω β 1 0 = -1 := rfl

@[simp, grind =]
theorem washburnLinMatrix_apply_one_one (ω β : ℝ) :
    washburnLinMatrix ω β 1 1 = -(β / Real.sqrt ω) := rfl

@[simp, grind =]
theorem washburnLinMatrix_trace (ω β : ℝ) : (washburnLinMatrix ω β).trace = -(β / Real.sqrt ω) := by
  rw [Matrix.trace_fin_two]; simp

@[simp, grind =]
theorem washburnLinMatrix_det (ω β : ℝ) : (washburnLinMatrix ω β).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Verification that `ODE.prodMatrixCLM (washburnLinMatrix ω β)` matches the linearized system
`x' = y`, `y' = -x - (β / √ω) y` (`eq::sistem_Ulinear`). -/
theorem prodMatrixCLM_washburnLinMatrix_apply (ω β x y : ℝ) :
    ODE.prodMatrixCLM (washburnLinMatrix ω β) (x, y) = (y, -x - (β / Real.sqrt ω) * y) := by
  simp only [ODE.prodMatrixCLM_apply, washburnLinMatrix_apply_zero_zero,
    washburnLinMatrix_apply_zero_one, washburnLinMatrix_apply_one_zero,
    washburnLinMatrix_apply_one_one]
  ext <;> ring

/-- Smoothness `C^∞` of `washburnVecField ω β` in a neighborhood of `washburnEquilibrium`. -/
theorem contDiffAt_washburnVecField_equilibrium (ω β : ℝ) :
    ContDiffAt ℝ ⊤ (washburnVecField ω β) washburnEquilibrium := by
  have hsqrt : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sqrt (2 * p.1)) washburnEquilibrium :=
    (Real.contDiffAt_sqrt (by rw [washburnEquilibrium_def]; norm_num)).comp washburnEquilibrium
      (contDiff_const.mul contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ 1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * p.1))
      washburnEquilibrium :=
    ((contDiff_const.sub (contDiff_const.mul contDiff_snd)).contDiffAt).sub hsqrt
  exact contDiff_snd.contDiffAt.prodMk h2

/-- Exact Fréchet derivative of `washburnVecField ω β` at `washburnEquilibrium = (1 / 2, 0)`. -/
theorem hasFDerivAt_washburnVecField_equilibrium (ω β : ℝ) :
    HasFDerivAt (washburnVecField ω β) (ODE.prodMatrixCLM (washburnLinMatrix ω β))
      washburnEquilibrium := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := washburnEquilibrium)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := washburnEquilibrium)
  have h2u : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.1) ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      washburnEquilibrium := hfst.const_mul (2 : ℝ)
  have h2u_eq : 2 * washburnEquilibrium.1 = 1 := by rw [washburnEquilibrium_def]; norm_num
  have hsqrt_1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt 1)) (2 * washburnEquilibrium.1) := by
    rw [h2u_eq]; exact Real.hasDerivAt_sqrt one_ne_zero
  have hsqrt : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sqrt (2 * p.1)) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      washburnEquilibrium := by
    have hcomp := hsqrt_1.hasFDerivAt.comp washburnEquilibrium h2u
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [Real.sqrt_one]; ring
  have hlin2 : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - (β / Real.sqrt ω) * p.2 - Real.sqrt (2 * p.1))
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(β / Real.sqrt ω)) • ContinuousLinearMap.snd ℝ ℝ ℝ) washburnEquilibrium := by
    have hconst := hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) washburnEquilibrium
    have hd := (hconst.sub (hsnd.const_mul (β / Real.sqrt ω))).sub hsqrt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp; ring
  have hpair := hsnd.prodMk hlin2
  refine hpair.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  ext <;> simp [ODE.prodMatrixCLM_apply]

end PhasePlaneSystem

/-! ### 2. Linear Spectral Analysis, Critical Slip Value, and Hartman–Grobman -/

section LinearStabilityAndSpectral

/-- Critical value `ω_* = β ^ 2 / 4` separating monotone from oscillatory linear approach. -/
noncomputable def critOmega (β : ℝ) : ℝ := β ^ 2 / 4

/-- Defining formula for `critOmega`. -/
theorem critOmega_def (β : ℝ) : critOmega β = β ^ 2 / 4 := rfl

/-- Positivity of `critOmega β` for `β > 0`. -/
theorem critOmega_pos {β : ℝ} (hβ : 0 < β) : 0 < critOmega β := by
  rw [critOmega_def]; positivity

private lemma aeval_charpoly_prodMatrixCLM_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    Polynomial.aeval z
      ((ODE.prodMatrixCLM M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly =
      (M.map Complex.ofReal).charpoly.eval z := by
  let e : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.ofEquivFun (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearEquiv
  have hmat : LinearMap.toMatrix e e
      ((ODE.prodMatrixCLM M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, LinearMap.toMatrix_apply, ODE.prodMatrixCLM_apply]
  rw [← LinearMap.charpoly_toMatrix _ e, hmat,
    show Polynomial.aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]]
  rfl

/-- For all `ω > 0` and `β > 0`, the origin `(0, 0)` is globally asymptotically stable for the
linearized system `ODE.prodMatrixCLM (washburnLinMatrix ω β)`. -/
theorem washburnLin_isGloballyAsymptoticallyStableIn {ω β : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    ODE.IsGloballyAsymptoticallyStableIn (ODE.prodMatrixCLM (washburnLinMatrix ω β)) univ 0 :=
  ODE.isGloballyAsymptoticallyStableIn_prodMatrixCLM
    (by rw [washburnLinMatrix_trace]; exact neg_neg_of_pos (by positivity))
    (by rw [washburnLinMatrix_det]; exact one_pos)

/-- Local asymptotic stability of `(0, 0)` for `ODE.prodMatrixCLM (washburnLinMatrix ω β)` when
`ω > 0` and `β > 0`. -/
theorem washburnLin_isLocallyAsymptoticallyStable {ω β : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    ODE.IsLocallyAsymptoticallyStable (ODE.prodMatrixCLM (washburnLinMatrix ω β)) 0 :=
  (washburnLin_isGloballyAsymptoticallyStableIn hω hβ).isLocallyAsymptoticallyStable univ_mem

private lemma sqrt_washburn_disc_pos {ω β : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    Real.sqrt ((washburnLinMatrix ω β).trace ^ 2 - 4 * (washburnLinMatrix ω β).det) =
      (β / Real.sqrt ω) * Real.sqrt (1 - 4 * ω / β ^ 2) := by
  have hsq : ((washburnLinMatrix ω β).trace ^ 2 - 4 * (washburnLinMatrix ω β).det) =
      (β / Real.sqrt ω) ^ 2 * (1 - 4 * ω / β ^ 2) := by
    rw [washburnLinMatrix_trace, washburnLinMatrix_det]
    simp only [neg_sq, div_pow, Real.sq_sqrt hω.le]
    field_simp [hω.ne', hβ.ne']
  rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma sqrt_washburn_disc_neg {ω β : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    Real.sqrt ((washburnLinMatrix ω β).det - (washburnLinMatrix ω β).trace ^ 2 / 4) =
      (β / (2 * Real.sqrt ω)) * Real.sqrt (4 * ω / β ^ 2 - 1) := by
  have hsq : ((washburnLinMatrix ω β).det - (washburnLinMatrix ω β).trace ^ 2 / 4) =
      (β / (2 * Real.sqrt ω)) ^ 2 * (4 * ω / β ^ 2 - 1) := by
    rw [washburnLinMatrix_trace, washburnLinMatrix_det]
    simp only [neg_sq, div_pow, mul_pow, Real.sq_sqrt hω.le]
    field_simp [hω.ne', hβ.ne']
    ring
  rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Exact spectral trichotomy and eigenvalue classification of `washburnLinMatrix ω β` for
`ω > 0`, `β > 0`:
- (a) for `ω < critOmega β` (stable node), two distinct strictly negative real eigenvalues
  `-(β / (2 √ω)) * (1 ± √(1 - 4 ω / β ^ 2))`;
- (b) for `critOmega β < ω` (stable spiral), two non-real complex conjugate eigenvalues
  `-(β / (2 √ω)) ± i * (β / (2 √ω)) * √(4 ω / β ^ 2 - 1)` with negative real part;
- (c) for `ω = critOmega β` (stable inflected node), unique repeated real eigenvalue `-1` with
  eigenvector `(1, -1)`. -/
theorem washburnLin_spectral_trichotomy {ω β : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    (ω < critOmega β ∧
      let r₁ := -(β / (2 * Real.sqrt ω)) * (1 - Real.sqrt (1 - 4 * ω / β ^ 2))
      let r₂ := -(β / (2 * Real.sqrt ω)) * (1 + Real.sqrt (1 - 4 * ω / β ^ 2))
      r₂ < r₁ ∧ r₁ < 0 ∧ r₂ < 0 ∧
      ∀ μ : ℂ, ((washburnLinMatrix ω β).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ)) ∨
    (critOmega β < ω ∧
      let σ := -(β / (2 * Real.sqrt ω))
      let ν := (β / (2 * Real.sqrt ω)) * Real.sqrt (4 * ω / β ^ 2 - 1)
      σ < 0 ∧ 0 < ν ∧
      ∀ μ : ℂ, ((washburnLinMatrix ω β).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ⟨σ, ν⟩ ∨ μ = ⟨σ, -ν⟩) ∨
    (ω = critOmega β ∧
      ∀ μ : ℂ,
        ((washburnLinMatrix ω β).map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (-1 : ℂ)) := by
  set M := washburnLinMatrix ω β
  have htr : M.trace < 0 := by rw [washburnLinMatrix_trace]; exact neg_neg_of_pos (by positivity)
  have hdet : 0 < M.det := by rw [washburnLinMatrix_det]; exact one_pos
  have hω_sq : Real.sqrt ω ^ 2 = ω := Real.sq_sqrt hω.le
  rcases lt_trichotomy ω (critOmega β) with hlt | heq | hgt
  · left
    have hdisc : 4 * M.det < M.trace ^ 2 := by
      rw [washburnLinMatrix_trace, washburnLinMatrix_det, critOmega_def] at *
      rw [neg_sq, div_pow, hω_sq, lt_div_iff₀ hω]; linarith
    have hsn := ODE.charpoly_finTwo_stableNode htr hdet hdisc
    have hs := sqrt_washburn_disc_pos hω hβ
    have hr1 : (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 =
        -(β / (2 * Real.sqrt ω)) * (1 - Real.sqrt (1 - 4 * ω / β ^ 2)) := by
      rw [hs, washburnLinMatrix_trace]; ring
    have hr2 : (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 =
        -(β / (2 * Real.sqrt ω)) * (1 + Real.sqrt (1 - 4 * ω / β ^ 2)) := by
      rw [hs, washburnLinMatrix_trace]; ring
    exact ⟨hlt, hr1 ▸ hr2 ▸ hsn.1, hr1 ▸ hsn.2.1, hr2 ▸ hsn.2.2.1,
      fun μ ↦ (hsn.2.2.2 μ).trans (by rw [hr1, hr2])⟩
  · right; right
    refine ⟨heq, fun μ ↦ ?_⟩
    have htr_eq : M.trace = -2 := by
      rw [washburnLinMatrix_trace, heq, critOmega_def,
        Real.sqrt_div (sq_nonneg β), Real.sqrt_sq hβ.le,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      field_simp [hβ.ne']
    have hdisc : M.trace ^ 2 = 4 * M.det := by rw [htr_eq, washburnLinMatrix_det]; norm_num
    have hdeg := (ODE.charpoly_finTwo_degenerateStableNode htr hdisc).2 μ
    rwa [htr_eq, show ((-2 : ℝ) / 2 : ℝ) = -1 by norm_num, Complex.ofReal_neg,
      Complex.ofReal_one] at hdeg
  · right; left
    have hdisc : M.trace ^ 2 < 4 * M.det := by
      rw [washburnLinMatrix_trace, washburnLinMatrix_det, critOmega_def] at *
      rw [neg_sq, div_pow, hω_sq, div_lt_iff₀ hω]; linarith
    have hsf := ODE.charpoly_finTwo_stableFocus htr hdisc
    have hs := sqrt_washburn_disc_neg hω hβ
    have hσ : M.trace / 2 = -(β / (2 * Real.sqrt ω)) := by
      rw [washburnLinMatrix_trace]; ring
    exact ⟨hgt, neg_neg_of_pos (by positivity), hs ▸ hsf.1,
      fun μ ↦ (hsf.2.2.2.2.2.2 μ).trans (by rw [hσ, hs])⟩

/-- At the critical parameter `ω = critOmega β` (`β > 0`), the `-1`-eigenspace of
`ODE.prodMatrixCLM (washburnLinMatrix (critOmega β) β)` is precisely the 1-dimensional line
spanned by `(1, -1)` (stable inflected node). -/
theorem washburnLin_crit_eigenspace_eq_span {β : ℝ} (hβ : 0 < β) (v : ℝ × ℝ) :
    ODE.prodMatrixCLM (washburnLinMatrix (critOmega β) β) v = -v ↔
      v ∈ Submodule.span ℝ {((1 : ℝ), (-1 : ℝ))} := by
  have hdiv : β / Real.sqrt (critOmega β) = 2 := by
    rw [critOmega_def, Real.sqrt_div (sq_nonneg β), Real.sqrt_sq hβ.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [hβ.ne']
  rw [Submodule.mem_span_singleton]
  rcases v with ⟨x, y⟩
  constructor
  · intro hv
    have hv1 := congrArg Prod.fst hv
    have hv2 := congrArg Prod.snd hv
    simp only [prodMatrixCLM_washburnLinMatrix_apply, Prod.fst_neg, Prod.snd_neg, hdiv] at hv1 hv2
    refine ⟨x, Prod.ext ?_ ?_⟩ <;> simp; linarith
  · rintro ⟨c, hc⟩
    rw [← hc]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_neg,
      prodMatrixCLM_washburnLinMatrix_apply, hdiv, Prod.neg_mk]
    ext <;> ring

/-- Nonlinear local asymptotic stability: `washburnEquilibrium = (1 / 2, 0)` is locally
asymptotically stable for `washburnVecField ω β` for every `ω > 0`, `β > 0`. -/
theorem washburnVecField_isLocallyAsymptoticallyStable {ω β : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    ODE.IsLocallyAsymptoticallyStable (washburnVecField ω β) washburnEquilibrium :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    ((washburnVecField_eq_zero_iff mem_washburnOmega_equilibrium).mpr rfl)
    (hasFDerivAt_washburnVecField_equilibrium ω β)
    (by rw [washburnLinMatrix_trace]; exact neg_neg_of_pos (by positivity))
    (by rw [washburnLinMatrix_det]; exact one_pos)

/-- Local continuous-time Hartman–Grobman conjugacy: for every `ω > 0`, `β > 0`, there exist
`r > 0`, a local nonlinear flow `φ`, and a homeomorphism `H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)` with
`H 0 = washburnEquilibrium` semiconjugating the linearized flow
`(ODE.prodMatrixCLM (washburnLinMatrix ω β)).flow` to `φ`, agreeing with every integral curve of
`washburnVecField ω β` remaining inside `closedBall washburnEquilibrium r`. -/
theorem washburnVecField_local_hartmanGrobman {ω β : ℝ} (hω : 0 < ω) (hβ : 0 < β) :
    ∃ (r : ℝ) (φ : _root_.Flow ℝ (ℝ × ℝ)) (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      0 < r ∧ H 0 = washburnEquilibrium ∧
      _root_.Flow.IsSemiconjugacy H (ODE.prodMatrixCLM (washburnLinMatrix ω β)).flow φ ∧
      (∀ (y : ℝ × ℝ) (t : ℝ), φ t y ∈ closedBall washburnEquilibrium r →
        HasDerivAt (fun s ↦ φ s y) (washburnVecField ω β (φ t y)) t) ∧
      (∀ (γ : ℝ → ℝ × ℝ) (I : Set ℝ) (t : ℝ), uIcc (0 : ℝ) t ⊆ I →
        (∀ s ∈ uIcc (0 : ℝ) t, γ s ∈ closedBall washburnEquilibrium r) →
        (∀ s ∈ I, HasDerivWithinAt γ (washburnVecField ω β (γ s)) I s) → γ t = φ t (γ 0)) := by
  have hfd_eq : fderiv ℝ (washburnVecField ω β) washburnEquilibrium =
      ODE.prodMatrixCLM (washburnLinMatrix ω β) :=
    (hasFDerivAt_washburnVecField_equilibrium ω β).fderiv
  have hhyp : ∀ z : ℂ,
      Polynomial.aeval z
        ((fderiv ℝ (washburnVecField ω β) washburnEquilibrium : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
          (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 →
      z.re ≠ 0 := by
    intro z hz
    rw [hfd_eq, aeval_charpoly_prodMatrixCLM_eq] at hz
    have hre : z.re < 0 := (ODE.forall_re_neg_of_charpoly_finTwo_iff _).mpr
      ⟨by rw [washburnLinMatrix_trace]; exact neg_neg_of_pos (by positivity),
       by rw [washburnLinMatrix_det]; exact one_pos⟩
      z hz
    exact hre.ne
  obtain ⟨r, φ, H, hr, hH0, hsem, hderiv, huniq⟩ :=
    Dynamics.exists_localFlow_hartmanGrobman_of_contDiffAt
      ((washburnVecField_eq_zero_iff mem_washburnOmega_equilibrium).mpr rfl)
      ((contDiffAt_washburnVecField_equilibrium ω β).of_le le_top) hhyp
  rw [hfd_eq] at hsem
  exact ⟨r, φ, H, hr, hH0, hsem, hderiv, huniq⟩

end LinearStabilityAndSpectral

/-! ### 3. Lyapunov Function and Orbital Dissipation -/

section LyapunovFunction

/-- Washburn Lyapunov function `V(u, v) = (1 / 2) v^2 - u + (2 √2 / 3) u^{3/2} + 1 / 6`. -/
noncomputable def washburnLyapunov (u v : ℝ) : ℝ :=
  washburnEnergy u v + 1 / 6

/-- Defining formula for `washburnLyapunov`. -/
theorem washburnLyapunov_def (u v : ℝ) :
    washburnLyapunov u v = washburnEnergy u v + 1 / 6 := rfl

/-- Power-law formula `V(u, v) = (1 / 2) v^2 - u + (2 √2 / 3) u^{3/2} + 1 / 6` when `0 ≤ u`. -/
theorem washburnLyapunov_eq_rpow {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    washburnLyapunov u v =
      (1 / 2) * v ^ 2 - u + (2 * Real.sqrt 2 / 3) * u ^ ((3 : ℝ) / 2) + 1 / 6 := by
  rw [washburnLyapunov_def, washburnEnergy_eq_rpow hu]

/-- Everywhere-regularized positive-part Washburn Lyapunov function
`V₊(u, v) = posPartEnergy u v + 1 / 6`. -/
noncomputable def posPartLyapunov (u v : ℝ) : ℝ :=
  posPartEnergy u v + 1 / 6

/-- Defining formula for `posPartLyapunov`. -/
theorem posPartLyapunov_def (u v : ℝ) :
    posPartLyapunov u v = posPartEnergy u v + 1 / 6 := rfl

@[simp, grind =]
theorem posPartLyapunov_of_nonneg {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    posPartLyapunov u v = washburnLyapunov u v := by
  rw [posPartLyapunov_def, posPartEnergy_of_nonneg hu, washburnLyapunov_def]

@[simp, grind =]
theorem posPartLyapunov_of_nonpos {u : ℝ} (hu : u ≤ 0) (v : ℝ) :
    posPartLyapunov u v = (1 / 2) * v ^ 2 - u + 1 / 6 := by
  rw [posPartLyapunov_def, posPartEnergy_of_nonpos hu]

/-- Equilibrium value `washburnEnergy (1 / 2) 0 = -(1 / 6)`. -/
theorem washburnEnergy_equilibrium : washburnEnergy (1 / 2) 0 = -(1 / 6) := by
  rw [washburnEnergy_def, zero_pow two_ne_zero, mul_zero, zero_sub,
    Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp; ring

/-- Equilibrium value `washburnLyapunov (1 / 2) 0 = 0`. -/
theorem washburnLyapunov_equilibrium : washburnLyapunov (1 / 2) 0 = 0 := by
  rw [washburnLyapunov_def, washburnEnergy_equilibrium]; ring

/-- Equilibrium value `posPartLyapunov (1 / 2) 0 = 0`. -/
theorem posPartLyapunov_equilibrium : posPartLyapunov (1 / 2) 0 = 0 := by
  rw [posPartLyapunov_of_nonneg (by norm_num), washburnLyapunov_equilibrium]

/-- Continuity of `(u, v) ↦ posPartLyapunov u v` everywhere on `ℝ × ℝ`. -/
@[continuity, fun_prop]
theorem continuous_posPartLyapunov : Continuous (fun p : ℝ × ℝ ↦ posPartLyapunov p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ posPartLyapunov p.1 p.2) =
      fun p : ℝ × ℝ ↦ washburnEnergy (max p.1 0) p.2 - min p.1 0 + 1 / 6 := by
    ext p; rw [posPartLyapunov_def, posPartEnergy_def]
  rw [h]; simp only [washburnEnergy_def]; fun_prop

/-- Exact algebraic factorization of `washburnLyapunov` for `u ≥ 0`:
`V(u, v) = (1 / 2) v^2 + (2 √2 / 3) * (√u - 1 / √2)^2 * (√u + 1 / (2 √2))`. -/
theorem washburnLyapunov_factorization {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    washburnLyapunov u v =
      (1 / 2) * v ^ 2 +
        (2 * Real.sqrt 2 / 3) * (Real.sqrt u - 1 / Real.sqrt 2) ^ 2 *
          (Real.sqrt u + 1 / (2 * Real.sqrt 2)) := by
  rw [washburnLyapunov_def, washburnEnergy_def]
  have hsq_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2u : (Real.sqrt 2 * Real.sqrt u) ^ 2 = 2 * u := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hu]
  have hcub : (Real.sqrt 2 * Real.sqrt u) ^ 3 = 2 * u * (Real.sqrt 2 * Real.sqrt u) := by
    rw [pow_succ', h2u]; ring
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp
  rw [hsq_2]
  linear_combination -24 * hcub + 36 * h2u

/-- Nonnegativity of `washburnLyapunov` on `washburnOmega`. -/
theorem washburnLyapunov_nonneg {p : ℝ × ℝ} (hp : p ∈ washburnOmega) :
    0 ≤ washburnLyapunov p.1 p.2 := by
  rw [washburnLyapunov_factorization (mem_washburnOmega_iff.mp hp)]
  have h1 : 0 ≤ Real.sqrt p.1 := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  positivity

/-- Strict positivity of `washburnLyapunov` on `washburnOmega \ {washburnEquilibrium}`. -/
theorem washburnLyapunov_pos_of_ne {p : ℝ × ℝ} (hp : p ∈ washburnOmega)
    (hne : p ≠ washburnEquilibrium) : 0 < washburnLyapunov p.1 p.2 := by
  have hu := mem_washburnOmega_iff.mp hp
  rw [washburnLyapunov_factorization hu]
  by_cases hv : p.2 = 0
  · have hu_ne : p.1 ≠ 1 / 2 := fun h ↦ hne (Prod.ext h hv)
    have hsq_ne : Real.sqrt p.1 - 1 / Real.sqrt 2 ≠ 0 := by
      intro h0
      have hsq : Real.sqrt p.1 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by rw [sub_eq_zero.mp h0]
      rw [Real.sq_sqrt hu, div_pow, one_pow, Real.sq_sqrt zero_le_two] at hsq
      exact hu_ne hsq
    have hfac1 : 0 < (Real.sqrt p.1 - 1 / Real.sqrt 2) ^ 2 := sq_pos_of_ne_zero hsq_ne
    have hfac2 : 0 < Real.sqrt p.1 + 1 / (2 * Real.sqrt 2) := by positivity
    rw [hv, zero_pow two_ne_zero, mul_zero, zero_add]
    positivity
  · have hv2 : 0 < (1 / 2 : ℝ) * p.2 ^ 2 := by positivity
    have hfac : 0 ≤ (2 * Real.sqrt 2 / 3) * (Real.sqrt p.1 - 1 / Real.sqrt 2) ^ 2 *
        (Real.sqrt p.1 + 1 / (2 * Real.sqrt 2)) := by positivity
    linarith

/-- Strict positivity of `posPartLyapunov` on `ℝ × ℝ \ {washburnEquilibrium}`. -/
theorem posPartLyapunov_pos_of_ne {p : ℝ × ℝ} (hne : p ≠ washburnEquilibrium) :
    0 < posPartLyapunov p.1 p.2 := by
  by_cases hp : p ∈ washburnOmega
  · rw [posPartLyapunov_of_nonneg (mem_washburnOmega_iff.mp hp)]
    exact washburnLyapunov_pos_of_ne hp hne
  · have hneg : p.1 < 0 := not_le.mp hp
    rw [posPartLyapunov_of_nonpos hneg.le]; nlinarith [sq_nonneg p.2]

/-- Global Fréchet differentiability of `posPartLyapunov` everywhere on `ℝ × ℝ`. -/
theorem hasFDerivAt_posPartLyapunov (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ posPartLyapunov q.1 q.2)
      ((Real.sqrt (2 * max p.1 0) - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hfn : (fun q : ℝ × ℝ ↦ posPartLyapunov q.1 q.2) =
      fun q : ℝ × ℝ ↦ ((1 / 2 : ℝ) * q.2 ^ 2 - q.1 +
        (2 * Real.sqrt 2 / 3) * (max q.1 0 * Real.sqrt (max q.1 0))) + 1 / 6 := by
    ext q
    rw [posPartLyapunov_def, posPartEnergy_def, washburnEnergy_def]
    linarith [max_add_min q.1 0]
  rw [hfn]
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have hkin_fn : (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.2 ^ 2) =
      fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * (q.2 * q.2) := by
    ext q; ring
  have hkin_sq : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.2 ^ 2)
      (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rw [hkin_fn]
    exact ((hsnd.fun_mul hsnd).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  have hpot : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (2 * Real.sqrt 2 / 3) * (max q.1 0 * Real.sqrt (max q.1 0)))
      (Real.sqrt (2 * max p.1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h1 := (hasDerivAt_posPartPotential p.1).hasFDerivAt.comp p hfst
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  exact (((hkin_sq.sub hfst).add hpot).add_const (1 / 6)).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ by simp; ring)

/-- Exact orbital dissipation rate `V'(u(s), v(s)) = -(β / √ω) v(s)^2 ≤ 0` along any
differentiable trajectory of `washburnVecField ω β`. -/
theorem hasDerivWithinAt_posPartLyapunov_of_sol {ω β : ℝ} {x : ℝ → ℝ × ℝ} {S : Set ℝ} {s : ℝ}
    (hx : HasDerivWithinAt x (washburnVecField ω β (x s)) S s) :
    HasDerivWithinAt (fun t ↦ posPartLyapunov (x t).1 (x t).2)
      (-(β / Real.sqrt ω) * (x s).2 ^ 2) S s := by
  have hcomp := (hasFDerivAt_posPartLyapunov (x s)).comp_hasDerivWithinAt s hx
  refine hcomp.congr_deriv ?_
  rw [washburnVecField_apply, sqrt_two_max_eq_sqrt_two (x s).1]
  simp; ring

/-- Two-sided derivative form of `hasDerivWithinAt_posPartLyapunov_of_sol`. -/
theorem hasDerivAt_posPartLyapunov_of_sol {ω β : ℝ} {x : ℝ → ℝ × ℝ} {s : ℝ}
    (hx : HasDerivAt x (washburnVecField ω β (x s)) s) :
    HasDerivAt (fun t ↦ posPartLyapunov (x t).1 (x t).2)
      (-(β / Real.sqrt ω) * (x s).2 ^ 2) s := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_posPartLyapunov_of_sol hx.hasDerivWithinAt

end LyapunovFunction

/-! ### 4. Basin of Attraction, Bounds, Positive Invariance, and LaSalle Convergence -/

section BasinAndConvergence

/-- Level constant `C(α)` defining the basin of attraction `washburnBasin α`. -/
noncomputable def washburnBasinConst (α : ℝ) : ℝ :=
  -(1 / 2) * α ^ 2 + (2 * Real.sqrt 2 / 3) * (α ^ 2 / 2) * Real.sqrt (α ^ 2 / 2) + 1 / 6

/-- Defining formula for `washburnBasinConst`. -/
theorem washburnBasinConst_def (α : ℝ) :
    washburnBasinConst α =
      -(1 / 2) * α ^ 2 + (2 * Real.sqrt 2 / 3) * (α ^ 2 / 2) * Real.sqrt (α ^ 2 / 2) + 1 / 6 :=
  rfl

/-- Polynomial form `C(α) = (1 - α)^2 (2 α + 1) / 6` for `α ≥ 0`. -/
theorem washburnBasinConst_eq_poly {α : ℝ} (hα : 0 ≤ α) :
    washburnBasinConst α = (1 - α) ^ 2 * (2 * α + 1) / 6 := by
  rw [washburnBasinConst_def, Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp; ring

/-- Exact evaluation `V(α ^ 2 / 2, 0) = washburnBasinConst α`. -/
@[simp, grind =]
theorem washburnLyapunov_init_eq (α : ℝ) :
    washburnLyapunov (α ^ 2 / 2) 0 = washburnBasinConst α := by
  rw [washburnLyapunov_def, washburnEnergy_def, washburnBasinConst_def]
  ring

/-- Nonnegativity `0 ≤ washburnBasinConst α` for `α ∈ [0, 3 / 2]`. -/
theorem washburnBasinConst_nonneg {α : ℝ} (hα0 : 0 ≤ α) :
    0 ≤ washburnBasinConst α := by
  rw [washburnBasinConst_eq_poly hα0]; positivity

/-- Upper bound `washburnBasinConst α ≤ 1 / 6` for `α ∈ [0, 3 / 2]`. -/
theorem washburnBasinConst_le_sixth {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    washburnBasinConst α ≤ 1 / 6 := by
  rw [washburnBasinConst_eq_poly hα0]
  have hid : (1 - α) ^ 2 * (2 * α + 1) / 6 = 1 / 6 - α ^ 2 * (3 / 2 - α) / 3 := by ring
  rw [hid]
  have hdiff : 0 ≤ α ^ 2 * (3 / 2 - α) / 3 := by positivity
  linarith

/-- Basin of attraction `Ω₀ = {(u, v) ∈ Ω | V(u, v) ≤ washburnBasinConst α}`. -/
def washburnBasin (α : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ washburnOmega ∧ washburnLyapunov p.1 p.2 ≤ washburnBasinConst α}

/-- Defining formula for `washburnBasin`. -/
theorem washburnBasin_def (α : ℝ) :
    washburnBasin α =
      {p : ℝ × ℝ | p ∈ washburnOmega ∧ washburnLyapunov p.1 p.2 ≤ washburnBasinConst α} := rfl

@[simp, grind =]
theorem mem_washburnBasin_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ washburnBasin α ↔ p ∈ washburnOmega ∧ washburnLyapunov p.1 p.2 ≤ washburnBasinConst α :=
  Iff.rfl

/-- For `α ∈ [0, 3 / 2]`, `posPartLyapunov p.1 p.2 ≤ washburnBasinConst α` already forces
`0 ≤ p.1` and therefore characterizes `p ∈ washburnBasin α`. -/
theorem mem_washburnBasin_iff_posPartLyapunov_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2)
    {p : ℝ × ℝ} :
    p ∈ washburnBasin α ↔ posPartLyapunov p.1 p.2 ≤ washburnBasinConst α := by
  have hC := washburnBasinConst_le_sixth hα0 hα1
  constructor
  · intro ⟨hp, hV⟩
    rwa [posPartLyapunov_of_nonneg (mem_washburnOmega_iff.mp hp)]
  · intro hV
    have hp1 : 0 ≤ p.1 := by
      by_contra hneg
      push Not at hneg
      rw [posPartLyapunov_of_nonpos hneg.le] at hV
      nlinarith [sq_nonneg p.2]
    refine ⟨hp1, ?_⟩
    rwa [posPartLyapunov_of_nonneg hp1] at hV

/-- Both the initial state `(α ^ 2 / 2, 0)` and the equilibrium `(1 / 2, 0)` belong to
`washburnBasin α` for `α ∈ [0, 3 / 2]`. -/
theorem init_mem_washburnBasin {α : ℝ} : (α ^ 2 / 2, 0) ∈ washburnBasin α :=
  ⟨by rw [mem_washburnOmega_iff]; positivity, (washburnLyapunov_init_eq α).le⟩

theorem equilibrium_mem_washburnBasin {α : ℝ} (hα0 : 0 ≤ α) :
    washburnEquilibrium ∈ washburnBasin α :=
  ⟨mem_washburnOmega_equilibrium, by
    rw [washburnEquilibrium_def, washburnLyapunov_equilibrium]
    exact washburnBasinConst_nonneg hα0⟩

/-- Upper-bound root expression `(9 / 8) * (1 / 2 - α / 3 + (1 / 6) * √(9 + 12 α - 12 α ^ 2)) ^ 2`
giving the second endpoint of `washburnBasin α ∩ {v = 0}`. -/
noncomputable def washburnBasinRoot (α : ℝ) : ℝ :=
  (9 / 8) * (1 / 2 - α / 3 + (1 / 6) * Real.sqrt (9 + 12 * α - 12 * α ^ 2)) ^ 2

/-- Defining formula for `washburnBasinRoot`. -/
theorem washburnBasinRoot_def (α : ℝ) :
    washburnBasinRoot α =
      (9 / 8) * (1 / 2 - α / 3 + (1 / 6) * Real.sqrt (9 + 12 * α - 12 * α ^ 2)) ^ 2 := rfl

/-- Minimum `u` value `u_min` in `Ω₀ ∩ {v = 0}`. -/
noncomputable def washburnBasinUMin (α : ℝ) : ℝ := min (α ^ 2 / 2) (washburnBasinRoot α)

/-- Maximum `u` value `u_max` in `Ω₀ ∩ {v = 0}`. -/
noncomputable def washburnBasinUMax (α : ℝ) : ℝ := max (α ^ 2 / 2) (washburnBasinRoot α)

/-- Defining formula for `washburnBasinUMin`. -/
theorem washburnBasinUMin_def (α : ℝ) :
    washburnBasinUMin α = min (α ^ 2 / 2) (washburnBasinRoot α) := rfl

/-- Defining formula for `washburnBasinUMax`. -/
theorem washburnBasinUMax_def (α : ℝ) :
    washburnBasinUMax α = max (α ^ 2 / 2) (washburnBasinRoot α) := rfl

private lemma basinDisc_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    0 ≤ 9 + 12 * α - 12 * α ^ 2 := by
  nlinarith

private lemma washburnBasinRoot_eq_half_sq {α : ℝ} (hα1 : α ≤ 3 / 2) :
    let r : ℝ := (3 - 2 * α + Real.sqrt (9 + 12 * α - 12 * α ^ 2)) / 4
    0 ≤ r ∧ washburnBasinRoot α = r ^ 2 / 2 := by
  intro r
  have hr_nn : 0 ≤ r := by
    dsimp [r]
    linarith [Real.sqrt_nonneg (9 + 12 * α - 12 * α ^ 2)]
  refine ⟨hr_nn, ?_⟩
  rw [washburnBasinRoot_def]
  dsimp [r]; ring

/-- On `α ∈ [0, 1]`, `u_min = α ^ 2 / 2` and `u_max = washburnBasinRoot α`. -/
theorem washburnBasin_bounds_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    washburnBasinUMin α = α ^ 2 / 2 ∧ washburnBasinUMax α = washburnBasinRoot α := by
  have hd : 0 ≤ 9 + 12 * α - 12 * α ^ 2 := basinDisc_nonneg hα0 (by linarith)
  set s := Real.sqrt (9 + 12 * α - 12 * α ^ 2)
  have hs_sq : s ^ 2 = 9 + 12 * α - 12 * α ^ 2 := Real.sq_sqrt hd
  have hcmp : 6 * α - 3 ≤ s := by
    by_cases h6 : 6 * α - 3 ≤ 0
    · exact h6.trans (Real.sqrt_nonneg _)
    · have h6p : 0 ≤ 6 * α - 3 := le_of_not_ge h6
      have hsq_le : (6 * α - 3) ^ 2 ≤ s ^ 2 := by
        rw [hs_sq]; nlinarith
      exact le_of_sq_le_sq hsq_le (Real.sqrt_nonneg _)
  have hle : α ^ 2 / 2 ≤ washburnBasinRoot α := by
    obtain ⟨_, hroot⟩ := washburnBasinRoot_eq_half_sq (α := α) (by linarith)
    rw [hroot]
    have hlin : α ≤ (3 - 2 * α + s) / 4 := by dsimp [s] at *; linarith
    have hsq := pow_le_pow_left₀ hα0 hlin 2
    linarith
  exact ⟨min_eq_left hle, max_eq_right hle⟩

/-- On `α ∈ [1, 3 / 2]`, `u_min = washburnBasinRoot α` and `u_max = α ^ 2 / 2`. -/
theorem washburnBasin_bounds_ge_one {α : ℝ} (hα0 : 1 ≤ α) (hα1 : α ≤ 3 / 2) :
    washburnBasinUMin α = washburnBasinRoot α ∧ washburnBasinUMax α = α ^ 2 / 2 := by
  have hd : 0 ≤ 9 + 12 * α - 12 * α ^ 2 := basinDisc_nonneg (by linarith) hα1
  set s := Real.sqrt (9 + 12 * α - 12 * α ^ 2)
  have hs_sq : s ^ 2 = 9 + 12 * α - 12 * α ^ 2 := Real.sq_sqrt hd
  have hcmp : s ≤ 6 * α - 3 := by
    have h6p : 0 ≤ 6 * α - 3 := by linarith
    have hsq_le : s ^ 2 ≤ (6 * α - 3) ^ 2 := by rw [hs_sq]; nlinarith
    exact le_of_sq_le_sq hsq_le h6p
  have hle : washburnBasinRoot α ≤ α ^ 2 / 2 := by
    obtain ⟨hr_nn, hroot⟩ := washburnBasinRoot_eq_half_sq hα1
    rw [hroot]
    have hlin : (3 - 2 * α + s) / 4 ≤ α := by dsimp [s] at *; linarith
    have hsq := pow_le_pow_left₀ hr_nn hlin 2
    linarith
  exact ⟨min_eq_right hle, max_eq_left hle⟩

/-- Exact interval characterization of the `v = 0` slice of `washburnBasin α`:
`(u, 0) ∈ washburnBasin α ↔ u ∈ Icc (washburnBasinUMin α) (washburnBasinUMax α)`. -/
theorem mem_washburnBasin_zero_iff {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) (u : ℝ) :
    (u, 0) ∈ washburnBasin α ↔ u ∈ Icc (washburnBasinUMin α) (washburnBasinUMax α) := by
  have hd : 0 ≤ 9 + 12 * α - 12 * α ^ 2 := basinDisc_nonneg hα0 hα1
  set s := Real.sqrt (9 + 12 * α - 12 * α ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 9 + 12 * α - 12 * α ^ 2 := Real.sq_sqrt hd
  set r₁ : ℝ := (3 - 2 * α + s) / 4
  set r₂ : ℝ := (3 - 2 * α - s) / 4
  have hr₁_nn : 0 ≤ r₁ := by dsimp [r₁]; linarith
  have hr₂_le : r₂ ≤ 0 := by
    have hsq_le : (3 - 2 * α) ^ 2 ≤ s ^ 2 := by rw [hs_sq]; nlinarith
    have h1 : 3 - 2 * α ≤ s := le_of_sq_le_sq hsq_le hs_nn
    dsimp [r₂]; linarith
  obtain ⟨_, hroot⟩ := washburnBasinRoot_eq_half_sq hα1
  have hroot_r1 : washburnBasinRoot α = r₁ ^ 2 / 2 := hroot
  have hpoly : ∀ x : ℝ, (2 * x ^ 3 - 3 * x ^ 2) - (2 * α ^ 3 - 3 * α ^ 2) =
      2 * (x - α) * (x - r₁) * (x - r₂) := fun x ↦ by
    have hsum : r₁ + r₂ = 3 / 2 - α := by dsimp [r₁, r₂]; ring
    have hprod : r₁ * r₂ = α ^ 2 - (3 / 2) * α := by
      dsimp [r₁, r₂]; linear_combination -(1 / 16 : ℝ) * hs_sq
    linear_combination 2 * (x - α) * (r₁ * hsum - hprod - x * hsum)
  have hV_eq : ∀ x : ℝ, 0 ≤ x →
      washburnLyapunov (x ^ 2 / 2) 0 - washburnBasinConst α =
        ((2 * x ^ 3 - 3 * x ^ 2) - (2 * α ^ 3 - 3 * α ^ 2)) / 6 := fun x hx ↦ by
    rw [washburnLyapunov_def, washburnEnergy_def, washburnBasinConst_eq_poly hα0,
      Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp; ring
  constructor
  · rintro ⟨hu_nn, hV⟩
    have hu0 : 0 ≤ u := mem_washburnOmega_iff.mp hu_nn
    set x := Real.sqrt (2 * u)
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hx_sq : u = x ^ 2 / 2 := by rw [Real.sq_sqrt (by linarith)]; ring
    rw [hx_sq] at hV ⊢
    have hdif : (2 * x ^ 3 - 3 * x ^ 2) - (2 * α ^ 3 - 3 * α ^ 2) ≤ 0 := by
      have := hV_eq x hx_nn; linarith
    rw [hpoly] at hdif
    have hxr1 : min α r₁ ≤ x ∧ x ≤ max α r₁ := by
      rcases eq_or_lt_of_le (show 0 ≤ x - r₂ by linarith) with hx2 | hx2
      · have hx0 : x = 0 := by linarith
        have hr2_0 : r₂ = 0 := by linarith
        have halp : α = 0 ∨ α = 3 / 2 := by
          have hs_eq : s = 3 - 2 * α := by dsimp [r₂] at hr2_0; linarith
          have hsq0 : 16 * α * (3 / 2 - α) = 0 := by
            linear_combination -hs_sq + congrArg (· ^ 2) hs_eq
          rcases mul_eq_zero.mp hsq0 with h1 | h2
          · left; linarith
          · right; linarith
        rw [hx0]
        rcases halp with rfl | rfl
        · refine ⟨min_le_of_left_le le_rfl, le_max_of_le_right hr₁_nn⟩
        · have hs0 : s = 0 := by dsimp [s]; norm_num
          have hr1_0 : r₁ = 0 := by dsimp [r₁]; linarith
          refine ⟨min_le_of_right_le hr1_0.le, le_max_of_le_right hr1_0.ge⟩
      · have hprod_le : (x - α) * (x - r₁) ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have hpos2 : 0 < 2 * (x - α) * (x - r₁) * (x - r₂) := by
            have hmul := mul_pos hpos hx2
            linarith [show 2 * (x - α) * (x - r₁) * (x - r₂) =
              2 * ((x - α) * (x - r₁) * (x - r₂)) by ring]
          linarith
        rcases mul_nonpos_iff.mp hprod_le with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨min_le_of_left_le (by linarith), le_max_of_le_right (by linarith)⟩
        · exact ⟨min_le_of_right_le (by linarith), le_max_of_le_left (by linarith)⟩
    rw [washburnBasinUMin_def, washburnBasinUMax_def, hroot_r1]
    refine ⟨?_, ?_⟩
    · rcases min_cases α r₁ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hxr1
      · exact min_le_of_left_le
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hα0 hxr1.1 2) zero_le_two)
      · exact min_le_of_right_le
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁_nn hxr1.1 2) zero_le_two)
    · rcases max_cases α r₁ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hxr1
      · exact le_max_of_le_left
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx_nn hxr1.2 2) zero_le_two)
      · exact le_max_of_le_right
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx_nn hxr1.2 2) zero_le_two)
  · rintro ⟨hu_min, hu_max⟩
    have hu_nn : 0 ≤ u := by
      have hmin_nn : 0 ≤ washburnBasinUMin α := by
        rw [washburnBasinUMin_def, hroot_r1]; exact le_min (by positivity) (by positivity)
      exact hmin_nn.trans hu_min
    set x := Real.sqrt (2 * u)
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hx_sq : u = x ^ 2 / 2 := by rw [Real.sq_sqrt (by linarith)]; ring
    rw [washburnBasinUMin_def, hroot_r1, hx_sq] at hu_min
    rw [washburnBasinUMax_def, hroot_r1, hx_sq] at hu_max
    have hmin_sq : (min α r₁) ^ 2 ≤ x ^ 2 := by
      rcases min_cases α r₁ with ⟨hm, hle⟩ | ⟨hm, hle⟩
      · have h2 := pow_le_pow_left₀ hα0 hle 2
        have hmin2 : min (α ^ 2 / 2) (r₁ ^ 2 / 2) = α ^ 2 / 2 := min_eq_left (by linarith)
        rw [hm]; rw [hmin2] at hu_min; linarith
      · have h2 := pow_le_pow_left₀ hr₁_nn hle.le 2
        have hmin2 : min (α ^ 2 / 2) (r₁ ^ 2 / 2) = r₁ ^ 2 / 2 := min_eq_right (by linarith)
        rw [hm]; rw [hmin2] at hu_min; linarith
    have hmax_sq : x ^ 2 ≤ (max α r₁) ^ 2 := by
      rcases max_cases α r₁ with ⟨hm, hle⟩ | ⟨hm, hle⟩
      · have h2 := pow_le_pow_left₀ hr₁_nn hle 2
        have hmax2 : max (α ^ 2 / 2) (r₁ ^ 2 / 2) = α ^ 2 / 2 := max_eq_left (by linarith)
        rw [hm]; rw [hmax2] at hu_max; linarith
      · have h2 := pow_le_pow_left₀ hα0 hle.le 2
        have hmax2 : max (α ^ 2 / 2) (r₁ ^ 2 / 2) = r₁ ^ 2 / 2 := max_eq_right (by linarith)
        rw [hm]; rw [hmax2] at hu_max; linarith
    have hxmin : min α r₁ ≤ x := by
      by_contra hlt; push Not at hlt
      have : x ^ 2 < (min α r₁) ^ 2 := sq_lt_sq' (by linarith [le_min hα0 hr₁_nn]) hlt
      linarith
    have hxmax : x ≤ max α r₁ := by
      by_contra hlt; push Not at hlt
      have hmax_nn : 0 ≤ max α r₁ := hα0.trans (le_max_left α r₁)
      have : (max α r₁) ^ 2 < x ^ 2 := sq_lt_sq' (by linarith) hlt
      linarith
    have hprod_le : (x - α) * (x - r₁) ≤ 0 := by
      rcases le_total α r₁ with h | h
      · rw [min_eq_left h] at hxmin; rw [max_eq_right h] at hxmax
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxmin) (sub_nonpos.mpr hxmax)
      · rw [min_eq_right h] at hxmin; rw [max_eq_left h] at hxmax
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxmax) (sub_nonneg.mpr hxmin)
    have hdif : 2 * (x - α) * (x - r₁) * (x - r₂) ≤ 0 := by
      have h1 : 2 * (x - α) * (x - r₁) * (x - r₂) = (2 * (x - r₂)) * ((x - α) * (x - r₁)) := by ring
      rw [h1]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hprod_le
    rw [← hpoly x] at hdif
    refine ⟨hu_nn, ?_⟩
    rw [hx_sq]
    linarith [hV_eq x hx_nn]

/-- Sharp bounds `0 ≤ u_min ≤ u_max ≤ 9 / 8` (and strict `0 < u_min < u_max < 9 / 8` for
`α ∈ (0, 1) ∪ (1, 3 / 2)`) on `washburnBasinUMin` and `washburnBasinUMax`. -/
theorem washburnBasin_uMin_uMax_bounds {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    0 ≤ washburnBasinUMin α ∧ washburnBasinUMin α ≤ washburnBasinUMax α ∧
      washburnBasinUMax α ≤ 9 / 8 ∧
      (α = 0 ∨ α = 3 / 2 → washburnBasinUMin α = 0 ∧ washburnBasinUMax α = 9 / 8) ∧
      (α = 1 → washburnBasinUMin α = 1 / 2 ∧ washburnBasinUMax α = 1 / 2) ∧
      ((α ∈ Ioo 0 1 ∨ α ∈ Ioo 1 (3 / 2)) →
        0 < washburnBasinUMin α ∧ washburnBasinUMin α < washburnBasinUMax α ∧
          washburnBasinUMax α < 9 / 8) := by
  have h12 : washburnBasinUMin α ≤ washburnBasinUMax α :=
    min_le_left _ _ |>.trans (le_max_left _ _)
  have hmin0 : 0 ≤ washburnBasinUMin α := by
    rw [washburnBasinUMin_def, washburnBasinRoot_def]; exact le_min (by positivity) (by positivity)
  have hmax98 : washburnBasinUMax α ≤ 9 / 8 := by
    have hC := washburnBasinConst_le_sixth hα0 hα1
    have hV_mem : (washburnBasinUMax α, 0) ∈ washburnBasin α :=
      (mem_washburnBasin_zero_iff hα0 hα1 _).mpr ⟨h12, le_rfl⟩
    have hu_nn : 0 ≤ washburnBasinUMax α := hmin0.trans h12
    have hV_le := hV_mem.2.trans hC
    simp only [washburnLyapunov_def, washburnEnergy_def, zero_pow two_ne_zero, mul_zero,
      zero_sub] at hV_le
    -- `-u + (2√2/3) u √u ≤ 0` on `u ≥ 0` forces `u ≤ 9 / 8`:
    by_contra hgt; push Not at hgt
    have hsq : 3 / (2 * Real.sqrt 2) < Real.sqrt (washburnBasinUMax α) := by
      have hsq' : (3 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
        rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / (2 * Real.sqrt 2)), hsq']
      exact Real.sqrt_lt_sqrt (by norm_num) hgt
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hprod : 1 < (2 * Real.sqrt 2 / 3) * Real.sqrt (washburnBasinUMax α) := by
      calc (1 : ℝ) = (2 * Real.sqrt 2 / 3) * (3 / (2 * Real.sqrt 2)) := by field_simp
        _ < (2 * Real.sqrt 2 / 3) * Real.sqrt (washburnBasinUMax α) := by gcongr
    have hgt_u : washburnBasinUMax α <
        (2 * Real.sqrt 2 / 3) * (washburnBasinUMax α * Real.sqrt (washburnBasinUMax α)) := by
      calc washburnBasinUMax α = washburnBasinUMax α * 1 := (mul_one _).symm
        _ < washburnBasinUMax α * ((2 * Real.sqrt 2 / 3) * Real.sqrt (washburnBasinUMax α)) :=
            mul_lt_mul_of_pos_left hprod (by linarith)
        _ = _ := by ring
    linarith
  refine ⟨hmin0, h12, hmax98, ?_, ?_, ?_⟩
  · rintro (rfl | rfl)
    · have h0 := washburnBasin_bounds_le_one le_rfl zero_le_one
      rw [h0.1, h0.2, washburnBasinRoot_def]
      rw [show (9 : ℝ) + 12 * 0 - 12 * 0 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · have h1 := washburnBasin_bounds_ge_one (by norm_num) le_rfl
      rw [h1.1, h1.2, washburnBasinRoot_def]
      norm_num [show (9 : ℝ) + 12 * (3 / 2) - 12 * (3 / 2) ^ 2 = 0 by norm_num]
  · rintro rfl
    have h1 := washburnBasin_bounds_le_one zero_le_one le_rfl
    rw [h1.1, h1.2, washburnBasinRoot_def]
    rw [show (9 : ℝ) + 12 * (1 : ℝ) - 12 * 1 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · intro hI
    have hC_pos : 0 < washburnBasinConst α := by
      rw [washburnBasinConst_eq_poly hα0]
      rcases hI with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have : 0 < 1 - α := by linarith
        positivity
      · have : α - 1 > 0 := by linarith
        have : (1 - α) ^ 2 > 0 := sq_pos_of_ne_zero (by linarith)
        positivity
    have hC_lt : washburnBasinConst α < 1 / 6 := by
      rw [washburnBasinConst_eq_poly hα0]
      have hid : (1 - α) ^ 2 * (2 * α + 1) / 6 = 1 / 6 - α ^ 2 * (3 / 2 - α) / 3 := by ring
      rw [hid]
      rcases hI with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith [sq_pos_of_pos (by linarith : 0 < α)]
    have hmin_pos : 0 < washburnBasinUMin α := by
      by_contra hle; push Not at hle
      have h0 : washburnBasinUMin α = 0 := le_antisymm hle hmin0
      have hmem := (mem_washburnBasin_zero_iff hα0 hα1 0).mpr ⟨h0.le, hmin0.trans h12⟩
      have hV0 : washburnLyapunov 0 0 = 1 / 6 := by simp [washburnLyapunov_def, washburnEnergy_def]
      linarith [hmem.2]
    have hmax_lt : washburnBasinUMax α < 9 / 8 := by
      by_contra hge; push Not at hge
      have heq : washburnBasinUMax α = 9 / 8 := le_antisymm hmax98 hge
      have hmem := (mem_washburnBasin_zero_iff hα0 hα1 (9 / 8)).mpr
        ⟨h12.trans heq.le, heq.ge⟩
      have hV98 : washburnLyapunov (9 / 8) 0 = 1 / 6 := by
        rw [washburnLyapunov_def, washburnEnergy_def, zero_pow two_ne_zero, mul_zero, zero_sub]
        have hsq : Real.sqrt (9 / 8 : ℝ) = 3 / (2 * Real.sqrt 2) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / (2 * Real.sqrt 2))]
          congr 1; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
        rw [hsq]
        have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp; ring
      linarith [hmem.2]
    have hmin_lt : washburnBasinUMin α < washburnBasinUMax α := by
      by_contra hge; push Not at hge
      have heq : washburnBasinUMin α = washburnBasinUMax α := le_antisymm h12 hge
      have hmem_min : (washburnBasinUMin α, 0) ∈ washburnBasin α :=
        (mem_washburnBasin_zero_iff hα0 hα1 _).mpr ⟨le_rfl, h12⟩
      have hmem_max : (washburnBasinUMax α, 0) ∈ washburnBasin α :=
        (mem_washburnBasin_zero_iff hα0 hα1 _).mpr ⟨h12, le_rfl⟩
      have heq_root : α ^ 2 / 2 = washburnBasinRoot α := by
        rcases le_total α 1 with hle1 | hge1
        · obtain ⟨h1, h2⟩ := washburnBasin_bounds_le_one hα0 hle1; linarith
        · obtain ⟨h1, h2⟩ := washburnBasin_bounds_ge_one hge1 hα1; linarith
      obtain ⟨_, hroot⟩ := washburnBasinRoot_eq_half_sq hα1
      rw [hroot] at heq_root
      have hr1_eq : α = (3 - 2 * α + Real.sqrt (9 + 12 * α - 12 * α ^ 2)) / 4 := by
        have hsq : α ^ 2 = ((3 - 2 * α + Real.sqrt (9 + 12 * α - 12 * α ^ 2)) / 4) ^ 2 := by
          linarith
        exact (sq_eq_sq₀ hα0
          (by linarith [Real.sqrt_nonneg (9 + 12 * α - 12 * α ^ 2)])).mp hsq
      set s := Real.sqrt (9 + 12 * α - 12 * α ^ 2)
      have hs_eq : s = 6 * α - 3 := by linarith
      have hs_sq : s ^ 2 = 9 + 12 * α - 12 * α ^ 2 := Real.sq_sqrt (basinDisc_nonneg hα0 hα1)
      have h48 : 48 * α * (1 - α) = 0 := by
        have hsq2 := congrArg (· ^ 2) hs_eq
        rw [hs_sq] at hsq2
        linarith [show (6 * α - 3) ^ 2 = 36 * α ^ 2 - 36 * α + 9 by ring,
          show 48 * α * (1 - α) = 48 * α - 48 * α ^ 2 by ring]
      rcases mul_eq_zero.mp h48 with h1 | h2
      · rcases hI with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
      · rcases hI with ⟨_, hb⟩ | ⟨ha, _⟩ <;> linarith
    exact ⟨hmin_pos, hmin_lt, hmax_lt⟩

/-- Closedness and boundedness (hence compactness) of `washburnBasin α` in `ℝ × ℝ` for
`α ∈ [0, 3 / 2]`. -/
theorem isCompact_washburnBasin {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    IsCompact (washburnBasin α) := by
  have heq : washburnBasin α = {p : ℝ × ℝ | posPartLyapunov p.1 p.2 ≤ washburnBasinConst α} := by
    ext p; exact mem_washburnBasin_iff_posPartLyapunov_le hα0 hα1
  rw [heq]
  have hcl : IsClosed {p : ℝ × ℝ | posPartLyapunov p.1 p.2 ≤ washburnBasinConst α} :=
    isClosed_le continuous_posPartLyapunov continuous_const
  have hC := washburnBasinConst_le_sixth hα0 hα1
  have hbdd : Bornology.IsBounded {p : ℝ × ℝ | posPartLyapunov p.1 p.2 ≤ washburnBasinConst α} := by
    refine Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ) |>.mpr ⟨9 / 8, fun p hp ↦ ?_⟩
    have hp_bas : p ∈ washburnBasin α := (mem_washburnBasin_iff_posPartLyapunov_le hα0 hα1).mpr hp
    have hu_nn : 0 ≤ p.1 := mem_washburnOmega_iff.mp hp_bas.1
    have hV_le : washburnLyapunov p.1 p.2 ≤ 1 / 6 := hp_bas.2.trans hC
    have hv_sq : p.2 ^ 2 ≤ 1 / 3 := by
      have hfac := washburnLyapunov_factorization hu_nn p.2
      have hpot : 0 ≤ (2 * Real.sqrt 2 / 3) * (Real.sqrt p.1 - 1 / Real.sqrt 2) ^ 2 *
          (Real.sqrt p.1 + 1 / (2 * Real.sqrt 2)) := by positivity
      linarith
    have h1 : |p.1| ≤ 9 / 8 := by
      rw [abs_of_nonneg hu_nn]
      have hp0_mem : (p.1, 0) ∈ washburnBasin α := by
        refine ⟨hu_nn, ?_⟩
        have hv0 : 0 ≤ (1 / 2 : ℝ) * p.2 ^ 2 := by positivity
        have hV0 : washburnLyapunov p.1 0 ≤ washburnLyapunov p.1 p.2 := by
          simp only [washburnLyapunov_def, washburnEnergy_def, zero_pow two_ne_zero, mul_zero,
            zero_sub]
          linarith
        exact hV0.trans hp_bas.2
      exact ((mem_washburnBasin_zero_iff hα0 hα1 p.1).mp hp0_mem).2.trans
        (washburnBasin_uMin_uMax_bounds hα0 hα1).2.2.1
    have h2 : |p.2| ≤ 9 / 8 := by
      have hsq_le : p.2 ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by linarith
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by norm_num))
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs] using h1) (by simpa [Real.norm_eq_abs] using h2)
  exact Metric.isCompact_of_isClosed_isBounded hcl hbdd

/-- Forward positive invariance of `washburnBasin α` under `washburnVecField ω β` for `ω > 0`,
`β > 0`, `α ∈ [0, 3 / 2]`. -/
theorem isPositivelyInvariant_washburnBasin {ω β α : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    ODE.IsPositivelyInvariant (washburnVecField ω β) (washburnBasin α) := by
  intro x hx hx0 t ht
  have hanti : AntitoneOn (fun s ↦ posPartLyapunov (x s).1 (x s).2) (Ici 0) := fun a ha b _ hab ↦ by
    have hcont : ContinuousOn (fun s ↦ posPartLyapunov (x s).1 (x s).2) (Ici a) :=
      continuous_posPartLyapunov.continuousOn.comp
        (hx.continuousOn.mono (Ici_subset_Ici.mpr ha)) (mapsTo_univ _ _)
    have hderiv : ∀ s ∈ Ici a, HasDerivWithinAt (fun r ↦ posPartLyapunov (x r).1 (x r).2)
        (-(β / Real.sqrt ω) * (x s).2 ^ 2) (Ici s) s := fun s hs ↦
      hasDerivWithinAt_posPartLyapunov_of_sol (hx.hasDerivWithinAt_Ici (ha.trans hs))
    simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hcont hderiv
        (fun s _ ↦ by rw [neg_zero, zero_mul, neg_mul, neg_nonpos]; positivity) hab
  have hVt : posPartLyapunov (x t).1 (x t).2 ≤ washburnBasinConst α :=
    (hanti le_rfl ht ht).trans ((mem_washburnBasin_iff_posPartLyapunov_le hα0 hα1).mp hx0)
  exact (mem_washburnBasin_iff_posPartLyapunov_le hα0 hα1).mpr hVt

/-- For any `ω > 0`, `β > 0`, and `α ∈ [0, 3 / 2]`, the equilibrium
`washburnEquilibrium = (1 / 2, 0)` is globally asymptotically stable in the basin `washburnBasin α`
for the autonomous system `washburnVecField ω β` (via LaSalle's invariance principle). -/
theorem washburnEquilibrium_isGloballyAsymptoticallyStableIn {ω β α : ℝ} (hω : 0 < ω)
    (hβ : 0 < β) (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    ODE.IsGloballyAsymptoticallyStableIn (washburnVecField ω β) (washburnBasin α)
      washburnEquilibrium := by
  refine ⟨equilibrium_mem_washburnBasin hα0,
    (washburnVecField_isLocallyAsymptoticallyStable hω hβ).isLyapunovStable, fun x hx hx0 ↦ ?_⟩
  let y : ℝ → ℝ × ℝ := fun t ↦ x (t + 1)
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (washburnVecField ω β (y t)) t := fun t ht ↦ by
    have hdx := hx.hasDerivAt (show 0 < t + 1 by linarith)
    simpa only [one_smul, Function.comp_def] using
      hdx.scomp t ((hasDerivAt_id' t).add_const (1 : ℝ))
  have hy0_mem : y 0 ∈ washburnBasin α := by
    simpa only [y, zero_add] using
      isPositivelyInvariant_washburnBasin hω hβ hα0 hα1 x hx hx0 1 zero_le_one
  have hsub : {p : ℝ × ℝ | posPartLyapunov p.1 p.2 ≤ posPartLyapunov (y 0).1 (y 0).2} ⊆
      washburnBasin α := fun p hp ↦
    (mem_washburnBasin_iff_posPartLyapunov_le hα0 hα1).mpr
      (hp.trans ((mem_washburnBasin_iff_posPartLyapunov_le hα0 hα1).mp hy0_mem))
  have hK : IsCompact {p : ℝ × ℝ | posPartLyapunov p.1 p.2 ≤ posPartLyapunov (y 0).1 (y 0).2} :=
    (isCompact_washburnBasin hα0 hα1).of_isClosed_subset
      (isClosed_le continuous_posPartLyapunov continuous_const) hsub
  let W : ℝ × ℝ → ℝ := fun p ↦ (β / Real.sqrt ω) * p.2 ^ 2
  have hW_cont : Continuous W := continuous_const.mul (continuous_snd.pow 2)
  have hy_lim : Tendsto y atTop (𝓝 washburnEquilibrium) :=
    ODE.tendsto_of_lasalle (V := fun p : ℝ × ℝ ↦ posPartLyapunov p.1 p.2)
      (W := W) (vd := fun t ↦ -(β / Real.sqrt ω) * (y t).2 ^ 2)
      (continuous_washburnVecField ω β) hy_deriv continuous_posPartLyapunov hK hW_cont
      (fun p ↦ by dsimp [W]; positivity)
      (fun t ht ↦ (hasDerivAt_posPartLyapunov_of_sol (hy_deriv t ht)).hasDerivWithinAt)
      (fun t _ ↦ by dsimp [W]; linarith)
      fun z hz hz_in t ht ↦ by
        have hv0 : ∀ s ≥ 0, (z s).2 = 0 := fun s hs ↦ by
          have hW0 : (β / Real.sqrt ω) * (z s).2 ^ 2 = 0 := (hz_in s hs).2
          have hcoef : 0 < β / Real.sqrt ω := by positivity
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hW0).resolve_left hcoef.ne')
        have hzv : (fun s ↦ (z s).2) =ᶠ[𝓝 (t + 1)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < t + 1)] with s hs
          exact hv0 s (mem_Ioi.mp hs).le
        have hd1 : HasDerivAt (fun s ↦ (z s).2) 0 (t + 1) :=
          (hasDerivAt_const (t + 1) (0 : ℝ)).congr_of_eventuallyEq hzv
        have hd2 : HasDerivAt (fun s ↦ (z s).2) (1 - (β / Real.sqrt ω) * (z (t + 1)).2 -
            Real.sqrt (2 * (z (t + 1)).1)) (t + 1) :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (t + 1)
            (hz (t + 1) (by linarith))
        have heq_s : 1 - (β / Real.sqrt ω) * (z (t + 1)).2 - Real.sqrt (2 * (z (t + 1)).1) = 0 :=
          hd2.unique hd1
        have hzt1_mem : z (t + 1) ∈ washburnBasin α := hsub (hz_in (t + 1) (by linarith)).1
        have hzt1_eq : z (t + 1) = washburnEquilibrium :=
          (washburnVecField_eq_zero_iff hzt1_mem.1).mp (Prod.ext (hv0 (t + 1) (by linarith)) heq_s)
        have hVt : posPartLyapunov (z t).1 (z t).2 = 0 := by
          have h0_eq : posPartLyapunov (z (t + 1)).1 (z (t + 1)).2 = 0 := by
            rw [hzt1_eq, washburnEquilibrium_def, posPartLyapunov_equilibrium]
          have hd_zero : ∀ s ∈ Ici (0 : ℝ),
              HasDerivWithinAt (fun r ↦ posPartLyapunov (z r).1 (z r).2) 0 (Ici 0) s :=
            fun s hs ↦ by
              have hdz := (hasDerivAt_posPartLyapunov_of_sol (hz s hs)).hasDerivWithinAt.mono
                (subset_univ (Ici (0 : ℝ)))
              rwa [hv0 s hs, zero_pow two_ne_zero, mul_zero] at hdz
          have hconst_V := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
            (fun s hs ↦ (hd_zero s hs).differentiableWithinAt)
            (fun s hs ↦ by
              rw [(hd_zero s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
              simp)
            ht (mem_Ici.mpr (by linarith) : (t + 1 : ℝ) ∈ Ici 0)
          exact hconst_V.trans h0_eq
        by_contra hne
        exact (posPartLyapunov_pos_of_ne hne).ne' hVt
  have hshift : (fun t : ℝ ↦ x t) =ᶠ[atTop] fun t ↦ y (t - 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t _
    dsimp [y]; ring_nf
  have hsub_top : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  exact (Filter.Tendsto.comp hy_lim hsub_top).congr' hshift.symm

/-- Global convergence for any global forward trajectory in `washburnOmega` starting in
`washburnBasin α` (`α ∈ [0, 3 / 2]`). -/
theorem tendsto_washburnEquilibrium_of_mem_washburnBasin {ω β α : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (washburnVecField ω β) washburnOmega (x 0) x)
    (hx0 : x 0 ∈ washburnBasin α) :
    Tendsto x atTop (𝓝 washburnEquilibrium) :=
  (washburnEquilibrium_isGloballyAsymptoticallyStableIn hω hβ hα0 hα1).2.2 x
    (hx.mono_domain (subset_univ _)) hx0

/-- Global convergence (transformed form): for any `ω > 0`, `β > 0`, and `α ∈ [0, 3 / 2]`, the
unique global solution `u` of `IsTransformedWashburnSol ω β α` satisfies `u(s) → 1 / 2` and
`u'(s) → 0` as `s → ∞`. -/
theorem tendsto_transformedWashburnSol {ω β α : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    Tendsto (transformedWashburnSol ω β α) atTop (𝓝 (1 / 2)) ∧
      Tendsto (derivWithin (transformedWashburnSol ω β α) (Ici 0)) atTop (𝓝 0) := by
  have hsol := transformedWashburnSol_isTransformedWashburnSol hω hβ hα0 hα1
  let x : ℝ → ℝ × ℝ := fun s ↦
    (transformedWashburnSol ω β α s, derivWithin (transformedWashburnSol ω β α) (Ici 0) s)
  have hode := (isTransformedWashburnSol_iff_isGlobalForwardODESol hω hβ hα0).mp hsol
  obtain ⟨_, _, _, _, _, hu0, hu'0, _⟩ := hsol
  have hx0_eq : x 0 = (α ^ 2 / 2, 0) := Prod.ext hu0 hu'0
  have hlim := tendsto_washburnEquilibrium_of_mem_washburnBasin hω hβ hα0 hα1 (x := x)
    (by rwa [hx0_eq]) (by rw [hx0_eq]; exact init_mem_washburnBasin)
  exact ⟨continuous_fst.continuousAt.tendsto.comp hlim,
    continuous_snd.continuousAt.tendsto.comp hlim⟩

/-- Global convergence for any solution `u` of `IsTransformedWashburnSol ω β α` (`α ∈ [0, 3 / 2]`).
-/
theorem tendsto_of_isTransformedWashburnSol {ω β α : ℝ} (hα1 : α ≤ 3 / 2) {u : ℝ → ℝ}
    (hu : IsTransformedWashburnSol ω β α u) :
    Tendsto u atTop (𝓝 (1 / 2)) ∧ Tendsto (derivWithin u (Ici 0)) atTop (𝓝 0) := by
  have hω := hu.1; have hβ := hu.2.1; have hα0 := hu.2.2.1
  let x : ℝ → ℝ × ℝ := fun s ↦ (u s, derivWithin u (Ici 0) s)
  have hode := (isTransformedWashburnSol_iff_isGlobalForwardODESol hω hβ hα0).mp hu
  have hx0_eq : x 0 = (α ^ 2 / 2, 0) := Prod.ext hu.2.2.2.2.2.1 hu.2.2.2.2.2.2.1
  have hlim := tendsto_washburnEquilibrium_of_mem_washburnBasin hω hβ hα0 hα1 (x := x)
    (by rwa [hx0_eq]) (by rw [hx0_eq]; exact init_mem_washburnBasin)
  exact ⟨continuous_fst.continuousAt.tendsto.comp hlim,
    continuous_snd.continuousAt.tendsto.comp hlim⟩

/-- Global convergence (inverse dimensionless form): for any `ω > 0`, `β > 0`, and
`α ∈ [0, 3 / 2]` (including `α = 0`), `√(2 u(T / √ω)) → 1` as `T → ∞`. -/
theorem tendsto_inverse_transformedWashburnSol {ω β α : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    Tendsto (fun T ↦ Real.sqrt (2 * transformedWashburnSol ω β α (T / Real.sqrt ω))) atTop
      (𝓝 1) := by
  have h1 := (tendsto_transformedWashburnSol hω hβ hα0 hα1).1
  have hdiv : Tendsto (fun T : ℝ ↦ T / Real.sqrt ω) atTop atTop :=
    Tendsto.atTop_div_const (Real.sqrt_pos.mpr hω) tendsto_id
  have hlim := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul (h1.comp hdiv) :
      Tendsto (fun T ↦ 2 * transformedWashburnSol ω β α (T / Real.sqrt ω)) atTop
        (𝓝 (2 * (1 / 2))))
  simpa only [Function.comp_def, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one] using hlim

/-- Global convergence of `dimensionlessWashburnSol ω β α` to `1` as `T → ∞` for `α ∈ (0, 3 / 2]`.
-/
theorem tendsto_dimensionlessWashburnSol {ω β α : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hα0 : 0 < α) (hα1 : α ≤ 3 / 2) :
    Tendsto (dimensionlessWashburnSol ω β α) atTop (𝓝 1) :=
  tendsto_inverse_transformedWashburnSol hω hβ hα0.le hα1

/-- Global convergence of any `IsDimensionlessWashburnSol ω β α H` (`α ∈ (0, 3 / 2]`) to `1` as
`T → ∞`. -/
theorem tendsto_of_isDimensionlessWashburnSol {ω β α : ℝ} (hα : α ∈ Ioc 0 (3 / 2)) {H : ℝ → ℝ}
    (hH : IsDimensionlessWashburnSol ω β α H) :
    Tendsto H atTop (𝓝 1) := by
  have heq := eqOn_dimensionlessWashburnSol_of_isDimensionlessWashburnSol hα hH
  refine (tendsto_dimensionlessWashburnSol hH.1 hH.2.1 hα.1 hα.2).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (heq hT).symm

/-- Global convergence of any dimensional Washburn solution `h` with `0 < h₀ ≤ (3 / 2) * h_e`
to Jurin's equilibrium height `jurinHeight ρ g R γ θ` as `t → ∞`. -/
theorem tendsto_isDimensionalWashburnSol {ρ μ β g R γ θ h₀ : ℝ}
    (hh₀ : h₀ ∈ Ioc 0 ((3 / 2) * jurinHeight ρ g R γ θ))
    {h : ℝ → ℝ} (hh : IsDimensionalWashburnSol ρ μ β g R γ θ h₀ h) :
    Tendsto h atTop (𝓝 (jurinHeight ρ g R γ θ)) := by
  have hρ := hh.1; have hμ := hh.2.1; have hg := hh.2.2.2.1
  have hR := hh.2.2.2.2.1; have hγ := hh.2.2.2.2.2.1; have hθ := hh.2.2.2.2.2.2.1
  have hhₑ := jurinHeight_pos hρ hg hR hγ hθ
  have hτ := dimTau_pos hρ hμ hg hR hγ hθ
  have hH := (isDimensionalWashburnSol_iff_isDimensionless hρ hμ hg hR hγ hθ h).mp hh
  have hα : h₀ / jurinHeight ρ g R γ θ ∈ Ioc 0 (3 / 2) :=
    ⟨div_pos hh₀.1 hhₑ, (div_le_iff₀ hhₑ).mpr hh₀.2⟩
  have hlim := tendsto_of_isDimensionlessWashburnSol hα hH
  have hdiv : Tendsto (fun t : ℝ ↦ t / dimTau ρ μ g R γ θ) atTop atTop :=
    Tendsto.atTop_div_const hτ tendsto_id
  have hscaled := (hlim.comp hdiv).const_mul (jurinHeight ρ g R γ θ)
  rw [mul_one] at hscaled
  refine hscaled.congr ?_
  intro t; dsimp only [Function.comp_def]
  rw [mul_div_cancel₀ _ hτ.ne', mul_div_cancel₀ _ hhₑ.ne']

end BasinAndConvergence

/-! ### 5. Active Spectral, Basin, and Convergence Witnesses -/

section Witnesses

/-- Active spectral regime witness at `β = 2` (`critOmega 2 = 1`), covering all three regimes
(`ω = 1 / 2` stable node, `ω = 1` stable inflected node with 1D eigenspace `span {(1, -1)}`,
`ω = 2` stable spiral), plus local asymptotic stability and Hartman–Grobman conjugacy for
`washburnVecField`. -/
theorem washburn_spectral_regimes_witness :
    critOmega 2 = 1 ∧
      (ODE.IsGloballyAsymptoticallyStableIn
          (ODE.prodMatrixCLM (washburnLinMatrix (1 / 2) 2)) univ 0 ∧
        ∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧ r₂ < 0 ∧
          ∀ μ : ℂ, ((washburnLinMatrix (1 / 2) 2).map Complex.ofReal).charpoly.eval μ = 0 ↔
            μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ)) ∧
      (∀ μ : ℂ, ((washburnLinMatrix 1 2).map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (-1 : ℂ)) ∧
      (ODE.IsLocallyAsymptoticallyStable (washburnVecField 2 2) washburnEquilibrium ∧
        ∃ (r : ℝ) (φ : _root_.Flow ℝ (ℝ × ℝ)) (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
          0 < r ∧ H 0 = washburnEquilibrium ∧
          _root_.Flow.IsSemiconjugacy H (ODE.prodMatrixCLM (washburnLinMatrix 2 2)).flow φ) := by
  have hcrit : critOmega 2 = 1 := by rw [critOmega_def]; norm_num
  refine ⟨hcrit, ⟨washburnLin_isGloballyAsymptoticallyStableIn (by norm_num) two_pos, ?_⟩, ?_,
    ⟨washburnVecField_isLocallyAsymptoticallyStable two_pos two_pos, ?_⟩⟩
  · rcases washburnLin_spectral_trichotomy (ω := 1 / 2) (β := 2) (by norm_num) two_pos with
      ⟨_, hr12, hr1, hr2, hchar⟩ | ⟨hgt, _⟩ | ⟨heq, _⟩
    · exact ⟨_, _, hr12, hr1, hr2, hchar⟩
    · linarith
    · linarith
  · rcases washburnLin_spectral_trichotomy (ω := 1) (β := 2) one_pos two_pos with
      ⟨hlt, _⟩ | ⟨hgt, _⟩ | ⟨_, hchar⟩
    · linarith
    · linarith
    · exact hchar
  · obtain ⟨r, φ, H, hr, hH0, hsem, _, _⟩ := washburnVecField_local_hartmanGrobman two_pos two_pos
    exact ⟨r, φ, H, hr, hH0, hsem⟩

/-- Active basin and global convergence witnesses at `α = 0`, `α = 1 / 2`, `α = 1`, and `α = 3 / 2`:
verifying exact basin constants, `u_min`/`u_max` intervals, global asymptotic stability of
`washburnEquilibrium`, and convergence of `transformedWashburnSol 1 1 α` and
`dimensionlessWashburnSol 1 1 (1 / 2)`. -/
theorem washburnBasin_and_convergence_witness :
    washburnBasinConst 0 = 1 / 6 ∧
      washburnBasinConst 1 = 0 ∧
      washburnBasinConst (3 / 2) = 1 / 6 ∧
      washburnBasinUMin 0 = 0 ∧ washburnBasinUMax 0 = 9 / 8 ∧
      washburnBasinUMin (3 / 2) = 0 ∧ washburnBasinUMax (3 / 2) = 9 / 8 ∧
      0 < washburnBasinUMin (1 / 2) ∧
      washburnBasinUMin (1 / 2) < washburnBasinUMax (1 / 2) ∧
      washburnBasinUMax (1 / 2) < 9 / 8 ∧
      ODE.IsGloballyAsymptoticallyStableIn (washburnVecField 1 1) (washburnBasin 0)
        washburnEquilibrium ∧
      Tendsto (transformedWashburnSol 1 1 0) atTop (𝓝 (1 / 2)) ∧
      Tendsto (dimensionlessWashburnSol 1 1 (1 / 2)) atTop (𝓝 1) := by
  have hC0 : washburnBasinConst 0 = 1 / 6 := by
    rw [washburnBasinConst_eq_poly le_rfl]; norm_num
  have hC1 : washburnBasinConst 1 = 0 := by
    rw [washburnBasinConst_eq_poly zero_le_one]; norm_num
  have hC32 : washburnBasinConst (3 / 2) = 1 / 6 := by
    rw [washburnBasinConst_eq_poly (by norm_num)]; norm_num
  have h0 := (washburnBasin_uMin_uMax_bounds le_rfl (by norm_num)).2.2.2.1 (Or.inl rfl)
  have h32 := (washburnBasin_uMin_uMax_bounds (by norm_num : (0 : ℝ) ≤ 3 / 2) le_rfl).2.2.2.1
    (Or.inr rfl)
  have h12 := (washburnBasin_uMin_uMax_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).2.2.2.2.2 (Or.inl ⟨by norm_num, by norm_num⟩)
  exact ⟨hC0, hC1, hC32, h0.1, h0.2, h32.1, h32.2, h12.1, h12.2.1, h12.2.2,
    washburnEquilibrium_isGloballyAsymptoticallyStableIn one_pos one_pos le_rfl (by norm_num),
    (tendsto_transformedWashburnSol one_pos one_pos le_rfl (by norm_num)).1,
    tendsto_dimensionlessWashburnSol one_pos one_pos (by norm_num) (by norm_num)⟩

end Witnesses

end CapillaryRiseWithSlip
