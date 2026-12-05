module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.Basic
public import Papers.arxiv_2507_21227.EnergyTethered
public import Papers.arxiv_2507_21227.MaximalSolutionIBVP2
public import Papers.arxiv_2507_21227.FreeRod
public import Papers.arxiv_2507_21227.ConstantCurvature
public import Papers.arxiv_2507_21227.CosmologyEMT
public import Papers.arxiv_2507_21227.FLRWMetricGeometry
public import Papers.arxiv_2507_21227.RodMetricGeometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Tethered Galaxy Problem: Global Existence, Finite-Time Blow-Up, and FLRW Benchmarks

Formalizes Section 5 of Simão Correia, José Natário, and Jorge Drumond Silva, *"Elastic rigid rod
in an expanding universe"*, `arXiv:2507.21227v1`, together with end-to-end FLRW cosmological
benchmarks connecting Sections 1–5, using standard Lean axioms:

1. **Boundary force balance and initial tethered energy**: connection between the geometric force
   balance `∓F = m A` (`RodMetricGeometry.lean`) and `IsSolutionIBVP2` with `σ = μ₀ / m`
   (`isSolutionIBVP2_iff_conformalRod_force_balance`), initial modified energy
   `H_σ(0) = -∫_0^1 K(0, λ) dλ + 4σ` (`tetheredEnergy_zero_eq`), and the energy-to-`L^∞` bound
   (`spatialSupNorm_le_tetheredEnergy_zero_add`).
2. **Global existence for nonpositive or small nonnegative curvature (Theorem 5.1,
   `\label{globalintime2}`)**: global existence `T = ⊤` and uniform `L^∞` bounds when `K̇ ≥ 0` and
   either `K ≤ 0` (`tetheredGalaxy_global_of_nonpos`) or `0 ≤ K ≤ κ ≤ κ₀(σ)`
   (`tetheredGalaxy_global_of_small_nonneg`, `tetheredGalaxy_global_of_arbitrary_bound`), plus a
   counterexample (`tetheredGalaxy_l718_counterexample`) to the intermediate squared display in
   `Expanding_rod.tex:718`.
3. **Finite-time blow-up for large curvature (Theorem 5.2)**: boundary-independent blow-up before
   `τ = 1/2` when `K̇ ≥ 0` and `K ≥ κ > π²` (`tetheredGalaxy_blowup_of_gt_pi_sq`).
4. **Finite-time blow-up for constant positive curvature (Theorem 5.3)**: left boundary sign
   `u(τ, 0) ≤ 0` on `[0, 1]` (`tetheredGalaxy_bdry_left_nonpos`) and blow-up for some
   `0 < K < π²` (`tetheredGalaxy_constCurvature_blowup`).
5. **End-to-end FLRW benchmarks**: joint free-rod (`IBVP`) and tethered-galaxy (`IBVP2`) global
   existence on shifted Einstein–de Sitter `a(t) = (1 + t)^{2/3}` (`K < 0, K̇ > 0`) and small-`H`
   de Sitter `a(t) = e^{Ht}`, plus finite-time blow-up for large-`H` de Sitter (`H > π`).

## Main declarations

- `Papers.«arxiv-2507.21227».tetheredEnergy_zero_eq`,
  `Papers.«arxiv-2507.21227».isSolutionIBVP2_iff_conformalRod_force_balance`,
  `Papers.«arxiv-2507.21227».spatialSupNorm_le_tetheredEnergy_zero_add`.
- `Papers.«arxiv-2507.21227».tetheredGalaxy_global_of_nonpos`,
  `Papers.«arxiv-2507.21227».exists_global_tetheredGalaxy_of_nonpos`,
  `Papers.«arxiv-2507.21227».tetheredGalaxy_l718_counterexample`.
- `Papers.«arxiv-2507.21227».tetheredSmallCurvatureThreshold`,
  `Papers.«arxiv-2507.21227».tetheredGalaxy_global_of_small_nonneg`,
  `Papers.«arxiv-2507.21227».exists_global_tetheredGalaxy_of_small_nonneg`,
  `Papers.«arxiv-2507.21227».tetheredGalaxy_global_of_arbitrary_bound`.
- `Papers.«arxiv-2507.21227».tetheredGalaxy_blowup_of_gt_pi_sq`,
  `Papers.«arxiv-2507.21227».exists_blowup_tetheredGalaxy_of_gt_pi_sq`.
- `Papers.«arxiv-2507.21227».tetheredGalaxy_bdry_left_nonpos`,
  `Papers.«arxiv-2507.21227».tetheredGalaxy_constCurvature_blowup`,
  `Papers.«arxiv-2507.21227».exists_tetheredGalaxy_constCurvature_blowup`.
- `Papers.«arxiv-2507.21227».shiftedEinsteinDeSitterScaleFactor`,
  `Papers.«arxiv-2507.21227».shiftedEinsteinDeSitter_global_freeRod_and_tetheredGalaxy`,
  `Papers.«arxiv-2507.21227».deSitter_global_freeRod_and_tetheredGalaxy`,
  `Papers.«arxiv-2507.21227».deSitter_blowup_freeRod_and_tetheredGalaxy`.

## Source correspondence

- `Expanding_rod.tex`, Section 5 (`\label{section5}`, lines 646–783): IBVP `\eqref{IBVP2}`,
  modified energy `H(τ)`, Theorem `\ref{globalintime2}`, and Theorems 5.2–5.3.

## Formalization notes

- In the proof of Theorem `\ref{globalintime2}` (`Expanding_rod.tex:718`), the intermediate
  display for `K ≤ 0` writes `‖u‖²_{L^∞} ≤ H(0)/(4σ) + H(0)^{1/2}` with an erroneous exponent `2`
  on `‖u‖_{L^∞}` (whereas line 714 gives `‖u‖_{L^∞}` without the square). Theorem
  `\ref{globalintime2}` itself holds with the linear bound `‖u‖_{L^∞} ≤ H(0)/(4σ) + H(0)^{1/2}`
  (`tetheredGalaxy_global_of_nonpos`), while the squared display fails for `σ = 10000`,
  `K ≡ -10000` at `τ = 1/2` (`tetheredGalaxy_l718_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Initial Modified Energy, Force Balance Connection, and `L^∞` Estimate -/

/-- At `τ = 0`, any `C^2` solution of the tethered galaxy IBVP (`\label{IBVP2}`) has initial
modified energy `H_σ(0) = -∫_0^1 K(0, y) dy + 4σ`. -/
theorem tetheredEnergy_zero_eq {σ : ℝ} {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP2 σ K T u) :
    tetheredEnergy σ (timeInterval T) K u 0 = -(∫ y in (0 : ℝ)..1, K (0, y)) + 4 * σ := by
  rw [tetheredEnergy_def, rodEnergy_def]
  have hrod : (∫ y in (0 : ℝ)..1,
      (partialTauOn (timeInterval T) u (0, y) ^ 2 + partialLambda u (0, y) ^ 2 -
        K (0, y) * Real.exp (-2 * u (0, y)))) = -∫ y in (0 : ℝ)..1, K (0, y) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le zero_le_one, ← rodInterval_def] at hy
    have hu0 : u (0, y) = 0 := hu.init_pos y hy
    have hut0 : partialTauOn (timeInterval T) u (0, y) = 0 := hu.init_vel y hy
    have hul0 : partialLambda u (0, y) = 0 := by
      rw [partialLambda_def]
      exact ((hasDerivWithinAt_const y rodInterval (0 : ℝ)).congr hu.init_pos hu0).derivWithin
        (uniqueDiffOn_rodInterval y hy)
    simp [hu0, hut0, hul0]
  rw [hrod, hu.init_pos 0 zero_mem_rodInterval, hu.init_pos 1 one_mem_rodInterval,
    Real.cosh_zero]
  ring

/-- If `σ ≥ 0` and `K ≤ 0` on `[0, ∞) × [0, 1]`, then `H_σ(0) ≥ 0`. -/
theorem tetheredEnergy_zero_nonneg_of_nonpos {σ : ℝ} (hσ : 0 ≤ σ) {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP2 σ K T u) (hK_nonpos : ∀ p ∈ nonnegHalfPlaneStrip, K p ≤ 0) :
    0 ≤ tetheredEnergy σ (timeInterval T) K u 0 := by
  rw [tetheredEnergy_zero_eq hu, ← intervalIntegral.integral_neg]
  have hint : 0 ≤ ∫ y in (0 : ℝ)..1, -K (0, y) :=
    intervalIntegral.integral_nonneg zero_le_one fun y hy ↦
      neg_nonneg.mpr (hK_nonpos (0, y)
        (mem_nonnegHalfPlaneStrip_iff.mpr ⟨le_rfl, by rwa [rodInterval_def]⟩))
  linarith

/-- If `K ≥ 0` on `[0, ∞) × [0, 1]`, then `H_σ(0) ≤ 4σ`. -/
theorem tetheredEnergy_zero_le_four_mul_of_nonneg {σ : ℝ} {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP2 σ K T u) (hK_nonneg : ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ K p) :
    tetheredEnergy σ (timeInterval T) K u 0 ≤ 4 * σ := by
  rw [tetheredEnergy_zero_eq hu]
  have hint : 0 ≤ ∫ y in (0 : ℝ)..1, K (0, y) :=
    intervalIntegral.integral_nonneg zero_le_one fun y hy ↦
      hK_nonneg (0, y) (mem_nonnegHalfPlaneStrip_iff.mpr ⟨le_rfl, by rwa [rodInterval_def]⟩)
  linarith

/-- Equivalence between left-endpoint geometric force balance `-F = m A` at `(τ, 0)` and the
left Robin condition `u'(τ, 0) = (μ₀ / m) sinh u(τ, 0)` for `u ∘ toE2`. -/
theorem tethered_force_balance_left_toE2 {μ₀ m : ℝ} (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ ∞ u) (τ : ℝ) :
    -tetheredRodForce μ₀ u (toE2 (τ, 0)) =
        m • ((conformalRodMetric u hu).leviCivitaConnection (conformalRodFrame u 0) (toE2 (τ, 0))
          (conformalRodFrame u 0 (toE2 (τ, 0)))) ↔
      partialLambda (u ∘ toE2) (τ, 0) = (μ₀ / m) * Real.sinh ((u ∘ toE2) (τ, 0)) := by
  have hud := hu.differentiable (by simp)
  rw [tethered_force_balance_left hm u hu (toE2 (τ, 0)),
    ← partialLambda_comp_toE2 hud (p := (τ, 0)) zero_mem_rodInterval]
  rfl

/-- Equivalence between right-endpoint geometric force balance `F = m A` at `(τ, 1)` and the
right Robin condition `u'(τ, 1) = -(μ₀ / m) sinh u(τ, 1)` for `u ∘ toE2`. -/
theorem tethered_force_balance_right_toE2 {μ₀ m : ℝ} (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ ∞ u) (τ : ℝ) :
    tetheredRodForce μ₀ u (toE2 (τ, 1)) =
        m • ((conformalRodMetric u hu).leviCivitaConnection (conformalRodFrame u 0) (toE2 (τ, 1))
          (conformalRodFrame u 0 (toE2 (τ, 1)))) ↔
      partialLambda (u ∘ toE2) (τ, 1) = -(μ₀ / m) * Real.sinh ((u ∘ toE2) (τ, 1)) := by
  have hud := hu.differentiable (by simp)
  rw [tethered_force_balance_right hm u hu (toE2 (τ, 1)),
    ← partialLambda_comp_toE2 hud (p := (τ, 1)) one_mem_rodInterval]
  rfl

/-- **Geometric equivalence for `\eqref{IBVP2}` (Section 5, lines 650–674)**: for a smooth
conformal factor `u : EuclideanSpace ℝ (Fin 2) → ℝ` and galaxy rest mass `m > 0`, `u ∘ toE2`
solves `IsSolutionIBVP2 (μ₀ / m) K T` iff the conformal rod metric `e^{-2u}(-dτ² + dλ²)` has
Gauss curvature `K`, starts relaxed and stationary at `τ = 0`, and satisfies the proper force
balance `∓F = m A` at the galaxy endpoints `λ = 0, 1`. -/
theorem isSolutionIBVP2_iff_conformalRod_force_balance {μ₀ m : ℝ} (hm : 0 < m)
    (K : ℝ × ℝ → ℝ) {T : ℝ≥0∞} (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ ∞ u) :
    IsSolutionIBVP2 (μ₀ / m) K T (u ∘ toE2) ↔
      (∀ x : EuclideanSpace ℝ (Fin 2), x 0 ∈ timeInterval T → x 1 ∈ rodInterval →
        (conformalRodMetric u hu).sectionalCurvature
            (conformalRodMetric u hu).leviCivitaConnection x
            (conformalRodFrame u 0 x) (conformalRodFrame u 1 x) = K (x 0, x 1)) ∧
        (∀ y ∈ rodInterval, (u ∘ toE2) (0, y) = 0) ∧
        (∀ y ∈ rodInterval, partialTauOn (timeInterval T) (u ∘ toE2) (0, y) = 0) ∧
        (∀ τ ∈ timeInterval T, -tetheredRodForce μ₀ u (toE2 (τ, 0)) =
          m • ((conformalRodMetric u hu).leviCivitaConnection (conformalRodFrame u 0)
            (toE2 (τ, 0)) (conformalRodFrame u 0 (toE2 (τ, 0))))) ∧
        (∀ τ ∈ timeInterval T, tetheredRodForce μ₀ u (toE2 (τ, 1)) =
          m • ((conformalRodMetric u hu).leviCivitaConnection (conformalRodFrame u 0)
            (toE2 (τ, 1)) (conformalRodFrame u 0 (toE2 (τ, 1))))) := by
  have hJ := uniqueDiffOn_timeInterval hT
  have htoE2 : ContDiff ℝ ∞ toE2 := by
    rw [show toE2 = fun p : ℝ × ℝ ↦
        p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext toE2_def]
    exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have hcd2 : ContDiffOn ℝ 2 (u ∘ toE2) (stripDomain T) :=
    ((hu.comp htoE2).of_le (by simp)).contDiffOn
  have hpde := sectionalCurvature_conformalRodMetric_eq_iff_pde hJ K hu
  constructor
  · intro hsol
    exact ⟨hpde.mpr hsol.pde, hsol.init_pos, hsol.init_vel,
      fun τ hτ ↦ (tethered_force_balance_left_toE2 hm hu τ).mpr (hsol.bdry_left τ hτ),
      fun τ hτ ↦ (tethered_force_balance_right_toE2 hm hu τ).mpr (hsol.bdry_right τ hτ)⟩
  · rintro ⟨hcurv, hi0, hit, hfl, hfr⟩
    exact ⟨hT, hcd2, hpde.mp hcurv, hi0, hit,
      fun τ hτ ↦ (tethered_force_balance_left_toE2 hm hu τ).mp (hfl τ hτ),
      fun τ hτ ↦ (tethered_force_balance_right_toE2 hm hu τ).mp (hfr τ hτ)⟩

/-- Energy-to-`L^∞` estimate (`Expanding_rod.tex:706,714`): for any `σ > 0`, `C^2` solution
of `\eqref{IBVP2}`, `K̇ ≥ 0`, and `τ ∈ [0, T)`, setting
`R_τ = H_σ(0) + ∫_0^1 K(τ, y) e^{-2 u(τ, y)} dy`, we have `0 ≤ R_τ` and
`‖u(τ, ·)‖_{L^∞} ≤ R_τ / (4σ) + √(R_τ)`. -/
theorem spatialSupNorm_le_tetheredEnergy_zero_add {σ : ℝ} (hσ : 0 < σ)
    {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞} (hu : IsSolutionIBVP2 σ K T u)
    (hK : IsTimeMonotoneCurvature K) {τ : ℝ} (hτ : τ ∈ timeInterval T) :
    let R := tetheredEnergy σ (timeInterval T) K u 0 +
      ∫ y in (0 : ℝ)..1, K (τ, y) * Real.exp (-2 * u (τ, y))
    0 ≤ R ∧ spatialSupNorm u τ ≤ R / (4 * σ) + Real.sqrt R := by
  intro R
  let J : Set ℝ := timeInterval T
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_timeInterval hu.pos_T
  have hu_strip : ContDiffOn ℝ 1 u (J ×ˢ rodInterval) := by
    rw [← stripDomain_def]; exact hu.contDiffOn.of_le one_le_two
  have hu_slice : ContDiffOn ℝ 1 (fun y ↦ u (τ, y)) rodInterval :=
    hu_strip.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨hτ, hy⟩
  have hsup := spatialSupNorm_le_cosh_add_sqrt_l2 hu_slice
  have hK_cont : ContinuousOn K (J ×ˢ rodInterval) :=
    (isTimeMonotoneCurvature_iff.mp hK).1.continuousOn.mono fun p hp ↦
      mem_nonnegHalfPlaneStrip_iff.mpr ⟨(mem_timeInterval_iff.mp hp.1).1, hp.2⟩
  have htau_sq : IntervalIntegrable (fun y ↦ partialTauOn J u (τ, y) ^ 2) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (((continuousOn_partialTauOn hJ hu_strip).pow 2).comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        ⟨hτ, by rwa [mem_rodInterval_iff]⟩)
  have hlam_sq : IntervalIntegrable (fun y ↦ partialLambda u (τ, y) ^ 2) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (((continuousOn_partialLambda hJ hu_strip).pow 2).comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        ⟨hτ, by rwa [mem_rodInterval_iff]⟩)
  have hpot : IntervalIntegrable (fun y ↦ K (τ, y) * Real.exp (-2 * u (τ, y))) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (((hK_cont.mul (Real.continuous_exp.comp_continuousOn
        (hu_strip.continuousOn.const_smul (-2 : ℝ)))).comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        ⟨hτ, by rwa [mem_rodInterval_iff]⟩))
  let E := tetheredEnergy σ J K u τ + ∫ y in (0 : ℝ)..1, K (τ, y) * Real.exp (-2 * u (τ, y))
  have hE_eq : E =
      (∫ y in (0 : ℝ)..1, (partialTauOn J u (τ, y) ^ 2 + partialLambda u (τ, y) ^ 2)) +
        2 * σ * (Real.cosh (u (τ, 0)) + Real.cosh (u (τ, 1))) := by
    dsimp only [E]
    rw [tetheredEnergy_def, rodEnergy_def,
      intervalIntegral.integral_sub (htau_sq.add hlam_sq) hpot]
    ring
  have hkin_nn : 0 ≤ ∫ y in (0 : ℝ)..1,
      (partialTauOn J u (τ, y) ^ 2 + partialLambda u (τ, y) ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hbd_nn : 0 ≤ 2 * σ * (Real.cosh (u (τ, 0)) + Real.cosh (u (τ, 1))) :=
    mul_nonneg (by linarith) (add_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)
  have hE_nn : 0 ≤ E := by rw [hE_eq]; exact add_nonneg hkin_nn hbd_nn
  have hanti := tetheredEnergy_antitone hu hK le_rfl (mem_timeInterval_iff.mp hτ).1 hτ
  have hER : E ≤ R := add_le_add hanti le_rfl
  have hR_nn : 0 ≤ R := hE_nn.trans hER
  have hcosh_le : (Real.cosh (u (τ, 0)) + Real.cosh (u (τ, 1))) / 2 ≤ R / (4 * σ) := by
    have h1 : 2 * σ * (Real.cosh (u (τ, 0)) + Real.cosh (u (τ, 1))) ≤ R := by linarith
    rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith
  have hl2_le : ∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2 ≤ R := by
    have hm : ∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2 ≤
        ∫ y in (0 : ℝ)..1, (partialTauOn J u (τ, y) ^ 2 + partialLambda u (τ, y) ^ 2) :=
      intervalIntegral.integral_mono_on zero_le_one hlam_sq (htau_sq.add hlam_sq) fun y _ ↦
        le_add_of_nonneg_left (sq_nonneg _)
    linarith
  exact ⟨hR_nn, hsup.trans (add_le_add hcosh_le (Real.sqrt_le_sqrt hl2_le))⟩

/-! ### 2. Theorem 5.1: Global Existence and Boundedness for IBVP2 -/

/-- **Theorem 5.1, Part (a) (`\label{globalintime2}`)**: if `σ > 0`, `K̇ ≥ 0`, and `K ≤ 0` on
`[0, ∞) × [0, 1]`, then any maximal solution `(T, u)` of `\eqref{IBVP2}` exists globally in time
(`T = ⊤`) and satisfies `‖u(τ, ·)‖_{L^∞} ≤ H_σ(0) / (4σ) + √(H_σ(0))` for all `τ ≥ 0`. -/
theorem tetheredGalaxy_global_of_nonpos {σ : ℝ} (hσ : 0 < σ) {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hK : IsTimeMonotoneCurvature K)
    (hK_nonpos : ∀ p ∈ nonnegHalfPlaneStrip, K p ≤ 0)
    (hmax : IsMaximalSolutionIBVP2 σ K T u) :
    T = ⊤ ∧ ∀ τ : ℝ, 0 ≤ τ →
      spatialSupNorm u τ ≤
        tetheredEnergy σ (timeInterval T) K u 0 / (4 * σ) +
          Real.sqrt (tetheredEnergy σ (timeInterval T) K u 0) := by
  have hu := hmax.toIsSolution
  have hK_c1 : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip := (isTimeMonotoneCurvature_iff.mp hK).1
  have hbdd : ∀ τ ∈ timeInterval T, spatialSupNorm u τ ≤
      tetheredEnergy σ (timeInterval T) K u 0 / (4 * σ) +
        Real.sqrt (tetheredEnergy σ (timeInterval T) K u 0) := fun τ hτ ↦ by
    have hpot_nonpos : ∫ y in (0 : ℝ)..1, K (τ, y) * Real.exp (-2 * u (τ, y)) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg zero_le_one fun y hy ↦
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (hK_nonpos (τ, y) (mem_nonnegHalfPlaneStrip_iff.mpr
            ⟨(mem_timeInterval_iff.mp hτ).1, by rwa [rodInterval_def]⟩))
          (Real.exp_pos _).le)
    obtain ⟨hR_nn, hsup⟩ := spatialSupNorm_le_tetheredEnergy_zero_add hσ hu hK hτ
    have hR_le : tetheredEnergy σ (timeInterval T) K u 0 +
        ∫ y in (0 : ℝ)..1, K (τ, y) * Real.exp (-2 * u (τ, y)) ≤
        tetheredEnergy σ (timeInterval T) K u 0 := by linarith
    exact hsup.trans (add_le_add (div_le_div_of_nonneg_right hR_le (by positivity))
      (Real.sqrt_le_sqrt hR_le))
  have hT_top : T = ⊤ := isMaximalSolutionIBVP2_global_of_bdd hK_c1 hmax hbdd
  refine ⟨hT_top, fun τ hτ ↦ hbdd τ ?_⟩
  rw [hT_top, timeInterval_top]
  exact hτ

/-- Global existence and uniform boundedness for `\eqref{IBVP2}` when `σ > 0`, `K̇ ≥ 0`, and
`K ≤ 0`. -/
theorem exists_global_tetheredGalaxy_of_nonpos {σ : ℝ} (hσ : 0 < σ) {K : ℝ × ℝ → ℝ}
    (hK : IsTimeMonotoneCurvature K)
    (hK_nonpos : ∀ p ∈ nonnegHalfPlaneStrip, K p ≤ 0) :
    ∃ u : ℝ × ℝ → ℝ, IsMaximalSolutionIBVP2 σ K ⊤ u ∧
      0 ≤ tetheredEnergy σ (timeInterval ⊤) K u 0 ∧
      ∀ τ : ℝ, 0 ≤ τ →
        spatialSupNorm u τ ≤
          tetheredEnergy σ (timeInterval ⊤) K u 0 / (4 * σ) +
            Real.sqrt (tetheredEnergy σ (timeInterval ⊤) K u 0) := by
  obtain ⟨T, u, hmax⟩ := exists_isMaximalSolutionIBVP2 σ (isTimeMonotoneCurvature_iff.mp hK).1
  obtain ⟨rfl, hbdd⟩ := tetheredGalaxy_global_of_nonpos hσ hK hK_nonpos hmax
  exact ⟨u, hmax, tetheredEnergy_zero_nonneg_of_nonpos hσ.le hmax.toIsSolution hK_nonpos, hbdd⟩

/-- **Counterexample to the intermediate squared display (`Expanding_rod.tex:718`)**: for
`σ = 10000` and constant `K ≡ -10000 ≤ 0`, the global solution of `\eqref{IBVP2}` equals
`log(cosh(100 τ))` on `cauchyDevInit`, giving `‖u(1/2, ·)‖_{L^∞}² > 49² = 2401`, whereas
`H_σ(0)/(4σ) + √(H_σ(0)) = 5/4 + √50000 < 227`. -/
theorem tetheredGalaxy_l718_counterexample :
    ∃ (σ : ℝ) (K : ℝ × ℝ → ℝ) (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ) (τ : ℝ),
      0 < σ ∧ IsTimeMonotoneCurvature K ∧
        (∀ p ∈ nonnegHalfPlaneStrip, K p ≤ 0) ∧
        IsMaximalSolutionIBVP2 σ K T u ∧
        0 ≤ τ ∧
        ¬ (spatialSupNorm u τ ^ 2 ≤
          tetheredEnergy σ (timeInterval T) K u 0 / (4 * σ) +
            Real.sqrt (tetheredEnergy σ (timeInterval T) K u 0)) := by
  let σ : ℝ := 10000
  let K : ℝ × ℝ → ℝ := fun _ ↦ -(10000 : ℝ)
  have hK_c1 : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip := contDiffOn_const
  have hK : IsTimeMonotoneCurvature K := isTimeMonotoneCurvature_iff.mpr ⟨hK_c1, fun p hp ↦ by
    rw [partialTauOn_def]
    have h0 : derivWithin (fun _ : ℝ ↦ -(10000 : ℝ)) (Set.Ici 0) p.1 = 0 :=
      (hasDerivWithinAt_const p.1 (Set.Ici 0) (-(10000 : ℝ))).derivWithin
        (uniqueDiffOn_Ici 0 p.1 (mem_nonnegHalfPlaneStrip_iff.mp hp).1)
    rw [h0]⟩
  have hK_nonpos : ∀ p ∈ nonnegHalfPlaneStrip, K p ≤ 0 := fun _ _ ↦ by dsimp [K]; norm_num
  obtain ⟨u, hmax, _, _⟩ := exists_global_tetheredGalaxy_of_nonpos (σ := σ) (by norm_num) hK
    hK_nonpos
  have hu := hmax.toIsSolution
  let uex : ℝ × ℝ → ℝ := fun q ↦ Real.log (Real.cosh (100 * q.1))
  have hJ : UniqueDiffOn ℝ (timeInterval ⊤) := uniqueDiffOn_timeInterval hu.pos_T
  have huex_c2 : ContDiffOn ℝ 2 uex (stripDomain ⊤) :=
    ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)).log
      (fun q ↦ (Real.cosh_pos _).ne')).contDiffOn
  have hptau_uex : ∀ q ∈ timeInterval ⊤ ×ˢ rodInterval,
      partialTauOn (timeInterval ⊤) uex q =
        100 * Real.sinh (100 * q.1) / Real.cosh (100 * q.1) := fun q hq ↦ by
    rw [partialTauOn_def]
    have harg : HasDerivAt (fun r : ℝ ↦ 100 * r) 100 q.1 := by
      simpa using (hasDerivAt_id q.1).const_mul (100 : ℝ)
    have hd : HasDerivAt (fun r ↦ uex (r, q.2))
        (100 * Real.sinh (100 * q.1) / Real.cosh (100 * q.1)) q.1 :=
      ((harg.cosh).log (Real.cosh_pos _).ne').congr_deriv (by ring)
    exact hd.hasDerivWithinAt.derivWithin (hJ q.1 hq.1)
  have hplam_uex : ∀ q ∈ timeInterval ⊤ ×ˢ rodInterval, partialLambda uex q = 0 := fun q hq ↦ by
    rw [partialLambda_def]
    exact (hasDerivWithinAt_const q.2 rodInterval (uex q)).derivWithin
      (uniqueDiffOn_rodInterval q.2 hq.2)
  have huex_pde : SatisfiesWavePDEOn (timeInterval ⊤) K uex := by
    rw [satisfiesWavePDEOn_def]; intro q hq
    have harg : HasDerivAt (fun r : ℝ ↦ 100 * r) 100 q.1 := by
      simpa using (hasDerivAt_id q.1).const_mul (100 : ℝ)
    have hd2 : HasDerivAt (fun r ↦ 100 * Real.sinh (100 * r) / Real.cosh (100 * r))
        (10000 / Real.cosh (100 * q.1) ^ 2) q.1 := by
      refine (((harg.sinh.const_mul 100).div harg.cosh (Real.cosh_pos _).ne')).congr_deriv ?_
      have hid := Real.cosh_sq_sub_sinh_sq (100 * q.1)
      field_simp [(Real.cosh_pos (100 * q.1)).ne']
      linear_combination 10000 * hid
    have htau_sq :
        partialTauSqOn (timeInterval ⊤) uex q = 10000 / Real.cosh (100 * q.1) ^ 2 := by
      rw [partialTauSqOn_def, partialTauOn_def]
      have hcongr : Set.EqOn (fun r ↦ partialTauOn (timeInterval ⊤) uex (r, q.2))
          (fun r ↦ 100 * Real.sinh (100 * r) / Real.cosh (100 * r)) (timeInterval ⊤) :=
        fun r hr ↦ hptau_uex (r, q.2) ⟨hr, hq.2⟩
      exact (hd2.hasDerivWithinAt.congr hcongr (hcongr hq.1)).derivWithin (hJ q.1 hq.1)
    have hlam_sq : partialLambdaSq uex q = 0 := by
      rw [partialLambdaSq_def, partialLambda_def]
      have h0 : Set.EqOn (fun y ↦ partialLambda uex (q.1, y)) (fun _ ↦ (0 : ℝ)) rodInterval :=
        fun y hy ↦ hplam_uex (q.1, y) ⟨hq.1, hy⟩
      exact ((hasDerivWithinAt_const q.2 rodInterval (0 : ℝ)).congr h0 (h0 hq.2)).derivWithin
        (uniqueDiffOn_rodInterval q.2 hq.2)
    have hexp : Real.exp (-2 * uex q) = (Real.cosh (100 * q.1) ^ 2)⁻¹ := by
      dsimp only [uex]
      rw [show -2 * Real.log (Real.cosh (100 * q.1)) =
          -((2 : ℕ) : ℝ) * Real.log (Real.cosh (100 * q.1)) by norm_num,
        neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (Real.cosh_pos _)]
    rw [htau_sq, hlam_sq, hexp]; dsimp only [K]; ring
  have huex_wave := huex_pde.satisfiesCharacteristicWaveOn (convex_timeInterval ⊤)
    (interior_timeInterval_nonempty hu.pos_T) continuousOn_const (by rwa [← stripDomain_def])
  have huniq := eqOn_cauchyDevOn_of_characteristicWave hu.pos_T continuousOn_const
    (hu.contDiffOn.of_le one_le_two) (huex_c2.of_le one_le_two)
    (hu.satisfiesCharacteristicWaveOn continuousOn_const) huex_wave
    (zero_mem_timeInterval_iff.mpr hu.pos_T) (by simp : (1 / 2 : ℝ) ∈ timeInterval ⊤)
    zero_mem_rodInterval one_mem_rodInterval zero_le_one
    (fun y hy ↦ by rw [hu.init_pos y (by rwa [rodInterval_def])]; simp [uex])
    (fun y hy ↦ by
      have hy_rod : y ∈ rodInterval := by rwa [rodInterval_def]
      rw [hu.init_vel y hy_rod, hptau_uex (0, y) ⟨zero_mem_timeInterval_iff.mpr hu.pos_T, hy_rod⟩]
      simp)
  have hmid_mem : (1 / 2, 1 / 2) ∈ cauchyDevOn 0 0 1 ∩ ({τ : ℝ | τ ≤ 1 / 2} ×ˢ Set.univ) :=
    ⟨mem_cauchyDevOn_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, trivial⟩
  have hu_mid : u (1 / 2, 1 / 2) = Real.log (Real.cosh 50) := by
    have heq := huniq hmid_mem
    dsimp only [uex] at heq; norm_num at heq; exact heq
  have h49_lt : (49 : ℝ) < u (1 / 2, 1 / 2) := by
    have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      have hsq : (9 / 4 : ℝ) ≤ Real.exp (1 / 2) ^ 2 := by nlinarith
      have he1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      linarith
    have hexp49 : Real.exp 49 * 2 < Real.cosh 50 * 2 := by
      have h50 : Real.exp 50 = Real.exp 49 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [Real.cosh_eq, show (Real.exp 50 + Real.exp (-50)) / 2 * 2 =
        Real.exp 50 + Real.exp (-50) by ring, h50]
      linarith [mul_lt_mul_of_pos_left hexp1 (Real.exp_pos 49), Real.exp_pos (-50)]
    have hlt_cosh : Real.exp 49 < Real.cosh 50 := by linarith
    rw [hu_mid, ← Real.log_exp 49]
    exact Real.log_lt_log (Real.exp_pos 49) hlt_cosh
  have hsup_gt : (2401 : ℝ) < spatialSupNorm u (1 / 2) ^ 2 := by
    have hu_slice : ContinuousOn (fun y ↦ u (1 / 2, y)) rodInterval :=
      (hu.contDiffOn.of_le one_le_two).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun y hy ↦ mem_stripDomain_iff.mpr ⟨by simp, hy⟩)
    have habs : (49 : ℝ) < spatialSupNorm u (1 / 2) :=
      h49_lt.trans_le ((le_abs_self _).trans
        (abs_le_spatialSupNorm hu_slice (mem_rodInterval_iff.mpr ⟨by norm_num, by norm_num⟩)))
    nlinarith
  have hH0 : tetheredEnergy σ (timeInterval ⊤) K u 0 = 50000 := by
    rw [tetheredEnergy_zero_eq hu]
    dsimp only [K, σ]; norm_num
  have hsqrt_lt : Real.sqrt 50000 < 225 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  refine ⟨σ, K, ⊤, u, 1 / 2, by norm_num, hK, hK_nonpos, hmax, by norm_num, ?_⟩
  rw [hH0]
  dsimp only [σ]
  linarith

/-- Explicit threshold `κ₀(σ) = min σ (1/8) * exp(-2 (2 √σ + 2))` for global existence in
Theorem 5.1 Part (b) (`\label{globalintime2}`). -/
def tetheredSmallCurvatureThreshold (σ : ℝ) : ℝ :=
  min σ (1 / 8) * Real.exp (-2 * (2 * Real.sqrt σ + 2))

theorem tetheredSmallCurvatureThreshold_def (σ : ℝ) :
    tetheredSmallCurvatureThreshold σ =
      min σ (1 / 8) * Real.exp (-2 * (2 * Real.sqrt σ + 2)) := by
  rfl

@[simp]
theorem tetheredSmallCurvatureThreshold_apply (σ : ℝ) :
    tetheredSmallCurvatureThreshold σ =
      min σ (1 / 8) * Real.exp (-2 * (2 * Real.sqrt σ + 2)) := by
  rfl

/-- Positivity of `tetheredSmallCurvatureThreshold σ` when `σ > 0`. -/
theorem tetheredSmallCurvatureThreshold_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < tetheredSmallCurvatureThreshold σ := by
  rw [tetheredSmallCurvatureThreshold_def]
  exact mul_pos (lt_min hσ (by norm_num)) (Real.exp_pos _)

private theorem tetheredGalaxy_global_of_strict_ineq {σ x₀ : ℝ} (hσ : 0 < σ) (hx₀_pos : 0 < x₀)
    {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞} {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hK : IsTimeMonotoneCurvature K)
    (hK_bnd : ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ K p ∧ K p ≤ κ)
    (hmax : IsMaximalSolutionIBVP2 σ K T u)
    (hstrict : (4 * σ + κ * Real.exp (2 * x₀)) / (4 * σ) +
      Real.sqrt (4 * σ + κ * Real.exp (2 * x₀)) < x₀) :
    T = ⊤ ∧ ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm u τ < x₀ := by
  have hu := hmax.toIsSolution
  have hK_c1 : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip := (isTimeMonotoneCurvature_iff.mp hK).1
  have hu_strip : ContDiffOn ℝ 1 u (timeInterval T ×ˢ rodInterval) := by
    rw [← stripDomain_def]; exact hu.contDiffOn.of_le one_le_two
  have hH0_le : tetheredEnergy σ (timeInterval T) K u 0 ≤ 4 * σ :=
    tetheredEnergy_zero_le_four_mul_of_nonneg hu fun p hp ↦ (hK_bnd p hp).1
  have hineq : ∀ τ ∈ timeInterval T,
      let x := spatialSupNorm u τ
      x ≤ (4 * σ + κ * Real.exp (2 * x)) / (4 * σ) +
        Real.sqrt (4 * σ + κ * Real.exp (2 * x)) := fun τ hτ ↦ by
    have hK_slice : ContinuousOn (fun y ↦ K (τ, y)) rodInterval :=
      hK_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        mem_nonnegHalfPlaneStrip_iff.mpr ⟨(mem_timeInterval_iff.mp hτ).1, hy⟩
    have hu_slice : ContinuousOn (fun y ↦ u (τ, y)) rodInterval :=
      hu_strip.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hτ, hy⟩
    have hpot : IntervalIntegrable (fun y ↦ K (τ, y) * Real.exp (-2 * u (τ, y))) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        ((hK_slice.mul (Real.continuous_exp.comp_continuousOn
          (hu_slice.const_smul (-2 : ℝ)))).mono (by rw [rodInterval_def]))
    have hint_le : (∫ y in (0 : ℝ)..1, K (τ, y) * Real.exp (-2 * u (τ, y))) ≤
        κ * Real.exp (2 * spatialSupNorm u τ) := by
      have hm := intervalIntegral.integral_mono_on zero_le_one hpot intervalIntegrable_const
        fun y hy ↦ by
          have hy_rod : y ∈ rodInterval := by rwa [rodInterval_def]
          have hKp := hK_bnd (τ, y)
            (mem_nonnegHalfPlaneStrip_iff.mpr ⟨(mem_timeInterval_iff.mp hτ).1, hy_rod⟩)
          have hexp_le : Real.exp (-2 * u (τ, y)) ≤ Real.exp (2 * spatialSupNorm u τ) :=
            Real.exp_le_exp.mpr (by
              linarith [neg_le_abs (u (τ, y)), abs_le_spatialSupNorm hu_slice hy_rod])
          exact mul_le_mul hKp.2 hexp_le (Real.exp_pos _).le hκ0
      simpa using hm
    have hR_le : tetheredEnergy σ (timeInterval T) K u 0 +
        ∫ y in (0 : ℝ)..1, K (τ, y) * Real.exp (-2 * u (τ, y)) ≤
        4 * σ + κ * Real.exp (2 * spatialSupNorm u τ) := add_le_add hH0_le hint_le
    obtain ⟨_, hsup⟩ := spatialSupNorm_le_tetheredEnergy_zero_add hσ hu hK hτ
    exact hsup.trans (add_le_add (div_le_div_of_nonneg_right hR_le (by positivity))
      (Real.sqrt_le_sqrt hR_le))
  have hlt : ∀ τ ∈ timeInterval T, spatialSupNorm u τ < x₀ := fun τ hτ ↦ by
    by_contra! hge
    have hsup_cont : ContinuousOn (spatialSupNorm u) (Set.Icc 0 τ) :=
      (continuousOn_spatialSupNorm hu_strip.continuousOn).mono (Icc_subset_timeInterval hτ)
    have h0 : spatialSupNorm u 0 = 0 := spatialSupNorm_eq_zero_of_forall_zero hu.init_pos
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc (mem_timeInterval_iff.mp hτ).1 hsup_cont
      ⟨by rw [h0]; exact hx₀_pos.le, hge⟩
    have hs_ineq := hineq s (Icc_subset_timeInterval hτ hs_mem)
    dsimp only at hs_ineq; rw [hs_eq] at hs_ineq; linarith
  have hT_top : T = ⊤ :=
    isMaximalSolutionIBVP2_global_of_bdd hK_c1 hmax (M := x₀) fun τ hτ ↦ (hlt τ hτ).le
  refine ⟨hT_top, fun τ hτ ↦ hlt τ ?_⟩
  rw [hT_top, timeInterval_top]; exact hτ

/-- **Theorem 5.1, Part (b) (`\label{globalintime2}`)**: for `σ > 0` and any `0 ≤ κ ≤ κ₀(σ)`,
if `K̇ ≥ 0` and `0 ≤ K ≤ κ` on `[0, ∞) × [0, 1]`, then any maximal solution `(T, u)` of
`\eqref{IBVP2}` exists globally in time (`T = ⊤`) and satisfies
`‖u(τ, ·)‖_{L^∞} < 2 √σ + 2` for all `τ ≥ 0`. -/
theorem tetheredGalaxy_global_of_small_nonneg {σ : ℝ} (hσ : 0 < σ)
    {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ_le : κ ≤ tetheredSmallCurvatureThreshold σ)
    (hK : IsTimeMonotoneCurvature K)
    (hK_bnd : ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ K p ∧ K p ≤ κ)
    (hmax : IsMaximalSolutionIBVP2 σ K T u) :
    T = ⊤ ∧ ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm u τ < 2 * Real.sqrt σ + 2 := by
  let x₀ : ℝ := 2 * Real.sqrt σ + 2
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  refine tetheredGalaxy_global_of_strict_ineq hσ hx₀_pos hκ0 hK hK_bnd hmax ?_
  let ε : ℝ := κ * Real.exp (2 * x₀)
  have hε_le_min : ε ≤ min σ (1 / 8) := by
    have h1 : κ ≤ min σ (1 / 8) * Real.exp (-2 * x₀) := hκ_le
    calc ε ≤ (min σ (1 / 8) * Real.exp (-2 * x₀)) * Real.exp (2 * x₀) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = min σ (1 / 8) * Real.exp (-2 * x₀ + 2 * x₀) := by rw [mul_assoc, ← Real.exp_add]
      _ = min σ (1 / 8) := by rw [show -2 * x₀ + 2 * x₀ = 0 by ring, Real.exp_zero, mul_one]
  have hε_σ : ε ≤ σ := hε_le_min.trans (min_le_left _ _)
  have hε_18 : ε ≤ 1 / 8 := hε_le_min.trans (min_le_right _ _)
  have hdiv_le : (4 * σ + ε) / (4 * σ) ≤ 5 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hsqrt_lt : Real.sqrt (4 * σ + ε) < 2 * Real.sqrt σ + 1 / 2 := by
    refine Real.sqrt_lt' (by positivity) |>.mpr ?_
    have hsq : (2 * Real.sqrt σ + 1 / 2) ^ 2 = 4 * σ + 2 * Real.sqrt σ + 1 / 4 := by
      rw [add_sq, mul_pow, Real.sq_sqrt hσ.le]; ring
    rw [hsq]; linarith [Real.sqrt_pos.mpr hσ]
  change (4 * σ + ε) / (4 * σ) + Real.sqrt (4 * σ + ε) < x₀
  dsimp only [x₀]; linarith

/-- Global existence and uniform boundedness for `\eqref{IBVP2}` when `σ > 0`, `K̇ ≥ 0`, and
`0 ≤ K ≤ κ ≤ κ₀(σ)`. -/
theorem exists_global_tetheredGalaxy_of_small_nonneg {σ : ℝ} (hσ : 0 < σ) {K : ℝ × ℝ → ℝ}
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ_le : κ ≤ tetheredSmallCurvatureThreshold σ)
    (hK : IsTimeMonotoneCurvature K)
    (hK_bnd : ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ K p ∧ K p ≤ κ) :
    ∃ u : ℝ × ℝ → ℝ, IsMaximalSolutionIBVP2 σ K ⊤ u ∧
      ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm u τ < 2 * Real.sqrt σ + 2 := by
  obtain ⟨T, u, hmax⟩ := exists_isMaximalSolutionIBVP2 σ (isTimeMonotoneCurvature_iff.mp hK).1
  obtain ⟨rfl, hlt⟩ := tetheredGalaxy_global_of_small_nonneg hσ hκ0 hκ_le hK hK_bnd hmax
  exact ⟨u, hmax, hlt⟩

/-- **Theorem 5.1, arbitrary-cutoff form (`Expanding_rod.tex:738-749`)**: for any `σ > 0` and any
target bound `x₀ > 2 √σ + 1`, there exists `κ₀ > 0` such that whenever `K̇ ≥ 0` and
`0 ≤ K ≤ κ ≤ κ₀`, every maximal solution of `\eqref{IBVP2}` is global (`T = ⊤`) and satisfies
`‖u(τ, ·)‖_{L^∞} < x₀` for all `τ ≥ 0`. -/
theorem tetheredGalaxy_global_of_arbitrary_bound {σ x₀ : ℝ} (hσ : 0 < σ)
    (hx₀ : 2 * Real.sqrt σ + 1 < x₀) :
    ∃ κ₀ > 0, ∀ {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞} {κ : ℝ},
      0 ≤ κ → κ ≤ κ₀ → IsTimeMonotoneCurvature K →
      (∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ K p ∧ K p ≤ κ) →
      IsMaximalSolutionIBVP2 σ K T u →
      T = ⊤ ∧ ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm u τ < x₀ := by
  let δ : ℝ := x₀ - (2 * Real.sqrt σ + 1)
  have hδ : 0 < δ := sub_pos.mpr hx₀
  let ε₀ : ℝ := min (2 * σ * δ) (δ * Real.sqrt σ + δ ^ 2 / 4)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  let κ₀ : ℝ := ε₀ * Real.exp (-2 * x₀)
  refine ⟨κ₀, mul_pos hε₀ (Real.exp_pos _), fun {K u T κ} hκ0 hκ_le hK hK_bnd hmax ↦ ?_⟩
  have hx₀_pos : 0 < x₀ := by linarith [Real.sqrt_nonneg σ]
  refine tetheredGalaxy_global_of_strict_ineq hσ hx₀_pos hκ0 hK hK_bnd hmax ?_
  let ε : ℝ := κ * Real.exp (2 * x₀)
  have hε_le : ε ≤ ε₀ := by
    calc ε ≤ (ε₀ * Real.exp (-2 * x₀)) * Real.exp (2 * x₀) :=
          mul_le_mul_of_nonneg_right hκ_le (Real.exp_pos _).le
      _ = ε₀ * Real.exp (-2 * x₀ + 2 * x₀) := by rw [mul_assoc, ← Real.exp_add]
      _ = ε₀ := by rw [show -2 * x₀ + 2 * x₀ = 0 by ring, Real.exp_zero, mul_one]
  have hε_nonneg : 0 ≤ ε := mul_nonneg hκ0 (Real.exp_pos _).le
  have hdiv_le : (4 * σ + ε) / (4 * σ) ≤ 1 + δ / 2 := by
    have h1 : ε ≤ 2 * σ * δ := hε_le.trans (min_le_left _ _)
    rw [div_le_iff₀ (by positivity)]; linarith
  have hsqrt_lt : Real.sqrt (4 * σ + ε) < 2 * Real.sqrt σ + δ / 2 := by
    refine Real.sqrt_lt' (by positivity) |>.mpr ?_
    have h1 : ε ≤ δ * Real.sqrt σ + δ ^ 2 / 4 := hε_le.trans (min_le_right _ _)
    have hsq : (2 * Real.sqrt σ + δ / 2) ^ 2 = 4 * σ + 2 * δ * Real.sqrt σ + δ ^ 2 / 4 := by
      rw [add_sq, mul_pow, Real.sq_sqrt hσ.le]; ring
    rw [hsq]; linarith [mul_pos hδ (Real.sqrt_pos.mpr hσ)]
  change (4 * σ + ε) / (4 * σ) + Real.sqrt (4 * σ + ε) < x₀
  dsimp only [δ] at hdiv_le hsqrt_lt; linarith

/-! ### 3. Theorem 5.2: Finite-Time Blow-Up for `K ≥ κ > π²` -/

/-- **Theorem 5.2**: for every `σ : ℝ`, if `K̇ ≥ 0` and `K ≥ κ > π²` on `[0, ∞) × [0, 1]`, then
any maximal solution `(T, u)` of the tethered galaxy IBVP (`\label{IBVP2}`) blows up in finite
time before `τ = 1/2`, with `T ≤ π / (2 √κ) < 1/2`. -/
theorem tetheredGalaxy_blowup_of_gt_pi_sq (σ : ℝ) {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞} {κ : ℝ}
    (hK : IsTimeMonotoneCurvature K) (hκ : Real.pi ^ 2 < κ)
    (hK_ge : ∀ p ∈ nonnegHalfPlaneStrip, κ ≤ K p)
    (hmax : IsMaximalSolutionIBVP2 σ K T u) :
    T ≤ ENNReal.ofReal (Real.pi / (2 * Real.sqrt κ)) ∧
      T < ENNReal.ofReal (1 / 2) ∧ T < ⊤ ∧ BlowsUpAt u T.toReal := by
  have hu := hmax.toIsSolution
  have hK_c1 : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip := (isTimeMonotoneCurvature_iff.mp hK).1
  have hK_strip : ContinuousOn K (stripDomain T) := hK_c1.continuousOn.mono fun p hp ↦
    mem_nonnegHalfPlaneStrip_iff.mpr
      ⟨(mem_timeInterval_iff.mp (mem_stripDomain_iff.mp hp).1).1, (mem_stripDomain_iff.mp hp).2⟩
  have hnot := not_mem_timeInterval_of_ge_pi_sq hu.pos_T hK_c1.continuousOn hκ hK_ge
    (hu.contDiffOn.of_le one_le_two) (hu.satisfiesCharacteristicWaveOn hK_strip)
    hu.init_pos hu.init_vel
  obtain ⟨hle, hlt_half, htop⟩ := lifespan_lt_half_of_ge_pi_sq hκ hnot
  have hblow : BlowsUpAt u T.toReal := by
    rcases isMaximalSolutionIBVP2_blowup_alternative hK_c1 hmax with rfl | hb
    · exact False.elim (lt_irrefl (⊤ : ℝ≥0∞) htop)
    · exact hb
  exact ⟨hle, hlt_half, htop, hblow⟩

/-- Existence of a finite-time blowing-up maximal solution to `\eqref{IBVP2}` whenever `K̇ ≥ 0`
and `K ≥ κ > π²`. -/
theorem exists_blowup_tetheredGalaxy_of_gt_pi_sq (σ : ℝ) {K : ℝ × ℝ → ℝ} {κ : ℝ}
    (hK : IsTimeMonotoneCurvature K) (hκ : Real.pi ^ 2 < κ)
    (hK_ge : ∀ p ∈ nonnegHalfPlaneStrip, κ ≤ K p) :
    ∃ (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ),
      IsMaximalSolutionIBVP2 σ K T u ∧
        T ≤ ENNReal.ofReal (Real.pi / (2 * Real.sqrt κ)) ∧
        T < ENNReal.ofReal (1 / 2) ∧ T < ⊤ ∧ BlowsUpAt u T.toReal := by
  obtain ⟨T, u, hmax⟩ := exists_isMaximalSolutionIBVP2 σ (isTimeMonotoneCurvature_iff.mp hK).1
  exact ⟨T, u, hmax, tetheredGalaxy_blowup_of_gt_pi_sq σ hK hκ hK_ge hmax⟩

/-! ### 4. Theorem 5.3: Finite-Time Blow-Up for Constant Curvature `0 < K < π²` -/

/-- **Theorem 5.3 boundary sign lemma**: for `σ ≥ 0`, `0 < K < π²`, and any solution
`IsSolutionIBVP2 σ (fun _ ↦ K) T u`, the left galaxy endpoint satisfies `u(τ, 0) ≤ 0` for all
`τ ∈ [0, T) ∩ [0, 1]`. -/
theorem tetheredGalaxy_bdry_left_nonpos {σ K : ℝ} (hσ : 0 ≤ σ) (hK0 : 0 < K)
    (hKpi : K < Real.pi ^ 2) {T : ℝ≥0∞} {u : ℝ × ℝ → ℝ}
    (hu : IsSolutionIBVP2 σ (fun _ ↦ K) T u) :
    ∀ τ ∈ timeInterval T, τ ≤ 1 → u (τ, 0) ≤ 0 := by
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  have hsK_lt : Real.sqrt K < Real.pi :=
    (sq_lt_sq₀ hsK_pos.le Real.pi_pos.le).mp (by rwa [Real.sq_sqrt hK0.le])
  have hu1 : ContDiffOn ℝ 1 u (stripDomain T) := hu.contDiffOn.of_le one_le_two
  have hw := hu.satisfiesCharacteristicWaveOn continuousOn_const
  have hdiff_le : ∀ τ ∈ timeInterval T, τ ≤ 1 →
      partialTauOn (timeInterval T) u (τ, 0) + σ * Real.sinh (u (τ, 0)) ≤ 0 := fun τ hτ hτ1 ↦ by
    have hτ0 : 0 ≤ τ := (mem_timeInterval_iff.mp hτ).1
    have hB : (τ, 0) ∈ regionB := mem_regionB_iff.mpr ⟨le_rfl, hτ0, by linarith⟩
    have hnp := nullPlusOn_le_on_regionB hK0 hKpi hu.pos_T hu1 hw hu.init_pos hu.init_vel
      (τ, 0) hB hτ
    have hθ_nn : 0 ≤ Real.sqrt K * ((τ + 0) / 2) := by positivity
    have hθ_lt : Real.sqrt K * ((τ + 0) / 2) < Real.pi / 2 := by nlinarith
    have htan_nn : 0 ≤ Real.tan (Real.sqrt K * ((τ + 0) / 2)) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith [Real.pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).le
    have hnp0 : nullPlusOn (timeInterval T) u (τ, 0) ≤ 0 :=
      hnp.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsK_pos.le) htan_nn)
    rw [nullPlusOn_def, hu.bdry_left τ hτ] at hnp0
    exact hnp0
  have hu1p : ContDiffOn ℝ 1 u (timeInterval T ×ˢ rodInterval) := by
    rwa [← stripDomain_def]
  have hJ := uniqueDiffOn_timeInterval hu.pos_T
  intro τ₁ hτ₁ hτ₁_le
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hsub : Set.Icc 0 τ₁ ⊆ timeInterval T := Icc_subset_timeInterval hτ₁
    have hcont : ContinuousOn (fun s ↦ u (s, 0)) (Set.Icc 0 τ₁) :=
      hu1p.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hsub hs, zero_mem_rodInterval⟩
    have hanti : AntitoneOn (fun s ↦ u (s, 0)) (Set.Icc 0 τ₁) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ₁) hcont
        (fun s hs ↦ ((hasDerivWithinAt_partialTauOn hJ hu1p (p := (s, 0))
          ⟨hsub (interior_subset hs), zero_mem_rodInterval⟩).mono hsub).mono interior_subset)
        (fun s hs ↦ by
          have hsI := interior_subset hs
          have hd := hdiff_le s (hsub hsI) (hsI.2.trans hτ₁_le)
          simpa using hd)
    have hle := hanti ⟨le_rfl, (mem_timeInterval_iff.mp hτ₁).1⟩
      ⟨(mem_timeInterval_iff.mp hτ₁).1, le_rfl⟩ (mem_timeInterval_iff.mp hτ₁).1
    dsimp only at hle
    rwa [hu.init_pos 0 zero_mem_rodInterval] at hle
  · by_contra! hpos
    have hτ₁_pos : 0 < τ₁ := by
      rcases eq_or_lt_of_le (mem_timeInterval_iff.mp hτ₁).1 with rfl | hlt
      · linarith [hu.init_pos 0 zero_mem_rodInterval]
      · exact hlt
    have hsub : Set.Icc 0 τ₁ ⊆ timeInterval T := Icc_subset_timeInterval hτ₁
    have hcont : ContinuousOn (fun s ↦ u (s, 0)) (Set.Icc 0 τ₁) :=
      hu1p.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hsub hs, zero_mem_rodInterval⟩
    obtain ⟨τₘ, hτₘ_mem, hτₘ_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨τ₁, right_mem_Icc.mpr hτ₁_pos.le⟩ hcont
    have hτₘ_pos_val : 0 < u (τₘ, 0) := hpos.trans_le (hτₘ_max ⟨hτ₁_pos.le, le_rfl⟩)
    have hτₘ_pos : 0 < τₘ := by
      rcases eq_or_lt_of_le hτₘ_mem.1 with h0 | hlt
      · rw [← h0, hu.init_pos 0 zero_mem_rodInterval] at hτₘ_pos_val; linarith
      · exact hlt
    have hτₘ_T : τₘ ∈ timeInterval T := hsub hτₘ_mem
    have hdiff_neg : partialTauOn (timeInterval T) u (τₘ, 0) < 0 := by
      have hle := hdiff_le τₘ hτₘ_T (hτₘ_mem.2.trans hτ₁_le)
      have hsinh_pos : 0 < σ * Real.sinh (u (τₘ, 0)) :=
        mul_pos hσ_pos (Real.sinh_pos_iff.mpr hτₘ_pos_val)
      linarith
    have hderiv : HasDerivWithinAt (fun s ↦ u (s, 0)) (partialTauOn (timeInterval T) u (τₘ, 0))
        (Set.Iio τₘ) τₘ := by
      have hd :=
        hasDerivWithinAt_partialTauOn hJ hu1p (p := (τₘ, 0)) ⟨hτₘ_T, zero_mem_rodInterval⟩
      exact (hd.mono hsub).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Set.Ioi 0, isOpen_Ioi, hτₘ_pos, fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hτₘ_mem.2⟩⟩)
    have htend : Tendsto (slope (fun s ↦ u (s, 0)) τₘ) (𝓝[<] τₘ)
        (𝓝 (partialTauOn (timeInterval T) u (τₘ, 0))) := by
      have hts := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
      have heq : (Set.Iio τₘ \ {τₘ}) = Set.Iio τₘ := by ext s; simp
      rwa [heq] at hts
    have hslope_nn : ∀ᶠ s in 𝓝[<] τₘ, 0 ≤ slope (fun s ↦ u (s, 0)) τₘ s := by
      filter_upwards [Ioo_mem_nhdsLT hτₘ_pos] with s hs
      rw [slope_def_field]
      have hnum : u (s, 0) - u (τₘ, 0) ≤ 0 :=
        sub_nonpos.mpr (hτₘ_max ⟨hs.1.le, hs.2.le.trans hτₘ_mem.2⟩)
      exact div_nonneg_of_nonpos hnum (sub_nonpos.mpr hs.2.le)
    have hd_nn : 0 ≤ partialTauOn (timeInterval T) u (τₘ, 0) :=
      ge_of_tendsto htend hslope_nn
    linarith

/-- **Theorem 5.3**: for every `σ ≥ 0`, there exists a constant positive curvature `0 < K < π²`
such that every maximal solution `(T, u)` of the tethered galaxy IBVP (`\label{IBVP2}`) blows up
in finite time (`T < ⊤` and `BlowsUpAt u T.toReal`). -/
theorem tetheredGalaxy_constCurvature_blowup {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ K : ℝ, 0 < K ∧ K < Real.pi ^ 2 ∧
      ∀ T u, IsMaximalSolutionIBVP2 σ (fun _ ↦ K) T u → T < ⊤ ∧ BlowsUpAt u T.toReal := by
  obtain ⟨K, hK0, hKpi, β, _, hbd⟩ := exists_constantCurvature_lt_pi_sq_blowup_of_bdry_nonpos
  refine ⟨K, hK0, hKpi, fun T u hmax ↦ ?_⟩
  have hsol := hmax.toIsSolution
  have hT_lt : T < ⊤ :=
    (hbd hsol.pos_T (hsol.contDiffOn.of_le one_le_two)
      (hsol.satisfiesCharacteristicWaveOn continuousOn_const) hsol.init_pos hsol.init_vel
      (tetheredGalaxy_bdry_left_nonpos hσ hK0 hKpi hsol)).2
  refine ⟨hT_lt, ?_⟩
  rcases isMaximalSolutionIBVP2_blowup_alternative contDiffOn_const hmax with rfl | hblow
  · exact absurd rfl hT_lt.ne
  · exact hblow

/-- Existence of a finite-time blowing-up maximal solution `(T, u)` to `\eqref{IBVP2}` for some
constant positive curvature `0 < K < π²` when `σ ≥ 0`. -/
theorem exists_tetheredGalaxy_constCurvature_blowup {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ K : ℝ, 0 < K ∧ K < Real.pi ^ 2 ∧
      ∃ T u, IsMaximalSolutionIBVP2 σ (fun _ ↦ K) T u ∧ T < ⊤ ∧ BlowsUpAt u T.toReal := by
  obtain ⟨K, hK0, hKpi, hfor⟩ := tetheredGalaxy_constCurvature_blowup hσ
  obtain ⟨T, u, hmax⟩ := exists_isMaximalSolutionIBVP2 σ (K := fun _ ↦ K) contDiffOn_const
  exact ⟨K, hK0, hKpi, T, u, hmax, hfor T u hmax⟩

/-! ### 5. Joint Non-Vacuity FLRW Benchmarks (Sections 1–5 End-to-End) -/

/-- **Shifted Einstein–de Sitter witness**: `a(t) = (1 + t)^{2/3}`, `ρ(t) = 1 / (6π(1 + t)²)`,
`Λ = 0` satisfies `IsFLRWScaleFactor` while remaining smooth across `t = 0`. -/
theorem shiftedEinsteinDeSitterScaleFactor :
    IsFLRWScaleFactor (fun t ↦ (1 + t) ^ ((2 : ℝ) / 3))
      (fun t ↦ 1 / (6 * Real.pi * (1 + t) ^ 2)) 0 where
  contDiffOn_a _ ht := ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne
    (by dsimp [id]; linarith [Set.mem_Ioi.mp ht])).contDiffWithinAt
  contDiffOn_rho t ht := by
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hden : 6 * Real.pi * (1 + t) ^ 2 ≠ 0 := by have := Real.pi_pos; positivity
    exact ((contDiffAt_const (c := (1 : ℝ))).div ((contDiffAt_const (c := 6 * Real.pi)).mul
      ((contDiffAt_const.add contDiffAt_id).pow 2)) hden).contDiffWithinAt
  a_pos t ht := Real.rpow_pos_of_pos (by linarith) _
  rho_nonneg t ht := by have := Real.pi_pos; positivity
  strictMonoOn_a t₁ ht₁ t₂ _ hlt :=
    Real.rpow_lt_rpow (by linarith [Set.mem_Ioi.mp ht₁]) (by linarith) (by norm_num)
  unbounded_a M := by
    let u : ℝ := max M 0 + 1
    have hu1 : 1 ≤ u := by simp [u]
    refine ⟨u ^ 3, by positivity, ?_⟩
    have hlt : u ^ 3 < 1 + u ^ 3 := by linarith
    have hpow : (u ^ 3) ^ ((2 : ℝ) / 3) = u ^ 2 := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_natCast]
    have hrpow : u ^ 2 < (1 + u ^ 3) ^ ((2 : ℝ) / 3) := by
      rw [← hpow]
      exact Real.rpow_lt_rpow (by positivity) hlt (by norm_num)
    have hle : u ≤ u ^ 2 := by nlinarith
    linarith [le_max_left M 0]
  friedmann_accel t ht := by
    have heq : deriv (fun s : ℝ ↦ (1 + s) ^ ((2 : ℝ) / 3)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ ((2 : ℝ) / 3) * (1 + s) ^ ((2 : ℝ) / 3 - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add 1
      have hds : HasDerivAt (fun r : ℝ ↦ (1 + r) ^ ((2 : ℝ) / 3))
          (((2 : ℝ) / 3) * (1 + s) ^ ((2 : ℝ) / 3 - 1) * 1) s :=
        (Real.hasDerivAt_rpow_const (Or.inl (by linarith [Set.mem_Ioi.mp hs]))).comp s hd1
      simpa using hds.deriv
    have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ ((2 : ℝ) / 3) * (1 + s) ^ ((2 : ℝ) / 3 - 1))
        (((2 : ℝ) / 3) * (((2 : ℝ) / 3 - 1) * (1 + t) ^ ((2 : ℝ) / 3 - 1 - 1) * 1)) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl (by linarith))).comp t hd1).const_mul ((2 : ℝ) / 3)
    rw [heq.deriv_eq, hd2.deriv]
    have h1t : 0 < 1 + t := by linarith
    have hexp : (1 + t) ^ ((2 : ℝ) / 3 - 1 - 1) / (1 + t) ^ ((2 : ℝ) / 3) = ((1 + t) ^ 2)⁻¹ := by
      rw [← Real.rpow_sub h1t,
        show (2 : ℝ) / 3 - 1 - 1 - (2 : ℝ) / 3 = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg h1t.le, Real.rpow_natCast]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc ((2 : ℝ) / 3) * (((2 : ℝ) / 3 - 1) * (1 + t) ^ ((2 : ℝ) / 3 - 1 - 1) * 1) /
            (1 + t) ^ ((2 : ℝ) / 3)
        = ((2 : ℝ) / 3 * ((2 : ℝ) / 3 - 1)) *
            ((1 + t) ^ ((2 : ℝ) / 3 - 1 - 1) / (1 + t) ^ ((2 : ℝ) / 3)) := by ring
      _ = ((2 : ℝ) / 3 * ((2 : ℝ) / 3 - 1)) * ((1 + t) ^ 2)⁻¹ := by rw [hexp]
      _ = -(4 * Real.pi * (1 / (6 * Real.pi * (1 + t) ^ 2))) / 3 + 0 / 3 := by
        field_simp [h1t.ne']; ring
  friedmann_mass t ht := by
    have heq :
        (fun s : ℝ ↦ 1 / (6 * Real.pi * (1 + s) ^ 2) * ((1 + s) ^ ((2 : ℝ) / 3)) ^ 3) =ᶠ[𝓝 t]
        fun _ ↦ 1 / (6 * Real.pi) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      have hs1 : 0 < 1 + s := by linarith [Set.mem_Ioi.mp hs]
      have hs3 : ((1 + s) ^ ((2 : ℝ) / 3)) ^ 3 = (1 + s) ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hs1.le]
        norm_num [Real.rpow_natCast]
      rw [hs3]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hs1.ne']
    rw [heq.deriv_eq, deriv_const']

/-- Gauss curvature `K(t) = -2 / (9 (1 + t)²)` of the shifted Einstein–de Sitter universe for all
`t > -1` (in particular all `t ≥ 0`). -/
theorem flrwCurvature_shiftedEinsteinDeSitter {t : ℝ} (ht : -1 < t) :
    flrwCurvature (fun s ↦ (1 + s) ^ ((2 : ℝ) / 3)) t = -2 / (9 * (1 + t) ^ 2) := by
  have h1t : 0 < 1 + t := by linarith
  have heq : deriv (fun s : ℝ ↦ (1 + s) ^ ((2 : ℝ) / 3)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ((2 : ℝ) / 3) * (1 + s) ^ ((2 : ℝ) / 3 - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    have hds : HasDerivAt (fun r : ℝ ↦ (1 + r) ^ ((2 : ℝ) / 3))
        (((2 : ℝ) / 3) * (1 + s) ^ ((2 : ℝ) / 3 - 1) * 1) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (by linarith [Set.mem_Ioi.mp hs]))).comp s hd1
    simpa using hds.deriv
  have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ ((2 : ℝ) / 3) * (1 + s) ^ ((2 : ℝ) / 3 - 1))
      (((2 : ℝ) / 3) * (((2 : ℝ) / 3 - 1) * (1 + t) ^ ((2 : ℝ) / 3 - 1 - 1) * 1)) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl h1t.ne')).comp t hd1).const_mul ((2 : ℝ) / 3)
  rw [flrwCurvature_apply, heq.deriv_eq, hd2.deriv]
  have hexp : (1 + t) ^ ((2 : ℝ) / 3 - 1 - 1) / (1 + t) ^ ((2 : ℝ) / 3) = ((1 + t) ^ 2)⁻¹ := by
    rw [← Real.rpow_sub h1t, show (2 : ℝ) / 3 - 1 - 1 - (2 : ℝ) / 3 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg h1t.le, Real.rpow_natCast]
  calc ((2 : ℝ) / 3) * (((2 : ℝ) / 3 - 1) * (1 + t) ^ ((2 : ℝ) / 3 - 1 - 1) * 1) /
          (1 + t) ^ ((2 : ℝ) / 3)
      = ((2 : ℝ) / 3 * ((2 : ℝ) / 3 - 1)) *
          ((1 + t) ^ ((2 : ℝ) / 3 - 1 - 1) / (1 + t) ^ ((2 : ℝ) / 3)) := by ring
    _ = ((2 : ℝ) / 3 * ((2 : ℝ) / 3 - 1)) * ((1 + t) ^ 2)⁻¹ := by rw [hexp]
    _ = -2 / (9 * (1 + t) ^ 2) := by field_simp [h1t.ne']; ring

/-- Positive curvature derivative `K̇(t) = 4 / (9 (1 + t)³) > 0` for the shifted Einstein–de
Sitter universe on `t > -1`. -/
theorem deriv_flrwCurvature_shiftedEinsteinDeSitter {t : ℝ} (ht : -1 < t) :
    deriv (flrwCurvature (fun s ↦ (1 + s) ^ ((2 : ℝ) / 3))) t = 4 / (9 * (1 + t) ^ 3) := by
  have h1t : 0 < 1 + t := by linarith
  have heq : flrwCurvature (fun s ↦ (1 + s) ^ ((2 : ℝ) / 3)) =ᶠ[𝓝 t]
      fun s ↦ -2 / (9 * (1 + s) ^ 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact flrwCurvature_shiftedEinsteinDeSitter hs
  have hd : HasDerivAt (fun s : ℝ ↦ -2 / (9 * (1 + s) ^ 2)) (4 / (9 * (1 + t) ^ 3)) t := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hd_den : HasDerivAt (fun s : ℝ ↦ 9 * (1 + s) ^ 2) (9 * (2 * (1 + t) * 1)) t := by
      simpa using ((hd1.pow 2).const_mul 9)
    have hq := (hasDerivAt_const t (-2 : ℝ)).div hd_den (by positivity)
    convert hq using 1
    field_simp [h1t.ne']; ring
  rw [heq.deriv_eq, hd.deriv]

/-- The shifted Einstein–de Sitter curvature field `K(τ, λ) = flrwCurvature ((1 + ·)^{2/3}) τ`
satisfies `IsTimeMonotoneCurvature K` and `K ≤ 0` on `[0, ∞) × [0, 1]`. -/
theorem isTimeMonotoneCurvature_shiftedEinsteinDeSitter :
    let K : ℝ × ℝ → ℝ := fun p ↦ flrwCurvature (fun s ↦ (1 + s) ^ ((2 : ℝ) / 3)) p.1
    IsTimeMonotoneCurvature K ∧ ∀ p ∈ nonnegHalfPlaneStrip, K p ≤ 0 := by
  intro K
  have hK_eq : ∀ p ∈ nonnegHalfPlaneStrip, K p = -2 / (9 * (1 + p.1) ^ 2) := fun p hp ↦
    flrwCurvature_shiftedEinsteinDeSitter (by linarith [(mem_nonnegHalfPlaneStrip_iff.mp hp).1])
  have hK_c1 : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip := by
    have hrat : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ -2 / (9 * (1 + p.1) ^ 2))
        nonnegHalfPlaneStrip := fun p hp ↦ by
      have hp0 : 0 ≤ p.1 := (mem_nonnegHalfPlaneStrip_iff.mp hp).1
      have hden : 9 * (1 + p.1) ^ 2 ≠ 0 := by positivity
      exact ((contDiffAt_const (c := (-2 : ℝ))).div ((contDiffAt_const (c := (9 : ℝ))).mul
        ((contDiffAt_const.add contDiffAt_fst).pow 2)) hden).contDiffWithinAt
    exact hrat.congr hK_eq
  refine ⟨isTimeMonotoneCurvature_iff.mpr ⟨hK_c1, fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
  · have hp0 : 0 ≤ p.1 := (mem_nonnegHalfPlaneStrip_iff.mp hp).1
    have hd : HasDerivAt (fun s : ℝ ↦ flrwCurvature (fun r ↦ (1 + r) ^ ((2 : ℝ) / 3)) s)
        (4 / (9 * (1 + p.1) ^ 3)) p.1 := by
      have hev : flrwCurvature (fun r ↦ (1 + r) ^ ((2 : ℝ) / 3)) =ᶠ[𝓝 p.1]
          fun s ↦ -2 / (9 * (1 + s) ^ 2) := by
        filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (-1 : ℝ) < p.1)] with s hs
        exact flrwCurvature_shiftedEinsteinDeSitter hs
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 p.1 := by
        simpa using (hasDerivAt_id p.1).const_add 1
      have hd_den : HasDerivAt (fun s : ℝ ↦ 9 * (1 + s) ^ 2) (9 * (2 * (1 + p.1) * 1)) p.1 := by
        simpa using ((hd1.pow 2).const_mul 9)
      have hq := (hasDerivAt_const p.1 (-2 : ℝ)).div hd_den (by positivity)
      exact (hq.congr_deriv (by
        field_simp [(by linarith : 0 < 1 + p.1).ne']; ring)).congr_of_eventuallyEq hev
    rw [partialTauOn_def]
    have heq_w : Set.EqOn (fun τ ↦ K (τ, p.2))
        (fun τ ↦ flrwCurvature (fun r ↦ (1 + r) ^ ((2 : ℝ) / 3)) τ) (Set.Ici 0) :=
      fun _ _ ↦ rfl
    rw [(hd.hasDerivWithinAt.congr heq_w rfl).derivWithin (uniqueDiffOn_Ici 0 p.1 hp0)]
    positivity
  · rw [hK_eq p hp]
    have hp0 : 0 ≤ p.1 := (mem_nonnegHalfPlaneStrip_iff.mp hp).1
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

/-- **End-to-end FLRW benchmark 1 (Shifted Einstein–de Sitter)**: for `a(t) = (1 + t)^{2/3}`,
`ρ(t) = 1 / (6π(1 + t)²)`, `Λ = 0`, `K(τ, λ) = -2 / (9(1 + τ)²)`, and any `σ > 0`, BOTH the
free-endpoint elastic rod IBVP (`\label{IBVP}`) and the tethered galaxy IBVP (`\label{IBVP2}`)
admit global-in-time (`T = ⊤`), uniformly bounded maximal solutions with `H(0) = 2/9` and
`H_σ(0) = 2/9 + 4σ`. -/
theorem shiftedEinsteinDeSitter_global_freeRod_and_tetheredGalaxy {σ : ℝ} (hσ : 0 < σ) :
    let a : ℝ → ℝ := fun t ↦ (1 + t) ^ ((2 : ℝ) / 3)
    let ρ : ℝ → ℝ := fun t ↦ 1 / (6 * Real.pi * (1 + t) ^ 2)
    let K : ℝ × ℝ → ℝ := fun p ↦ flrwCurvature a p.1
    IsFLRWScaleFactor a ρ 0 ∧
      (∀ t ≥ 0, K (t, 0) = -2 / (9 * (1 + t) ^ 2)) ∧
      (∃ u_free : ℝ × ℝ → ℝ, IsMaximalSolutionIBVP K ⊤ u_free ∧
        rodEnergy (timeInterval ⊤) K u_free 0 = 2 / 9 ∧
        ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm u_free τ ≤ Real.sqrt (2 / 9)) ∧
      (∃ u_teth : ℝ × ℝ → ℝ, IsMaximalSolutionIBVP2 σ K ⊤ u_teth ∧
        tetheredEnergy σ (timeInterval ⊤) K u_teth 0 = 2 / 9 + 4 * σ ∧
        ∀ τ : ℝ, 0 ≤ τ →
          spatialSupNorm u_teth τ ≤ (2 / 9 + 4 * σ) / (4 * σ) + Real.sqrt (2 / 9 + 4 * σ)) := by
  intro a ρ K
  obtain ⟨hK_mono, hK_nonpos⟩ := isTimeMonotoneCurvature_shiftedEinsteinDeSitter
  obtain ⟨u_free, hmax_f, _, hbdd_f⟩ := exists_global_freeRod_of_nonpos hK_mono hK_nonpos
  obtain ⟨u_teth, hmax_t, _, hbdd_t⟩ :=
    exists_global_tetheredGalaxy_of_nonpos hσ hK_mono hK_nonpos
  have hint0 : (∫ y in (0 : ℝ)..1, K (0, y)) = -2 / 9 := by
    have hconst : ∀ y : ℝ, K (0, y) = -2 / 9 := fun y ↦ by
      dsimp only [K, a]
      simpa using flrwCurvature_shiftedEinsteinDeSitter (t := 0) (by norm_num)
    simp [hconst]
  have hH_f : rodEnergy (timeInterval ⊤) K u_free 0 = 2 / 9 := by
    rw [rodEnergy_zero_eq hmax_f.toIsSolution, hint0]; norm_num
  have hH_t : tetheredEnergy σ (timeInterval ⊤) K u_teth 0 = 2 / 9 + 4 * σ := by
    rw [tetheredEnergy_zero_eq hmax_t.toIsSolution, hint0]; norm_num
  rw [hH_f] at hbdd_f
  rw [hH_t] at hbdd_t
  exact ⟨shiftedEinsteinDeSitterScaleFactor,
    fun t ht ↦ flrwCurvature_shiftedEinsteinDeSitter (by linarith),
    ⟨u_free, hmax_f, hH_f, hbdd_f⟩,
    ⟨u_teth, hmax_t, hH_t, hbdd_t⟩⟩

/-- **End-to-end FLRW benchmark 2a (Small-`H` de Sitter)**: for `a(t) = e^{Ht}` (`H > 0`),
`ρ ≡ 0`, `Λ = 3 H²`, and `σ > 0`, whenever `H² ≤ tetheredSmallCurvatureThreshold σ` (which also
implies `H² < e^{-2}`), the 2D FLRW metric `flrw2DMetric` has constant sectional curvature `H²`,
and BOTH the free-endpoint rod IBVP (`\label{IBVP}`) and the tethered galaxy IBVP
(`\label{IBVP2}`) admit global-in-time (`T = ⊤`), uniformly bounded maximal solutions
(`‖u‖_{L^∞} < 1` and `‖u‖_{L^∞} < 2 √σ + 2`, respectively). -/
theorem deSitter_global_freeRod_and_tetheredGalaxy {σ H : ℝ} (hσ : 0 < σ) (hH : 0 < H)
    (hH_small : H ^ 2 ≤ tetheredSmallCurvatureThreshold σ) :
    let a : ℝ → ℝ := fun t ↦ Real.exp (H * t)
    let K : ℝ × ℝ → ℝ := fun p ↦ flrwCurvature a p.1
    have ha : ContDiff ℝ ∞ a := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hapos : ∀ t, 0 < a t := fun t ↦ Real.exp_pos (H * t)
    IsFLRWScaleFactor a (fun _ ↦ 0) (3 * H ^ 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (flrw2DMetric a ha hapos).sectionalCurvature
            (flrw2DMetric a ha hapos).leviCivitaConnection x
            (flrw2DFrame a 0 x) (flrw2DFrame a 1 x) = H ^ 2) ∧
      (∃ u_free : ℝ × ℝ → ℝ, IsMaximalSolutionIBVP K ⊤ u_free ∧
        ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm u_free τ < 1) ∧
      (∃ u_teth : ℝ × ℝ → ℝ, IsMaximalSolutionIBVP2 σ K ⊤ u_teth ∧
        ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm u_teth τ < 2 * Real.sqrt σ + 2) := by
  intro a K ha hapos
  have hK_eq : K = fun _ ↦ H ^ 2 := funext fun p ↦ flrwCurvature_deSitter H p.1
  have hK_mono : IsTimeMonotoneCurvature K := by
    rw [hK_eq]
    refine isTimeMonotoneCurvature_iff.mpr ⟨contDiffOn_const, fun p hp ↦ ?_⟩
    rw [partialTauOn_def,
      (hasDerivWithinAt_const p.1 (Set.Ici 0) (H ^ 2)).derivWithin
        (uniqueDiffOn_Ici 0 p.1 (mem_nonnegHalfPlaneStrip_iff.mp hp).1)]
  have hK_bnd : ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ K p ∧ K p ≤ H ^ 2 := fun p _ ↦ by
    rw [hK_eq]; exact ⟨sq_nonneg H, le_rfl⟩
  have hH_exp2 : H ^ 2 < Real.exp (-2) := by
    have h1 : min σ (1 / 8) ≤ 1 / 8 := min_le_right _ _
    have h2 : Real.exp (-2 * (2 * Real.sqrt σ + 2)) ≤ Real.exp (-4) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg σ])
    have h3 : Real.exp (-4) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by norm_num)
    have h4 : tetheredSmallCurvatureThreshold σ ≤ (1 / 8) * Real.exp (-2) := by
      rw [tetheredSmallCurvatureThreshold_def]
      exact mul_le_mul h1 (h2.trans h3) (Real.exp_pos _).le (by norm_num)
    linarith [Real.exp_pos (-2)]
  obtain ⟨u_free, hmax_f, hlt_f⟩ :=
    exists_global_freeRod_of_lt_exp_neg_two hK_mono (sq_nonneg H) hH_exp2 hK_bnd
  obtain ⟨u_teth, hmax_t, hlt_t⟩ :=
    exists_global_tetheredGalaxy_of_small_nonneg hσ (sq_nonneg H) hH_small hK_mono hK_bnd
  refine ⟨deSitterScaleFactor H hH, fun x ↦ ?_, ⟨u_free, hmax_f, hlt_f⟩, ⟨u_teth, hmax_t, hlt_t⟩⟩
  rw [sectionalCurvature_flrw2DMetric_eq_flrwCurvature ha hapos x, flrwCurvature_deSitter]

/-- **End-to-end FLRW benchmark 2b (Large-`H` de Sitter)**: for `a(t) = e^{Ht}` with Hubble
parameter `H > π` (equivalently, de Sitter cosmological horizon diameter `π / H < 1`), BOTH the
free-endpoint rod IBVP (`\label{IBVP}`) and the tethered galaxy IBVP (`\label{IBVP2}`, for any
`σ : ℝ`) blow up in finite time before `τ = 1/2`, with `T ≤ π / (2 H) < 1/2`. -/
theorem deSitter_blowup_freeRod_and_tetheredGalaxy (σ : ℝ) {H : ℝ} (hH : Real.pi < H) :
    let a : ℝ → ℝ := fun t ↦ Real.exp (H * t)
    let K : ℝ × ℝ → ℝ := fun p ↦ flrwCurvature a p.1
    have ha : ContDiff ℝ ∞ a := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hapos : ∀ t, 0 < a t := fun t ↦ Real.exp_pos (H * t)
    IsFLRWScaleFactor a (fun _ ↦ 0) (3 * H ^ 2) ∧
      Real.pi * (1 / Real.sqrt (K (0, 0))) < 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (flrw2DMetric a ha hapos).sectionalCurvature
            (flrw2DMetric a ha hapos).leviCivitaConnection x
            (flrw2DFrame a 0 x) (flrw2DFrame a 1 x) = H ^ 2) ∧
      (∃ (T_free : ℝ≥0∞) (u_free : ℝ × ℝ → ℝ),
        IsMaximalSolutionIBVP K T_free u_free ∧
          T_free ≤ ENNReal.ofReal (Real.pi / (2 * H)) ∧
          T_free < ENNReal.ofReal (1 / 2) ∧ T_free < ⊤ ∧
          BlowsUpAt u_free T_free.toReal) ∧
      (∃ (T_teth : ℝ≥0∞) (u_teth : ℝ × ℝ → ℝ),
        IsMaximalSolutionIBVP2 σ K T_teth u_teth ∧
          T_teth ≤ ENNReal.ofReal (Real.pi / (2 * H)) ∧
          T_teth < ENNReal.ofReal (1 / 2) ∧ T_teth < ⊤ ∧
          BlowsUpAt u_teth T_teth.toReal) := by
  intro a K ha hapos
  have hH0 : 0 < H := Real.pi_pos.trans hH
  have hK_eq : K = fun _ ↦ H ^ 2 := funext fun p ↦ flrwCurvature_deSitter H p.1
  have hK_mono : IsTimeMonotoneCurvature K := by
    rw [hK_eq]
    refine isTimeMonotoneCurvature_iff.mpr ⟨contDiffOn_const, fun p hp ↦ ?_⟩
    rw [partialTauOn_def,
      (hasDerivWithinAt_const p.1 (Set.Ici 0) (H ^ 2)).derivWithin
        (uniqueDiffOn_Ici 0 p.1 (mem_nonnegHalfPlaneStrip_iff.mp hp).1)]
  have hK_pi : Real.pi ^ 2 < H ^ 2 := sq_lt_sq₀ Real.pi_pos.le hH0.le |>.mpr hH
  have hK_ge : ∀ p ∈ nonnegHalfPlaneStrip, H ^ 2 ≤ K p := fun p _ ↦ by rw [hK_eq]
  have hsqrtH : Real.sqrt (H ^ 2) = H := Real.sqrt_sq hH0.le
  obtain ⟨Tf, uf, hmf, hle_f, hlt_f, htop_f, hblow_f⟩ :=
    exists_blowup_freeRod_of_gt_pi_sq hK_mono hK_pi hK_ge
  obtain ⟨Tt, ut, hmt, hle_t, hlt_t, htop_t, hblow_t⟩ :=
    exists_blowup_tetheredGalaxy_of_gt_pi_sq σ hK_mono hK_pi hK_ge
  rw [hsqrtH] at hle_f hle_t
  refine ⟨deSitterScaleFactor H hH0, (deSitterHorizonDiameter_flrw_lt_one_iff hH0 0).mpr hH,
    fun x ↦ ?_, ⟨Tf, uf, hmf, hle_f, hlt_f, htop_f, hblow_f⟩,
    ⟨Tt, ut, hmt, hle_t, hlt_t, htop_t, hblow_t⟩⟩
  rw [sectionalCurvature_flrw2DMetric_eq_flrwCurvature ha hapos x, flrwCurvature_deSitter]

end Papers.arxiv_2507_21227
