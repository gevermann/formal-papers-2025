module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08021.ControlVariateOptimization
public import PaperLib.Probability.BrownianMotion.Parabolic.Conditioning
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama
public import PaperLib.Probability.StochasticDifferentialEquation.DossSussmann.Flow
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Inhomogeneous Geometric Brownian Motion and 3-Point Gauss--Legendre Quadrature

Formalization of Section 4.3 (lines 1283--1370) of Garnier and Mertz (`arXiv:2511.08021v1`):
- IGBM SDE, Stratonovich drift, variation-of-constants formula (`eq:igbm`, `eq:igbm_expression`),
  GBM reduction, controlled ODE satisfaction, and grid recursion (`L1283--1299`).
- Euler--Maruyama, conditioned-parabola, and free-parabola schemes, cell integral bridge,
  `IdentDistrib` law invariance, and CV bias cancellation (`L1302--1354`).
- 3-point Gauss--Legendre quadrature (`M = 2`), degree-5 exactness, exact IGBM mean, and Wiener
  witness (`L1355--1369`). Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2511_08021
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Polynomial

/-! ### 1. IGBM SDE, Stratonovich Form, and Explicit Variation-of-Constants Formula -/
section IGBMProcess
variable {Ω : Type*}

/-- Effective Stratonovich mean-reversion rate $\tilde{a} = a + \sigma^2 / 2$ of the IGBM SDE. -/
noncomputable def igbmTildeA (a σ : ℝ) : ℝ := a + σ ^ 2 / 2
lemma igbmTildeA_def (a σ : ℝ) : igbmTildeA a σ = a + σ ^ 2 / 2 := by rfl
@[simp, grind =] lemma igbmTildeA_apply (a σ : ℝ) : igbmTildeA a σ = a + σ ^ 2 / 2 := by rfl

/-- Mean-reverting Itô drift $x \mapsto a (b - x)$ of the IGBM SDE (`eq:igbm`). -/
def igbmDrift (a b x : ℝ) : ℝ := a * (b - x)
lemma igbmDrift_def (a b : ℝ) : igbmDrift a b = fun x ↦ a * (b - x) := by rfl
@[simp, grind =] lemma igbmDrift_apply (a b x : ℝ) : igbmDrift a b x = a * (b - x) := by rfl

/-- Linear multiplicative volatility $x \mapsto \sigma x$ of the IGBM SDE (`eq:igbm`). -/
def igbmVol (σ x : ℝ) : ℝ := σ * x
lemma igbmVol_def (σ : ℝ) : igbmVol σ = fun x ↦ σ * x := by rfl
@[simp, grind =] lemma igbmVol_apply (σ x : ℝ) : igbmVol σ x = σ * x := by rfl

/-- Exact Itô-to-Stratonovich drift conversion $b_{\mathrm{Strat}}(x) = a b - \tilde{a} x$. -/
theorem itoToStratonovichDrift_igbm (a b σ x : ℝ) :
    itoToStratonovichDrift (igbmDrift a b) (igbmVol σ) x = a * b - igbmTildeA a σ * x := by
  have hd : deriv (igbmVol σ) x = σ := by
    rw [igbmVol_def]; exact (((hasDerivAt_id x).const_mul σ).congr_deriv (mul_one σ)).deriv
  rw [itoToStratonovichDrift_apply, hd, igbmDrift_apply, igbmVol_apply, igbmTildeA_apply]; ring

/-- Explicit variation-of-constants formula (`eq:igbm_expression`) of IGBM started at $x_0$. -/
noncomputable def igbmProcess (a b σ x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-igbmTildeA a σ * (t : ℝ) + σ * W t ω) *
    (x₀ + a * b * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (igbmTildeA a σ * u - σ * W u.toNNReal ω))
lemma igbmProcess_def (a b σ x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    igbmProcess a b σ x₀ W = fun (t : ℝ≥0) ω ↦ Real.exp (-igbmTildeA a σ * (t : ℝ) + σ * W t ω) *
      (x₀ + a * b *
        ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (igbmTildeA a σ * u - σ * W u.toNNReal ω)) := by rfl
@[simp, grind =] lemma igbmProcess_apply (a b σ x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    igbmProcess a b σ x₀ W t ω = Real.exp (-igbmTildeA a σ * (t : ℝ) + σ * W t ω) *
      (x₀ + a * b *
        ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (igbmTildeA a σ * u - σ * W u.toNNReal ω)) := by rfl
@[grind =] lemma igbmProcess_zero (a b σ x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    igbmProcess a b σ x₀ W 0 ω = Real.exp (σ * W 0 ω) * x₀ := by simp [igbmProcess_apply]
/-- When $W_0(\omega) = 0$, `igbmProcess` starts at $x_0$. -/
theorem igbmProcess_zero_of_eval_zero (a b σ x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hW0 : W 0 ω = 0) :
    igbmProcess a b σ x₀ W 0 ω = x₀ := by simp [hW0]
/-- Canonical GBM reduction: when $a b = 0$, `igbmProcess` equals `geometricBrownianMotion`. -/
theorem igbmProcess_eq_geometricBrownianMotion {a b : ℝ} (hab : a * b = 0) (σ x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    igbmProcess a b σ x₀ W t ω = TauCeti.Probability.geometricBrownianMotion x₀ (-a) σ W t ω := by
  rw [igbmProcess_apply, TauCeti.Probability.geometricBrownianMotion_def, hab, zero_mul, add_zero,
    igbmTildeA_apply, mul_comm _ x₀]; congr 2; ring
/-- Specializing $b = 0$ reduces `igbmProcess` to `geometricBrownianMotion x₀ (-a) σ W`. -/
theorem igbmProcess_zero_b (a σ x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    igbmProcess a 0 σ x₀ W t ω = TauCeti.Probability.geometricBrownianMotion x₀ (-a) σ W t ω :=
  igbmProcess_eq_geometricBrownianMotion (mul_zero a) σ x₀ W t ω

/-- Pathwise Stratonovich ODE satisfaction for any $C^1$ control $w$ with $w(0) = 0$. -/
theorem solvesControlledIntegralODE_igbmProcess (a b σ x₀ : ℝ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hw0 : w 0 = 0) :
    SolvesControlledIntegralODE (itoToStratonovichDrift (igbmDrift a b) (igbmVol σ))
      (igbmVol σ) x₀ w (fun t ↦ igbmProcess a b σ x₀ (fun s _ ↦ w s) t ()) := by
  let g (u : ℝ) : ℝ := Real.exp (igbmTildeA a σ * u - σ * w u)
  let A (r : ℝ) : ℝ := Real.exp (-igbmTildeA a σ * r + σ * w r)
  let B (r : ℝ) : ℝ := x₀ + a * b * ∫ u in (0 : ℝ)..r, g u
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hAB_cont : Continuous (fun r ↦ A r * B r) := by dsimp [A, B]; fun_prop
  have hX_eq (t : ℝ≥0) : igbmProcess a b σ x₀ (fun s _ ↦ w s) t () = A (t : ℝ) * B (t : ℝ) := by
    rw [igbmProcess_apply]; congr 3; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hu; simp [g, Real.coe_toNNReal u hu.1]
  refine ⟨(funext hX_eq) ▸ hAB_cont.comp NNReal.continuous_coe, fun t ↦ ?_⟩
  have hd : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ), HasDerivAt (fun r ↦ A r * B r)
      (itoToStratonovichDrift (igbmDrift a b) (igbmVol σ) (A s * B s) +
        igbmVol σ (A s * B s) * deriv w s) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun r ↦ -igbmTildeA a σ * r + σ * w r)
        (-igbmTildeA a σ + σ * deriv w s) s :=
      (((hasDerivAt_id s).const_mul (-igbmTildeA a σ)).add
        (((hw.differentiable one_ne_zero s).hasDerivAt).const_mul σ)).congr_deriv (by ring)
    have hB_d : HasDerivAt B (a * b * g s) s := by
      simpa [B] using (((hg_cont.integral_hasStrictDerivAt 0 s).hasDerivAt).const_mul (a * b)
        |>.const_add x₀)
    have hAg : A s * g s = 1 := by
      dsimp [A, g]; rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    refine (hlin.exp.mul hB_d).congr_deriv ?_
    rw [itoToStratonovichDrift_igbm, igbmVol_apply]; linear_combination a * b * hAg
  have hrhs_cont : Continuous (fun s : ℝ ↦
      itoToStratonovichDrift (igbmDrift a b) (igbmVol σ) (A s * B s) +
        igbmVol σ (A s * B s) * deriv w s) := by
    simp_rw [itoToStratonovichDrift_igbm, igbmVol_apply]
    have hwd : Continuous (deriv w) := hw.continuous_deriv le_rfl; fun_prop
  have hcongr := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := (t : ℝ))
    (f := fun s ↦ itoToStratonovichDrift (igbmDrift a b) (igbmVol σ)
      (igbmProcess a b σ x₀ (fun u _ ↦ w u) s.toNNReal ()) +
        igbmVol σ (igbmProcess a b σ x₀ (fun u _ ↦ w u) s.toNNReal ()) * deriv w s)
    (g := fun s ↦ itoToStratonovichDrift (igbmDrift a b) (igbmVol σ) (A s * B s) +
      igbmVol σ (A s * B s) * deriv w s) fun s hs ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs
      dsimp only; rw [hX_eq s.toNNReal, Real.coe_toNNReal s hs.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hrhs_cont.intervalIntegrable 0 t)
  dsimp only; linarith [hX_eq t, hcongr, hftc, show A 0 * B 0 = x₀ by simp [A, B, hw0]]

/-- Exact one-step grid recursion (`L1296--1299`) for `igbmProcess` on `parabolicGridPt 1 N`. -/
theorem igbmProcess_parabolicGridPt_succ (a b σ x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (i : ℕ) {ω : Ω} (hcont : Continuous (fun u : ℝ≥0 ↦ W u ω)) :
    igbmProcess a b σ x₀ W (parabolicGridPt 1 N (i + 1)) ω =
      Real.exp (-igbmTildeA a σ * (1 / (N : ℝ)) +
          σ * (W (parabolicGridPt 1 N (i + 1)) ω - W (parabolicGridPt 1 N i) ω)) *
        (igbmProcess a b σ x₀ W (parabolicGridPt 1 N i) ω +
          a * b * ∫ u in (parabolicGridPt 1 N i : ℝ)..(parabolicGridPt 1 N (i + 1) : ℝ),
            Real.exp (igbmTildeA a σ * (u - parabolicGridPt 1 N i) -
              σ * (W u.toNNReal ω - W (parabolicGridPt 1 N i) ω))) := by
  have hdt : (parabolicGridPt 1 N (i + 1) : ℝ) - parabolicGridPt 1 N i = 1 / (N : ℝ) := by
    simpa using coe_parabolicGridPt_sub 1 (by omega) i
  set t₀ := parabolicGridPt 1 N i; set t₁ := parabolicGridPt 1 N (i + 1)
  have hf_cont : Continuous (fun u : ℝ ↦ Real.exp (igbmTildeA a σ * u - σ * W u.toNNReal ω)) := by
    have hWr := hcont.comp continuous_real_toNNReal; fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 (t₀ : ℝ)) (hf_cont.intervalIntegrable t₀ t₁)
  have hexp : Real.exp (-igbmTildeA a σ * (t₁ : ℝ) + σ * W t₁ ω) =
      Real.exp (-igbmTildeA a σ * ((t₁ : ℝ) - t₀) + σ * (W t₁ ω - W t₀ ω)) *
        Real.exp (-igbmTildeA a σ * (t₀ : ℝ) + σ * W t₀ ω) := by rw [← Real.exp_add]; congr 1; ring
  have hcell : Real.exp (-igbmTildeA a σ * (t₀ : ℝ) + σ * W t₀ ω) *
      (∫ u in (t₀ : ℝ)..(t₁ : ℝ), Real.exp (igbmTildeA a σ * u - σ * W u.toNNReal ω)) =
      ∫ u in (t₀ : ℝ)..(t₁ : ℝ),
        Real.exp (igbmTildeA a σ * (u - t₀) - σ * (W u.toNNReal ω - W t₀ ω)) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [igbmProcess_apply, igbmProcess_apply, ← hsplit, hexp, ← hdt, ← hcell]; ring
end IGBMProcess

/-! ### 2. Three IGBM Discretization Schemes, Parabolic Cell Integral, and Law Invariance -/
section DiscretizationSchemes
variable {Ω : Type*}

/-- Scheme 1 (`L1304--1311`): Euler--Maruyama discretization of IGBM on `parabolicGridPt 1 N'`. -/
noncomputable def igbmEulerGrid (a b σ : ℝ) (N' : ℕ) (W : ℝ≥0 → Ω → ℝ) (x₀ : Ω → ℝ) :
    ℕ → Ω → ℝ := eulerMaruyamaGrid (igbmDrift a b) (igbmVol σ) (parabolicGridPt 1 N') W x₀
lemma igbmEulerGrid_def (a b σ : ℝ) (N' : ℕ) (W : ℝ≥0 → Ω → ℝ) (x₀ : Ω → ℝ) :
    igbmEulerGrid a b σ N' W x₀ =
      eulerMaruyamaGrid (igbmDrift a b) (igbmVol σ) (parabolicGridPt 1 N') W x₀ := by rfl
@[simp, grind =] lemma igbmEulerGrid_zero (a b σ : ℝ) (N' : ℕ) (W : ℝ≥0 → Ω → ℝ) (x₀ : Ω → ℝ) :
    igbmEulerGrid a b σ N' W x₀ 0 = x₀ := by rfl
@[simp, grind =] lemma igbmEulerGrid_succ (a b σ : ℝ) (N' : ℕ) (W : ℝ≥0 → Ω → ℝ) (x₀ : Ω → ℝ)
    (i' : ℕ) (ω : Ω) : igbmEulerGrid a b σ N' W x₀ (i' + 1) ω =
      eulerMaruyamaStep (igbmDrift a b) (igbmVol σ) (igbmEulerGrid a b σ N' W x₀ i' ω)
        ((parabolicGridPt 1 N' (i' + 1) : ℝ) - parabolicGridPt 1 N' i')
        (W (parabolicGridPt 1 N' (i' + 1)) ω - W (parabolicGridPt 1 N' i') ω) := by rfl
/-- Explicit fine-step recursion (`L1307--1310`) of `igbmEulerGrid` via `parabolicStdInc`. -/
theorem igbmEulerGrid_succ_eq_parabolicStdInc (a b σ : ℝ) {N' : ℕ} (hN' : 0 < N')
    (W : ℝ≥0 → Ω → ℝ) (x₀ : Ω → ℝ) (i' : ℕ) (ω : Ω) :
    igbmEulerGrid a b σ N' W x₀ (i' + 1) ω = igbmEulerGrid a b σ N' W x₀ i' ω +
      a * (b - igbmEulerGrid a b σ N' W x₀ i' ω) * (1 / (N' : ℝ)) +
      σ * igbmEulerGrid a b σ N' W x₀ i' ω * Real.sqrt (1 / (N' : ℝ)) *
        parabolicStdInc W 1 N' i' ω := by
  have hsqrt : Real.sqrt (1 / (N' : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdt : (parabolicGridPt 1 N' (i' + 1) : ℝ) - parabolicGridPt 1 N' i' = 1 / (N' : ℝ) := by
    simpa using coe_parabolicGridPt_sub 1 hN'.ne' i'
  rw [igbmEulerGrid_succ, eulerMaruyamaStep_apply, igbmDrift_apply, igbmVol_apply, hdt,
    parabolicStdInc_def]; simp only [NNReal.coe_one]; field_simp [hsqrt]

/-- Rescaled unit-interval parabolic integrand $g(v)$ (`L1333`, `L1366`). -/
noncomputable def igbmIntegrand (a σ h W H v : ℝ) : ℝ :=
  Real.exp (igbmTildeA a σ * h * v - σ * (v * W + 6 * v * (1 - v) * H))
lemma igbmIntegrand_def (a σ h W H : ℝ) : igbmIntegrand a σ h W H = fun v ↦
    Real.exp (igbmTildeA a σ * h * v - σ * (v * W + 6 * v * (1 - v) * H)) := by rfl
@[simp, grind =] lemma igbmIntegrand_apply (a σ h W H v : ℝ) : igbmIntegrand a σ h W H v =
    Real.exp (igbmTildeA a σ * h * v - σ * (v * W + 6 * v * (1 - v) * H)) := by rfl
/-- Parabolic cell integral $\mathcal{I}(h, W, H) := h \int_0^1 g(v)\,dv$ (`L1332--1334`). -/
noncomputable def igbmCellIntegral (a σ h W H : ℝ) : ℝ :=
  h * ∫ v in (0 : ℝ)..1, igbmIntegrand a σ h W H v
lemma igbmCellIntegral_def (a σ h : ℝ) :
    igbmCellIntegral a σ h = fun W H ↦ h * ∫ v in (0 : ℝ)..1, igbmIntegrand a σ h W H v := by rfl
@[simp, grind =] lemma igbmCellIntegral_apply (a σ h W H : ℝ) :
    igbmCellIntegral a σ h W H = h * ∫ v in (0 : ℝ)..1, igbmIntegrand a σ h W H v := by rfl

/-- Exact change-of-variables bridge (`L1327--1340`) to `igbmCellIntegral` on cell $i < N$. -/
theorem integral_piecewiseParabolicOfCoeffs_eq_igbmCellIntegral (a σ : ℝ) {N i : ℕ} (hi : i < N)
    (w₀ : Ω → ℝ) (g g' : ℕ → Ω → ℝ) (ω : Ω) :
    (∫ u in (parabolicGridPt 1 N i : ℝ)..(parabolicGridPt 1 N (i + 1) : ℝ),
        Real.exp (igbmTildeA a σ * (u - parabolicGridPt 1 N i) -
          σ * (piecewiseParabolicOfCoeffs 1 N w₀ g g' u.toNNReal ω -
            piecewiseParabolicOfCoeffs 1 N w₀ g g' (parabolicGridPt 1 N i) ω))) =
      igbmCellIntegral a σ (1 / (N : ℝ)) (Real.sqrt (1 / (N : ℝ)) * g i ω)
        ((Real.sqrt (1 / (N : ℝ)) / (2 * Real.sqrt 3)) * g' i ω) := by
  have hN : 0 < N := lt_of_le_of_lt i.zero_le hi; set h : ℝ := 1 / (N : ℝ) with hh_def
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hh_ne := hh_pos.ne'; have hsqrt_ne := (Real.sqrt_pos.mpr hh_pos).ne'
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrpow32 : h ^ (3 / 2 : ℝ) = h * Real.sqrt h := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have ht₀_eq : (parabolicGridPt 1 N i : ℝ) = i * h := by simp [hh_def, coe_parabolicGridPt]; ring
  have ht₁_eq : (parabolicGridPt 1 N (i + 1) : ℝ) = h * 1 + parabolicGridPt 1 N i := by
    simp [hh_def, coe_parabolicGridPt]; ring
  set t₀ := parabolicGridPt 1 N i; set t₁ := parabolicGridPt 1 N (i + 1)
  let F (u : ℝ) : ℝ := Real.exp (igbmTildeA a σ * (u - t₀) -
    σ * (piecewiseParabolicOfCoeffs 1 N w₀ g g' u.toNNReal ω -
      piecewiseParabolicOfCoeffs 1 N w₀ g g' t₀ ω))
  have hsub := intervalIntegral.integral_comp_mul_add (f := F) hh_ne (t₀ : ℝ) (a := 0) (b := 1)
  simp only [mul_zero, zero_add, smul_eq_mul] at hsub
  have hint_eq : (∫ u in (t₀ : ℝ)..(t₁ : ℝ), F u) = h * ∫ v in (0 : ℝ)..1, F (h * v + t₀) := by
    rw [ht₁_eq, hsub, ← mul_assoc, mul_inv_cancel₀ hh_ne, one_mul]
  change (∫ u in (t₀ : ℝ)..(t₁ : ℝ), F u) = _; rw [hint_eq, igbmCellIntegral_apply]; congr 1
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le zero_le_one] at hv
  have hu_nn : 0 ≤ h * v + (t₀ : ℝ) := add_nonneg (mul_nonneg hh_pos.le hv.1) t₀.coe_nonneg
  have hlo : t₀ ≤ (h * v + (t₀ : ℝ)).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu_nn]; linarith [mul_nonneg hh_pos.le hv.1]
  have hhi : (h * v + (t₀ : ℝ)).toNNReal ≤ t₁ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu_nn, ht₁_eq]; nlinarith [hv.2, hh_pos]
  have hp_u := piecewiseParabolicOfCoeffs_of_mem_Icc zero_lt_one hi w₀ g g' hlo hhi ω
  have hp_0 := piecewiseParabolicOfCoeffs_gridPt zero_lt_one hN w₀ g g' hi.le ω
  simp only [NNReal.coe_one, Real.coe_toNNReal _ hu_nn, ← hh_def] at hp_u hp_0
  dsimp only [F]; rw [hp_u, hp_0, igbmIntegrand_apply]; congr 1
  rw [ht₀_eq, hrpow32]; push_cast; field_simp [hh_ne, hsqrt_ne, hsqrt3_ne]
  ring_nf; rw [Real.sq_sqrt hh_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

/-- One-step map (`L1320`, `L1345`) for the conditioned and free parabola ODE discretizations. -/
noncomputable def igbmParabStep (a b σ h gs gs' x : ℝ) : ℝ :=
  Real.exp (-igbmTildeA a σ * h + σ * Real.sqrt h * gs) *
    (x + a * b * igbmCellIntegral a σ h (Real.sqrt h * gs)
      ((Real.sqrt h / (2 * Real.sqrt 3)) * gs'))
lemma igbmParabStep_def (a b σ h gs gs' : ℝ) : igbmParabStep a b σ h gs gs' = fun x ↦
    Real.exp (-igbmTildeA a σ * h + σ * Real.sqrt h * gs) *
      (x + a * b * igbmCellIntegral a σ h (Real.sqrt h * gs)
        ((Real.sqrt h / (2 * Real.sqrt 3)) * gs')) := by rfl
@[simp, grind =] lemma igbmParabStep_apply (a b σ h gs gs' x : ℝ) :
    igbmParabStep a b σ h gs gs' x = Real.exp (-igbmTildeA a σ * h + σ * Real.sqrt h * gs) *
      (x + a * b * igbmCellIntegral a σ h (Real.sqrt h * gs)
        ((Real.sqrt h / (2 * Real.sqrt 3)) * gs')) := by rfl

/-- Schemes 2 & 3 (`L1317--1354`): coarse $N$-step parabola ODE grid sequence on $[0, 1]$. -/
noncomputable def igbmParabGrid (a b σ x₀ : ℝ) (N : ℕ) (gs gs' : Fin N → ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => if hk : k < N then igbmParabStep a b σ (1 / (N : ℝ)) (gs ⟨k, hk⟩) (gs' ⟨k, hk⟩)
      (igbmParabGrid a b σ x₀ N gs gs' k) else igbmParabGrid a b σ x₀ N gs gs' k
lemma igbmParabGrid_def (a b σ x₀ : ℝ) (N : ℕ) (gs gs' : Fin N → ℝ) (k : ℕ) :
    igbmParabGrid a b σ x₀ N gs gs' k = match k with
      | 0 => x₀
      | m + 1 => if hm : m < N then igbmParabStep a b σ (1 / (N : ℝ)) (gs ⟨m, hm⟩) (gs' ⟨m, hm⟩)
          (igbmParabGrid a b σ x₀ N gs gs' m)
        else igbmParabGrid a b σ x₀ N gs gs' m := by cases k <;> rfl
@[simp, grind =] lemma igbmParabGrid_zero (a b σ x₀ : ℝ) (N : ℕ) (gs gs' : Fin N → ℝ) :
    igbmParabGrid a b σ x₀ N gs gs' 0 = x₀ := by rfl
@[simp, grind =] lemma igbmParabGrid_succ_of_lt (a b σ x₀ : ℝ) {N : ℕ} (gs gs' : Fin N → ℝ)
    {k : ℕ} (hk : k < N) : igbmParabGrid a b σ x₀ N gs gs' (k + 1) = igbmParabStep a b σ
      (1 / (N : ℝ)) (gs ⟨k, hk⟩) (gs' ⟨k, hk⟩) (igbmParabGrid a b σ x₀ N gs gs' k) := by
  simp [igbmParabGrid, hk]

/-- Exact equivalence between `igbmParabGrid` at $k \le N$ and `igbmProcess` on the parabola. -/
theorem igbmParabGrid_eq_igbmProcess_piecewiseParabolicOfCoeffs_gridPt (a b σ x₀ : ℝ) {N : ℕ}
    (hN : 0 < N) (gs gs' : Fin N → ℝ) {k : ℕ} (hk : k ≤ N) :
    igbmParabGrid a b σ x₀ N gs gs' k = igbmProcess a b σ x₀
      (piecewiseParabolicOfCoeffs 1 N (fun _ : Unit ↦ 0)
        (fun i _ ↦ if hi : i < N then gs ⟨i, hi⟩ else 0)
        (fun i _ ↦ if hi : i < N then gs' ⟨i, hi⟩ else 0)) (parabolicGridPt 1 N k) () := by
  set gExt : ℕ → Unit → ℝ := fun i _ ↦ if hi : i < N then gs ⟨i, hi⟩ else 0
  set gExt' : ℕ → Unit → ℝ := fun i _ ↦ if hi : i < N then gs' ⟨i, hi⟩ else 0
  set P_path := piecewiseParabolicOfCoeffs 1 N (fun _ : Unit ↦ 0) gExt gExt'
  induction k with
  | zero =>
    have hp0 := piecewiseParabolicOfCoeffs_gridPt zero_lt_one hN (fun _ ↦ 0) gExt gExt' N.zero_le ()
    rw [parabolicGridPt_zero] at hp0 ⊢
    exact (igbmProcess_zero_of_eval_zero a b σ x₀ (by simpa [P_path] using hp0)).symm
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hk
    rw [igbmParabGrid_succ_of_lt a b σ x₀ gs gs' hm, ih hm.le]
    have hrec := igbmProcess_parabolicGridPt_succ a b σ x₀ (N := N) hN m
      (continuous_piecewiseParabolicOfCoeffs 1 N (fun _ : Unit ↦ 0) gExt gExt' ())
    have hp_m := piecewiseParabolicOfCoeffs_gridPt zero_lt_one hN (fun _ ↦ 0) gExt gExt' hm.le ()
    have hp_m1 := piecewiseParabolicOfCoeffs_gridPt zero_lt_one hN (fun _ ↦ 0) gExt gExt' hk ()
    have hinc : P_path (parabolicGridPt 1 N (m + 1)) () - P_path (parabolicGridPt 1 N m) () =
        Real.sqrt (1 / (N : ℝ)) * gs ⟨m, hm⟩ := by
      dsimp only [P_path]; rw [hp_m1, hp_m, Finset.sum_range_succ]
      simp only [NNReal.coe_one, gExt, hm, ↓reduceDIte]; ring
    have hcell := integral_piecewiseParabolicOfCoeffs_eq_igbmCellIntegral a σ hm
      (fun _ : Unit ↦ 0) gExt gExt' ()
    simp only [gExt, gExt', hm, ↓reduceDIte] at hcell
    dsimp only [P_path] at hinc; rw [hrec, hinc, hcell, igbmParabStep_apply, mul_assoc σ]
/-- Terminal $t = 1$ identity: `igbmParabGrid` at step $N$ equals exact `igbmProcess` at $t = 1$. -/
theorem igbmParabGrid_eq_igbmProcess_piecewiseParabolicOfCoeffs (a b σ x₀ : ℝ) {N : ℕ}
    (hN : 0 < N) (gs gs' : Fin N → ℝ) :
    igbmParabGrid a b σ x₀ N gs gs' N = igbmProcess a b σ x₀
      (piecewiseParabolicOfCoeffs 1 N (fun _ : Unit ↦ 0)
        (fun i _ ↦ if hi : i < N then gs ⟨i, hi⟩ else 0)
        (fun i _ ↦ if hi : i < N then gs' ⟨i, hi⟩ else 0)) 1 () := by
  rw [igbmParabGrid_eq_igbmProcess_piecewiseParabolicOfCoeffs_gridPt a b σ x₀ hN gs gs' le_rfl,
    parabolicGridPt_self 1 hN.ne']

private lemma continuous_igbmCellIntegral (a σ h : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ igbmCellIntegral a σ h p.1 p.2) := by
  simp_rw [igbmCellIntegral_apply]; exact (continuous_const (y := h)).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) v ↦ igbmIntegrand a σ h p.1 p.2 v)
      (by simp_rw [Function.uncurry_def, igbmIntegrand_apply]; fun_prop) 0 1)
private lemma continuous_igbmParabStep (a b σ h : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ igbmParabStep a b σ h p.1 p.2.1 p.2.2) := by
  simp_rw [igbmParabStep_apply]
  have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦ igbmCellIntegral a σ h (Real.sqrt h * p.1)
      ((Real.sqrt h / (2 * Real.sqrt 3)) * p.2.1)) :=
    (continuous_igbmCellIntegral a σ h).comp (((continuous_const (y := Real.sqrt h)).mul
      continuous_fst).prodMk ((continuous_const (y := Real.sqrt h / (2 * Real.sqrt 3))).mul
        (continuous_fst.comp continuous_snd)))
  have hexp : Continuous (fun p : ℝ × ℝ × ℝ ↦
      Real.exp (-igbmTildeA a σ * h + σ * Real.sqrt h * p.1)) := by fun_prop
  exact hexp.mul ((continuous_snd.comp continuous_snd).add ((continuous_const (y := a * b)).mul hc))
/-- Joint continuity of `(gs, gs') ↦ igbmParabGrid a b σ x₀ N gs gs' k`. -/
theorem continuous_igbmParabGrid (a b σ x₀ : ℝ) (N k : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ igbmParabGrid a b σ x₀ N p.1 p.2 k) := by
  induction k with
  | zero => exact continuous_const
  | succ m ih =>
    by_cases hm : m < N
    · simp_rw [igbmParabGrid_succ_of_lt a b σ x₀ _ _ hm]
      exact (continuous_igbmParabStep a b σ (1 / (N : ℝ))).comp
        (((continuous_apply ⟨m, hm⟩).comp continuous_fst).prodMk
          (((continuous_apply ⟨m, hm⟩).comp continuous_snd).prodMk ih))
    · simpa only [show ∀ p : (Fin N → ℝ) × (Fin N → ℝ),
        igbmParabGrid a b σ x₀ N p.1 p.2 (m + 1) = igbmParabGrid a b σ x₀ N p.1 p.2 m from
        fun _ ↦ by simp [igbmParabGrid, hm]] using ih
/-- Borel measurability of `(gs, gs') ↦ igbmParabGrid a b σ x₀ N gs gs' k`. -/
theorem measurable_igbmParabGrid (a b σ x₀ : ℝ) (N k : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ igbmParabGrid a b σ x₀ N p.1 p.2 k) :=
  (continuous_igbmParabGrid a b σ x₀ N k).measurable

/-- Scheme 2 terminal random variable $\hat{X}_1^h$ (`L1317--1325`). -/
noncomputable def igbmCondParabTerminal (a b σ x₀ : ℝ) (N q : ℕ) (g : Fin (N * q) → Ω → ℝ)
    (gHat : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  igbmParabGrid a b σ x₀ N (fun i ↦ parabolicCondInc N q g i ω)
    (fun i ↦ parabolicCondTilt N q g gHat i ω) N
lemma igbmCondParabTerminal_def (a b σ x₀ : ℝ) (N q : ℕ) (g : Fin (N * q) → Ω → ℝ)
    (gHat : Fin N → Ω → ℝ) : igbmCondParabTerminal a b σ x₀ N q g gHat = fun ω ↦
      igbmParabGrid a b σ x₀ N (fun i ↦ parabolicCondInc N q g i ω)
        (fun i ↦ parabolicCondTilt N q g gHat i ω) N := by rfl
@[simp, grind =] lemma igbmCondParabTerminal_apply (a b σ x₀ : ℝ) (N q : ℕ)
    (g : Fin (N * q) → Ω → ℝ) (gHat : Fin N → Ω → ℝ) (ω : Ω) :
    igbmCondParabTerminal a b σ x₀ N q g gHat ω =
      igbmParabGrid a b σ x₀ N (fun i ↦ parabolicCondInc N q g i ω)
        (fun i ↦ parabolicCondTilt N q g gHat i ω) N := by rfl
/-- Scheme 3 terminal random variable $\check{X}_1^h$ (`L1342--1353`). -/
noncomputable def igbmFreeParabTerminal (a b σ x₀ : ℝ) (N : ℕ) (g₀ g₀' : Fin N → Ω → ℝ) (ω : Ω) :
    ℝ := igbmParabGrid a b σ x₀ N (fun i ↦ g₀ i ω) (fun i ↦ g₀' i ω) N
lemma igbmFreeParabTerminal_def (a b σ x₀ : ℝ) (N : ℕ) (g₀ g₀' : Fin N → Ω → ℝ) :
    igbmFreeParabTerminal a b σ x₀ N g₀ g₀' =
      fun ω ↦ igbmParabGrid a b σ x₀ N (fun i ↦ g₀ i ω) (fun i ↦ g₀' i ω) N := by rfl
@[simp, grind =] lemma igbmFreeParabTerminal_apply (a b σ x₀ : ℝ) (N : ℕ)
    (g₀ g₀' : Fin N → Ω → ℝ) (ω : Ω) : igbmFreeParabTerminal a b σ x₀ N g₀ g₀' ω =
      igbmParabGrid a b σ x₀ N (fun i ↦ g₀ i ω) (fun i ↦ g₀' i ω) N := by rfl

/-- **Exact law invariance**: $\hat{X}_1^h$ and $\check{X}_1^h$ have identical distributions. -/
theorem identDistrib_igbmCondParab_igbmFreeParab {Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] (a b σ x₀ : ℝ)
    {N q : ℕ} (hq : 0 < q) {g : Fin (N * q) → Ω → ℝ} {gHat : Fin N → Ω → ℝ}
    {g₀ g₀' : Fin N → Ω' → ℝ} (hind : iIndepFun (Sum.elim g gHat) P)
    (hg : ∀ k, HasLaw (g k) (gaussianReal 0 1) P)
    (hgHat : ∀ i, HasLaw (gHat i) (gaussianReal 0 1) P)
    (hind₀ : iIndepFun (fun p : Fin N × Bool ↦ if p.2 then g₀ p.1 else g₀' p.1) P')
    (hg₀ : ∀ i, HasLaw (g₀ i) (gaussianReal 0 1) P')
    (hg₀' : ∀ i, HasLaw (g₀' i) (gaussianReal 0 1) P') :
    IdentDistrib (igbmCondParabTerminal a b σ x₀ N q g gHat)
      (igbmFreeParabTerminal a b σ x₀ N g₀ g₀') P P' := by
  have hjoint := identDistrib_parabolicCondCoeffs hq hind hg hgHat hind₀ hg₀ hg₀'
  let proj (x : (Fin N × Bool) → ℝ) : (Fin N → ℝ) × (Fin N → ℝ) :=
    (fun i ↦ x (i, true), fun i ↦ x (i, false))
  have hproj : Continuous proj := by dsimp [proj]; fun_prop
  simpa only [proj, Function.comp_def, ↓reduceIte, Bool.false_eq_true,
    igbmCondParabTerminal_def, igbmFreeParabTerminal_def] using
    hjoint.comp ((continuous_igbmParabGrid a b σ x₀ N N).comp hproj).measurable

/-- **Control variate bias cancellation for IGBM**: bias equals $\mathbb{E}[F(X'_0) - F(X_1)]$. -/
theorem estimatorBias_cvEstimator_igbmParab [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (a b σ x₀ : ℝ) {N q M M' : ℕ} (hq : 0 < q) (hM : 1 ≤ M) (hM' : 1 ≤ M')
    {g : ℕ → Fin (N * q) → Ω → ℝ} {gHat g₀ g₀' : ℕ → Fin N → Ω → ℝ} {Xp : ℕ → Ω → ℝ} {X : Ω → ℝ}
    {F : ℝ → ℝ} (hF : Measurable F) (hind : iIndepFun (Sum.elim (g 0) (gHat 0)) P)
    (hg : ∀ k, HasLaw (g 0 k) (gaussianReal 0 1) P)
    (hgHat : ∀ i, HasLaw (gHat 0 i) (gaussianReal 0 1) P)
    (hind₀ : iIndepFun (fun p : Fin N × Bool ↦ if p.2 then g₀ 0 p.1 else g₀' 0 p.1) P)
    (hg₀ : ∀ i, HasLaw (g₀ 0 i) (gaussianReal 0 1) P)
    (hg₀' : ∀ i, HasLaw (g₀' 0 i) (gaussianReal 0 1) P)
    (hFcheck0 : Integrable (fun ω ↦ F (igbmFreeParabTerminal a b σ x₀ N (g₀ 0) (g₀' 0) ω)) P)
    (hFp0 : Integrable (fun ω ↦ F (Xp 0 ω)) P) (hFX : Integrable (fun ω ↦ F (X ω)) P)
    (hIdent_check : ∀ k < M, IdentDistrib (igbmFreeParabTerminal a b σ x₀ N (g₀ k) (g₀' k))
      (igbmFreeParabTerminal a b σ x₀ N (g₀ 0) (g₀' 0)) P P)
    (hIdent_p : ∀ k' < M', IdentDistrib (Xp k') (Xp 0) P P)
    (hIdent_hat : ∀ k' < M', IdentDistrib (igbmCondParabTerminal a b σ x₀ N q (g k') (gHat k'))
      (igbmCondParabTerminal a b σ x₀ N q (g 0) (gHat 0)) P P) :
    estimatorBias (fun ω ↦ cvEstimator M M'
      (fun k ↦ F (igbmFreeParabTerminal a b σ x₀ N (g₀ k) (g₀' k) ω)) (fun k' ↦ F (Xp k' ω))
      (fun k' ↦ F (igbmCondParabTerminal a b σ x₀ N q (g k') (gHat k') ω)))
      (∫ ω, F (X ω) ∂P) P = ∫ ω, (F (Xp 0 ω) - F (X ω)) ∂P := by
  have hhc := identDistrib_igbmCondParab_igbmFreeParab a b σ x₀ hq hind hg hgHat hind₀ hg₀ hg₀'
  exact estimatorBias_cvEstimator_eq_of_identDistrib hM hM' hF hFcheck0 hFp0
    ((hhc.comp hF).symm.integrable_snd hFcheck0) hFX hIdent_check hIdent_p hIdent_hat hhc
end DiscretizationSchemes

/-! ### 3. 3-Point Gauss--Legendre Quadrature Formula and Degree-5 Exactness -/
section GaussLegendre3

private lemma shiftedLegendreReal_three_eval (x : ℝ) :
    (Quadrature.shiftedLegendreReal 3).eval x = 1 - 12 * x + 30 * x ^ 2 - 20 * x ^ 3 := by
  simp only [Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [show Nat.choose 3 1 = 3 by decide, show Nat.choose 4 3 = 4 by decide,
    show Nat.choose 3 2 = 3 by decide, show Nat.choose 5 3 = 10 by decide,
    show Nat.choose 6 3 = 20 by decide]; ring
private noncomputable def gl3Nodes : Fin 3 → ℝ
  | 0 => 1 / 2 - (1 / 2) * Real.sqrt (3 / 5) | 1 => 1 / 2 | 2 => 1 / 2 + (1 / 2) * Real.sqrt (3 / 5)
private noncomputable def gl3Weights : Fin 3 → ℝ
  | 0 => 5 / 18 | 1 => 8 / 18 | 2 => 5 / 18
private lemma gaussLegendreUnitNodes_two_eq : Quadrature.gaussLegendreUnitNodes 2 = gl3Nodes := by
  have hsq : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt (3 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hmono : StrictMono gl3Nodes := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hij ⊢ <;>
      first | exact absurd hij (by decide) | (dsimp [gl3Nodes]; linarith)
  have hroot (j : Fin 3) : (Quadrature.shiftedLegendreReal 3).eval (gl3Nodes j) = 0 := by
    fin_cases j <;> simp only [shiftedLegendreReal_three_eval, gl3Nodes] <;>
      [nlinarith [hsq]; norm_num; nlinarith [hsq]]
  exact (Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots hmono hroot).symm
/-- First node of the `3`-point Gauss--Legendre rule on `[0, 1]`. -/
theorem gaussLegendreUnitNodes_two_zero :
    Quadrature.gaussLegendreUnitNodes 2 0 = 1 / 2 - (1 / 2) * Real.sqrt (3 / 5) := by
  rw [gaussLegendreUnitNodes_two_eq]; rfl
/-- Middle node of the `3`-point Gauss--Legendre rule on `[0, 1]`. -/
theorem gaussLegendreUnitNodes_two_one : Quadrature.gaussLegendreUnitNodes 2 1 = 1 / 2 := by
  rw [gaussLegendreUnitNodes_two_eq]; rfl
/-- Third node of the `3`-point Gauss--Legendre rule on `[0, 1]`. -/
theorem gaussLegendreUnitNodes_two_two :
    Quadrature.gaussLegendreUnitNodes 2 2 = 1 / 2 + (1 / 2) * Real.sqrt (3 / 5) := by
  rw [gaussLegendreUnitNodes_two_eq]; rfl
private lemma gaussLegendreUnitRule_two_weights_eq :
    (Quadrature.gaussLegendreUnitRule 2).weights = gl3Weights := by
  have hsq : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  let Q : Quadrature.UnitRule 3 := ⟨Quadrature.gaussLegendreUnitNodes 2, gl3Weights⟩
  have hQ : Q.IsExactOfDegree 2 := Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      simp only [Q, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three, Fin.isValue, gl3Weights,
        smul_eq_mul, gaussLegendreUnitNodes_two_zero, gaussLegendreUnitNodes_two_one,
        gaussLegendreUnitNodes_two_two] <;> [norm_num; ring_nf; (ring_nf; rw [hsq]; norm_num)]
  exact (congrArg Quadrature.UnitRule.weights
    (Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
      (Quadrature.injective_gaussLegendreUnitNodes 2) hQ)).symm
/-- First weight of the `3`-point Gauss--Legendre rule on `[0, 1]`: $w_0 = 5 / 18$. -/
theorem gaussLegendreUnitRule_two_weights_zero :
    (Quadrature.gaussLegendreUnitRule 2).weights 0 = 5 / 18 := by
  rw [gaussLegendreUnitRule_two_weights_eq]; rfl
/-- Middle weight of the `3`-point Gauss--Legendre rule on `[0, 1]`: $w_1 = 8 / 18$. -/
theorem gaussLegendreUnitRule_two_weights_one :
    (Quadrature.gaussLegendreUnitRule 2).weights 1 = 8 / 18 := by
  rw [gaussLegendreUnitRule_two_weights_eq]; rfl
/-- Third weight of the `3`-point Gauss--Legendre rule on `[0, 1]`: $w_2 = 5 / 18$. -/
theorem gaussLegendreUnitRule_two_weights_two :
    (Quadrature.gaussLegendreUnitRule 2).weights 2 = 5 / 18 := by
  rw [gaussLegendreUnitRule_two_weights_eq]; rfl

/-- 3-point Gauss--Legendre approximation (`L1357--1367`) to $\mathcal{I}(h, W, H)$. -/
noncomputable def igbmGaussLegendre3 (a σ h W H : ℝ) : ℝ :=
  (h / 18) * (5 * igbmIntegrand a σ h W H (1 / 2 - (1 / 2) * Real.sqrt (3 / 5)) +
    8 * igbmIntegrand a σ h W H (1 / 2) +
    5 * igbmIntegrand a σ h W H (1 / 2 + (1 / 2) * Real.sqrt (3 / 5)))
lemma igbmGaussLegendre3_def (a σ h : ℝ) : igbmGaussLegendre3 a σ h = fun W H ↦
    (h / 18) * (5 * igbmIntegrand a σ h W H (1 / 2 - (1 / 2) * Real.sqrt (3 / 5)) +
      8 * igbmIntegrand a σ h W H (1 / 2) +
      5 * igbmIntegrand a σ h W H (1 / 2 + (1 / 2) * Real.sqrt (3 / 5))) := by rfl
@[simp, grind =] lemma igbmGaussLegendre3_apply (a σ h W H : ℝ) : igbmGaussLegendre3 a σ h W H =
    (h / 18) * (5 * igbmIntegrand a σ h W H (1 / 2 - (1 / 2) * Real.sqrt (3 / 5)) +
      8 * igbmIntegrand a σ h W H (1 / 2) +
      5 * igbmIntegrand a σ h W H (1 / 2 + (1 / 2) * Real.sqrt (3 / 5))) := by rfl
private lemma gaussLegendreUnitRule_two_eval (f : ℝ → ℝ) :
    (Quadrature.gaussLegendreUnitRule 2).eval f =
      (5 * f (1 / 2 - (1 / 2) * Real.sqrt (3 / 5)) + 8 * f (1 / 2) +
        5 * f (1 / 2 + (1 / 2) * Real.sqrt (3 / 5))) / 18 := by
  rw [Quadrature.UnitRule.eval_apply, Fin.sum_univ_three, Quadrature.gaussLegendreUnitRule_nodes,
    gaussLegendreUnitNodes_two_zero, gaussLegendreUnitNodes_two_one, gaussLegendreUnitNodes_two_two,
    gaussLegendreUnitRule_two_weights_zero, gaussLegendreUnitRule_two_weights_one,
    gaussLegendreUnitRule_two_weights_two]; simp only [smul_eq_mul]; ring
/-- **Canonical quadrature bridge**: `igbmGaussLegendre3` matches `gaussLegendreUnitRule 2`. -/
theorem igbmGaussLegendre3_eq_gaussLegendreUnitRule (a σ h W H : ℝ) :
    igbmGaussLegendre3 a σ h W H =
      h * (Quadrature.gaussLegendreUnitRule 2).eval (igbmIntegrand a σ h W H) := by
  rw [igbmGaussLegendre3_apply, gaussLegendreUnitRule_two_eval]; ring
/-- **Degree-5 exactness of the 3-point Gauss--Legendre formula** on $[0, 1]$. -/
theorem gaussLegendre3_exact_of_natDegree_le_five (h : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ 5) :
    (h / 18) * (5 * p.eval (1 / 2 - (1 / 2) * Real.sqrt (3 / 5)) + 8 * p.eval (1 / 2) +
      5 * p.eval (1 / 2 + (1 / 2) * Real.sqrt (3 / 5))) = h * ∫ v in (0 : ℝ)..1, p.eval v := by
  rw [← Quadrature.isExactOfDegree_gaussLegendreUnitRule 2 p hp, gaussLegendreUnitRule_two_eval]
  ring
end GaussLegendre3

/-! ### 4. Exact Closed-Form Expectation of IGBM and Wiener-Space Witness -/
section ExpectationAndWitness
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private noncomputable def igbmKernel (a σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (u : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-igbmTildeA a σ * ((t : ℝ) - u) + σ * (W t ω - W u.toNNReal ω))
private lemma aestronglyMeasurable_igbmKernel (hW : IsBrownianReal W P) (a σ : ℝ) (t : ℝ≥0) :
    AEStronglyMeasurable (fun p : ℝ × Ω ↦ igbmKernel a σ W t p.1 p.2)
      ((volume.restrict (Set.uIoc (0 : ℝ) (t : ℝ))).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ := volume.restrict (Set.uIoc (0 : ℝ) (t : ℝ))
  let sPt (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (n + 1 : ℕ)
  let cell (n k : ℕ) : Set ℝ := Set.Ico ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))
  let M (n : ℕ) : ℕ := ⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ + 1
  let gTerm (n k : ℕ) (q : ℝ × Ω) : ℝ :=
    Real.exp (-igbmTildeA a σ * ((t : ℝ) - q.1) + σ * (W t q.2 - W (sPt n k) q.2))
  let gSeq (n : ℕ) (p : ℝ × Ω) : ℝ :=
    ∑ k ∈ Finset.range (M n), (cell n k ×ˢ Set.univ).indicator (gTerm n k) p
  have hg_meas (n : ℕ) : AEStronglyMeasurable (gSeq n) (μ.prod P) := by
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range (M n)) fun k _ ↦ ?_
    have hdiff : AEStronglyMeasurable (fun q : ℝ × Ω ↦ W t q.2 - W (sPt n k) q.2) (μ.prod P) :=
      ((hW.aemeasurable t).aestronglyMeasurable.sub
        (hW.aemeasurable (sPt n k)).aestronglyMeasurable).comp_snd
    have hfst : AEStronglyMeasurable (fun q : ℝ × Ω ↦ (t : ℝ) - q.1) (μ.prod P) :=
      (measurable_const.sub measurable_fst).aestronglyMeasurable
    have hφ : Continuous (fun z : ℝ × ℝ ↦ Real.exp (-igbmTildeA a σ * z.1 + σ * z.2)) := by fun_prop
    exact (hφ.comp_aestronglyMeasurable (hfst.prodMk hdiff)).indicator
      (measurableSet_Ico.prod MeasurableSet.univ)
  have hu_ae : ∀ᵐ u ∂μ, u ∈ Set.Ioc (0 : ℝ) (t : ℝ) := by
    dsimp [μ]; rw [uIoc_of_le t.coe_nonneg]; exact ae_restrict_mem measurableSet_Ioc
  refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := P)).ae hu_ae,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)).ae hW.cont] with ⟨u, ω⟩ hu hcont
  dsimp only at hu hcont; let idx (n : ℕ) : ℕ := ⌊u * ((n : ℝ) + 1)⌋₊
  have hcell_iff (n k : ℕ) : u ∈ cell n k ↔ idx n = k := by
    have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [cell, Set.mem_Ico, div_le_iff₀ hd, lt_div_iff₀ hd, idx]
    exact (Nat.floor_eq_iff (mul_nonneg hu.1.le hd.le)).symm
  have hg_val (n : ℕ) : gSeq n (u, ω) = gTerm n (idx n) (u, ω) := by
    have hmem : idx n ∈ Finset.range (M n) := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right hu.2 (by positivity))))
    dsimp only [gSeq]; rw [Finset.sum_eq_single (idx n)]
    · exact Set.indicator_of_mem (Set.mem_prod.mpr ⟨(hcell_iff n _).mpr rfl, trivial⟩) _
    · exact fun k _ hk ↦ Set.indicator_of_notMem
        (fun h : (u, ω) ∈ cell n k ×ˢ Set.univ ↦ hk ((hcell_iff n k).mp h.1).symm) _
    · exact fun h_abs ↦ absurd hmem h_abs
  simp_rw [hg_val]
  have hs_tend : Tendsto (fun n ↦ sPt n (idx n)) atTop (𝓝 u.toNNReal) := by
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal u hu.1.le, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : u ∈ cell n (idx n) := (hcell_iff n (idx n)).mpr rfl
    have hc1 : (idx n : ℝ) / ((n : ℝ) + 1) ≤ u := hc.1
    have hc2 : u < (idx n : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by simpa [add_div] using hc.2
    have hd0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    rw [Real.norm_eq_abs, show (sPt n (idx n) : ℝ) = (idx n : ℝ) / ((n : ℝ) + 1) by simp [sPt],
      abs_le]; exact ⟨by linarith, by linarith⟩
  exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add
    ((tendsto_const_nhds.sub ((hcont.tendsto u.toNNReal).comp hs_tend)).const_mul σ))
private lemma integrable_prod_igbmKernel (hW : IsBrownianReal W P) (a σ : ℝ) (t : ℝ≥0) :
    Integrable (fun p : ℝ × Ω ↦ igbmKernel a σ W t p.1 p.2)
      ((volume.restrict (Set.uIoc (0 : ℝ) (t : ℝ))).prod P) ∧
    Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), igbmKernel a σ W t u ω) P ∧
    ∀ u ∈ Set.uIoc (0 : ℝ) (t : ℝ),
      (∫ ω, igbmKernel a σ W t u ω ∂P) = Real.exp (-a * ((t : ℝ) - u)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ := volume.restrict (Set.uIoc (0 : ℝ) (t : ℝ))
  have hslice (u : ℝ) (hu : u ∈ Set.uIoc (0 : ℝ) (t : ℝ)) :
      Integrable (igbmKernel a σ W t u) P ∧
        (∫ ω, igbmKernel a σ W t u ω ∂P) = Real.exp (-a * ((t : ℝ) - u)) := by
    rw [uIoc_of_le t.coe_nonneg] at hu; let s : ℝ≥0 := u.toNNReal
    have hs_coe : (s : ℝ) = u := Real.coe_toNNReal u hu.1.le
    have hst : s ≤ t := by rw [← NNReal.coe_le_coe, hs_coe]; exact hu.2
    have hshift := hW.toIsPreBrownianReal.shift s
    have htau_coe : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - u := by rw [NNReal.coe_sub hst, hs_coe]
    have hfun : igbmKernel a σ W t u = TauCeti.Probability.geometricBrownianMotion 1 (-a) σ
        (fun r ω ↦ W (s + r) ω - W s ω) (t - s) := by
      ext ω; rw [TauCeti.Probability.geometricBrownianMotion_def, one_mul,
        add_tsub_cancel_of_le hst, htau_coe]; dsimp [igbmKernel]; congr 1; rw [igbmTildeA_apply]
      ring
    rw [hfun]; refine ⟨hshift.integrable_geometricBrownianMotion 1 (-a) σ (t - s), ?_⟩
    rw [hshift.integral_geometricBrownianMotion 1 (-a) σ (t - s), one_mul, htau_coe]
  have hprod : Integrable (fun p : ℝ × Ω ↦ igbmKernel a σ W t p.1 p.2) (μ.prod P) := by
    refine (integrable_prod_iff (aestronglyMeasurable_igbmKernel hW a σ t)).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (Set.uIoc (0 : ℝ) t))]
        with u hu using (hslice u hu).1
    · have hnorm : (fun u ↦ ∫ ω, ‖igbmKernel a σ W t u ω‖ ∂P) =ᵐ[μ]
          fun u ↦ Real.exp (-a * ((t : ℝ) - u)) := by
        filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (Set.uIoc (0 : ℝ) t))]
          with u hu
        simp_rw [show ∀ ω, ‖igbmKernel a σ W t u ω‖ = igbmKernel a σ W t u ω from
          fun _ ↦ Real.norm_of_nonneg (Real.exp_pos _).le]; exact (hslice u hu).2
      have hcont : Continuous (fun u : ℝ ↦ Real.exp (-a * ((t : ℝ) - u))) := by fun_prop
      exact (hcont.integrableOn_Ioc.mono_set (by rw [uIoc_of_le t.coe_nonneg])).congr hnorm.symm
  have hint_cell : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), igbmKernel a σ W t u ω) P := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    have hp := hprod.integral_prod_right; dsimp only [μ] at hp; rwa [uIoc_of_le t.coe_nonneg] at hp
  exact ⟨hprod, hint_cell, fun u hu ↦ (hslice u hu).2⟩
private lemma ae_igbmProcess_eq_gbm_add_kernel (hW : IsBrownianReal W P) (a b σ x₀ : ℝ) (t : ℝ≥0) :
    igbmProcess a b σ x₀ W t =ᵐ[P] fun ω ↦
      TauCeti.Probability.geometricBrownianMotion x₀ (-a) σ W t ω +
        a * b * ∫ u in (0 : ℝ)..(t : ℝ), igbmKernel a σ W t u ω := by
  filter_upwards [hW.cont] with ω _
  rw [igbmProcess_apply, TauCeti.Probability.geometricBrownianMotion_def, mul_add, ← mul_assoc,
    mul_comm (Real.exp _) (a * b), mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  · rw [mul_comm x₀, igbmTildeA_apply]; congr 2; ring
  · congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [igbmKernel]; rw [← Real.exp_add]; congr 1; ring

/-- For every Brownian motion `IsBrownianReal W P` and $t \ge 0$, `igbmProcess` is integrable. -/
theorem integrable_igbmProcess (hW : IsBrownianReal W P) (a b σ x₀ : ℝ) (t : ℝ≥0) :
    Integrable (igbmProcess a b σ x₀ W t) P :=
  ((hW.toIsPreBrownianReal.integrable_geometricBrownianMotion x₀ (-a) σ t).add
    ((integrable_prod_igbmKernel hW a σ t).2.1.const_mul (a * b))).congr
    (ae_igbmProcess_eq_gbm_add_kernel hW a b σ x₀ t).symm
/-- **Exact closed-form expectation**: $\mathbb{E}[X_t] = e^{-a t} x_0 + b (1 - e^{-a t})$. -/
theorem integral_igbmProcess (hW : IsBrownianReal W P) (a b σ x₀ : ℝ) (t : ℝ≥0) :
    ∫ ω, igbmProcess a b σ x₀ W t ω ∂P =
      Real.exp (-a * (t : ℝ)) * x₀ + b * (1 - Real.exp (-a * (t : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hprod, hint_K, hslice⟩ := integrable_prod_igbmKernel hW a σ t
  have hK_int : a * b * (∫ u in (0 : ℝ)..(t : ℝ), ∫ ω, igbmKernel a σ W t u ω ∂P) =
      b * (1 - Real.exp (-a * (t : ℝ))) := by
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ hslice u hu),
      ← intervalIntegral.integral_const_mul]
    have hd : ∀ u ∈ uIcc (0 : ℝ) (t : ℝ), HasDerivAt (fun r ↦ b * Real.exp (-a * ((t : ℝ) - r)))
        (a * b * Real.exp (-a * ((t : ℝ) - u))) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -a * ((t : ℝ) - r)) a u :=
        (((hasDerivAt_const u (t : ℝ)).sub (hasDerivAt_id u)).const_mul (-a)).congr_deriv (by ring)
      exact (hlin.exp.const_mul b).congr_deriv (by ring)
    have hcont_rhs : Continuous (fun u : ℝ ↦ a * b * Real.exp (-a * ((t : ℝ) - u))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_rhs.intervalIntegrable 0 t)]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; ring
  rw [integral_congr_ae (ae_igbmProcess_eq_gbm_add_kernel hW a b σ x₀ t),
    integral_add (hW.toIsPreBrownianReal.integrable_geometricBrownianMotion x₀ (-a) σ t)
      (hint_K.const_mul (a * b)),
    hW.toIsPreBrownianReal.integral_geometricBrownianMotion, integral_const_mul,
    (intervalIntegral_integral_swap (f := igbmKernel a σ W t) hprod).symm, hK_int]; ring
/-- Unit-horizon mean formula (`L1369`): $\mathbb{E}[X_1] = \exp(-a)\,x_0 + b\,(1 - \exp(-a))$. -/
theorem integral_igbmProcess_one (hW : IsBrownianReal W P) (a b σ x₀ : ℝ) :
    ∫ ω, igbmProcess a b σ x₀ W 1 ω ∂P = Real.exp (-a) * x₀ + b * (1 - Real.exp (-a)) := by
  simpa using integral_igbmProcess hW a b σ x₀ 1

/-- Domain-authentic Wiener-space witness on `stdWienerInfinitePi` and `gluedWienerProcess`
jointly instantiating `IsBrownianReal`, exact `t = 1` IGBM expectation, and law invariance between
`igbmCondParabTerminal` and `igbmFreeParabTerminal` ($a = 1, b = 2, \sigma = 1, x_0 = 3, N = 2$). -/
theorem exists_gluedWiener_igbm_witness :
    let gStd := fun (k : Fin 4) ω ↦ parabolicStdInc gluedWienerProcess 1 4 k ω
    let gHatStd := fun (i : Fin 2) ω ↦
      (∑ j : Fin 2, parabolicStdTilt gluedWienerProcess 1 4 (i.1 * 2 + j.1) ω) / Real.sqrt 2
    let g₀ := fun (i : Fin 2) ω ↦ parabolicStdInc gluedWienerProcess 1 2 i ω
    let g₀' := fun (i : Fin 2) ω ↦ parabolicStdTilt gluedWienerProcess 1 2 i ω
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
      Integrable (igbmProcess 1 2 1 3 gluedWienerProcess 1) stdWienerInfinitePi ∧
      (∫ ω, igbmProcess 1 2 1 3 gluedWienerProcess 1 ω ∂stdWienerInfinitePi =
        Real.exp (-1) * 3 + 2 * (1 - Real.exp (-1))) ∧
      IdentDistrib (igbmCondParabTerminal 1 2 1 3 2 2 gStd gHatStd)
        (igbmFreeParabTerminal 1 2 1 3 2 g₀ g₀') stdWienerInfinitePi stdWienerInfinitePi := by
  intro gStd gHatStd g₀ g₀'
  have hB := isBrownianReal_gluedWienerProcess; have h2 : (0 : ℕ) < 2 := by decide
  have hdec := hB.iIndepFun_parabolicStdInc_hatTilt zero_lt_one h2 h2
  have h0 := hB.iIndepFun_parabolicStdCoeffs zero_lt_one h2
  refine ⟨inferInstance, hB, integrable_igbmProcess hB 1 2 1 3 1,
    integral_igbmProcess_one hB 1 2 1 3,
    identDistrib_igbmCondParab_igbmFreeParab 1 2 1 3 h2 hdec.1 hdec.2.1 hdec.2.2 h0.1
      (fun i ↦ h0.2 (i, true)) (fun i ↦ h0.2 (i, false))⟩
end ExpectationAndWitness
end Papers.arxiv_2511_08021
