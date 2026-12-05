module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balint Negyesi, Cornelis W. Oosterlee, "A
   numerical Fourier cosine expansion method with higher order Taylor schemes for fully coupled
   FBSDEs", arXiv:2501.10988, https://arxiv.org/abs/2501.10988. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovianBSDEDiffusion.FeynmanKac
public import Papers.arxiv_2501_10988.Discretization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Coupled Nonlinear Feynman–Kac Verification and Benchmark FBSDE Systems

Formalizes the continuous-time coupled nonlinear Feynman–Kac BSDE verification bridge from Sections
1 and 2 together with the Monte Carlo strong/weak error estimators and the three benchmark FBSDE
systems of Section 4 of Balint Negyesi and Cornelis W. Oosterlee, *"A numerical Fourier cosine
expansion method with higher order Taylor schemes for fully coupled FBSDEs"* (`arXiv:2501.10988v1`):

1. **Continuous-time coupled nonlinear Feynman–Kac verification**: defines `coupledMarkovControl`
   alongside `bsdeMarkovValue`, proves pathwise implicit decoupling and forward drift/diffusion
   coincidence on $[0, T]$, and bridges `SolvesCoupledFeynmanKacPDE` and `SolvesSpaceTimeDynkinOn`
   directly to `IsBSDEMartingaleSolution` and filtered conditional expectation representations.
2. **Discrete Monte Carlo strong and deterministic-$t_0$ weak error estimators**: formalizes
   `mcStrongErrorPathMax`, `mcStrongErrorZ`, `mcTotalStrongError`, `weakErrorY0`, `weakErrorZ0`, and
   `totalWeakErrorT0`, proving nonnegativity, exactness ($0 < M$, $0 < N$, $0 < T$), and weak-mean
   coincidence on probability spaces.
3. **Examples 1–3**: formalizes both the compiled display and the Milstein–Tretyakov /
   Ruijter–Oosterlee coefficients of Example 1 (proving `SolvesCoupledFeynmanKacPDE` on the latter
   and nonvanishing residual at $(0, 1)$ on the compiled display), the trigonometric partially and
   drift-$Z$-coupled system of Example 2 verbatim for all $(r, \bar{\sigma}, \kappa_y, \kappa_z)$,
   and the fully coupled LQ optimal control system and Riccati ODE verification of Example 3.

## Main declarations

* `Papers.arxiv_2501_10988.coupledMarkovControl`,
  `Papers.arxiv_2501_10988.SolvesCoupledFeynmanKacPDE.coupledMarkovControl_eq_bsdeMarkovControl`,
  `Papers.arxiv_2501_10988.SolvesCoupledFeynmanKacPDE.coupledMarkovControl_eq_deriv_mul_diff`,
  `Papers.arxiv_2501_10988.SolvesCoupledFeynmanKacPDE.isBSDEMartingaleSolution`,
  `Papers.arxiv_2501_10988.SolvesCoupledFeynmanKacPDE.condExp_bsdeMarkovValue_ae_eq`,
  `Papers.arxiv_2501_10988.SolvesCoupledFeynmanKacPDE.condExp_eval_ae_eq`.
* `Papers.arxiv_2501_10988.mcStrongErrorPathMax`, `Papers.arxiv_2501_10988.mcStrongErrorZ`,
  `Papers.arxiv_2501_10988.mcTotalStrongError`, `Papers.arxiv_2501_10988.weakErrorY0`,
  `Papers.arxiv_2501_10988.weakErrorZ0`, `Papers.arxiv_2501_10988.totalWeakErrorT0`,
  `Papers.arxiv_2501_10988.mcStrongErrorPathMax_eq_zero_iff`,
  `Papers.arxiv_2501_10988.mcStrongErrorZ_eq_zero_iff`,
  `Papers.arxiv_2501_10988.mcTotalStrongError_eq_zero_iff`,
  `Papers.arxiv_2501_10988.weakErrorY0_eq_abs_integral_sub`,
  `Papers.arxiv_2501_10988.weakErrorZ0_eq_abs_integral_sub`.
* `Papers.arxiv_2501_10988.example1DriftCompiled`,
  `Papers.arxiv_2501_10988.example1DriverCompiled`,
  `Papers.arxiv_2501_10988.example1Drift`, `Papers.arxiv_2501_10988.example1Diff`,
  `Papers.arxiv_2501_10988.example1Terminal`, `Papers.arxiv_2501_10988.example1Driver`,
  `Papers.arxiv_2501_10988.example1Value`, `Papers.arxiv_2501_10988.example1Control`,
  `Papers.arxiv_2501_10988.solvesCoupledFeynmanKacPDE_example1`,
  `Papers.arxiv_2501_10988.coupledPDEResidual_example1Compiled_ne_zero`,
  `Papers.arxiv_2501_10988.not_solvesCoupledFeynmanKacPDE_example1Compiled`.
* `Papers.arxiv_2501_10988.example2Drift`, `Papers.arxiv_2501_10988.example2Diff`,
  `Papers.arxiv_2501_10988.example2Terminal`, `Papers.arxiv_2501_10988.example2Driver`,
  `Papers.arxiv_2501_10988.example2Value`, `Papers.arxiv_2501_10988.example2Control`,
  `Papers.arxiv_2501_10988.solvesCoupledFeynmanKacPDE_example2`,
  `Papers.arxiv_2501_10988.lipschitzWith_y_example2Driver`,
  `Papers.arxiv_2501_10988.lipschitzWith_z_example2Driver`,
  `Papers.arxiv_2501_10988.contractingWith_zhaoThetaYRhs_example2Driver`.
* `Papers.arxiv_2501_10988.LQControlCoefficients`, `Papers.arxiv_2501_10988.example3Drift`,
  `Papers.arxiv_2501_10988.example3Diff`, `Papers.arxiv_2501_10988.example3Terminal`,
  `Papers.arxiv_2501_10988.example3Driver`,
  `Papers.arxiv_2501_10988.example3RiccatiValue`,
  `Papers.arxiv_2501_10988.example3RiccatiControl`,
  `Papers.arxiv_2501_10988.SolvesExample3Riccati`,
  `Papers.arxiv_2501_10988.solvesCoupledFeynmanKacPDE_example3_of_riccati`,
  `Papers.arxiv_2501_10988.example3PaperBenchmarkCoeffs`,
  `Papers.arxiv_2501_10988.example3Diff_paperBenchmark_ne_of_ne`,
  `Papers.arxiv_2501_10988.example3PaperBenchmark_terminalControl_iff`,
  `Papers.arxiv_2501_10988.lipschitzWith_y_example3Driver_paperBenchmark`,
  `Papers.arxiv_2501_10988.exists_solvesExample3Riccati_coupled_witness`.

## Source correspondence

Corresponds to Sections 1, 2, and 4 of `main.tex`
(`arXiv:2501.10988v1`): `\label{eq:fbsde}`, `\label{eq:bsde:decoupled}` (lines 70–90, 120–123,
180–184);
`\label{sec:numerical}`, `\label{eq:strong-error-computation}` (lines 552–566); Section 4.1,
`\label{eq:example1}` (lines 568–616); Section 4.2, `\label{eq:example2}` (lines 619–722); and
Section 4.3, `\label{eq:example3}` (lines 725–842).

## Formalization Notes

In Section 4.1 (`\label{eq:example1}`, `main.tex`, lines 600–604 of `arXiv:2501.10988v1`), two
typographical discrepancies appear in the displayed transcription of Example 1 from Milstein and
Tretyakov (2006) / Ruijter and Oosterlee (2016, Example 1): line 600 prints
$\mu(t, x, y, z) = x(1 + x^2) / (2 + x^2)$ instead of $x(1 + x^2) / (2 + x^2)^3$, and line 602
places $-x^2 / (t + 1)$ inside $((1 + x^2) / (2 + x^2))^2 (1 - \frac{2x^2}{t+1} - \frac{x^2}{t+1})$
instead of outside that product as $((1 + x^2) / (2 + x^2))^2 (1 - \frac{2x^2}{t+1}) -
\frac{x^2}{t+1}$. Under `example1DriftCompiled` and `example1DriverCompiled`,
`(example1Value, example1Control)` has residual $-\frac{17}{27} e^{-1} \ne 0$ at $(t, x) = (0, 1)$
(`coupledPDEResidual_example1Compiled_ne_zero`), whereas under `example1Drift` and `example1Driver`
it satisfies `SolvesCoupledFeynmanKacPDE` for all $0 < T$ (`solvesCoupledFeynmanKacPDE_example1`).
-/

@[expose] public section

namespace Papers.arxiv_2501_10988

open MeasureTheory Filter Finset ProbabilityTheory Set
open scoped NNReal ENNReal Topology

/-! ### 1. Continuous-Time Coupled Nonlinear Feynman–Kac Verification -/

section CoupledFeynmanKacVerification
variable {Ω : Type*}

/-- Stopped Markovian BSDE control $Z^v_t(\omega) = v(\min(t, T), X_{\min(t, T)}(\omega))$. -/
def coupledMarkovControl (T : ℝ≥0) (v : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  v ((min t T : ℝ≥0) : ℝ) (X (min t T) ω)
lemma coupledMarkovControl_def (T : ℝ≥0) (v : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) :
    coupledMarkovControl T v X = fun t ω ↦ v ((min t T : ℝ≥0) : ℝ) (X (min t T) ω) := rfl
@[simp, grind =] theorem coupledMarkovControl_apply (T : ℝ≥0) (v : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : coupledMarkovControl T v X t ω = v ((min t T : ℝ≥0) : ℝ) (X (min t T) ω) :=
  rfl
/-- For $t \le T$, `coupledMarkovControl` evaluates directly to $v(t, X_t(\omega))$. -/
theorem coupledMarkovControl_of_le {T t : ℝ≥0} (ht : t ≤ T) (v : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (ω : Ω) : coupledMarkovControl T v X t ω = v (t : ℝ) (X t ω) := by
  rw [coupledMarkovControl_apply, min_eq_left ht]
/-- At maturity $t = T$, `coupledMarkovControl` evaluates to $v(T, X_T(\omega))$. -/
theorem coupledMarkovControl_at_horizon (T : ℝ≥0) (v : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    coupledMarkovControl T v X T ω = v (T : ℝ) (X T ω) := by simp [coupledMarkovControl_apply]
/-- At initial time $t = 0$, `coupledMarkovControl` evaluates to $v(0, X_0(\omega))$. -/
theorem coupledMarkovControl_zero (T : ℝ≥0) (v : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    coupledMarkovControl T v X 0 ω = v 0 (X 0 ω) := by simp [coupledMarkovControl_apply]
/-- At initial time $t = 0$, `bsdeMarkovValue` evaluates to $u(0, X_0(\omega))$. -/
theorem bsdeMarkovValue_zero (T : ℝ≥0) (u : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bsdeMarkovValue T u X 0 ω = u 0 (X 0 ω) := by simp [bsdeMarkovValue_apply]

namespace SolvesCoupledFeynmanKacPDE
variable {μ σ f : ℝ → ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- On $[0, T] \times \mathbb{R}$, `bsdeVolGrad` for $\bar{\sigma}^{u, v}$ equals $v$. -/
theorem bsdeVolGrad_decoupledCoeff_eq {T : ℝ} (hpde : SolvesCoupledFeynmanKacPDE T μ σ f g u v)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    bsdeVolGrad (fun s y ↦ decoupledCoeff σ (u s) (v s) s y) u t x = v t x := by
  rw [bsdeVolGrad_apply, decoupledCoeff_apply, mul_comm, ← hpde.decoupling_eq ht x]
/-- On $[0, T] \times \mathbb{R}$, `bsdeSemilinearResidual` for $(\bar{\mu}^{u, v},
\bar{\sigma}^{u, v})$ coincides with `coupledPDEResidual`. -/
theorem bsdeSemilinearResidual_decoupledCoeff_eq {T : ℝ}
    (hpde : SolvesCoupledFeynmanKacPDE T μ σ f g u v) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    bsdeSemilinearResidual (fun s y ↦ decoupledCoeff μ (u s) (v s) s y)
        (fun s y ↦ decoupledCoeff σ (u s) (v s) s y) f u t x =
      coupledPDEResidual μ σ f u v t x := by
  rw [bsdeSemilinearResidual_apply, hpde.bsdeVolGrad_decoupledCoeff_eq ht x,
    coupledPDEResidual_eq_itoGenerator_decoupledCoeff, decoupledCoeff_apply]
/-- `coupledMarkovControl T v X` agrees identically with `bsdeMarkovControl` for
$\bar{\sigma}^{u, v}$. -/
theorem coupledMarkovControl_eq_bsdeMarkovControl {T : ℝ≥0}
    (hpde : SolvesCoupledFeynmanKacPDE (T : ℝ) μ σ f g u v) (X : ℝ≥0 → Ω → ℝ) :
    coupledMarkovControl T v X =
      bsdeMarkovControl (fun s y ↦ decoupledCoeff σ (u s) (v s) s y) T u X := by
  ext t ω
  have hmem : ((min t T : ℝ≥0) : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (min_le_right t T)⟩
  rw [coupledMarkovControl_apply, bsdeMarkovControl_apply,
    hpde.bsdeVolGrad_decoupledCoeff_eq hmem (X (min t T) ω)]
/-- Pathwise implicit Feynman–Kac decoupling identity along $X$ on $[0, T]$:
$Z_t(\omega) = \partial_x u(t, X_t(\omega))\,\sigma(t, X_t(\omega), Y_t(\omega), Z_t(\omega))$. -/
theorem coupledMarkovControl_eq_deriv_mul_diff {T t : ℝ≥0}
    (hpde : SolvesCoupledFeynmanKacPDE (T : ℝ) μ σ f g u v) (X : ℝ≥0 → Ω → ℝ) (ht : t ≤ T)
    (ω : Ω) : coupledMarkovControl T v X t ω = deriv (u (t : ℝ)) (X t ω) *
      σ (t : ℝ) (X t ω) (bsdeMarkovValue T u X t ω) (coupledMarkovControl T v X t ω) := by
  rw [coupledMarkovControl_of_le ht, bsdeMarkovValue_of_le ht]
  exact hpde.decoupling_eq ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩ (X t ω)
/-- Pathwise coincidence of the coupled forward drift and diffusion coefficients along
$(X_t, \mathrm{bsdeMarkovValue}, \mathrm{coupledMarkovControl})$ with $(\bar{\mu}^{u_t, v_t},
\bar{\sigma}^{u_t, v_t})$ for $t \le T$. -/
theorem coupledDriftDiff_along_markovPair {T t : ℝ≥0}
    (_hpde : SolvesCoupledFeynmanKacPDE (T : ℝ) μ σ f g u v) (X : ℝ≥0 → Ω → ℝ) (ht : t ≤ T)
    (ω : Ω) : μ (t : ℝ) (X t ω) (bsdeMarkovValue T u X t ω) (coupledMarkovControl T v X t ω) =
        decoupledCoeff μ (u (t : ℝ)) (v (t : ℝ)) (t : ℝ) (X t ω) ∧
      σ (t : ℝ) (X t ω) (bsdeMarkovValue T u X t ω) (coupledMarkovControl T v X t ω) =
        decoupledCoeff σ (u (t : ℝ)) (v (t : ℝ)) (t : ℝ) (X t ω) := by
  rw [bsdeMarkovValue_of_le ht, coupledMarkovControl_of_le ht, decoupledCoeff_apply,
    decoupledCoeff_apply]; exact ⟨rfl, rfl⟩
/-- Terminal trace $Y_T(\omega) = g(X_T(\omega))$ of `bsdeMarkovValue`. -/
theorem bsdeMarkovValue_at_horizon_eq {T : ℝ≥0}
    (hpde : SolvesCoupledFeynmanKacPDE (T : ℝ) μ σ f g u v) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bsdeMarkovValue T u X T ω = g (X T ω) := by rw [bsdeMarkovValue_at_horizon, hpde.terminal_eq]
/-- **Continuous-time coupled nonlinear Feynman–Kac BSDE verification theorem**: if $(u, v)$ solves
`SolvesCoupledFeynmanKacPDE (T : ℝ) μ σ f g u v` and $X$ satisfies `SolvesSpaceTimeDynkinOn` on
$[0, T]$ for $(\bar{\mu}^{u, v}, \bar{\sigma}^{u, v})$, then `bsdeMarkovValue T u X` and the
stopped space-time Dynkin martingale solve `IsBSDEMartingaleSolution` with terminal payoff $g(X_T)$
and driver $(s, \omega, y) \mapsto f(s, X_s(\omega), y, Z_s(\omega))$. -/
theorem isBSDEMartingaleSolution {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hpde : SolvesCoupledFeynmanKacPDE (T : ℝ) μ σ f g u v)
    (hX : SolvesSpaceTimeDynkinOn (fun s x ↦ decoupledCoeff μ (u s) (v s) s x)
      (fun s x ↦ decoupledCoeff σ (u s) (v s) s x) ℱ P T X u) :
    IsBSDEMartingaleSolution ℱ P T (fun ω ↦ g (X T ω))
      (fun s ω y ↦ f (s : ℝ) (X s ω) y (coupledMarkovControl T v X s ω)) (bsdeMarkovValue T u X)
      (fun t ω ↦ spaceTimeDynkinProcess (fun s x ↦ decoupledCoeff μ (u s) (v s) s x)
        (fun s x ↦ decoupledCoeff σ (u s) (v s) s x) X u (min t T) ω) := by
  have hae_Ioo : ∀ᵐ s ∂(volume.restrict (Icc 0 (T : ℝ))), s ∈ Ioo 0 (T : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := (T : ℝ))] with s hs hm
    exact hs.mpr hm
  have hres : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc 0 (T : ℝ))),
      bsdeSemilinearResidual (fun r y ↦ decoupledCoeff μ (u r) (v r) r y)
        (fun r y ↦ decoupledCoeff σ (u r) (v r) r y) f u s (X s.toNNReal ω) = 0 :=
    Eventually.of_forall fun ω ↦ hae_Ioo.mono fun s hs ↦ by
      rw [hpde.bsdeSemilinearResidual_decoupledCoeff_eq ⟨hs.1.le, hs.2.le⟩]
      exact hpde.residual_eq_zero ⟨hs.1.le, hs.2⟩ _
  have hbsde := hX.isBSDEMartingaleSolution (g := f) (Φ := g)
    (Eventually.of_forall fun ω ↦ hpde.terminal_eq (X T ω)) hres
  have hdrv : bsdePathwiseCoupledDriver
      (fun r y ↦ decoupledCoeff σ (u r) (v r) r y) f T u X =
      fun (s : ℝ≥0) ω y ↦ f (s : ℝ) (X s ω) y (coupledMarkovControl T v X s ω) := by
    ext s ω y
    rw [bsdePathwiseCoupledDriver_apply, ← hpde.coupledMarkovControl_eq_bsdeMarkovControl X]
  rwa [hdrv] at hbsde
/-- **Coupled nonlinear Feynman–Kac conditional expectation representation**: under a
$\sigma$-finite filtration, for every $t \le T$,
$Y_t = \mathbb{E}[g(X_T) + \int_t^T f(s, X_s, Y_s, Z_s)\,\mathrm{d}s \mid \mathcal{F}_t]$ a.e. -/
theorem condExp_bsdeMarkovValue_ae_eq {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {T t : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hpde : SolvesCoupledFeynmanKacPDE (T : ℝ) μ σ f g u v)
    (hX : SolvesSpaceTimeDynkinOn (fun s x ↦ decoupledCoeff μ (u s) (v s) s x)
      (fun s x ↦ decoupledCoeff σ (u s) (v s) s x) ℱ P T X u) (ht : t ≤ T) :
    bsdeMarkovValue T u X t =ᵐ[P] P[fun ω ↦ g (X T ω) + ∫ s in (t : ℝ)..(T : ℝ),
      f s (X s.toNNReal ω) (bsdeMarkovValue T u X s.toNNReal ω)
        (coupledMarkovControl T v X s.toNNReal ω) | ℱ t] := by
  have hcond := (hpde.isBSDEMartingaleSolution hX).condExp_ae_eq ht
  have ht_coe : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
  have hrhs :
      (fun ω ↦ g (X T ω) + ∫ s in (t : ℝ)..(T : ℝ), f (s.toNNReal : ℝ) (X s.toNNReal ω)
        (bsdeMarkovValue T u X s.toNNReal ω) (coupledMarkovControl T v X s.toNNReal ω)) =
      fun ω ↦ g (X T ω) + ∫ s in (t : ℝ)..(T : ℝ), f s (X s.toNNReal ω)
        (bsdeMarkovValue T u X s.toNNReal ω) (coupledMarkovControl T v X s.toNNReal ω) := by
    ext ω; refine congrArg (g (X T ω) + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le ht_coe] at hs; rw [Real.coe_toNNReal s (t.coe_nonneg.trans hs.1)]
  rwa [hrhs] at hcond
/-- Evaluated decoupling-field form of the coupled Feynman–Kac conditional expectation formula. -/
theorem condExp_eval_ae_eq {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SigmaFiniteFiltration P ℱ] {T t : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hpde : SolvesCoupledFeynmanKacPDE (T : ℝ) μ σ f g u v)
    (hX : SolvesSpaceTimeDynkinOn (fun s x ↦ decoupledCoeff μ (u s) (v s) s x)
      (fun s x ↦ decoupledCoeff σ (u s) (v s) s x) ℱ P T X u) (ht : t ≤ T) :
    (fun ω ↦ u (t : ℝ) (X t ω)) =ᵐ[P] P[fun ω ↦ g (X T ω) + ∫ s in (t : ℝ)..(T : ℝ),
      f s (X s.toNNReal ω) (u s (X s.toNNReal ω)) (v s (X s.toNNReal ω)) | ℱ t] := by
  have hcond := hpde.condExp_bsdeMarkovValue_ae_eq hX ht
  have ht_coe : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
  have hlhs : bsdeMarkovValue T u X t = fun ω ↦ u (t : ℝ) (X t ω) :=
    funext fun ω ↦ bsdeMarkovValue_of_le ht u X ω
  have hrhs :
      (fun ω ↦ g (X T ω) + ∫ s in (t : ℝ)..(T : ℝ), f s (X s.toNNReal ω)
        (bsdeMarkovValue T u X s.toNNReal ω) (coupledMarkovControl T v X s.toNNReal ω)) =
      fun ω ↦ g (X T ω) + ∫ s in (t : ℝ)..(T : ℝ),
        f s (X s.toNNReal ω) (u s (X s.toNNReal ω)) (v s (X s.toNNReal ω)) := by
    ext ω; refine congrArg (g (X T ω) + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le ht_coe] at hs
    have hs_le : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [bsdeMarkovValue_of_le hs_le, coupledMarkovControl_of_le hs_le,
      Real.coe_toNNReal s (t.coe_nonneg.trans hs.1)]
  rwa [hlhs, hrhs] at hcond

end SolvesCoupledFeynmanKacPDE
end CoupledFeynmanKacVerification

/-! ### 2. Discrete Monte Carlo Strong and Deterministic-$t_0$ Weak Error Estimators -/

section ErrorEstimators

/-- Empirical path-grid maximum $L^2$ Monte Carlo strong error for $X$ and $Y$. -/
noncomputable def mcStrongErrorPathMax {N M : ℕ} (UApprox URef : Fin (N + 1) → Fin M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n : Fin (N + 1) ↦
    Real.sqrt ((1 / (M : ℝ)) * ∑ m : Fin M, (UApprox n m - URef n m) ^ 2)
lemma mcStrongErrorPathMax_def {N M : ℕ} (UApprox URef : Fin (N + 1) → Fin M → ℝ) :
    mcStrongErrorPathMax UApprox URef = Finset.univ.sup' Finset.univ_nonempty fun n ↦
      Real.sqrt ((1 / (M : ℝ)) * ∑ m : Fin M, (UApprox n m - URef n m) ^ 2) := rfl
@[simp, grind =] theorem mcStrongErrorPathMax_apply {N M : ℕ}
    (UApprox URef : Fin (N + 1) → Fin M → ℝ) : mcStrongErrorPathMax UApprox URef =
      Finset.univ.sup' Finset.univ_nonempty fun n ↦
        Real.sqrt ((1 / (M : ℝ)) * ∑ m : Fin M, (UApprox n m - URef n m) ^ 2) := rfl
/-- Nonnegativity of `mcStrongErrorPathMax`. -/
theorem mcStrongErrorPathMax_nonneg {N M : ℕ} (UApprox URef : Fin (N + 1) → Fin M → ℝ) :
    0 ≤ mcStrongErrorPathMax UApprox URef :=
  (Real.sqrt_nonneg _).trans (Finset.le_sup' (f := fun n : Fin (N + 1) ↦
    Real.sqrt ((1 / (M : ℝ)) * ∑ m : Fin M, (UApprox n m - URef n m) ^ 2)) (Finset.mem_univ 0))
/-- Zero-error identity for `mcStrongErrorPathMax`. -/
theorem mcStrongErrorPathMax_self {N M : ℕ} (U : Fin (N + 1) → Fin M → ℝ) :
    mcStrongErrorPathMax U U = 0 := by simp
/-- Symmetry of `mcStrongErrorPathMax`. -/
theorem mcStrongErrorPathMax_symm {N M : ℕ} (UApprox URef : Fin (N + 1) → Fin M → ℝ) :
    mcStrongErrorPathMax UApprox URef = mcStrongErrorPathMax URef UApprox := by
  rw [mcStrongErrorPathMax_def, mcStrongErrorPathMax_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun n _ ↦ ?_
  congr 2; exact Finset.sum_congr rfl fun m _ ↦ by ring
/-- Exactness of `mcStrongErrorPathMax` on nonempty Monte Carlo ensembles ($0 < M$). -/
theorem mcStrongErrorPathMax_eq_zero_iff {N M : ℕ} (hM : 0 < M)
    (UApprox URef : Fin (N + 1) → Fin M → ℝ) :
    mcStrongErrorPathMax UApprox URef = 0 ↔ UApprox = URef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mcStrongErrorPathMax_self UApprox⟩
  have hle : mcStrongErrorPathMax UApprox URef ≤ 0 := h.le
  rw [mcStrongErrorPathMax_def, Finset.sup'_le_iff] at hle
  have hM_pos : (0 : ℝ) < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  ext n m
  have hn := hle n (Finset.mem_univ n)
  have hsum_nn : 0 ≤ ∑ k : Fin M, (UApprox n k - URef n k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod0 : (1 / (M : ℝ)) * ∑ k : Fin M, (UApprox n k - URef n k) ^ 2 = 0 :=
    (Real.sqrt_eq_zero (mul_nonneg hM_pos.le hsum_nn)).mp (le_antisymm hn (Real.sqrt_nonneg _))
  have hsum0 := (mul_eq_zero.mp hprod0).resolve_left hM_pos.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 m (Finset.mem_univ m)))

/-- Empirical space-time $L^2$ Monte Carlo strong error for the backward control process $Z$. -/
noncomputable def mcStrongErrorZ {N M : ℕ} (T : ℝ) (ZApprox ZRef : Fin N → Fin M → ℝ) : ℝ :=
  Real.sqrt ((T / ((N : ℝ) * (M : ℝ))) * ∑ n : Fin N, ∑ m : Fin M, (ZApprox n m - ZRef n m) ^ 2)
lemma mcStrongErrorZ_def {N M : ℕ} (T : ℝ) (ZApprox ZRef : Fin N → Fin M → ℝ) :
    mcStrongErrorZ T ZApprox ZRef = Real.sqrt ((T / ((N : ℝ) * (M : ℝ))) *
      ∑ n : Fin N, ∑ m : Fin M, (ZApprox n m - ZRef n m) ^ 2) := rfl
@[simp, grind =] theorem mcStrongErrorZ_apply {N M : ℕ} (T : ℝ) (ZApprox ZRef : Fin N → Fin M → ℝ) :
    mcStrongErrorZ T ZApprox ZRef = Real.sqrt ((T / ((N : ℝ) * (M : ℝ))) *
      ∑ n : Fin N, ∑ m : Fin M, (ZApprox n m - ZRef n m) ^ 2) := rfl
/-- Nonnegativity of `mcStrongErrorZ`. -/
theorem mcStrongErrorZ_nonneg {N M : ℕ} (T : ℝ) (ZApprox ZRef : Fin N → Fin M → ℝ) :
    0 ≤ mcStrongErrorZ T ZApprox ZRef := Real.sqrt_nonneg _
/-- Zero-error identity for `mcStrongErrorZ`. -/
theorem mcStrongErrorZ_self {N M : ℕ} (T : ℝ) (Z : Fin N → Fin M → ℝ) :
    mcStrongErrorZ T Z Z = 0 := by simp
/-- Symmetry of `mcStrongErrorZ`. -/
theorem mcStrongErrorZ_symm {N M : ℕ} (T : ℝ) (ZApprox ZRef : Fin N → Fin M → ℝ) :
    mcStrongErrorZ T ZApprox ZRef = mcStrongErrorZ T ZRef ZApprox := by
  rw [mcStrongErrorZ_def, mcStrongErrorZ_def]
  congr 2; exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
/-- Exactness of `mcStrongErrorZ` under guarded positive $T$, $N$, and $M$. -/
theorem mcStrongErrorZ_eq_zero_iff {N M : ℕ} {T : ℝ} (hT : 0 < T) (hN : 0 < N) (hM : 0 < M)
    (ZApprox ZRef : Fin N → Fin M → ℝ) : mcStrongErrorZ T ZApprox ZRef = 0 ↔ ZApprox = ZRef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mcStrongErrorZ_self T ZApprox⟩
  have hw : 0 < T / ((N : ℝ) * (M : ℝ)) :=
    div_pos hT (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM))
  have hsum_nn : 0 ≤ ∑ n : Fin N, ∑ m : Fin M, (ZApprox n m - ZRef n m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod0 := (Real.sqrt_eq_zero (mul_nonneg hw.le hsum_nn)).mp h
  have hsum0 := (mul_eq_zero.mp hprod0).resolve_left hw.ne'
  ext n m
  have hn0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum0 n (Finset.mem_univ n)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hn0 m (Finset.mem_univ m)))

/-- Total Monte Carlo strong approximation error summing the strong errors of $X$, $Y$, and $Z$. -/
noncomputable def mcTotalStrongError {N M : ℕ} (T : ℝ)
    (XApprox XRef YApprox YRef : Fin (N + 1) → Fin M → ℝ) (ZApprox ZRef : Fin N → Fin M → ℝ) : ℝ :=
  mcStrongErrorPathMax XApprox XRef + mcStrongErrorPathMax YApprox YRef +
    mcStrongErrorZ T ZApprox ZRef
lemma mcTotalStrongError_def {N M : ℕ} (T : ℝ)
    (XApprox XRef YApprox YRef : Fin (N + 1) → Fin M → ℝ) (ZApprox ZRef : Fin N → Fin M → ℝ) :
    mcTotalStrongError T XApprox XRef YApprox YRef ZApprox ZRef =
      mcStrongErrorPathMax XApprox XRef + mcStrongErrorPathMax YApprox YRef +
        mcStrongErrorZ T ZApprox ZRef := rfl
@[simp, grind =] theorem mcTotalStrongError_apply {N M : ℕ} (T : ℝ)
    (XApprox XRef YApprox YRef : Fin (N + 1) → Fin M → ℝ) (ZApprox ZRef : Fin N → Fin M → ℝ) :
    mcTotalStrongError T XApprox XRef YApprox YRef ZApprox ZRef =
      mcStrongErrorPathMax XApprox XRef + mcStrongErrorPathMax YApprox YRef +
        mcStrongErrorZ T ZApprox ZRef := rfl
/-- Nonnegativity of `mcTotalStrongError`. -/
theorem mcTotalStrongError_nonneg {N M : ℕ} (T : ℝ)
    (XApprox XRef YApprox YRef : Fin (N + 1) → Fin M → ℝ) (ZApprox ZRef : Fin N → Fin M → ℝ) :
    0 ≤ mcTotalStrongError T XApprox XRef YApprox YRef ZApprox ZRef :=
  add_nonneg (add_nonneg (mcStrongErrorPathMax_nonneg XApprox XRef)
    (mcStrongErrorPathMax_nonneg YApprox YRef)) (mcStrongErrorZ_nonneg T ZApprox ZRef)
/-- Zero-error identity for `mcTotalStrongError`. -/
theorem mcTotalStrongError_self {N M : ℕ} (T : ℝ) (X Y : Fin (N + 1) → Fin M → ℝ)
    (Z : Fin N → Fin M → ℝ) : mcTotalStrongError T X X Y Y Z Z = 0 := by simp
/-- Exactness of `mcTotalStrongError` when $0 < T$, $0 < N$, and $0 < M$. -/
theorem mcTotalStrongError_eq_zero_iff {N M : ℕ} {T : ℝ} (hT : 0 < T) (hN : 0 < N) (hM : 0 < M)
    (XApprox XRef YApprox YRef : Fin (N + 1) → Fin M → ℝ) (ZApprox ZRef : Fin N → Fin M → ℝ) :
    mcTotalStrongError T XApprox XRef YApprox YRef ZApprox ZRef = 0 ↔
      XApprox = XRef ∧ YApprox = YRef ∧ ZApprox = ZRef := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy, hz⟩ ↦ by subst hx hy hz; simp⟩
  have hX_nn := mcStrongErrorPathMax_nonneg XApprox XRef
  have hY_nn := mcStrongErrorPathMax_nonneg YApprox YRef
  have hZ_nn := mcStrongErrorZ_nonneg T ZApprox ZRef
  rw [mcTotalStrongError_apply] at h
  exact ⟨(mcStrongErrorPathMax_eq_zero_iff hM XApprox XRef).mp (by linarith),
    (mcStrongErrorPathMax_eq_zero_iff hM YApprox YRef).mp (by linarith),
    (mcStrongErrorZ_eq_zero_iff hT hN hM ZApprox ZRef).mp (by linarith)⟩

/-- Initial-time weak value error $|y_0^\pi(x_0) - u(0, x_0)|$ at deterministic $x_0$. -/
def weakErrorY0 (y0Approx : ℝ) (u : ℝ → ℝ → ℝ) (x₀ : ℝ) : ℝ := |y0Approx - u 0 x₀|
lemma weakErrorY0_def (y0Approx : ℝ) (u : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    weakErrorY0 y0Approx u x₀ = |y0Approx - u 0 x₀| := rfl
@[simp, grind =] theorem weakErrorY0_apply (y0Approx : ℝ) (u : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    weakErrorY0 y0Approx u x₀ = |y0Approx - u 0 x₀| := rfl
/-- Initial-time weak control error $|z_0^\pi(x_0) - v(0, x_0)|$ at deterministic $x_0$. -/
def weakErrorZ0 (z0Approx : ℝ) (v : ℝ → ℝ → ℝ) (x₀ : ℝ) : ℝ := |z0Approx - v 0 x₀|
lemma weakErrorZ0_def (z0Approx : ℝ) (v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    weakErrorZ0 z0Approx v x₀ = |z0Approx - v 0 x₀| := rfl
@[simp, grind =] theorem weakErrorZ0_apply (z0Approx : ℝ) (v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    weakErrorZ0 z0Approx v x₀ = |z0Approx - v 0 x₀| := rfl
/-- Total initial-time weak error $|y_0^\pi(x_0) - u(0, x_0)| + |z_0^\pi(x_0) - v(0, x_0)|$. -/
def totalWeakErrorT0 (y0Approx z0Approx : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  weakErrorY0 y0Approx u x₀ + weakErrorZ0 z0Approx v x₀
lemma totalWeakErrorT0_def (y0Approx z0Approx : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    totalWeakErrorT0 y0Approx z0Approx u v x₀ =
      weakErrorY0 y0Approx u x₀ + weakErrorZ0 z0Approx v x₀ := rfl
@[simp, grind =] theorem totalWeakErrorT0_apply (y0Approx z0Approx : ℝ) (u v : ℝ → ℝ → ℝ)
    (x₀ : ℝ) :
    totalWeakErrorT0 y0Approx z0Approx u v x₀ = |y0Approx - u 0 x₀| + |z0Approx - v 0 x₀| := rfl
/-- Nonnegativity of `weakErrorY0`. -/
theorem weakErrorY0_nonneg (y0Approx : ℝ) (u : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    0 ≤ weakErrorY0 y0Approx u x₀ := abs_nonneg _
/-- Nonnegativity of `weakErrorZ0`. -/
theorem weakErrorZ0_nonneg (z0Approx : ℝ) (v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    0 ≤ weakErrorZ0 z0Approx v x₀ := abs_nonneg _
/-- Nonnegativity of `totalWeakErrorT0`. -/
theorem totalWeakErrorT0_nonneg (y0Approx z0Approx : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    0 ≤ totalWeakErrorT0 y0Approx z0Approx u v x₀ := add_nonneg (abs_nonneg _) (abs_nonneg _)
/-- Exactness characterization for `weakErrorY0`. -/
theorem weakErrorY0_eq_zero_iff (y0Approx : ℝ) (u : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    weakErrorY0 y0Approx u x₀ = 0 ↔ y0Approx = u 0 x₀ := by
  rw [weakErrorY0_apply, abs_eq_zero, sub_eq_zero]
/-- Exactness characterization for `weakErrorZ0`. -/
theorem weakErrorZ0_eq_zero_iff (z0Approx : ℝ) (v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    weakErrorZ0 z0Approx v x₀ = 0 ↔ z0Approx = v 0 x₀ := by
  rw [weakErrorZ0_apply, abs_eq_zero, sub_eq_zero]
/-- Exactness characterization for `totalWeakErrorT0`. -/
theorem totalWeakErrorT0_eq_zero_iff (y0Approx z0Approx : ℝ) (u v : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    totalWeakErrorT0 y0Approx z0Approx u v x₀ = 0 ↔ y0Approx = u 0 x₀ ∧ z0Approx = v 0 x₀ := by
  rw [totalWeakErrorT0_apply]
  refine ⟨fun h ↦ ?_, fun ⟨hy, hz⟩ ↦ by simp [hy, hz]⟩
  have h1 := abs_nonneg (y0Approx - u 0 x₀); have h2 := abs_nonneg (z0Approx - v 0 x₀)
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (by linarith)),
    sub_eq_zero.mp (abs_eq_zero.mp (by linarith))⟩
/-- Coincidence of `weakErrorY0` with $|\mathbb{E}[Y_0^{\mathrm{approx}}] -
\mathbb{E}[Y_0^{\mathrm{true}}]|$ when $Y_0^{\mathrm{approx}} = y_0^{\mathrm{approx}}$ and
$Y_0^{\mathrm{true}} = u(0, x_0)$ $P$-a.s. -/
theorem weakErrorY0_eq_abs_integral_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀Approx Y₀True : Ω → ℝ} {y0Approx x₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hApprox : Y₀Approx =ᵐ[P] Function.const Ω y0Approx)
    (hTrue : Y₀True =ᵐ[P] Function.const Ω (u 0 x₀)) :
    weakErrorY0 y0Approx u x₀ = |(∫ ω, Y₀Approx ω ∂P) - ∫ ω, Y₀True ω ∂P| := by
  simpa only [weakErrorY0_apply] using
    (abs_integral_sub_eq_of_ae_const (fun y : ℝ ↦ y) hApprox hTrue).symm
/-- Coincidence of `weakErrorZ0` with $|\mathbb{E}[Z_0^{\mathrm{approx}}] -
\mathbb{E}[Z_0^{\mathrm{true}}]|$ when $Z_0^{\mathrm{approx}} = z_0^{\mathrm{approx}}$ and
$Z_0^{\mathrm{true}} = v(0, x_0)$ $P$-a.s. -/
theorem weakErrorZ0_eq_abs_integral_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z₀Approx Z₀True : Ω → ℝ} {z0Approx x₀ : ℝ} {v : ℝ → ℝ → ℝ}
    (hApprox : Z₀Approx =ᵐ[P] Function.const Ω z0Approx)
    (hTrue : Z₀True =ᵐ[P] Function.const Ω (v 0 x₀)) :
    weakErrorZ0 z0Approx v x₀ = |(∫ ω, Z₀Approx ω ∂P) - ∫ ω, Z₀True ω ∂P| := by
  simpa only [weakErrorZ0_apply] using
    (abs_integral_sub_eq_of_ae_const (fun z : ℝ ↦ z) hApprox hTrue).symm
/-- Under $X_0 = x_0$ $P$-a.s., `totalWeakErrorT0` coincides with the sum of weak errors in mean
against `bsdeMarkovValue T u X 0` and `coupledMarkovControl T v X 0`. -/
theorem totalWeakErrorT0_eq_abs_integral_sub_markovPair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℝ≥0) {X : ℝ≥0 → Ω → ℝ}
    {Y₀Approx Z₀Approx : Ω → ℝ} {y0Approx z0Approx x₀ : ℝ} (u v : ℝ → ℝ → ℝ)
    (hX₀ : X 0 =ᵐ[P] Function.const Ω x₀) (hY₀ : Y₀Approx =ᵐ[P] Function.const Ω y0Approx)
    (hZ₀ : Z₀Approx =ᵐ[P] Function.const Ω z0Approx) :
    totalWeakErrorT0 y0Approx z0Approx u v x₀ =
      |(∫ ω, Y₀Approx ω ∂P) - ∫ ω, bsdeMarkovValue T u X 0 ω ∂P| +
        |(∫ ω, Z₀Approx ω ∂P) - ∫ ω, coupledMarkovControl T v X 0 ω ∂P| := by
  have hYTrue : bsdeMarkovValue T u X 0 =ᵐ[P] Function.const Ω (u 0 x₀) :=
    hX₀.mono fun ω hω ↦ by rw [bsdeMarkovValue_zero, hω]; rfl
  have hZTrue : coupledMarkovControl T v X 0 =ᵐ[P] Function.const Ω (v 0 x₀) :=
    hX₀.mono fun ω hω ↦ by rw [coupledMarkovControl_zero, hω]; rfl
  rw [totalWeakErrorT0_def, weakErrorY0_eq_abs_integral_sub hY₀ hYTrue,
    weakErrorZ0_eq_abs_integral_sub hZ₀ hZTrue]

end ErrorEstimators

/-! ### 3. Example 1: Decoupled Nonlinear FBSDE -/

section Example1Decoupled

/-- Verbatim compiled forward drift $\mu_{\mathrm{comp}}(t, x, y, z) = x(1 + x^2) / (2 + x^2)$
(`main.tex`, line 600). -/
noncomputable def example1DriftCompiled (_t x _y _z : ℝ) : ℝ := x * (1 + x ^ 2) / (2 + x ^ 2)
lemma example1DriftCompiled_def :
    example1DriftCompiled = fun _t x _y _z ↦ x * (1 + x ^ 2) / (2 + x ^ 2) := rfl
@[simp, grind =] theorem example1DriftCompiled_apply (t x y z : ℝ) :
    example1DriftCompiled t x y z = x * (1 + x ^ 2) / (2 + x ^ 2) := rfl
/-- Forward diffusion coefficient $\sigma(t, x, y, z) = (1 + x^2) / (2 + x^2)$ of Example 1. -/
noncomputable def example1Diff (_t x _y _z : ℝ) : ℝ := (1 + x ^ 2) / (2 + x ^ 2)
lemma example1Diff_def : example1Diff = fun _t x _y _z ↦ (1 + x ^ 2) / (2 + x ^ 2) := rfl
@[simp, grind =] theorem example1Diff_apply (t x y z : ℝ) :
    example1Diff t x y z = (1 + x ^ 2) / (2 + x ^ 2) := rfl
/-- Terminal payoff $g(x) = \exp(-x^2 / (T + 1))$ of Example 1 at horizon $T$. -/
noncomputable def example1Terminal (T x : ℝ) : ℝ := Real.exp (-(x ^ 2) / (T + 1))
lemma example1Terminal_def (T : ℝ) : example1Terminal T = fun x ↦ Real.exp (-(x ^ 2) / (T + 1)) :=
  rfl
@[simp, grind =] theorem example1Terminal_apply (T x : ℝ) :
    example1Terminal T x = Real.exp (-(x ^ 2) / (T + 1)) := rfl
/-- Verbatim compiled backward driver $f_{\mathrm{comp}}(t, x, y, z)$ (`main.tex`, lines 601–604),
placing $-x^2 / (t + 1)$ inside $((1 + x^2) / (2 + x^2))^2(\cdots)$. -/
noncomputable def example1DriverCompiled (t x y z : ℝ) : ℝ :=
  (1 / (t + 1)) * Real.exp (-(x ^ 2) / (t + 1)) * (4 * x ^ 2 * (1 + x ^ 2) / (2 + x ^ 2) ^ 3 +
    ((1 + x ^ 2) / (2 + x ^ 2)) ^ 2 * (1 - 2 * x ^ 2 / (t + 1) - x ^ 2 / (t + 1))) +
    (z * x / (2 + x ^ 2) ^ 2) *
      Real.sqrt ((1 + y ^ 2 + Real.exp (-2 * x ^ 2 / (t + 1))) / (1 + 2 * y ^ 2))
lemma example1DriverCompiled_def : example1DriverCompiled = fun t x y z ↦
    (1 / (t + 1)) * Real.exp (-(x ^ 2) / (t + 1)) * (4 * x ^ 2 * (1 + x ^ 2) / (2 + x ^ 2) ^ 3 +
      ((1 + x ^ 2) / (2 + x ^ 2)) ^ 2 * (1 - 2 * x ^ 2 / (t + 1) - x ^ 2 / (t + 1))) +
      (z * x / (2 + x ^ 2) ^ 2) *
        Real.sqrt ((1 + y ^ 2 + Real.exp (-2 * x ^ 2 / (t + 1))) / (1 + 2 * y ^ 2)) := rfl
@[simp, grind =] theorem example1DriverCompiled_apply (t x y z : ℝ) :
    example1DriverCompiled t x y z =
      (1 / (t + 1)) * Real.exp (-(x ^ 2) / (t + 1)) * (4 * x ^ 2 * (1 + x ^ 2) / (2 + x ^ 2) ^ 3 +
        ((1 + x ^ 2) / (2 + x ^ 2)) ^ 2 * (1 - 2 * x ^ 2 / (t + 1) - x ^ 2 / (t + 1))) +
        (z * x / (2 + x ^ 2) ^ 2) *
          Real.sqrt ((1 + y ^ 2 + Real.exp (-2 * x ^ 2 / (t + 1))) / (1 + 2 * y ^ 2)) := rfl
/-- Milstein–Tretyakov / Ruijter–Oosterlee forward drift $\mu(t, x, y, z) = x(1 + x^2) /
(2 + x^2)^3$ for Example 1. -/
noncomputable def example1Drift (_t x _y _z : ℝ) : ℝ := x * (1 + x ^ 2) / (2 + x ^ 2) ^ 3
lemma example1Drift_def : example1Drift = fun _t x _y _z ↦ x * (1 + x ^ 2) / (2 + x ^ 2) ^ 3 := rfl
@[simp, grind =] theorem example1Drift_apply (t x y z : ℝ) :
    example1Drift t x y z = x * (1 + x ^ 2) / (2 + x ^ 2) ^ 3 := rfl
/-- Milstein–Tretyakov / Ruijter–Oosterlee backward driver $f(t, x, y, z)$ for Example 1, placing
$-x^2 / (t + 1)$ outside $((1 + x^2) / (2 + x^2))^2$. -/
noncomputable def example1Driver (t x y z : ℝ) : ℝ :=
  (1 / (t + 1)) * Real.exp (-(x ^ 2) / (t + 1)) * (4 * x ^ 2 * (1 + x ^ 2) / (2 + x ^ 2) ^ 3 +
    ((1 + x ^ 2) / (2 + x ^ 2)) ^ 2 * (1 - 2 * x ^ 2 / (t + 1)) - x ^ 2 / (t + 1)) +
    (z * x / (2 + x ^ 2) ^ 2) *
      Real.sqrt ((1 + y ^ 2 + Real.exp (-2 * x ^ 2 / (t + 1))) / (1 + 2 * y ^ 2))
lemma example1Driver_def : example1Driver = fun t x y z ↦
    (1 / (t + 1)) * Real.exp (-(x ^ 2) / (t + 1)) * (4 * x ^ 2 * (1 + x ^ 2) / (2 + x ^ 2) ^ 3 +
      ((1 + x ^ 2) / (2 + x ^ 2)) ^ 2 * (1 - 2 * x ^ 2 / (t + 1)) - x ^ 2 / (t + 1)) +
      (z * x / (2 + x ^ 2) ^ 2) *
        Real.sqrt ((1 + y ^ 2 + Real.exp (-2 * x ^ 2 / (t + 1))) / (1 + 2 * y ^ 2)) := rfl
@[simp, grind =] theorem example1Driver_apply (t x y z : ℝ) : example1Driver t x y z =
    (1 / (t + 1)) * Real.exp (-(x ^ 2) / (t + 1)) * (4 * x ^ 2 * (1 + x ^ 2) / (2 + x ^ 2) ^ 3 +
      ((1 + x ^ 2) / (2 + x ^ 2)) ^ 2 * (1 - 2 * x ^ 2 / (t + 1)) - x ^ 2 / (t + 1)) +
      (z * x / (2 + x ^ 2) ^ 2) *
        Real.sqrt ((1 + y ^ 2 + Real.exp (-2 * x ^ 2 / (t + 1))) / (1 + 2 * y ^ 2)) := rfl
/-- Exact value decoupling field $u(t, x) = \exp(-x^2 / (t + 1))$ of Example 1. -/
noncomputable def example1Value (t x : ℝ) : ℝ := Real.exp (-(x ^ 2) / (t + 1))
lemma example1Value_def : example1Value = fun t x ↦ Real.exp (-(x ^ 2) / (t + 1)) := rfl
@[simp, grind =] theorem example1Value_apply (t x : ℝ) :
    example1Value t x = Real.exp (-(x ^ 2) / (t + 1)) := rfl
/-- Exact control decoupling field $v(t, x) = -\frac{2x(1 + x^2)}{(t + 1)(2 + x^2)}\,
\exp(-x^2 / (t + 1))$ of Example 1. -/
noncomputable def example1Control (t x : ℝ) : ℝ :=
  -(2 * x * (1 + x ^ 2)) / ((t + 1) * (2 + x ^ 2)) * Real.exp (-(x ^ 2) / (t + 1))
lemma example1Control_def : example1Control = fun t x ↦
    -(2 * x * (1 + x ^ 2)) / ((t + 1) * (2 + x ^ 2)) * Real.exp (-(x ^ 2) / (t + 1)) := rfl
@[simp, grind =] theorem example1Control_apply (t x : ℝ) : example1Control t x =
    -(2 * x * (1 + x ^ 2)) / ((t + 1) * (2 + x ^ 2)) * Real.exp (-(x ^ 2) / (t + 1)) := rfl

private lemma hasDerivAt_space_example1Value (t x : ℝ) :
    HasDerivAt (example1Value t) (-(2 * x) / (t + 1) * example1Value t x) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / (t + 1)) (-(2 * x) / (t + 1)) x :=
    ((hasDerivAt_pow 2 x).neg.div_const (t + 1)).congr_deriv (by ring)
  exact hinner.exp.congr_deriv (by rw [example1Value_apply]; ring)
private lemma deriv_space_example1Value (t x : ℝ) :
    deriv (example1Value t) x = -(2 * x) / (t + 1) * example1Value t x :=
  (hasDerivAt_space_example1Value t x).deriv
private lemma deriv_deriv_space_example1Value (t x : ℝ) :
    deriv (deriv (example1Value t)) x =
      (-2 / (t + 1) + 4 * x ^ 2 / (t + 1) ^ 2) * example1Value t x := by
  have hd1 : deriv (example1Value t) = fun y ↦ (-(2 * y) / (t + 1)) * example1Value t y :=
    funext fun y ↦ deriv_space_example1Value t y
  have hlin : HasDerivAt (fun y : ℝ ↦ -(2 * y) / (t + 1)) (-2 / (t + 1)) x :=
    (((hasDerivAt_id' x).const_mul (2 : ℝ)).neg.div_const (t + 1)).congr_deriv (by ring)
  rw [hd1, (hlin.fun_mul (hasDerivAt_space_example1Value t x)).deriv]
  simp only [div_eq_mul_inv, ← inv_pow]; ring
private lemma hasDerivAt_time_example1Value {t : ℝ} (ht : t + 1 ≠ 0) (x : ℝ) :
    HasDerivAt (fun s ↦ example1Value s x) ((x ^ 2 / (t + 1) ^ 2) * example1Value t x) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ -(x ^ 2) / (s + 1)) (x ^ 2 / (t + 1) ^ 2) t :=
    ((hasDerivAt_const t (-(x ^ 2))).div ((hasDerivAt_id' t).add_const (1 : ℝ)) ht).congr_deriv
      (by ring)
  exact hinner.exp.congr_deriv (by rw [example1Value_apply]; ring)
private lemma sqrt_factor_example1Value (t x : ℝ) :
    Real.sqrt ((1 + (example1Value t x) ^ 2 + Real.exp (-2 * x ^ 2 / (t + 1))) /
      (1 + 2 * (example1Value t x) ^ 2)) = 1 := by
  have hexp_sq : (example1Value t x) ^ 2 = Real.exp (-2 * x ^ 2 / (t + 1)) := by
    rw [example1Value_apply, sq, ← Real.exp_add]; congr 1; ring
  have hden : 1 + 2 * (example1Value t x) ^ 2 ≠ 0 := by positivity
  rw [← hexp_sq, show 1 + (example1Value t x) ^ 2 + (example1Value t x) ^ 2 =
      1 + 2 * (example1Value t x) ^ 2 by ring, div_self hden, Real.sqrt_one]

/-- **Exact Feynman–Kac PDE verification for Example 1**: for every horizon $0 < T$,
`(example1Value, example1Control)` solves `SolvesCoupledFeynmanKacPDE` on $[0, T] \times
\mathbb{R}$ with `example1Drift`, `example1Diff`, `example1Driver`, and `example1Terminal T`. -/
theorem solvesCoupledFeynmanKacPDE_example1 {T : ℝ} (hT : 0 < T) :
    SolvesCoupledFeynmanKacPDE T example1Drift example1Diff example1Driver
      (example1Terminal T) example1Value example1Control := by
  refine ⟨hT, ?_, fun _ ht x ↦
    (hasDerivAt_time_example1Value (by linarith [ht.1]) x).differentiableAt, fun _ ↦ rfl, ?_, ?_⟩
  · intro t _ x
    exact (Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const (t + 1)) :
      ContDiff ℝ 2 (example1Value t)).contDiffAt
  · intro t ht x
    have ht1 : t + 1 ≠ 0 := (by linarith [ht.1]); have hx2 : 2 + x ^ 2 ≠ 0 := by positivity
    rw [example1Control_apply, deriv_space_example1Value, example1Diff_apply, example1Value_apply]
    field_simp [ht1, hx2]
  · intro t ht x
    have ht1 : t + 1 ≠ 0 := (by linarith [ht.1]); have hx2 : 2 + x ^ 2 ≠ 0 := by positivity
    rw [coupledPDEResidual_apply, (hasDerivAt_time_example1Value ht1 x).deriv,
      deriv_space_example1Value, deriv_deriv_space_example1Value, example1Drift_apply,
      example1Diff_apply, example1Driver_apply, sqrt_factor_example1Value, example1Control_apply,
      example1Value_apply]
    field_simp [ht1, hx2]; ring
/-- Explicit evaluation of the verbatim compiled Example 1 PDE residual at $(t, x) = (0, 1)$. -/
theorem coupledPDEResidual_example1Compiled_at_zero_one :
    coupledPDEResidual example1DriftCompiled example1Diff example1DriverCompiled
      example1Value example1Control 0 1 = -(17 / 27 : ℝ) * Real.exp (-1) := by
  have ht1 : (0 : ℝ) + 1 ≠ 0 := by norm_num
  rw [coupledPDEResidual_apply, (hasDerivAt_time_example1Value ht1 1).deriv,
    deriv_space_example1Value, deriv_deriv_space_example1Value, example1DriftCompiled_apply,
    example1Diff_apply, example1DriverCompiled_apply, sqrt_factor_example1Value,
    example1Control_apply, example1Value_apply]
  norm_num; ring
/-- **Compiled-display discrepancy witness for Example 1**: at $(t, x) = (0, 1)$, the parabolic
residual of `(example1Value, example1Control)` under `example1DriftCompiled` and
`example1DriverCompiled` is nonzero. -/
theorem coupledPDEResidual_example1Compiled_ne_zero :
    coupledPDEResidual example1DriftCompiled example1Diff example1DriverCompiled
      example1Value example1Control 0 1 ≠ 0 := by
  rw [coupledPDEResidual_example1Compiled_at_zero_one]
  exact mul_ne_zero (by norm_num) (Real.exp_ne_zero (-1))
/-- For every $0 < T$ (including $T = 10$), `(example1Value, example1Control)` does not satisfy
`SolvesCoupledFeynmanKacPDE` under `example1DriftCompiled` and `example1DriverCompiled`. -/
theorem not_solvesCoupledFeynmanKacPDE_example1Compiled {T : ℝ} (hT : 0 < T) :
    ¬ SolvesCoupledFeynmanKacPDE T example1DriftCompiled example1Diff example1DriverCompiled
        (example1Terminal T) example1Value example1Control := fun hsol ↦
  coupledPDEResidual_example1Compiled_ne_zero (hsol.residual_eq_zero ⟨le_rfl, hT⟩ 1)

end Example1Decoupled

/-! ### 4. Example 2: Partially and Drift-$Z$-Coupled Trigonometric FBSDE -/

section Example2Trigonometric

/-- Coupled forward drift $\mu(t, x, y, z) = \kappa_y \bar{\sigma} y + \kappa_z z$ of Example 2. -/
def example2Drift (κ_y κ_z σBar _t _x y z : ℝ) : ℝ := κ_y * σBar * y + κ_z * z
lemma example2Drift_def (κ_y κ_z σBar : ℝ) :
    example2Drift κ_y κ_z σBar = fun _t _x y z ↦ κ_y * σBar * y + κ_z * z := rfl
@[simp, grind =] theorem example2Drift_apply (κ_y κ_z σBar t x y z : ℝ) :
    example2Drift κ_y κ_z σBar t x y z = κ_y * σBar * y + κ_z * z := rfl
/-- $Y$-coupled forward diffusion $\sigma(t, x, y, z) = \bar{\sigma} y$ of Example 2. -/
def example2Diff (σBar _t _x y _z : ℝ) : ℝ := σBar * y
lemma example2Diff_def (σBar : ℝ) : example2Diff σBar = fun _t _x y _z ↦ σBar * y := rfl
@[simp, grind =] theorem example2Diff_apply (σBar t x y z : ℝ) :
    example2Diff σBar t x y z = σBar * y := rfl
/-- Trigonometric terminal payoff $g(x) = \sin x$ of Example 2. -/
noncomputable def example2Terminal (x : ℝ) : ℝ := Real.sin x
lemma example2Terminal_def : example2Terminal = Real.sin := rfl
@[simp, grind =] theorem example2Terminal_apply (x : ℝ) : example2Terminal x = Real.sin x := rfl
/-- Coupled backward driver $f(t, x, y, z)$ of Example 2 (`main.tex`, line 624). -/
noncomputable def example2Driver (T r σBar κ_y κ_z t x y z : ℝ) : ℝ :=
  -r * y + (1 / 2 : ℝ) * Real.exp (-3 * r * (T - t)) * σBar ^ 2 * (Real.sin x) ^ 3 -
    κ_y * z - κ_z * σBar * Real.exp (-3 * r * (T - t)) * Real.sin x * (Real.cos x) ^ 2
lemma example2Driver_def (T r σBar κ_y κ_z : ℝ) : example2Driver T r σBar κ_y κ_z = fun t x y z ↦
    -r * y + (1 / 2 : ℝ) * Real.exp (-3 * r * (T - t)) * σBar ^ 2 * (Real.sin x) ^ 3 -
      κ_y * z - κ_z * σBar * Real.exp (-3 * r * (T - t)) * Real.sin x * (Real.cos x) ^ 2 := rfl
@[simp, grind =] theorem example2Driver_apply (T r σBar κ_y κ_z t x y z : ℝ) :
    example2Driver T r σBar κ_y κ_z t x y z =
      -r * y + (1 / 2 : ℝ) * Real.exp (-3 * r * (T - t)) * σBar ^ 2 * (Real.sin x) ^ 3 -
        κ_y * z - κ_z * σBar * Real.exp (-3 * r * (T - t)) * Real.sin x * (Real.cos x) ^ 2 := rfl
/-- Exact value decoupling field $u(t, x) = e^{-r(T - t)} \sin x$ of Example 2. -/
noncomputable def example2Value (T r t x : ℝ) : ℝ := Real.exp (-r * (T - t)) * Real.sin x
lemma example2Value_def (T r : ℝ) :
    example2Value T r = fun t x ↦ Real.exp (-r * (T - t)) * Real.sin x := rfl
@[simp, grind =] theorem example2Value_apply (T r t x : ℝ) :
    example2Value T r t x = Real.exp (-r * (T - t)) * Real.sin x := rfl
/-- Exact control decoupling field $v(t, x) = e^{-2 r (T - t)} \bar{\sigma} \sin x \cos x$. -/
noncomputable def example2Control (T r σBar t x : ℝ) : ℝ :=
  Real.exp (-2 * r * (T - t)) * σBar * Real.sin x * Real.cos x
lemma example2Control_def (T r σBar : ℝ) : example2Control T r σBar =
    fun t x ↦ Real.exp (-2 * r * (T - t)) * σBar * Real.sin x * Real.cos x := rfl
@[simp, grind =] theorem example2Control_apply (T r σBar t x : ℝ) : example2Control T r σBar t x =
    Real.exp (-2 * r * (T - t)) * σBar * Real.sin x * Real.cos x := rfl

private lemma hasDerivAt_time_example2Value (T r t x : ℝ) :
    HasDerivAt (fun s ↦ example2Value T r s x) (r * Real.exp (-r * (T - t)) * Real.sin x) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -r * (T - s)) r t :=
    (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).const_mul (-r)).congr_deriv (by ring)
  exact (hlin.exp.mul_const (Real.sin x)).congr_deriv (by ring)
private lemma deriv_space_example2Value (T r t x : ℝ) :
    deriv (example2Value T r t) x = Real.exp (-r * (T - t)) * Real.cos x :=
  ((Real.hasDerivAt_sin x).const_mul (Real.exp (-r * (T - t)))).deriv
private lemma deriv_deriv_space_example2Value (T r t x : ℝ) :
    deriv (deriv (example2Value T r t)) x = -Real.exp (-r * (T - t)) * Real.sin x := by
  have hd1 : deriv (example2Value T r t) = fun y ↦ Real.exp (-r * (T - t)) * Real.cos y :=
    funext fun y ↦ deriv_space_example2Value T r t y
  rw [hd1, ((Real.hasDerivAt_cos x).const_mul (Real.exp (-r * (T - t)))).deriv]; ring

/-- **Exact Feynman–Kac PDE verification for Example 2**: for every $0 < T$ and all real parameters
$(r, \bar{\sigma}, \kappa_y, \kappa_z)$, `(example2Value T r, example2Control T r σBar)` solves
`SolvesCoupledFeynmanKacPDE` verbatim on $[0, T] \times \mathbb{R}$. -/
theorem solvesCoupledFeynmanKacPDE_example2 {T : ℝ} (hT : 0 < T) (r σBar κ_y κ_z : ℝ) :
    SolvesCoupledFeynmanKacPDE T (example2Drift κ_y κ_z σBar) (example2Diff σBar)
      (example2Driver T r σBar κ_y κ_z) example2Terminal
      (example2Value T r) (example2Control T r σBar) := by
  have hexp2 : ∀ t : ℝ, Real.exp (-2 * r * (T - t)) = (Real.exp (-r * (T - t))) ^ 2 := fun t ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp3 : ∀ t : ℝ, Real.exp (-3 * r * (T - t)) = (Real.exp (-r * (T - t))) ^ 3 := fun t ↦ by
    rw [pow_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine ⟨hT, fun t _ x ↦ (contDiff_const.mul Real.contDiff_sin :
      ContDiff ℝ 2 (example2Value T r t)).contDiffAt,
    fun t _ x ↦ (hasDerivAt_time_example2Value T r t x).differentiableAt,
    fun x ↦ by simp [example2Value_apply, example2Terminal_apply], ?_, ?_⟩
  · intro t _ x
    rw [example2Control_apply, deriv_space_example2Value, example2Diff_apply, example2Value_apply,
      hexp2 t]; ring
  · intro t _ x
    rw [coupledPDEResidual_apply, (hasDerivAt_time_example2Value T r t x).deriv,
      deriv_space_example2Value, deriv_deriv_space_example2Value, example2Drift_apply,
      example2Diff_apply, example2Driver_apply, example2Value_apply, example2Control_apply,
      hexp2 t, hexp3 t]; ring

private lemma lipschitzWith_affine_coord {c : ℝ} {g : ℝ → ℝ}
    (hsub : ∀ u₁ u₂, g u₁ - g u₂ = c * (u₁ - u₂)) : LipschitzWith ‖c‖₊ g := by
  rw [lipschitzWith_iff_dist_le_mul]; intro u₁ u₂
  rw [Real.dist_eq, Real.dist_eq, hsub u₁ u₂, abs_mul, coe_nnNorm, Real.norm_eq_abs]
/-- Uniform Lipschitz continuity of `example2Driver` in $y$ with constant $\|r\|_+$. -/
theorem lipschitzWith_y_example2Driver (T r σBar κ_y κ_z t x z : ℝ) :
    LipschitzWith ‖r‖₊ (fun y ↦ example2Driver T r σBar κ_y κ_z t x y z) := by
  simpa only [nnNorm_neg] using lipschitzWith_affine_coord (c := -r) fun y₁ y₂ ↦ by
    rw [example2Driver_apply, example2Driver_apply]; ring
/-- Uniform Lipschitz continuity of `example2Driver` in $z$ with constant $\|\kappa_y\|_+$. -/
theorem lipschitzWith_z_example2Driver (T r σBar κ_y κ_z t x y : ℝ) :
    LipschitzWith ‖κ_y‖₊ (fun z ↦ example2Driver T r σBar κ_y κ_z t x y z) := by
  simpa only [nnNorm_neg] using lipschitzWith_affine_coord (c := -κ_y) fun z₁ z₂ ↦ by
    rw [example2Driver_apply, example2Driver_apply]; ring
/-- Backward $\theta$-scheme Picard contraction for `example2Driver` whenever $0 \le \theta_1$,
$0 \le \Delta t$, and $\theta_1\,\Delta t\,|r| < 1$. -/
theorem contractingWith_zhaoThetaYRhs_example2Driver {θ₁ dt : ℝ}
    (T r σBar κ_y κ_z t x z expY expF_next : ℝ) (hθ₁ : 0 ≤ θ₁) (hdt : 0 ≤ dt)
    (hsmall : θ₁ * dt * |r| < 1) :
    ∃ K : ℝ≥0, (K : ℝ) = θ₁ * dt * |r| ∧ ContractingWith K
      (fun y ↦ zhaoThetaYRhs θ₁ dt expY expF_next (example2Driver T r σBar κ_y κ_z t x y z)) := by
  have hsmall' : θ₁ * dt * (‖r‖₊ : ℝ) < 1 := by simpa only [coe_nnNorm, Real.norm_eq_abs]
  obtain ⟨K, hK, hcontr⟩ := contractingWith_zhaoThetaYRhs (expY := expY) (expF_next := expF_next)
    hθ₁ hdt (lipschitzWith_y_example2Driver T r σBar κ_y κ_z t x z) hsmall'
  exact ⟨K, by simpa only [coe_nnNorm, Real.norm_eq_abs] using hK, hcontr⟩

end Example2Trigonometric

/-! ### 5. Example 3: Fully Coupled LQ Stochastic Optimal Control FBSDE -/

section Example3LQControl

/-- Scalar linear-quadratic stochastic optimal control coefficients `(A, B, C, D, β, Σ, R_x, R_xu,
R_u, G)` from Section 4.3 (`main.tex`, lines 730–736). -/
@[ext] structure LQControlCoefficients where
  /-- State drift feedback, control drift, state/control volatility, and inhomogeneous offsets. -/
  (A B C D β Sigma_vol : ℝ)
  /-- Running state, cross state-control, quadratic control, and terminal state cost weights. -/
  (R_x R_xu R_u G : ℝ)

/-- Fully coupled forward drift $\mu(t, x, y, z)$ (`main.tex`, line 730). -/
noncomputable def example3Drift (p : LQControlCoefficients) (_t x y z : ℝ) : ℝ :=
  (p.A - p.B * (p.R_xu / p.R_u)) * x + (p.B ^ 2 / p.R_u) * y + (p.B * p.D / p.R_u) * z + p.β
lemma example3Drift_def (p : LQControlCoefficients) : example3Drift p = fun _t x y z ↦
    (p.A - p.B * (p.R_xu / p.R_u)) * x + (p.B ^ 2 / p.R_u) * y +
      (p.B * p.D / p.R_u) * z + p.β := rfl
@[simp, grind =] theorem example3Drift_apply (p : LQControlCoefficients) (t x y z : ℝ) :
    example3Drift p t x y z = (p.A - p.B * (p.R_xu / p.R_u)) * x +
      (p.B ^ 2 / p.R_u) * y + (p.B * p.D / p.R_u) * z + p.β := rfl
/-- Fully $(X, Y, Z)$-coupled forward diffusion $\sigma(t, x, y, z)$ (`main.tex`, line 731). -/
noncomputable def example3Diff (p : LQControlCoefficients) (_t x y z : ℝ) : ℝ :=
  (p.C - p.D * (p.R_xu / p.R_u)) * x + (p.D * p.B / p.R_u) * y +
    (p.D ^ 2 / p.R_u) * z + p.Sigma_vol
lemma example3Diff_def (p : LQControlCoefficients) : example3Diff p = fun _t x y z ↦
    (p.C - p.D * (p.R_xu / p.R_u)) * x + (p.D * p.B / p.R_u) * y +
      (p.D ^ 2 / p.R_u) * z + p.Sigma_vol := rfl
@[simp, grind =] theorem example3Diff_apply (p : LQControlCoefficients) (t x y z : ℝ) :
    example3Diff p t x y z = (p.C - p.D * (p.R_xu / p.R_u)) * x +
      (p.D * p.B / p.R_u) * y + (p.D ^ 2 / p.R_u) * z + p.Sigma_vol := rfl
/-- Linear terminal condition $g(x) = -G x$ of Example 3 (`main.tex`, line 731). -/
def example3Terminal (p : LQControlCoefficients) (x : ℝ) : ℝ := -p.G * x
lemma example3Terminal_def (p : LQControlCoefficients) :
    example3Terminal p = fun x ↦ -p.G * x := rfl
@[simp, grind =] theorem example3Terminal_apply (p : LQControlCoefficients) (x : ℝ) :
    example3Terminal p x = -p.G * x := rfl
/-- Verbatim compiled backward driver $f(t, x, y, z)$ (`main.tex`, line 732). -/
noncomputable def example3Driver (p : LQControlCoefficients) (_t x y z : ℝ) : ℝ :=
  (p.A - p.B * p.R_xu / p.R_u) * y + (p.C - p.D * p.R_xu / p.R_u) * z -
    (p.R_x - p.R_xu / p.R_u) * x
lemma example3Driver_def (p : LQControlCoefficients) : example3Driver p = fun _t x y z ↦
    (p.A - p.B * p.R_xu / p.R_u) * y + (p.C - p.D * p.R_xu / p.R_u) * z -
      (p.R_x - p.R_xu / p.R_u) * x := rfl
@[simp, grind =] theorem example3Driver_apply (p : LQControlCoefficients) (t x y z : ℝ) :
    example3Driver p t x y z = (p.A - p.B * p.R_xu / p.R_u) * y +
      (p.C - p.D * p.R_xu / p.R_u) * z - (p.R_x - p.R_xu / p.R_u) * x := rfl
/-- Implicit $Z$-coupling denominator $\Delta(t) = 1 - \frac{D^2}{R_u} P(t)$. -/
noncomputable def example3RiccatiDenom (p : LQControlCoefficients) (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - (p.D ^ 2 / p.R_u) * P t
lemma example3RiccatiDenom_def (p : LQControlCoefficients) (P : ℝ → ℝ) :
    example3RiccatiDenom p P = fun t ↦ 1 - (p.D ^ 2 / p.R_u) * P t := rfl
@[simp, grind =] theorem example3RiccatiDenom_apply (p : LQControlCoefficients) (P : ℝ → ℝ)
    (t : ℝ) : example3RiccatiDenom p P t = 1 - (p.D ^ 2 / p.R_u) * P t := rfl
/-- Linear state feedback gain $K_x(t)$ in $v(t, x) = K_x(t) x + K_0(t)$. -/
noncomputable def example3RiccatiGainX (p : LQControlCoefficients) (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  P t * ((p.C - p.D * (p.R_xu / p.R_u)) + (p.D * p.B / p.R_u) * P t) / example3RiccatiDenom p P t
lemma example3RiccatiGainX_def (p : LQControlCoefficients) (P : ℝ → ℝ) :
    example3RiccatiGainX p P = fun t ↦ P t * ((p.C - p.D * (p.R_xu / p.R_u)) +
      (p.D * p.B / p.R_u) * P t) / example3RiccatiDenom p P t := rfl
@[simp, grind =] theorem example3RiccatiGainX_apply (p : LQControlCoefficients) (P : ℝ → ℝ)
    (t : ℝ) : example3RiccatiGainX p P t = P t * ((p.C - p.D * (p.R_xu / p.R_u)) +
      (p.D * p.B / p.R_u) * P t) / example3RiccatiDenom p P t := rfl
/-- Affine offset $K_0(t) = \frac{P(t)((D B / R_u) q(t) + \Sigma)}{1 - (D^2 / R_u) P(t)}$. -/
noncomputable def example3RiccatiGainConst (p : LQControlCoefficients) (P q : ℝ → ℝ) (t : ℝ) : ℝ :=
  P t * ((p.D * p.B / p.R_u) * q t + p.Sigma_vol) / example3RiccatiDenom p P t
lemma example3RiccatiGainConst_def (p : LQControlCoefficients) (P q : ℝ → ℝ) :
    example3RiccatiGainConst p P q = fun t ↦
      P t * ((p.D * p.B / p.R_u) * q t + p.Sigma_vol) / example3RiccatiDenom p P t := rfl
@[simp, grind =] theorem example3RiccatiGainConst_apply (p : LQControlCoefficients) (P q : ℝ → ℝ)
    (t : ℝ) : example3RiccatiGainConst p P q t =
      P t * ((p.D * p.B / p.R_u) * q t + p.Sigma_vol) / example3RiccatiDenom p P t := rfl
/-- Affine Riccati value decoupling field $u(t, x) = P(t) x + q(t)$ for Example 3. -/
def example3RiccatiValue (P q : ℝ → ℝ) (t x : ℝ) : ℝ := P t * x + q t
lemma example3RiccatiValue_def (P q : ℝ → ℝ) :
    example3RiccatiValue P q = fun t x ↦ P t * x + q t := rfl
@[simp, grind =] theorem example3RiccatiValue_apply (P q : ℝ → ℝ) (t x : ℝ) :
    example3RiccatiValue P q t x = P t * x + q t := rfl
/-- Affine Riccati control decoupling field $v(t, x) = K_x(t) x + K_0(t)$ for Example 3. -/
noncomputable def example3RiccatiControl (p : LQControlCoefficients) (P q : ℝ → ℝ) (t x : ℝ) : ℝ :=
  example3RiccatiGainX p P t * x + example3RiccatiGainConst p P q t
lemma example3RiccatiControl_def (p : LQControlCoefficients) (P q : ℝ → ℝ) :
    example3RiccatiControl p P q = fun t x ↦
      example3RiccatiGainX p P t * x + example3RiccatiGainConst p P q t := rfl
@[simp, grind =] theorem example3RiccatiControl_apply (p : LQControlCoefficients) (P q : ℝ → ℝ)
    (t x : ℝ) : example3RiccatiControl p P q t x =
      example3RiccatiGainX p P t * x + example3RiccatiGainConst p P q t := rfl

/-- Coupled terminal Riccati ODE system on $[0, T]$ for Example 3. -/
def SolvesExample3Riccati (T : ℝ) (p : LQControlCoefficients) (P q : ℝ → ℝ) : Prop :=
  0 < T ∧ p.R_u ≠ 0 ∧ (∀ t ∈ Ico 0 T, DifferentiableAt ℝ P t) ∧
    (∀ t ∈ Ico 0 T, DifferentiableAt ℝ q t) ∧ P T = -p.G ∧ q T = 0 ∧
    (∀ t ∈ Icc 0 T, 1 - (p.D ^ 2 / p.R_u) * P t ≠ 0) ∧
    (∀ t ∈ Ico 0 T, deriv P t + 2 * (p.A - p.B * p.R_xu / p.R_u) * P t +
      (p.B ^ 2 / p.R_u) * (P t) ^ 2 + ((p.C - p.D * p.R_xu / p.R_u) +
        (p.B * p.D / p.R_u) * P t) * example3RiccatiGainX p P t - (p.R_x - p.R_xu / p.R_u) = 0) ∧
    (∀ t ∈ Ico 0 T, deriv q t + ((p.A - p.B * p.R_xu / p.R_u) + (p.B ^ 2 / p.R_u) * P t) * q t +
      ((p.C - p.D * p.R_xu / p.R_u) + (p.B * p.D / p.R_u) * P t) *
        example3RiccatiGainConst p P q t + P t * p.β = 0)
lemma solvesExample3Riccati_def (T : ℝ) (p : LQControlCoefficients) (P q : ℝ → ℝ) :
    SolvesExample3Riccati T p P q = (0 < T ∧ p.R_u ≠ 0 ∧
      (∀ t ∈ Ico 0 T, DifferentiableAt ℝ P t) ∧ (∀ t ∈ Ico 0 T, DifferentiableAt ℝ q t) ∧
      P T = -p.G ∧ q T = 0 ∧ (∀ t ∈ Icc 0 T, 1 - (p.D ^ 2 / p.R_u) * P t ≠ 0) ∧
      (∀ t ∈ Ico 0 T, deriv P t + 2 * (p.A - p.B * p.R_xu / p.R_u) * P t +
        (p.B ^ 2 / p.R_u) * (P t) ^ 2 + ((p.C - p.D * p.R_xu / p.R_u) +
          (p.B * p.D / p.R_u) * P t) * example3RiccatiGainX p P t - (p.R_x - p.R_xu / p.R_u) = 0) ∧
      (∀ t ∈ Ico 0 T, deriv q t + ((p.A - p.B * p.R_xu / p.R_u) + (p.B ^ 2 / p.R_u) * P t) * q t +
        ((p.C - p.D * p.R_xu / p.R_u) + (p.B * p.D / p.R_u) * P t) *
          example3RiccatiGainConst p P q t + P t * p.β = 0)) := rfl
@[simp, grind =] theorem solvesExample3Riccati_iff {T : ℝ} {p : LQControlCoefficients}
    {P q : ℝ → ℝ} :
    SolvesExample3Riccati T p P q ↔ 0 < T ∧ p.R_u ≠ 0 ∧
      (∀ t ∈ Ico 0 T, DifferentiableAt ℝ P t) ∧ (∀ t ∈ Ico 0 T, DifferentiableAt ℝ q t) ∧
      P T = -p.G ∧ q T = 0 ∧ (∀ t ∈ Icc 0 T, 1 - (p.D ^ 2 / p.R_u) * P t ≠ 0) ∧
      (∀ t ∈ Ico 0 T, deriv P t + 2 * (p.A - p.B * p.R_xu / p.R_u) * P t +
        (p.B ^ 2 / p.R_u) * (P t) ^ 2 + ((p.C - p.D * p.R_xu / p.R_u) +
          (p.B * p.D / p.R_u) * P t) * example3RiccatiGainX p P t - (p.R_x - p.R_xu / p.R_u) = 0) ∧
      (∀ t ∈ Ico 0 T, deriv q t + ((p.A - p.B * p.R_xu / p.R_u) + (p.B ^ 2 / p.R_u) * P t) * q t +
        ((p.C - p.D * p.R_xu / p.R_u) + (p.B * p.D / p.R_u) * P t) *
          example3RiccatiGainConst p P q t + P t * p.β = 0) := Iff.rfl

private lemma deriv_space_example3RiccatiValue (P q : ℝ → ℝ) (t x : ℝ) :
    deriv (example3RiccatiValue P q t) x = P t := by
  have h := ((hasDerivAt_id' x).const_mul (P t)).fun_add (hasDerivAt_const x (q t))
  simpa only [example3RiccatiValue_def, mul_one, add_zero] using h.deriv
private lemma deriv_deriv_space_example3RiccatiValue (P q : ℝ → ℝ) (t x : ℝ) :
    deriv (deriv (example3RiccatiValue P q t)) x = 0 := by
  rw [funext fun y ↦ deriv_space_example3RiccatiValue P q t y, deriv_const]

/-- **Riccati-to-PDE verification theorem for Example 3**: whenever `(P, q)` satisfies
`SolvesExample3Riccati T p P q`, `(example3RiccatiValue P q, example3RiccatiControl p P q)` solves
`SolvesCoupledFeynmanKacPDE` on $[0, T] \times \mathbb{R}$. -/
theorem solvesCoupledFeynmanKacPDE_example3_of_riccati {T : ℝ} {p : LQControlCoefficients}
    {P q : ℝ → ℝ} (hric : SolvesExample3Riccati T p P q) :
    SolvesCoupledFeynmanKacPDE T (example3Drift p) (example3Diff p) (example3Driver p)
      (example3Terminal p) (example3RiccatiValue P q) (example3RiccatiControl p P q) := by
  rcases hric with ⟨hT, hRu, hP_diff, hq_diff, hPT, hqT, hden, hodeP, hodeQ⟩
  refine ⟨hT, fun t _ x ↦ ((contDiff_const.mul contDiff_id).add contDiff_const :
      ContDiff ℝ 2 (example3RiccatiValue P q t)).contDiffAt, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    exact (((hP_diff t ht).mul_const x).add (hq_diff t ht)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  · intro x; rw [example3RiccatiValue_apply, hPT, hqT, example3Terminal_apply, add_zero]
  · intro t ht x
    have hd : example3RiccatiDenom p P t ≠ 0 := hden t ht
    rw [deriv_space_example3RiccatiValue, example3Diff_apply, example3RiccatiValue_apply,
      example3RiccatiControl_apply, example3RiccatiGainX_apply, example3RiccatiGainConst_apply]
    field_simp [hd, hRu]; rw [example3RiccatiDenom_apply]; field_simp [hRu]; ring
  · intro t ht x
    have hdt_u : deriv (fun s ↦ example3RiccatiValue P q s x) t = deriv P t * x + deriv q t :=
      (((hP_diff t ht).hasDerivAt.mul_const x).add (hq_diff t ht).hasDerivAt).deriv
    rw [coupledPDEResidual_apply, hdt_u, deriv_space_example3RiccatiValue,
      deriv_deriv_space_example3RiccatiValue, example3Drift_apply, example3Driver_apply,
      example3RiccatiValue_apply, example3RiccatiControl_apply]
    trans (deriv P t + 2 * (p.A - p.B * p.R_xu / p.R_u) * P t + (p.B ^ 2 / p.R_u) * (P t) ^ 2 +
        ((p.C - p.D * p.R_xu / p.R_u) + (p.B * p.D / p.R_u) * P t) * example3RiccatiGainX p P t -
        (p.R_x - p.R_xu / p.R_u)) * x +
      (deriv q t + ((p.A - p.B * p.R_xu / p.R_u) + (p.B ^ 2 / p.R_u) * P t) * q t +
        ((p.C - p.D * p.R_xu / p.R_u) + (p.B * p.D / p.R_u) * P t) *
          example3RiccatiGainConst p P q t + P t * p.β)
    · simp_rw [mul_div_assoc]; ring
    · rw [hodeP t ht, hodeQ t ht, zero_mul, add_zero]
/-- Uniform Lipschitz continuity of `example3Driver p` in $y$. -/
theorem lipschitzWith_y_example3Driver (p : LQControlCoefficients) (t x z : ℝ) :
    LipschitzWith ‖p.A - p.B * p.R_xu / p.R_u‖₊ (fun y ↦ example3Driver p t x y z) :=
  lipschitzWith_affine_coord fun y₁ y₂ ↦ by rw [example3Driver_apply, example3Driver_apply]; ring
/-- Uniform Lipschitz continuity of `example3Driver p` in $z$. -/
theorem lipschitzWith_z_example3Driver (p : LQControlCoefficients) (t x y : ℝ) :
    LipschitzWith ‖p.C - p.D * p.R_xu / p.R_u‖₊ (fun z ↦ example3Driver p t x y z) :=
  lipschitzWith_affine_coord fun z₁ z₂ ↦ by rw [example3Driver_apply, example3Driver_apply]; ring

/-- Benchmark LQ parameter values from Section 4.3 (`main.tex`, line 736). -/
noncomputable def example3PaperBenchmarkCoeffs : LQControlCoefficients where
  A := -1; B := 1 / 10; C := 1; D := 1 / 100; β := 0
  Sigma_vol := 1 / 20; R_x := 2; R_xu := 0; R_u := 2; G := 2
/-- Strict $Z$-dependence of `example3Diff` at `example3PaperBenchmarkCoeffs`. -/
theorem example3Diff_paperBenchmark_ne_of_ne (t x y : ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≠ z₂) :
    example3Diff example3PaperBenchmarkCoeffs t x y z₁ ≠
      example3Diff example3PaperBenchmarkCoeffs t x y z₂ := by
  intro heq; rw [example3Diff_apply, example3Diff_apply] at heq
  dsimp [example3PaperBenchmarkCoeffs] at heq; exact hz (by linarith)
/-- Unique explicit solution $z_N(x) = -\frac{19980}{10001} x - \frac{1000}{10001}$ of
$z = (-G)\,\sigma(T, x, -G x, z)$ at `example3PaperBenchmarkCoeffs`. -/
theorem example3PaperBenchmark_terminalControl_iff (T x z : ℝ) :
    z = -example3PaperBenchmarkCoeffs.G * example3Diff example3PaperBenchmarkCoeffs T x
        (-example3PaperBenchmarkCoeffs.G * x) z ↔
      z = -(19980 / 10001 : ℝ) * x - 1000 / 10001 := by
  rw [example3Diff_apply]; dsimp [example3PaperBenchmarkCoeffs]
  constructor <;> intro h <;> linarith
/-- Uniform `LipschitzWith 1` regularity in $y$ of `example3Driver example3PaperBenchmarkCoeffs`. -/
theorem lipschitzWith_y_example3Driver_paperBenchmark (t x z : ℝ) :
    LipschitzWith 1 (fun y ↦ example3Driver example3PaperBenchmarkCoeffs t x y z) := by
  have hnorm : ‖example3PaperBenchmarkCoeffs.A - example3PaperBenchmarkCoeffs.B *
      example3PaperBenchmarkCoeffs.R_xu / example3PaperBenchmarkCoeffs.R_u‖₊ = (1 : ℝ≥0) := by
    ext; dsimp [example3PaperBenchmarkCoeffs]; norm_num
  simpa only [hnorm] using lipschitzWith_y_example3Driver example3PaperBenchmarkCoeffs t x z

/-- Concrete non-degenerate fully $(x, y, z)$-coupled LQ coefficient witness. -/
noncomputable def example3CoupledWitnessCoeffs : LQControlCoefficients where
  A := -2; B := 1; C := 2; D := 1; β := 0
  Sigma_vol := 2; R_x := 9 / 2; R_xu := 0; R_u := 1; G := 1
/-- Stationary Riccati slope $P(t) = -1$ for `example3CoupledWitnessCoeffs`. -/
def example3CoupledWitnessP : ℝ → ℝ := fun _ ↦ -1
/-- Smooth time-dependent Riccati offset $q_T(t) = \frac{2}{7}(e^{-\frac{7}{2}(T - t)} - 1)$. -/
noncomputable def example3CoupledWitnessQ (T t : ℝ) : ℝ :=
  (2 / 7 : ℝ) * (Real.exp (-(7 / 2 : ℝ) * (T - t)) - 1)
private lemma hasDerivAt_example3CoupledWitnessQ (T t : ℝ) :
    HasDerivAt (example3CoupledWitnessQ T) (Real.exp (-(7 / 2 : ℝ) * (T - t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(7 / 2 : ℝ) * (T - s)) (7 / 2 : ℝ) t :=
    (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).const_mul (-(7 / 2 : ℝ))).congr_deriv (by ring)
  exact ((hlin.exp.sub_const 1).const_mul (2 / 7 : ℝ)).congr_deriv (by ring)
/-- `(example3CoupledWitnessP, example3CoupledWitnessQ T)` solves `SolvesExample3Riccati`. -/
theorem solvesExample3Riccati_coupledWitness {T : ℝ} (hT : 0 < T) :
    SolvesExample3Riccati T example3CoupledWitnessCoeffs
      example3CoupledWitnessP (example3CoupledWitnessQ T) := by
  rw [solvesExample3Riccati_iff]
  refine ⟨hT, by dsimp [example3CoupledWitnessCoeffs]; norm_num,
    fun _ _ ↦ differentiableAt_const (-1),
    fun t _ ↦ (hasDerivAt_example3CoupledWitnessQ T t).differentiableAt,
    rfl, by dsimp [example3CoupledWitnessQ]; simp, ?_, ?_, ?_⟩
  · intro _ _; dsimp [example3CoupledWitnessCoeffs, example3CoupledWitnessP]; norm_num
  · intro t _; rw [example3RiccatiGainX_apply, example3RiccatiDenom_apply,
      show example3CoupledWitnessP = fun _ ↦ (-1 : ℝ) from rfl, deriv_const]
    dsimp [example3CoupledWitnessCoeffs]; norm_num
  · intro t _; rw [(hasDerivAt_example3CoupledWitnessQ T t).deriv, example3RiccatiGainConst_apply,
      example3RiccatiDenom_apply]
    dsimp [example3CoupledWitnessCoeffs, example3CoupledWitnessP, example3CoupledWitnessQ]; ring
/-- **Intended-domain coupled non-vacuity witness for Example 3**: there exists a strictly convex LQ
coefficient bundle `p` with $D \ne 0$, $B \ne 0$, $R_u > 0$, and $G > 0$ such that both
`example3Drift p` and `example3Diff p` depend strictly on every argument $(x, y, z)$, and for every
$0 < T$ there exist $C^\infty$ functions $(P, q)$ solving both `SolvesExample3Riccati T p P q` and
`SolvesCoupledFeynmanKacPDE`. -/
theorem exists_solvesExample3Riccati_coupled_witness :
    ∃ p : LQControlCoefficients, p.D ≠ 0 ∧ p.B ≠ 0 ∧ 0 < p.R_u ∧ 0 < p.G ∧
      (∀ t x₁ x₂ y z, x₁ ≠ x₂ → example3Drift p t x₁ y z ≠ example3Drift p t x₂ y z) ∧
      (∀ t x y₁ y₂ z, y₁ ≠ y₂ → example3Drift p t x y₁ z ≠ example3Drift p t x y₂ z) ∧
      (∀ t x y z₁ z₂, z₁ ≠ z₂ → example3Drift p t x y z₁ ≠ example3Drift p t x y z₂) ∧
      (∀ t x₁ x₂ y z, x₁ ≠ x₂ → example3Diff p t x₁ y z ≠ example3Diff p t x₂ y z) ∧
      (∀ t x y₁ y₂ z, y₁ ≠ y₂ → example3Diff p t x y₁ z ≠ example3Diff p t x y₂ z) ∧
      (∀ t x y z₁ z₂, z₁ ≠ z₂ → example3Diff p t x y z₁ ≠ example3Diff p t x y z₂) ∧
      ∀ ⦃T : ℝ⦄, 0 < T → ∃ P q : ℝ → ℝ, ContDiff ℝ ⊤ P ∧ ContDiff ℝ ⊤ q ∧
        SolvesExample3Riccati T p P q ∧
        SolvesCoupledFeynmanKacPDE T (example3Drift p) (example3Diff p) (example3Driver p)
          (example3Terminal p) (example3RiccatiValue P q) (example3RiccatiControl p P q) := by
  refine ⟨example3CoupledWitnessCoeffs, by dsimp [example3CoupledWitnessCoeffs]; norm_num,
    by dsimp [example3CoupledWitnessCoeffs]; norm_num,
    by dsimp [example3CoupledWitnessCoeffs]; norm_num,
    by dsimp [example3CoupledWitnessCoeffs]; norm_num,
    fun _ _ _ _ _ hx h ↦ hx (by dsimp [example3Drift, example3CoupledWitnessCoeffs] at h; linarith),
    fun _ _ _ _ _ hy h ↦ hy (by dsimp [example3Drift, example3CoupledWitnessCoeffs] at h; linarith),
    fun _ _ _ _ _ hz h ↦ hz (by dsimp [example3Drift, example3CoupledWitnessCoeffs] at h; linarith),
    fun _ _ _ _ _ hx h ↦ hx (by dsimp [example3Diff, example3CoupledWitnessCoeffs] at h; linarith),
    fun _ _ _ _ _ hy h ↦ hy (by dsimp [example3Diff, example3CoupledWitnessCoeffs] at h; linarith),
    fun _ _ _ _ _ hz h ↦ hz (by dsimp [example3Diff, example3CoupledWitnessCoeffs] at h; linarith),
    fun T hT ↦ ⟨example3CoupledWitnessP, example3CoupledWitnessQ T, contDiff_const,
      contDiff_const.mul ((Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id))).sub contDiff_const),
      solvesExample3Riccati_coupledWitness hT,
      solvesCoupledFeynmanKacPDE_example3_of_riccati (solvesExample3Riccati_coupledWitness hT)⟩⟩

end Example3LQControl

end Papers.arxiv_2501_10988

end
