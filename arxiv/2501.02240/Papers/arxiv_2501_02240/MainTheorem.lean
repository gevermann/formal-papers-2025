module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhe Xue, Weiran Sun, Zhennan Zhou, Min
   Tang, "Crossover from ballistic transport to normal diffusion: a kinetic view",
   arXiv:2501.02240 (v1), https://arxiv.org/abs/2501.02240. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02240.ErrataCounterexamples
public import Papers.arxiv_2501_02240.KineticBridge
public import Papers.arxiv_2501_02240.NonvacuityWitness

/-!
# Main Crossover Theorem (`\gamma > 1/2` Ballistic Transport vs `\gamma \le 0` Normal Diffusion)

Synthesizes the full formalization of Theorem 3.1 (`\label{maintheorem}`,
`\label{thmselfsimilar}`, `\label{thmdiffusion}`) and Remark 3.1 of `arXiv:2501.02240v1`:

- `Papers.«arxiv-2501.02240».main_theorem_ballistic` (Theorem 3.1(a), `\gamma > 1/2`, `\mu = 0`):
  connects `KineticSolution` via `dualTransformRho_eq_tildeHatRhoEps` and
  `tendsto_tildeHatRhoEps_ballistic` to the limiting self-similar ballistic density `rhoBallistic`,
  proving weak space-time physical convergence for nonnegative solutions against compactly supported
  continuous tests, Lerch–Fourier uniqueness (`eq_rhoBallistic_of_laplace_fourier_eq`), initial
  condition `\rho(0, x) = \rho_{\mathrm{in}}(x)` and `t \to 0` convergence, the corrected quadratic
  MSD law `\int \|x\|^2 \rho(t, x)\,dx = M_2(\rho_{\mathrm{in}}) + \frac{1}{2} t^2 \int`
  `\rho_{\mathrm{in}}`, and the explicit 1D propagator `\eqref{onedimensionrho}` alongside the
  Sokhotski–Weierstrass boundary limits `\eqref{ImH}`.
- `Papers.«arxiv-2501.02240».main_theorem_diffusion` (Theorem 3.1(b), `\gamma \le 0`, `\mu = 1`):
  connects `KineticSolution` via `dualTransformRho_eq_tildeHatRhoEps` and
  `tendsto_tildeHatRhoEps_diffusion` to the limiting macroscopic density `rhoDiffusion`,
  proving weak space-time physical convergence for nonnegative solutions, solving
  `\partial_t \rho = C(\gamma, d) \Delta_x \rho` with `\rho(0, x) = \rho_{\mathrm{in}}(x)`, and
  establishing Lerch–Fourier uniqueness.
- `Papers.«arxiv-2501.02240».remark_simulation_regimes` (Remark 3.1): verifies the empirical
  scaling identities (`empiricalScalingRelations`) together with the asymptotic dichotomy
  `\gamma \le 0, \mu = 1` (`tendsto_tildeHatRhoEps_diffusion`) vs `\gamma > 1/2, \mu = 0`
  (`tendsto_tildeHatRhoEps_ballistic`).
- `Papers.«arxiv-2501.02240».nonvacuity_gaussian_witness`: concrete `d`-dimensional joint
  non-vacuity witness on `gaussianDensity d` (`\int = 1`, `M_2 > 0`, `rhoIn ≠ 0`) together with
  the non-degenerate positive profile `diracHeatProfile d` verifying all regularity,
  differentiability, decay, Dirac initial-datum, and `KineticTransformRegularity` fields.

## Main declarations

- `Papers.«arxiv-2501.02240».main_theorem_ballistic`: Theorem 3.1(a) (`\gamma > 1/2`, `\mu = 0`).
- `Papers.«arxiv-2501.02240».main_theorem_diffusion`: Theorem 3.1(b) (`\gamma \le 0`, `\mu = 1`).
- `Papers.«arxiv-2501.02240».remark_simulation_regimes`: Remark 3.1 parameter-regime bridge.
- `Papers.«arxiv-2501.02240».nonvacuity_gaussian_witness`: non-vacuous joint specialization on
  `gaussianDensity d` and `diracHeatProfile d`.

## Source correspondence

In `main.tex`:
- Theorem 3.1 (`\label{maintheorem}`), Part (a) (`\label{thmselfsimilar}`, `\eqref{MSDgamma1/2}`,
  `\eqref{onedimensionrho}`, `\eqref{ImH}`): `main_theorem_ballistic`
- Theorem 3.1 (`\label{maintheorem}`), Part (b) (`\label{thmdiffusion}`, `\S4.3`):
  `main_theorem_diffusion`
- Remark 3.1 (lines 713--715): `remark_simulation_regimes`

## Formalization notes

See `Papers/arxiv-2501.02240/ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory ProbabilityTheory Complex Real Filter Topology Set Laplacian
open scoped FourierTransform RealInnerProductSpace InnerProductSpace

noncomputable section

/-- **Theorem 3.1(a)** (`\label{maintheorem}`, `\label{thmselfsimilar}`, slow adaptation
`\gamma > 1/2`, ballistic scaling `\mu = 0`): for any kinetic PDE solutions `f_\epsilon` solving
`\eqref{pdemodel}` and satisfying `KineticTransformRegularity`, the macroscopic Laplace–Fourier
transforms `dualTransformRho (f_\epsilon) s \xi` converge as `\epsilon \to 0^+` to
`2 \hat{\rho}_{\mathrm{in}}(\xi) s^{-1} H(s^{-1} \xi)`, which coincides with the Laplace–Fourier
transform of the macroscopic ballistic self-similar profile `rhoBallistic rhoIn t x`; for
nonnegative PDFs `f_\epsilon \ge 0`, the physical macroscopic densities `macroDensity (f_\epsilon)`
converge weakly in space-time against every compactly supported continuous test `\varphi`;
conversely, any continuous `L^1` family `rho` with this Laplace–Fourier transform agrees with
`rhoBallistic`; moreover `rhoBallistic` satisfies `\rho(0, x) = \rho_{\mathrm{in}}(x)`, initial
continuity as `t \to 0`, the ballistic MSD law `\int \|x\|^2 \rho(t, x)\,dx =`
`\int \|z\|^2 \rho_{\mathrm{in}}(z)\,dz + \frac{1}{2} t^2 \int \rho_{\mathrm{in}}(z)\,dz`, and
(when `d = 1`) the explicit arcsine propagator `\eqref{onedimensionrho}` and Sokhotski–Weierstrass
boundary limit `\eqref{ImH}`. -/
theorem main_theorem_ballistic {d : ℕ} [NeZero d] {gamma : ℝ} (hgamma : 1 / 2 < gamma)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrhoIn_int : Integrable rhoIn volume)
    (hrhoIn_cont : Continuous rhoIn) {M : ℝ} (hM : ∀ x, |rhoIn x| ≤ M)
    (hm2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 * |rhoIn z|) volume)
    (f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ)
    (hf : ∀ {eps : ℝ}, 0 < eps → KineticSolution eps gamma 0 rhoIn (f eps))
    (hreg : ∀ {eps s : ℝ}, 0 < eps → 0 < s → ∀ xi, KineticTransformRegularity s xi (f eps)) :
    (∀ {s : ℝ}, 0 < s → ∀ xi : EuclideanSpace ℝ (Fin d),
      (∀ {eps : ℝ}, 0 < eps →
        dualTransformRho (f eps) s xi = tildeHatRhoEps eps gamma 0 s (physFourier rhoIn) xi) ∧
      Tendsto (fun eps ↦ dualTransformRho (f eps) s xi) (𝓝[>] 0)
        (𝓝 (timeLaplace (fun t ↦ physFourier (rhoBallistic rhoIn t) xi) s))) ∧
    ((∀ {eps t : ℝ}, 0 < eps → 0 < t → ∀ x v m, 0 ≤ f eps t x v m) →
      ∀ (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
        Continuous (Function.uncurry φ) →
        HasCompactSupport (Function.uncurry φ) →
        (∀ {eps : ℝ}, 0 < eps →
          IntegrableOn (fun t : ℝ ↦
            ∫ x : EuclideanSpace ℝ (Fin d), macroDensity (f eps) t x * φ t x) (Ioi 0)) ∧
        IntegrableOn (fun t : ℝ ↦
          ∫ x : EuclideanSpace ℝ (Fin d), rhoBallistic rhoIn t x * φ t x) (Ioi 0) ∧
        Tendsto (fun eps : ℝ ↦ ∫ t in Ioi (0 : ℝ),
            ∫ x : EuclideanSpace ℝ (Fin d), macroDensity (f eps) t x * φ t x) (𝓝[>] 0)
          (𝓝 (∫ t in Ioi (0 : ℝ),
            ∫ x : EuclideanSpace ℝ (Fin d), rhoBallistic rhoIn t x * φ t x))) ∧
    (∀ t x, rhoBallistic rhoIn 0 x = rhoIn x ∧
      Tendsto (fun τ ↦ rhoBallistic rhoIn τ x) (𝓝 0) (𝓝 (rhoIn x)) ∧
      Continuous (rhoBallistic rhoIn t) ∧ Integrable (rhoBallistic rhoIn t) volume) ∧
    (∀ {rho : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ {t : ℝ}, 0 < t → Continuous (rho t)) →
      (∀ {t : ℝ}, 0 < t → Integrable (rho t) volume) →
      ∀ {s₀ : ℝ}, 0 < s₀ →
      (∀ xi, ContinuousOn (fun t ↦ physFourier (rho t) xi) (Ioi 0)) →
      (∀ xi, IntegrableOn (fun t : ℝ ↦
        Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * physFourier (rho t) xi) (Ioi 0)) →
      (∀ (xi : EuclideanSpace ℝ (Fin d)) {s : ℝ}, s₀ ≤ s →
        timeLaplace (fun t ↦ physFourier (rho t) xi) s =
          2 * physFourier rhoIn xi * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi)) →
      ∀ {t : ℝ}, 0 < t → ∀ x, rho t x = rhoBallistic rhoIn t x) ∧
    (∀ t : ℝ,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ 2 * rhoBallistic rhoIn t x) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 * rhoBallistic rhoIn t x =
        (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 * rhoIn z) +
          (1 / 2 : ℝ) * t ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d), rhoIn z) ∧
    (∀ {rhoIn1 : EuclideanSpace ℝ (Fin 1) → ℝ}, Continuous rhoIn1 →
      ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin 1),
        rhoBallistic rhoIn1 t x =
          ∫ y in (-t)..t, rhoIn1 (x - EuclideanSpace.single 0 y) /
            (Real.pi * t * Real.sqrt (1 - (y / t) ^ 2))) ∧
    (∀ {y : ℝ}, y ≠ 0 → |y| < 1 →
      Tendsto (fun δ : ℝ ↦ -((Real.pi * y)⁻¹ * (ballisticH1D (-((y + Complex.I * δ)⁻¹))).im))
        (𝓝[>] 0) (𝓝 (2 * Real.pi * Real.sqrt (1 - y ^ 2))⁻¹)) ∧
    (∀ {y : ℝ}, 1 < |y| →
      Tendsto (fun δ : ℝ ↦ -((Real.pi * y)⁻¹ * (ballisticH1D (-((y + Complex.I * δ)⁻¹))).im))
        (𝓝[>] 0) (𝓝 0)) := by
  have hconv : ∀ {s : ℝ}, 0 < s → ∀ xi : EuclideanSpace ℝ (Fin d),
      (∀ {eps : ℝ}, 0 < eps →
        dualTransformRho (f eps) s xi = tildeHatRhoEps eps gamma 0 s (physFourier rhoIn) xi) ∧
      Tendsto (fun eps ↦ dualTransformRho (f eps) s xi) (𝓝[>] 0)
        (𝓝 (timeLaplace (fun t ↦ physFourier (rhoBallistic rhoIn t) xi) s)) := by
    intro s hs xi
    have hbridge : ∀ {eps : ℝ}, 0 < eps →
        dualTransformRho (f eps) s xi = tildeHatRhoEps eps gamma 0 s (physFourier rhoIn) xi :=
      fun {eps} heps ↦ dualTransformRho_eq_tildeHatRhoEps heps hs (hf heps) xi (hreg heps hs xi)
    have hlim := tendsto_tildeHatRhoEps_ballistic hgamma hs (physFourier rhoIn) xi
    rw [← laplace_fourier_rhoBallistic hrhoIn_int hs xi] at hlim
    exact ⟨hbridge, hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps); exact (hbridge heps).symm)⟩
  refine ⟨hconv, fun hf_nonneg φ hφ_cont hφ_supp ↦ ?_, fun t x ↦ ?_, ?_, fun t ↦ ?_, ?_, ?_, ?_⟩
  · refine tendsto_spaceTime_integral_of_dualTransformRho_tendsto (s₀ := (1 : ℝ)) zero_lt_one
      (fun {eps _} heps ht ↦ macroDensity_integrable_of_reg (hreg heps zero_lt_one 0) ht)
      (fun {eps} heps xi ↦ macroDensity_fourier_aestronglyMeasurable (hreg heps zero_lt_one xi))
      ⟨∫ x : EuclideanSpace ℝ (Fin d), rhoIn x, fun {eps} heps ↦ by
        have hl1 := macroDensity_laplace_l1_eq heps zero_lt_one (hf heps) (hf_nonneg heps)
          (hreg heps zero_lt_one 0)
        refine ⟨by simpa using hl1.2.2.1, ?_⟩
        simpa [inv_one, mul_one] using hl1.2.2.2.le⟩
      (fun {t} _ ↦ integrable_rhoBallistic hrhoIn_int t)
      (fun xi ↦ (continuous_fourier_rhoBallistic hrhoIn_int xi).aestronglyMeasurable)
      ⟨∫ x : EuclideanSpace ℝ (Fin d), |rhoIn x|,
        fun {t} _ ↦ integral_abs_rhoBallistic_le hrhoIn_int t⟩
      (fun {s} hs xi ↦ (hconv (zero_lt_one.trans_le hs) xi).2)
      φ hφ_cont hφ_supp
  · exact ⟨rhoBallistic_zero rhoIn x, tendsto_rhoBallistic_zero hrhoIn_cont hM x,
      continuous_rhoBallistic hrhoIn_cont hM t, integrable_rhoBallistic hrhoIn_int t⟩
  · exact fun {rho} hrc hri {s₀} hs₀ hlc hli hleq ↦
      eq_rhoBallistic_of_laplace_fourier_eq hrhoIn_int hrhoIn_cont hM hrc hri hs₀ hlc hli hleq
  · exact integral_norm_sq_mul_rhoBallistic hrhoIn_int hm2 t
  · exact fun {rhoIn1} hc {t} ht x ↦ rhoBallistic_one_eq_scaled_intervalIntegral hc ht x
  · exact fun {y} hy0 hy1 ↦ tendsto_neg_inv_pi_mul_im_ballisticH1D_of_abs_lt_one hy0 hy1
  · exact fun {y} hy ↦ tendsto_neg_inv_pi_mul_im_ballisticH1D_of_abs_gt_one hy

/-- **Theorem 3.1(b)** (`\label{maintheorem}`, `\label{thmdiffusion}`, fast adaptation
`\gamma \le 0`, diffusive scaling `\mu = 1`): for any kinetic PDE solutions `f_\epsilon` solving
`\eqref{pdemodel}` and satisfying `KineticTransformRegularity`,
`dualTransformRho (f_\epsilon) s \xi` converges as `\epsilon \to 0^+` to
`\hat{\rho}_{\mathrm{in}}(\xi) / (s + C(\gamma, d) \|\xi\|^2)`, which matches the Laplace–Fourier
transform of the Cauchy heat potential `rhoDiffusion gamma rhoIn`; for nonnegative PDFs
`f_\epsilon \ge 0`, `macroDensity (f_\epsilon)` converges weakly in space-time against every
compactly supported continuous test `\varphi`; moreover `rhoDiffusion` satisfies the initial
condition `\rho(0, x) = \rho_{\mathrm{in}}(x)`, solves the macroscopic heat equation
`\partial_t \rho = C(\gamma, d) \Delta_x \rho` for all `t > 0`, and is uniquely determined among
continuous `L^1` families with matching Laplace–Fourier transform. -/
theorem main_theorem_diffusion {d : ℕ} [NeZero d] {gamma : ℝ} (hgamma : gamma ≤ 0)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrhoIn_int : Integrable rhoIn volume)
    {M : ℝ} (hM : ∀ᵐ y, ‖rhoIn y‖ ≤ M)
    (f : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ)
    (hf : ∀ {eps : ℝ}, 0 < eps → KineticSolution eps gamma 1 rhoIn (f eps))
    (hreg : ∀ {eps s : ℝ}, 0 < eps → 0 < s → ∀ xi, KineticTransformRegularity s xi (f eps)) :
    (∀ {s : ℝ}, 0 < s → ∀ xi : EuclideanSpace ℝ (Fin d),
      (∀ {eps : ℝ}, 0 < eps →
        dualTransformRho (f eps) s xi = tildeHatRhoEps eps gamma 1 s (physFourier rhoIn) xi) ∧
      Tendsto (fun eps ↦ dualTransformRho (f eps) s xi) (𝓝[>] 0)
        (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) *
          𝓕 (fun x ↦ (rhoDiffusion gamma rhoIn t x : ℂ)) ((2 * Real.pi)⁻¹ • xi)))) ∧
    ((∀ {eps t : ℝ}, 0 < eps → 0 < t → ∀ x v m, 0 ≤ f eps t x v m) →
      ∀ (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
        Continuous (Function.uncurry φ) →
        HasCompactSupport (Function.uncurry φ) →
        (∀ {eps : ℝ}, 0 < eps →
          IntegrableOn (fun t : ℝ ↦
            ∫ x : EuclideanSpace ℝ (Fin d), macroDensity (f eps) t x * φ t x) (Ioi 0)) ∧
        IntegrableOn (fun t : ℝ ↦
          ∫ x : EuclideanSpace ℝ (Fin d), rhoDiffusion gamma rhoIn t x * φ t x) (Ioi 0) ∧
        Tendsto (fun eps : ℝ ↦ ∫ t in Ioi (0 : ℝ),
            ∫ x : EuclideanSpace ℝ (Fin d), macroDensity (f eps) t x * φ t x) (𝓝[>] 0)
          (𝓝 (∫ t in Ioi (0 : ℝ),
            ∫ x : EuclideanSpace ℝ (Fin d), rhoDiffusion gamma rhoIn t x * φ t x))) ∧
    (0 < diffusionCoeff gamma d) ∧
    (∀ x, rhoDiffusion gamma rhoIn 0 x = rhoIn x) ∧
    (∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun τ ↦ rhoDiffusion gamma rhoIn τ x)
        (diffusionCoeff gamma d * Δ (rhoDiffusion gamma rhoIn t) x) t) ∧
    (∀ {rho : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ {t : ℝ}, 0 < t → Continuous (rho t)) →
      (∀ {t : ℝ}, 0 < t → Integrable (rho t) volume) →
      ∀ {s₀ : ℝ}, 0 < s₀ →
      (∀ xi : EuclideanSpace ℝ (Fin d),
        ContinuousOn (fun t ↦ 𝓕 (fun x ↦ (rho t x : ℂ)) ((2 * Real.pi)⁻¹ • xi)) (Ioi 0)) →
      (∀ xi : EuclideanSpace ℝ (Fin d),
        IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) *
          𝓕 (fun x ↦ (rho t x : ℂ)) ((2 * Real.pi)⁻¹ • xi)) (Ioi 0)) →
      (∀ (xi : EuclideanSpace ℝ (Fin d)) {s : ℝ}, s₀ ≤ s →
        ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) *
          𝓕 (fun x ↦ (rho t x : ℂ)) ((2 * Real.pi)⁻¹ • xi) =
        𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) /
          ((s : ℂ) + ((diffusionCoeff gamma d * ‖xi‖ ^ 2 : ℝ) : ℂ))) →
      ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin d),
        rho t x = rhoDiffusion gamma rhoIn t x) := by
  have hconv : ∀ {s : ℝ}, 0 < s → ∀ xi : EuclideanSpace ℝ (Fin d),
      (∀ {eps : ℝ}, 0 < eps →
        dualTransformRho (f eps) s xi = tildeHatRhoEps eps gamma 1 s (physFourier rhoIn) xi) ∧
      Tendsto (fun eps ↦ dualTransformRho (f eps) s xi) (𝓝[>] 0)
        (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) *
          𝓕 (fun x ↦ (rhoDiffusion gamma rhoIn t x : ℂ)) ((2 * Real.pi)⁻¹ • xi))) := by
    intro s hs xi
    have hbridge : ∀ {eps : ℝ}, 0 < eps →
        dualTransformRho (f eps) s xi = tildeHatRhoEps eps gamma 1 s (physFourier rhoIn) xi :=
      fun {eps} heps ↦ dualTransformRho_eq_tildeHatRhoEps heps hs (hf heps) xi (hreg heps hs xi)
    have hlim := tendsto_tildeHatRhoEps_diffusion (d := d) hgamma hs (physFourier rhoIn) xi
    have hfour : physFourier rhoIn xi =
        𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) := by
      simpa using physFourier_eq_fourier rhoIn xi
    rw [hfour, ← laplace_fourier_rhoDiffusion gamma hrhoIn_int hs xi] at hlim
    exact ⟨hbridge, hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps); exact (hbridge heps).symm)⟩
  refine ⟨hconv, fun hf_nonneg φ hφ_cont hφ_supp ↦ ?_, diffusionCoeff_pos gamma d,
    fun x ↦ rhoDiffusion_zero gamma rhoIn x,
    fun {t} ht x ↦ rhoDiffusion_hasDerivAt_heat gamma hrhoIn_int.aestronglyMeasurable hM ht x, ?_⟩
  · refine tendsto_spaceTime_integral_of_dualTransformRho_tendsto (s₀ := (1 : ℝ)) zero_lt_one
      (fun {eps _} heps ht ↦ macroDensity_integrable_of_reg (hreg heps zero_lt_one 0) ht)
      (fun {eps} heps xi ↦ macroDensity_fourier_aestronglyMeasurable (hreg heps zero_lt_one xi))
      ⟨∫ x : EuclideanSpace ℝ (Fin d), rhoIn x, fun {eps} heps ↦ by
        have hl1 := macroDensity_laplace_l1_eq heps zero_lt_one (hf heps) (hf_nonneg heps)
          (hreg heps zero_lt_one 0)
        refine ⟨by simpa using hl1.2.2.1, ?_⟩
        simpa [inv_one, mul_one] using hl1.2.2.2.le⟩
      (fun {t} ht ↦ integrable_rhoDiffusion gamma hrhoIn_int ht)
      (fun xi ↦ by
        have hcont : ContinuousOn (fun t : ℝ ↦ physFourier (rhoDiffusion gamma rhoIn t) xi)
            (Ioi 0) := by
          have h := (continuousOn_fourier_rhoDiffusion gamma hrhoIn_int xi).mono Ioi_subset_Ici_self
          refine h.congr fun t _ ↦ ?_
          exact physFourier_eq_fourier (rhoDiffusion gamma rhoIn t) xi
        exact hcont.aestronglyMeasurable measurableSet_Ioi)
      ⟨∫ x : EuclideanSpace ℝ (Fin d), |rhoIn x|,
        fun {t} ht ↦ integral_abs_rhoDiffusion_le gamma hrhoIn_int ht⟩
      (fun {s} hs xi ↦ by
        have ht := (hconv (zero_lt_one.trans_le hs) xi).2
        have heq : timeLaplace (fun t ↦ physFourier (rhoDiffusion gamma rhoIn t) xi) s =
            ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) *
              𝓕 (fun x ↦ (rhoDiffusion gamma rhoIn t x : ℂ)) ((2 * Real.pi)⁻¹ • xi) := by
          rw [timeLaplace_def]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [physFourier_eq_fourier, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
            neg_mul]
        rw [heq]
        exact ht)
      φ hφ_cont hφ_supp
  · exact fun {rho} hrc hri {s₀} hs₀ hlc hli hleq ↦
      eq_rhoDiffusion_of_laplace_fourier_eq gamma hrhoIn_int hrc hri hs₀ hlc hli hleq

/-- **Remark 3.1** (lines 713--715): empirical simulation scaling relations tying the
parameters `(V_0, T_\Lambda, L_1, L_2, T_{t1}, T_{t2}, T_m, \mu)` via
`(T_{t2} / T_{t1}) = (L_2 / L_1)^{1+\mu}` and `\epsilon_1^{\gamma_1} = T_\Lambda / T_m`,
paired with the two asymptotic regimes of Theorem 3.1 (`\gamma_1 \le 0, \mu = 1` vs
`\gamma_1 > 1/2, \mu = 0`). -/
theorem remark_simulation_regimes {V₀ TΛ L₁ L₂ Tt₁ Tt₂ Tₘ mu : ℝ}
    (hV₀ : 0 < V₀) (hTΛ : 0 < TΛ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hTt₁ : 0 < Tt₁)
    (hTt₂ : 0 < Tt₂) (hTₘ : 0 < Tₘ) (hmu : 0 < 1 + mu)
    (heps₁_def : V₀ * TΛ / L₁ = (TΛ / Tt₁) ^ (1 / (1 + mu)))
    (heps₂_def : V₀ * TΛ / L₂ = (TΛ / Tt₂) ^ (1 / (1 + mu))) (heps₁_lt : V₀ * TΛ / L₁ < 1) :
    let eps₁ := V₀ * TΛ / L₁
    let gamma₁ := Real.log (TΛ / Tₘ) / Real.log eps₁
    (Tt₂ / Tt₁ = (L₂ / L₁) ^ (1 + mu) ∧ eps₁ ^ gamma₁ = TΛ / Tₘ) ∧
    (∀ {d : ℕ} [NeZero d], gamma₁ ≤ 0 → ∀ {s : ℝ}, 0 < s →
      ∀ hatRhoIn (xi : EuclideanSpace ℝ (Fin d)),
        Tendsto (fun eps ↦ tildeHatRhoEps eps gamma₁ 1 s hatRhoIn xi) (𝓝[>] 0)
          (𝓝 (hatRhoIn xi / ((s : ℂ) + ((diffusionCoeff gamma₁ d * ‖xi‖ ^ 2 : ℝ) : ℂ))))) ∧
    (∀ {d : ℕ} [NeZero d], 1 / 2 < gamma₁ → ∀ {s : ℝ}, 0 < s →
      ∀ hatRhoIn (xi : EuclideanSpace ℝ (Fin d)),
        Tendsto (fun eps ↦ tildeHatRhoEps eps gamma₁ 0 s hatRhoIn xi) (𝓝[>] 0)
          (𝓝 (2 * hatRhoIn xi * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi)))) := by
  intro eps₁ gamma₁
  exact ⟨empiricalScalingRelations hV₀ hTΛ hL₁ hL₂ hTt₁ hTt₂ hTₘ hmu heps₁_def heps₂_def heps₁_lt,
    fun {d} _ hle {s} hs hatRhoIn xi ↦ tendsto_tildeHatRhoEps_diffusion hle hs hatRhoIn xi,
    fun {d} _ hgt {s} hs hatRhoIn xi ↦ tendsto_tildeHatRhoEps_ballistic hgt hs hatRhoIn xi⟩

/-- Non-vacuity witness on a genuine non-degenerate initial datum (`gaussianDensity d` on
`\mathbb{R}^d` for arbitrary `d \ge 1`) and the positive separable profile `diracHeatProfile d`:
verifies joint satisfiability of `L^1` and second-moment integrability, bounded continuity,
non-vanishing, heat-PDE solvability (`rhoDiffusion`), exact ballistic MSD (`rhoBallistic`),
all regularity/differentiability/continuity/decay/weak-Dirac initial-datum fields of
`KineticSolution`, and `KineticTransformRegularity` across all `s > 0` and `\xi \in \mathbb{R}^d`.
-/
theorem nonvacuity_gaussian_witness (d : ℕ) [NeZero d] (gamma : ℝ) :
    let rhoIn := gaussianDensity d
    let f₀ := diracHeatProfile d
    Integrable rhoIn volume ∧
    Continuous rhoIn ∧
    (∀ x, 0 < rhoIn x) ∧
    rhoIn ≠ 0 ∧
    (∫ x : EuclideanSpace ℝ (Fin d), rhoIn x = 1) ∧
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 * |rhoIn z|) volume ∧
    (∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun τ ↦ rhoDiffusion gamma rhoIn τ x)
        (diffusionCoeff gamma d * Δ (rhoDiffusion gamma rhoIn t) x) t) ∧
    (∀ t : ℝ,
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 * rhoBallistic rhoIn t x =
        (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 * rhoIn z) + (1 / 2 : ℝ) * t ^ 2) ∧
    (∀ {t : ℝ}, 0 < t → ∀ x v m, 0 < f₀ t x v m) ∧
    (∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun z : VelocitySpace d × ℝ ↦ tumblingRate z.2 * f₀ t x z.1 z.2)
        ((velocityMeasure d).prod volume)) ∧
    (∀ {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ),
      DifferentiableAt ℝ (fun x' ↦ f₀ t x' v m) x) ∧
    (∀ {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ),
      DifferentiableAt ℝ (fun t' ↦ f₀ t' x v m) t) ∧
    (∀ {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ),
      DifferentiableAt ℝ (fun m' ↦ f₀ t x v m') m ∧
      DifferentiableAt ℝ (fun m' ↦ deriv (fun m'' ↦ f₀ t x v m'') m') m) ∧
    (∀ {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d),
      Tendsto (fun m ↦ f₀ t x v m) (𝓝[>] 0) (𝓝 (f₀ t x v 0)) ∧
      Tendsto (fun m ↦ f₀ t x v m) (𝓝[<] 0) (𝓝 (f₀ t x v 0))) ∧
    (∀ {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d),
      Tendsto (fun m ↦ f₀ t x v m) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ f₀ t x v m) atBot (𝓝 0)) ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (phi : ℝ → ℝ),
      Continuous phi → (∃ C, ∀ m, |phi m| ≤ C) →
      Tendsto (fun t ↦ ∫ m, phi m * f₀ t x v m) (𝓝[>] 0) (𝓝 (phi 0 * rhoIn x))) ∧
    (∀ {s : ℝ}, 0 < s → ∀ xi : EuclideanSpace ℝ (Fin d),
      KineticTransformRegularity s xi f₀) := by
  intro rhoIn f₀
  have hri : Integrable rhoIn volume := integrable_gaussianDensity d
  have hcont : Continuous rhoIn := continuous_gaussianDensity d
  have hm2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 * |rhoIn z|) volume :=
    integrable_norm_sq_mul_gaussianDensity d
  have hint1 : ∫ x : EuclideanSpace ℝ (Fin d), rhoIn x = 1 := integral_gaussianDensity d
  refine ⟨hri, hcont, fun x ↦ gaussianDensity_pos d x, gaussianDensity_ne_zero d, hint1, hm2,
    fun t ht x ↦ ?_, fun t ↦ ?_, fun ht x v m ↦ diracHeatProfile_pos ht x v m,
    fun ht x ↦ diracHeatProfile_integrable_tumbling ht x,
    fun ht x v m ↦ diracHeatProfile_hasGrad_x ht x v m,
    fun ht x v m ↦ diracHeatProfile_hasDeriv_t ht x v m,
    fun ht x v m ↦ diracHeatProfile_hasDeriv2_m ht x v m,
    fun ht x v ↦ diracHeatProfile_continuous_m_zero ht x v,
    fun ht x v ↦ diracHeatProfile_decay_m ht x v,
    fun x v phi hc hb ↦ diracHeatProfile_initial_data x v phi hc hb,
    fun hs xi ↦ diracHeatProfile_regularity hs xi⟩
  · exact rhoDiffusion_hasDerivAt_heat gamma hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ norm_gaussianDensity_le d y) ht x
  · have hm := (integral_norm_sq_mul_rhoBallistic hri hm2 t).2
    rwa [hint1, mul_one] at hm

end

end Papers.arxiv_2501_02240
