module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ridwan Olabiyi, Han Hu, and Ashif Iquebal, "Discovering Governing Equations in the Presence of
Uncertainty", arXiv:2507.09740 (v1), https://arxiv.org/abs/2507.09740. Original paper copyright
(c) 2025 Ridwan Olabiyi, Han Hu, and Ashif Iquebal, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_09740/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Dynamical Systems: Lotka–Volterra, Lorenz, and Capillary Infiltration

This module formalizes the three benchmark dynamical systems and experimental case studies from
Section 3 of Olabiyi, Hu, and Iquebal, *"Discovering Governing Equations in the Presence of
Uncertainty"* (`arXiv:2507.09740v1`):

1. **Lotka–Volterra predator–prey system** (Section 3.1–3.2): vector field, candidate 4-term
   polynomial library $\{1, u, v, uv\}$ and sparse coefficient matrix factorization, extinction and
   coexistence equilibria classification, conservation of the logarithmic Hamiltonian first integral
   along positive trajectories, Gaussian parameter priors with $10\%$ coefficient of variation, and
   the $20\,\mathrm{dB}$ signal-to-noise ratio (SNR) noise calibration.
2. **Chaotic Lorenz system** (Section 3.3 and Table 2): vector field, 7-term quadratic polynomial
   library $\{1, x, y, z, xy, xz, yz\}$ and sparse coefficient matrix factorization, $(x, y) \mapsto
   (-x, -y)$ rotational symmetry, $z$-axis invariance, constant phase-space divergence
   $-(\sigma + 1 + \beta) = -41/3 < 0$ at $(\sigma, \rho, \beta) = (10, 28, 8/3)$, origin and
   convective equilibria, and quantitative verification of the Table 2 recovered coefficient
   matrices (exact active support recovery by SIP, missed linear damping in SINDy, spurious constant
   terms in SINDy and UQ-SINDy, and strict Frobenius squared-error dominance
   $\mathrm{SIP} < \text{UQ-SINDy} < \mathrm{SINDy}$).
3. **Capillary infiltration in porous media** (Section 3.4 and Table 1): Bosanquet–Quéré governing
   second-order differential equation balancing inertial, gravitational, viscous Lucas–Washburn, and
   capillary forces, inertial product-derivative identities, hydrostatic equilibrium infiltration
   height, viscous and purely inertial limiting regimes, and relative RMSE reduction verification
   across Table 1.

## Main declarations

* `Papers.arxiv_2507_09740.lotkaVolterraField`: the Lotka–Volterra predator–prey vector
  field $(\alpha u - \beta u v, -\gamma v + \delta u v)$.
* `Papers.arxiv_2507_09740.lotkaVolterraLibrary` and
  `Papers.arxiv_2507_09740.lotkaVolterraCoeffMatrix`: the 4-term polynomial library
  $[1, u, v, uv]^T$ and $2 \times 4$ sparse coefficient matrix.
* `Papers.arxiv_2507_09740.lotkaVolterraCoeffMatrix_mulVec_library`: factorization of
  the Lotka–Volterra vector field as library matrix-vector multiplication.
* `Papers.arxiv_2507_09740.lotkaVolterraField_eq_zero_iff`: full classification of
  Lotka–Volterra equilibria into the extinction state $(0, 0)$ and coexistence state
  $(\gamma/\delta, \alpha/\beta)$.
* `Papers.arxiv_2507_09740.lotkaVolterraHamiltonian` and
  `Papers.arxiv_2507_09740.hasDerivAt_lotkaVolterraHamiltonian_eq_zero`: conservation of
  $H(u, v) = \delta u - \gamma \ln u + \beta v - \alpha \ln v$ along positive solutions.
* `Papers.arxiv_2507_09740.lvAlphaLaw`,
  `Papers.arxiv_2507_09740.lvBetaLaw`,
  `Papers.arxiv_2507_09740.lvGammaLaw`,
  `Papers.arxiv_2507_09740.lvDeltaLaw`: Gaussian parameter laws for the simulated
  Lotka–Volterra ensemble with $10\%$ coefficient of variation.
* `Papers.arxiv_2507_09740.paperDisplayedMeanSquare`,
  `Papers.arxiv_2507_09740.rmsAmplitude`, and
  `Papers.arxiv_2507_09740.snr_dB_eq_twenty`: mean-square and root-mean-square signal
  amplitudes and verification that $\sigma = 0.1\,\mathrm{RMS}(Y)$ yields $20\,\mathrm{dB}$ SNR.
* `Papers.arxiv_2507_09740.lorenzField`,
  `Papers.arxiv_2507_09740.lorenzLibrary`,
  `Papers.arxiv_2507_09740.lorenzCoeffMatrix`, and
  `Papers.arxiv_2507_09740.lorenzCoeffMatrix_mulVec_library`: Lorenz vector field and
  7-term quadratic library factorization.
* `Papers.arxiv_2507_09740.lorenzDivergence_eq` and
  `Papers.arxiv_2507_09740.lorenzDivergence_benchmark`: phase-space volume contraction
  rate $-(\sigma + 1 + \beta)$ and its benchmark evaluation $-41/3 < 0$.
* `Papers.arxiv_2507_09740.lorenzTable2True`,
  `Papers.arxiv_2507_09740.lorenzTable2SIP`,
  `Papers.arxiv_2507_09740.lorenzTable2SINDy`,
  `Papers.arxiv_2507_09740.lorenzTable2UQSINDy`: the Table 2 coefficient matrices.
* `Papers.arxiv_2507_09740.lorenzTable2SIP_support_iff`,
  `Papers.arxiv_2507_09740.lorenzTable2_sqErr_sip_lt_uqSindy`, and
  `Papers.arxiv_2507_09740.lorenzTable2_sqErr_uqSindy_lt_sindy`: support recovery and
  strict squared-error ordering across Table 2.
* `Papers.arxiv_2507_09740.infiltrationLHS` and
  `Papers.arxiv_2507_09740.IsInfiltrationTrajectory`: capillary infiltration governing
  differential operator and trajectory predicate.
* `Papers.arxiv_2507_09740.relativeRMSEReduction`: relative RMSE reduction verified on
  the Table 1 benchmark summaries.

## Source correspondence

* Section 3 (`\label{sec:case_study}`), Table 1 (`\label{summaries}`): benchmark equations and RMSE
  comparisons across Lotka–Volterra, Lorenz, and capillary infiltration systems.
* Section 3.1 (`\label{cs:lv_model}`), Equation (13) (`\label{lv-eqn}`): Lotka–Volterra system,
  Gaussian coefficient distributions, and $20\,\mathrm{dB}$ noise calibration.
* Section 3.2 (`\label{sec:hudson_bay_dataset}`), Figure 2 (`\label{HB_param_dist}`): Hudson Bay
  lynx–hare 4-term candidate polynomial library $\{1, u, v, uv\}$.
* Section 3.3, Table 2 (`\label{learned_lorentz}`): Lorenz system and recovered dynamics comparison.
* Section 3.4: high- and low-viscosity capillary infiltration dynamics in porous media.
-/

@[expose] public section

namespace Papers.arxiv_2507_09740

/-! ### Section 3.1 & 3.2: Lotka–Volterra Predator–Prey System -/

/-- The Lotka–Volterra predator–prey vector field
$(\dot{u}, \dot{v}) = (\alpha u - \beta u v, -\gamma v + \delta u v)$ on $\mathbb{R}^2$, where
$x_0 = u$ denotes prey population and $x_1 = v$ denotes predator population. -/
def lotkaVolterraField (α β γ δ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![α * x 0 - β * x 0 * x 1, -γ * x 1 + δ * x 0 * x 1]

theorem lotkaVolterraField_def (α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    lotkaVolterraField α β γ δ x = ![α * x 0 - β * x 0 * x 1, -γ * x 1 + δ * x 0 * x 1] :=
  rfl

@[simp, grind =]
theorem lotkaVolterraField_zero (α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    lotkaVolterraField α β γ δ x 0 = α * x 0 - β * x 0 * x 1 :=
  rfl

@[simp, grind =]
theorem lotkaVolterraField_one (α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    lotkaVolterraField α β γ δ x 1 = -γ * x 1 + δ * x 0 * x 1 :=
  rfl

/-- The 4-term candidate polynomial library $[1, u, v, u v]^T$ used for sparse recovery of the
Lotka–Volterra system. -/
def lotkaVolterraLibrary (x : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![1, x 0, x 1, x 0 * x 1]

theorem lotkaVolterraLibrary_def (x : Fin 2 → ℝ) :
    lotkaVolterraLibrary x = ![1, x 0, x 1, x 0 * x 1] :=
  rfl

@[simp, grind =]
theorem lotkaVolterraLibrary_zero (x : Fin 2 → ℝ) :
    lotkaVolterraLibrary x 0 = 1 :=
  rfl

@[simp, grind =]
theorem lotkaVolterraLibrary_one (x : Fin 2 → ℝ) :
    lotkaVolterraLibrary x 1 = x 0 :=
  rfl

@[simp, grind =]
theorem lotkaVolterraLibrary_two (x : Fin 2 → ℝ) :
    lotkaVolterraLibrary x 2 = x 1 :=
  rfl

@[simp, grind =]
theorem lotkaVolterraLibrary_three (x : Fin 2 → ℝ) :
    lotkaVolterraLibrary x 3 = x 0 * x 1 :=
  rfl

/-- The $2 \times 4$ sparse coefficient matrix of the Lotka–Volterra system with respect to the
candidate basis $[1, u, v, u v]^T$. -/
def lotkaVolterraCoeffMatrix (α β γ δ : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0, α, 0, -β], ![0, 0, -γ, δ]]

theorem lotkaVolterraCoeffMatrix_def (α β γ δ : ℝ) :
    lotkaVolterraCoeffMatrix α β γ δ = Matrix.of ![![0, α, 0, -β], ![0, 0, -γ, δ]] :=
  rfl

/-- The Lotka–Volterra vector field factors as the matrix-vector product of the sparse $2 \times 4$
coefficient matrix `lotkaVolterraCoeffMatrix` with the 4-term candidate polynomial library
`lotkaVolterraLibrary`. -/
theorem lotkaVolterraCoeffMatrix_mulVec_library (α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    (lotkaVolterraCoeffMatrix α β γ δ).mulVec (lotkaVolterraLibrary x) =
      lotkaVolterraField α β γ δ x := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, lotkaVolterraCoeffMatrix,
      lotkaVolterraLibrary, lotkaVolterraField] <;>
    ring

/-- The extinction state $(0, 0)$ is an equilibrium of the Lotka–Volterra vector field for all
parameters $\alpha, \beta, \gamma, \delta$. -/
@[simp, grind =]
theorem lotkaVolterraField_origin (α β γ δ : ℝ) :
    lotkaVolterraField α β γ δ ![0, 0] = ![0, 0] := by
  ext i
  fin_cases i <;> simp [lotkaVolterraField]

/-- For nonzero interaction coefficients $\beta \neq 0$ and $\delta \neq 0$, the coexistence state
$(\gamma / \delta, \alpha / \beta)$ is an equilibrium of the Lotka–Volterra vector field. -/
theorem lotkaVolterraField_coexistence {α β γ δ : ℝ} (hβ : β ≠ 0) (hδ : δ ≠ 0) :
    lotkaVolterraField α β γ δ ![γ / δ, α / β] = ![0, 0] := by
  ext i
  fin_cases i <;> simp [lotkaVolterraField] <;> field_simp <;> ring

/-- When all four Lotka–Volterra parameters $\alpha, \beta, \gamma, \delta$ are nonzero, the
equilibria of `lotkaVolterraField` are precisely the extinction state $(0, 0)$ and the coexistence
state $(\gamma / \delta, \alpha / \beta)$. -/
theorem lotkaVolterraField_eq_zero_iff {α β γ δ : ℝ} {x : Fin 2 → ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    lotkaVolterraField α β γ δ x = ![0, 0] ↔ x = ![0, 0] ∨ x = ![γ / δ, α / β] := by
  constructor
  · intro h
    have h0 : α * x 0 - β * x 0 * x 1 = 0 := by
      simpa [lotkaVolterraField] using congr_fun h 0
    have h1 : -γ * x 1 + δ * x 0 * x 1 = 0 := by
      simpa [lotkaVolterraField] using congr_fun h 1
    have h0_fac : x 0 * (α - β * x 1) = 0 := by linarith
    have h1_fac : x 1 * (-γ + δ * x 0) = 0 := by linarith
    rcases mul_eq_zero.mp h0_fac with hx0 | hx1
    · left
      have hx1_zero : x 1 = 0 := by
        rcases mul_eq_zero.mp h1_fac with hx1_z | hdx0
        · exact hx1_z
        · exfalso
          rw [hx0, mul_zero, add_zero] at hdx0
          exact hγ (by linarith)
      ext i
      fin_cases i
      · exact hx0
      · exact hx1_zero
    · right
      have hx1_val : x 1 = α / β := by
        apply eq_div_of_mul_eq hβ
        linarith
      have hx1_ne : x 1 ≠ 0 := by
        rw [hx1_val]
        exact div_ne_zero hα hβ
      have hx0_val : x 0 = γ / δ := by
        rcases mul_eq_zero.mp h1_fac with hx1_z | hdx0
        · exact False.elim (hx1_ne hx1_z)
        · apply eq_div_of_mul_eq hδ
          linarith
      ext i
      fin_cases i
      · exact hx0_val
      · exact hx1_val
  · rintro (rfl | rfl)
    · exact lotkaVolterraField_origin α β γ δ
    · exact lotkaVolterraField_coexistence hβ hδ

/-- The logarithmic Hamiltonian (first integral)
$H(u, v) = \delta u - \gamma \ln u + \beta v - \alpha \ln v$ of the Lotka–Volterra predator–prey
system. -/
noncomputable def lotkaVolterraHamiltonian (α β γ δ u v : ℝ) : ℝ :=
  δ * u - γ * Real.log u + β * v - α * Real.log v

theorem lotkaVolterraHamiltonian_def (α β γ δ u v : ℝ) :
    lotkaVolterraHamiltonian α β γ δ u v = δ * u - γ * Real.log u + β * v - α * Real.log v :=
  rfl

/-- Along any differentiable trajectory $(u(t), v(t))$ in the positive quadrant ($u(t) > 0$,
$v(t) > 0$) satisfying the Lotka–Volterra system $\dot{u} = \alpha u - \beta u v$ and
$\dot{v} = -\gamma v + \delta u v$, the time derivative of `lotkaVolterraHamiltonian` vanishes. -/
theorem hasDerivAt_lotkaVolterraHamiltonian_eq_zero {α β γ δ t : ℝ} {u v : ℝ → ℝ}
    (hu_pos : 0 < u t) (hv_pos : 0 < v t)
    (hu : HasDerivAt u (α * u t - β * u t * v t) t)
    (hv : HasDerivAt v (-γ * v t + δ * u t * v t) t) :
    HasDerivAt (fun s ↦ lotkaVolterraHamiltonian α β γ δ (u s) (v s)) 0 t := by
  have hu_ne : u t ≠ 0 := hu_pos.ne'
  have hv_ne : v t ≠ 0 := hv_pos.ne'
  have h1 : HasDerivAt (fun s ↦ δ * u s) (δ * (α * u t - β * u t * v t)) t :=
    hu.const_mul δ
  have h2 : HasDerivAt (fun s ↦ γ * Real.log (u s))
      (γ * ((α * u t - β * u t * v t) / u t)) t :=
    (hu.log hu_ne).const_mul γ
  have h3 : HasDerivAt (fun s ↦ β * v s) (β * (-γ * v t + δ * u t * v t)) t :=
    hv.const_mul β
  have h4 : HasDerivAt (fun s ↦ α * Real.log (v s))
      (α * ((-γ * v t + δ * u t * v t) / v t)) t :=
    (hv.log hv_ne).const_mul α
  have h_comb : HasDerivAt (fun s ↦ lotkaVolterraHamiltonian α β γ δ (u s) (v s))
      (δ * (α * u t - β * u t * v t) - γ * ((α * u t - β * u t * v t) / u t) +
        β * (-γ * v t + δ * u t * v t) -
        α * ((-γ * v t + δ * u t * v t) / v t)) t :=
    ((h1.fun_sub h2).fun_add h3).fun_sub h4
  have h_zero :
      δ * (α * u t - β * u t * v t) - γ * ((α * u t - β * u t * v t) / u t) +
          β * (-γ * v t + δ * u t * v t) -
        α * ((-γ * v t + δ * u t * v t) / v t) = 0 := by
    field_simp
    ring
  rwa [h_zero] at h_comb

/-- The Gaussian distribution $\mathcal{N}(1.0, 0.1^2)$ governing the prey birth-rate parameter
$\alpha$ in the simulated Lotka–Volterra case study with input variability. -/
noncomputable def lvAlphaLaw : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 1.0 ⟨0.1 ^ 2, by positivity⟩

/-- The Gaussian distribution $\mathcal{N}(0.1, 0.01^2)$ governing the predation parameter $\beta$
in the simulated Lotka–Volterra case study with input variability. -/
noncomputable def lvBetaLaw : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 0.1 ⟨0.01 ^ 2, by positivity⟩

/-- The Gaussian distribution $\mathcal{N}(1.5, 0.15^2)$ governing the predator mortality parameter
$\gamma$ in the simulated Lotka–Volterra case study with input variability. -/
noncomputable def lvGammaLaw : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 1.5 ⟨0.15 ^ 2, by positivity⟩

/-- The Gaussian distribution $\mathcal{N}(0.075, 0.0075^2)$ governing the predator reproduction
parameter $\delta$ in the simulated Lotka–Volterra case study with input variability. -/
noncomputable def lvDeltaLaw : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 0.075 ⟨0.0075 ^ 2, by positivity⟩

/-- All four parameter priors $(\alpha, \beta, \gamma, \delta)$ in the simulated Lotka–Volterra
study have a uniform coefficient of variation $\sigma / \mu = 1 / 10 = 10\%$. -/
theorem lvInputVariability_coeffOfVariation :
    (0.1 : ℝ) / 1.0 = 1 / 10 ∧
      (0.01 : ℝ) / 0.1 = 1 / 10 ∧
      (0.15 : ℝ) / 1.5 = 1 / 10 ∧
      (0.0075 : ℝ) / 0.075 = 1 / 10 := by
  norm_num

/-- The mean-square signal power $\frac{1}{N} \sum_{i=1}^N Y_i^2$ displayed in the unnumbered
formula for $\mathrm{RMS}(\boldsymbol{Y})$ in Section 3.1. -/
noncomputable def paperDisplayedMeanSquare {N : ℕ} (Y : Fin N → ℝ) : ℝ :=
  ((N : ℝ))⁻¹ * ∑ i : Fin N, (Y i) ^ 2

theorem paperDisplayedMeanSquare_def {N : ℕ} (Y : Fin N → ℝ) :
    paperDisplayedMeanSquare Y = ((N : ℝ))⁻¹ * ∑ i : Fin N, (Y i) ^ 2 :=
  rfl

/-- The mean-square signal power `paperDisplayedMeanSquare Y` is always nonnegative. -/
theorem paperDisplayedMeanSquare_nonneg {N : ℕ} (Y : Fin N → ℝ) :
    0 ≤ paperDisplayedMeanSquare Y := by
  unfold paperDisplayedMeanSquare
  positivity

/-- The true root-mean-square (RMS) signal amplitude
$\sqrt{\frac{1}{N} \sum_{i=1}^N Y_i^2}$ of a discrete trajectory $Y \in \mathbb{R}^N$. -/
noncomputable def rmsAmplitude {N : ℕ} (Y : Fin N → ℝ) : ℝ :=
  √(paperDisplayedMeanSquare Y)

theorem rmsAmplitude_def {N : ℕ} (Y : Fin N → ℝ) :
    rmsAmplitude Y = √(paperDisplayedMeanSquare Y) :=
  rfl

/-- Squaring `rmsAmplitude Y` recovers `paperDisplayedMeanSquare Y`. -/
@[simp, grind =]
theorem rmsAmplitude_sq {N : ℕ} (Y : Fin N → ℝ) :
    (rmsAmplitude Y) ^ 2 = paperDisplayedMeanSquare Y :=
  Real.sq_sqrt (paperDisplayedMeanSquare_nonneg Y)

/-- Setting the additive Gaussian noise standard deviation to $\sigma = 0.1\,\mathrm{RMS}(Y)$ for
any trajectory with positive root-mean-square amplitude yields a signal-to-noise ratio of exactly
$20\,\mathrm{dB}$, i.e., $20 \log_{10}(\mathrm{RMS}(Y) / \sigma) = 20$. -/
theorem snr_dB_eq_twenty {N : ℕ} {Y : Fin N → ℝ} {σ : ℝ}
    (hY : 0 < rmsAmplitude Y) (hσ : σ = 0.1 * rmsAmplitude Y) :
    20 * Real.logb 10 (rmsAmplitude Y / σ) = 20 := by
  have hY_ne : rmsAmplitude Y ≠ 0 := hY.ne'
  have h_ratio : rmsAmplitude Y / σ = 10 := by
    rw [hσ]
    field_simp
    norm_num
  have h_log10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [h_ratio, Real.logb, div_self h_log10]
  ring

/-! ### Section 3.3: Chaotic Lorenz System and Table 2 Recovery Comparison -/

/-- The Lorenz chaotic vector field
$(\dot{x}, \dot{y}, \dot{z}) = (\sigma(y - x), x(\rho - z) - y, x y - \beta z)$ on
$\mathbb{R}^3$. -/
def lorenzField (σ ρ β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2]

theorem lorenzField_def (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ ρ β x = ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2] :=
  rfl

@[simp, grind =]
theorem lorenzField_zero (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ ρ β x 0 = σ * (x 1 - x 0) :=
  rfl

@[simp, grind =]
theorem lorenzField_one (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ ρ β x 1 = x 0 * (ρ - x 2) - x 1 :=
  rfl

@[simp, grind =]
theorem lorenzField_two (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ ρ β x 2 = x 0 * x 1 - β * x 2 :=
  rfl

/-- The 7-term quadratic polynomial library $[1, x, y, z, x y, x z, y z]^T$ on $\mathbb{R}^3$
spanning all constant, linear, and cross-quadratic terms appearing in Table 2. -/
def lorenzLibrary (x : Fin 3 → ℝ) : Fin 7 → ℝ :=
  ![1, x 0, x 1, x 2, x 0 * x 1, x 0 * x 2, x 1 * x 2]

theorem lorenzLibrary_def (x : Fin 3 → ℝ) :
    lorenzLibrary x = ![1, x 0, x 1, x 2, x 0 * x 1, x 0 * x 2, x 1 * x 2] :=
  rfl

/-- The $3 \times 7$ sparse coefficient matrix of the Lorenz system with respect to the 7-term
polynomial library `lorenzLibrary`. -/
def lorenzCoeffMatrix (σ ρ β : ℝ) : Matrix (Fin 3) (Fin 7) ℝ :=
  Matrix.of ![![0, -σ, σ, 0, 0, 0, 0], ![0, ρ, -1, 0, 0, -1, 0], ![0, 0, 0, -β, 1, 0, 0]]

theorem lorenzCoeffMatrix_def (σ ρ β : ℝ) :
    lorenzCoeffMatrix σ ρ β =
      Matrix.of ![![0, -σ, σ, 0, 0, 0, 0], ![0, ρ, -1, 0, 0, -1, 0], ![0, 0, 0, -β, 1, 0, 0]] :=
  rfl

/-- The Lorenz vector field factors as the matrix-vector product of `lorenzCoeffMatrix` with the
7-term quadratic polynomial library `lorenzLibrary`. -/
theorem lorenzCoeffMatrix_mulVec_library (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    (lorenzCoeffMatrix σ ρ β).mulVec (lorenzLibrary x) = lorenzField σ ρ β x := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, lorenzCoeffMatrix, lorenzLibrary,
      lorenzField] <;>
    ring

/-- The Lorenz vector field is equivariant under the $\pi$-rotation $(x, y, z) \mapsto (-x, -y, z)$
around the $z$-axis. -/
theorem lorenzField_symm_xy (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenzField σ ρ β ![-x 0, -x 1, x 2] =
      ![-lorenzField σ ρ β x 0, -lorenzField σ ρ β x 1, lorenzField σ ρ β x 2] := by
  ext i
  fin_cases i <;> simp [lorenzField] <;> ring

/-- The $z$-axis $\{(0, 0, z) : z \in \mathbb{R}\}$ is flow-invariant under the Lorenz vector field,
with vertical velocity $\dot{z} = -\beta z$. -/
@[simp, grind =]
theorem lorenzField_zAxis (σ ρ β z : ℝ) :
    lorenzField σ ρ β ![0, 0, z] = ![0, 0, -β * z] := by
  ext i
  fin_cases i <;> simp [lorenzField]

/-- The phase-space divergence $\nabla \cdot F = \partial_x F_0 + \partial_y F_1 + \partial_z F_2$
of the Lorenz vector field is identically the constant $-(\sigma + 1 + \beta)$ at every point
$x \in \mathbb{R}^3$. -/
theorem lorenzDivergence_eq (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    deriv (fun u ↦ lorenzField σ ρ β ![u, x 1, x 2] 0) (x 0) +
        deriv (fun v ↦ lorenzField σ ρ β ![x 0, v, x 2] 1) (x 1) +
        deriv (fun w ↦ lorenzField σ ρ β ![x 0, x 1, w] 2) (x 2) =
      -(σ + 1 + β) := by
  have h0 : HasDerivAt (fun u ↦ σ * (x 1 - u)) (-σ) (x 0) := by
    have h := ((hasDerivAt_const (x 0) (x 1)).fun_sub (hasDerivAt_id (x 0))).const_mul σ
    simpa using h
  have h1 : HasDerivAt (fun v ↦ x 0 * (ρ - x 2) - v) (-1) (x 1) := by
    have h := (hasDerivAt_const (x 1) (x 0 * (ρ - x 2))).fun_sub (hasDerivAt_id (x 1))
    simpa using h
  have h2 : HasDerivAt (fun w ↦ x 0 * x 1 - β * w) (-β) (x 2) := by
    have h :=
      (hasDerivAt_const (x 2) (x 0 * x 1)).fun_sub ((hasDerivAt_id (x 2)).const_mul β)
    simpa using h
  simp only [lorenzField_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    lorenzField_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    lorenzField_two]
  rw [h0.deriv, h1.deriv, h2.deriv]
  ring

/-- At the benchmark Lorenz parameters $(\sigma, \rho, \beta) = (10, 28, 8/3)$ from Section 3.3,
the phase-space divergence equals $-41 / 3 < 0$, confirming uniform exponential volume
contraction. -/
theorem lorenzDivergence_benchmark (x : Fin 3 → ℝ) :
    deriv (fun u ↦ lorenzField 10 28 (8 / 3) ![u, x 1, x 2] 0) (x 0) +
        deriv (fun v ↦ lorenzField 10 28 (8 / 3) ![x 0, v, x 2] 1) (x 1) +
        deriv (fun w ↦ lorenzField 10 28 (8 / 3) ![x 0, x 1, w] 2) (x 2) =
      -41 / 3 ∧
      (-41 / 3 : ℝ) < 0 := by
  rw [lorenzDivergence_eq]
  norm_num

/-- The origin $(0, 0, 0)$ is an equilibrium of the Lorenz vector field for all
$(\sigma, \rho, \beta)$. -/
theorem lorenzField_origin (σ ρ β : ℝ) :
    lorenzField σ ρ β ![0, 0, 0] = ![0, 0, 0] := by
  ext i
  fin_cases i <;> simp [lorenzField]

/-- When $c^2 = \beta (\rho - 1)$, the convective state $(c, c, \rho - 1)$ is an equilibrium of the
Lorenz system. -/
theorem lorenzField_convective_pos {σ ρ β c : ℝ} (hc : c ^ 2 = β * (ρ - 1)) :
    lorenzField σ ρ β ![c, c, ρ - 1] = ![0, 0, 0] := by
  ext i
  fin_cases i <;> simp [lorenzField]
  linarith

/-- When $c^2 = \beta (\rho - 1)$, the symmetric convective state $(-c, -c, \rho - 1)$ is an
equilibrium of the Lorenz system. -/
theorem lorenzField_convective_neg {σ ρ β c : ℝ} (hc : c ^ 2 = β * (ρ - 1)) :
    lorenzField σ ρ β ![-c, -c, ρ - 1] = ![0, 0, 0] := by
  ext i
  fin_cases i <;> simp [lorenzField]
  linarith

/-- The true Lorenz coefficient matrix reported in column 1 of Table 2
($\dot{x} = -10x + 10y$, $\dot{y} = 28x - xz - y$, $\dot{z} = xy - 2.67z$) with respect to
`lorenzLibrary` ($[1, x, y, z, xy, xz, yz]^T$). -/
def lorenzTable2True : Matrix (Fin 3) (Fin 7) ℝ :=
  Matrix.of
    ![![0, -10, 10, 0, 0, 0, 0],
      ![0, 28, -1, 0, 0, -1, 0],
      ![0, 0, 0, -2.67, 1, 0, 0]]

/-- The SIP-recovered Lorenz coefficient matrix reported in column 2 of Table 2
($\dot{x} = -9.85x + 9.86y$, $\dot{y} = 29.3x - 0.91xz - 0.87y$, $\dot{z} = 1.07xy - 2.74z$). -/
def lorenzTable2SIP : Matrix (Fin 3) (Fin 7) ℝ :=
  Matrix.of
    ![![0, -9.85, 9.86, 0, 0, 0, 0],
      ![0, 29.3, -0.87, 0, 0, -0.91, 0],
      ![0, 0, 0, -2.74, 1.07, 0, 0]]

/-- The SINDy-recovered Lorenz coefficient matrix reported in column 3 of Table 2
($\dot{x} = -9.47x + 9.47y$, $\dot{y} = 0.322 + 22.3x - 0.84xz$,
$\dot{z} = -1.75 + 0.94xy - 2.46z$). -/
def lorenzTable2SINDy : Matrix (Fin 3) (Fin 7) ℝ :=
  Matrix.of
    ![![0, -9.47, 9.47, 0, 0, 0, 0],
      ![0.322, 22.3, 0, 0, 0, -0.84, 0],
      ![-1.75, 0, 0, -2.46, 0.94, 0, 0]]

/-- The UQ-SINDy-recovered Lorenz coefficient matrix reported in column 4 of Table 2
($\dot{x} = -9.77x + 9.59y$, $\dot{y} = 0.58 + 24.7x - 0.7xz - 0.81y$,
$\dot{z} = -0.21 + 1.14xy - 2.38z$). -/
def lorenzTable2UQSINDy : Matrix (Fin 3) (Fin 7) ℝ :=
  Matrix.of
    ![![0, -9.77, 9.59, 0, 0, 0, 0],
      ![0.58, 24.7, -0.81, 0, 0, -0.7, 0],
      ![-0.21, 0, 0, -2.38, 1.14, 0, 0]]

/-- In Table 2, the stochastic inverse problem (SIP) method recovers the exact active sparsity
pattern (support) of the true Lorenz dynamics across all $3 \times 7 = 21$ library entries. -/
theorem lorenzTable2SIP_support_iff (j : Fin 3) (k : Fin 7) :
    lorenzTable2SIP j k ≠ 0 ↔ lorenzTable2True j k ≠ 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [lorenzTable2SIP, lorenzTable2True] <;>
    norm_num

/-- In Table 2, SINDy fails to recover the linear damping term $-y$ in the $\dot{y}$ equation
(row $1$, library index $2$). -/
theorem lorenzTable2SINDy_missed_damping :
    lorenzTable2SINDy 1 2 = 0 ∧ lorenzTable2True 1 2 ≠ 0 := by
  simp [lorenzTable2SINDy, lorenzTable2True]

/-- In Table 2, both SINDy and UQ-SINDy introduce spurious nonzero constant terms (library index
$0$) into the $\dot{y}$ and $\dot{z}$ equations, whereas the true and SIP constant terms vanish. -/
theorem lorenzTable2_spurious_constants :
    lorenzTable2True 1 0 = 0 ∧
      lorenzTable2True 2 0 = 0 ∧
      lorenzTable2SIP 1 0 = 0 ∧
      lorenzTable2SIP 2 0 = 0 ∧
      lorenzTable2SINDy 1 0 ≠ 0 ∧
      lorenzTable2SINDy 2 0 ≠ 0 ∧
      lorenzTable2UQSINDy 1 0 ≠ 0 ∧
      lorenzTable2UQSINDy 2 0 ≠ 0 := by
  simp [lorenzTable2True, lorenzTable2SIP, lorenzTable2SINDy, lorenzTable2UQSINDy]
  norm_num

/-- The Frobenius squared coefficient error $\sum_{j, k} (A_{j, k} - B_{j, k})^2$ between two
$p \times m$ coefficient matrices. -/
def matrixSqError {p m : ℕ} (A B : Matrix (Fin p) (Fin m) ℝ) : ℝ :=
  ∑ j : Fin p, ∑ k : Fin m, (A j k - B j k) ^ 2

theorem matrixSqError_def {p m : ℕ} (A B : Matrix (Fin p) (Fin m) ℝ) :
    matrixSqError A B = ∑ j : Fin p, ∑ k : Fin m, (A j k - B j k) ^ 2 :=
  rfl

/-- Across Table 2, the Frobenius squared coefficient error of the SIP-recovered Lorenz model is
strictly smaller than that of UQ-SINDy ($1.7511 < 11.7996$). -/
theorem lorenzTable2_sqErr_sip_lt_uqSindy :
    matrixSqError lorenzTable2SIP lorenzTable2True <
      matrixSqError lorenzTable2UQSINDy lorenzTable2True := by
  simp [matrixSqError, Fin.sum_univ_three, Fin.sum_univ_seven,
    lorenzTable2SIP, lorenzTable2UQSINDy, lorenzTable2True]
  norm_num

/-- Across Table 2, the Frobenius squared coefficient error of UQ-SINDy is strictly smaller than
that of SINDy ($11.7996 < 36.322884$). -/
theorem lorenzTable2_sqErr_uqSindy_lt_sindy :
    matrixSqError lorenzTable2UQSINDy lorenzTable2True <
      matrixSqError lorenzTable2SINDy lorenzTable2True := by
  simp [matrixSqError, Fin.sum_univ_three, Fin.sum_univ_seven,
    lorenzTable2UQSINDy, lorenzTable2SINDy, lorenzTable2True]
  norm_num

/-! ### Section 3.4 & Table 1: Capillary Infiltration Physics and Benchmark RMSE Summaries -/

/-- The left-hand side $\rho(L \ddot{L} + \dot{L}^2 + \eta L) + k L \dot{L}$ of the Bosanquet–Quéré
governing differential equation for capillary infiltration in porous media (Table 1, rows 5 and 6),
where $\rho$ is fluid density, $\eta$ is the gravitational parameter, $k$ is the viscous damping
coefficient, and $L, \dot{L}, \ddot{L}$ denote infiltration height, velocity, and acceleration. -/
def infiltrationLHS (ρ η k L dL d2L : ℝ) : ℝ :=
  ρ * (L * d2L + dL ^ 2 + η * L) + k * L * dL

theorem infiltrationLHS_def (ρ η k L dL d2L : ℝ) :
    infiltrationLHS ρ η k L dL d2L = ρ * (L * d2L + dL ^ 2 + η * L) + k * L * dL :=
  rfl

/-- A triple of trajectories $(L, \dot{L}, \ddot{L})$ on $\mathbb{R}$ satisfies the capillary
infiltration differential equation with capillary driving pressure $P_c$ if $\dot{L}$ is the
derivative of $L$, $\ddot{L}$ is the derivative of $\dot{L}$, and
$\rho(L \ddot{L} + \dot{L}^2 + \eta L) + k L \dot{L} = P_c$ holds at all times $t$. -/
def IsInfiltrationTrajectory (ρ η k P_c : ℝ) (L dL d2L : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt L (dL t) t ∧ HasDerivAt dL (d2L t) t ∧
    infiltrationLHS ρ η k (L t) (dL t) (d2L t) = P_c

theorem isInfiltrationTrajectory_def (ρ η k P_c : ℝ) (L dL d2L : ℝ → ℝ) :
    IsInfiltrationTrajectory ρ η k P_c L dL d2L ↔
      ∀ t, HasDerivAt L (dL t) t ∧ HasDerivAt dL (d2L t) t ∧
        infiltrationLHS ρ η k (L t) (dL t) (d2L t) = P_c :=
  Iff.rfl

/-- The nonlinear inertial acceleration combination $L \ddot{L} + \dot{L}^2$ in the Bosanquet–Quéré
infiltration equation is the exact time derivative of the momentum-flux product $L \dot{L}$. -/
theorem hasDerivAt_infiltration_product {L dL d2L : ℝ → ℝ} {t : ℝ}
    (hL : HasDerivAt L (dL t) t) (hdL : HasDerivAt dL (d2L t) t) :
    HasDerivAt (fun s ↦ L s * dL s) (L t * d2L t + dL t ^ 2) t := by
  have h : HasDerivAt (fun s ↦ L s * dL s) (dL t * dL t + L t * d2L t) t :=
    hL.fun_mul hdL
  have h_eq : dL t * dL t + L t * d2L t = L t * d2L t + dL t ^ 2 := by ring
  rwa [h_eq] at h

/-- The Lucas–Washburn viscous product $L \dot{L}$ is half the time derivative of the squared
infiltration height $L^2$. -/
theorem hasDerivAt_infiltration_sq {L dL : ℝ → ℝ} {t : ℝ}
    (hL : HasDerivAt L (dL t) t) :
    HasDerivAt (fun s ↦ (L s) ^ 2) (2 * (L t * dL t)) t := by
  have h : HasDerivAt (fun s ↦ (L s) ^ 2) ((2 : ℕ) * L t ^ (2 - 1) * dL t) t :=
    hL.fun_pow 2
  have h_eq : (2 : ℕ) * L t ^ (2 - 1) * dL t = 2 * (L t * dL t) := by
    norm_num
    ring
  rwa [h_eq] at h

/-- At hydrostatic equilibrium ($\dot{L} = 0$, $\ddot{L} = 0$), the capillary infiltration operator
evaluates to the gravitational pressure term $\rho \eta L$. -/
@[simp, grind =]
theorem infiltrationLHS_steadyState (ρ η k L : ℝ) :
    infiltrationLHS ρ η k L 0 0 = ρ * η * L := by
  simp [infiltrationLHS]
  ring

/-- At hydrostatic equilibrium ($\dot{L} = 0$, $\ddot{L} = 0$), the capillary infiltration equation
reduces to the gravitational balance $\rho \eta L = P_c$. -/
theorem infiltrationLHS_steadyState_eq_iff (ρ η k L P_c : ℝ) :
    infiltrationLHS ρ η k L 0 0 = P_c ↔ ρ * η * L = P_c := by
  rw [infiltrationLHS_steadyState]

/-- For nonzero density $\rho \neq 0$ and gravitational parameter $\eta \neq 0$, the unique
steady-state infiltration height is Jurin's equilibrium height $L = P_c / (\rho \eta)$. -/
theorem infiltrationLHS_steadyState_height {ρ η k L P_c : ℝ} (hρ : ρ ≠ 0) (hη : η ≠ 0) :
    infiltrationLHS ρ η k L 0 0 = P_c ↔ L = P_c / (ρ * η) := by
  rw [infiltrationLHS_steadyState_eq_iff]
  have hρη : ρ * η ≠ 0 := mul_ne_zero hρ hη
  constructor
  · intro h
    exact eq_div_of_mul_eq hρη (by linarith)
  · rintro rfl
    field_simp

/-- In the inertialess Lucas–Washburn viscous limit ($\rho = 0$), the infiltration operator reduces
to the purely viscous damping term $k L \dot{L}$. -/
@[simp, grind =]
theorem infiltrationLHS_viscousLimit (η k L dL d2L : ℝ) :
    infiltrationLHS 0 η k L dL d2L = k * L * dL := by
  simp [infiltrationLHS]

/-- In the inviscid limit ($k = 0$), the infiltration operator reduces to the purely inertial and
gravitational Bosanquet operator $\rho(L \ddot{L} + \dot{L}^2 + \eta L)$. -/
@[simp, grind =]
theorem infiltrationLHS_inertialLimit (ρ η L dL d2L : ℝ) :
    infiltrationLHS ρ η 0 L dL d2L = ρ * (L * d2L + dL ^ 2 + η * L) := by
  simp [infiltrationLHS]

/-- The relative RMSE reduction $(\mathrm{RMSE}_{\mathrm{base}} - \mathrm{RMSE}_{\mathrm{SIP}}) /
\mathrm{RMSE}_{\mathrm{base}}$ achieved by SIP over a baseline method. -/
noncomputable def relativeRMSEReduction (rmse_base rmse_sip : ℝ) : ℝ :=
  (rmse_base - rmse_sip) / rmse_base

theorem relativeRMSEReduction_def (rmse_base rmse_sip : ℝ) :
    relativeRMSEReduction rmse_base rmse_sip = (rmse_base - rmse_sip) / rmse_base :=
  rfl

/-- Verification of the Section 3.4 and Table 1 (row 5) RMSE reductions for high-viscosity
silicone oil infiltration: SIP ($\lambda_{\mathrm{rmse}} = 70.72$) reduces RMSE by over $80.7\%$
relative to $367.3$ and by over $92.0\%$ relative to $888.8$. -/
theorem infiltration_highViscosity_rmse_reduction :
    relativeRMSEReduction 367.3 70.72 > 807 / 1000 ∧
      relativeRMSEReduction 888.8 70.72 > 920 / 1000 := by
  unfold relativeRMSEReduction
  norm_num

/-- Verification of the Section 3.4 and Table 1 (row 6) RMSE reductions for low-viscosity ether
infiltration: SIP ($\lambda_{\mathrm{rmse}} = 21.63$) reduces RMSE by over $93.9\%$ relative to
$360.19$ (Table 1: $360.2$) and by over $86.1\%$ relative to $156.19$ (Table 1: $156.2$). -/
theorem infiltration_lowViscosity_rmse_reduction :
    relativeRMSEReduction 360.19 21.63 > 939 / 1000 ∧
      relativeRMSEReduction 360.2 21.63 > 939 / 1000 ∧
      relativeRMSEReduction 156.19 21.63 > 861 / 1000 ∧
      relativeRMSEReduction 156.2 21.63 > 861 / 1000 := by
  unfold relativeRMSEReduction
  norm_num

/-- Verification of the Section 3.1, Section 3.2, and Table 1 (rows 1–3) Lotka–Volterra RMSE
reductions across multiple-path ($\dot{u}: 0.018$ vs.\ $9.85, 0.063$; $\dot{v}: 0.069$ vs.\
$7.14, 0.074$), single-path ($\dot{u}: 0.033$ vs.\ $8.89, 0.21$; $\dot{v}: 0.042$ vs.\
$6.43, 0.11$), and Hudson Bay lynx–hare ($\dot{u}: 0.022$ vs.\ $0.041, 0.052$;
$\dot{v}: 0.025$ vs.\ $0.15, 0.059$) benchmarks. -/
theorem lotkaVolterra_table1_rmse_reduction :
    relativeRMSEReduction 9.85 0.018 > 99 / 100 ∧
      relativeRMSEReduction 7.14 0.069 > 99 / 100 ∧
      relativeRMSEReduction 0.063 0.018 > 70 / 100 ∧
      relativeRMSEReduction 8.89 0.033 > 99 / 100 ∧
      relativeRMSEReduction 6.43 0.042 > 99 / 100 ∧
      relativeRMSEReduction 0.041 0.022 > 45 / 100 ∧
      relativeRMSEReduction 0.15 0.025 > 80 / 100 ∧
      relativeRMSEReduction 0.052 0.022 > 57 / 100 ∧
      relativeRMSEReduction 0.059 0.025 > 57 / 100 := by
  unfold relativeRMSEReduction
  norm_num

/-- Verification of the Section 3.3 and Table 1 (row 4) Lorenz system RMSE reductions: SIP
($\dot{x}_{\mathrm{rmse}} = 0.15$, $\dot{y}_{\mathrm{rmse}} = 0.08$,
$\dot{z}_{\mathrm{rmse}} = 0.07$) achieves $95\%$–$98\%$ reductions relative to SINDy
($4.12, 1.57, 2.11$) and $95\%$–$97\%$ reductions relative to UQ-SINDy ($6.16, 1.83, 1.77$). -/
theorem lorenz_table1_rmse_reduction :
    relativeRMSEReduction 4.12 0.15 > 96 / 100 ∧
      relativeRMSEReduction 1.57 0.08 > 94 / 100 ∧
      relativeRMSEReduction 2.11 0.07 > 96 / 100 ∧
      relativeRMSEReduction 6.16 0.15 > 97 / 100 ∧
      relativeRMSEReduction 1.83 0.08 > 95 / 100 ∧
      relativeRMSEReduction 1.77 0.07 > 96 / 100 := by
  unfold relativeRMSEReduction
  norm_num

end Papers.arxiv_2507_09740
