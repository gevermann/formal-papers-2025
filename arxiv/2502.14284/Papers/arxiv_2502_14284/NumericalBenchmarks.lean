module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward M. Terrell, Boyce E. Griffith, "An
   efficient and accurate semi-implicit time integration scheme for dynamics in nearly- and
   fully-incompressible hyperelastic solids", arXiv:2502.14284 (v1),
   https://arxiv.org/abs/2502.14284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2502_14284.ContinuumMechanics

/-!
# Error Norms, Refinement Convergence, Volumetric Preservation, and Benchmarks (Section 6)

Formalizes the exact and temporal-refinement error definitions (`Eqs. \ref{error}, 474`),
the `L¹`, `L²`, and `L^∞` spatial error norms (`Eqs. 480–484`), volumetric conservation error
`ε_{vol}(X, t) = ‖J(X, t) - 1‖_{L^p}` (`Eq. \ref{epsilon_vol}`), the linearization-residual
comparison between quadratic `W^{vol,q}` and Liu `W^{vol,L}` volumetric strain energies
(Section 6.2 & Section 7), and the three numerical benchmark configurations (unit square,
Cook's membrane, and twisting column; `Eqs. \ref{initial_velocity}, \ref{twist_V0}`) of
Terrell and Griffith (`arXiv:2502.14284v1`).
-/

public section

namespace Papers.arxiv_2502_14284

open MeasureTheory Filter Topology

/-! ### 1. Exact Error, Refinement Error, and Second-Order Convergence Preservation -/

/-- Exact discretization error `ϵ_y^n = y^n - y(t^n)` (Eq. `error`). -/
def exactError {E : Type*} [Sub E] (yNum yExact : E) : E :=
  yNum - yExact

/-- Temporal refinement difference `ε_{y,2Δt}^N = y^N_{2Δt} - y^N_{Δt}` (Eq. 474). -/
def refinementError {E : Type*} [Sub E] (yCoarse yFine : E) : E :=
  yCoarse - yFine

/-- Triangle inequality relating refinement error to exact errors on coarse and fine grids. -/
theorem norm_refinementError_le {E : Type*} [NormedAddCommGroup E]
    (yCoarse yFine yExact : E) :
    ‖refinementError yCoarse yFine‖ ≤
      ‖exactError yCoarse yExact‖ + ‖exactError yFine yExact‖ := by
  unfold refinementError exactError
  calc
    ‖yCoarse - yFine‖ = ‖(yCoarse - yExact) - (yFine - yExact)‖ := by congr 1; abel
    _ ≤ ‖yCoarse - yExact‖ + ‖yFine - yExact‖ := norm_sub_le _ _

/-- Richardson-type second-order rate preservation (lines 472–476): if the exact error obeys
`y_h(Δt) - y_exact = Δt² • c + o(Δt²)`, then the refinement difference `y_h(2Δt) - y_h(Δt)`
satisfies `y_h(2Δt) - y_h(Δt) = (3 Δt²) • c + o(Δt²)`, preserving convergence order `2`. -/
theorem refinementError_secondOrder_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (yNum : ℝ → E) (yExact c : E)
    (hconv : (fun Δt : ℝ => exactError (yNum Δt) yExact - (Δt ^ 2) • c) =o[𝓝 0]
      fun Δt : ℝ => Δt ^ 2) :
    (fun Δt : ℝ => refinementError (yNum (2 * Δt)) (yNum Δt) - ((3 : ℝ) * Δt ^ 2) • c) =o[𝓝 0]
      fun Δt : ℝ => Δt ^ 2 := by
  have h2_tendsto : Tendsto (fun Δt : ℝ => 2 * Δt) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 : ℝ)
  have hcoarse :
      (fun Δt : ℝ => exactError (yNum (2 * Δt)) yExact - ((4 : ℝ) * Δt ^ 2) • c) =o[𝓝 0]
        fun Δt : ℝ => Δt ^ 2 := by
    have hcomp := hconv.comp_tendsto h2_tendsto
    have hscale : (fun Δt : ℝ => (2 * Δt) ^ 2) =O[𝓝 0] fun Δt : ℝ => Δt ^ 2 := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨4, ?_⟩
      filter_upwards with Δt
      have hsq : (2 * Δt) ^ 2 = 4 * Δt ^ 2 := by ring
      rw [hsq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    refine (hcomp.trans_isBigO hscale).congr_left ?_
    intro Δt
    simp only [Function.comp_apply]
    congr 1
    ring_nf
  have hdiff := hcoarse.sub hconv
  refine hdiff.congr_left ?_
  intro Δt
  unfold refinementError exactError
  module

/-! ### 2. Spatial `L¹`, `L²`, and `L^∞` Error Norms (Eqs. 480–484) -/

/-- Spatial `L¹` error norm `‖ε‖_{L¹} = ∫_Ω |ε| dV` (Eq. 481). -/
noncomputable def spatialL1Norm {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ε : XSpace → ℝ) : ℝ :=
  ∫ X, |ε X| ∂μ₀

/-- Spatial `L²` error norm `‖ε‖_{L²} = (∫_Ω |ε|² dV)^{1/2}` (Eq. 482). -/
noncomputable def spatialL2Norm {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ε : XSpace → ℝ) : ℝ :=
  Real.sqrt (∫ X, |ε X| ^ 2 ∂μ₀)

/-- Spatial `L^∞` essential supremum norm `‖ε‖_{L^∞} = inf { C ≥ 0 : |ε(X)| ≤ C a.e. }`
(Eq. 483). -/
noncomputable def spatialLInfNorm {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ε : XSpace → ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ᵐ X ∂μ₀, |ε X| ≤ C}

lemma spatialL1Norm_nonneg {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ε : XSpace → ℝ) :
    0 ≤ spatialL1Norm μ₀ ε := by
  unfold spatialL1Norm
  exact integral_nonneg fun X => abs_nonneg (ε X)

lemma spatialL2Norm_nonneg {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ε : XSpace → ℝ) :
    0 ≤ spatialL2Norm μ₀ ε := by
  unfold spatialL2Norm
  exact Real.sqrt_nonneg _

/-- Domination of `L¹` error by `L^∞` error on any finite-measure domain `Ω`:
`‖ε‖_{L¹} ≤ μ₀(Ω) ‖ε‖_{L^∞}` (explaining why point singularities can destroy `L^∞` convergence
while `L¹` still converges, line 486). -/
theorem spatialL1Norm_le_mul_bound {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) [IsFiniteMeasure μ₀] (ε : XSpace → ℝ)
    (hint : Integrable (fun X => |ε X|) μ₀) {C : ℝ} (hC : ∀ᵐ X ∂μ₀, |ε X| ≤ C) :
    spatialL1Norm μ₀ ε ≤ μ₀.real Set.univ * C := by
  unfold spatialL1Norm
  calc
    ∫ X, |ε X| ∂μ₀ ≤ ∫ _ : XSpace, C ∂μ₀ :=
      integral_mono_ae hint (integrable_const C) hC
    _ = μ₀.real Set.univ * C := by
      rw [integral_const, smul_eq_mul]

/-! ### 3. Volumetric Conservation Error and Linearization Gap (Section 6.2 & Section 7) -/

/-- Volumetric error `ε_{vol,1}(t) = ‖J(·, t) - 1‖_{L¹}` (Eq. `epsilon_vol` for `p = 1`). -/
noncomputable def volumetricL1Error {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (J : XSpace → ℝ) : ℝ :=
  spatialL1Norm μ₀ (fun X => J X - 1)

/-- Total deformed volume `V(t) = ∫_{Ω₀} J(X, t) dV` (line 615). -/
noncomputable def deformedVolume {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (J : XSpace → ℝ) : ℝ :=
  ∫ X, J X ∂μ₀

/-- Total volume deviation `|V(t) - Vol(Ω₀)|` is bounded above by the volumetric `L¹` error
`ε_{vol,1}(t) = ∫_{Ω₀} |J(X, t) - 1| dV`. -/
theorem abs_deformedVolume_sub_measure_le_volumetricL1Error {XSpace : Type*}
    [MeasurableSpace XSpace] (μ₀ : Measure XSpace) [IsFiniteMeasure μ₀]
    (J : XSpace → ℝ) (hJ : Integrable J μ₀) :
    |deformedVolume μ₀ J - μ₀.real Set.univ| ≤ volumetricL1Error μ₀ J := by
  unfold deformedVolume volumetricL1Error spatialL1Norm
  have hsub : ∫ X, J X ∂μ₀ - μ₀.real Set.univ = ∫ X, (J X - 1) ∂μ₀ := by
    rw [integral_sub hJ (integrable_const (1 : ℝ)), integral_const, smul_eq_mul, mul_one]
  rw [hsub]
  exact abs_integral_le_integral_abs

/-- **Exact Linearization Property of Quadratic Volumetric Energy (Section 7, lines 742–745)**:
for `W^{vol,q}(J; κ) = (κ / 2)(J - 1)²`, the first-order Taylor linearization of `W^{vol,q}_J`
around `J^n` reproduces `W^{vol,q}_J(J^{n+1})` with ZERO linearization error for all `J^{n+1}`. -/
theorem quadVolEnergyDeriv_linearization_exact (κ JCurr JNext : ℝ) :
    quadVolEnergyDeriv κ JCurr + quadVolEnergySecondDeriv κ JCurr * (JNext - JCurr) =
      quadVolEnergyDeriv κ JNext := by
  simp only [quadVolEnergyDeriv_apply, quadVolEnergySecondDeriv_apply]
  ring

/-- **Nonlinear Linearization Defect of Liu Volumetric Energy (Section 7, lines 744–745)**:
for `W^{vol,L}(J; κ) = κ (J ln J - J + 1)`, the single-step linearization around `J^n`
leaves a nonzero residual `κ (ln J^{n+1} - ln J^n - (J^{n+1} - J^n) / J^n)`, which is strictly
negative whenever `J^n > 0`, `J^{n+1} > 0`, and `J^{n+1} ≠ J^n` (strict concavity of `ln`). -/
theorem liuVolEnergyDeriv_linearization_defect {κ JCurr JNext : ℝ}
    (hκ : 0 < κ) (hCurr : 0 < JCurr) (hNext : 0 < JNext) (hne : JNext ≠ JCurr) :
    liuVolEnergyDeriv κ JNext <
      liuVolEnergyDeriv κ JCurr + liuVolEnergySecondDeriv κ JCurr * (JNext - JCurr) := by
  simp only [liuVolEnergyDeriv_apply, liuVolEnergySecondDeriv_apply]
  have hratio : 0 < JNext / JCurr := div_pos hNext hCurr
  have hratio_ne : JNext / JCurr ≠ 1 := by
    intro h1
    exact hne ((div_eq_one_iff_eq hCurr.ne').mp h1)
  have hlog_lt : Real.log (JNext / JCurr) < JNext / JCurr - 1 :=
    Real.log_lt_sub_one_of_pos hratio hratio_ne
  rw [Real.log_div hNext.ne' hCurr.ne'] at hlog_lt
  have hmul : κ * (Real.log JNext - Real.log JCurr) < κ * (JNext / JCurr - 1) :=
    mul_lt_mul_of_pos_left hlog_lt hκ
  have hrhs : κ * (JNext / JCurr - 1) = κ / JCurr * (JNext - JCurr) := by
    field_simp [hCurr.ne']
  linarith

/-! ### 4. Numerical Benchmark Configurations -/

/-- Unit-square initial velocity field `V₀(X₁, X₂) = [0, -sin((π/2) X₂)]`
(Eq. `initial_velocity`). -/
noncomputable def unitSquareInitialVelocity (X : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, -Real.sin ((Real.pi / 2) * X 1)]

/-- Pointwise divergence `∂V₀₁/∂X₁ + ∂V₀₂/∂X₂ = -(π / 2) cos((π / 2) X₂)` of the unit-square
initial velocity field (Eq. `initial_velocity`), which equals `-π / 2 ≠ 0` at `X₂ = 0`, confirming
that `V₀` is not divergence-free (Section 6.1.2, line 562). -/
theorem unitSquareInitialVelocity_div_eq (X : Fin 2 → ℝ) :
    deriv (fun x₁ : ℝ => unitSquareInitialVelocity ![x₁, X 1] 0) (X 0) +
      deriv (fun x₂ : ℝ => unitSquareInitialVelocity ![X 0, x₂] 1) (X 1) =
    -(Real.pi / 2) * Real.cos ((Real.pi / 2) * X 1) := by
  have hd1 : HasDerivAt (fun x₁ : ℝ => unitSquareInitialVelocity ![x₁, X 1] 0) 0 (X 0) := by
    unfold unitSquareInitialVelocity
    simpa using hasDerivAt_const (X 0) (0 : ℝ)
  have hd2 :
      HasDerivAt (fun x₂ : ℝ => unitSquareInitialVelocity ![X 0, x₂] 1)
        (-(Real.pi / 2) * Real.cos ((Real.pi / 2) * X 1)) (X 1) := by
    unfold unitSquareInitialVelocity
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hlin : HasDerivAt (fun x₂ : ℝ => (Real.pi / 2) * x₂) (Real.pi / 2) (X 1) := by
      simpa using (hasDerivAt_id (X 1)).const_mul (Real.pi / 2)
    have hneg := hlin.sin.neg
    have hval : -(Real.cos ((Real.pi / 2) * X 1) * (Real.pi / 2)) =
        -(Real.pi / 2) * Real.cos ((Real.pi / 2) * X 1) := by ring
    rw [← hval]
    exact hneg
  rw [hd1.deriv, hd2.deriv, zero_add]

theorem unitSquareInitialVelocity_div_at_origin_ne_zero :
    deriv (fun x₁ : ℝ => unitSquareInitialVelocity ![x₁, 0] 0) 0 +
      deriv (fun x₂ : ℝ => unitSquareInitialVelocity ![0, x₂] 1) 0 ≠ 0 := by
  have h := unitSquareInitialVelocity_div_eq ![0, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.cos_zero, mul_one] at h
  rw [h]
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

/-- Reference area of the Cook's membrane trapezoid (`(0,0) - (4.8,4.4) - (4.8,6.0) - (0,4.4)`,
Figure `\ref{fig:Cooks_membrane}a`): `((4.4 + 1.6) / 2) * 4.8 = 14.4`. -/
noncomputable def cooksMembraneArea : ℝ :=
  ((4.4 + 1.6) / 2) * 4.8

theorem cooksMembraneArea_eq : cooksMembraneArea = 14.4 := by
  unfold cooksMembraneArea
  norm_num

/-- Twisting column initial velocity field (Eq. `twist_V0`):
`V₀(X₁, X₂, X₃) = [-1500 sin((π/12) X₃) X₂, 1500 sin((π/12) X₃) X₁, 0]`. -/
noncomputable def twistingColumnInitialVelocity (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-1500 * Real.sin ((Real.pi / 12) * X 2) * X 1,
     1500 * Real.sin ((Real.pi / 12) * X 2) * X 0,
     0]

/-- Pointwise divergence `∂V₀₁/∂X₁ + ∂V₀₂/∂X₂ + ∂V₀₃/∂X₃` of the twisting column initial
velocity field vanishes identically (isochoric/divergence-free initial swirl, line 693). -/
theorem twistingColumnInitialVelocity_div_zero (X : Fin 3 → ℝ) :
    deriv (fun x₁ : ℝ => twistingColumnInitialVelocity ![x₁, X 1, X 2] 0) (X 0) +
      deriv (fun x₂ : ℝ => twistingColumnInitialVelocity ![X 0, x₂, X 2] 1) (X 1) +
      deriv (fun x₃ : ℝ => twistingColumnInitialVelocity ![X 0, X 1, x₃] 2) (X 2) = 0 := by
  have hd1 :
      HasDerivAt (fun x₁ : ℝ => twistingColumnInitialVelocity ![x₁, X 1, X 2] 0) 0 (X 0) := by
    unfold twistingColumnInitialVelocity
    simpa using hasDerivAt_const (X 0) (-1500 * Real.sin ((Real.pi / 12) * X 2) * X 1)
  have hd2 :
      HasDerivAt (fun x₂ : ℝ => twistingColumnInitialVelocity ![X 0, x₂, X 2] 1) 0 (X 1) := by
    unfold twistingColumnInitialVelocity
    simpa using hasDerivAt_const (X 1) (1500 * Real.sin ((Real.pi / 12) * X 2) * X 0)
  have hd3 :
      HasDerivAt (fun x₃ : ℝ => twistingColumnInitialVelocity ![X 0, X 1, x₃] 2) 0 (X 2) := by
    unfold twistingColumnInitialVelocity
    simpa using hasDerivAt_const (X 2) (0 : ℝ)
  rw [hd1.deriv, hd2.deriv, hd3.deriv]
  ring

/-- Pointwise kinetic energy density `(ρ₀ / 2) ‖V₀(X)‖²` of the twisting column initial state. -/
noncomputable def twistingColumnKineticEnergyDensity (ρ₀ : ℝ) (X : Fin 3 → ℝ) : ℝ :=
  (ρ₀ / 2) * ∑ i : Fin 3, (twistingColumnInitialVelocity X i) ^ 2

theorem twistingColumnKineticEnergyDensity_eq (ρ₀ : ℝ) (X : Fin 3 → ℝ) :
    twistingColumnKineticEnergyDensity ρ₀ X =
      (ρ₀ / 2) * (1500 ^ 2 * Real.sin ((Real.pi / 12) * X 2) ^ 2 * (X 0 ^ 2 + X 1 ^ 2)) := by
  unfold twistingColumnKineticEnergyDensity twistingColumnInitialVelocity
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

end Papers.arxiv_2502_14284
