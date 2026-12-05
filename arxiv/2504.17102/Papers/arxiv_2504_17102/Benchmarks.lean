module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyu Li, Xiangru Zhong, Bin Hu, Huan Zhang,
"Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems",
arXiv:2504.17102 (v1), https://arxiv.org/abs/2504.17102. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17102.LyapunovVerification
public import Papers.arxiv_2504_17102.NonsmoothContraction

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discrete-Time Benchmark Systems and Certified Contraction Regions (`arXiv:2504.17102`)

Formalizes the four explicit-Euler discrete-time nonlinear benchmark dynamical systems and provides
complete, machine-checked end-to-end Lyapunov and Riemannian contraction certifications for both a
smooth nonlinear autonomous benchmark and a genuinely non-smooth ReLU neural-network-controlled
benchmark with a state-dependent ReLU neural Gram contraction metric from Haoyu Li, Xiangru Zhong,
Bin Hu, and Huan Zhang, *Neural Contraction Metrics with Formal Guarantees for Discrete-Time
Nonlinear Dynamical Systems* (`arXiv:2504.17102v1`,
`sections/experiments.tex`):

1. **Explicit-Euler benchmark dynamical systems**: generic explicit-Euler discretization
   `eulerStep`, reverse Van der Pol system (`vanDerPolODE`, `vanDerPolEuler`), cubic polynomial
   system (`polynomialSystemODE`, `polynomialSystemEuler`), two-machine power system
   (`twoMachinePowerODE`, `twoMachinePowerEuler`), and torque-controlled inverted pendulum
   (`invertedPendulumODE`, `invertedPendulumEuler`), with equilibrium and smoothness properties.
2. **End-to-end certification of the cubic polynomial Euler system**: at step size `h = 1 / 20` on
   `ℬ = [-4, 4]²`, certification of `lyapunovBoxCondition`, equilibrium Lyapunov stability and
   exponential attraction, `contractionBoxCondition`, and global Riemannian contraction
   `IsContractionMetric` / `IsContractingOn` on the certified invariant sublevel set.
3. **End-to-end certification of the non-smooth ReLU `ANN`-controlled inverted pendulum**: at step
   size `h = 1 / 20` with physical parameters `(β, m, l, g) = (1, 1, 1, 10)` on `ℬ = [-1, 1]²`,
   closed in state feedback with a concrete 2-layer ReLU `NeuralNetwork.ANN` controller
   `pendulumControllerANN` and certified using a genuinely state-dependent, non-constant 2-layer
   ReLU `NeuralNetwork.ANN` Gram metric `pendulumGramMetric`:
   - proof of non-differentiability of `pendulumClosedLoop` at the origin
     (`not_differentiableAt_pendulumClosedLoop_zero`), ruling out smooth Jacobian criteria at `0`;
   - proof of `lyapunovBoxCondition`, Lyapunov stability, and exponential attraction;
   - proof that `pendulumGramMetric` is non-constant on `pendulumSublevel`
     (`exists_ne_pendulumGramMetric_on_sublevel`);
   - proof of `contractionBoxCondition`, scalar `violationLoss` nonpositivity, and global
     Riemannian contraction `IsContractionMetric` / `IsContractingOn` via the derivative-free
     non-smooth contraction framework.

## Main declarations

- **Explicit-Euler benchmark systems**: `Papers.arxiv_2504_17102.eulerStep`,
  `Papers.arxiv_2504_17102.eulerStep_def`, `Papers.arxiv_2504_17102.eulerStep_apply`,
  `Papers.arxiv_2504_17102.vanDerPolODE`, `Papers.arxiv_2504_17102.vanDerPolODE_def`,
  `Papers.arxiv_2504_17102.vanDerPolODE_apply`, `Papers.arxiv_2504_17102.vanDerPolEuler`,
  `Papers.arxiv_2504_17102.vanDerPolEuler_def`, `Papers.arxiv_2504_17102.vanDerPolEuler_apply`,
  `Papers.arxiv_2504_17102.vanDerPolEuler_zero`,
  `Papers.arxiv_2504_17102.contDiff_vanDerPolEuler`,
  `Papers.arxiv_2504_17102.polynomialSystemODE`,
  `Papers.arxiv_2504_17102.polynomialSystemODE_def`,
  `Papers.arxiv_2504_17102.polynomialSystemODE_apply`,
  `Papers.arxiv_2504_17102.polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.polynomialSystemEuler_def`,
  `Papers.arxiv_2504_17102.polynomialSystemEuler_apply`,
  `Papers.arxiv_2504_17102.polynomialSystemEuler_zero`,
  `Papers.arxiv_2504_17102.contDiff_polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.twoMachinePowerODE`,
  `Papers.arxiv_2504_17102.twoMachinePowerODE_def`,
  `Papers.arxiv_2504_17102.twoMachinePowerODE_apply`,
  `Papers.arxiv_2504_17102.twoMachinePowerEuler`,
  `Papers.arxiv_2504_17102.twoMachinePowerEuler_def`,
  `Papers.arxiv_2504_17102.twoMachinePowerEuler_apply`,
  `Papers.arxiv_2504_17102.twoMachinePowerEuler_zero`,
  `Papers.arxiv_2504_17102.contDiff_twoMachinePowerEuler`,
  `Papers.arxiv_2504_17102.invertedPendulumODE`,
  `Papers.arxiv_2504_17102.invertedPendulumODE_def`,
  `Papers.arxiv_2504_17102.invertedPendulumODE_apply`,
  `Papers.arxiv_2504_17102.invertedPendulumEuler`,
  `Papers.arxiv_2504_17102.invertedPendulumEuler_def`,
  `Papers.arxiv_2504_17102.invertedPendulumEuler_apply`,
  `Papers.arxiv_2504_17102.invertedPendulumEuler_zero`.
- **Cubic polynomial Euler certification**: `Papers.arxiv_2504_17102.polynomialBox`,
  `Papers.arxiv_2504_17102.polynomialMetricMatrix`, `Papers.arxiv_2504_17102.polynomialLyapunov`,
  `Papers.arxiv_2504_17102.lyapunovBoxCondition_polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.lyapunovStable_and_expAttraction_polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.contractionBoxCondition_polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.isContractionMetric_polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.isContractingOn_polynomialSystemEuler`.
- **Non-smooth ReLU `ANN`-controlled inverted pendulum certification**:
  `Papers.arxiv_2504_17102.pendulumControllerANN`,
  `Papers.arxiv_2504_17102.realizeEuclidScalar_pendulumControllerANN`,
  `Papers.arxiv_2504_17102.pendulumClosedLoop`,
  `Papers.arxiv_2504_17102.not_differentiableAt_pendulumClosedLoop_zero`,
  `Papers.arxiv_2504_17102.pendulumMetricANN`,
  `Papers.arxiv_2504_17102.annMatrix_pendulumMetricANN`,
  `Papers.arxiv_2504_17102.pendulumGramMetric`, `Papers.arxiv_2504_17102.pendulumBox`,
  `Papers.arxiv_2504_17102.pendulumLyapunov`, `Papers.arxiv_2504_17102.pendulumSublevel`,
  `Papers.arxiv_2504_17102.lyapunovBoxCondition_pendulumClosedLoop`,
  `Papers.arxiv_2504_17102.lyapunovStable_and_expAttraction_pendulumClosedLoop`,
  `Papers.arxiv_2504_17102.exists_ne_pendulumGramMetric_on_sublevel`,
  `Papers.arxiv_2504_17102.contractionBoxCondition_pendulumClosedLoop`,
  `Papers.arxiv_2504_17102.violationLoss_pendulumClosedLoop_nonpos`,
  `Papers.arxiv_2504_17102.isContractionMetric_pendulumClosedLoop`,
  `Papers.arxiv_2504_17102.isContractingOn_pendulumClosedLoop`.

## Source correspondence

In `sections/experiments.tex` (`arXiv:2504.17102v1`):
- Line 1 (explicit Euler discretization $x_{t+1} = x_t + h F(x_t)$ with step size $h = 0.05$):
  `Papers.arxiv_2504_17102.eulerStep`.
- Lines 59--65 (reverse Van der Pol equation): `Papers.arxiv_2504_17102.vanDerPolODE`,
  `Papers.arxiv_2504_17102.vanDerPolEuler`, `Papers.arxiv_2504_17102.vanDerPolEuler_zero`,
  `Papers.arxiv_2504_17102.contDiff_vanDerPolEuler`.
- Lines 89--96 (cubic polynomial system on $\mathcal{B} = [-4, 4]^2$ at $h = 0.05$):
  `Papers.arxiv_2504_17102.polynomialSystemODE`,
  `Papers.arxiv_2504_17102.polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.polynomialSystemEuler_zero`,
  `Papers.arxiv_2504_17102.contDiff_polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.polynomialBox`, `Papers.arxiv_2504_17102.polynomialMetricMatrix`,
  `Papers.arxiv_2504_17102.polynomialLyapunov`,
  `Papers.arxiv_2504_17102.lyapunovBoxCondition_polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.lyapunovStable_and_expAttraction_polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.contractionBoxCondition_polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.isContractionMetric_polynomialSystemEuler`,
  `Papers.arxiv_2504_17102.isContractingOn_polynomialSystemEuler`.
- Lines 98--105 (two-machine power system): `Papers.arxiv_2504_17102.twoMachinePowerODE`,
  `Papers.arxiv_2504_17102.twoMachinePowerEuler`,
  `Papers.arxiv_2504_17102.twoMachinePowerEuler_zero`,
  `Papers.arxiv_2504_17102.contDiff_twoMachinePowerEuler`.
- Lines 266--272 (non-smooth neural-network-controlled inverted pendulum at $h = 0.05$):
  `Papers.arxiv_2504_17102.invertedPendulumODE`,
  `Papers.arxiv_2504_17102.invertedPendulumEuler`,
  `Papers.arxiv_2504_17102.invertedPendulumEuler_zero`,
  `Papers.arxiv_2504_17102.pendulumControllerANN`,
  `Papers.arxiv_2504_17102.pendulumClosedLoop`,
  `Papers.arxiv_2504_17102.not_differentiableAt_pendulumClosedLoop_zero`,
  `Papers.arxiv_2504_17102.pendulumMetricANN`, `Papers.arxiv_2504_17102.pendulumGramMetric`,
  `Papers.arxiv_2504_17102.pendulumBox`, `Papers.arxiv_2504_17102.pendulumLyapunov`,
  `Papers.arxiv_2504_17102.pendulumSublevel`,
  `Papers.arxiv_2504_17102.lyapunovBoxCondition_pendulumClosedLoop`,
  `Papers.arxiv_2504_17102.lyapunovStable_and_expAttraction_pendulumClosedLoop`,
  `Papers.arxiv_2504_17102.exists_ne_pendulumGramMetric_on_sublevel`,
  `Papers.arxiv_2504_17102.contractionBoxCondition_pendulumClosedLoop`,
  `Papers.arxiv_2504_17102.violationLoss_pendulumClosedLoop_nonpos`,
  `Papers.arxiv_2504_17102.isContractionMetric_pendulumClosedLoop`,
  `Papers.arxiv_2504_17102.isContractingOn_pendulumClosedLoop`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2504_17102

/-! ### Explicit-Euler benchmark dynamical systems -/

section BenchmarkSystems

/-- Explicit Euler one-step discretization `x ↦ x + h • F x` of an autonomous vector field `F`
on `EuclideanSpace ℝ (Fin n)` with step size `h`. -/
def eulerStep {n : ℕ} (h : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + h • F x

/-- Curried definitional characterization of `Dynamics.eulerStep`. -/
theorem eulerStep_def {n : ℕ} (h : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    eulerStep h F = fun x ↦ x + h • F x := rfl

@[simp, grind =]
lemma eulerStep_apply {n : ℕ} (h : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    eulerStep h F x = x + h • F x := rfl

private lemma contDiff_eulerStep {n : ℕ} (h : ℝ) {m : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ m F) :
    ContDiff ℝ m (eulerStep h F) := by
  rw [eulerStep_def]
  exact contDiff_id.add (hF.const_smul h)

private lemma contDiff_coord {m : WithTop ℕ∞} (i : Fin 2) :
    ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_toLp_pair {m : WithTop ℕ∞}
    {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : ContDiff ℝ m f₀) (hf₁ : ContDiff ℝ m f₁) :
    ContDiff ℝ m (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) := by
  have heq : (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) =
      fun x ↦ f₀ x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        f₁ x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext x i
    fin_cases i <;> simp
  rw [heq]
  exact (hf₀.smul contDiff_const).add (hf₁.smul contDiff_const)

/-- Continuous-time reverse Van der Pol vector field
`x ↦ (-x₁, x₀ - μ (1 - x₀²) x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def vanDerPolODE (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, x 0 - μ * (1 - (x 0) ^ 2) * x 1]

/-- Curried definitional characterization of `Dynamics.vanDerPolODE`. -/
theorem vanDerPolODE_def (μ : ℝ) :
    vanDerPolODE μ = fun x ↦ WithLp.toLp 2 ![-x 1, x 0 - μ * (1 - (x 0) ^ 2) * x 1] := rfl

@[simp, grind =]
lemma vanDerPolODE_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    vanDerPolODE μ x i = (![-x 1, x 0 - μ * (1 - (x 0) ^ 2) * x 1] : Fin 2 → ℝ) i := rfl

@[simp]
lemma vanDerPolODE_zero (μ : ℝ) : vanDerPolODE μ 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Explicit-Euler discretization `eulerStep h (vanDerPolODE μ)` of the reverse Van der Pol
system with parameter `μ` and step size `h`. -/
def vanDerPolEuler (μ h : ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  eulerStep h (vanDerPolODE μ)

/-- Definitional characterization of `Dynamics.vanDerPolEuler`. -/
theorem vanDerPolEuler_def (μ h : ℝ) :
    vanDerPolEuler μ h = eulerStep h (vanDerPolODE μ) := rfl

@[simp, grind =]
lemma vanDerPolEuler_apply (μ h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    vanDerPolEuler μ h x i = x i + h * vanDerPolODE μ x i := rfl

/-- The origin is an equilibrium of `Dynamics.vanDerPolEuler μ h`. -/
@[simp]
theorem vanDerPolEuler_zero (μ h : ℝ) : vanDerPolEuler μ h 0 = 0 := by
  rw [vanDerPolEuler_def, eulerStep_apply, vanDerPolODE_zero, smul_zero, add_zero]

/-- Smoothness (`C^m` for every `m`) of `Dynamics.vanDerPolEuler μ h`. -/
theorem contDiff_vanDerPolEuler (μ h : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (vanDerPolEuler μ h) := by
  rw [vanDerPolEuler_def, vanDerPolODE_def]
  exact contDiff_eulerStep h (contDiff_toLp_pair (contDiff_coord 1).neg
    ((contDiff_coord 0).sub ((contDiff_const.mul
      (contDiff_const.sub ((contDiff_coord 0).pow 2))).mul (contDiff_coord 1))))

/-- Continuous-time cubic polynomial vector field
`x ↦ (x₁, -2 x₀ + (1 / 3) x₀³ - x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def polynomialSystemODE (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -2 * x 0 + (1 / 3 : ℝ) * (x 0) ^ 3 - x 1]

/-- Curried definitional characterization of `Dynamics.polynomialSystemODE`. -/
theorem polynomialSystemODE_def :
    polynomialSystemODE =
      fun x ↦ WithLp.toLp 2 ![x 1, -2 * x 0 + (1 / 3 : ℝ) * (x 0) ^ 3 - x 1] := rfl

@[simp, grind =]
lemma polynomialSystemODE_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    polynomialSystemODE x i =
      (![x 1, -2 * x 0 + (1 / 3 : ℝ) * (x 0) ^ 3 - x 1] : Fin 2 → ℝ) i := rfl

@[simp]
lemma polynomialSystemODE_zero : polynomialSystemODE 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Explicit-Euler discretization `eulerStep h polynomialSystemODE` of the cubic polynomial
system with step size `h`. -/
def polynomialSystemEuler (h : ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  eulerStep h polynomialSystemODE

/-- Definitional characterization of `Dynamics.polynomialSystemEuler`. -/
theorem polynomialSystemEuler_def (h : ℝ) :
    polynomialSystemEuler h = eulerStep h polynomialSystemODE := rfl

@[simp, grind =]
lemma polynomialSystemEuler_apply (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    polynomialSystemEuler h x i = x i + h * polynomialSystemODE x i := rfl

/-- The origin is an equilibrium of `Dynamics.polynomialSystemEuler h`. -/
@[simp]
theorem polynomialSystemEuler_zero (h : ℝ) : polynomialSystemEuler h 0 = 0 := by
  rw [polynomialSystemEuler_def, eulerStep_apply, polynomialSystemODE_zero, smul_zero, add_zero]

/-- Smoothness (`C^m` for every `m`) of `Dynamics.polynomialSystemEuler h`. -/
theorem contDiff_polynomialSystemEuler (h : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (polynomialSystemEuler h) := by
  rw [polynomialSystemEuler_def, polynomialSystemODE_def]
  exact contDiff_eulerStep h (contDiff_toLp_pair (contDiff_coord 1)
    (((contDiff_const.mul (contDiff_coord 0)).add
      (contDiff_const.mul ((contDiff_coord 0).pow 3))).sub (contDiff_coord 1)))

/-- Continuous-time two-machine power system vector field
`x ↦ (x₁, -(1 / 2) x₁ - (sin (x₀ + δ) - sin δ))` on `EuclideanSpace ℝ (Fin 2)`. -/
def twoMachinePowerODE (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -(1 / 2 : ℝ) * x 1 - (Real.sin (x 0 + δ) - Real.sin δ)]

/-- Curried definitional characterization of `Dynamics.twoMachinePowerODE`. -/
theorem twoMachinePowerODE_def (δ : ℝ) :
    twoMachinePowerODE δ =
      fun x ↦ WithLp.toLp 2 ![x 1, -(1 / 2 : ℝ) * x 1 - (Real.sin (x 0 + δ) - Real.sin δ)] := rfl

@[simp, grind =]
lemma twoMachinePowerODE_apply (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    twoMachinePowerODE δ x i =
      (![x 1, -(1 / 2 : ℝ) * x 1 - (Real.sin (x 0 + δ) - Real.sin δ)] : Fin 2 → ℝ) i := rfl

@[simp]
lemma twoMachinePowerODE_zero (δ : ℝ) : twoMachinePowerODE δ 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Explicit-Euler discretization `eulerStep h (twoMachinePowerODE δ)` of the two-machine power
system with equilibrium angle `δ` and step size `h`. -/
def twoMachinePowerEuler (δ h : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  eulerStep h (twoMachinePowerODE δ)

/-- Definitional characterization of `Dynamics.twoMachinePowerEuler`. -/
theorem twoMachinePowerEuler_def (δ h : ℝ) :
    twoMachinePowerEuler δ h = eulerStep h (twoMachinePowerODE δ) := rfl

@[simp, grind =]
lemma twoMachinePowerEuler_apply (δ h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    twoMachinePowerEuler δ h x i = x i + h * twoMachinePowerODE δ x i := rfl

/-- The origin is an equilibrium of `Dynamics.twoMachinePowerEuler δ h`. -/
@[simp]
theorem twoMachinePowerEuler_zero (δ h : ℝ) : twoMachinePowerEuler δ h 0 = 0 := by
  rw [twoMachinePowerEuler_def, eulerStep_apply, twoMachinePowerODE_zero, smul_zero, add_zero]

/-- Smoothness (`C^m` for every `m`) of `Dynamics.twoMachinePowerEuler δ h`. -/
theorem contDiff_twoMachinePowerEuler (δ h : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (twoMachinePowerEuler δ h) := by
  rw [twoMachinePowerEuler_def, twoMachinePowerODE_def]
  exact contDiff_eulerStep h (contDiff_toLp_pair (contDiff_coord 1)
    ((contDiff_const.mul (contDiff_coord 1)).sub
      ((Real.contDiff_sin.comp ((contDiff_coord 0).add contDiff_const)).sub contDiff_const)))

/-- Continuous-time torque-controlled inverted pendulum vector field
`x ↦ (x₁, -(β / (m l²)) x₁ + (g / l) sin x₀ + u / (m l²))` on `EuclideanSpace ℝ (Fin 2)`. -/
def invertedPendulumODE (β m l g : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -(β / (m * l ^ 2)) * x 1 + (g / l) * Real.sin (x 0) + u / (m * l ^ 2)]

/-- Curried definitional characterization of `Dynamics.invertedPendulumODE`. -/
theorem invertedPendulumODE_def (β m l g : ℝ) :
    invertedPendulumODE β m l g =
      fun x u ↦ WithLp.toLp 2
        ![x 1, -(β / (m * l ^ 2)) * x 1 + (g / l) * Real.sin (x 0) + u / (m * l ^ 2)] := rfl

@[simp, grind =]
lemma invertedPendulumODE_apply (β m l g : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : Fin 2) :
    invertedPendulumODE β m l g x u i =
      (![x 1, -(β / (m * l ^ 2)) * x 1 + (g / l) * Real.sin (x 0) + u / (m * l ^ 2)] :
        Fin 2 → ℝ) i := rfl

@[simp]
lemma invertedPendulumODE_zero (β m l g : ℝ) : invertedPendulumODE β m l g 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Explicit-Euler discretization `(x, u) ↦ x + h • invertedPendulumODE β m l g x u` of the
controlled inverted pendulum with step size `h`. -/
def invertedPendulumEuler (β m l g h : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x + h • invertedPendulumODE β m l g x u

/-- Curried definitional characterization of `Dynamics.invertedPendulumEuler`. -/
theorem invertedPendulumEuler_def (β m l g h : ℝ) :
    invertedPendulumEuler β m l g h = fun x u ↦ x + h • invertedPendulumODE β m l g x u := rfl

@[simp, grind =]
lemma invertedPendulumEuler_apply (β m l g h : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : Fin 2) :
    invertedPendulumEuler β m l g h x u i = x i + h * invertedPendulumODE β m l g x u i := rfl

/-- Zero state and zero control torque form an equilibrium of `Dynamics.invertedPendulumEuler`. -/
@[simp]
theorem invertedPendulumEuler_zero (β m l g h : ℝ) :
    invertedPendulumEuler β m l g h 0 0 = 0 := by
  rw [invertedPendulumEuler_def]
  simp

end BenchmarkSystems

/-! ### Shared box and quadratic-sublevel geometry helpers -/

section SublevelHelpers

private lemma zero_mem_interior_box {R : ℝ} (hR : 0 < R) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior {x | ∀ i : Fin 2, x i ∈ Set.Icc (-R) R} := by
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hR) fun y hy i ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hyi : |y i| < R := (PiLp.norm_apply_le y i).trans_lt hy
  rw [abs_lt] at hyi
  exact ⟨hyi.1.le, hyi.2.le⟩

private lemma isBounded_box {R : ℝ} (hR : 0 ≤ R) :
    Bornology.IsBounded ({x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (-R) R}) := by
  refine (isCompact_infBall (0 : EuclideanSpace ℝ (Fin 2)) R).isBounded.subset fun x hx ↦ ?_
  rw [mem_infBall_iff_forall_abs_le hR]
  intro i
  simpa only [PiLp.zero_apply, sub_zero, abs_le] using Set.mem_Icc.mp (hx i)

private lemma continuous_quadForm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadForm P) := by
  have hfn : quadForm P = fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, x i * ∑ j : Fin n, P i j * x j := by
    ext x
    simp [quadForm_def, dotProduct, Matrix.mulVec]
  rw [hfn]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (PiLp.continuous_apply 2 _ i).mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (PiLp.continuous_apply 2 _ j))

private lemma isOpen_and_convex_of_quadForm_sublevel {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ∀ x, V x = quadForm P x)
    {ρV : ℝ} {ℬ : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : {x | V x < ρV} ⊆ ℬ) :
    IsOpen (certifiedSublevel V ρV ℬ) ∧ Convex ℝ (certifiedSublevel V ρV ℬ) := by
  have heq : certifiedSublevel V ρV ℬ = {x | quadForm P x < ρV} := by
    rw [certifiedSublevel_def, Set.inter_eq_left.mpr hsub]
    ext x
    simp [hV x]
  rw [heq]
  refine ⟨isOpen_Iio.preimage (continuous_quadForm P), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hρV : 0 < ρV := (quadForm_nonneg_of_posSemidef hP x).trans_lt hx
  have hnx : matrixNorm P x < √ρV := by
    rw [matrixNorm_def]
    exact Real.sqrt_lt_sqrt (quadForm_nonneg_of_posSemidef hP x) hx
  have hny : matrixNorm P y < √ρV := by
    rw [matrixNorm_def]
    exact Real.sqrt_lt_sqrt (quadForm_nonneg_of_posSemidef hP y) hy
  have hcomb : matrixNorm P (a • x + b • y) < √ρV := by
    calc
      matrixNorm P (a • x + b • y)
        ≤ matrixNorm P (a • x) + matrixNorm P (b • y) := matrixNorm_add_le hP _ _
      _ = a * matrixNorm P x + b * matrixNorm P y := by
          rw [matrixNorm_smul, matrixNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < √ρV := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_add] at hab
            subst hab
            simpa using hny
          · have h1 : a * matrixNorm P x < a * √ρV := mul_lt_mul_of_pos_left hnx ha_pos
            have h2 : b * matrixNorm P y ≤ b * √ρV := mul_le_mul_of_nonneg_left hny.le hb
            have h3 : a * √ρV + b * √ρV = √ρV := by
              rw [← add_mul, hab, one_mul]
            linarith
  have hsq : matrixNorm P (a • x + b • y) ^ 2 < √ρV ^ 2 :=
    sq_lt_sq.mpr (by
      rw [abs_of_nonneg (matrixNorm_nonneg P _), abs_of_pos (Real.sqrt_pos.mpr hρV)]
      exact hcomb)
  rwa [matrixNorm_sq_of_posSemidef hP, Real.sq_sqrt hρV.le] at hsq

end SublevelHelpers

/-! ### End-to-end certification 1: cubic polynomial Euler system -/

section PolynomialCertification

/-- Compact box domain `ℬ = [-4, 4]²` for the cubic polynomial benchmark system. -/
def polynomialBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (-4 : ℝ) 4}

/-- Definitional characterization of `Dynamics.polynomialBox`. -/
theorem polynomialBox_def :
    polynomialBox = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (-4 : ℝ) 4} := rfl

@[simp, grind =]
lemma mem_polynomialBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ polynomialBox ↔ ∀ i : Fin 2, x i ∈ Set.Icc (-4 : ℝ) 4 := Iff.rfl

/-- Symmetric positive-definite `2 × 2` matrix `P = [[5, 1], [1, 2]]` serving as both quadratic
Lyapunov matrix and constant Riemannian metric for `polynomialSystemEuler (1 / 20)`. -/
def polynomialMetricMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(5 : ℝ), 1], ![1, 2]]

/-- Definitional characterization of `Dynamics.polynomialMetricMatrix`. -/
theorem polynomialMetricMatrix_def :
    polynomialMetricMatrix = Matrix.of ![![(5 : ℝ), 1], ![1, 2]] := rfl

/-- Quadratic Lyapunov function `V(x) = xᵀ P x = 5 x₀² + 2 x₀ x₁ + 2 x₁²` for the cubic polynomial
Euler system. -/
def polynomialLyapunov (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quadForm polynomialMetricMatrix x

/-- Curried definitional characterization of `Dynamics.polynomialLyapunov`. -/
theorem polynomialLyapunov_def :
    polynomialLyapunov = quadForm polynomialMetricMatrix := rfl

@[simp, grind =]
lemma polynomialLyapunov_apply (x : EuclideanSpace ℝ (Fin 2)) :
    polynomialLyapunov x = 5 * (x 0) ^ 2 + 2 * x 0 * x 1 + 2 * (x 1) ^ 2 := by
  rw [polynomialLyapunov_def, quadForm_def, polynomialMetricMatrix_def]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma posSemidef_polynomialMetricMatrix_sub_one :
    (polynomialMetricMatrix - (1 : ℝ) • 1).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ?_) fun v ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [polynomialMetricMatrix_def]
  · rw [star_trivial]
    have heq : v ⬝ᵥ ((polynomialMetricMatrix - (1 : ℝ) • 1) *ᵥ v) =
        3 * (v 0) ^ 2 + (v 0 + v 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, polynomialMetricMatrix_def,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        Fin.isValue, ↓reduceIte, Fin.reduceEq]
      ring
    rw [heq]
    positivity

private lemma posDef_polynomialMetricMatrix : polynomialMetricMatrix.PosDef :=
  posDef_of_pos_of_posSemidef_sub zero_lt_one posSemidef_polynomialMetricMatrix_sub_one

private lemma polynomial_coord_bounds_of_lt {x : EuclideanSpace ℝ (Fin 2)}
    (hx : polynomialLyapunov x < 1 / 2) :
    (x 0) ^ 2 < 1 / 9 ∧ |x 0| < 1 / 3 ∧ |x 1| < 1 := by
  rw [polynomialLyapunov_apply] at hx
  have hx0_sq : (x 0) ^ 2 < 1 / 9 := by nlinarith [sq_nonneg (x 0 + 2 * x 1)]
  have hx0_sq' : (x 0) ^ 2 < (1 / 3 : ℝ) ^ 2 := by linarith
  have hx1_sq : (x 1) ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0 + x 1 / 5)]
  exact ⟨hx0_sq,
    by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] using sq_lt_sq.mp hx0_sq',
    by simpa only [abs_of_pos zero_lt_one] using sq_lt_sq.mp hx1_sq⟩

private lemma polynomial_linearized_quad_le {u v s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 9) :
    5 * (u + (1 / 20 : ℝ) * v) ^ 2 +
      2 * (u + (1 / 20 : ℝ) * v) * (-(1 / 20 : ℝ) * (2 - s) * u + (19 / 20 : ℝ) * v) +
      2 * (-(1 / 20 : ℝ) * (2 - s) * u + (19 / 20 : ℝ) * v) ^ 2 ≤
        (99 / 100 : ℝ) ^ 2 * (5 * u ^ 2 + 2 * u * v + 2 * v ^ 2) := by
  set c₀ : ℝ := 161 / 2000 - (2 / 25) * s - (1 / 200) * s ^ 2 with hc₀_def
  set c₁ : ℝ := -249 / 5000 - (39 / 200) * s with hc₁_def
  have hc₀ : 7 / 100 ≤ c₀ := by nlinarith [hc₀_def]
  have hc₁_low : -1 / 10 ≤ c₁ := by linarith [hc₁_def]
  have hc₁_high : c₁ ≤ 0 := by linarith [hc₁_def]
  have hc₁_sq : c₁ ^ 2 ≤ 1 / 100 := by nlinarith
  have hid :
      (99 / 100 : ℝ) ^ 2 * (5 * u ^ 2 + 2 * u * v + 2 * v ^ 2) -
        (5 * (u + (1 / 20 : ℝ) * v) ^ 2 +
          2 * (u + (1 / 20 : ℝ) * v) * (-(1 / 20 : ℝ) * (2 - s) * u + (19 / 20 : ℝ) * v) +
          2 * (-(1 / 20 : ℝ) * (2 - s) * u + (19 / 20 : ℝ) * v) ^ 2) =
        c₀ * u ^ 2 + c₁ * u * v + (477 / 10000 : ℝ) * v ^ 2 := by
    rw [hc₀_def, hc₁_def]
    ring
  have hsos :
      4 * (477 / 10000 : ℝ) * (c₀ * u ^ 2 + c₁ * u * v + (477 / 10000 : ℝ) * v ^ 2) =
        ((477 / 5000 : ℝ) * v + c₁ * u) ^ 2 +
          (4 * (477 / 10000 : ℝ) * c₀ - c₁ ^ 2) * u ^ 2 := by
    ring
  have hpos :
      0 ≤ 4 * (477 / 10000 : ℝ) *
        (c₀ * u ^ 2 + c₁ * u * v + (477 / 10000 : ℝ) * v ^ 2) := by
    rw [hsos]
    nlinarith [sq_nonneg ((477 / 5000 : ℝ) * v + c₁ * u), sq_nonneg u]
  nlinarith

/-- Box-restricted discrete Lyapunov condition for `polynomialSystemEuler (1 / 20)` on
`polynomialBox = [-4, 4]²` with quadratic Lyapunov function `polynomialLyapunov`, decay parameter
`κ = 1 / 100`, and sublevel threshold `ρV = 1 / 2`. -/
theorem lyapunovBoxCondition_polynomialSystemEuler :
    lyapunovBoxCondition polynomialLyapunov (1 / 100) (1 / 2)
      (polynomialSystemEuler (1 / 20)) polynomialBox := by
  rw [lyapunovBoxCondition_iff]
  intro x _hxB
  rcases le_or_gt (1 / 2 : ℝ) (polynomialLyapunov x) with hge | hlt
  · exact Or.inr hge
  · left
    obtain ⟨hx0_sq, hx0_abs, hx1_abs⟩ := polynomial_coord_bounds_of_lt hlt
    rw [abs_lt] at hx0_abs hx1_abs
    set s : ℝ := (1 / 3 : ℝ) * (x 0) ^ 2 with hs_def
    have hs₀ : 0 ≤ s := by positivity
    have hs₁ : s ≤ 1 / 9 := by linarith [hs_def]
    have hf0 : polynomialSystemEuler (1 / 20) x 0 = x 0 + (1 / 20 : ℝ) * x 1 := by simp
    have hf1 : polynomialSystemEuler (1 / 20) x 1 =
        -(1 / 20 : ℝ) * (2 - s) * x 0 + (19 / 20 : ℝ) * x 1 := by
      simp only [polynomialSystemEuler_apply, polynomialSystemODE_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hs_def]
      ring
    refine ⟨?_, ?_⟩
    · rw [lyapunovDiff_apply, polynomialLyapunov_apply, hf0, hf1]
      have hquad := polynomial_linearized_quad_le (u := x 0) (v := x 1) hs₀ hs₁
      have hVx_nonneg : 0 ≤ 5 * (x 0) ^ 2 + 2 * x 0 * x 1 + 2 * (x 1) ^ 2 := by
        nlinarith [sq_nonneg (x 0 + x 1)]
      rw [polynomialLyapunov_apply]
      nlinarith
    · rw [mem_polynomialBox_iff]
      intro i
      fin_cases i
      · change polynomialSystemEuler (1 / 20) x 0 ∈ Set.Icc (-4 : ℝ) 4
        rw [hf0, Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
      · change polynomialSystemEuler (1 / 20) x 1 ∈ Set.Icc (-4 : ℝ) 4
        rw [hf1, Set.mem_Icc]
        exact ⟨by nlinarith, by nlinarith⟩

/-- Equilibrium invariance, sublevel forward invariance, Lyapunov stability at `0`, and exponential
attraction on `certifiedSublevel polynomialLyapunov (1 / 2) polynomialBox` for
`polynomialSystemEuler (1 / 20)`. -/
theorem lyapunovStable_and_expAttraction_polynomialSystemEuler :
    polynomialSystemEuler (1 / 20) 0 = 0 ∧
    Set.MapsTo (polynomialSystemEuler (1 / 20))
      (certifiedSublevel polynomialLyapunov (1 / 2) polynomialBox)
      (certifiedSublevel polynomialLyapunov (1 / 2) polynomialBox) ∧
    IsLyapunovStableAt (polynomialSystemEuler (1 / 20)) 0 ∧
    ∃ C > 0, ∃ γ ∈ Set.Ico (0 : ℝ) 1,
      ∀ x₀ ∈ certifiedSublevel polynomialLyapunov (1 / 2) polynomialBox, ∀ k : ℕ,
        trajectory (polynomialSystemEuler (1 / 20)) k x₀ ∈
          certifiedSublevel polynomialLyapunov (1 / 2) polynomialBox ∧
        ‖trajectory (polynomialSystemEuler (1 / 20)) k x₀‖ ≤ C * γ ^ k * ‖x₀‖ := by
  have hint : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior polynomialBox := by
    rw [polynomialBox_def]
    exact zero_mem_interior_box (by norm_num : (0 : ℝ) < 4)
  have hsand : ∀ x ∈ polynomialBox,
      (1 : ℝ) * ‖x - 0‖ ^ 2 ≤ polynomialLyapunov x ∧
        polynomialLyapunov x ≤ (6 : ℝ) * ‖x - 0‖ ^ 2 := by
    intro x _
    rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, polynomialLyapunov_apply]
    exact ⟨by nlinarith [sq_nonneg (x 0 + x 1)], by nlinarith [sq_nonneg (x 0 - x 1)]⟩
  have hmain := lyapunovStable_and_expAttraction_of_lyapunovBoxCondition
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (0 : ℝ) < 1 / 2) hint
    zero_lt_one (by norm_num : (0 : ℝ) < 6) hsand
    lyapunovBoxCondition_polynomialSystemEuler
  simpa only [sub_zero] using hmain

/-- Derivative-free contraction box condition for `polynomialSystemEuler (1 / 20)` on
`polynomialBox = [-4, 4]²` with constant metric `polynomialMetricMatrix`, sublevel threshold
`ρV = 1 / 2`, contraction rate `ρ = 99 / 100`, and perturbation radius `ε = 1 / 10`. -/
theorem contractionBoxCondition_polynomialSystemEuler :
    contractionBoxCondition (polynomialSystemEuler (1 / 20)) (fun _ ↦ polynomialMetricMatrix)
      polynomialLyapunov (1 / 2) (99 / 100) (1 / 10) polynomialBox := by
  rw [contractionBoxCondition_iff]
  intro x _hxB δ _hδ
  rcases le_or_gt (1 / 2 : ℝ) (polynomialLyapunov x) with hx_ge | hx_lt
  · exact Or.inr (Or.inr (Or.inl hx_ge))
  · rcases le_or_gt (1 / 2 : ℝ) (polynomialLyapunov (x + δ)) with hxd_ge | hxd_lt
    · exact Or.inr (Or.inr (Or.inr hxd_ge))
    · left
      obtain ⟨hx0_sq, _, _⟩ := polynomial_coord_bounds_of_lt hx_lt
      obtain ⟨hxd0_sq, _, _⟩ := polynomial_coord_bounds_of_lt hxd_lt
      set a : ℝ := x 0 with ha_eq
      set a' : ℝ := (x + δ) 0 with ha'_eq
      set S : ℝ := (1 / 3 : ℝ) * (a ^ 2 + a * a' + a' ^ 2) with hS_def
      have ha_def : a' = a + δ 0 := by simp [ha_eq, ha'_eq]
      have hS₀ : 0 ≤ S := by
        rw [hS_def]
        nlinarith [sq_nonneg (a + a')]
      have hS₁ : S ≤ 1 / 9 := by
        rw [hS_def]
        nlinarith [sq_nonneg (a - a')]
      let f := polynomialSystemEuler (1 / 20)
      have hdiff0 : (f (x + δ) - f x) 0 = δ 0 + (1 / 20 : ℝ) * δ 1 := by
        simp only [f, PiLp.sub_apply, PiLp.add_apply, polynomialSystemEuler_apply,
          polynomialSystemODE_apply, Matrix.cons_val_zero]
        ring
      have hdiff1 : (f (x + δ) - f x) 1 =
          -(1 / 20 : ℝ) * (2 - S) * δ 0 + (19 / 20 : ℝ) * δ 1 := by
        simp only [f, PiLp.sub_apply, PiLp.add_apply, polynomialSystemEuler_apply,
          polynomialSystemODE_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, hS_def]
        rw [ha_def, ha_eq]
        ring
      have hq_sym : quadForm polynomialMetricMatrix (f x - f (x + δ)) =
          polynomialLyapunov (f (x + δ) - f x) := by
        rw [← neg_sub (f (x + δ)) (f x), quadForm_neg, ← polynomialLyapunov_def]
      have hq_δ : quadForm polynomialMetricMatrix δ = polynomialLyapunov δ :=
        congrFun polynomialLyapunov_def.symm δ
      rw [contractionMargin_apply, hq_sym, hq_δ,
        polynomialLyapunov_apply, polynomialLyapunov_apply, hdiff0, hdiff1]
      have hquad := polynomial_linearized_quad_le (u := δ 0) (v := δ 1) hS₀ hS₁
      linarith

/-- Global Riemannian contraction metric certification for `polynomialSystemEuler (1 / 20)` on
`certifiedSublevel polynomialLyapunov (1 / 2) polynomialBox` with rate `ρ = 99 / 100`. -/
theorem isContractionMetric_polynomialSystemEuler :
    IsContractionMetric (polynomialSystemEuler (1 / 20))
      (certifiedSublevel polynomialLyapunov (1 / 2) polynomialBox)
      (riemannianDist (certifiedSublevel polynomialLyapunov (1 / 2) polynomialBox)
        (fun _ ↦ polynomialMetricMatrix))
      (99 / 100) := by
  have hsub : {x | polynomialLyapunov x < 1 / 2} ⊆ polynomialBox := by
    intro x hx
    obtain ⟨_, hx0, hx1⟩ := polynomial_coord_bounds_of_lt hx
    rw [abs_lt] at hx0 hx1
    intro i
    fin_cases i
    · change x 0 ∈ Set.Icc (-4 : ℝ) 4
      exact ⟨by linarith, by linarith⟩
    · change x 1 ∈ Set.Icc (-4 : ℝ) 4
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hopen, hconv⟩ := isOpen_and_convex_of_quadForm_sublevel
    posDef_polynomialMetricMatrix.posSemidef (fun _ ↦ rfl) hsub
  have hinv := lyapunovStable_and_expAttraction_polynomialSystemEuler.2.1
  have hverif := localMetricContraction_of_contractionBoxCondition
    (fun _ _ ↦ posDef_polynomialMetricMatrix.posSemidef) hinv
    (by norm_num : (0 : ℝ) ≤ 99 / 100) contractionBoxCondition_polynomialSystemEuler
  exact isContractionMetric_riemannianDist hopen hconv.isPreconnected hinv
    (contDiff_polynomialSystemEuler (1 / 20) (m := 1)).continuous.continuousOn
    (by norm_num : (0 : ℝ) < 1 / 10) uniformContinuous_const.uniformContinuousOn zero_lt_one
    (fun _ _ ↦ posSemidef_polynomialMetricMatrix_sub_one)
    (by norm_num : (0 : ℝ) < 99 / 100) (by norm_num : (99 / 100 : ℝ) < 1) hverif

/-- `polynomialSystemEuler (1 / 20)` is contracting on
`certifiedSublevel polynomialLyapunov (1 / 2) polynomialBox`. -/
theorem isContractingOn_polynomialSystemEuler :
    IsContractingOn (polynomialSystemEuler (1 / 20))
      (certifiedSublevel polynomialLyapunov (1 / 2) polynomialBox) :=
  isContractionMetric_polynomialSystemEuler.isContractingOn

end PolynomialCertification

/-! ### End-to-end certification 2: non-smooth ReLU `ANN`-controlled inverted pendulum -/

section PendulumCertification

/-- Concrete 2-layer ReLU `NeuralNetwork.ANN` state-feedback controller (`dims = [2, 4, 1]`) for
the inverted pendulum, realizing `x ↦ -12 x₀ - x₁ - (1 / 5) relu(x₀)`. -/
def pendulumControllerANN : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 2 1
    (NeuralNetwork.ANNChain.cons
      { weight := Matrix.of ![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]]
        bias := 0 }
      (NeuralNetwork.ANNChain.single
        { weight := Matrix.of ![![-(61 / 5 : ℝ), 12, -1, 1]]
          bias := 0 }))

@[simp, grind =]
lemma inDim_pendulumControllerANN : pendulumControllerANN.inDim = 2 := rfl

@[simp, grind =]
lemma outDim_pendulumControllerANN : pendulumControllerANN.outDim = 1 := rfl

@[simp, grind =]
lemma length_pendulumControllerANN : pendulumControllerANN.length = 2 := rfl

/-- `pendulumControllerANN` has strictly positive layer dimensions `[2, 4, 1]`. -/
theorem hasPosDims_pendulumControllerANN : pendulumControllerANN.HasPosDims := by
  simp [pendulumControllerANN]

/-- Pointwise evaluation of `pendulumControllerANN` under `NeuralNetwork.relu`:
`x ↦ -12 * x 0 - x 1 - (1 / 5) * NeuralNetwork.relu (x 0)`. -/
@[simp, grind =]
theorem realizeEuclidScalar_pendulumControllerANN (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumControllerANN.realizeEuclidScalar NeuralNetwork.relu rfl rfl x =
      -12 * x 0 - x 1 - (1 / 5 : ℝ) * NeuralNetwork.relu (x 0) := by
  have hstep : pendulumControllerANN.realizeEuclidScalar NeuralNetwork.relu rfl rfl x =
      pendulumControllerANN.realize NeuralNetwork.relu x.ofLp
        (⟨0, by decide⟩ : Fin pendulumControllerANN.outDim) := rfl
  rw [hstep]
  simp only [pendulumControllerANN, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.zero_apply, add_zero,
    NeuralNetwork.multidimAct_apply]
  have hx0 := NeuralNetwork.relu_sub_relu_neg (x 0)
  have hx1 := NeuralNetwork.relu_sub_relu_neg (x 1)
  have hw2 : (![-(61 / 5 : ℝ), 12, -1, 1] : Fin 4 → ℝ) 2 = -1 := rfl
  have hw3 : (![-(61 / 5 : ℝ), 12, -1, 1] : Fin 4 → ℝ) 3 = 1 := rfl
  have ha20 : (![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]] : Fin 4 → Fin 2 → ℝ) 2 0 = 0 := rfl
  have ha21 : (![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]] : Fin 4 → Fin 2 → ℝ) 2 1 = 1 := rfl
  have ha30 : (![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]] : Fin 4 → Fin 2 → ℝ) 3 0 = 0 := rfl
  have ha31 : (![![(1 : ℝ), 0], ![-1, 0], ![0, 1], ![0, -1]] : Fin 4 → Fin 2 → ℝ) 3 1 = -1 := rfl
  simp only [hw2, hw3, ha20, ha21, ha30, ha31, one_mul, zero_mul, neg_mul, add_zero, zero_add]
  linarith

/-- Non-smooth closed-loop Euler-discretized inverted pendulum (`β = 1, m = 1, l = 1, g = 10,
h = 1 / 20`) controlled by `pendulumControllerANN` under `NeuralNetwork.relu`. -/
def pendulumClosedLoop : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  closedLoop (invertedPendulumEuler 1 1 1 10 (1 / 20))
    (pendulumControllerANN.realizeEuclidScalar NeuralNetwork.relu rfl rfl)

/-- Definitional characterization of `Dynamics.pendulumClosedLoop`. -/
theorem pendulumClosedLoop_def :
    pendulumClosedLoop =
      closedLoop (invertedPendulumEuler 1 1 1 10 (1 / 20))
        (pendulumControllerANN.realizeEuclidScalar NeuralNetwork.relu rfl rfl) := rfl

@[simp, grind =]
lemma pendulumClosedLoop_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    pendulumClosedLoop x i =
      invertedPendulumEuler 1 1 1 10 (1 / 20) x
        (-12 * x 0 - x 1 - (1 / 5 : ℝ) * NeuralNetwork.relu (x 0)) i :=
  congrArg (fun u ↦ invertedPendulumEuler 1 1 1 10 (1 / 20) x u i)
    (realizeEuclidScalar_pendulumControllerANN x)

/-- The origin is an equilibrium of `Dynamics.pendulumClosedLoop`. -/
@[simp]
theorem pendulumClosedLoop_zero : pendulumClosedLoop 0 = 0 := by
  ext i
  fin_cases i <;> simp

private lemma pendulumClosedLoop_coord_zero (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumClosedLoop x 0 = x 0 + (1 / 20 : ℝ) * x 1 := by
  simp

private lemma pendulumClosedLoop_coord_one (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumClosedLoop x 1 =
      (9 / 10 : ℝ) * x 1 + (1 / 2 : ℝ) * Real.sin (x 0) - (3 / 5 : ℝ) * x 0 -
        (1 / 100 : ℝ) * NeuralNetwork.relu (x 0) := by
  simp only [pendulumClosedLoop_apply, invertedPendulumEuler_apply, invertedPendulumODE_apply,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- `Dynamics.pendulumClosedLoop` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_pendulumClosedLoop : Continuous pendulumClosedLoop := by
  have heq : pendulumClosedLoop = fun x ↦
      (x 0 + (1 / 20 : ℝ) * x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((9 / 10 : ℝ) * x 1 + (1 / 2 : ℝ) * Real.sin (x 0) - (3 / 5 : ℝ) * x 0 -
          (1 / 100 : ℝ) * NeuralNetwork.relu (x 0)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext x i
    fin_cases i
    · change pendulumClosedLoop x 0 = _
      rw [pendulumClosedLoop_coord_zero]
      simp
    · change pendulumClosedLoop x 1 = _
      rw [pendulumClosedLoop_coord_one]
      simp
  rw [heq]
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  have hf0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + (1 / 20 : ℝ) * x 1) :=
    hc0.add (continuous_const.mul hc1)
  have hf1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (9 / 10 : ℝ) * x 1 + (1 / 2 : ℝ) * Real.sin (x 0) - (3 / 5 : ℝ) * x 0 -
        (1 / 100 : ℝ) * NeuralNetwork.relu (x 0)) :=
    (((continuous_const.mul hc1).add (continuous_const.mul (Real.continuous_sin.comp hc0))).sub
      (continuous_const.mul hc0)).sub
      (continuous_const.mul (NeuralNetwork.continuous_relu.comp hc0))
  exact (hf0.smul continuous_const).add (hf1.smul continuous_const)

private lemma not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ NeuralNetwork.relu 0 := by
  intro hd
  have hderiv := hd.hasDerivAt
  have hpos : HasDerivWithinAt NeuralNetwork.relu 1 (Set.Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr
      (fun t ht ↦ NeuralNetwork.relu_eq_self_of_nonneg ht) NeuralNetwork.relu_zero
  have hneg : HasDerivWithinAt NeuralNetwork.relu 0 (Set.Iic 0) 0 :=
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
      (fun t ht ↦ NeuralNetwork.relu_eq_zero_of_nonpos ht) NeuralNetwork.relu_zero
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq hderiv.hasDerivWithinAt hpos)
  have h0 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Iic (0 : ℝ)).eq hderiv.hasDerivWithinAt hneg)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1 h0
  linarith

/-- `Dynamics.pendulumClosedLoop` is not differentiable at the equilibrium `0`, demonstrating that
smooth Jacobian-based contraction criteria are inapplicable on any neighborhood of `0`. -/
theorem not_differentiableAt_pendulumClosedLoop_zero :
    ¬ DifferentiableAt ℝ pendulumClosedLoop 0 := by
  intro hd
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let g : ℝ → ℝ := fun t ↦ pendulumClosedLoop (t • e₀) 1
  have hsmul : DifferentiableAt ℝ (fun t : ℝ ↦ t • e₀) 0 :=
    differentiableAt_id.smul_const e₀
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ pendulumClosedLoop (t • e₀)) 0 :=
    DifferentiableAt.comp (0 : ℝ) ((zero_smul ℝ e₀).symm ▸ hd) hsmul
  have hg : DifferentiableAt ℝ g 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt).comp (0 : ℝ) hcomp
  have hg_eq : ∀ t : ℝ,
      g t = (1 / 2 : ℝ) * Real.sin t - (3 / 5 : ℝ) * t -
        (1 / 100 : ℝ) * NeuralNetwork.relu t := by
    intro t
    change pendulumClosedLoop (t • e₀) 1 = _
    rw [pendulumClosedLoop_coord_one]
    have ht0 : (t • e₀) 0 = t := by simp [e₀]
    have ht1 : (t • e₀) 1 = 0 := by simp [e₀]
    rw [ht0, ht1]
    ring
  have hrelu_eq : NeuralNetwork.relu =
      fun t : ℝ ↦ 100 * ((1 / 2 : ℝ) * Real.sin t - (3 / 5 : ℝ) * t - g t) := by
    ext t
    linarith [hg_eq t]
  have hrelu_diff : DifferentiableAt ℝ NeuralNetwork.relu 0 := by
    rw [hrelu_eq]
    exact (((Real.differentiableAt_sin.const_mul (1 / 2 : ℝ)).sub
      (differentiableAt_id.const_mul (3 / 5 : ℝ))).sub hg).const_mul 100
  exact not_differentiableAt_relu_zero hrelu_diff

/-- Concrete 2-layer ReLU `NeuralNetwork.ANN` (`dims = [2, 2, 4]`) parametrizing the matrix factor
`R(x)` of the state-dependent Gram contraction metric for `pendulumClosedLoop`. -/
def pendulumMetricANN : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 2 4
    (NeuralNetwork.ANNChain.cons
      { weight := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
        bias := ![0, 1] }
      (NeuralNetwork.ANNChain.single
        { weight := Matrix.of ![![(1 / 1000 : ℝ), 3 / 2], ![0, 0], ![0, 1 / 2], ![0, 3 / 4]]
          bias := 0 }))

@[simp, grind =]
lemma inDim_pendulumMetricANN : pendulumMetricANN.inDim = 2 := rfl

@[simp, grind =]
lemma outDim_pendulumMetricANN : pendulumMetricANN.outDim = 4 := rfl

@[simp, grind =]
lemma length_pendulumMetricANN : pendulumMetricANN.length = 2 := rfl

/-- `pendulumMetricANN` has strictly positive layer dimensions `[2, 2, 4]`. -/
theorem hasPosDims_pendulumMetricANN : pendulumMetricANN.HasPosDims := by
  simp [pendulumMetricANN]

/-- Matrix realization of `pendulumMetricANN` under `NeuralNetwork.relu`:
`R(x) = [[3 / 2 + (1 / 1000) relu(x₀), 0], [1 / 2, 3 / 4]]`. -/
theorem annMatrix_pendulumMetricANN (x : EuclideanSpace ℝ (Fin 2)) :
    annMatrix (m := 2) pendulumMetricANN NeuralNetwork.relu rfl rfl x =
      Matrix.of ![![(3 / 2 : ℝ) + (1 / 1000) * NeuralNetwork.relu (x 0), 0],
        ![(1 / 2 : ℝ), 3 / 4]] := by
  have hrelu1 : NeuralNetwork.relu 1 = 1 :=
    NeuralNetwork.relu_eq_self_of_nonneg zero_le_one
  have heval (k : Fin pendulumMetricANN.outDim) :
      pendulumMetricANN.realize NeuralNetwork.relu x.ofLp k =
        (![![(1 / 1000 : ℝ), 3 / 2], ![0, 0], ![0, 1 / 2], ![0, 3 / 4]] :
            Fin 4 → Fin 2 → ℝ) (⟨k.val, k.isLt⟩ : Fin 4) 0 * NeuralNetwork.relu (x 0) +
          (![![(1 / 1000 : ℝ), 3 / 2], ![0, 0], ![0, 1 / 2], ![0, 3 / 4]] :
            Fin 4 → Fin 2 → ℝ) (⟨k.val, k.isLt⟩ : Fin 4) 1 := by
    rcases k with ⟨kv, hkv⟩
    simp only [pendulumMetricANN, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, Pi.add_apply, Pi.zero_apply, add_zero, NeuralNetwork.multidimAct_apply]
    have harg0 : (1 : ℝ) * x 0 + 0 * x 1 = x 0 := by ring
    have harg1 : (0 : ℝ) * x 0 + 0 * x 1 + 1 = 1 := by ring
    rw [harg0, harg1, hrelu1, mul_one]
  have hstep (i j : Fin 2) :
      annMatrix (m := 2) pendulumMetricANN NeuralNetwork.relu rfl rfl x i j =
        pendulumMetricANN.realize NeuralNetwork.relu x.ofLp
          ⟨(finProdFinEquiv (i, j)).val, (finProdFinEquiv (i, j)).isLt⟩ := rfl
  ext i j
  rw [hstep i j, heval]
  fin_cases i <;> fin_cases j
  · change (1 / 1000 : ℝ) * NeuralNetwork.relu (x 0) + 3 / 2 =
      3 / 2 + (1 / 1000 : ℝ) * NeuralNetwork.relu (x 0)
    ring
  · change (0 : ℝ) * NeuralNetwork.relu (x 0) + 0 = 0
    ring
  · change (0 : ℝ) * NeuralNetwork.relu (x 0) + 1 / 2 = 1 / 2
    ring
  · change (0 : ℝ) * NeuralNetwork.relu (x 0) + 3 / 4 = 3 / 4
    ring

/-- State-dependent ReLU `ANN` Gram contraction metric
`M(x) = (1 / 2) I + R(x)ᵀ R(x)` induced by `pendulumMetricANN` under `NeuralNetwork.relu`. -/
def pendulumGramMetric : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  gramMetric (1 / 2) (annMatrix (m := 2) pendulumMetricANN NeuralNetwork.relu rfl rfl)

/-- Definitional characterization of `Dynamics.pendulumGramMetric`. -/
theorem pendulumGramMetric_def :
    pendulumGramMetric =
      gramMetric (1 / 2) (annMatrix (m := 2) pendulumMetricANN NeuralNetwork.relu rfl rfl) := rfl

private lemma quadForm_pendulumGramMetric (x v : EuclideanSpace ℝ (Fin 2)) :
    quadForm (pendulumGramMetric x) v =
      3 * (v 0) ^ 2 + (3 / 4 : ℝ) * v 0 * v 1 + (17 / 16 : ℝ) * (v 1) ^ 2 +
        (3 * ((1 / 1000 : ℝ) * NeuralNetwork.relu (x 0)) +
          ((1 / 1000 : ℝ) * NeuralNetwork.relu (x 0)) ^ 2) * (v 0) ^ 2 := by
  let R₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun z ↦ Matrix.of ![![(3 / 2 : ℝ) + (1 / 1000) * NeuralNetwork.relu (z 0), 0],
      ![(1 / 2 : ℝ), 3 / 4]]
  have hR : annMatrix (m := 2) pendulumMetricANN NeuralNetwork.relu rfl rfl = R₀ :=
    funext annMatrix_pendulumMetricANN
  have hM : pendulumGramMetric x = gramMetric (1 / 2) R₀ x :=
    congrArg (fun R ↦ gramMetric (1 / 2) R x) hR
  rw [hM, quadForm_gramMetric, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [R₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Compact box domain `ℬ = [-1, 1]²` for the controlled inverted pendulum benchmark. -/
def pendulumBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional characterization of `Dynamics.pendulumBox`. -/
theorem pendulumBox_def :
    pendulumBox = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1} := rfl

@[simp, grind =]
lemma mem_pendulumBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ pendulumBox ↔ ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- Quadratic Lyapunov function `V(x) = 3 x₀² + (3 / 4) x₀ x₁ + (17 / 16) x₁²` for
`pendulumClosedLoop`. -/
def pendulumLyapunov (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * (x 0) ^ 2 + (3 / 4 : ℝ) * x 0 * x 1 + (17 / 16 : ℝ) * (x 1) ^ 2

/-- Curried definitional characterization of `Dynamics.pendulumLyapunov`. -/
theorem pendulumLyapunov_def :
    pendulumLyapunov =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        3 * (x 0) ^ 2 + (3 / 4 : ℝ) * x 0 * x 1 + (17 / 16 : ℝ) * (x 1) ^ 2 := rfl

@[simp, grind =]
lemma pendulumLyapunov_apply (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumLyapunov x =
      3 * (x 0) ^ 2 + (3 / 4 : ℝ) * x 0 * x 1 + (17 / 16 : ℝ) * (x 1) ^ 2 := rfl

/-- `pendulumLyapunov` coincides with the quadratic form of `pendulumGramMetric 0`. -/
theorem pendulumLyapunov_eq_quadForm (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumLyapunov x = quadForm (pendulumGramMetric 0) x := by
  rw [quadForm_pendulumGramMetric, PiLp.zero_apply, NeuralNetwork.relu_zero]
  simp [pendulumLyapunov_apply]

/-- Certified forward-invariant sublevel domain
`pendulumSublevel = certifiedSublevel pendulumLyapunov (1 / 4) pendulumBox`. -/
def pendulumSublevel : Set (EuclideanSpace ℝ (Fin 2)) :=
  certifiedSublevel pendulumLyapunov (1 / 4) pendulumBox

/-- Definitional characterization of `Dynamics.pendulumSublevel`. -/
theorem pendulumSublevel_def :
    pendulumSublevel = certifiedSublevel pendulumLyapunov (1 / 4) pendulumBox := rfl

@[simp, grind =]
lemma mem_pendulumSublevel_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ pendulumSublevel ↔ pendulumLyapunov x < 1 / 4 ∧ x ∈ pendulumBox := by
  rw [pendulumSublevel_def, mem_certifiedSublevel_iff]

private lemma pendulum_coord_bounds_of_lt {x : EuclideanSpace ℝ (Fin 2)}
    (hx : pendulumLyapunov x < 1 / 4) :
    |x 0| < 1 / 3 ∧ |x 1| < 1 / 2 := by
  rw [pendulumLyapunov_apply] at hx
  have hx0_sq : (x 0) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (x 1 + (6 / 17 : ℝ) * x 0)]
  have hx1_sq : (x 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (x 0 + (1 / 8 : ℝ) * x 1)]
  exact ⟨by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] using sq_lt_sq.mp hx0_sq,
    by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using sq_lt_sq.mp hx1_sq⟩

/-- The equilibrium `0` belongs to `pendulumSublevel`. -/
theorem zero_mem_pendulumSublevel : (0 : EuclideanSpace ℝ (Fin 2)) ∈ pendulumSublevel := by
  rw [mem_pendulumSublevel_iff]
  refine ⟨by simp, fun i ↦ ?_⟩
  simp

/-- `pendulumGramMetric` is genuinely state-dependent and non-constant on `pendulumSublevel`. -/
theorem exists_ne_pendulumGramMetric_on_sublevel :
    ∃ x ∈ pendulumSublevel, ∃ y ∈ pendulumSublevel,
      pendulumGramMetric x ≠ pendulumGramMetric y := by
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 4 : ℝ), 0]
  have hy0 : y 0 = 1 / 4 := rfl
  have hy1 : y 1 = 0 := rfl
  have hy : y ∈ pendulumSublevel := by
    rw [mem_pendulumSublevel_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [pendulumLyapunov_apply, hy0, hy1]
      norm_num
    · fin_cases i
      · change y 0 ∈ Set.Icc (-1 : ℝ) 1
        rw [hy0, Set.mem_Icc]
        norm_num
      · change y 1 ∈ Set.Icc (-1 : ℝ) 1
        rw [hy1, Set.mem_Icc]
        norm_num
  refine ⟨0, zero_mem_pendulumSublevel, y, hy, fun heq ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hqf := congrArg (fun A ↦ quadForm A e₀) heq
  have hrelu_y : NeuralNetwork.relu (y 0) = 1 / 4 := by
    rw [hy0]
    exact NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)
  have he0 : e₀ 0 = 1 := by simp [e₀]
  have he1 : e₀ 1 = 0 := by simp [e₀]
  rw [quadForm_pendulumGramMetric, quadForm_pendulumGramMetric, PiLp.zero_apply,
    NeuralNetwork.relu_zero, hrelu_y, he0, he1] at hqf
  norm_num at hqf

private lemma exists_relu_sub_eq_mul (a b : ℝ) :
    ∃ σ ∈ Set.Icc (0 : ℝ) 1,
      NeuralNetwork.relu b - NeuralNetwork.relu a = σ * (b - a) := by
  by_cases h : b = a
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h]⟩
  · refine ⟨(NeuralNetwork.relu b - NeuralNetwork.relu a) / (b - a), ⟨?_, ?_⟩,
      (div_mul_cancel₀ _ (sub_ne_zero.mpr h)).symm⟩
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have hle : NeuralNetwork.relu b ≤ NeuralNetwork.relu a := by
          rw [NeuralNetwork.relu_def, NeuralNetwork.relu_def]
          exact max_le_max_right 0 hlt.le
        exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · have hle : NeuralNetwork.relu a ≤ NeuralNetwork.relu b := by
          rw [NeuralNetwork.relu_def, NeuralNetwork.relu_def]
          exact max_le_max_right 0 hgt.le
        exact div_nonneg (by linarith) (by linarith)
    · have hlip : |NeuralNetwork.relu b - NeuralNetwork.relu a| ≤ |b - a| := by
        simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
          NeuralNetwork.lipschitzWith_relu.dist_le_mul b a
      rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [← neg_div_neg_eq, div_le_iff₀ (by linarith)]
        linarith [(abs_le.mp hlip).1, abs_of_neg (sub_neg.mpr hlt)]
      · rw [div_le_iff₀ (by linarith)]
        linarith [(abs_le.mp hlip).2, abs_of_pos (sub_pos.mpr hgt)]

private lemma exists_sin_sub_eq_mul {a b : ℝ} (ha : |a| ≤ 1 / 3) (hb : |b| ≤ 1 / 3) :
    ∃ c ∈ Set.Icc (9 / 10 : ℝ) 1, Real.sin b - Real.sin a = c * (b - a) := by
  by_cases h : b = a
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp [h]⟩
  · set u : ℝ := (b - a) / 2 with hu_def
    set m : ℝ := (b + a) / 2 with hm_def
    have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr h) two_ne_zero
    set c : ℝ := (Real.sin u / u) * Real.cos m with hc_def
    have heq : Real.sin b - Real.sin a = c * (b - a) := by
      rw [Real.sin_sub_sin, hc_def, ← hu_def, ← hm_def]
      field_simp [hu]
      rw [hu_def]
      ring
    have hw_pos : 0 < |u| := abs_pos.mpr hu
    have hw_le : |u| ≤ 1 / 3 := by
      rw [abs_le] at ha hb ⊢
      exact ⟨by linarith [hu_def], by linarith [hu_def]⟩
    have hm_sq : m ^ 2 ≤ 1 / 9 := by
      rw [abs_le] at ha hb
      have hm1 : -1 / 3 ≤ m := by linarith [hm_def]
      have hm2 : m ≤ 1 / 3 := by linarith [hm_def]
      nlinarith
    have hsin_abs : Real.sin u / u = Real.sin |u| / |u| := by
      rcases lt_or_gt_of_ne hu with huneg | hupos
      · rw [abs_of_neg huneg, Real.sin_neg, neg_div_neg_eq]
      · rw [abs_of_pos hupos]
    have hsin_lb : 53 / 54 ≤ Real.sin u / u := by
      rw [hsin_abs, le_div_iff₀ hw_pos]
      have hcube := Real.sin_ge_sub_cube hw_pos.le
      have hw_sq : |u| ^ 2 ≤ 1 / 9 := by nlinarith
      have hcub : |u| ^ 3 ≤ (1 / 9 : ℝ) * |u| := by
        have hmul := mul_le_mul_of_nonneg_right hw_sq hw_pos.le
        linarith [show |u| ^ 2 * |u| = |u| ^ 3 by ring]
      linarith
    have hsin_ub : Real.sin u / u ≤ 1 := by
      rw [hsin_abs, div_le_iff₀ hw_pos]
      simpa using Real.sin_le hw_pos.le
    have hcos_lb : 17 / 18 ≤ Real.cos m := by
      have hcos := Real.one_sub_sq_div_two_le_cos (x := m)
      linarith
    have hcos_ub : Real.cos m ≤ 1 := Real.cos_le_one m
    exact ⟨c, ⟨by rw [hc_def]; nlinarith, by rw [hc_def]; nlinarith⟩, heq⟩

private lemma pendulum_linearized_quad_le {u v k : ℝ} (hk₀ : 1 / 10 ≤ k) (hk₁ : k ≤ 4 / 25) :
    3 * (u + (1 / 20 : ℝ) * v) ^ 2 +
      (3 / 4 : ℝ) * (u + (1 / 20 : ℝ) * v) * (-k * u + (9 / 10 : ℝ) * v) +
      (17 / 16 : ℝ) * (-k * u + (9 / 10 : ℝ) * v) ^ 2 +
      (1 / 500 : ℝ) * (u + (1 / 20 : ℝ) * v) ^ 2 ≤
        (199 / 200 : ℝ) ^ 2 * (3 * u ^ 2 + (3 / 4 : ℝ) * u * v + (17 / 16 : ℝ) * v ^ 2) := by
  set c₀ : ℝ := -1277 / 40000 + (3 / 4) * k - (17 / 16) * k ^ 2 with hc₀_def
  set c₁ : ℝ := -37229 / 160000 + (39 / 20) * k with hc₁_def
  have hc₀ : 3 / 100 ≤ c₀ := by
    have hk_prod : 0 ≤ (k - 1 / 10) * (4 / 25 - k) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hc₀_def]
  have hc₁_low : -2 / 25 ≤ c₁ := by linarith [hc₁_def]
  have hc₁_high : c₁ ≤ 2 / 25 := by linarith [hc₁_def]
  have hc₁_sq : c₁ ^ 2 ≤ 4 / 625 := by nlinarith
  have hid :
      (199 / 200 : ℝ) ^ 2 * (3 * u ^ 2 + (3 / 4 : ℝ) * u * v + (17 / 16 : ℝ) * v ^ 2) -
        (3 * (u + (1 / 20 : ℝ) * v) ^ 2 +
          (3 / 4 : ℝ) * (u + (1 / 20 : ℝ) * v) * (-k * u + (9 / 10 : ℝ) * v) +
          (17 / 16 : ℝ) * (-k * u + (9 / 10 : ℝ) * v) ^ 2 +
          (1 / 500 : ℝ) * (u + (1 / 20 : ℝ) * v) ^ 2) =
        c₀ * u ^ 2 + c₁ * u * v + (480069 / 3200000 : ℝ) * v ^ 2 := by
    rw [hc₀_def, hc₁_def]
    ring
  have hsos :
      4 * (480069 / 3200000 : ℝ) *
          (c₀ * u ^ 2 + c₁ * u * v + (480069 / 3200000 : ℝ) * v ^ 2) =
        ((480069 / 1600000 : ℝ) * v + c₁ * u) ^ 2 +
          (4 * (480069 / 3200000 : ℝ) * c₀ - c₁ ^ 2) * u ^ 2 := by
    ring
  have hpos :
      0 ≤ 4 * (480069 / 3200000 : ℝ) *
        (c₀ * u ^ 2 + c₁ * u * v + (480069 / 3200000 : ℝ) * v ^ 2) := by
    rw [hsos]
    nlinarith [sq_nonneg ((480069 / 1600000 : ℝ) * v + c₁ * u), sq_nonneg u]
  nlinarith

/-- Box-restricted discrete Lyapunov condition for `pendulumClosedLoop` on `pendulumBox = [-1, 1]²`
with quadratic Lyapunov function `pendulumLyapunov`, decay parameter `κ = 1 / 200`, and sublevel
threshold `ρV = 1 / 4`. -/
theorem lyapunovBoxCondition_pendulumClosedLoop :
    lyapunovBoxCondition pendulumLyapunov (1 / 200) (1 / 4) pendulumClosedLoop pendulumBox := by
  rw [lyapunovBoxCondition_iff]
  intro x _hxB
  rcases le_or_gt (1 / 4 : ℝ) (pendulumLyapunov x) with hge | hlt
  · exact Or.inr hge
  · left
    obtain ⟨hx0_abs, hx1_abs⟩ := pendulum_coord_bounds_of_lt hlt
    obtain ⟨c, ⟨hc0, hc1⟩, hsin⟩ := exists_sin_sub_eq_mul (by simp : |(0 : ℝ)| ≤ 1 / 3) hx0_abs.le
    obtain ⟨σ, ⟨hσ0, hσ1⟩, hrelu⟩ := exists_relu_sub_eq_mul 0 (x 0)
    rw [Real.sin_zero, sub_zero, sub_zero] at hsin
    rw [NeuralNetwork.relu_zero, sub_zero, sub_zero] at hrelu
    set k : ℝ := 3 / 5 - (1 / 2) * c + (1 / 100) * σ with hk_def
    have hk0 : 1 / 10 ≤ k := by linarith [hk_def]
    have hk1 : k ≤ 4 / 25 := by linarith [hk_def]
    have hf0 := pendulumClosedLoop_coord_zero x
    have hf1 : pendulumClosedLoop x 1 = -k * x 0 + (9 / 10 : ℝ) * x 1 := by
      rw [pendulumClosedLoop_coord_one, hsin, hrelu, hk_def]
      ring
    refine ⟨?_, ?_⟩
    · rw [lyapunovDiff_apply, pendulumLyapunov_apply, pendulumLyapunov_apply, hf0, hf1]
      have hquad := pendulum_linearized_quad_le (u := x 0) (v := x 1) hk0 hk1
      have hVx_nonneg :
          0 ≤ 3 * (x 0) ^ 2 + (3 / 4 : ℝ) * x 0 * x 1 + (17 / 16 : ℝ) * (x 1) ^ 2 := by
        nlinarith [sq_nonneg (x 0 + (1 / 8 : ℝ) * x 1)]
      nlinarith [sq_nonneg (x 0 + (1 / 20 : ℝ) * x 1)]
    · rw [mem_pendulumBox_iff]
      rw [abs_lt] at hx0_abs hx1_abs
      intro i
      fin_cases i
      · change pendulumClosedLoop x 0 ∈ Set.Icc (-1 : ℝ) 1
        rw [hf0, Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
      · change pendulumClosedLoop x 1 ∈ Set.Icc (-1 : ℝ) 1
        rw [hf1, Set.mem_Icc]
        exact ⟨by nlinarith, by nlinarith⟩

/-- Equilibrium invariance, forward invariance of `pendulumSublevel`, Lyapunov stability at `0`,
and exponential attraction on `pendulumSublevel` for the non-smooth `pendulumClosedLoop`. -/
theorem lyapunovStable_and_expAttraction_pendulumClosedLoop :
    pendulumClosedLoop 0 = 0 ∧
    Set.MapsTo pendulumClosedLoop pendulumSublevel pendulumSublevel ∧
    IsLyapunovStableAt pendulumClosedLoop 0 ∧
    ∃ C > 0, ∃ γ ∈ Set.Ico (0 : ℝ) 1,
      ∀ x₀ ∈ pendulumSublevel, ∀ k : ℕ,
        trajectory pendulumClosedLoop k x₀ ∈ pendulumSublevel ∧
        ‖trajectory pendulumClosedLoop k x₀‖ ≤ C * γ ^ k * ‖x₀‖ := by
  rw [pendulumSublevel_def]
  have hint : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior pendulumBox := by
    rw [pendulumBox_def]
    exact zero_mem_interior_box zero_lt_one
  have hsand : ∀ x ∈ pendulumBox,
      (1 / 2 : ℝ) * ‖x - 0‖ ^ 2 ≤ pendulumLyapunov x ∧
        pendulumLyapunov x ≤ (4 : ℝ) * ‖x - 0‖ ^ 2 := by
    intro x _
    rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, pendulumLyapunov_apply]
    exact ⟨by nlinarith [sq_nonneg (x 0 + (3 / 4 : ℝ) * x 1)],
      by nlinarith [sq_nonneg (x 0 - (3 / 8 : ℝ) * x 1)]⟩
  have hmain := lyapunovStable_and_expAttraction_of_lyapunovBoxCondition
    (by norm_num : (0 : ℝ) < 1 / 200) (by norm_num : (0 : ℝ) < 1 / 4) hint
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 4) hsand
    lyapunovBoxCondition_pendulumClosedLoop
  simpa only [sub_zero] using hmain

/-- Derivative-free contraction box condition for the non-smooth `pendulumClosedLoop` on
`pendulumBox = [-1, 1]²` with state-dependent ReLU `ANN` Gram metric `pendulumGramMetric`,
sublevel threshold `ρV = 1 / 4`, contraction rate `ρ = 199 / 200`, and perturbation radius
`ε = 1 / 20`. -/
theorem contractionBoxCondition_pendulumClosedLoop :
    contractionBoxCondition pendulumClosedLoop pendulumGramMetric pendulumLyapunov
      (1 / 4) (199 / 200) (1 / 20) pendulumBox := by
  rw [contractionBoxCondition_iff]
  intro x _hxB δ _hδ
  rcases le_or_gt (1 / 4 : ℝ) (pendulumLyapunov x) with hx_ge | hx_lt
  · exact Or.inr (Or.inr (Or.inl hx_ge))
  · rcases le_or_gt (1 / 4 : ℝ) (pendulumLyapunov (x + δ)) with hxd_ge | hxd_lt
    · exact Or.inr (Or.inr (Or.inr hxd_ge))
    · left
      obtain ⟨hx0_abs, hx1_abs⟩ := pendulum_coord_bounds_of_lt hx_lt
      obtain ⟨hxd0_abs, _⟩ := pendulum_coord_bounds_of_lt hxd_lt
      obtain ⟨c, ⟨hc0, hc1⟩, hsin⟩ := exists_sin_sub_eq_mul hx0_abs.le hxd0_abs.le
      obtain ⟨σ, ⟨hσ0, hσ1⟩, hrelu⟩ := exists_relu_sub_eq_mul (x 0) ((x + δ) 0)
      set k : ℝ := 3 / 5 - (1 / 2) * c + (1 / 100) * σ with hk_def
      have hk0 : 1 / 10 ≤ k := by linarith [hk_def]
      have hk1 : k ≤ 4 / 25 := by linarith [hk_def]
      have hsub_x : (x + δ) 0 - x 0 = δ 0 := by simp
      rw [hsub_x] at hsin hrelu
      have hw0 : (pendulumClosedLoop (x + δ) - pendulumClosedLoop x) 0 =
          δ 0 + (1 / 20 : ℝ) * δ 1 := by
        simp only [PiLp.sub_apply, pendulumClosedLoop_coord_zero, PiLp.add_apply]
        ring
      have hw1 : (pendulumClosedLoop (x + δ) - pendulumClosedLoop x) 1 =
          -k * δ 0 + (9 / 10 : ℝ) * δ 1 := by
        simp only [PiLp.sub_apply, pendulumClosedLoop_coord_one, PiLp.add_apply]
        have hsin' : Real.sin (x 0 + δ 0) = Real.sin (x 0) + c * δ 0 := by
          have ha : (x + δ) 0 = x 0 + δ 0 := rfl
          linarith [ha ▸ hsin]
        have hrelu' : NeuralNetwork.relu (x 0 + δ 0) = NeuralNetwork.relu (x 0) + σ * δ 0 := by
          have ha : (x + δ) 0 = x 0 + δ 0 := rfl
          linarith [ha ▸ hrelu]
        rw [hsin', hrelu', hk_def]
        ring
      have hfx0_le : pendulumClosedLoop x 0 ≤ 1 / 2 := by
        rw [pendulumClosedLoop_coord_zero]
        rw [abs_lt] at hx0_abs hx1_abs
        linarith
      have htf_nonneg : 0 ≤ (1 / 1000 : ℝ) * NeuralNetwork.relu (pendulumClosedLoop x 0) :=
        mul_nonneg (by norm_num) (NeuralNetwork.relu_nonneg _)
      have htf_le : (1 / 1000 : ℝ) * NeuralNetwork.relu (pendulumClosedLoop x 0) ≤ 1 / 2000 := by
        have hrelu_le : NeuralNetwork.relu (pendulumClosedLoop x 0) ≤ 1 / 2 := by
          rw [NeuralNetwork.relu_def]
          exact max_le hfx0_le (by norm_num)
        linarith
      have htau_fx :
          3 * ((1 / 1000 : ℝ) * NeuralNetwork.relu (pendulumClosedLoop x 0)) +
            ((1 / 1000 : ℝ) * NeuralNetwork.relu (pendulumClosedLoop x 0)) ^ 2 ≤ 1 / 500 := by
        nlinarith
      have htx_nonneg : 0 ≤ (1 / 1000 : ℝ) * NeuralNetwork.relu (x 0) :=
        mul_nonneg (by norm_num) (NeuralNetwork.relu_nonneg _)
      have htau_x :
          0 ≤ 3 * ((1 / 1000 : ℝ) * NeuralNetwork.relu (x 0)) +
            ((1 / 1000 : ℝ) * NeuralNetwork.relu (x 0)) ^ 2 := by
        positivity
      rw [contractionMargin_apply,
        ← neg_sub (pendulumClosedLoop (x + δ)) (pendulumClosedLoop x), quadForm_neg,
        quadForm_pendulumGramMetric, quadForm_pendulumGramMetric, hw0, hw1]
      have hquad := pendulum_linearized_quad_le (u := δ 0) (v := δ 1) hk0 hk1
      nlinarith [sq_nonneg (δ 0 + (1 / 20 : ℝ) * δ 1), sq_nonneg (δ 0)]

/-- Nonpositivity of the scalar contraction `violationLoss` across all `(x, δ)` in
`pendulumBox × infBall 0 (1 / 20)` with `x + δ ∈ pendulumBox`. -/
theorem violationLoss_pendulumClosedLoop_nonpos :
    ∀ x ∈ pendulumBox, ∀ δ ∈ infBall 0 (1 / 20), x + δ ∈ pendulumBox →
      violationLoss (contractionMargin pendulumClosedLoop pendulumGramMetric (199 / 200))
        pendulumLyapunov (1 / 4) x δ ≤ 0 :=
  contractionBoxCondition_iff_violationLoss_on_box.mp contractionBoxCondition_pendulumClosedLoop

/-- Global Riemannian contraction metric certification for the non-smooth `pendulumClosedLoop` on
`pendulumSublevel` under the state-dependent ReLU `ANN` Gram metric `pendulumGramMetric` with
contraction rate `ρ = 199 / 200`. -/
theorem isContractionMetric_pendulumClosedLoop :
    IsContractionMetric pendulumClosedLoop pendulumSublevel
      (riemannianDist pendulumSublevel pendulumGramMetric) (199 / 200) := by
  have hsub : {x | pendulumLyapunov x < 1 / 4} ⊆ pendulumBox := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := pendulum_coord_bounds_of_lt hx
    rw [abs_lt] at hx0 hx1
    intro i
    fin_cases i
    · change x 0 ∈ Set.Icc (-1 : ℝ) 1
      exact ⟨by linarith, by linarith⟩
    · change x 1 ∈ Set.Icc (-1 : ℝ) 1
      exact ⟨by linarith, by linarith⟩
  have hpos0 : (pendulumGramMetric 0).PosDef := by
    rw [pendulumGramMetric_def]
    exact posDef_gramMetric (by norm_num : (0 : ℝ) < 1 / 2) _ 0
  obtain ⟨hopen, hconv⟩ := isOpen_and_convex_of_quadForm_sublevel hpos0.posSemidef
    pendulumLyapunov_eq_quadForm hsub
  rw [← pendulumSublevel_def] at hopen hconv
  have hinv := lyapunovStable_and_expAttraction_pendulumClosedLoop.2.1
  have hpsd : ∀ z ∈ pendulumSublevel, (pendulumGramMetric z).PosSemidef := fun z _ ↦ by
    rw [pendulumGramMetric_def]
    exact (posDef_gramMetric (by norm_num : (0 : ℝ) < 1 / 2) _ z).posSemidef
  have hverif : ∀ x ∈ pendulumSublevel, ∀ y ∈ infBall x (1 / 20) ∩ pendulumSublevel,
      matrixNorm (pendulumGramMetric (pendulumClosedLoop x))
        (pendulumClosedLoop x - pendulumClosedLoop y) ≤
          (199 / 200 : ℝ) * matrixNorm (pendulumGramMetric x) (x - y) := by
    rw [pendulumSublevel_def] at hinv hpsd ⊢
    exact localMetricContraction_of_contractionBoxCondition hpsd hinv
      (by norm_num : (0 : ℝ) ≤ 199 / 200) contractionBoxCondition_pendulumClosedLoop
  have hbdd : Bornology.IsBounded pendulumSublevel := by
    rw [pendulumSublevel_def, pendulumBox_def]
    exact isBounded_certifiedSublevel _ _ (isBounded_box zero_le_one)
  have huc : UniformContinuousOn pendulumGramMetric pendulumSublevel := by
    rw [pendulumGramMetric_def]
    exact uniformContinuousOn_gramMetric_annMatrix_relu (1 / 2) pendulumMetricANN rfl rfl hbdd
  have hlb : ∀ x ∈ pendulumSublevel, (pendulumGramMetric x - (1 / 2 : ℝ) • 1).PosSemidef :=
    fun x _ ↦ by
      rw [pendulumGramMetric_def]
      exact posSemidef_gramMetric_sub_smul (1 / 2) _ x
  exact isContractionMetric_riemannianDist hopen hconv.isPreconnected hinv
    continuous_pendulumClosedLoop.continuousOn (by norm_num : (0 : ℝ) < 1 / 20) huc
    (by norm_num : (0 : ℝ) < 1 / 2) hlb
    (by norm_num : (0 : ℝ) < 199 / 200) (by norm_num : (199 / 200 : ℝ) < 1) hverif

/-- `pendulumClosedLoop` is contracting on `pendulumSublevel`. -/
theorem isContractingOn_pendulumClosedLoop :
    IsContractingOn pendulumClosedLoop pendulumSublevel :=
  isContractionMetric_pendulumClosedLoop.isContractingOn

end PendulumCertification

end Papers.arxiv_2504_17102
