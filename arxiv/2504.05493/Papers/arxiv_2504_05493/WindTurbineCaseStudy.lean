module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Othmane, Kathrin Flaßkamp, "Neural
   network-enhanced integrators for simulating ordinary differential equations",
   arXiv:2504.05493v2, https://arxiv.org/abs/2504.05493v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05493.EnhancedIntegrator
public import Papers.arxiv_2504_05493.HybridSafetyNet
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Wind Turbine Multibody Benchmark, Min-Max Network Scaling, and Evaluation Metrics

Formalizes Section 4 (`\label{sec:numerical_results}`) of Othmane and Flaßkamp
(`arXiv:2504.05493`), covering the eight-degree-of-freedom second-order mechanical ODE
`\eqref{eq:model_turbine}` and its 16-component first-order state-space ODE reduction,
the fixed min-max affine scaling and unscaling layers appended to ReLU networks
(`\eqref{eq:NN_loss_wind}`), the timing effort metric `\delta_t` (`\eqref{eq:timing}`), the
normalized global squared error metric `\delta_e` (`\eqref{eq:global_error}`), and an explicit
joint intended-domain witness connecting the 8-DOF/16-state mechanical ODE, `[17, 111, 111, 111,
16]` min-max-scaled ReLU network, exact Banach flow, Heun/Euler schemes, Proposition 1 enhanced
bound, Algorithm 1 hybrid RK3 trajectory bound, and evaluation metrics.

## Main declarations

- `SecondOrderMechODE`, `SecondOrderMechODE.posPart`, `SecondOrderMechODE.velPart`,
  `SecondOrderMechODE.stateVec`, `SecondOrderMechODE.rhs`, `SecondOrderMechODE.mass_mul_massInv`,
  `SecondOrderMechODE.isFirstOrderSolution_iff`: second-order mechanical ODE
  (`M(q) q'' + C(q, q') q' + K(q) = F_ext(q, q', p₀)`, `\eqref{eq:model_turbine}`) and
  equivalence with its `2 * n`-state first-order initial value problem (`q, dq/dt`).
- `componentScale`, `componentUnscale`, `minMaxInputANN`, `realize_minMaxInputANN`,
  `minMaxOutputANN`, `realize_minMaxOutputANN`, `scaledFeedforwardANN`,
  `realize_scaledFeedforwardANN`, `lipschitzWith_scaledFeedforwardANN`:
  min-max `[0, 1]` feature scaling and output unscaling realized via `NeuralNetwork.ANN.comp₃`
  and `NeuralNetwork.AffineLayer`, together with global Lipschitz constants.
- `computationalEffort`, `globalRelativeSqError`, `computationalEffort_nonneg`,
  `globalRelativeSqError_nonneg`, `globalRelativeSqError_eq_zero_iff`: computational effort
  `\delta_t` (`\eqref{eq:timing}`) and normalized global squared error `\delta_e`
  (`\eqref{eq:global_error}`).
- `coupledOscillatorODE`, `coupledOscillatorODE_isFirstOrderSolution_iff`, `eightDofMechODE`,
  `eightDofMechODE_isFirstOrderSolution_iff`, `lipschitzWith_eightDofMechODE_rhs`,
  `windTurbineBaseANN`, `windTurbineScaledANN`, `realize_windTurbineScaledANN`,
  `windTurbinePipeline_intendedDomain_witness`: concrete non-degenerate 2-DOF and 8-DOF/16-state
  mechanical ODEs, `[17, 111, 111, 111, 16]` scaled ReLU network, and unified intended-domain
  witness tying together `paramFlow`, `heunDiscreteFlow`, `eulerDiscreteFlow`,
  `globalErrorBound_enhanced_heunDiscreteFlow`, `hybridTrajectory_globalError_le`,
  `computationalEffort`, and `globalRelativeSqError`.

## Source correspondence

- `main.tex` (`arXiv:2504.05493`):
  - Section 4.1 (`\eqref{eq:model_turbine}`, lines 798–820): `SecondOrderMechODE`,
    `SecondOrderMechODE.stateVec`, `SecondOrderMechODE.rhs`,
    `SecondOrderMechODE.isFirstOrderSolution_iff`, `eightDofMechODE`.
  - Section 4.3 (`\eqref{eq:NN_loss_wind}`, lines 846–877): `componentScale`,
    `componentUnscale`, `minMaxInputANN`, `realize_minMaxInputANN`, `minMaxOutputANN`,
    `realize_minMaxOutputANN`, `scaledFeedforwardANN`, `realize_scaledFeedforwardANN`,
    `lipschitzWith_scaledFeedforwardANN`, `windTurbineBaseANN`, `windTurbineScaledANN`.
  - Section 4.4 (`\eqref{eq:timing}`, `\eqref{eq:global_error}`, lines 878–894):
    `computationalEffort`, `globalRelativeSqError`, `globalRelativeSqError_eq_zero_iff`.

## Formalization notes

No mathematical divergences in the equations of Section 4 (note: prose at line 855 writes
`\NNdimOut = 16 + 1 = 17` as a typographical duplicate of `\NNdimIn = 17` before immediately
stating that the output dimension is `16`).
-/

namespace Papers.arxiv_2504_05493

open scoped NNReal

@[expose] public section

/-! ### Section 4.1: Eight-DOF Euler–Lagrange Mechanical ODE and 16-State Reduction -/

section MechanicalODE

/-- Second-order mechanical ODE `M(q) q'' + C(q, q') q' + K(q) = F_ext(q, q', p₀)` with `n`
generalized coordinates (such as the `n = 8` coordinate vector
`(x_FA, x_SS, θ_{1,fl}, θ_{2,fl}, θ_{3,fl}, θ_edg, φ_rot, φ_gen)` of `\eqref{eq:model_turbine}`),
equipped with mass-matrix inverse `massInv q` satisfying `massInv q * M(q) = 1`. -/
@[ext]
structure SecondOrderMechODE (n n_p : ℕ) where
  /-- Generalized mass matrix `M(q) ∈ ℝ^{n×n}`. -/
  mass : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Inverse `M(q)⁻¹` of the generalized mass matrix. -/
  massInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Proof that `massInv q * mass q = 1`. -/
  massInv_mul : ∀ q, massInv q * mass q = 1
  /-- Coriolis and gyroscopic coupling matrix `C(q, q') ∈ ℝ^{n×n}`. -/
  coriolis : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Conservative restoring forces `K(q) ∈ ℝⁿ`. -/
  restoring : (Fin n → ℝ) → Fin n → ℝ
  /-- Generalized external aerodynamic/damping/torque forces `F_ext(q, q', p₀) ∈ ℝⁿ`. -/
  externalForce : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n_p → ℝ) → Fin n → ℝ

namespace SecondOrderMechODE

/-- Right inverse `M(q) * M(q)⁻¹ = 1`, derived automatically from `massInv_mul` on `Fin n`. -/
theorem mass_mul_massInv {n n_p : ℕ} (ode : SecondOrderMechODE n n_p) (q : Fin n → ℝ) :
    ode.mass q * ode.massInv q = 1 :=
  mul_eq_one_comm.2 (ode.massInv_mul q)

/-- Generalized coordinate block `q ∈ ℝⁿ` extracted from a `2 * n`-dimensional state vector
`x = (q, v) : Fin (n + n) → ℝ`. -/
def posPart {n : ℕ} (x : Fin (n + n) → ℝ) : Fin n → ℝ :=
  fun i ↦ x (Fin.castAdd n i)

/-- Definitional unfolding of `posPart`. -/
lemma posPart_def {n : ℕ} (x : Fin (n + n) → ℝ) :
    posPart x = fun i ↦ x (Fin.castAdd n i) := rfl

/-- Evaluation formula for `posPart`. -/
@[simp, grind =]
lemma posPart_apply {n : ℕ} (x : Fin (n + n) → ℝ) (i : Fin n) :
    posPart x i = x (Fin.castAdd n i) := rfl

/-- Generalized velocity block `q' ∈ ℝⁿ` extracted from a `2 * n`-dimensional state vector
`x = (q, v) : Fin (n + n) → ℝ`. -/
def velPart {n : ℕ} (x : Fin (n + n) → ℝ) : Fin n → ℝ :=
  fun i ↦ x (Fin.natAdd n i)

/-- Definitional unfolding of `velPart`. -/
lemma velPart_def {n : ℕ} (x : Fin (n + n) → ℝ) :
    velPart x = fun i ↦ x (Fin.natAdd n i) := rfl

/-- Evaluation formula for `velPart`. -/
@[simp, grind =]
lemma velPart_apply {n : ℕ} (x : Fin (n + n) → ℝ) (i : Fin n) :
    velPart x i = x (Fin.natAdd n i) := rfl

/-- Combined `2 * n`-dimensional state vector `Fin.append q v` from position `q` and velocity
`v`. -/
def stateVec {n : ℕ} (q v : Fin n → ℝ) : Fin (n + n) → ℝ :=
  Fin.append q v

/-- Definitional unfolding of `stateVec`. -/
lemma stateVec_def {n : ℕ} (q v : Fin n → ℝ) : stateVec q v = Fin.append q v := rfl

/-- Position extraction from `stateVec q v`. -/
@[simp, grind =]
lemma posPart_stateVec {n : ℕ} (q v : Fin n → ℝ) : posPart (stateVec q v) = q := by
  ext i
  exact Fin.append_left q v i

/-- Velocity extraction from `stateVec q v`. -/
@[simp, grind =]
lemma velPart_stateVec {n : ℕ} (q v : Fin n → ℝ) : velPart (stateVec q v) = v := by
  ext i
  exact Fin.append_right q v i

/-- Reassembling a `2 * n`-state vector from its position and velocity blocks recovers `x`. -/
@[simp, grind =]
lemma stateVec_posPart_velPart {n : ℕ} (x : Fin (n + n) → ℝ) :
    stateVec (posPart x) (velPart x) = x := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · exact Fin.append_left (posPart x) (velPart x) j
  · exact Fin.append_right (posPart x) (velPart x) j

/-- First-order vector field `f(x, p)` of `M(q) q'' + C(q, q') q' + K(q) = F_ext(q, q', p)`:
`dq/dt = v` and `dv/dt = M(q)⁻¹ (F_ext(q, v, p) - C(q, v) v - K(q))`. -/
def rhs {n n_p : ℕ} (ode : SecondOrderMechODE n n_p)
    (xp : (Fin (n + n) → ℝ) × (Fin n_p → ℝ)) : Fin (n + n) → ℝ :=
  let q := posPart xp.1
  let v := velPart xp.1
  let accel := (ode.massInv q).mulVec
    (ode.externalForce q v xp.2 - (ode.coriolis q v).mulVec v - ode.restoring q)
  stateVec v accel

/-- Definitional unfolding of `SecondOrderMechODE.rhs`. -/
lemma rhs_def {n n_p : ℕ} (ode : SecondOrderMechODE n n_p)
    (xp : (Fin (n + n) → ℝ) × (Fin n_p → ℝ)) :
    ode.rhs xp =
      stateVec (velPart xp.1) ((ode.massInv (posPart xp.1)).mulVec
        (ode.externalForce (posPart xp.1) (velPart xp.1) xp.2 -
          (ode.coriolis (posPart xp.1) (velPart xp.1)).mulVec (velPart xp.1) -
          ode.restoring (posPart xp.1))) := rfl

/-- Position-component evaluation of `SecondOrderMechODE.rhs`. -/
@[simp, grind =]
lemma posPart_rhs {n n_p : ℕ} (ode : SecondOrderMechODE n n_p)
    (x : Fin (n + n) → ℝ) (p : Fin n_p → ℝ) :
    posPart (ode.rhs (x, p)) = velPart x := by
  rw [rhs_def, posPart_stateVec]

/-- Velocity-component evaluation of `SecondOrderMechODE.rhs`. -/
@[simp, grind =]
lemma velPart_rhs {n n_p : ℕ} (ode : SecondOrderMechODE n n_p)
    (x : Fin (n + n) → ℝ) (p : Fin n_p → ℝ) :
    velPart (ode.rhs (x, p)) =
      (ode.massInv (posPart x)).mulVec
        (ode.externalForce (posPart x) (velPart x) p -
          (ode.coriolis (posPart x) (velPart x)).mulVec (velPart x) -
          ode.restoring (posPart x)) := by
  rw [rhs_def, velPart_stateVec]

private lemma hasDerivAt_pi_iff {m : ℕ} {x : ℝ → Fin m → ℝ} {d : Fin m → ℝ} {t : ℝ} :
    HasDerivAt x d t ↔ ∀ i : Fin m, HasDerivAt (fun s ↦ x s i) (d i) t := by
  constructor
  · intro h i
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp
      t h.hasFDerivAt
    have hlin : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
        (ContinuousLinearMap.toSpanSingleton ℝ d) =
        ContinuousLinearMap.toSpanSingleton ℝ (d i) := by
      ext
      simp
    rw [hlin] at hcomp
    rw [hasDerivAt_iff_hasFDerivAt]
    exact hcomp
  · intro h
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi := (hasFDerivAt_pi (φ := fun i s ↦ x s i)
      (φ' := fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (d i))).mpr fun i ↦ (h i).hasFDerivAt
    have heq : ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (d i)) =
        ContinuousLinearMap.toSpanSingleton ℝ d := by
      ext
      simp
    rw [heq] at hpi
    exact hpi

private lemma hasDerivAt_posPart_iff {n : ℕ} {x : ℝ → Fin (n + n) → ℝ}
    {v_d : Fin n → ℝ} {a_d : Fin n → ℝ} {t : ℝ} :
    HasDerivAt x (stateVec v_d a_d) t ↔
      HasDerivAt (fun s ↦ posPart (x s)) v_d t ∧ HasDerivAt (fun s ↦ velPart (x s)) a_d t := by
  rw [hasDerivAt_pi_iff]
  constructor
  · intro h
    refine ⟨hasDerivAt_pi_iff.mpr fun i ↦ ?_, hasDerivAt_pi_iff.mpr fun i ↦ ?_⟩
    · exact (h (Fin.castAdd n i)).congr_deriv (Fin.append_left v_d a_d i)
    · exact (h (Fin.natAdd n i)).congr_deriv (Fin.append_right v_d a_d i)
  · rintro ⟨hq, hv⟩ i
    rw [hasDerivAt_pi_iff] at hq hv
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · exact (hq j).congr_deriv (Fin.append_left v_d a_d j).symm
    · exact (hv j).congr_deriv (Fin.append_right v_d a_d j).symm

/-- Equivalence between solving the first-order ODE `dx/dt = ode.rhs (x(t), p₀)` and solving
the second-order equation `M(q) v' + C(q, v) v + K(q) = F_ext(q, v, p₀)` with `q' = v`. -/
theorem isFirstOrderSolution_iff {n n_p : ℕ} (ode : SecondOrderMechODE n n_p)
    (p₀ : Fin n_p → ℝ) (q v : ℝ → Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ stateVec (q s) (v s))
        (ode.rhs (stateVec (q t) (v t), p₀)) t ↔
      HasDerivAt q (v t) t ∧
        (ode.mass (q t)).mulVec (deriv v t) +
          (ode.coriolis (q t) (v t)).mulVec (v t) + ode.restoring (q t) =
          ode.externalForce (q t) (v t) p₀ ∧ DifferentiableAt ℝ v t := by
  have hrhs : ode.rhs (stateVec (q t) (v t), p₀) =
      stateVec (v t) ((ode.massInv (q t)).mulVec
        (ode.externalForce (q t) (v t) p₀ -
          (ode.coriolis (q t) (v t)).mulVec (v t) - ode.restoring (q t))) := by
    simp [rhs_def]
  rw [hrhs, hasDerivAt_posPart_iff]
  simp only [posPart_stateVec, velPart_stateVec]
  constructor
  · rintro ⟨hq, hv⟩
    refine ⟨hq, ?_, hv.differentiableAt⟩
    have hdv : deriv v t = (ode.massInv (q t)).mulVec
        (ode.externalForce (q t) (v t) p₀ -
          (ode.coriolis (q t) (v t)).mulVec (v t) - ode.restoring (q t)) := hv.deriv
    rw [hdv, Matrix.mulVec_mulVec, ode.mass_mul_massInv (q t), Matrix.one_mulVec]
    abel
  · rintro ⟨hq, heq, hdiff⟩
    refine ⟨hq, ?_⟩
    have hinv : deriv v t = (ode.massInv (q t)).mulVec
        (ode.externalForce (q t) (v t) p₀ -
          (ode.coriolis (q t) (v t)).mulVec (v t) - ode.restoring (q t)) := by
      calc
        deriv v t = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (deriv v t) :=
          (Matrix.one_mulVec _).symm
        _ = (ode.massInv (q t) * ode.mass (q t)).mulVec (deriv v t) := by
          rw [ode.massInv_mul]
        _ = (ode.massInv (q t)).mulVec ((ode.mass (q t)).mulVec (deriv v t)) := by
          rw [Matrix.mulVec_mulVec]
        _ = (ode.massInv (q t)).mulVec
              (ode.externalForce (q t) (v t) p₀ -
                (ode.coriolis (q t) (v t)).mulVec (v t) - ode.restoring (q t)) := by
          congr 1
          rw [← heq]
          abel
    rw [← hinv]
    exact hdiff.hasDerivAt

end SecondOrderMechODE

end MechanicalODE

/-! ### Section 4.3: Min-Max Feature Scaling and Fixed Linear Layers -/

section MinMaxScaling

/-- Componentwise min-max normalization `(x_i - xmin_i) / (xmax_i - xmin_i)` mapping
`[xmin_i, xmax_i]` into `[0, 1]`. -/
noncomputable def componentScale {n : ℕ} (xmin xmax : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (x i - xmin i) / (xmax i - xmin i)

/-- Definitional unfolding of `componentScale`. -/
lemma componentScale_def {n : ℕ} (xmin xmax : Fin n → ℝ) (x : Fin n → ℝ) :
    componentScale xmin xmax x = fun i ↦ (x i - xmin i) / (xmax i - xmin i) := rfl

/-- Evaluation formula for `componentScale`. -/
@[simp, grind =]
lemma componentScale_apply {n : ℕ} (xmin xmax : Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    componentScale xmin xmax x i = (x i - xmin i) / (xmax i - xmin i) := rfl

/-- Componentwise inverse scaling `ymin_i + (ymax_i - ymin_i) * y_i`. -/
def componentUnscale {n : ℕ} (ymin ymax : Fin n → ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ymin i + (ymax i - ymin i) * y i

/-- Definitional unfolding of `componentUnscale`. -/
lemma componentUnscale_def {n : ℕ} (ymin ymax : Fin n → ℝ) (y : Fin n → ℝ) :
    componentUnscale ymin ymax y = fun i ↦ ymin i + (ymax i - ymin i) * y i := rfl

/-- Evaluation formula for `componentUnscale`. -/
@[simp, grind =]
lemma componentUnscale_apply {n : ℕ} (ymin ymax : Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    componentUnscale ymin ymax y i = ymin i + (ymax i - ymin i) * y i := rfl

/-- When `xmin_i ≤ x_i ≤ xmax_i` and `xmin_i < xmax_i`, `componentScale` maps into `[0, 1]`. -/
theorem componentScale_mem_Icc {n : ℕ} {xmin xmax x : Fin n → ℝ}
    (hlt : ∀ i, xmin i < xmax i) (hx : ∀ i, xmin i ≤ x i ∧ x i ≤ xmax i) (i : Fin n) :
    componentScale xmin xmax x i ∈ Set.Icc 0 1 := by
  have hpos : 0 < xmax i - xmin i := sub_pos.mpr (hlt i)
  refine ⟨div_nonneg (sub_nonneg.mpr (hx i).1) hpos.le, (div_le_one hpos).mpr ?_⟩
  linarith [(hx i).2]

/-- `componentUnscale` is the exact right inverse of `componentScale` whenever `xmin_i < xmax_i`. -/
theorem componentUnscale_componentScale {n : ℕ} {xmin xmax : Fin n → ℝ}
    (hlt : ∀ i, xmin i < xmax i) (x : Fin n → ℝ) :
    componentUnscale xmin xmax (componentScale xmin xmax x) = x := by
  ext i
  have hne : xmax i - xmin i ≠ 0 := (sub_pos.mpr (hlt i)).ne'
  simp only [componentUnscale_apply, componentScale_apply]
  field_simp [hne]
  ring

/-- `componentScale` is the exact left inverse of `componentUnscale` whenever `ymin_i < ymax_i`. -/
theorem componentScale_componentUnscale {n : ℕ} {ymin ymax : Fin n → ℝ}
    (hlt : ∀ i, ymin i < ymax i) (y : Fin n → ℝ) :
    componentScale ymin ymax (componentUnscale ymin ymax y) = y := by
  ext i
  have hne : ymax i - ymin i ≠ 0 := (sub_pos.mpr (hlt i)).ne'
  simp only [componentScale_apply, componentUnscale_apply]
  field_simp [hne]
  ring

/-- Fixed input min-max scaling layer realized as a single-layer `NeuralNetwork.ANN`. -/
noncomputable def minMaxInputANN {n : ℕ} (xmin xmax : Fin n → ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.affineANN
    (Matrix.diagonal fun i ↦ (xmax i - xmin i)⁻¹)
    (fun i ↦ -(xmin i / (xmax i - xmin i)))

/-- Definitional unfolding of `minMaxInputANN`. -/
lemma minMaxInputANN_def {n : ℕ} (xmin xmax : Fin n → ℝ) :
    minMaxInputANN xmin xmax =
      NeuralNetwork.ANN.affineANN
        (Matrix.diagonal fun i ↦ (xmax i - xmin i)⁻¹)
        (fun i ↦ -(xmin i / (xmax i - xmin i))) := rfl

/-- Input dimension of `minMaxInputANN`. -/
@[simp, grind =]
lemma inDim_minMaxInputANN {n : ℕ} (xmin xmax : Fin n → ℝ) :
    (minMaxInputANN xmin xmax).inDim = n := rfl

/-- Output dimension of `minMaxInputANN`. -/
@[simp, grind =]
lemma outDim_minMaxInputANN {n : ℕ} (xmin xmax : Fin n → ℝ) :
    (minMaxInputANN xmin xmax).outDim = n := rfl

/-- `minMaxInputANN` realizes `componentScale` for any activation function. -/
@[simp, grind =]
theorem realize_minMaxInputANN {n : ℕ} (xmin xmax : Fin n → ℝ) (a : ℝ → ℝ) (x : Fin n → ℝ) :
    (minMaxInputANN xmin xmax).realize a x = componentScale xmin xmax x := by
  have h1 : (NeuralNetwork.ANN.affineANN (Matrix.diagonal fun j ↦ (xmax j - xmin j)⁻¹)
      (fun j ↦ -(xmin j / (xmax j - xmin j)))).realize a x =
      (Matrix.diagonal fun j ↦ (xmax j - xmin j)⁻¹).mulVec x +
        (fun j ↦ -(xmin j / (xmax j - xmin j))) :=
    NeuralNetwork.ANN.realize_affineANN _ _ a x
  have h2 : (Matrix.diagonal fun j ↦ (xmax j - xmin j)⁻¹).mulVec x +
      (fun j ↦ -(xmin j / (xmax j - xmin j))) = componentScale xmin xmax x := by
    ext i
    rw [Pi.add_apply, Matrix.mulVec_diagonal, componentScale_apply]
    ring
  exact h1.trans h2

/-- Fixed output inverse-scaling layer realized as a single-layer `NeuralNetwork.ANN`. -/
def minMaxOutputANN {n : ℕ} (ymin ymax : Fin n → ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.affineANN (Matrix.diagonal fun i ↦ ymax i - ymin i) ymin

/-- Definitional unfolding of `minMaxOutputANN`. -/
lemma minMaxOutputANN_def {n : ℕ} (ymin ymax : Fin n → ℝ) :
    minMaxOutputANN ymin ymax =
      NeuralNetwork.ANN.affineANN (Matrix.diagonal fun i ↦ ymax i - ymin i) ymin := rfl

/-- Input dimension of `minMaxOutputANN`. -/
@[simp, grind =]
lemma inDim_minMaxOutputANN {n : ℕ} (ymin ymax : Fin n → ℝ) :
    (minMaxOutputANN ymin ymax).inDim = n := rfl

/-- Output dimension of `minMaxOutputANN`. -/
@[simp, grind =]
lemma outDim_minMaxOutputANN {n : ℕ} (ymin ymax : Fin n → ℝ) :
    (minMaxOutputANN ymin ymax).outDim = n := rfl

/-- `minMaxOutputANN` realizes `componentUnscale` for any activation function. -/
@[simp, grind =]
theorem realize_minMaxOutputANN {n : ℕ} (ymin ymax : Fin n → ℝ) (a : ℝ → ℝ) (y : Fin n → ℝ) :
    (minMaxOutputANN ymin ymax).realize a y = componentUnscale ymin ymax y := by
  have h1 : (NeuralNetwork.ANN.affineANN (Matrix.diagonal fun j ↦ ymax j - ymin j) ymin).realize
      a y = (Matrix.diagonal fun j ↦ ymax j - ymin j).mulVec y + ymin :=
    NeuralNetwork.ANN.realize_affineANN _ _ a y
  have h2 : (Matrix.diagonal fun j ↦ ymax j - ymin j).mulVec y + ymin =
      componentUnscale ymin ymax y := by
    ext i
    rw [Pi.add_apply, Matrix.mulVec_diagonal, componentUnscale_apply]
    ring
  exact h1.trans h2

/-- Full scaled neural network `minMaxOutputANN ∘ Φ ∘ minMaxInputANN` constructed using
`NeuralNetwork.ANN.comp₃`, integrating the two fixed min-max scaling layers directly into the
network architecture as described in Section 4.3. -/
noncomputable def scaledFeedforwardANN (Φ : NeuralNetwork.ANN) {nIn nOut : ℕ}
    (hin : Φ.inDim = nIn) (hout : Φ.outDim = nOut)
    (xmin xmax : Fin nIn → ℝ) (ymin ymax : Fin nOut → ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.comp₃ (minMaxOutputANN ymin ymax) Φ (minMaxInputANN xmin xmax)
    (by simp [hout]) (by simp [hin])

/-- Definitional unfolding of `scaledFeedforwardANN`. -/
lemma scaledFeedforwardANN_def (Φ : NeuralNetwork.ANN) {nIn nOut : ℕ}
    (hin : Φ.inDim = nIn) (hout : Φ.outDim = nOut)
    (xmin xmax : Fin nIn → ℝ) (ymin ymax : Fin nOut → ℝ) :
    scaledFeedforwardANN Φ hin hout xmin xmax ymin ymax =
      NeuralNetwork.ANN.comp₃ (minMaxOutputANN ymin ymax) Φ (minMaxInputANN xmin xmax)
        (by simp [hout]) (by simp [hin]) := rfl

/-- Realization of `scaledFeedforwardANN` matches
`componentUnscale ∘ Φ.realizeAt ∘ componentScale`. -/
@[simp, grind =]
theorem realize_scaledFeedforwardANN (Φ : NeuralNetwork.ANN) {nIn nOut : ℕ}
    (hin : Φ.inDim = nIn) (hout : Φ.outDim = nOut)
    (xmin xmax : Fin nIn → ℝ) (ymin ymax : Fin nOut → ℝ)
    (a : ℝ → ℝ) (x : Fin nIn → ℝ) :
    (scaledFeedforwardANN Φ hin hout xmin xmax ymin ymax).realize a x =
      componentUnscale ymin ymax (Φ.realizeAt a hin hout (componentScale xmin xmax x)) := by
  have hout' : (minMaxOutputANN ymin ymax).inDim = Φ.outDim := by simp [hout]
  have hin' : Φ.inDim = (minMaxInputANN xmin xmax).outDim := by simp [hin]
  have h1 :
      (NeuralNetwork.ANN.comp₃ (minMaxOutputANN ymin ymax) Φ (minMaxInputANN xmin xmax)
        hout' hin').realize a x =
      (minMaxOutputANN ymin ymax).realize a
        (NeuralNetwork.castVec hout'
          (Φ.realize a (NeuralNetwork.castVec hin'
            ((minMaxInputANN xmin xmax).realize a x)))) :=
    NeuralNetwork.ANN.realize_comp₃ (minMaxOutputANN ymin ymax) Φ (minMaxInputANN xmin xmax)
      hout' hin' a x
  have hcast :
      NeuralNetwork.castVec hout'
        (Φ.realize a (NeuralNetwork.castVec hin' ((minMaxInputANN xmin xmax).realize a x))) =
      Φ.realizeAt a hin hout (componentScale xmin xmax x) := by
    rw [realize_minMaxInputANN]
    rfl
  change (NeuralNetwork.ANN.comp₃ (minMaxOutputANN ymin ymax) Φ (minMaxInputANN xmin xmax)
    hout' hin').realize a x = _
  rw [h1, hcast, realize_minMaxOutputANN]

/-- Every `scaledFeedforwardANN` with a `K_ξ`-Lipschitz activation function is globally Lipschitz
in the supremum norm. -/
theorem lipschitzWith_scaledFeedforwardANN (Φ : NeuralNetwork.ANN) {nIn nOut : ℕ}
    (hin : Φ.inDim = nIn) (hout : Φ.outDim = nOut)
    (xmin xmax : Fin nIn → ℝ) (ymin ymax : Fin nOut → ℝ)
    {ξ : ℝ → ℝ} {K_ξ : ℝ≥0} (hξ : LipschitzWith K_ξ ξ) :
    LipschitzWith (annSupLip (scaledFeedforwardANN Φ hin hout xmin xmax ymin ymax) K_ξ)
      ((scaledFeedforwardANN Φ hin hout xmin xmax ymin ymax).realize ξ) :=
  lipschitzWith_ann_realize _ hξ

end MinMaxScaling

/-! ### Section 4.4: Computational Effort and Global Relative Error Metrics -/

section EvaluationMetrics

/-- Computational effort per unit simulation time (`\eqref{eq:timing}`):
`δ_t = (n_RK * time_f + n_NN * time_N) / h`. -/
noncomputable def computationalEffort (nRK nNN : ℕ) (timeF timeN h : ℝ) : ℝ :=
  ((nRK : ℝ) * timeF + (nNN : ℝ) * timeN) / h

/-- Definitional unfolding of `computationalEffort`. -/
lemma computationalEffort_def (nRK nNN : ℕ) (timeF timeN h : ℝ) :
    computationalEffort nRK nNN timeF timeN h = ((nRK : ℝ) * timeF + (nNN : ℝ) * timeN) / h :=
  rfl

/-- Nonnegativity of `computationalEffort` for nonnegative timings and positive step size. -/
theorem computationalEffort_nonneg {nRK nNN : ℕ} {timeF timeN h : ℝ}
    (hf : 0 ≤ timeF) (hn : 0 ≤ timeN) (hh : 0 < h) :
    0 ≤ computationalEffort nRK nNN timeF timeN h := by
  rw [computationalEffort_def]
  positivity

/-- Normalized global squared error metric (`\eqref{eq:global_error}`):
`δ_e = (1 / (n * N)) * ∑_{k=1}^N ∑_{i=1}^n (|x_ref(k,i) - x_app(k,i)| / (|x_ref(k,i)| + ε))²`. -/
noncomputable def globalRelativeSqError {n : ℕ} (N : ℕ) (eps : ℝ)
    (xRef xApprox : ℕ → Fin n → ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 N, ∑ i : Fin n,
    (|xRef k i - xApprox k i| / (|xRef k i| + eps)) ^ 2) / ((n : ℝ) * (N : ℝ))

/-- Definitional unfolding of `globalRelativeSqError`. -/
lemma globalRelativeSqError_def {n : ℕ} (N : ℕ) (eps : ℝ)
    (xRef xApprox : ℕ → Fin n → ℝ) :
    globalRelativeSqError N eps xRef xApprox =
      (∑ k ∈ Finset.Icc 1 N, ∑ i : Fin n,
        (|xRef k i - xApprox k i| / (|xRef k i| + eps)) ^ 2) / ((n : ℝ) * (N : ℝ)) := rfl

/-- Nonnegativity of `globalRelativeSqError`. -/
theorem globalRelativeSqError_nonneg {n : ℕ} (N : ℕ) (eps : ℝ)
    (xRef xApprox : ℕ → Fin n → ℝ) :
    0 ≤ globalRelativeSqError N eps xRef xApprox := by
  rw [globalRelativeSqError_def]
  refine div_nonneg ?_ (by positivity)
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero-error characterization: for `0 < n`, `0 < N`, and `0 < eps`, `globalRelativeSqError`
vanishes if and only if `xRef` and `xApprox` agree on every grid step `k ∈ {1, ..., N}` and
coordinate `i`. -/
theorem globalRelativeSqError_eq_zero_iff {n N : ℕ} (hn : 0 < n) (hN : 0 < N) {eps : ℝ}
    (heps : 0 < eps) (xRef xApprox : ℕ → Fin n → ℝ) :
    globalRelativeSqError N eps xRef xApprox = 0 ↔
      ∀ k ∈ Finset.Icc 1 N, ∀ i : Fin n, xRef k i = xApprox k i := by
  have hden : 0 < (n : ℝ) * (N : ℝ) := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hN)
  rw [globalRelativeSqError_def, div_eq_zero_iff]
  constructor
  · rintro (hsum | h0)
    · intro k hk i
      have hk0 :
          (∑ j : Fin n, (|xRef k j - xApprox k j| / (|xRef k j| + eps)) ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
          Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hsum k hk
      have hi0 : (|xRef k i - xApprox k i| / (|xRef k i| + eps)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hk0 i (Finset.mem_univ i)
      have hdiv : |xRef k i - xApprox k i| / (|xRef k i| + eps) = 0 := sq_eq_zero_iff.mp hi0
      have hden_i : |xRef k i| + eps ≠ 0 := (add_pos_of_nonneg_of_pos (abs_nonneg _) heps).ne'
      exact sub_eq_zero.mp (abs_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hden_i))
    · exact False.elim (hden.ne' h0)
  · intro heq
    left
    exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun i _ ↦ by simp [heq k hk i]

end EvaluationMetrics

/-! ### Concrete Mechanical ODEs, `[17, 111, 111, 111, 16]` Network, and Unified Witness -/

section IntendedDomainWitness

/-- Non-degenerate 2-DOF coupled damped mechanical oscillator instantiating `SecondOrderMechODE`
with diagonal inertia `diag(2, 3)`, velocity coupling `C`, spring restoring force `K`, and
aerodynamic/torque forcing `F_ext` depending on parameter `p₀ 0`. -/
noncomputable def coupledOscillatorODE : SecondOrderMechODE 2 1 where
  mass := fun _ ↦ Matrix.diagonal ![2, 3]
  massInv := fun _ ↦ Matrix.diagonal ![1 / 2, 1 / 3]
  massInv_mul := fun _ ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  coriolis := fun _ v ↦ Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -v 1 else if i = 1 ∧ j = 0 then v 0 else 0
  restoring := fun q ↦ ![4 * q 0 - q 1, -q 0 + 5 * q 1]
  externalForce := fun _ v p ↦ ![p 0 ^ 2 - (1 / 5 : ℝ) * v 0, -(1 / 10 : ℝ) * v 1]

/-- First-order ODE equivalence `SecondOrderMechODE.isFirstOrderSolution_iff` instantiated on
the concrete non-degenerate 2-DOF coupled oscillator `coupledOscillatorODE`. -/
theorem coupledOscillatorODE_isFirstOrderSolution_iff (p₀ : Fin 1 → ℝ)
    (q v : ℝ → Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ SecondOrderMechODE.stateVec (q s) (v s))
        (coupledOscillatorODE.rhs (SecondOrderMechODE.stateVec (q t) (v t), p₀)) t ↔
      HasDerivAt q (v t) t ∧
        (coupledOscillatorODE.mass (q t)).mulVec (deriv v t) +
          (coupledOscillatorODE.coriolis (q t) (v t)).mulVec (v t) +
          coupledOscillatorODE.restoring (q t) =
          coupledOscillatorODE.externalForce (q t) (v t) p₀ ∧ DifferentiableAt ℝ v t :=
  coupledOscillatorODE.isFirstOrderSolution_iff p₀ q v t

/-- Concrete 8-DOF / 16-state coupled mechanical ODE instantiating `\eqref{eq:model_turbine}`
with positive diagonal inertia `M = diag(2, 3, ..., 9)`, skew-symmetric gyroscopic matrix `C`,
nearest-neighbor elastic coupling `K`, linear damping, and quadratic parameter forcing
`p₀ 0 ^ 2` on the first generalized coordinate. -/
noncomputable def eightDofMechODE : SecondOrderMechODE 8 1 where
  mass := fun _ ↦ Matrix.diagonal fun i : Fin 8 ↦ (i.1 : ℝ) + 2
  massInv := fun _ ↦ Matrix.diagonal fun i : Fin 8 ↦ ((i.1 : ℝ) + 2)⁻¹
  massInv_mul := fun _ ↦ by
    ext i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (by positivity)
    · rfl
  coriolis := fun _ _ ↦ Matrix.of fun i j : Fin 8 ↦
    (if j.1 = i.1 + 1 then (-1 : ℝ) else 0) + (if i.1 = j.1 + 1 then 1 else 0)
  restoring := fun q i ↦
    2 * q i - (if h : i.1 + 1 < 8 then q ⟨i.1 + 1, h⟩ else 0) -
      (if h : 0 < i.1 then q ⟨i.1 - 1, by omega⟩ else 0)
  externalForce := fun _ v p i ↦ (if i = 0 then p 0 ^ 2 else 0) - (1 / 5 : ℝ) * v i

/-- First-order ODE equivalence `SecondOrderMechODE.isFirstOrderSolution_iff` instantiated on
the 8-DOF / 16-state mechanical ODE `eightDofMechODE`. -/
theorem eightDofMechODE_isFirstOrderSolution_iff (p₀ : Fin 1 → ℝ)
    (q v : ℝ → Fin 8 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ SecondOrderMechODE.stateVec (q s) (v s))
        (eightDofMechODE.rhs (SecondOrderMechODE.stateVec (q t) (v t), p₀)) t ↔
      HasDerivAt q (v t) t ∧
        (eightDofMechODE.mass (q t)).mulVec (deriv v t) +
          (eightDofMechODE.coriolis (q t) (v t)).mulVec (v t) +
          eightDofMechODE.restoring (q t) =
          eightDofMechODE.externalForce (q t) (v t) p₀ ∧ DifferentiableAt ℝ v t :=
  eightDofMechODE.isFirstOrderSolution_iff p₀ q v t

/-- For every fixed parameter `p₀ : Fin 1 → ℝ`, the 16-state first-order vector field
`x ↦ eightDofMechODE.rhs (x, p₀)` is globally `4`-Lipschitz in the supremum norm. -/
theorem lipschitzWith_eightDofMechODE_rhs (p₀ : Fin 1 → ℝ) :
    LipschitzWith 4 (fun x ↦ eightDofMechODE.rhs (x, p₀)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_ofNat, dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
  intro k
  let qx := SecondOrderMechODE.posPart x
  let vx := SecondOrderMechODE.velPart x
  let qy := SecondOrderMechODE.posPart y
  let vy := SecondOrderMechODE.velPart y
  have hq : ∀ j : Fin 8, |qx j - qy j| ≤ dist x y := fun j ↦ by
    simpa [Real.dist_eq, qx, qy] using dist_le_pi_dist x y (Fin.castAdd 8 j)
  have hv : ∀ j : Fin 8, |vx j - vy j| ≤ dist x y := fun j ↦ by
    simpa [Real.dist_eq, vx, vy] using dist_le_pi_dist x y (Fin.natAdd 8 j)
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · have hsub : eightDofMechODE.rhs (x, p₀) (Fin.castAdd 8 i) -
        eightDofMechODE.rhs (y, p₀) (Fin.castAdd 8 i) = vx i - vy i := by
      simp only [← SecondOrderMechODE.posPart_apply, SecondOrderMechODE.posPart_rhs]
      rfl
    rw [Real.dist_eq, hsub]
    exact (hv i).trans (le_mul_of_one_le_left dist_nonneg (by norm_num))
  · have hvel_eval : ∀ z : Fin (8 + 8) → ℝ,
        eightDofMechODE.rhs (z, p₀) (Fin.natAdd 8 i) = ((i.1 : ℝ) + 2)⁻¹ *
          (eightDofMechODE.externalForce (SecondOrderMechODE.posPart z)
              (SecondOrderMechODE.velPart z) p₀ i -
            ((eightDofMechODE.coriolis (SecondOrderMechODE.posPart z)
                (SecondOrderMechODE.velPart z)).mulVec
              (SecondOrderMechODE.velPart z)) i -
            eightDofMechODE.restoring (SecondOrderMechODE.posPart z) i) := fun z ↦ by
      change SecondOrderMechODE.velPart (eightDofMechODE.rhs (z, p₀)) i = _
      rw [SecondOrderMechODE.velPart_rhs]
      change (Matrix.diagonal fun r : Fin 8 ↦ ((r.1 : ℝ) + 2)⁻¹).mulVec _ i = _
      rw [Matrix.mulVec_diagonal]
      rfl
    have hcor :
        |((eightDofMechODE.coriolis qx vx).mulVec vx) i -
          ((eightDofMechODE.coriolis qy vy).mulVec vy) i| ≤ 2 * dist x y := by
      have hdiff :
          ((eightDofMechODE.coriolis qx vx).mulVec vx) i -
            ((eightDofMechODE.coriolis qy vy).mulVec vy) i =
            (∑ j : Fin 8, (if j.1 = i.1 + 1 then (-1 : ℝ) else 0) * (vx j - vy j)) +
              (∑ j : Fin 8, (if i.1 = j.1 + 1 then (1 : ℝ) else 0) * (vx j - vy j)) := by
        dsimp only [eightDofMechODE]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hdiff]
      have h1 : |∑ j : Fin 8, (if j.1 = i.1 + 1 then (-1 : ℝ) else 0) * (vx j - vy j)| ≤
          dist x y := by
        by_cases hi : i.1 + 1 < 8
        · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
          · simp only [↓reduceIte, neg_mul, one_mul, abs_neg]
            exact hv ⟨i.1 + 1, hi⟩
          · intro j _ hj
            have hj1 : j.1 ≠ i.1 + 1 := fun h ↦ hj (Fin.ext h)
            rw [ite_eq_right (fun h ↦ (hj1 h).elim), zero_mul]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · have hzero :
              (∑ j : Fin 8, (if j.1 = i.1 + 1 then (-1 : ℝ) else 0) * (vx j - vy j)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have hj1 : j.1 ≠ i.1 + 1 := fun h ↦ hi (h ▸ j.2)
              rw [ite_eq_right (fun h ↦ (hj1 h).elim), zero_mul]
          rw [hzero, abs_zero]
          exact dist_nonneg
      have h2 : |∑ j : Fin 8, (if i.1 = j.1 + 1 then (1 : ℝ) else 0) * (vx j - vy j)| ≤
          dist x y := by
        by_cases hi : 0 < i.1
        · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
          · have heq : i.1 = (⟨i.1 - 1, by omega⟩ : Fin 8).1 + 1 := by simp; omega
            rw [ite_eq_left heq, one_mul]
            exact hv ⟨i.1 - 1, by omega⟩
          · intro j _ hj
            have hj1 : i.1 ≠ j.1 + 1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
            rw [ite_eq_right (fun h ↦ (hj1 h).elim), zero_mul]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · have hzero :
              (∑ j : Fin 8, (if i.1 = j.1 + 1 then (1 : ℝ) else 0) * (vx j - vy j)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have hj1 : i.1 ≠ j.1 + 1 := by omega
              rw [ite_eq_right (fun h ↦ (hj1 h).elim), zero_mul]
          rw [hzero, abs_zero]
          exact dist_nonneg
      exact (abs_add_le _ _).trans (by linarith)
    have hext :
        |eightDofMechODE.externalForce qx vx p₀ i -
          eightDofMechODE.externalForce qy vy p₀ i| ≤ (1 / 5 : ℝ) * dist x y := by
      have hsub : eightDofMechODE.externalForce qx vx p₀ i -
          eightDofMechODE.externalForce qy vy p₀ i = -(1 / 5 : ℝ) * (vx i - vy i) := by
        dsimp only [eightDofMechODE]; ring
      rw [hsub, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hv i) (by norm_num)
    have hrest :
        |eightDofMechODE.restoring qx i - eightDofMechODE.restoring qy i| ≤ 4 * dist x y := by
      have hr1 : |2 * (qx i - qy i)| ≤ 2 * dist x y := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left (hq i) (by norm_num)
      have hr2 : |(if h : i.1 + 1 < 8 then qx ⟨i.1 + 1, h⟩ else 0) -
          (if h : i.1 + 1 < 8 then qy ⟨i.1 + 1, h⟩ else 0)| ≤ dist x y := by
        split_ifs with h
        · exact hq ⟨i.1 + 1, h⟩
        · simp
      have hr3 : |(if h : 0 < i.1 then qx ⟨i.1 - 1, by omega⟩ else 0) -
          (if h : 0 < i.1 then qy ⟨i.1 - 1, by omega⟩ else 0)| ≤ dist x y := by
        split_ifs with h
        · exact hq ⟨i.1 - 1, by omega⟩
        · simp
      have hsub : eightDofMechODE.restoring qx i - eightDofMechODE.restoring qy i =
          2 * (qx i - qy i) -
            ((if h : i.1 + 1 < 8 then qx ⟨i.1 + 1, h⟩ else 0) -
              (if h : i.1 + 1 < 8 then qy ⟨i.1 + 1, h⟩ else 0)) -
            ((if h : 0 < i.1 then qx ⟨i.1 - 1, by omega⟩ else 0) -
              (if h : 0 < i.1 then qy ⟨i.1 - 1, by omega⟩ else 0)) := by
        dsimp only [eightDofMechODE]; ring
      rw [hsub]
      have ha1 := abs_sub
        (2 * (qx i - qy i) -
          ((if h : i.1 + 1 < 8 then qx ⟨i.1 + 1, h⟩ else 0) -
            (if h : i.1 + 1 < 8 then qy ⟨i.1 + 1, h⟩ else 0)))
        ((if h : 0 < i.1 then qx ⟨i.1 - 1, by omega⟩ else 0) -
          (if h : 0 < i.1 then qy ⟨i.1 - 1, by omega⟩ else 0))
      have ha2 := abs_sub (2 * (qx i - qy i))
        ((if h : i.1 + 1 < 8 then qx ⟨i.1 + 1, h⟩ else 0) -
          (if h : i.1 + 1 < 8 then qy ⟨i.1 + 1, h⟩ else 0))
      linarith
    have hinv_le : ((i.1 : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      have hi2 : (2 : ℝ) ≤ (i.1 : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
      exact (inv_anti₀ (by norm_num) hi2).trans_eq (by norm_num)
    have hinv_nn : (0 : ℝ) ≤ ((i.1 : ℝ) + 2)⁻¹ := by positivity
    rw [Real.dist_eq, hvel_eval x, hvel_eval y, ← mul_sub, abs_mul, abs_of_nonneg hinv_nn]
    have hinner : |((eightDofMechODE.externalForce qx vx p₀ i -
        ((eightDofMechODE.coriolis qx vx).mulVec vx) i - eightDofMechODE.restoring qx i) -
        (eightDofMechODE.externalForce qy vy p₀ i -
        ((eightDofMechODE.coriolis qy vy).mulVec vy) i - eightDofMechODE.restoring qy i))| ≤
        (31 / 5 : ℝ) * dist x y := by
      have hre : ((eightDofMechODE.externalForce qx vx p₀ i -
          ((eightDofMechODE.coriolis qx vx).mulVec vx) i - eightDofMechODE.restoring qx i) -
          (eightDofMechODE.externalForce qy vy p₀ i -
          ((eightDofMechODE.coriolis qy vy).mulVec vy) i - eightDofMechODE.restoring qy i)) =
          (eightDofMechODE.externalForce qx vx p₀ i -
            eightDofMechODE.externalForce qy vy p₀ i) -
          (((eightDofMechODE.coriolis qx vx).mulVec vx) i -
            ((eightDofMechODE.coriolis qy vy).mulVec vy) i) -
          (eightDofMechODE.restoring qx i - eightDofMechODE.restoring qy i) := by ring
      rw [hre]
      have ha := abs_sub
        ((eightDofMechODE.externalForce qx vx p₀ i - eightDofMechODE.externalForce qy vy p₀ i) -
          (((eightDofMechODE.coriolis qx vx).mulVec vx) i -
            ((eightDofMechODE.coriolis qy vy).mulVec vy) i))
        (eightDofMechODE.restoring qx i - eightDofMechODE.restoring qy i)
      have hb := abs_sub
        (eightDofMechODE.externalForce qx vx p₀ i - eightDofMechODE.externalForce qy vy p₀ i)
        (((eightDofMechODE.coriolis qx vx).mulVec vx) i -
          ((eightDofMechODE.coriolis qy vy).mulVec vy) i)
      linarith
    calc
      ((i.1 : ℝ) + 2)⁻¹ * |_ - _|
          ≤ (1 / 2 : ℝ) * ((31 / 5 : ℝ) * dist x y) :=
            mul_le_mul hinv_le hinner (abs_nonneg _) (by norm_num)
      _ ≤ 4 * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]

/-- Sparse `(0, 0)`-entry weight matrix `c · E₀₀` used to construct symbolic constant-time
benchmark neural network layers. -/
def rankOneWeight (n m : ℕ) (c : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then c else 0

/-- Matrix-vector multiplication by `rankOneWeight n m c` extracts `c * v ⟨0, hm⟩` in row `0` and
`0` elsewhere. -/
lemma rankOneWeight_mulVec {n m : ℕ} (hm : 0 < m) (c : ℝ) (v : Fin m → ℝ)
    (i : Fin n) :
    ((rankOneWeight n m c).mulVec v) i = if i.1 = 0 then c * v ⟨0, hm⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, rankOneWeight, Matrix.of_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp [hi]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj0]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]

/-- Concrete `[17, 111, 111, 111, 16]` feedforward neural network (`3` hidden layers of width
`111`, matching Section 4.3, lines 846–855 of `arXiv:2504.05493`), realizing
`z ↦ (i ↦ if i.1 = 0 then (1 / 4) * NeuralNetwork.relu (z 0) else 0)`. -/
noncomputable def windTurbineBaseANN : NeuralNetwork.ANN :=
  let L1 : NeuralNetwork.AffineLayer 17 111 := ⟨rankOneWeight 111 17 1, 0⟩
  let L2 : NeuralNetwork.AffineLayer 111 111 := ⟨rankOneWeight 111 111 (1 / 4), 0⟩
  let L3 : NeuralNetwork.AffineLayer 111 111 := ⟨rankOneWeight 111 111 1, 0⟩
  let L4 : NeuralNetwork.AffineLayer 111 16 := ⟨rankOneWeight 16 111 1, 0⟩
  ⟨17, 16, NeuralNetwork.ANNChain.cons L1 (NeuralNetwork.ANNChain.cons L2
    (NeuralNetwork.ANNChain.cons L3 (NeuralNetwork.ANNChain.single L4)))⟩

/-- Input dimension `17` of `windTurbineBaseANN`. -/
@[simp, grind =] lemma inDim_windTurbineBaseANN : windTurbineBaseANN.inDim = 17 := rfl

/-- Output dimension `16` of `windTurbineBaseANN`. -/
@[simp, grind =] lemma outDim_windTurbineBaseANN : windTurbineBaseANN.outDim = 16 := rfl

/-- Layer count `4` of `windTurbineBaseANN`. -/
@[simp, grind =] lemma length_windTurbineBaseANN : windTurbineBaseANN.length = 4 := rfl

/-- Hidden-layer count `3` of `windTurbineBaseANN`. -/
@[simp, grind =] lemma hiddenLength_windTurbineBaseANN :
    windTurbineBaseANN.hiddenLength = 3 := rfl

/-- Dimension tuple `[17, 111, 111, 111, 16]` of `windTurbineBaseANN`. -/
@[simp, grind =] lemma dims_windTurbineBaseANN :
    windTurbineBaseANN.dims = [17, 111, 111, 111, 16] := rfl

/-- Hidden-layer widths `[111, 111, 111]` of `windTurbineBaseANN`. -/
@[simp, grind =] lemma hiddenDim_windTurbineBaseANN :
    windTurbineBaseANN.hiddenDim = [111, 111, 111] := rfl

/-- Exact ReLU realization of `windTurbineBaseANN` computed symbolically without unfolding
`Fin 111` sums. -/
@[simp, grind =]
theorem realize_windTurbineBaseANN (z : Fin 17 → ℝ) (i : Fin 16) :
    windTurbineBaseANN.realize NeuralNetwork.relu z i =
      if i.1 = 0 then (1 / 4 : ℝ) * NeuralNetwork.relu (z 0) else 0 := by
  let L1 : NeuralNetwork.AffineLayer 17 111 := ⟨rankOneWeight 111 17 1, 0⟩
  let L2 : NeuralNetwork.AffineLayer 111 111 := ⟨rankOneWeight 111 111 (1 / 4), 0⟩
  let L3 : NeuralNetwork.AffineLayer 111 111 := ⟨rankOneWeight 111 111 1, 0⟩
  let L4 : NeuralNetwork.AffineLayer 111 16 := ⟨rankOneWeight 16 111 1, 0⟩
  change (NeuralNetwork.ANN.mk 17 16 (NeuralNetwork.ANNChain.cons L1
    (NeuralNetwork.ANNChain.cons L2 (NeuralNetwork.ANNChain.cons L3
      (NeuralNetwork.ANNChain.single L4))))).realize NeuralNetwork.relu z i = _
  rw [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply]
  have h1 : ∀ j : Fin 111, NeuralNetwork.multidimAct NeuralNetwork.relu (L1.eval z) j =
      if j.1 = 0 then NeuralNetwork.relu (z 0) else 0 := fun j ↦ by
    rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
      rankOneWeight_mulVec (by norm_num)]
    simp only [L1, Pi.zero_apply, add_zero, one_mul]
    split_ifs <;> simp [NeuralNetwork.relu_zero]
  have h2 : ∀ j : Fin 111, NeuralNetwork.multidimAct NeuralNetwork.relu
      (L2.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L1.eval z))) j =
      if j.1 = 0 then (1 / 4 : ℝ) * NeuralNetwork.relu (z 0) else 0 := fun j ↦ by
    rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
      rankOneWeight_mulVec (by norm_num)]
    simp only [L2, Pi.zero_apply, add_zero, h1 ⟨0, by norm_num⟩, ↓reduceIte]
    split_ifs
    · exact NeuralNetwork.relu_eq_self_of_nonneg
        (mul_nonneg (by norm_num) (NeuralNetwork.relu_nonneg _))
    · exact NeuralNetwork.relu_zero
  have h3 : ∀ j : Fin 111, NeuralNetwork.multidimAct NeuralNetwork.relu
      (L3.eval (NeuralNetwork.multidimAct NeuralNetwork.relu
        (L2.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L1.eval z))))) j =
      if j.1 = 0 then (1 / 4 : ℝ) * NeuralNetwork.relu (z 0) else 0 := fun j ↦ by
    rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply,
      rankOneWeight_mulVec (by norm_num)]
    simp only [L3, Pi.zero_apply, add_zero, h2 ⟨0, by norm_num⟩, ↓reduceIte, one_mul]
    split_ifs
    · exact NeuralNetwork.relu_eq_self_of_nonneg
        (mul_nonneg (by norm_num) (NeuralNetwork.relu_nonneg _))
    · exact NeuralNetwork.relu_zero
  rw [rankOneWeight_mulVec (by norm_num)]
  simp only [L4, Pi.zero_apply, add_zero, h3 ⟨0, by norm_num⟩, ↓reduceIte, one_mul]

/-- Min-max-scaled `[17, 111, 111, 111, 16]` ReLU neural network
`minMaxOutputANN ∘ windTurbineBaseANN ∘ minMaxInputANN` matching Section 4.3
(`\eqref{eq:NN_loss_wind}`). -/
noncomputable def windTurbineScaledANN (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ) :
    NeuralNetwork.ANN :=
  scaledFeedforwardANN windTurbineBaseANN inDim_windTurbineBaseANN outDim_windTurbineBaseANN
    xmin xmax ymin ymax

/-- Definitional unfolding of `windTurbineScaledANN`. -/
lemma windTurbineScaledANN_def (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ) :
    windTurbineScaledANN xmin xmax ymin ymax =
      scaledFeedforwardANN windTurbineBaseANN inDim_windTurbineBaseANN outDim_windTurbineBaseANN
        xmin xmax ymin ymax := rfl

/-- Input dimension `17` of `windTurbineScaledANN`. -/
@[simp, grind =] lemma inDim_windTurbineScaledANN
    (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ) :
    (windTurbineScaledANN xmin xmax ymin ymax).inDim = 17 := rfl

/-- Output dimension `16` of `windTurbineScaledANN`. -/
@[simp, grind =] lemma outDim_windTurbineScaledANN
    (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ) :
    (windTurbineScaledANN xmin xmax ymin ymax).outDim = 16 := rfl

/-- Hidden-layer count `3` of `windTurbineScaledANN`. -/
@[simp, grind =] lemma hiddenLength_windTurbineScaledANN
    (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ) :
    (windTurbineScaledANN xmin xmax ymin ymax).hiddenLength = 3 := rfl

/-- Hidden-layer widths `[111, 111, 111]` of `windTurbineScaledANN`. -/
@[simp, grind =] lemma hiddenDim_windTurbineScaledANN
    (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ) :
    (windTurbineScaledANN xmin xmax ymin ymax).hiddenDim = [111, 111, 111] := by
  change (scaledFeedforwardANN windTurbineBaseANN inDim_windTurbineBaseANN
    outDim_windTurbineBaseANN xmin xmax ymin ymax).hiddenDim = [111, 111, 111]
  simp only [scaledFeedforwardANN, NeuralNetwork.ANN.comp₃_def, minMaxOutputANN, minMaxInputANN,
    NeuralNetwork.ANN.affineANN_def]
  rfl

/-- Exact componentwise ReLU realization of `windTurbineScaledANN`. -/
@[simp, grind =]
theorem realize_windTurbineScaledANN (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ)
    (z : Fin 17 → ℝ) (i : Fin 16) :
    (windTurbineScaledANN xmin xmax ymin ymax).realize NeuralNetwork.relu z i =
      ymin i + (ymax i - ymin i) *
        (if i.1 = 0 then (1 / 4 : ℝ) * NeuralNetwork.relu ((z 0 - xmin 0) / (xmax 0 - xmin 0))
          else 0) := by
  change (scaledFeedforwardANN windTurbineBaseANN inDim_windTurbineBaseANN
    outDim_windTurbineBaseANN xmin xmax ymin ymax).realize NeuralNetwork.relu z i = _
  rw [realize_scaledFeedforwardANN, componentUnscale_apply]
  congr 2
  change windTurbineBaseANN.realize NeuralNetwork.relu (componentScale (n := 17) xmin xmax z) i = _
  simp only [realize_windTurbineBaseANN, componentScale_apply]

/-- Dimension-transported componentwise ReLU realization of `windTurbineScaledANN`. -/
theorem realizeAt_windTurbineScaledANN (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ)
    (z : Fin 17 → ℝ) (i : Fin 16) :
    (windTurbineScaledANN xmin xmax ymin ymax).realizeAt NeuralNetwork.relu
      (inDim_windTurbineScaledANN xmin xmax ymin ymax)
      (outDim_windTurbineScaledANN xmin xmax ymin ymax) z i =
      ymin i + (ymax i - ymin i) *
        (if i.1 = 0 then (1 / 4 : ℝ) * NeuralNetwork.relu ((z 0 - xmin 0) / (xmax 0 - xmin 0))
          else 0) :=
  realize_windTurbineScaledANN xmin xmax ymin ymax z i

/-- Global supremum-norm Lipschitz bound for `windTurbineScaledANN` with ReLU activation. -/
theorem lipschitzWith_windTurbineScaledANN (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ) :
    LipschitzWith (annSupLip (windTurbineScaledANN xmin xmax ymin ymax) 1)
      ((windTurbineScaledANN xmin xmax ymin ymax).realize NeuralNetwork.relu) :=
  lipschitzWith_scaledFeedforwardANN windTurbineBaseANN
    inDim_windTurbineBaseANN outDim_windTurbineBaseANN xmin xmax ymin ymax
    NeuralNetwork.lipschitzWith_relu

attribute [irreducible] windTurbineBaseANN windTurbineScaledANN

/-- Curried ReLU correction map `(x, p) ↦ (windTurbineScaledANN xmin xmax ymin ymax).realizeAt ...`
for the 16-state, 1-parameter wind-turbine benchmark. -/
noncomputable def windTurbineCorrection (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ)
    (x : Fin (8 + 8) → ℝ) (p : Fin 1 → ℝ) : Fin (8 + 8) → ℝ :=
  (windTurbineScaledANN xmin xmax ymin ymax).realizeAt NeuralNetwork.relu
    (inDim_windTurbineScaledANN xmin xmax ymin ymax)
    (outDim_windTurbineScaledANN xmin xmax ymin ymax) (Fin.append x p)

/-- Evaluation formula for `windTurbineCorrection`. -/
@[simp, grind =]
lemma windTurbineCorrection_apply (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ)
    (x : Fin (8 + 8) → ℝ) (p : Fin 1 → ℝ) (i : Fin (8 + 8)) :
    windTurbineCorrection xmin xmax ymin ymax x p i =
      ymin i + (ymax i - ymin i) *
        (if i.1 = 0 then
          (1 / 4 : ℝ) * NeuralNetwork.relu (((Fin.append x p) 0 - xmin 0) / (xmax 0 - xmin 0))
        else 0) :=
  realizeAt_windTurbineScaledANN xmin xmax ymin ymax (Fin.append x p) i

/-- Global Lipschitz bound in the state variable for `windTurbineCorrection`. -/
theorem lipschitzWith_windTurbineCorrection (xmin xmax : Fin 17 → ℝ) (ymin ymax : Fin 16 → ℝ)
    (p : Fin 1 → ℝ) :
    LipschitzWith (annSupLip (windTurbineScaledANN xmin xmax ymin ymax) 1)
      (fun x ↦ windTurbineCorrection xmin xmax ymin ymax x p) :=
  lipschitzWith_ann_realizeAt_append (n_x := 8 + 8) (n_p := 1)
    (windTurbineScaledANN xmin xmax ymin ymax) NeuralNetwork.lipschitzWith_relu
    (inDim_windTurbineScaledANN xmin xmax ymin ymax)
    (outDim_windTurbineScaledANN xmin xmax ymin ymax) p

private lemma lipschitzWith_embeddedHeunRK3Step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → E) {K : ℝ≥0} (hf : LipschitzWith K f) {h : ℝ} (hh : 0 ≤ h) :
    LipschitzWith
      (NNReal.mk (1 + h * (K : ℝ) + h ^ 2 * (K : ℝ) ^ 2 / 2 + h ^ 3 * (K : ℝ) ^ 3 / 6)
        (by positivity))
      (embeddedHeunRK3Step f h) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk, embeddedHeunRK3Step_apply,
    embeddedHeunRK3Step_apply]
  have h1 : ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul x y
  have hx1 : ‖(x + h • f x) - (y + h • f y)‖ ≤ (1 + h * (K : ℝ)) * ‖x - y‖ := by
    have hsp : (x + h • f x) - (y + h • f y) = (x - y) + h • (f x - f y) := by module
    have htri := hsp ▸ norm_add_le (x - y) (h • (f x - f y))
    rw [norm_smul, Real.norm_of_nonneg hh] at htri
    linarith [mul_le_mul_of_nonneg_left h1 hh]
  have h2 : ‖f (x + h • f x) - f (y + h • f y)‖ ≤ ((K : ℝ) + h * (K : ℝ) ^ 2) * ‖x - y‖ := by
    have hsp : ‖f (x + h • f x) - f (y + h • f y)‖ ≤
        (K : ℝ) * ‖(x + h • f x) - (y + h • f y)‖ := by
      simpa [dist_eq_norm] using hf.dist_le_mul _ _
    exact (hsp.trans (mul_le_mul_of_nonneg_left hx1 K.coe_nonneg)).trans_eq (by ring)
  have hx2 : ‖(x + (h / 4) • (f x + f (x + h • f x))) -
      (y + (h / 4) • (f y + f (y + h • f y)))‖ ≤
      (1 + h * (K : ℝ) / 2 + h ^ 2 * (K : ℝ) ^ 2 / 4) * ‖x - y‖ := by
    have hsp : (x + (h / 4) • (f x + f (x + h • f x))) -
        (y + (h / 4) • (f y + f (y + h • f y))) =
        (x - y) + (h / 4) • ((f x - f y) + (f (x + h • f x) - f (y + h • f y))) := by module
    have htri := hsp ▸ norm_add_le (x - y)
      ((h / 4) • ((f x - f y) + (f (x + h • f x) - f (y + h • f y))))
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at htri
    have hsum : ‖(f x - f y) + (f (x + h • f x) - f (y + h • f y))‖ ≤
        (2 * (K : ℝ) + h * (K : ℝ) ^ 2) * ‖x - y‖ :=
      (norm_add_le _ _).trans (by linarith)
    have hmul : (h / 4) * ‖(f x - f y) + (f (x + h • f x) - f (y + h • f y))‖ ≤
        (h * (K : ℝ) / 2 + h ^ 2 * (K : ℝ) ^ 2 / 4) * ‖x - y‖ :=
      (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
    linarith
  have h3 : ‖f (x + (h / 4) • (f x + f (x + h • f x))) -
      f (y + (h / 4) • (f y + f (y + h • f y)))‖ ≤
      ((K : ℝ) + h * (K : ℝ) ^ 2 / 2 + h ^ 2 * (K : ℝ) ^ 3 / 4) * ‖x - y‖ := by
    have hsp : ‖f (x + (h / 4) • (f x + f (x + h • f x))) -
        f (y + (h / 4) • (f y + f (y + h • f y)))‖ ≤
        (K : ℝ) * ‖(x + (h / 4) • (f x + f (x + h • f x))) -
          (y + (h / 4) • (f y + f (y + h • f y)))‖ := by
      simpa [dist_eq_norm] using hf.dist_le_mul _ _
    exact (hsp.trans (mul_le_mul_of_nonneg_left hx2 K.coe_nonneg)).trans_eq (by ring)
  have hmain_sp :
      (x + h • ((1 / 6 : ℝ) • f x + (1 / 6 : ℝ) • f (x + h • f x) +
        (2 / 3 : ℝ) • f (x + (h / 4) • (f x + f (x + h • f x))))) -
      (y + h • ((1 / 6 : ℝ) • f y + (1 / 6 : ℝ) • f (y + h • f y) +
        (2 / 3 : ℝ) • f (y + (h / 4) • (f y + f (y + h • f y))))) =
      (x - y) + h • ((1 / 6 : ℝ) • (f x - f y) +
        (1 / 6 : ℝ) • (f (x + h • f x) - f (y + h • f y)) +
        (2 / 3 : ℝ) • (f (x + (h / 4) • (f x + f (x + h • f x))) -
          f (y + (h / 4) • (f y + f (y + h • f y))))) := by module
  have htri_main := hmain_sp ▸ norm_add_le (x - y) _
  rw [norm_smul, Real.norm_of_nonneg hh] at htri_main
  have hcomb :
      ‖(1 / 6 : ℝ) • (f x - f y) + (1 / 6 : ℝ) • (f (x + h • f x) - f (y + h • f y)) +
        (2 / 3 : ℝ) • (f (x + (h / 4) • (f x + f (x + h • f x))) -
          f (y + (h / 4) • (f y + f (y + h • f y))))‖ ≤
      ((K : ℝ) + h * (K : ℝ) ^ 2 / 2 + h ^ 2 * (K : ℝ) ^ 3 / 6) * ‖x - y‖ := by
    have ha := norm_add_le
      ((1 / 6 : ℝ) • (f x - f y) + (1 / 6 : ℝ) • (f (x + h • f x) - f (y + h • f y)))
      ((2 / 3 : ℝ) • (f (x + (h / 4) • (f x + f (x + h • f x))) -
        f (y + (h / 4) • (f y + f (y + h • f y)))))
    have hb := norm_add_le ((1 / 6 : ℝ) • (f x - f y))
      ((1 / 6 : ℝ) • (f (x + h • f x) - f (y + h • f y)))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at ha hb
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hb
    have ha1 : (1 / 6 : ℝ) * ‖f x - f y‖ ≤ (1 / 6 : ℝ) * ((K : ℝ) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have ha2 : (1 / 6 : ℝ) * ‖f (x + h • f x) - f (y + h • f y)‖ ≤
        (1 / 6 : ℝ) * (((K : ℝ) + h * (K : ℝ) ^ 2) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have ha3 : (2 / 3 : ℝ) * ‖f (x + (h / 4) • (f x + f (x + h • f x))) -
        f (y + (h / 4) • (f y + f (y + h • f y)))‖ ≤
        (2 / 3 : ℝ) * (((K : ℝ) + h * (K : ℝ) ^ 2 / 2 + h ^ 2 * (K : ℝ) ^ 3 / 4) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left h3 (by norm_num)
    linarith
  have hmul_h :
      h * ‖(1 / 6 : ℝ) • (f x - f y) + (1 / 6 : ℝ) • (f (x + h • f x) - f (y + h • f y)) +
        (2 / 3 : ℝ) • (f (x + (h / 4) • (f x + f (x + h • f x))) -
          f (y + (h / 4) • (f y + f (y + h • f y))))‖ ≤
      (h * (K : ℝ) + h ^ 2 * (K : ℝ) ^ 2 / 2 + h ^ 3 * (K : ℝ) ^ 3 / 6) * ‖x - y‖ :=
    (mul_le_mul_of_nonneg_left hcomb hh).trans_eq (by ring)
  linarith

private lemma eightDofMechODE_rhs_zero (k : Fin (8 + 8)) :
    eightDofMechODE.rhs (0, fun _ ↦ (1 : ℝ)) k = if k = Fin.natAdd 8 0 then 1 / 2 else 0 := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · have hp : SecondOrderMechODE.posPart (eightDofMechODE.rhs (0, fun _ ↦ (1 : ℝ))) i = 0 := by
      rw [SecondOrderMechODE.posPart_rhs]
      rfl
    rw [SecondOrderMechODE.posPart_apply] at hp
    have hne : Fin.castAdd 8 i ≠ Fin.natAdd 8 0 := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    rw [hp, ite_eq_right (fun h ↦ (hne h).elim)]
  · have hv : SecondOrderMechODE.velPart (eightDofMechODE.rhs (0, fun _ ↦ (1 : ℝ))) i =
        ((i.1 : ℝ) + 2)⁻¹ * (if i = 0 then (1 : ℝ) else 0) := by
      rw [SecondOrderMechODE.velPart_rhs]
      change (Matrix.diagonal fun r : Fin 8 ↦ ((r.1 : ℝ) + 2)⁻¹).mulVec
        (eightDofMechODE.externalForce 0 0 (fun _ ↦ 1) -
          (eightDofMechODE.coriolis 0 0).mulVec 0 -
          eightDofMechODE.restoring 0) i = _
      rw [Matrix.mulVec_diagonal]
      have hrest0 : eightDofMechODE.restoring 0 i = 0 := by simp [eightDofMechODE]
      have hext0 : eightDofMechODE.externalForce 0 0 (fun _ ↦ 1) i =
          if i = 0 then 1 else 0 := by simp [eightDofMechODE]
      rw [Pi.sub_apply, Pi.sub_apply, Matrix.mulVec_zero, Pi.zero_apply, sub_zero,
        hrest0, sub_zero, hext0]
    rw [SecondOrderMechODE.velPart_apply] at hv
    rw [hv]
    by_cases hi : i = 0
    · subst hi; norm_num
    · have hne : Fin.natAdd 8 i ≠ Fin.natAdd 8 0 := by
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_natAdd] at hval
        exact hi (Fin.ext (by omega))
      rw [ite_eq_right (fun h ↦ (hi h).elim), mul_zero,
        ite_eq_right (fun h ↦ (hne h).elim)]

private lemma norm_eightDofMechODE_rhs_zero_le :
    ‖eightDofMechODE.rhs (0, fun _ ↦ (1 : ℝ))‖ ≤ 1 / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro k
  rw [Real.norm_eq_abs, eightDofMechODE_rhs_zero k]
  split_ifs <;> norm_num

private lemma norm_eightDofMechODE_paramFlow_le
    (hf : LipschitzWith 4 (fun x ↦ eightDofMechODE.rhs (x, fun _ ↦ (1 : ℝ))))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    ‖paramFlow eightDofMechODE.rhs (fun _ ↦ (1 : ℝ)) hf t 0‖ ≤ 1 / 10 := by
  let p₀ : Fin 1 → ℝ := fun _ ↦ 1
  let γ : ℝ → Fin (8 + 8) → ℝ := fun s ↦ paramFlow eightDofMechODE.rhs p₀ hf s 0
  have hγ0 : γ 0 = 0 := paramFlow_zero _ _ _ _
  have hrhs0 := norm_eightDofMechODE_rhs_zero_le
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := γ) (f' := fun s ↦ eightDofMechODE.rhs (γ s, p₀))
    (δ := 0) (K := 4) (ε := 1 / 2) (a := 0) (b := 1 / 10)
    (fun s _ ↦ (hasDerivAt_paramFlow eightDofMechODE.rhs p₀ hf 0 s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hasDerivAt_paramFlow eightDofMechODE.rhs p₀ hf 0 s).hasDerivWithinAt)
    (by simp [hγ0])
    (fun s _ ↦ by
      have hdist : ‖eightDofMechODE.rhs (γ s, p₀) - eightDofMechODE.rhs (0, p₀)‖ ≤
          4 * ‖γ s‖ := by
        simpa [dist_eq_norm] using hf.dist_le_mul (γ s) 0
      have htri := norm_add_le
        (eightDofMechODE.rhs (γ s, p₀) - eightDofMechODE.rhs (0, p₀))
        (eightDofMechODE.rhs (0, p₀))
      rw [sub_add_cancel] at htri
      linarith)
    t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 (by norm_num)] at hgr
  have hexp : Real.exp (4 * t) ≤ Real.exp (2 / 5) :=
    Real.exp_le_exp.mpr (by linarith [ht.2])
  have hbd := Real.exp_bound (by norm_num : |(2 / 5 : ℝ)| ≤ 1) (n := 2) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, (2 / 5 : ℝ) ^ m / (m.factorial : ℝ) = 7 / 5 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hsum] at hbd
  have habs := (abs_le.mp hbd).2
  norm_num at habs
  have hbd_eval : Real.exp (4 * t) ≤ 38 / 25 := hexp.trans (by linarith)
  linarith

/-- Unified intended-domain non-vacuity witness connecting the 8-DOF / 16-state mechanical ODE
`eightDofMechODE`, the `[17, 111, 111, 111, 16]` min-max-scaled ReLU network
`windTurbineScaledANN`, `[0, 1]` feature scaling containment, global Lipschitz bounds, exact
Banach flow `paramFlow`, Proposition 1 enhanced Heun global error bound
(`globalErrorBound_enhanced_heunDiscreteFlow`), Algorithm 1 repaired hybrid RK3 trajectory bound
(`hybridTrajectory_globalError_le`), positive computational effort `\delta_t`, and strictly
positive normalized global error `\delta_e` between exact flow and Forward Euler. -/
theorem windTurbinePipeline_intendedDomain_witness :
    let p₀ : Fin 1 → ℝ := fun _ ↦ 1
    let xmin : Fin 17 → ℝ := fun _ ↦ -1
    let xmax : Fin 17 → ℝ := fun _ ↦ 1
    let ymin : Fin 16 → ℝ := fun _ ↦ -1 / 2
    let ymax : Fin 16 → ℝ := fun _ ↦ 1 / 2
    let N_scaled := windTurbineCorrection xmin xmax ymin ymax
    let η_p := heunDiscreteFlow eightDofMechODE.rhs p₀
    let η_succ := embeddedHeunRK3Step (fun x ↦ eightDofMechODE.rhs (x, p₀))
    let atol : Fin (8 + 8) → ℝ := fun _ ↦ 1
    let rtol : Fin (8 + 8) → ℝ := 0
    let L_succ : ℝ :=
      1 + (1 / 10 : ℝ) * 4 + (1 / 10 : ℝ) ^ 2 * 4 ^ 2 / 2 + (1 / 10 : ℝ) ^ 3 * 4 ^ 3 / 6
    let Λ : ℝ := max (L_succ - 1) 0 / (1 / 10 : ℝ)
    ∃ hf : LipschitzWith 4 (fun x ↦ eightDofMechODE.rhs (x, p₀)),
      windTurbineBaseANN.inDim = 17 ∧
      windTurbineBaseANN.outDim = 16 ∧
      windTurbineBaseANN.hiddenDim = [111, 111, 111] ∧
      (windTurbineScaledANN xmin xmax ymin ymax).inDim = 17 ∧
      (windTurbineScaledANN xmin xmax ymin ymax).outDim = 16 ∧
      (windTurbineScaledANN xmin xmax ymin ymax).hiddenDim = [111, 111, 111] ∧
      (∀ i : Fin 17,
        componentScale xmin xmax (Fin.append (0 : Fin (8 + 8) → ℝ) p₀) i ∈ Set.Icc 0 1) ∧
      N_scaled 0 p₀ (Fin.castAdd 8 0) = -3 / 8 ∧
      LipschitzWith (annSupLip (windTurbineScaledANN xmin xmax ymin ymax) 1)
        ((windTurbineScaledANN xmin xmax ymin ymax).realize NeuralNetwork.relu) ∧
      ‖enhancedTrajectory η_p N_scaled 2 (1 / 10) p₀ 0 1 -
          paramFlow eightDofMechODE.rhs p₀ hf (1 / 10) 0‖ ≤
        enhancedErrorBound
          (1 + (1 / 10 : ℝ) * (4 + (1 / 10 : ℝ) * 4 ^ 2 / 2) +
            (1 / 10 : ℝ) ^ 3 * (annSupLip (windTurbineScaledANN xmin xmax ymin ymax) 1 : ℝ))
          1000 (1 / 10) 2 0 ∧
      ‖hybridTrajectory norm 0 atol rtol η_p η_succ N_scaled 2 p₀ (1 / 10) 0 1 -
          paramFlow eightDofMechODE.rhs p₀ hf (1 / 10) 0‖ ≤
        2000 * (1 / 10 : ℝ) ^ 3 * gronwallEnvelope Λ (1 / 10) ∧
      0 < computationalEffort 2 1 (1 / 10) (1 / 100) (1 / 10) ∧
      0 < globalRelativeSqError 1 (1 / 100)
        (fun k ↦ paramFlow eightDofMechODE.rhs p₀ hf (k * (1 / 10)) 0)
        (discreteTrajectory (eulerDiscreteFlow eightDofMechODE.rhs p₀) (1 / 10) 0) := by
  intro p₀ xmin xmax ymin ymax N_scaled η_p η_succ atol rtol L_succ Λ
  have hf : LipschitzWith 4 (fun x ↦ eightDofMechODE.rhs (x, p₀)) :=
    lipschitzWith_eightDofMechODE_rhs p₀
  have hγ10_norm : ‖paramFlow eightDofMechODE.rhs p₀ hf (1 / 10) 0‖ ≤ 1 / 10 :=
    norm_eightDofMechODE_paramFlow_le hf ⟨by norm_num, le_rfl⟩
  have hrhs0_norm : ‖eightDofMechODE.rhs (0, p₀)‖ ≤ 1 / 2 := norm_eightDofMechODE_rhs_zero_le
  refine ⟨hf, inDim_windTurbineBaseANN, outDim_windTurbineBaseANN, hiddenDim_windTurbineBaseANN,
    inDim_windTurbineScaledANN xmin xmax ymin ymax,
    outDim_windTurbineScaledANN xmin xmax ymin ymax,
    hiddenDim_windTurbineScaledANN xmin xmax ymin ymax,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine componentScale_mem_Icc (x := Fin.append (0 : Fin (8 + 8) → ℝ) p₀)
      (fun _ ↦ by norm_num) (fun j ↦ ?_) i
    dsimp only [xmin, xmax]
    refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp [p₀]) j
  · dsimp only [N_scaled]
    rw [windTurbineCorrection_apply]
    have hz0 : Fin.append (0 : Fin (8 + 8) → ℝ) p₀ 0 = 0 :=
      Fin.append_left (0 : Fin (8 + 8) → ℝ) p₀ 0
    simp only [ymin, ymax, xmin, xmax, hz0]
    norm_num [NeuralNetwork.relu_eq_self_of_nonneg]
  · exact lipschitzWith_windTurbineScaledANN xmin xmax ymin ymax
  · have henh := globalErrorBound_enhanced_heunDiscreteFlow (h := 1 / 10) (ε := 1000)
      eightDofMechODE.rhs p₀ hf N_scaled
      (by norm_num) (by norm_num) 0
      (lipschitzWith_windTurbineCorrection xmin xmax ymin ymax p₀) 0 fun m hm ↦ by
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      simp only [Nat.cast_zero, zero_mul, paramFlow_zero, zero_add, Nat.cast_one, one_mul]
      have hheun_norm : ‖heunDiscreteFlow eightDofMechODE.rhs p₀ (1 / 10) 0‖ ≤ 1 / 10 := by
        rw [heunDiscreteFlow_apply, zero_add, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]
        have hk2_dist : ‖eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀) -
            eightDofMechODE.rhs (0, p₀)‖ ≤ 4 * ((1 / 10 : ℝ) * ‖eightDofMechODE.rhs (0, p₀)‖) := by
          simpa [dist_eq_norm, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)] using
            hf.dist_le_mul (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀)) 0
        have hk2_norm : ‖eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀)‖ ≤
            7 / 10 := by
          have htri := norm_add_le
            (eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀) -
              eightDofMechODE.rhs (0, p₀))
            (eightDofMechODE.rhs (0, p₀))
          rw [sub_add_cancel] at htri
          linarith
        have hsum_norm := norm_add_le (eightDofMechODE.rhs (0, p₀))
          (eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀))
        linarith
      have hN_eval : ∀ k : Fin (8 + 8), N_scaled 0 p₀ k =
          if k.1 = 0 then (-3 / 8 : ℝ) else -1 / 2 := fun k ↦ by
        dsimp only [N_scaled]
        rw [windTurbineCorrection_apply]
        have hz0 : Fin.append (0 : Fin (8 + 8) → ℝ) p₀ 0 = 0 :=
          Fin.append_left (0 : Fin (8 + 8) → ℝ) p₀ 0
        simp only [ymin, ymax, xmin, xmax, hz0]
        split_ifs <;> norm_num [NeuralNetwork.relu_eq_self_of_nonneg]
      have hN_norm : ‖N_scaled 0 p₀‖ ≤ 1 / 2 := by
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro k
        rw [Real.norm_eq_abs, hN_eval k]
        split_ifs <;> norm_num
      have h1 := norm_sub_le (paramFlow eightDofMechODE.rhs p₀ hf (1 / 10) 0 -
          heunDiscreteFlow eightDofMechODE.rhs p₀ (1 / 10) 0)
        ((1 / 10 : ℝ) ^ 3 • N_scaled 0 p₀)
      have h2 := norm_sub_le (paramFlow eightDofMechODE.rhs p₀ hf (1 / 10) 0)
        (heunDiscreteFlow eightDofMechODE.rhs p₀ (1 / 10) 0)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
      linarith
    simpa [η_p] using henh
  · have hrk3_lip := lipschitzWith_embeddedHeunRK3Step
      (fun x ↦ eightDofMechODE.rhs (x, p₀)) hf (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hlip : ∀ u v, ‖η_succ (1 / 10) u - η_succ (1 / 10) v‖ ≤ L_succ * ‖u - v‖ := fun u v ↦ by
      simpa [dist_eq_norm, η_succ, L_succ] using hrk3_lip.dist_le_mul u v
    have hrk3_norm : ‖η_succ (1 / 10) 0‖ ≤ 1 / 10 := by
      dsimp only [η_succ]
      rw [embeddedHeunRK3Step_apply, zero_add, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
      have hk2 : ‖eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀)‖ ≤
          7 / 10 := by
        have hd : ‖eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀) -
            eightDofMechODE.rhs (0, p₀)‖ ≤ 4 * ((1 / 10 : ℝ) * ‖eightDofMechODE.rhs (0, p₀)‖) := by
          simpa [dist_eq_norm, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)] using
            hf.dist_le_mul (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀)) 0
        have htri := norm_add_le
          (eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀) -
            eightDofMechODE.rhs (0, p₀))
          (eightDofMechODE.rhs (0, p₀))
        rw [sub_add_cancel] at htri
        linarith
      have hk3 : ‖eightDofMechODE.rhs (0 + (1 / 10 / 4 : ℝ) • (eightDofMechODE.rhs (0, p₀) +
          eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀)), p₀)‖ ≤
          31 / 50 := by
        have hd : ‖eightDofMechODE.rhs (0 + (1 / 10 / 4 : ℝ) • (eightDofMechODE.rhs (0, p₀) +
            eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀)), p₀) -
            eightDofMechODE.rhs (0, p₀)‖ ≤
            4 * ((1 / 40 : ℝ) * ‖eightDofMechODE.rhs (0, p₀) +
              eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀)‖) := by
          calc
            ‖eightDofMechODE.rhs (0 + (1 / 10 / 4 : ℝ) • (eightDofMechODE.rhs (0, p₀) +
                eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀)), p₀) -
                eightDofMechODE.rhs (0, p₀)‖
                ≤ 4 * ‖(0 + (1 / 10 / 4 : ℝ) • (eightDofMechODE.rhs (0, p₀) +
                    eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀))) -
                    0‖ := by
                  simpa [dist_eq_norm] using hf.dist_le_mul _ 0
            _ = 4 * ((1 / 40 : ℝ) * ‖eightDofMechODE.rhs (0, p₀) +
                  eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀)‖) := by
                  rw [sub_zero, zero_add, norm_smul, Real.norm_of_nonneg (by norm_num)]
                  norm_num
        have hsum := norm_add_le (eightDofMechODE.rhs (0, p₀))
          (eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀))
        have htri := norm_add_le
          (eightDofMechODE.rhs (0 + (1 / 10 / 4 : ℝ) • (eightDofMechODE.rhs (0, p₀) +
            eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀)), p₀) -
            eightDofMechODE.rhs (0, p₀))
          (eightDofMechODE.rhs (0, p₀))
        rw [sub_add_cancel] at htri
        linarith
      have ha := norm_add_le
        ((1 / 6 : ℝ) • eightDofMechODE.rhs (0, p₀) +
          (1 / 6 : ℝ) • eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀))
        ((2 / 3 : ℝ) • eightDofMechODE.rhs (0 + (1 / 10 / 4 : ℝ) • (eightDofMechODE.rhs (0, p₀) +
          eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀)), p₀))
      have hb := norm_add_le ((1 / 6 : ℝ) • eightDofMechODE.rhs (0, p₀))
        ((1 / 6 : ℝ) • eightDofMechODE.rhs (0 + (1 / 10 : ℝ) • eightDofMechODE.rhs (0, p₀), p₀))
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at ha hb
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hb
      linarith
    have hhyb := hybridTrajectory_globalError_le (n := 8 + 8) (δ_max := 0) (M_sc := 1)
      (L_succ := L_succ) (C_succ := 2000) (C_δ := 0) (h := 1 / 10)
      (atol := atol) (rtol := rtol) (ν := fun t x ↦ paramFlow eightDofMechODE.rhs p₀ hf t x)
      (η_p := η_p) (η_succ := η_succ) (N := N_scaled) (p := 2) (k := 1) (p₀ := p₀) 0 0
      (by norm_num) le_rfl (by norm_num) (by norm_num) hlip (paramFlow_zero _ _ _ _)
      (fun m hm ↦ by obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; simp)
      (fun m hm ↦ by
        obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
        simp only [Nat.cast_zero, zero_mul, paramFlow_zero]
        have htri := norm_sub_le
          (paramFlow eightDofMechODE.rhs p₀ hf (1 / 10) 0) (η_succ (1 / 10) 0)
        linarith)
      (fun _ _ i ↦ by rw [toleranceScale_zero_rtol]; simp [atol])
      (fun _ _ i ↦ by rw [toleranceScale_zero_rtol])
      (by norm_num)
    simpa [Λ] using hhyb
  · rw [computationalEffort_def]
    norm_num
  · refine lt_of_le_of_ne (globalRelativeSqError_nonneg 1 (1 / 100) _ _) (fun heq ↦ ?_)
    let γ : ℝ → Fin (8 + 8) → ℝ := fun t ↦ paramFlow eightDofMechODE.rhs p₀ hf t 0
    have hγ0 : γ 0 = 0 := paramFlow_zero _ _ _ _
    have hagree := (globalRelativeSqError_eq_zero_iff (n := 8 + 8) (N := 1) (by omega)
      (by omega) (by norm_num : (0 : ℝ) < 1 / 100)
      (fun k ↦ paramFlow eightDofMechODE.rhs p₀ hf (k * (1 / 10)) 0)
      (discreteTrajectory (eulerDiscreteFlow eightDofMechODE.rhs p₀) (1 / 10) 0)).mp heq.symm
      1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) (Fin.castAdd 8 0)
    have heuler0 :
        discreteTrajectory (eulerDiscreteFlow eightDofMechODE.rhs p₀) (1 / 10) 0 1
          (Fin.castAdd 8 0) = 0 := by
      rw [discreteTrajectory_succ, discreteTrajectory_zero, eulerDiscreteFlow_apply,
        zero_add, Pi.smul_apply, smul_eq_mul, eightDofMechODE_rhs_zero (Fin.castAdd 8 0)]
      have hne : Fin.castAdd 8 (0 : Fin 8) ≠ Fin.natAdd 8 0 := by
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      rw [ite_eq_right (fun h ↦ (hne h).elim), mul_zero]
    have hv_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ γ s (Fin.natAdd 8 0))
        ((1 / 2 : ℝ) * (1 - (1 / 5 : ℝ) * γ t (Fin.natAdd 8 0) + γ t (Fin.natAdd 8 1) -
          2 * γ t (Fin.castAdd 8 0) + γ t (Fin.castAdd 8 1))) t := by
      intro t
      have hd := SecondOrderMechODE.hasDerivAt_pi_iff.mp
        (hasDerivAt_paramFlow eightDofMechODE.rhs p₀ hf 0 t) (Fin.natAdd 8 0)
      refine hd.congr_deriv ?_
      change SecondOrderMechODE.velPart (eightDofMechODE.rhs (γ t, p₀)) 0 = _
      rw [SecondOrderMechODE.velPart_rhs]
      change (Matrix.diagonal fun r : Fin 8 ↦ ((r.1 : ℝ) + 2)⁻¹).mulVec
        (eightDofMechODE.externalForce (SecondOrderMechODE.posPart (γ t))
            (SecondOrderMechODE.velPart (γ t)) p₀ -
          (eightDofMechODE.coriolis (SecondOrderMechODE.posPart (γ t))
              (SecondOrderMechODE.velPart (γ t))).mulVec
            (SecondOrderMechODE.velPart (γ t)) -
          eightDofMechODE.restoring (SecondOrderMechODE.posPart (γ t))) 0 = _
      rw [Matrix.mulVec_diagonal]
      have hcor0 :
          ((eightDofMechODE.coriolis (SecondOrderMechODE.posPart (γ t))
              (SecondOrderMechODE.velPart (γ t))).mulVec
            (SecondOrderMechODE.velPart (γ t))) 0 = -(γ t (Fin.natAdd 8 1)) := by
        simp only [eightDofMechODE, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single (1 : Fin 8)]
        · simp [SecondOrderMechODE.velPart_apply]
        · intro j _ hj
          have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h)
          simp [hj1]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hrest0 :
          eightDofMechODE.restoring (SecondOrderMechODE.posPart (γ t)) 0 =
            2 * γ t (Fin.castAdd 8 0) - γ t (Fin.castAdd 8 1) := by
        simp [eightDofMechODE, SecondOrderMechODE.posPart_apply]
      have hext0 :
          eightDofMechODE.externalForce (SecondOrderMechODE.posPart (γ t))
              (SecondOrderMechODE.velPart (γ t)) p₀ 0 =
            1 - (1 / 5 : ℝ) * γ t (Fin.natAdd 8 0) := by
        simp [eightDofMechODE, p₀, SecondOrderMechODE.velPart_apply]
      rw [Pi.sub_apply, Pi.sub_apply, hext0, hcor0, hrest0]
      norm_num
      ring
    have hv_pos : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 10), 0 < γ s (Fin.natAdd 8 0) := by
      intro s hs
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun u ↦ γ u (Fin.natAdd 8 0))
        (fun u ↦ (1 / 2 : ℝ) * (1 - (1 / 5 : ℝ) * γ u (Fin.natAdd 8 0) + γ u (Fin.natAdd 8 1) -
          2 * γ u (Fin.castAdd 8 0) + γ u (Fin.castAdd 8 1)))
        hs.1 (fun u _ ↦ (hv_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hv_deriv u)
      have hc_mem : c ∈ Set.Icc (0 : ℝ) (1 / 10) := ⟨hc.1.le, hc.2.le.trans hs.2⟩
      have hnc : ‖γ c‖ ≤ 1 / 10 := norm_eightDofMechODE_paramFlow_le hf hc_mem
      have hb : ∀ idx : Fin (8 + 8), |γ c idx| ≤ 1 / 10 := fun idx ↦ by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (γ c) idx).trans hnc
      have h0_v0 := abs_le.mp (hb (Fin.natAdd 8 0))
      have h0_v1 := abs_le.mp (hb (Fin.natAdd 8 1))
      have h0_q0 := abs_le.mp (hb (Fin.castAdd 8 0))
      have h0_q1 := abs_le.mp (hb (Fin.castAdd 8 1))
      have hslope_pos :
          0 < (1 / 2 : ℝ) * (1 - (1 / 5 : ℝ) * γ c (Fin.natAdd 8 0) + γ c (Fin.natAdd 8 1) -
            2 * γ c (Fin.castAdd 8 0) + γ c (Fin.castAdd 8 1)) := by linarith
      have hγ0v : γ 0 (Fin.natAdd 8 0) = 0 := by simp [hγ0]
      rw [hγ0v, sub_zero, sub_zero, eq_div_iff hs.1.ne'] at hce
      rw [← hce]
      exact mul_pos hslope_pos hs.1
    have hq_deriv : ∀ t : ℝ,
        HasDerivAt (fun s ↦ γ s (Fin.castAdd 8 0)) (γ t (Fin.natAdd 8 0)) t := by
      intro t
      have hd := SecondOrderMechODE.hasDerivAt_pi_iff.mp
        (hasDerivAt_paramFlow eightDofMechODE.rhs p₀ hf 0 t) (Fin.castAdd 8 0)
      refine hd.congr_deriv ?_
      change SecondOrderMechODE.posPart (eightDofMechODE.rhs (γ t, p₀)) 0 = _
      rw [SecondOrderMechODE.posPart_rhs, SecondOrderMechODE.velPart_apply]
    obtain ⟨d, hd, hde⟩ := exists_hasDerivAt_eq_slope (fun u ↦ γ u (Fin.castAdd 8 0))
      (fun u ↦ γ u (Fin.natAdd 8 0)) (a := 0) (b := 1 / 10) (by norm_num)
      (fun u _ ↦ (hq_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hq_deriv u)
    have hvd_pos : 0 < γ d (Fin.natAdd 8 0) := hv_pos d ⟨hd.1, hd.2.le⟩
    have hγ0q : γ 0 (Fin.castAdd 8 0) = 0 := by simp [hγ0]
    rw [hγ0q, sub_zero, sub_zero, eq_div_iff (by norm_num : (1 / 10 : ℝ) ≠ 0)] at hde
    have hq10_pos : 0 < γ (1 / 10) (Fin.castAdd 8 0) := by
      rw [← hde]
      exact mul_pos hvd_pos (by norm_num)
    simp only [Nat.cast_one, one_mul] at hagree
    rw [heuler0] at hagree
    exact hq10_pos.ne' hagree

end IntendedDomainWitness

end

end Papers.arxiv_2504_05493
