module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Gómez-Bueno, Manuel Jesús Castro
   Díaz, Carlos Parés, "High-order well-balanced methods for systems of balance laws: a
   control-based approach", arXiv:2505.02047, https://arxiv.org/abs/2505.02047, DOI:
   https://doi.org/10.1016/j.amc.2020.125820. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.ParametricLinear
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Control Formulation, Adjoint Gradient, and Newton Solver for Well-Balanced Balance Laws

Formalization of Sections 2 and 3.1–3.2 of I. Gómez-Bueno, M. J. Castro Díaz, and C. Parés,
*High-order well-balanced methods for systems of balance laws: a control-based approach*
(`2019_wbcontrol.tex`, `arXiv:2505.02047`), over canonical Euclidean
and matrix spaces, `ODE.nonautFlow`, `TauCeti.linearPropagator`, and `Quadrature.UnitRule`.

## Main declarations

- **Control problem and ODE field**
  (Section 2, `\eqref{cauchy_problem_sistema}`–`\eqref{functionG}`):
  - `Papers.arxiv_2505_02047.balanceODEField`,
    `Papers.arxiv_2505_02047.fderiv_apply_balanceODEField`,
    `Papers.arxiv_2505_02047.hasDerivAt_comp_balanceODEField`:
    the stationary-balance vector field $G(U, x) = D_f(U)^{-1} S(U) H_x(x)$ and its equivalence
    with $f(U)_x = S(U) H_x(x)$ when $D_f(U)$ is invertible.
  - `Papers.arxiv_2505_02047.controlFlow`,
    `Papers.arxiv_2505_02047.controlFunctional`,
    `Papers.arxiv_2505_02047.controlDirSlice`:
    the Cauchy-problem solution map $x \mapsto U(x, U_0)$, the cell-average functional
    $\mathcal{F}(U_0) = \frac{1}{\Delta x} \int_0^{\Delta x} U(x, U_0)\, dx$, and the
    directional slice $g(s) = \mathcal{F}(U_0 + s \delta)$.
- **Integration by parts and variational pairing** (`\eqref{ju0_system}`, `\eqref{ju0'_system}`):
  - `Papers.arxiv_2505_02047.integral_comp_eq_adjoint_pairing`,
    `Papers.arxiv_2505_02047.integral_variational_comp_eq_adjoint_pairing`:
    exact integration-by-parts identities pairing primal or tangent trajectories against
    arbitrary $C^1$ test vectors.
- **Backward adjoint system and fundamental matrix** (`\eqref{adjoint_system}`, `\eqref{Lambda}`):
  - `Papers.arxiv_2505_02047.continuousLinearMap_eq_toEuclideanLin`,
    `Papers.arxiv_2505_02047.continuousLinearMap_adjoint_eq_transpose`:
    identification of a continuous linear endomorphism on Euclidean space and its Hilbert adjoint
    with the Jacobian matrix and its transpose.
  - `Papers.arxiv_2505_02047.adjointLinearOp`,
    `Papers.arxiv_2505_02047.adjointVar`,
    `Papers.arxiv_2505_02047.hasDerivAt_adjointVar`,
    `Papers.arxiv_2505_02047.eq_adjointVar_of_hasDerivAt`,
    `Papers.arxiv_2505_02047.eqOn_adjointVar_of_hasDerivWithinAt`,
    `Papers.arxiv_2505_02047.existsUnique_adjointVar`,
    `Papers.arxiv_2505_02047.adjointMatrix`:
    clamped backward linear generator, Duhamel representation of the $j$-th adjoint variable
    $\vec{\lambda}_j$ with $\vec{\lambda}_j(\Delta x) = 0$, existence/uniqueness, and the
    fundamental adjoint matrix $\Lambda(x)$.
- **Control-gradient theorem** (`\eqref{ju0'_system2}`, `\eqref{g'0_system}`):
  - `Papers.arxiv_2505_02047.differentiable_controlFunctional`,
    `Papers.arxiv_2505_02047.fderiv_controlFunctional_eq_integral`,
    `Papers.arxiv_2505_02047.variationalFlow_hasDerivWithinAt`,
    `Papers.arxiv_2505_02047.fderiv_controlFunctional_apply_coord`,
    `Papers.arxiv_2505_02047.hasDerivAt_controlDirSlice_coord`,
    `Papers.arxiv_2505_02047.hasFDerivAt_controlFunctional`,
    `Papers.arxiv_2505_02047.hasDerivAt_controlDirSlice`:
    Fréchet differentiability of $\mathcal{F}$, variational tangent ODE for $\frac{dU}{ds}$, and
    the adjoint gradient formula $D\mathcal{F}(U_0) = \frac{1}{\Delta x} \Lambda(0)^T$.
- **Newton, modified Newton, and discrete quadrature functional** (Sections 3.1–3.2):
  - `Papers.arxiv_2505_02047.newtonControlStep`,
    `Papers.arxiv_2505_02047.newtonControlIterate`,
    `Papers.arxiv_2505_02047.modifiedNewtonControlIterate`,
    `Papers.arxiv_2505_02047.newtonControlStep_fixedPoint`,
    `Papers.arxiv_2505_02047.newtonControlStep_linearSystem`,
    `Papers.arxiv_2505_02047.newtonControlStep_eq_self_iff`,
    `Papers.arxiv_2505_02047.newtonControlIterate_eq_modified_one`,
    `Papers.arxiv_2505_02047.modifiedNewtonControlIterate_linearSystem`:
    exact and modified Newton iterations solving
    $\Lambda(0)^T V_k = \Delta x (\mathcal{F}(U_0^k) - W)$.
  - `Papers.arxiv_2505_02047.discreteControlFunctional`,
    `Papers.arxiv_2505_02047.discreteControlFunctional_eq_evalInterval`,
    `Papers.arxiv_2505_02047.norm_controlFunctional_sub_discreteControlFunctional_le`:
    quadrature approximation $\mathcal{F}_h(U_0) = \sum_{l=0}^M \alpha_l U_{h,l}$ and error bound.
- **Concrete scalar instantiation** (`N = 1`, `G x u = u`, `dx = 1`):
  - `Papers.arxiv_2505_02047.controlFlow_scalarExp`,
    `Papers.arxiv_2505_02047.controlFunctional_scalarExp`,
    `Papers.arxiv_2505_02047.adjointVar_scalarExp`,
    `Papers.arxiv_2505_02047.hasFDerivAt_controlFunctional_scalarExp`,
    `Papers.arxiv_2505_02047.newtonControlIterate_scalarExp_one`.

## Source correspondence

Compiled `2019_wbcontrol.tex` (before `\end{document}`):
- Section 2 (`lines 196–317`):
  - `\label{cauchy_problem_sistema}` (`lines 209–214`) & `\label{functionG}` (`lines 237–239`):
    `balanceODEField`, `fderiv_apply_balanceODEField`, `hasDerivAt_comp_balanceODEField`.
  - `\label{problem}` (`lines 221–223`), `\label{F}` (`lines 225–227`),
    `\label{cauchy_system}` (`lines 229–234`):
    `controlFlow`, `controlFunctional`, `controlFunctional_eq_target_iff_integral`,
    `controlDirSlice`.
  - `\label{ju0_system}` (`lines 256–261`) & `\label{ju0'_system}` (`lines 263–274`):
    `integral_comp_eq_adjoint_pairing`, `integral_variational_comp_eq_adjoint_pairing`.
  - `\label{gradG}` (`lines 276–285`):
    `continuousLinearMap_eq_toEuclideanLin`, `continuousLinearMap_adjoint_eq_transpose`.
  - `\label{adjoint_system}` (`lines 287–293`) & `\label{Lambda}` (`lines 307–311`):
    `adjointLinearOp`, `adjointVar`, `adjointVar_right_end`, `hasDerivAt_adjointVar`,
    `eq_adjointVar_of_hasDerivAt`, `eqOn_adjointVar_of_hasDerivWithinAt`, `adjointMatrix`,
    `toEuclideanLin_adjointMatrix_single`.
  - `\label{ju0'_system2}` (`lines 296–300`) & `\label{g'0_system}` (`lines 303–316`):
    `fderiv_controlFunctional_apply_coord`, `hasDerivAt_controlDirSlice_coord`,
    `hasFDerivAt_controlFunctional`, `hasDerivAt_controlDirSlice`.
- Section 3.1 (`lines 321–357`):
  - Newton's method algorithm & modified Newton method (`lines 326–357`):
    `newtonControlStep`, `newtonControlIterate`, `modifiedNewtonControlIterate`,
    `newtonControlStep_fixedPoint`, `newtonControlStep_linearSystem`,
    `newtonControlIterate_eq_modified_one`, `modifiedNewtonControlIterate_linearSystem`.
- Section 3.2 (`lines 650–665`):
  - Numerical integration & discrete functional $\mathcal{F}_h(U_0)$ (`lines 651–665`):
    `discreteControlFunctional`, `discreteControlFunctional_eq_evalInterval`,
    `norm_controlFunctional_sub_discreteControlFunctional_le`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Matrix InnerProductSpace

namespace Papers.arxiv_2505_02047

/-! ### 1. Control Problem and Stationary-Balance ODE Field -/

section ControlProblem

variable {N : ℕ}

/-- The stationary-balance ODE vector field $G(x, U) = D_f(U)^{-1} S(U) H_x(x)$ associated to
flux `f`, source `S`, and topography derivative `H'`, using `ContinuousLinearMap.inverse`. -/
noncomputable def balanceODEField (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H' : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (fderiv ℝ f U).inverse (H' x • S U)

/-- Unfolding equality for `Papers.arxiv_2505_02047.balanceODEField`. -/
theorem balanceODEField_def (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H' : ℝ → ℝ) :
    balanceODEField f S H' = fun x U ↦ (fderiv ℝ f U).inverse (H' x • S U) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_02047.balanceODEField`. -/
@[simp, grind =]
theorem balanceODEField_apply (f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (H' : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin N)) :
    balanceODEField f S H' x U = (fderiv ℝ f U).inverse (H' x • S U) := rfl

/-- When `fderiv ℝ f U` is invertible, applying it to `balanceODEField f S H' x U` gives
`H' x • S U`. -/
theorem fderiv_apply_balanceODEField
    {f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {H' : ℝ → ℝ}
    {x : ℝ} {U : EuclideanSpace ℝ (Fin N)} (hf : (fderiv ℝ f U).IsInvertible) :
    fderiv ℝ f U (balanceODEField f S H' x U) = H' x • S U :=
  hf.self_apply_inverse _

/-- Equivalence between `U'(x) = balanceODEField f S H' x (U x)` and `f(U)_x = S(U) H_x(x)` when
`f` is differentiable at `U x` with invertible Jacobian. -/
theorem hasDerivAt_comp_balanceODEField
    {f S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {H' : ℝ → ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin N)} {x : ℝ}
    (hf_diff : DifferentiableAt ℝ f (U x)) (hf_inv : (fderiv ℝ f (U x)).IsInvertible)
    (hU : HasDerivAt U (balanceODEField f S H' x (U x)) x) :
    HasDerivAt (fun τ ↦ f (U τ)) (H' x • S (U x)) x :=
  (hf_diff.hasFDerivAt.comp_hasDerivAt x hU).congr_deriv (fderiv_apply_balanceODEField hf_inv)

/-- The Cauchy-problem flow map `x ↦ U(x, U₀)` on `[0, dx]` solving `U'(x) = G x (U x)` with
`U(0) = U₀`. -/
noncomputable def controlFlow
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  ODE.nonautFlow G 0 dx 0 U₀ x

/-- Unfolding equality for `Papers.arxiv_2505_02047.controlFlow`. -/
theorem controlFlow_def (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (dx : ℝ)
    (U₀ : EuclideanSpace ℝ (Fin N)) : controlFlow G dx U₀ = ODE.nonautFlow G 0 dx 0 U₀ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_02047.controlFlow`. -/
theorem controlFlow_apply (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (dx : ℝ)
    (U₀ : EuclideanSpace ℝ (Fin N)) (x : ℝ) :
    controlFlow G dx U₀ x = ODE.nonautFlow G 0 dx 0 U₀ x := rfl

/-- Initial condition `controlFlow G dx U₀ 0 = U₀` whenever `0 ≤ dx`. -/
@[simp, grind =]
theorem controlFlow_zero (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {dx : ℝ} (hdx : 0 ≤ dx) (U₀ : EuclideanSpace ℝ (Fin N)) :
    controlFlow G dx U₀ 0 = U₀ :=
  ODE.nonautFlow_init G ⟨le_rfl, hdx⟩ U₀

/-- Continuity of `controlFlow G dx U₀` on `[0, dx]` under continuity and uniform Lipschitz
continuity of `G`. -/
theorem continuousOn_controlFlow {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (U₀ : EuclideanSpace ℝ (Fin N)) : ContinuousOn (controlFlow G dx U₀) (Icc 0 dx) :=
  ODE.continuousOn_nonautFlow ⟨le_rfl, hdx⟩ hG_cont hG_lip U₀

/-- Picard integral equation for `controlFlow G dx U₀` on `[0, dx]`. -/
theorem controlFlow_eq_integral {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (U₀ : EuclideanSpace ℝ (Fin N)) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    controlFlow G dx U₀ x = U₀ + ∫ s in (0 : ℝ)..x, G s (controlFlow G dx U₀ s) :=
  ODE.nonautFlow_eq_integral ⟨le_rfl, hdx⟩ hG_cont hG_lip U₀ hx

/-- Within-interval derivative of `controlFlow G dx U₀` on `[0, dx]`. -/
theorem hasDerivWithinAt_controlFlow
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (U₀ : EuclideanSpace ℝ (Fin N)) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    HasDerivWithinAt (controlFlow G dx U₀) (G x (controlFlow G dx U₀ x)) (Icc 0 dx) x :=
  ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hdx⟩ hG_cont hG_lip U₀ hx

/-- Interior derivative of `controlFlow G dx U₀` on `(0, dx)`. -/
theorem hasDerivAt_controlFlow {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (U₀ : EuclideanSpace ℝ (Fin N)) {x : ℝ} (hx : x ∈ Ioo 0 dx) :
    HasDerivAt (controlFlow G dx U₀) (G x (controlFlow G dx U₀ x)) x :=
  ODE.hasDerivAt_nonautFlow ⟨le_rfl, hdx⟩ hG_cont hG_lip U₀ hx

/-- Grönwall uniqueness for `controlFlow G dx U₀` on `[0, dx]`. -/
theorem eqOn_controlFlow_of_hasDerivAt
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    {U₀ : EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hγ_cont : ContinuousOn γ (Icc 0 dx)) (hγ_init : γ 0 = U₀)
    (hγ_deriv : ∀ x ∈ Ioo 0 dx, HasDerivAt γ (G x (γ x)) x) :
    EqOn γ (controlFlow G dx U₀) (Icc 0 dx) :=
  ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hdx⟩ hG_cont hG_lip hγ_cont hγ_init hγ_deriv

/-- The cell-average control functional $\mathcal{F}(U_0) = \frac{1}{\Delta x} \int_0^{\Delta x}
U(x, U_0)\, dx$. -/
noncomputable def controlFunctional
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  dx⁻¹ • ∫ x in (0 : ℝ)..dx, controlFlow G dx U₀ x

/-- Unfolding equality for `Papers.arxiv_2505_02047.controlFunctional`. -/
theorem controlFunctional_def (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) :
    controlFunctional G dx =
      fun U₀ ↦ dx⁻¹ • ∫ x in (0 : ℝ)..dx, controlFlow G dx U₀ x := rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_02047.controlFunctional`. -/
@[simp, grind =]
theorem controlFunctional_apply (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) :
    controlFunctional G dx U₀ = dx⁻¹ • ∫ x in (0 : ℝ)..dx, controlFlow G dx U₀ x := rfl

/-- Equivalent integral characterization of the control problem `controlFunctional G dx U₀ = W`
for `0 < dx`. -/
theorem controlFunctional_eq_target_iff_integral
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {dx : ℝ} (hdx : 0 < dx) (U₀ W : EuclideanSpace ℝ (Fin N)) :
    controlFunctional G dx U₀ = W ↔ ∫ x in (0 : ℝ)..dx, controlFlow G dx U₀ x = dx • W := by
  rw [controlFunctional_apply, inv_smul_eq_iff₀ hdx.ne']

/-- Directional slice $g(s) = \mathcal{F}(U_0 + s \delta)$ along variation $\delta$. -/
noncomputable def controlDirSlice
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ δ : EuclideanSpace ℝ (Fin N)) (s : ℝ) : EuclideanSpace ℝ (Fin N) :=
  controlFunctional G dx (U₀ + s • δ)

/-- Unfolding equality for `Papers.arxiv_2505_02047.controlDirSlice`. -/
theorem controlDirSlice_def (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ δ : EuclideanSpace ℝ (Fin N)) :
    controlDirSlice G dx U₀ δ = fun s ↦ controlFunctional G dx (U₀ + s • δ) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_02047.controlDirSlice`. -/
@[simp, grind =]
theorem controlDirSlice_apply (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ δ : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    controlDirSlice G dx U₀ δ s = controlFunctional G dx (U₀ + s • δ) := rfl

/-- Evaluating the directional slice at `s = 0` recovers `controlFunctional G dx U₀`. -/
theorem controlDirSlice_zero (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ δ : EuclideanSpace ℝ (Fin N)) :
    controlDirSlice G dx U₀ δ 0 = controlFunctional G dx U₀ := by
  simp [controlDirSlice_apply]

end ControlProblem

/-! ### 2. Integration by Parts and Variational Pairing Identities -/

section IntegrationByParts

variable {N : ℕ}

/-- Integration-by-parts identity for any curve `U` solving `U'(x) = G x (U x)` on `[0, dx]`
(`0 ≤ dx`) and any $C^1$ test function `lam` on `[0, dx]`. -/
theorem integral_comp_eq_adjoint_pairing
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {U lam lam' : ℝ → EuclideanSpace ℝ (Fin N)} {dx : ℝ} (hdx : 0 ≤ dx)
    (hU : ∀ x ∈ Icc 0 dx, HasDerivWithinAt U (G x (U x)) (Icc 0 dx) x)
    (hG_cont : ContinuousOn (fun x ↦ G x (U x)) (Icc 0 dx))
    (hlam : ∀ x ∈ Icc 0 dx, HasDerivWithinAt lam (lam' x) (Icc 0 dx) x)
    (hlam'_cont : ContinuousOn lam' (Icc 0 dx)) (j : Fin N) :
    ∫ x in (0 : ℝ)..dx, U x j =
      (∫ x in (0 : ℝ)..dx, (U x j + ⟪lam x, G x (U x)⟫_ℝ + ⟪lam' x, U x⟫_ℝ)) -
        ⟪lam dx, U dx⟫_ℝ + ⟪lam 0, U 0⟫_ℝ := by
  have hU_cont : ContinuousOn U (Icc 0 dx) := fun x hx ↦ (hU x hx).continuousWithinAt
  have hlam_cont : ContinuousOn lam (Icc 0 dx) := fun x hx ↦ (hlam x hx).continuousWithinAt
  have hinner_deriv : ∀ x ∈ Ioo 0 dx,
      HasDerivAt (fun τ ↦ ⟪lam τ, U τ⟫_ℝ) (⟪lam x, G x (U x)⟫_ℝ + ⟪lam' x, U x⟫_ℝ) x :=
    fun x hx ↦ by
      have hxIcc := Ioo_subset_Icc_self hx
      have h1 := (hlam x hxIcc).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      have h2 := (hU x hxIcc).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      exact h1.inner ℝ h2
  have hinner_cont : ContinuousOn (fun τ ↦ ⟪lam τ, U τ⟫_ℝ) (Icc 0 dx) :=
    hlam_cont.inner hU_cont
  have hd_cont : ContinuousOn (fun x ↦ ⟪lam x, G x (U x)⟫_ℝ + ⟪lam' x, U x⟫_ℝ) (Icc 0 dx) :=
    (hlam_cont.inner hG_cont).add (hlam'_cont.inner hU_cont)
  have hj_cont : ContinuousOn (fun x ↦ U x j) (Icc 0 dx) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp_continuousOn hU_cont
  have hftc : ∫ x in (0 : ℝ)..dx, (⟪lam x, G x (U x)⟫_ℝ + ⟪lam' x, U x⟫_ℝ) =
      ⟪lam dx, U dx⟫_ℝ - ⟪lam 0, U 0⟫_ℝ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hdx hinner_cont hinner_deriv
      (hd_cont.intervalIntegrable_of_Icc hdx)
  have hadd : ∫ x in (0 : ℝ)..dx, (U x j + ⟪lam x, G x (U x)⟫_ℝ + ⟪lam' x, U x⟫_ℝ) =
      (∫ x in (0 : ℝ)..dx, U x j) +
        ∫ x in (0 : ℝ)..dx, (⟪lam x, G x (U x)⟫_ℝ + ⟪lam' x, U x⟫_ℝ) := by
    have hsplit : (fun x ↦ U x j + ⟪lam x, G x (U x)⟫_ℝ + ⟪lam' x, U x⟫_ℝ) =
        fun x ↦ U x j + (⟪lam x, G x (U x)⟫_ℝ + ⟪lam' x, U x⟫_ℝ) := by
      ext x; ring
    rw [hsplit]
    exact intervalIntegral.integral_add (hj_cont.intervalIntegrable_of_Icc hdx)
      (hd_cont.intervalIntegrable_of_Icc hdx)
  rw [hadd, hftc]
  ring

/-- Variational integration-by-parts identity for a tangent trajectory `Z` solving
`Z'(x) = L x (Z x)` on `[0, dx]` (`0 ≤ dx`) paired against any $C^1$ test function `lam`. -/
theorem integral_variational_comp_eq_adjoint_pairing
    {L : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {Z lam lam' : ℝ → EuclideanSpace ℝ (Fin N)} {dx : ℝ} (hdx : 0 ≤ dx)
    (hZ : ∀ x ∈ Icc 0 dx, HasDerivWithinAt Z (L x (Z x)) (Icc 0 dx) x)
    (hL_cont : ContinuousOn L (Icc 0 dx))
    (hlam : ∀ x ∈ Icc 0 dx, HasDerivWithinAt lam (lam' x) (Icc 0 dx) x)
    (hlam'_cont : ContinuousOn lam' (Icc 0 dx)) (j : Fin N) :
    ∫ x in (0 : ℝ)..dx, Z x j =
      (∫ x in (0 : ℝ)..dx,
        ⟪EuclideanSpace.single j (1 : ℝ) + (L x).adjoint (lam x) + lam' x, Z x⟫_ℝ) -
        ⟪lam dx, Z dx⟫_ℝ + ⟪lam 0, Z 0⟫_ℝ := by
  have hZ_cont : ContinuousOn Z (Icc 0 dx) := fun x hx ↦ (hZ x hx).continuousWithinAt
  have hLZ_cont : ContinuousOn (fun x ↦ L x (Z x)) (Icc 0 dx) := hL_cont.clm_apply hZ_cont
  have hibp := integral_comp_eq_adjoint_pairing (G := fun x z ↦ L x z) hdx hZ hLZ_cont
    hlam hlam'_cont j
  refine hibp.trans ?_
  refine congrArg (· - ⟪lam dx, Z dx⟫_ℝ + ⟪lam 0, Z 0⟫_ℝ) (intervalIntegral.integral_congr ?_)
  intro x _
  dsimp only
  have hej : ⟪EuclideanSpace.single j (1 : ℝ), Z x⟫_ℝ = Z x j := by
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
  rw [inner_add_left, inner_add_left, hej, ContinuousLinearMap.adjoint_inner_left]

end IntegrationByParts

/-! ### 3. Backward Adjoint System, Transpose Identification, and Fundamental Matrix -/

section MatrixAdjointBridge

variable {N : ℕ}

/-- Every continuous linear map `L` on `EuclideanSpace ℝ (Fin N)` equals `J.toEuclideanLin` where
`J` is its matrix in the standard basis (`J i j = L (e_j) i`). -/
theorem continuousLinearMap_eq_toEuclideanLin
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    L = (Matrix.of fun i j ↦
      L (EuclideanSpace.single j (1 : ℝ)) i).toEuclideanLin.toContinuousLinearMap := by
  ext v i
  have hbasis : v = ∑ j : Fin N, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have hL : L v = ∑ j : Fin N, v j • L (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [hbasis]
    simp [map_sum, map_smul]
  have hL_coord : (L v) i = ∑ j : Fin N, L (EuclideanSpace.single j (1 : ℝ)) i * v j := by
    calc (L v) i = (EuclideanSpace.proj (𝕜 := ℝ) i) (L v) := rfl
      _ = (EuclideanSpace.proj (𝕜 := ℝ) i)
          (∑ j : Fin N, v j • L (EuclideanSpace.single j (1 : ℝ))) := by rw [hL]
      _ = ∑ j : Fin N, L (EuclideanSpace.single j (1 : ℝ)) i * v j := by
          simp [map_sum, map_smul, mul_comm]
  have hrhs : ((Matrix.of fun r s ↦ L (EuclideanSpace.single s (1 : ℝ)) r).toEuclideanLin v) i =
      ∑ j : Fin N, L (EuclideanSpace.single j (1 : ℝ)) i * v j := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  change (L v) i = ((Matrix.of fun r s ↦
    L (EuclideanSpace.single s (1 : ℝ)) r).toEuclideanLin v) i
  rw [hL_coord, hrhs]

/-- The Hilbert-space adjoint `L.adjoint` on `EuclideanSpace ℝ (Fin N)` is represented by the
transpose `Jᵀ` of the matrix `J i j = L (e_j) i`. -/
theorem continuousLinearMap_adjoint_eq_transpose
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    L.adjoint = (Matrix.of fun i j ↦
      L (EuclideanSpace.single j (1 : ℝ)) i)ᵀ.toEuclideanLin.toContinuousLinearMap := by
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ L (EuclideanSpace.single j (1 : ℝ)) i
  have hL : L.toLinearMap = J.toEuclideanLin :=
    congrArg ContinuousLinearMap.toLinearMap (continuousLinearMap_eq_toEuclideanLin L)
  have hadj : Jᵀ.toEuclideanLin = J.toEuclideanLin.adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint J
  ext v i
  have h1 : (L.adjoint v) i = ⟪EuclideanSpace.single i (1 : ℝ), L.adjoint v⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  have h2 : ⟪EuclideanSpace.single i (1 : ℝ), L.adjoint v⟫_ℝ =
      ⟪L (EuclideanSpace.single i (1 : ℝ)), v⟫_ℝ := by
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  have h3 : (Jᵀ.toEuclideanLin.toContinuousLinearMap v) i =
      ⟪Jᵀ.toEuclideanLin v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [h1, h2, h3, hadj, LinearMap.adjoint_inner_left]
  change ⟪L.toLinearMap (EuclideanSpace.single i (1 : ℝ)), v⟫_ℝ =
    ⟪v, J.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))⟫_ℝ
  rw [hL, real_inner_comm]

end MatrixAdjointBridge

section AdjointSystem

variable {N : ℕ}

/-- Clamped backward linear adjoint generator on `ℝ`:
`x ↦ -(fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint` on `[0, dx]`, constantly clamped outside. -/
noncomputable def adjointLinearOp
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) (x : ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  TauCeti.extendIcc 0 dx hdx (fun τ ↦ -((fderiv ℝ (G τ) (controlFlow G dx U₀ τ)).adjoint)) x

/-- Unfolding equality for `Papers.arxiv_2505_02047.adjointLinearOp`. -/
theorem adjointLinearOp_def (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) :
    adjointLinearOp G dx U₀ hdx = TauCeti.extendIcc 0 dx hdx
      (fun τ ↦ -((fderiv ℝ (G τ) (controlFlow G dx U₀ τ)).adjoint)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_02047.adjointLinearOp`. -/
theorem adjointLinearOp_apply (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) (x : ℝ) :
    adjointLinearOp G dx U₀ hdx x = TauCeti.extendIcc 0 dx hdx
      (fun τ ↦ -((fderiv ℝ (G τ) (controlFlow G dx U₀ τ)).adjoint)) x := rfl

/-- Inside `[0, dx]`, `adjointLinearOp` evaluates to
`-((fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint)`. -/
theorem adjointLinearOp_of_mem (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {dx : ℝ} (hdx : 0 ≤ dx) (U₀ : EuclideanSpace ℝ (Fin N)) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    adjointLinearOp G dx U₀ hdx x = -((fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint) :=
  TauCeti.extendIcc_of_mem hdx _ hx

/-- Continuity of `adjointLinearOp G dx U₀ hdx` on `ℝ` when `fderiv ℝ (G ·) ·` is jointly
continuous on `[0, dx] ×ˢ univ` and `controlFlow G dx U₀` is continuous on `[0, dx]`. -/
theorem continuous_adjointLinearOp {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx : ℝ} (hdx : 0 ≤ dx) {U₀ : EuclideanSpace ℝ (Fin N)}
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hflow_cont : ContinuousOn (controlFlow G dx U₀) (Icc 0 dx)) :
    Continuous (adjointLinearOp G dx U₀ hdx) := by
  refine TauCeti.continuous_extendIcc_of_continuousOn hdx ?_
  have hcomp : ContinuousOn (fun τ ↦ fderiv ℝ (G τ) (controlFlow G dx U₀ τ)) (Icc 0 dx) :=
    hG_fderiv.comp (continuousOn_id.prodMk hflow_cont) fun _ hτ ↦ ⟨hτ, mem_univ _⟩
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
    (F := EuclideanSpace ℝ (Fin N))).continuous.comp_continuousOn hcomp |>.neg

/-- The $j$-th adjoint variable $\vec{\lambda}_j(x)$ solving the backward adjoint system from
$\vec{\lambda}_j(\Delta x) = 0$, constructed via Duhamel's variation-of-constants integral with
`TauCeti.linearPropagator`. -/
noncomputable def adjointVar (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) (j : Fin N) (x : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  ∫ s in dx..x, TauCeti.linearPropagator (adjointLinearOp G dx U₀ hdx) x s
    (-EuclideanSpace.single j (1 : ℝ))

/-- Unfolding equality for `Papers.arxiv_2505_02047.adjointVar`. -/
theorem adjointVar_def (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) (j : Fin N) :
    adjointVar G dx U₀ hdx j = fun x ↦ ∫ s in dx..x,
      TauCeti.linearPropagator (adjointLinearOp G dx U₀ hdx) x s
        (-EuclideanSpace.single j (1 : ℝ)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_02047.adjointVar`. -/
theorem adjointVar_apply (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) (j : Fin N) (x : ℝ) :
    adjointVar G dx U₀ hdx j x = ∫ s in dx..x,
      TauCeti.linearPropagator (adjointLinearOp G dx U₀ hdx) x s
        (-EuclideanSpace.single j (1 : ℝ)) := rfl

/-- Terminal boundary condition $\vec{\lambda}_j(\Delta x) = 0$ for `adjointVar`. -/
@[simp]
theorem adjointVar_right_end (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) (j : Fin N) :
    adjointVar G dx U₀ hdx j dx = 0 := by simp [adjointVar_apply]

/-- Global differential equation solved by `adjointVar G dx U₀ hdx j` with the clamped generator
`adjointLinearOp`. -/
theorem hasDerivAt_adjointVar_global
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx : ℝ} (hdx : 0 ≤ dx) {U₀ : EuclideanSpace ℝ (Fin N)}
    (hM : Continuous (adjointLinearOp G dx U₀ hdx)) (j : Fin N) (x : ℝ) :
    HasDerivAt (adjointVar G dx U₀ hdx j)
      (adjointLinearOp G dx U₀ hdx x (adjointVar G dx U₀ hdx j x) -
        EuclideanSpace.single j (1 : ℝ)) x := by
  have hd := TauCeti.hasDerivAt_linearPropagator_apply_add_integral hM
    (f := fun _ ↦ -EuclideanSpace.single j (1 : ℝ)) continuous_const dx 0 x
  have hfun : (fun τ ↦ TauCeti.linearPropagator (adjointLinearOp G dx U₀ hdx) τ dx
        (0 : EuclideanSpace ℝ (Fin N)) +
      ∫ s in dx..τ, TauCeti.linearPropagator (adjointLinearOp G dx U₀ hdx) τ s
        (-EuclideanSpace.single j (1 : ℝ))) = adjointVar G dx U₀ hdx j := by
    ext τ; simp [adjointVar_apply]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  have h0 : TauCeti.linearPropagator (adjointLinearOp G dx U₀ hdx) x dx
      (0 : EuclideanSpace ℝ (Fin N)) = 0 := map_zero _
  simp only [adjointVar_apply, h0, zero_add, sub_eq_add_neg]

/-- On `[0, dx]`, `adjointVar G dx U₀ hdx j` satisfies the backward adjoint ODE
$\vec{\lambda}_j'(x) = -\vec{e}_j - \nabla_U G(U(x), x)^T \vec{\lambda}_j(x)$. -/
theorem hasDerivAt_adjointVar
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx : ℝ} (hdx : 0 ≤ dx) {U₀ : EuclideanSpace ℝ (Fin N)}
    (hM : Continuous (adjointLinearOp G dx U₀ hdx)) (j : Fin N) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    HasDerivAt (adjointVar G dx U₀ hdx j)
      (-EuclideanSpace.single j (1 : ℝ) -
        (fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint (adjointVar G dx U₀ hdx j x)) x := by
  refine (hasDerivAt_adjointVar_global hdx hM j x).congr_deriv ?_
  rw [adjointLinearOp_of_mem G hdx U₀ hx, FunLike.coe_neg, Pi.neg_apply]
  abel

/-- Global continuity of `adjointVar G dx U₀ hdx j` on `ℝ`. -/
theorem continuous_adjointVar
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx : ℝ} (hdx : 0 ≤ dx) {U₀ : EuclideanSpace ℝ (Fin N)}
    (hM : Continuous (adjointLinearOp G dx U₀ hdx)) (j : Fin N) :
    Continuous (adjointVar G dx U₀ hdx j) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_adjointVar_global hdx hM j x).continuousAt

/-- Global uniqueness characterization for `adjointVar` via
`TauCeti.eq_linearPropagator_apply_add_integral`. -/
theorem eq_adjointVar_of_hasDerivAt
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx : ℝ} (hdx : 0 ≤ dx) {U₀ : EuclideanSpace ℝ (Fin N)}
    (hM : Continuous (adjointLinearOp G dx U₀ hdx)) (j : Fin N)
    {lam : ℝ → EuclideanSpace ℝ (Fin N)} (hlam_end : lam dx = 0)
    (hlam_deriv : ∀ x, HasDerivAt lam
      (adjointLinearOp G dx U₀ hdx x (lam x) - EuclideanSpace.single j (1 : ℝ)) x)
    (x : ℝ) :
    lam x = adjointVar G dx U₀ hdx j x := by
  have heq := TauCeti.eq_linearPropagator_apply_add_integral hM
    (f := fun _ ↦ -EuclideanSpace.single j (1 : ℝ)) continuous_const hlam_end
    (fun t ↦ (hlam_deriv t).congr_deriv (sub_eq_add_neg _ _)) x
  simpa [adjointVar_apply] using heq

/-- Global existence and uniqueness for the clamped backward adjoint Cauchy problem via
`TauCeti.existsUnique_hasDerivAt_clm_add`. -/
theorem existsUnique_adjointVar
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx : ℝ} (hdx : 0 ≤ dx) {U₀ : EuclideanSpace ℝ (Fin N)}
    (hM : Continuous (adjointLinearOp G dx U₀ hdx)) (j : Fin N) :
    ∃! lam : ℝ → EuclideanSpace ℝ (Fin N), lam dx = 0 ∧
      ∀ x, HasDerivAt lam
        (adjointLinearOp G dx U₀ hdx x (lam x) - EuclideanSpace.single j (1 : ℝ)) x := by
  have h := TauCeti.existsUnique_hasDerivAt_clm_add hM
    (f := fun _ ↦ -EuclideanSpace.single j (1 : ℝ)) continuous_const dx 0
  simpa only [sub_eq_add_neg] using h

/-- Uniqueness on `[0, dx]` for any solution of the backward adjoint problem on `[0, dx]` without
requiring global extension outside `[0, dx]`. -/
theorem eqOn_adjointVar_of_hasDerivWithinAt
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx : ℝ} (hdx : 0 ≤ dx) {U₀ : EuclideanSpace ℝ (Fin N)}
    (hM : Continuous (adjointLinearOp G dx U₀ hdx)) (j : Fin N)
    {lam : ℝ → EuclideanSpace ℝ (Fin N)} (hlam_cont : ContinuousOn lam (Icc 0 dx))
    (hlam_end : lam dx = 0)
    (hlam_deriv : ∀ x ∈ Ioo 0 dx, HasDerivAt lam
      (-EuclideanSpace.single j (1 : ℝ) -
        (fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint (lam x)) x) :
    EqOn lam (adjointVar G dx U₀ hdx j) (Icc 0 dx) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x ↦ (fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint)
    (by
      have hcon : EqOn (fun x ↦ (fderiv ℝ (G x) (controlFlow G dx U₀ x)).adjoint)
          (-adjointLinearOp G dx U₀ hdx) (Icc 0 dx) := fun x hx ↦ by
        dsimp only
        rw [Pi.neg_apply, adjointLinearOp_of_mem G hdx U₀ hx, neg_neg]
      exact (hM.neg.continuousOn).congr hcon)
  intro x hx
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ lam τ - adjointVar G dx U₀ hdx j τ)
    (f' := fun τ ↦ -((fderiv ℝ (G τ) (controlFlow G dx U₀ τ)).adjoint
      (lam τ - adjointVar G dx U₀ hdx j τ)))
    (a := 0) (b := dx) (t₀ := dx) (δ := 0) (K := max C 0) (ε := 0)
    ⟨hdx, le_rfl⟩
    (hlam_cont.sub (continuous_adjointVar hdx hM j).continuousOn)
    (fun τ hτ ↦ by
      have hd1 := hlam_deriv τ hτ
      have hd2 := hasDerivAt_adjointVar hdx hM j (Ioo_subset_Icc_self hτ)
      refine (hd1.sub hd2).congr_deriv ?_
      rw [map_sub]
      abel)
    (by simp [hlam_end])
    (fun τ hτ ↦ by
      rw [add_zero, norm_neg]
      exact ((fderiv ℝ (G τ) (controlFlow G dx U₀ τ)).adjoint.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          ((hC τ (Ioo_subset_Icc_self hτ)).trans (le_max_left C 0)) (norm_nonneg _)))
    x hx
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- The fundamental adjoint matrix $\Lambda(x)$ whose $j$-th column is $\vec{\lambda}_j(x)$. -/
noncomputable def adjointMatrix (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) (x : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ adjointVar G dx U₀ hdx j x i

/-- Unfolding equality for `Papers.arxiv_2505_02047.adjointMatrix`. -/
theorem adjointMatrix_def (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) (x : ℝ) :
    adjointMatrix G dx U₀ hdx x = Matrix.of fun i j ↦ adjointVar G dx U₀ hdx j x i := rfl

/-- Entrywise evaluation of `Papers.arxiv_2505_02047.adjointMatrix`. -/
@[simp, grind =]
theorem adjointMatrix_apply (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) (x : ℝ) (i j : Fin N) :
    adjointMatrix G dx U₀ hdx x i j = adjointVar G dx U₀ hdx j x i := rfl

/-- Terminal vanishing $\Lambda(\Delta x) = 0$. -/
@[simp]
theorem adjointMatrix_right_end (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) :
    adjointMatrix G dx U₀ hdx dx = 0 := by ext i j; simp [adjointMatrix_apply]

/-- The $j$-th column of `adjointMatrix G dx U₀ hdx x` is `adjointVar G dx U₀ hdx j x`. -/
theorem toEuclideanLin_adjointMatrix_single
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx) (x : ℝ) (j : Fin N) :
    Matrix.toEuclideanLin (adjointMatrix G dx U₀ hdx x) (EuclideanSpace.single j (1 : ℝ)) =
      adjointVar G dx U₀ hdx j x := by
  ext i
  change (adjointMatrix G dx U₀ hdx x *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i =
    adjointVar G dx U₀ hdx j x i
  simp [Matrix.mulVec, dotProduct]

/-- The $j$-th coordinate of $\Lambda(x)^T \delta$ equals
$\langle \vec{\lambda}_j(x), \delta \rangle_{\mathbb{R}}$. -/
theorem toEuclideanLin_transpose_adjointMatrix_apply
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (U₀ : EuclideanSpace ℝ (Fin N)) (hdx : 0 ≤ dx)
    (x : ℝ) (δ : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    Matrix.toEuclideanLin (adjointMatrix G dx U₀ hdx x)ᵀ δ j =
      ⟪adjointVar G dx U₀ hdx j x, δ⟫_ℝ := by
  change ((adjointMatrix G dx U₀ hdx x)ᵀ *ᵥ δ.ofLp) j = ⟪adjointVar G dx U₀ hdx j x, δ⟫_ℝ
  simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

end AdjointSystem

/-! ### 4. Main Control-Gradient Theorem (`\eqref{ju0'_system2}`, `\eqref{g'0_system}`) -/

section ControlGradient

variable {N : ℕ}

private noncomputable def nemytskiiOnIcc {dx : ℝ}
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (γ : C(Icc 0 dx, EuclideanSpace ℝ (Fin N))) :
    C(Icc 0 dx, EuclideanSpace ℝ (Fin N)) :=
  ⟨fun t ↦ G t (γ t),
    hG_cont.comp_continuous ((continuous_subtype_val).prodMk γ.continuous)
      fun t ↦ ⟨t.2, mem_univ _⟩⟩

private lemma hasFDerivAt_nemytskiiOnIcc {dx : ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (γ : C(Icc 0 dx, EuclideanSpace ℝ (Fin N))) :
    HasFDerivAt (nemytskiiOnIcc G hG_cont)
      (ContinuousMap.applyContinuousLinearMap
        ⟨fun t ↦ fderiv ℝ (G t) (γ t),
          hG_fderiv.comp_continuous ((continuous_subtype_val).prodMk γ.continuous)
            fun t ↦ ⟨t.2, mem_univ _⟩⟩) γ := by
  let E := EuclideanSpace ℝ (Fin N)
  let Df : Icc 0 dx × E → E →L[ℝ] E := fun p ↦ fderiv ℝ (G p.1) p.2
  have hDf_cont : Continuous Df :=
    hG_fderiv.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, mem_univ _⟩
  have hcomp : IsCompact (range fun t : Icc 0 dx ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt Df
      (fun _ _ ↦ hDf_cont.continuousAt) (Metric.dist_mem_uniformity hc)
  filter_upwards [ball_mem_nhds γ hδ] with h hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_
  have hpoint : dist (h t) (γ t) < δ := (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hbound : ∀ z ∈ segment ℝ (γ t) (h t), ‖fderiv ℝ (G t) z - fderiv ℝ (G t) (γ t)‖ ≤ c :=
    fun z hz ↦ by
      have hseg : dist z (γ t) < δ := by
        simpa only [dist_eq_norm] using (norm_sub_le_of_mem_segment hz).trans_lt
          (by simpa only [dist_eq_norm] using hpoint)
      have hpair : dist (t, γ t) (t, z) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
        exact hseg
      have hlt : dist (Df (t, γ t)) (Df (t, z)) < c := hd hpair (mem_range_self t)
      rw [dist_comm, dist_eq_norm] at hlt
      exact hlt.le
  simp only [ContinuousMap.sub_apply, nemytskiiOnIcc, ContinuousMap.coe_mk,
    ContinuousMap.applyContinuousLinearMap_apply]
  exact ((convex_segment (𝕜 := ℝ) (γ t) (h t)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ (hG_smooth t t.2).differentiable (by simp) z) hbound
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (h - γ) t) hc.le)

private lemma continuousOn_iteratedFDeriv_le_one
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {dx : ℝ}
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ)) :
    ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ iteratedFDeriv ℝ k (G p.1) p.2)
        (Icc 0 dx ×ˢ univ) := by
  intro k hk
  have hk_le : k ≤ 1 := by exact_mod_cast hk
  interval_cases k
  · have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ iteratedFDeriv ℝ 0 (G p.1) p.2) =
        (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin N))).symm ∘ uncurry G := by
      ext p m i; rfl
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn hG_cont
  · have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) =
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin N))).symm ∘
          (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2) := by
      ext p m; simp [continuousMultilinearCurryFin1_symm_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn hG_fderiv

private noncomputable def controlFlowPath
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 ≤ dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (y : EuclideanSpace ℝ (Fin N)) :
    C(Icc 0 dx, EuclideanSpace ℝ (Fin N)) :=
  ⟨fun t : Icc 0 dx ↦ controlFlow G dx y t,
    (continuousOn_controlFlow hdx hG_cont hG_lip y).comp_continuous continuous_subtype_val
      fun t ↦ t.2⟩

private lemma contDiff_controlFlowPath
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 ≤ dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖) :
    ContDiff ℝ 1 (controlFlowPath hdx hG_cont hG_lip) := by
  have h01 : ((0 : ℕ∞) : WithTop ℕ∞) + 1 = 1 := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, zero_add]
  have hcd := ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) (a := 0) (b := dx) (t₀ := 0)
    ⟨le_rfl, hdx⟩ hG_cont hG_smooth (continuousOn_iteratedFDeriv_le_one hG_cont hG_fderiv) hG_lip
  rw [h01] at hcd
  exact hcd

private lemma controlFunctional_eq_clm_comp_controlFlowPath
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 ≤ dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖) :
    controlFunctional G dx =
      (dx⁻¹ • ((ContinuousMap.evalCLM (R := ℝ) (⟨dx, hdx, le_rfl⟩ : Icc 0 dx)).comp
        (ContinuousMap.intervalIntegralOperator
          (E := EuclideanSpace ℝ (Fin N)) 0 dx hdx))) ∘
      controlFlowPath hdx hG_cont hG_lip := by
  ext U₀ i
  simp only [Function.comp_apply, controlFunctional_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
    ContinuousMap.intervalIntegralOperator_apply, controlFlowPath, ContinuousMap.coe_mk]
  have hcongr : ∫ s in (0 : ℝ)..dx, controlFlow G dx U₀ (projIcc 0 dx hdx s) =
      ∫ s in (0 : ℝ)..dx, controlFlow G dx U₀ s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hdx] at hs
      rw [projIcc_of_mem hdx hs]
  rw [hcongr]

/-- Under `0 < dx` and $C^1$-in-state regularity with jointly continuous spatial derivatives and
uniform Lipschitz constant on `[0, dx]`, the control functional `controlFunctional G dx` is
Fréchet differentiable on `EuclideanSpace ℝ (Fin N)`. -/
theorem differentiable_controlFunctional
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖) :
    Differentiable ℝ (controlFunctional G dx) := by
  rw [controlFunctional_eq_clm_comp_controlFlowPath hdx.le hG_cont hG_lip]
  exact ContinuousLinearMap.differentiable _ |>.comp
    ((contDiff_controlFlowPath hdx.le hG_cont hG_smooth hG_fderiv hG_lip).differentiable (by simp))

/-- The Fréchet derivative of `controlFunctional G dx` at `U₀` in direction `δ` equals the
average of the variational tangent trajectory `x ↦ fderiv ℝ (fun y ↦ controlFlow G dx y x) U₀ δ`. -/
theorem fderiv_controlFunctional_eq_integral
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (U₀ δ : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (controlFunctional G dx) U₀ δ =
      dx⁻¹ • ∫ x in (0 : ℝ)..dx, fderiv ℝ (fun y ↦ controlFlow G dx y x) U₀ δ := by
  have hpath := contDiff_controlFlowPath hdx.le hG_cont hG_smooth hG_fderiv hG_lip
  have hΦ_diff : DifferentiableAt ℝ (controlFlowPath hdx.le hG_cont hG_lip) U₀ :=
    (hpath.differentiable (by simp)) U₀
  let T : C(Icc 0 dx, EuclideanSpace ℝ (Fin N)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    dx⁻¹ • ((ContinuousMap.evalCLM (R := ℝ) (⟨dx, hdx.le, le_rfl⟩ : Icc 0 dx)).comp
      (ContinuousMap.intervalIntegralOperator 0 dx hdx.le))
  have hcf : HasFDerivAt (controlFunctional G dx)
      (T.comp (fderiv ℝ (controlFlowPath hdx.le hG_cont hG_lip) U₀)) U₀ := by
    rw [controlFunctional_eq_clm_comp_controlFlowPath hdx.le hG_cont hG_lip]
    exact T.hasFDerivAt.comp U₀ hΦ_diff.hasFDerivAt
  rw [hcf.fderiv, ContinuousLinearMap.comp_apply]
  have hev : ∀ x ∈ uIcc (0 : ℝ) dx,
      (fderiv ℝ (controlFlowPath hdx.le hG_cont hG_lip) U₀ δ) (projIcc 0 dx hdx.le x) =
        fderiv ℝ (fun y ↦ controlFlow G dx y x) U₀ δ := fun x hx ↦ by
    rw [uIcc_of_le hdx.le] at hx
    let ev : C(Icc 0 dx, EuclideanSpace ℝ (Fin N)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      ContinuousMap.evalCLM (R := ℝ) (⟨x, hx⟩ : Icc 0 dx)
    have hpt : HasFDerivAt (fun y ↦ controlFlow G dx y x)
        (ev.comp (fderiv ℝ (controlFlowPath hdx.le hG_cont hG_lip) U₀)) U₀ := by
      change HasFDerivAt (fun y ↦ ev (controlFlowPath hdx.le hG_cont hG_lip y)) _ U₀
      exact ev.hasFDerivAt.comp U₀ hΦ_diff.hasFDerivAt
    rw [hpt.fderiv, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ (controlFlowPath hdx.le hG_cont hG_lip) U₀ δ) (projIcc 0 dx hdx.le x) =
      (fderiv ℝ (controlFlowPath hdx.le hG_cont hG_lip) U₀ δ) ⟨x, hx⟩
    rw [projIcc_of_mem hdx.le hx]
  simp only [T, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousMap.evalCLM_apply, ContinuousMap.intervalIntegralOperator_apply]
  exact congrArg (dx⁻¹ • ·) (intervalIntegral.integral_congr hev)

/-- The variational tangent trajectory `Z x := fderiv ℝ (fun y ↦ controlFlow G dx y x) U₀ δ`
starts at `Z 0 = δ`, is continuous on `[0, dx]`, and solves the linearized tangent ODE
`Z'(x) = fderiv ℝ (G x) (controlFlow G dx U₀ x) (Z x)` on `[0, dx]`. -/
theorem variationalFlow_hasDerivWithinAt
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 ≤ dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (U₀ δ : EuclideanSpace ℝ (Fin N)) :
    let Z : ℝ → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ fderiv ℝ (fun y ↦ controlFlow G dx y x) U₀ δ
    Z 0 = δ ∧ ContinuousOn Z (Icc 0 dx) ∧
      ∀ x ∈ Icc 0 dx,
        HasDerivWithinAt Z (fderiv ℝ (G x) (controlFlow G dx U₀ x) (Z x)) (Icc 0 dx) x := by
  intro Z
  have hpath := contDiff_controlFlowPath hdx hG_cont hG_smooth hG_fderiv hG_lip
  have hΦ_diff : Differentiable ℝ (controlFlowPath hdx hG_cont hG_lip) :=
    hpath.differentiable (by simp)
  let Φ := controlFlowPath hdx hG_cont hG_lip
  let volterra := ContinuousMap.intervalIntegralOperator (E := EuclideanSpace ℝ (Fin N)) 0 dx hdx
  let A : C(Icc 0 dx, EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    ⟨fun t : Icc 0 dx ↦ fderiv ℝ (G t) (Φ U₀ t),
      hG_fderiv.comp_continuous ((continuous_subtype_val).prodMk (Φ U₀).continuous)
        fun t ↦ ⟨t.2, mem_univ _⟩⟩
  have hΦ_eq : Φ = fun y ↦ ContinuousMap.const (Icc 0 dx) y +
      volterra (nemytskiiOnIcc G hG_cont (Φ y)) := by
    funext y
    refine ContinuousMap.ext fun t ↦ ?_
    simp only [Φ, controlFlowPath, ContinuousMap.add_apply, ContinuousMap.const_apply,
      volterra, ContinuousMap.intervalIntegralOperator_apply, nemytskiiOnIcc, ContinuousMap.coe_mk]
    have hcongr : ∫ s in (0 : ℝ)..(t : ℝ),
        G (projIcc 0 dx hdx s) (controlFlow G dx y (projIcc 0 dx hdx s)) =
        ∫ s in (0 : ℝ)..(t : ℝ), G s (controlFlow G dx y s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [projIcc_of_mem hdx (uIcc_subset_Icc ⟨le_rfl, hdx⟩ t.2 hs)]
    rw [hcongr]
    exact controlFlow_eq_integral hdx hG_cont hG_lip y t.2
  have hNΦ := (hasFDerivAt_nemytskiiOnIcc hG_cont hG_smooth hG_fderiv (Φ U₀)).comp U₀
    (hΦ_diff U₀).hasFDerivAt
  have hRHS : HasFDerivAt (fun y ↦ ContinuousMap.const (Icc 0 dx) y +
      volterra (nemytskiiOnIcc G hG_cont (Φ y)))
      (ContinuousLinearMap.const ℝ (Icc 0 dx) +
        volterra.comp ((ContinuousMap.applyContinuousLinearMap A).comp (fderiv ℝ Φ U₀))) U₀ :=
    (ContinuousLinearMap.const ℝ (Icc 0 dx) :
      EuclideanSpace ℝ (Fin N) →L[ℝ] C(Icc 0 dx, EuclideanSpace ℝ (Fin N))).hasFDerivAt.add
      (volterra.hasFDerivAt.comp U₀ hNΦ)
  rw [← hΦ_eq] at hRHS
  have hLΦ : fderiv ℝ Φ U₀ = ContinuousLinearMap.const ℝ (Icc 0 dx) +
      volterra.comp ((ContinuousMap.applyContinuousLinearMap A).comp (fderiv ℝ Φ U₀)) :=
    (hΦ_diff U₀).hasFDerivAt.unique hRHS
  let γ : C(Icc 0 dx, EuclideanSpace ℝ (Fin N)) := fderiv ℝ Φ U₀ δ
  have hZ_eq : ∀ (x : ℝ) (hx : x ∈ Icc 0 dx), Z x = γ ⟨x, hx⟩ := fun x hx ↦ by
    let ev : C(Icc 0 dx, EuclideanSpace ℝ (Fin N)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      ContinuousMap.evalCLM (R := ℝ) (⟨x, hx⟩ : Icc 0 dx)
    have hpt : HasFDerivAt (fun y ↦ controlFlow G dx y x) (ev.comp (fderiv ℝ Φ U₀)) U₀ := by
      change HasFDerivAt (fun y ↦ ev (Φ y)) _ U₀
      exact ev.hasFDerivAt.comp U₀ (hΦ_diff U₀).hasFDerivAt
    simp [Z, hpt.fderiv, γ, ev]
  have hγ_int (t : Icc 0 dx) : γ t = δ + ∫ s in (0 : ℝ)..(t : ℝ),
      A (projIcc 0 dx hdx s) (γ (projIcc 0 dx hdx s)) := by
    have ht := congrArg (fun M : EuclideanSpace ℝ (Fin N) →L[ℝ]
        C(Icc 0 dx, EuclideanSpace ℝ (Fin N)) ↦ M δ t) hLΦ
    simpa only [γ, add_apply, ContinuousMap.add_apply,
      ContinuousLinearMap.const_apply_apply, ContinuousLinearMap.comp_apply,
      volterra, ContinuousMap.intervalIntegralOperator_apply,
      ContinuousMap.applyContinuousLinearMap_apply] using ht
  have hZ0 : Z 0 = δ := by
    rw [hZ_eq 0 ⟨le_rfl, hdx⟩, hγ_int ⟨0, le_rfl, hdx⟩]
    simp
  have hZ_cont : ContinuousOn Z (Icc 0 dx) := by
    have hg : ContinuousOn (fun x ↦ γ (projIcc 0 dx hdx x)) (Icc 0 dx) :=
      (γ.continuous.comp (continuous_projIcc (h := hdx))).continuousOn
    exact hg.congr fun x hx ↦ by dsimp only; rw [hZ_eq x hx, projIcc_of_mem hdx hx]
  refine ⟨hZ0, hZ_cont, fun x hx ↦ ?_⟩
  have hg_cont : Continuous fun s : ℝ ↦ A (projIcc 0 dx hdx s) (γ (projIcc 0 dx hdx s)) :=
    (A.continuous.comp (continuous_projIcc (h := hdx))).clm_apply
      (γ.continuous.comp (continuous_projIcc (h := hdx)))
  have hprim : HasDerivAt (fun r ↦ δ + ∫ s in (0 : ℝ)..r,
      A (projIcc 0 dx hdx s) (γ (projIcc 0 dx hdx s)))
      (A (projIcc 0 dx hdx x) (γ (projIcc 0 dx hdx x))) x :=
    (hg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add δ
  have hderiv_val : A (projIcc 0 dx hdx x) (γ (projIcc 0 dx hdx x)) =
      fderiv ℝ (G x) (controlFlow G dx U₀ x) (Z x) := by
    rw [projIcc_of_mem hdx hx, ← hZ_eq x hx]
    rfl
  rw [hderiv_val] at hprim
  exact hprim.hasDerivWithinAt.congr
    (fun r hr ↦ by rw [hZ_eq r hr, hγ_int ⟨r, hr⟩])
    (by rw [hZ_eq x hx, hγ_int ⟨x, hx⟩])

/-- Coordinate gradient formula: for `0 < dx` and $C^1$ regularity on `[0, dx]`, the $j$-th
component of $D\mathcal{F}(U_0)\delta$ equals
$\frac{1}{\Delta x} \langle \vec{\lambda}_j(0), \delta \rangle_{\mathbb{R}}$. -/
theorem fderiv_controlFunctional_apply_coord
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (U₀ δ : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    (fderiv ℝ (controlFunctional G dx) U₀ δ) j =
      dx⁻¹ * ⟪adjointVar G dx U₀ hdx.le j 0, δ⟫_ℝ := by
  let Z : ℝ → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ fderiv ℝ (fun y ↦ controlFlow G dx y x) U₀ δ
  obtain ⟨hZ0, hZ_cont, hZ_deriv⟩ :=
    variationalFlow_hasDerivWithinAt hdx.le hG_cont hG_smooth hG_fderiv hG_lip U₀ δ
  have hflow_cont := continuousOn_controlFlow hdx.le hG_cont hG_lip U₀
  have hM := continuous_adjointLinearOp hdx.le hG_fderiv hflow_cont
  let L : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    fun x ↦ fderiv ℝ (G x) (controlFlow G dx U₀ x)
  have hL_cont : ContinuousOn L (Icc 0 dx) :=
    hG_fderiv.comp (continuousOn_id.prodMk hflow_cont) fun _ hx ↦ ⟨hx, mem_univ _⟩
  let lam := adjointVar G dx U₀ hdx.le j
  let lam' : ℝ → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ -EuclideanSpace.single j (1 : ℝ) - (L x).adjoint (lam x)
  have hlam : ∀ x ∈ Icc 0 dx, HasDerivWithinAt lam (lam' x) (Icc 0 dx) x := fun x hx ↦
    (hasDerivAt_adjointVar hdx.le hM j hx).hasDerivWithinAt
  have hlam'_cont : ContinuousOn lam' (Icc 0 dx) :=
    continuousOn_const.sub
      (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
        (F := EuclideanSpace ℝ (Fin N))).continuous.comp_continuousOn hL_cont).clm_apply
        (continuous_adjointVar hdx.le hM j).continuousOn)
  have hibp := integral_variational_comp_eq_adjoint_pairing (L := L) hdx.le hZ_deriv hL_cont
    hlam hlam'_cont j
  have hcancel : ∀ x ∈ uIcc (0 : ℝ) dx,
      ⟪EuclideanSpace.single j (1 : ℝ) + (L x).adjoint (lam x) + lam' x, Z x⟫_ℝ = 0 :=
    fun x _ ↦ by
      have h0 : EuclideanSpace.single j (1 : ℝ) + (L x).adjoint (lam x) + lam' x = 0 := by
        simp only [lam']; abel
      rw [h0, inner_zero_left]
  rw [intervalIntegral.integral_congr hcancel, intervalIntegral.integral_zero] at hibp
  have hlam_dx : lam dx = 0 := adjointVar_right_end G dx U₀ hdx.le j
  dsimp only at hZ0
  rw [hlam_dx, inner_zero_left, sub_zero, zero_add, hZ0] at hibp
  have hproj_int : (∫ x in (0 : ℝ)..dx, Z x) j = ∫ x in (0 : ℝ)..dx, Z x j := by
    have hZ_int : IntervalIntegrable Z volume 0 dx := hZ_cont.intervalIntegrable_of_Icc hdx.le
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm hZ_int).symm
  rw [fderiv_controlFunctional_eq_integral hdx hG_cont hG_smooth hG_fderiv hG_lip U₀ δ]
  dsimp only [Z] at hproj_int
  rw [PiLp.smul_apply, smul_eq_mul, hproj_int, hibp]

/-- Directional derivative of `s ↦ controlDirSlice G dx U₀ δ s j` at `s = 0`. -/
theorem hasDerivAt_controlDirSlice_coord
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (U₀ δ : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    HasDerivAt (fun s ↦ controlDirSlice G dx U₀ δ s j)
      (dx⁻¹ * ⟪adjointVar G dx U₀ hdx.le j 0, δ⟫_ℝ) 0 := by
  have hdiff := differentiable_controlFunctional hdx hG_cont hG_smooth hG_fderiv hG_lip U₀
  have hdiff' : HasFDerivAt (controlFunctional G dx)
      (fderiv ℝ (controlFunctional G dx) U₀) (U₀ + (0 : ℝ) • δ) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have hs : HasDerivAt (fun s : ℝ ↦ U₀ + s • δ) δ 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add U₀
  have hcomp : HasDerivAt (controlDirSlice G dx U₀ δ)
      (fderiv ℝ (controlFunctional G dx) U₀ δ) 0 :=
    hdiff'.comp_hasDerivAt 0 hs
  have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hcomp
  simpa only [Function.comp_def, EuclideanSpace.coe_proj,
    fderiv_controlFunctional_apply_coord hdx hG_cont hG_smooth hG_fderiv hG_lip U₀ δ j] using hcoord

/-- **Main Control-Gradient Theorem**: under `0 < dx` and $C^1$ regularity on `[0, dx]`, the
Fréchet derivative of $\mathcal{F}$ at $U_0$ equals $\frac{1}{\Delta x} \Lambda(0)^T$. -/
theorem hasFDerivAt_controlFunctional
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (U₀ : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (controlFunctional G dx)
      (dx⁻¹ •
        (Matrix.toEuclideanLin (adjointMatrix G dx U₀ hdx.le 0)ᵀ).toContinuousLinearMap) U₀ := by
  have hdiff := differentiable_controlFunctional hdx hG_cont hG_smooth hG_fderiv hG_lip U₀
  have heq : fderiv ℝ (controlFunctional G dx) U₀ =
      dx⁻¹ • (Matrix.toEuclideanLin (adjointMatrix G dx U₀ hdx.le 0)ᵀ).toContinuousLinearMap := by
    ext δ j
    simp only [FunLike.coe_smul, Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', PiLp.smul_apply, smul_eq_mul,
      toEuclideanLin_transpose_adjointMatrix_apply,
      fderiv_controlFunctional_apply_coord hdx hG_cont hG_smooth hG_fderiv hG_lip U₀ δ j]
  rw [← heq]
  exact hdiff.hasFDerivAt

/-- Vector-valued directional derivative `g'(0) = \frac{1}{\Delta x} \Lambda(0)^T \delta`. -/
theorem hasDerivAt_controlDirSlice
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K : ℝ} (hdx : 0 < dx)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (U₀ δ : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (controlDirSlice G dx U₀ δ)
      (dx⁻¹ • (Matrix.toEuclideanLin (adjointMatrix G dx U₀ hdx.le 0)ᵀ) δ) 0 := by
  have hgrad : HasFDerivAt (controlFunctional G dx)
      (dx⁻¹ • (Matrix.toEuclideanLin (adjointMatrix G dx U₀ hdx.le 0)ᵀ).toContinuousLinearMap)
      (U₀ + (0 : ℝ) • δ) := by
    simpa only [zero_smul, add_zero] using
      hasFDerivAt_controlFunctional hdx hG_cont hG_smooth hG_fderiv hG_lip U₀
  have hs : HasDerivAt (fun s : ℝ ↦ U₀ + s • δ) δ 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add U₀
  have hd : HasDerivAt (controlDirSlice G dx U₀ δ)
      (dx⁻¹ • (Matrix.toEuclideanLin (adjointMatrix G dx U₀ hdx.le 0)ᵀ) δ) 0 := by
    rw [controlDirSlice_def]
    have hcomp := hgrad.comp_hasDerivAt 0 hs
    simp only [FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap'] at hcomp
    exact hcomp
  exact hd

end ControlGradient

/-! ### 5. Newton's Method, Modified Newton Method, and Quadrature Functional -/

section NewtonAndDiscrete

variable {N : ℕ}

/-- Invertibility of `(M.toEuclideanLin).toContinuousLinearMap` whenever `M.det ≠ 0`. -/
private lemma isInvertible_toEuclideanLin_of_det_ne_zero
    {M : Matrix (Fin N) (Fin N) ℝ} (hdet : M.det ≠ 0) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap.IsInvertible := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let L := (Matrix.toEuclideanLin M).toContinuousLinearMap
  let R := (Matrix.toEuclideanLin M⁻¹).toContinuousLinearMap
  have hLR : L.comp R = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
    ext v i
    have hmul : (M * M⁻¹) = 1 := Matrix.mul_nonsing_inv M hunit
    change (Matrix.toEuclideanLin M (Matrix.toEuclideanLin M⁻¹ v)) i = v i
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hmul]
    simp
  have hRL : R.comp L = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
    ext v i
    have hmul : (M⁻¹ * M) = 1 := Matrix.nonsing_inv_mul M hunit
    change (Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M v)) i = v i
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hmul]
    simp
  exact ContinuousLinearMap.IsInvertible.of_inverse hLR hRL

/-- One step of Newton's method (Section 3.1) for solving $\mathcal{F}(U_0) = W$: updates
$U_0 \mapsto U_0 - V_k$ where $V_k$ solves
$\Lambda(0)^T V_k = \Delta x (\mathcal{F}(U_0) - W)$ via `ContinuousLinearMap.inverse`. -/
noncomputable def newtonControlStep
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (W U₀ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  let L := (Matrix.toEuclideanLin (adjointMatrix G dx U₀ hdx 0)ᵀ).toContinuousLinearMap
  U₀ - L.inverse (dx • (controlFunctional G dx U₀ - W))

/-- Unfolding equality for `Papers.arxiv_2505_02047.newtonControlStep`. -/
theorem newtonControlStep_def (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (W U₀ : EuclideanSpace ℝ (Fin N)) :
    newtonControlStep G dx hdx W U₀ =
      U₀ - ((Matrix.toEuclideanLin (adjointMatrix G dx U₀ hdx 0)ᵀ).toContinuousLinearMap).inverse
        (dx • (controlFunctional G dx U₀ - W)) := rfl

/-- Fixed-point property: if `controlFunctional G dx U₀ = W`, then `newtonControlStep` fixes
`U₀`. -/
theorem newtonControlStep_fixedPoint (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) {W U₀ : EuclideanSpace ℝ (Fin N)}
    (hsol : controlFunctional G dx U₀ = W) : newtonControlStep G dx hdx W U₀ = U₀ := by
  rw [newtonControlStep_def, hsol, sub_self, smul_zero, map_zero, sub_zero]

/-- Exact linear-system identity for `newtonControlStep`: when `adjointMatrix G dx U₀ hdx 0` has
nonzero determinant, `V := U₀ - newtonControlStep G dx hdx W U₀` is the unique solution of
$\Lambda(0)^T V = \Delta x (\mathcal{F}(U_0) - W)$. -/
theorem newtonControlStep_linearSystem (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (W U₀ : EuclideanSpace ℝ (Fin N))
    (hdet : (adjointMatrix G dx U₀ hdx 0).det ≠ 0) :
    Matrix.toEuclideanLin (adjointMatrix G dx U₀ hdx 0)ᵀ
        (U₀ - newtonControlStep G dx hdx W U₀) = dx • (controlFunctional G dx U₀ - W) := by
  have hdetT : (adjointMatrix G dx U₀ hdx 0)ᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  have hinv := isInvertible_toEuclideanLin_of_det_ne_zero hdetT
  rw [newtonControlStep_def, sub_sub_cancel]
  exact hinv.self_apply_inverse _

/-- Characterization of fixed points of `newtonControlStep` when `0 < dx` and `det ≠ 0`. -/
theorem newtonControlStep_eq_self_iff (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {dx : ℝ} (hdx : 0 < dx) (W U₀ : EuclideanSpace ℝ (Fin N))
    (hdet : (adjointMatrix G dx U₀ hdx.le 0).det ≠ 0) :
    newtonControlStep G dx hdx.le W U₀ = U₀ ↔ controlFunctional G dx U₀ = W := by
  refine ⟨fun hfix ↦ ?_, fun hsol ↦ newtonControlStep_fixedPoint G dx hdx.le hsol⟩
  have hsys := newtonControlStep_linearSystem G dx hdx.le W U₀ hdet
  rw [hfix, sub_self, map_zero] at hsys
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsys.symm).resolve_left hdx.ne')

/-- Newton's method iterate sequence $U_0^0 = W$, $U_0^{k+1} = U_0^k - V_k$ (Section 3.1). -/
noncomputable def newtonControlIterate (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (W : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => W
  | k + 1 => newtonControlStep G dx hdx W (newtonControlIterate G dx hdx W k)

/-- Initial iterate $U_0^0 = W$ of `newtonControlIterate`. -/
@[simp]
theorem newtonControlIterate_zero (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (W : EuclideanSpace ℝ (Fin N)) :
    newtonControlIterate G dx hdx W 0 = W := rfl

/-- Step recurrence for `newtonControlIterate`. -/
@[simp]
theorem newtonControlIterate_succ (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (W : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    newtonControlIterate G dx hdx W (k + 1) =
      newtonControlStep G dx hdx W (newtonControlIterate G dx hdx W k) := rfl

/-- Modified Newton's method iterate sequence (Section 3.1), updating $\Lambda(0)$ every `K`
iterations by reusing the Jacobian from iterate `(k / K) * K`. -/
noncomputable def modifiedNewtonControlIterate
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (K : ℕ) (W : EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => W
  | k + 1 =>
    let uPrev := modifiedNewtonControlIterate G dx hdx K W k
    let uBase := modifiedNewtonControlIterate G dx hdx K W ((k / K) * K)
    let L := (Matrix.toEuclideanLin (adjointMatrix G dx uBase hdx 0)ᵀ).toContinuousLinearMap
    uPrev - L.inverse (dx • (controlFunctional G dx uPrev - W))
termination_by k => k
decreasing_by
  · exact Nat.lt_succ_self k
  · exact Nat.lt_succ_of_le (Nat.div_mul_le_self k K)

/-- Initial iterate $U_0^0 = W$ of `modifiedNewtonControlIterate`. -/
@[simp]
theorem modifiedNewtonControlIterate_zero
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (K : ℕ) (W : EuclideanSpace ℝ (Fin N)) :
    modifiedNewtonControlIterate G dx hdx K W 0 = W := by rw [modifiedNewtonControlIterate]

/-- Step recurrence for `modifiedNewtonControlIterate`. -/
theorem modifiedNewtonControlIterate_succ
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (K : ℕ) (W : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    modifiedNewtonControlIterate G dx hdx K W (k + 1) =
      let uPrev := modifiedNewtonControlIterate G dx hdx K W k
      let uBase := modifiedNewtonControlIterate G dx hdx K W ((k / K) * K)
      let L := (Matrix.toEuclideanLin (adjointMatrix G dx uBase hdx 0)ᵀ).toContinuousLinearMap
      uPrev - L.inverse (dx • (controlFunctional G dx uPrev - W)) := by
  rw [modifiedNewtonControlIterate]

/-- For `K = 1`, `modifiedNewtonControlIterate` coincides identically with
`newtonControlIterate`. -/
theorem newtonControlIterate_eq_modified_one
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (W : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    newtonControlIterate G dx hdx W k = modifiedNewtonControlIterate G dx hdx 1 W k := by
  induction k with
  | zero => rw [newtonControlIterate_zero, modifiedNewtonControlIterate_zero]
  | succ k ih =>
    rw [newtonControlIterate_succ, modifiedNewtonControlIterate_succ, Nat.div_one, mul_one, ← ih]
    rfl

/-- Exact linear-system relation for each step of `modifiedNewtonControlIterate` when the frozen
Jacobian at step `(k / K) * K` is nonsingular. -/
theorem modifiedNewtonControlIterate_linearSystem
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (dx : ℝ) (hdx : 0 ≤ dx) (K : ℕ) (W : EuclideanSpace ℝ (Fin N)) (k : ℕ)
    (hdet : (adjointMatrix G dx
      (modifiedNewtonControlIterate G dx hdx K W ((k / K) * K)) hdx 0).det ≠ 0) :
    Matrix.toEuclideanLin
      (adjointMatrix G dx (modifiedNewtonControlIterate G dx hdx K W ((k / K) * K)) hdx 0)ᵀ
      (modifiedNewtonControlIterate G dx hdx K W k -
        modifiedNewtonControlIterate G dx hdx K W (k + 1)) =
      dx • (controlFunctional G dx (modifiedNewtonControlIterate G dx hdx K W k) - W) := by
  have hdetT : (adjointMatrix G dx
      (modifiedNewtonControlIterate G dx hdx K W ((k / K) * K)) hdx 0)ᵀ.det ≠ 0 := by
    simpa [Matrix.det_transpose] using hdet
  have hinv := isInvertible_toEuclideanLin_of_det_ne_zero hdetT
  rw [modifiedNewtonControlIterate_succ, sub_sub_cancel]
  exact hinv.self_apply_inverse _

/-- Discrete quadrature control functional $\mathcal{F}_h(U_0) = \sum_{l=0}^M \alpha_l U_{h,l}$
from Section 3.2 (`lines 663–664`). -/
def discreteControlFunctional {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    (U_h : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ∑ l : Fin (M + 1), Q.weights l • U_h l

/-- Unfolding equality for `Papers.arxiv_2505_02047.discreteControlFunctional`. -/
theorem discreteControlFunctional_def {M : ℕ} (Q : Quadrature.UnitRule (M + 1)) :
    discreteControlFunctional (N := N) Q =
      fun U_h ↦ ∑ l : Fin (M + 1), Q.weights l • U_h l := rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_02047.discreteControlFunctional`. -/
@[simp, grind =]
theorem discreteControlFunctional_apply {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    (U_h : Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :
    discreteControlFunctional Q U_h = ∑ l : Fin (M + 1), Q.weights l • U_h l := rfl

/-- Relationship between `discreteControlFunctional` evaluated on exact nodal samples
`l ↦ f (dx * Q.nodes l)` and `Quadrature.UnitRule.evalInterval 0 dx f` when `dx ≠ 0`. -/
theorem discreteControlFunctional_eq_evalInterval {M : ℕ} (Q : Quadrature.UnitRule (M + 1))
    {dx : ℝ} (hdx : dx ≠ 0) (f : ℝ → EuclideanSpace ℝ (Fin N)) :
    discreteControlFunctional Q (fun l ↦ f (dx * Q.nodes l)) =
      dx⁻¹ • Q.evalInterval 0 dx f := by
  rw [discreteControlFunctional_apply, Q.evalInterval_apply, smul_smul, inv_mul_cancel₀ hdx,
    one_smul]
  simp_rw [zero_add]

/-- Quadrature and ODE discretization error bound comparing the exact average `controlFunctional`
with `discreteControlFunctional Q U_h` for a degree-`d` exact rule `Q` with nodes in `[0, 1]`. -/
theorem norm_controlFunctional_sub_discreteControlFunctional_le {M d : ℕ}
    {Q : Quadrature.UnitRule (M + 1)} (hQ_mem : Q.IsInUnitInterval) (hQ_deg : Q.IsExactOfDegree d)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx B ε : ℝ} (hdx : 0 < dx) (U₀ : EuclideanSpace ℝ (Fin N))
    (hU_cd : ContDiffOn ℝ (d + 1) (controlFlow G dx U₀) (Icc 0 dx))
    (hB : ∀ s ∈ Icc 0 dx,
      ‖iteratedDerivWithin (d + 1) (controlFlow G dx U₀) (Icc 0 dx) s‖ ≤ B)
    {U_h : Fin (M + 1) → EuclideanSpace ℝ (Fin N)}
    (hU_h : ∀ l : Fin (M + 1), ‖U_h l - controlFlow G dx U₀ (dx * Q.nodes l)‖ ≤ ε) :
    ‖controlFunctional G dx U₀ - discreteControlFunctional Q U_h‖ ≤
      (1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dx ^ (d + 1) + Q.weightNorm * ε := by
  let U := controlFlow G dx U₀
  have hquad : ‖(∫ x in (0 : ℝ)..dx, U x) - Q.evalInterval 0 dx U‖ ≤
      (1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dx ^ (d + 2) := by
    simpa only [zero_add] using Q.norm_integral_sub_evalInterval_le_of_contDiff
      hQ_mem hQ_deg (t₀ := 0) hdx (by simpa only [zero_add] using hU_cd)
      (by simpa only [zero_add] using hB)
  have havg_quad : ‖controlFunctional G dx U₀ -
      discreteControlFunctional Q (fun l ↦ U (dx * Q.nodes l))‖ ≤
      (1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dx ^ (d + 1) := by
    rw [discreteControlFunctional_eq_evalInterval Q hdx.ne' U, controlFunctional_apply,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdx.le)]
    calc dx⁻¹ * ‖(∫ x in (0 : ℝ)..dx, U x) - Q.evalInterval 0 dx U‖
        ≤ dx⁻¹ * ((1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dx ^ (d + 2)) := by
            gcongr
      _ = (1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dx ^ (d + 1) := by
            rw [pow_succ', ← mul_assoc]
            field_simp [hdx.ne']
  have hode : ‖discreteControlFunctional Q (fun l ↦ U (dx * Q.nodes l)) -
      discreteControlFunctional Q U_h‖ ≤ Q.weightNorm * ε := by
    have hdiff : discreteControlFunctional Q (fun l ↦ U (dx * Q.nodes l)) -
        discreteControlFunctional Q U_h =
        ∑ l : Fin (M + 1), Q.weights l • (U (dx * Q.nodes l) - U_h l) := by
      simp [discreteControlFunctional_apply, smul_sub, Finset.sum_sub_distrib]
    rw [hdiff]
    calc ‖∑ l : Fin (M + 1), Q.weights l • (U (dx * Q.nodes l) - U_h l)‖
        ≤ ∑ l : Fin (M + 1), ‖Q.weights l • (U (dx * Q.nodes l) - U_h l)‖ := norm_sum_le _ _
      _ = ∑ l : Fin (M + 1), |Q.weights l| * ‖U (dx * Q.nodes l) - U_h l‖ := by
            simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ l : Fin (M + 1), |Q.weights l| * ε := by
            gcongr with l
            rw [norm_sub_rev]
            exact hU_h l
      _ = Q.weightNorm * ε := by rw [← Finset.sum_mul, Q.weightNorm_apply]
  calc ‖controlFunctional G dx U₀ - discreteControlFunctional Q U_h‖
      = ‖(controlFunctional G dx U₀ - discreteControlFunctional Q (fun l ↦ U (dx * Q.nodes l))) +
          (discreteControlFunctional Q (fun l ↦ U (dx * Q.nodes l)) -
            discreteControlFunctional Q U_h)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖controlFunctional G dx U₀ - discreteControlFunctional Q (fun l ↦ U (dx * Q.nodes l))‖ +
          ‖discreteControlFunctional Q (fun l ↦ U (dx * Q.nodes l)) -
            discreteControlFunctional Q U_h‖ := norm_add_le _ _
    _ ≤ (1 + Q.weightNorm) * B / ((d + 1).factorial : ℝ) * dx ^ (d + 1) + Q.weightNorm * ε :=
        add_le_add havg_quad hode

end NewtonAndDiscrete

/-! ### 6. Non-Vacuous Concrete Scalar Instantiation (`N = 1`, `G x u = u`, `dx = 1`) -/

section ScalarWitness

private lemma scalarExp_continuousOn_fderiv :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ ((fun (_ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) ↦ u) p.1) p.2)
      (Icc 0 1 ×ˢ univ) := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ ((fun (_ : ℝ) (u : EuclideanSpace ℝ (Fin 1)) ↦ u) p.1) p.2) =
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext p v i; simp
  rw [hfun]
  exact continuousOn_const

/-- Verification that `balanceODEField` on `N = 1` with `f = id`, `S = id`, `H' = 1` recovers
`G x u = u`. -/
theorem balanceODEField_scalarExp (x : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    balanceODEField (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      id (fun _ ↦ 1) x u = u := by
  simp [balanceODEField_apply]

/-- Explicit solution `controlFlow (fun _ u ↦ u) 1 U₀ x = exp x • U₀` on `[0, 1]`. -/
theorem controlFlow_scalarExp (U₀ : EuclideanSpace ℝ (Fin 1)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    controlFlow (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) 1 U₀ x = Real.exp x • U₀ := by
  have hcont : ContinuousOn (fun τ : ℝ ↦ Real.exp τ • U₀) (Icc 0 1) :=
    Continuous.continuousOn (by fun_prop)
  have heq := eqOn_controlFlow_of_hasDerivAt (G := fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u)
    (dx := 1) (K := 1) zero_le_one continuous_snd.continuousOn
    (fun _ _ x y ↦ by simp) (U₀ := U₀) (γ := fun τ ↦ Real.exp τ • U₀) hcont
    (by simp) (fun τ _ ↦ (Real.hasDerivAt_exp τ).smul_const U₀) hx
  exact heq.symm

/-- Explicit evaluation `controlFunctional (fun _ u ↦ u) 1 U₀ = (exp 1 - 1) • U₀`. -/
theorem controlFunctional_scalarExp (U₀ : EuclideanSpace ℝ (Fin 1)) :
    controlFunctional (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) 1 U₀ =
      (Real.exp 1 - 1) • U₀ := by
  rw [controlFunctional_apply, inv_one, one_smul]
  have hcongr : ∫ x in (0 : ℝ)..1,
      controlFlow (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) 1 U₀ x =
      ∫ x in (0 : ℝ)..1, Real.exp x • U₀ :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      exact controlFlow_scalarExp U₀ hx
  rw [hcongr, intervalIntegral.integral_smul_const]
  simp [integral_exp]

/-- Explicit adjoint variable for `N = 1`, `G x u = u`, `dx = 1`:
`adjointVar ... 0 x = (exp (1 - x) - 1) • e₀` for all `x : ℝ`. -/
theorem adjointVar_scalarExp (U₀ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    adjointVar (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) 1 U₀ zero_le_one 0 x =
      (Real.exp (1 - x) - 1) • EuclideanSpace.single 0 (1 : ℝ) := by
  let G : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ u ↦ u
  have hflow_cont : ContinuousOn (controlFlow G 1 U₀) (Icc 0 1) :=
    continuousOn_controlFlow (K := 1) zero_le_one continuous_snd.continuousOn
      (fun _ _ x y ↦ by simp [G]) U₀
  have hM := continuous_adjointLinearOp zero_le_one scalarExp_continuousOn_fderiv hflow_cont
  have hM_eq : ∀ τ : ℝ, adjointLinearOp G 1 U₀ zero_le_one τ =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun τ ↦ by
    rw [adjointLinearOp_apply, TauCeti.extendIcc_apply]
    have hf : fderiv ℝ (G (projIcc 0 1 zero_le_one τ))
        (controlFlow G 1 U₀ (projIcc 0 1 zero_le_one τ)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      change fderiv ℝ (fun u ↦ u) _ = _; exact fderiv_fun_id
    rw [hf, ContinuousLinearMap.adjoint_id]
  let lam : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun τ ↦ (Real.exp (1 - τ) - 1) • EuclideanSpace.single 0 (1 : ℝ)
  have heq := eq_adjointVar_of_hasDerivAt zero_le_one hM 0 (lam := lam) (by simp [lam])
    (fun τ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (1 - s) - 1) (-Real.exp (1 - τ)) τ := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) τ := by
          simpa only [zero_sub] using (hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_id' τ)
        simpa only [mul_neg_one] using (hlin.exp).sub_const (1 : ℝ)
      have hd := hd1.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      refine hd.congr_deriv ?_
      rw [hM_eq τ]
      simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.id_apply, lam,
        sub_smul, one_smul, neg_sub]
      rw [neg_smul]
      abel) x
  exact heq.symm

/-- Non-vacuity check: the scalar exponential system satisfies all hypotheses of the main
control-gradient theorem (`hasFDerivAt_controlFunctional`), and its derivative equals
`(Real.exp 1 - 1) • id`. -/
theorem hasFDerivAt_controlFunctional_scalarExp (U₀ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (controlFunctional (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) 1)
      ((Real.exp 1 - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) U₀ := by
  let G : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ u ↦ u
  have hgrad := hasFDerivAt_controlFunctional (G := G) (dx := 1) (K := 1) zero_lt_one
    continuous_snd.continuousOn (fun _ _ ↦ contDiff_id) scalarExp_continuousOn_fderiv
    (fun _ _ x y ↦ by simp [G]) U₀
  have hlin : (1 : ℝ)⁻¹ •
      (Matrix.toEuclideanLin (adjointMatrix G 1 U₀ zero_lt_one.le 0)ᵀ).toContinuousLinearMap =
      (Real.exp 1 - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [inv_one, one_smul]
    ext v i; fin_cases i
    change ((adjointMatrix G 1 U₀ zero_lt_one.le 0)ᵀ *ᵥ v.ofLp) 0 =
      (Real.exp 1 - 1) * v.ofLp 0
    simp [adjointMatrix_apply, adjointVar_scalarExp, Matrix.mulVec, dotProduct, G]
  rwa [hlin] at hgrad

/-- Exact one-step Newton convergence for the scalar exponential system: starting from any `W`,
`newtonControlIterate ... W 1 = (exp 1 - 1)⁻¹ • W` and hits `controlFunctional ... = W`. -/
theorem newtonControlIterate_scalarExp_one (W : EuclideanSpace ℝ (Fin 1)) :
    newtonControlIterate (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) 1 zero_le_one W 1 =
      (Real.exp 1 - 1)⁻¹ • W ∧
    controlFunctional (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) 1
      (newtonControlIterate (fun _ (u : EuclideanSpace ℝ (Fin 1)) ↦ u) 1 zero_le_one W 1) =
      W := by
  let G : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ u ↦ u
  have hne : Real.exp 1 - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    linarith
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (Matrix.toEuclideanLin (adjointMatrix G 1 W zero_le_one 0)ᵀ).toContinuousLinearMap
  have hL_eq : L = (Real.exp 1 - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v i; fin_cases i
    change ((adjointMatrix G 1 W zero_le_one 0)ᵀ *ᵥ v.ofLp) 0 = (Real.exp 1 - 1) * v.ofLp 0
    simp [adjointMatrix_apply, adjointVar_scalarExp, Matrix.mulVec, dotProduct, G]
  have hinv_eq : L.inverse = (Real.exp 1 - 1)⁻¹ •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_ <;>
    · rw [hL_eq]; ext v i; simp [hne]
  have hstep : newtonControlIterate G 1 zero_le_one W 1 = (Real.exp 1 - 1)⁻¹ • W := by
    rw [newtonControlIterate_succ, newtonControlIterate_zero, newtonControlStep_def]
    change W - L.inverse (1 • (controlFunctional G 1 W - W)) = (Real.exp 1 - 1)⁻¹ • W
    rw [one_smul, controlFunctional_scalarExp, hinv_eq]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
    abel
  refine ⟨hstep, ?_⟩
  rw [hstep, controlFunctional_scalarExp, smul_smul, mul_inv_cancel₀ hne, one_smul]

end ScalarWitness

end Papers.arxiv_2505_02047
