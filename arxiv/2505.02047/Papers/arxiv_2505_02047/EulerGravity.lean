module
/- Source paper attribution (adapted work):
   Adapted from Irene Gómez-Bueno et al. (https://arxiv.org/abs/2505.02047); copyright (c) 2025
   the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2505_02047/README.md. -/
public import Papers.arxiv_2505_02047.BalanceLaw
public import Papers.arxiv_2505_02047.ControlAdjoint
public import Papers.arxiv_2505_02047.LocalControl
import Mathlib.Analysis.Calculus.FDeriv.WithLp
/-!
# Compressible Euler Equations with Gravity, 2 × 2 Reduction, and Test 5.1
Formalization of Section 5.5 (`lines 2709–2787` and `2912–2940` strictly before `\end{document}`
of `2019_wbcontrol.tex`) of Irene Gómez-Bueno, Manuel Jesús Castro
Díaz, and Carlos Parés, *High-order well-balanced methods for systems of balance laws: a
control-based approach* (`arXiv:2505.02047`).
1. **Compressible Euler equations with gravitational force** (`\label{euler_equations}`,
   `lines 2710–2745`):
   velocity `eulerVelocity`, internal energy density `eulerInternalEnergyDensity`, ideal-gas
   pressure `eulerPressure`, sound speed `eulerSoundSpeed`, total specific enthalpy
   `eulerTotalEnthalpy`, flux `eulerFlux`, gravitational source `eulerSource`, admissible
   non-sonic/non-stagnation domain `eulerOpenDomain`, openness `isOpen_eulerOpenDomain`,
   explicit flux Jacobian `eulerFluxJacobianMatrix` / `eulerFluxJacobian`, exact Fréchet
   differentiability `hasFDerivAt_eulerFlux`, explicit eigenvalues `u - c, u, u + c` and
   eigenvectors, and non-resonant strict hyperbolicity `eulerFlux_isNonResonantHyperbolicOn`.
2. **Stationary balance ODE field and reduced `2 × 2` system**
   (`\label{euler_edo_estacionaria}`, `\label{u'=Geuler}`, `\label{nablaGeuler}`,
   `lines 2746–2774`):
   the 3D stationary vector field `eulerODEField` (`contDiffOn_eulerODEField`) matching
   `balanceODEField` on `eulerOpenDomain` (`eulerBalanceODEField_eq`), the reduced 2-component
   field `eulerReducedField`, and its exact `2 × 2` Jacobian `eulerReducedJacobian` verified by
   `hasFDerivAt_eulerReducedField`.
3. **Adjoint and Newton `3 × 3 → 2 × 2` reduction** (`lines 2786–2787`):
   projection `eulerDropMom` and embedding `eulerInsertMom` reducing any $C^1$ Lipschitz
   3D field `G` (including open-domain bump localizations of `eulerODEField` via
   `LocalControl.lean`) with `G τ U 1 = 0` (`q_x = 0`) to `eulerProjField G qbar`: preservation
   of momentum along `controlFlow` and `controlFunctional`, exact closed form
   `adjointVar G dx U₀ hdx 1 x = (0, dx - x, 0)`, closed `2 × 2` adjoint system for indices
   `0` and `2` (`eulerDropMom_adjointVar_zero`, `eulerDropMom_adjointVar_two`), determinant
   factorization `det_adjointMatrix_eulerReduction`, and full one-step and inductive
   equivalence for `newtonControlStep` and `newtonControlIterate`.
4. **Non-vacuous Test 5.1 and localized Euler Newton witnesses** (`\label{test51_cini}`,
   `lines 2914–2922`):
   `test51Init = (1, 10, 52)` with `γ = 3 / 2` lies in `eulerOpenDomain (3 / 2)`, is
   supersonic (`u^2 = 100 > 3 / 2 = c^2`), explicitly evaluates `balanceODEField`,
   `eulerODEField`, `eulerReducedField`, and `eulerReducedJacobian`, and
   `euler_test51_controlNewton_witness` instantiates all `3 × 3 → 2 × 2` reduction theorems on
   a smooth open-domain localization of `eulerODEField (3 / 2)` around `test51Init`.

## Main declarations

- `Papers.arxiv_2505_02047.eulerVelocity`,
  `Papers.arxiv_2505_02047.eulerInternalEnergyDensity`,
  `Papers.arxiv_2505_02047.eulerPressure`,
  `Papers.arxiv_2505_02047.eulerSoundSpeed`,
  `Papers.arxiv_2505_02047.eulerTotalEnthalpy`,
  `Papers.arxiv_2505_02047.eulerFlux`,
  `Papers.arxiv_2505_02047.eulerSource`,
  `Papers.arxiv_2505_02047.eulerOpenDomain`,
  `Papers.arxiv_2505_02047.isOpen_eulerOpenDomain`,
  `Papers.arxiv_2505_02047.eulerFluxJacobianMatrix`,
  `Papers.arxiv_2505_02047.eulerFluxJacobian`,
  `Papers.arxiv_2505_02047.hasFDerivAt_eulerFlux`,
  `Papers.arxiv_2505_02047.fderiv_eulerFlux`,
  `Papers.arxiv_2505_02047.eulerFlux_isNonResonantHyperbolicOn`.
- `Papers.arxiv_2505_02047.eulerODEField`,
  `Papers.arxiv_2505_02047.contDiffOn_eulerODEField`,
  `Papers.arxiv_2505_02047.eulerBalanceODEField_eq`,
  `Papers.arxiv_2505_02047.eulerReducedField`,
  `Papers.arxiv_2505_02047.eulerReducedJacobian`,
  `Papers.arxiv_2505_02047.hasFDerivAt_eulerReducedField`.
- `Papers.arxiv_2505_02047.eulerDropMom`,
  `Papers.arxiv_2505_02047.eulerInsertMom`,
  `Papers.arxiv_2505_02047.eulerInsertMomLin`,
  `Papers.arxiv_2505_02047.eulerProjField`,
  `Papers.arxiv_2505_02047.controlFlow_coord_one_of_eq_zero`,
  `Papers.arxiv_2505_02047.eulerDropMom_controlFlow`,
  `Papers.arxiv_2505_02047.adjointVar_coord_one_of_eq_zero`,
  `Papers.arxiv_2505_02047.eulerDropMom_adjointVar_zero`,
  `Papers.arxiv_2505_02047.eulerDropMom_adjointVar_two`,
  `Papers.arxiv_2505_02047.det_adjointMatrix_eulerReduction`,
  `Papers.arxiv_2505_02047.newtonControlStep_eulerReduction`,
  `Papers.arxiv_2505_02047.newtonControlIterate_eulerReduction`.
- `Papers.arxiv_2505_02047.test51Init`,
  `Papers.arxiv_2505_02047.test51Init_mem_eulerOpenDomain`,
  `Papers.arxiv_2505_02047.test51Init_supersonic`,
  `Papers.arxiv_2505_02047.test51Init_balanceODEField`,
  `Papers.arxiv_2505_02047.test51ReducedInit_hasFDerivAt`,
  `Papers.arxiv_2505_02047.euler_test51_controlNewton_witness`.

## Source correspondence

- `2019_wbcontrol.tex`, Section 5.5:
  - `\label{euler_equations}` (`lines 2710–2735`): `eulerVelocity`,
    `eulerInternalEnergyDensity`, `eulerPressure`, `eulerSoundSpeed`, `eulerFlux`,
    `eulerSource`, `eulerOpenDomain`, `isOpen_eulerOpenDomain`, `hasFDerivAt_eulerFlux`,
    `eulerFlux_isNonResonantHyperbolicOn`.
  - `\label{euler_edo_estacionaria}`, `\label{u'=Geuler}` (`lines 2738–2765`):
    `eulerODEField`, `contDiffOn_eulerODEField`, `eulerBalanceODEField_eq`,
    `eulerReducedField`.
  - `\label{nablaGeuler}` (`lines 2766–2774`): `eulerReducedJacobian`,
    `hasFDerivAt_eulerReducedField`.
  - `lines 2786–2787` (reduction of `3 × 3` state, adjoint, and Newton systems to `2 × 2`):
    `eulerDropMom`, `eulerInsertMom`, `eulerProjField`,
    `controlFlow_coord_one_of_eq_zero`, `eulerDropMom_controlFlow`,
    `adjointVar_coord_one_of_eq_zero`, `eulerDropMom_adjointVar_zero`,
    `eulerDropMom_adjointVar_two`, `det_adjointMatrix_eulerReduction`,
    `newtonControlStep_eulerReduction`, `newtonControlIterate_eulerReduction`,
    `euler_test51_controlNewton_witness`.
  - `\label{test51_cini}` (`lines 2914–2922`): `test51Init`,
    `test51Init_mem_eulerOpenDomain`, `test51Init_supersonic`,
    `test51Init_balanceODEField`, `test51ReducedInit_hasFDerivAt`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2505_02047

private lemma hasFDerivAt_piLp_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {f : E → EuclideanSpace ℝ (Fin N)} {L : E →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {x : E} :
    HasFDerivAt f L x ↔
      ∀ i : Fin N, HasFDerivAt (fun y ↦ f y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  simp_rw [hasFDerivWithinAt_univ]

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma hasFDerivAt_fun_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E} (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x := by
  have h := (hasFDerivAt_inv hx).comp x hg
  refine h.congr_fderiv ?_
  ext v; simp [smul_eq_mul, mul_comm]

private lemma hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      (f x • (-(g x ^ 2)⁻¹ • g') + (g x)⁻¹ • f') x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hasFDerivAt_fun_inv hg hx)

/-! ### 1. Compressible Euler Equations with Gravitational Force -/

section EulerSystem

/-- Fluid velocity $u = q / \rho = U_1 / U_0$ for conservative state $U = (\rho, q, E)$. -/
noncomputable def eulerVelocity (U : EuclideanSpace ℝ (Fin 3)) : ℝ := U 1 / U 0

theorem eulerVelocity_def (U : EuclideanSpace ℝ (Fin 3)) : eulerVelocity U = U 1 / U 0 := rfl
@[simp, grind =]
theorem eulerVelocity_apply (U : EuclideanSpace ℝ (Fin 3)) : eulerVelocity U = U 1 / U 0 := rfl

/-- Internal energy density $\rho e = E - \frac{q^2}{2\rho} = U_2 - \frac{U_1^2}{2 U_0}$. -/
noncomputable def eulerInternalEnergyDensity (U : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  U 2 - (U 1) ^ 2 / (2 * U 0)

theorem eulerInternalEnergyDensity_def (U : EuclideanSpace ℝ (Fin 3)) :
    eulerInternalEnergyDensity U = U 2 - (U 1) ^ 2 / (2 * U 0) := rfl
@[simp, grind =]
theorem eulerInternalEnergyDensity_apply (U : EuclideanSpace ℝ (Fin 3)) :
    eulerInternalEnergyDensity U = U 2 - (U 1) ^ 2 / (2 * U 0) := rfl

/-- Ideal-gas pressure $p = (\gamma - 1)\rho e$ for adiabatic constant $\gamma$. -/
noncomputable def eulerPressure (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (γ - 1) * eulerInternalEnergyDensity U

theorem eulerPressure_def (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerPressure γ U = (γ - 1) * eulerInternalEnergyDensity U := rfl
@[simp, grind =]
theorem eulerPressure_apply (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerPressure γ U = (γ - 1) * eulerInternalEnergyDensity U := rfl

/-- Acoustic wave speed $c = \sqrt{\gamma p / \rho}$. -/
noncomputable def eulerSoundSpeed (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (γ * eulerPressure γ U / U 0)

theorem eulerSoundSpeed_def (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerSoundSpeed γ U = Real.sqrt (γ * eulerPressure γ U / U 0) := rfl
@[simp, grind =]
theorem eulerSoundSpeed_apply (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerSoundSpeed γ U = Real.sqrt (γ * eulerPressure γ U / U 0) := rfl

/-- Squaring identity `c ^ 2 = γ * p / ρ` whenever `γ * p / ρ ≥ 0`. -/
theorem eulerSoundSpeed_sq {γ : ℝ} {U : EuclideanSpace ℝ (Fin 3)}
    (hnonneg : 0 ≤ γ * eulerPressure γ U / U 0) :
    eulerSoundSpeed γ U ^ 2 = γ * eulerPressure γ U / U 0 := Real.sq_sqrt hnonneg

/-- Total specific enthalpy $H_{\mathrm{tot}} = (E + p) / \rho = (U_2 + p) / U_0$. -/
noncomputable def eulerTotalEnthalpy (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (U 2 + eulerPressure γ U) / U 0

theorem eulerTotalEnthalpy_def (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerTotalEnthalpy γ U = (U 2 + eulerPressure γ U) / U 0 := rfl
@[simp, grind =]
theorem eulerTotalEnthalpy_apply (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerTotalEnthalpy γ U = (U 2 + eulerPressure γ U) / U 0 := rfl

/-- Physical flux $f(U) = (q,\, q^2/\rho + p,\, (q/\rho)(E + p))^T$ of the 1D compressible Euler
equations. -/
noncomputable def eulerFlux (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![U 1, (U 1) ^ 2 / U 0 + eulerPressure γ U,
    (U 1 / U 0) * (U 2 + eulerPressure γ U)]

theorem eulerFlux_def (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerFlux γ U = WithLp.toLp 2 ![U 1, (U 1) ^ 2 / U 0 + eulerPressure γ U,
      (U 1 / U 0) * (U 2 + eulerPressure γ U)] := rfl

@[simp, grind =]
theorem eulerFlux_apply_zero (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) : eulerFlux γ U 0 = U 1 := rfl

@[simp, grind =]
theorem eulerFlux_apply_one (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerFlux γ U 1 = (U 1) ^ 2 / U 0 + eulerPressure γ U := rfl

@[simp, grind =]
theorem eulerFlux_apply_two (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerFlux γ U 2 = (U 1 / U 0) * (U 2 + eulerPressure γ U) := rfl

/-- Gravitational source vector $S(U) = (0, -\rho, -q)^T$. -/
noncomputable def eulerSource (U : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, -U 0, -U 1]

theorem eulerSource_def (U : EuclideanSpace ℝ (Fin 3)) :
    eulerSource U = WithLp.toLp 2 ![0, -U 0, -U 1] := rfl

@[simp, grind =]
theorem eulerSource_apply_zero (U : EuclideanSpace ℝ (Fin 3)) : eulerSource U 0 = 0 := rfl

@[simp, grind =]
theorem eulerSource_apply_one (U : EuclideanSpace ℝ (Fin 3)) : eulerSource U 1 = -U 0 := rfl

@[simp, grind =]
theorem eulerSource_apply_two (U : EuclideanSpace ℝ (Fin 3)) : eulerSource U 2 = -U 1 := rfl

/-- Admissible non-sonic, non-stagnation state domain `Ω` where `ρ > 0`, `p > 0`, `q ≠ 0`, and
`u^2 ≠ c^2`. -/
def eulerOpenDomain (γ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {U | 0 < U 0 ∧ 0 < eulerPressure γ U ∧ U 1 ≠ 0 ∧
    (eulerVelocity U) ^ 2 ≠ γ * eulerPressure γ U / U 0}

theorem eulerOpenDomain_def (γ : ℝ) :
    eulerOpenDomain γ =
      {U | 0 < U 0 ∧ 0 < eulerPressure γ U ∧ U 1 ≠ 0 ∧
        (eulerVelocity U) ^ 2 ≠ γ * eulerPressure γ U / U 0} := rfl

@[simp, grind =]
theorem mem_eulerOpenDomain_iff (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    U ∈ eulerOpenDomain γ ↔
      0 < U 0 ∧ 0 < eulerPressure γ U ∧ U 1 ≠ 0 ∧
        (eulerVelocity U) ^ 2 ≠ γ * eulerPressure γ U / U 0 := Iff.rfl

/-- Exact non-sonic, non-stagnation domain `eulerOpenDomain γ` is open in `ℝ³`. -/
theorem isOpen_eulerOpenDomain (γ : ℝ) : IsOpen (eulerOpenDomain γ) := by
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 3)) := {U | 0 < U 0 ∧ U 1 ≠ 0}
  have hΩ₀ : IsOpen Ω₀ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.isOpen_preimage _ isOpen_Ioi).inter
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.isOpen_preimage _
        isClosed_singleton.isOpen_compl)
  have hp0 : ContinuousOn (fun U : EuclideanSpace ℝ (Fin 3) ↦ U 0) Ω₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousOn
  have hp1 : ContinuousOn (fun U : EuclideanSpace ℝ (Fin 3) ↦ U 1) Ω₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousOn
  have hp2 : ContinuousOn (fun U : EuclideanSpace ℝ (Fin 3) ↦ U 2) Ω₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn
  have hρ : ∀ U ∈ Ω₀, U 0 ≠ 0 := fun _ hU ↦ hU.1.ne'
  have h2ρ : ∀ U ∈ Ω₀, 2 * U 0 ≠ 0 := fun _ hU ↦ mul_ne_zero two_ne_zero hU.1.ne'
  have hp_cont : ContinuousOn (eulerPressure γ) Ω₀ :=
    continuousOn_const.mul (hp2.sub ((hp1.pow 2).div (continuousOn_const.mul hp0) h2ρ))
  have hd_cont : ContinuousOn (fun U : EuclideanSpace ℝ (Fin 3) ↦
      (eulerVelocity U) ^ 2 - γ * eulerPressure γ U / U 0) Ω₀ :=
    ((hp1.div hp0 hρ).pow 2).sub ((continuousOn_const.mul hp_cont).div hp0 hρ)
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 3)) := Ω₀ ∩ eulerPressure γ ⁻¹' Ioi 0
  have hΩ₁ : IsOpen Ω₁ := hp_cont.isOpen_inter_preimage hΩ₀ isOpen_Ioi
  have heq : eulerOpenDomain γ =
      Ω₁ ∩ (fun U : EuclideanSpace ℝ (Fin 3) ↦
        (eulerVelocity U) ^ 2 - γ * eulerPressure γ U / U 0) ⁻¹' {(0 : ℝ)}ᶜ := by
    ext U
    simp only [mem_eulerOpenDomain_iff, mem_inter_iff, mem_preimage, mem_Ioi, mem_compl_iff,
      mem_singleton_iff, sub_ne_zero, Ω₁, Ω₀, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (hd_cont.mono inter_subset_left).isOpen_inter_preimage hΩ₁ isClosed_singleton.isOpen_compl

/-- Explicit `3 × 3` Jacobian matrix $D_f(U)$ of the compressible Euler flux. -/
noncomputable def eulerFluxJacobianMatrix (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let u := eulerVelocity U
  let Htot := eulerTotalEnthalpy γ U
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 0 else if j = 1 then 1 else 0
    else if i = 1 then
      if j = 0 then (γ - 3) / 2 * u ^ 2
      else if j = 1 then (3 - γ) * u
      else γ - 1
    else
      if j = 0 then u * ((γ - 1) / 2 * u ^ 2 - Htot)
      else if j = 1 then Htot - (γ - 1) * u ^ 2
      else γ * u

/-- Continuous linear map $D_f(U)$ associated to `eulerFluxJacobianMatrix γ U`. -/
noncomputable def eulerFluxJacobian (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Matrix.toEuclideanLin (eulerFluxJacobianMatrix γ U)).toContinuousLinearMap

theorem eulerFluxJacobian_def (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerFluxJacobian γ U =
      (Matrix.toEuclideanLin (eulerFluxJacobianMatrix γ U)).toContinuousLinearMap := rfl

private lemma eulerFluxJacobian_apply_coord (γ : ℝ) (U v : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    eulerFluxJacobian γ U v i =
      eulerFluxJacobianMatrix γ U i 0 * v 0 + eulerFluxJacobianMatrix γ U i 1 * v 1 +
      eulerFluxJacobianMatrix γ U i 2 * v 2 := by
  change (eulerFluxJacobianMatrix γ U *ᵥ v.ofLp) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

@[simp]
theorem eulerFluxJacobian_apply_zero (γ : ℝ) (U v : EuclideanSpace ℝ (Fin 3)) :
    eulerFluxJacobian γ U v 0 = v 1 := by
  rw [eulerFluxJacobian_apply_coord]; simp [eulerFluxJacobianMatrix]

@[simp]
theorem eulerFluxJacobian_apply_one (γ : ℝ) (U v : EuclideanSpace ℝ (Fin 3)) :
    eulerFluxJacobian γ U v 1 =
      ((γ - 3) / 2 * eulerVelocity U ^ 2) * v 0 +
      ((3 - γ) * eulerVelocity U) * v 1 + (γ - 1) * v 2 := by
  rw [eulerFluxJacobian_apply_coord]; simp [eulerFluxJacobianMatrix]

@[simp]
theorem eulerFluxJacobian_apply_two (γ : ℝ) (U v : EuclideanSpace ℝ (Fin 3)) :
    eulerFluxJacobian γ U v 2 =
      (eulerVelocity U * ((γ - 1) / 2 * eulerVelocity U ^ 2 - eulerTotalEnthalpy γ U)) * v 0 +
      (eulerTotalEnthalpy γ U - (γ - 1) * eulerVelocity U ^ 2) * v 1 +
      (γ * eulerVelocity U) * v 2 := by
  rw [eulerFluxJacobian_apply_coord]; simp [eulerFluxJacobianMatrix]

/-- Explicit Fréchet derivative of `eulerFlux γ` at any state `U` with nonzero density
`U 0 ≠ 0`. -/
theorem hasFDerivAt_eulerFlux (γ : ℝ) {U : EuclideanSpace ℝ (Fin 3)} (hρ : U 0 ≠ 0) :
    HasFDerivAt (eulerFlux γ) (eulerFluxJacobian γ U) U := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p₂ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let u := eulerVelocity U
  have hp0 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 3) ↦ V 0) p₀ U := p₀.hasFDerivAt
  have hp1 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 3) ↦ V 1) p₁ U := p₁.hasFDerivAt
  have hp2 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 3) ↦ V 2) p₂ U := p₂.hasFDerivAt
  have h2ρ : 2 * U 0 ≠ 0 := mul_ne_zero two_ne_zero hρ
  have hq2 := hp1.fun_mul hp1
  have hkin := hasFDerivAt_fun_div hq2 ((hasFDerivAt_const (2 : ℝ) U).fun_mul hp0) h2ρ
  have hp : HasFDerivAt (fun V ↦ eulerPressure γ V)
      (((γ - 1) / 2 * u ^ 2) • p₀ + (-(γ - 1) * u) • p₁ + (γ - 1) • p₂) U := by
    have hfun : (fun V : EuclideanSpace ℝ (Fin 3) ↦ eulerPressure γ V) =
        fun V ↦ (γ - 1) * (V 2 - (V 1 * V 1) / (2 * V 0)) := by ext V; simp [pow_two]
    rw [hfun]
    refine ((hasFDerivAt_const (γ - 1) U).fun_mul (hp2.fun_sub hkin)).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, zero_apply,
      p₀, p₁, p₂, EuclideanSpace.coe_proj, u, eulerVelocity_apply]
    field_simp [hρ]; ring
  rw [hasFDerivAt_piLp_iff, forall_fin_three]
  refine ⟨hp1.congr_fderiv (by ext v; simp [p₁]), ?_, ?_⟩
  · have h1 := (hasFDerivAt_fun_div hq2 hp0 hρ).fun_add hp
    have hfun1 : (fun V : EuclideanSpace ℝ (Fin 3) ↦ eulerFlux γ V 1) =
        fun V ↦ V 1 * V 1 / V 0 + eulerPressure γ V := by ext V; simp [pow_two]
    rw [hfun1]
    refine h1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
      eulerFluxJacobian_apply_one, add_apply, smul_apply, smul_eq_mul, p₀, p₁, p₂, u,
      eulerVelocity_apply]
    field_simp [hρ]; ring
  · have h2 := (hasFDerivAt_fun_div hp1 hp0 hρ).fun_mul (hp2.fun_add hp)
    have hfun2 : (fun V : EuclideanSpace ℝ (Fin 3) ↦ eulerFlux γ V 2) =
        fun V ↦ (V 1 / V 0) * (V 2 + eulerPressure γ V) := by ext V; simp
    rw [hfun2]
    refine h2.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
      eulerFluxJacobian_apply_two, eulerTotalEnthalpy_apply, add_apply, smul_apply, smul_eq_mul,
      p₀, p₁, p₂, u, eulerVelocity_apply, eulerPressure_apply, eulerInternalEnergyDensity_apply]
    field_simp [hρ]; ring

/-- Explicit formula `fderiv ℝ (eulerFlux γ) U = eulerFluxJacobian γ U` whenever `U 0 ≠ 0`. -/
theorem fderiv_eulerFlux (γ : ℝ) {U : EuclideanSpace ℝ (Fin 3)} (hρ : U 0 ≠ 0) :
    fderiv ℝ (eulerFlux γ) U = eulerFluxJacobian γ U :=
  (hasFDerivAt_eulerFlux γ hρ).fderiv

private lemma enthalpy_relation {γ : ℝ} {U : EuclideanSpace ℝ (Fin 3)} (hρ : U 0 ≠ 0)
    (hc : 0 ≤ γ * eulerPressure γ U / U 0) :
    (γ - 1) * eulerTotalEnthalpy γ U =
      eulerSoundSpeed γ U ^ 2 + (γ - 1) / 2 * eulerVelocity U ^ 2 := by
  rw [eulerSoundSpeed_sq hc, eulerTotalEnthalpy_apply, eulerVelocity_apply,
    eulerPressure_apply, eulerInternalEnergyDensity_apply]
  field_simp [hρ]
  ring

private lemma eulerFluxJacobian_eigenvec_pm {γ : ℝ} {U : EuclideanSpace ℝ (Fin 3)}
    (hρ : U 0 ≠ 0) (hc : 0 ≤ γ * eulerPressure γ U / U 0) {s : ℝ} (hs : s ^ 2 = 1) :
    let u := eulerVelocity U
    let c := eulerSoundSpeed γ U
    let Htot := eulerTotalEnthalpy γ U
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, u + s * c, Htot + s * (u * c)]
    eulerFluxJacobian γ U v = (u + s * c) • v := by
  intro u c Htot v
  have hH : (γ - 1) * Htot = c ^ 2 + (γ - 1) / 2 * u ^ 2 := enthalpy_relation hρ hc
  refine PiLp.ext fun k ↦ ?_
  revert k
  rw [forall_fin_three]
  refine ⟨by simp [v], ?_, ?_⟩
  · simp only [eulerFluxJacobian_apply_one, PiLp.smul_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hH - c ^ 2 * hs
  · simp only [eulerFluxJacobian_apply_two, PiLp.smul_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linear_combination u * hH

/-- First right eigenvector `(1, u - c, H_tot - u * c)` of `eulerFluxJacobian γ U` with
eigenvalue `u - c`. -/
theorem eulerFluxJacobian_eigenvec_sub {γ : ℝ} {U : EuclideanSpace ℝ (Fin 3)}
    (hρ : U 0 ≠ 0) (hc : 0 ≤ γ * eulerPressure γ U / U 0) :
    let u := eulerVelocity U
    let c := eulerSoundSpeed γ U
    let Htot := eulerTotalEnthalpy γ U
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, u - c, Htot - u * c]
    eulerFluxJacobian γ U v = (u - c) • v := by
  have hpm := eulerFluxJacobian_eigenvec_pm hρ hc (s := -1) (by norm_num)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hpm

/-- Second right eigenvector `(1, u, u^2 / 2)` of `eulerFluxJacobian γ U` with eigenvalue `u`. -/
theorem eulerFluxJacobian_eigenvec_mid (γ : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    let u := eulerVelocity U
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, u, u ^ 2 / 2]
    eulerFluxJacobian γ U v = u • v := by
  intro u v
  refine PiLp.ext fun k ↦ ?_; revert k; rw [forall_fin_three]; refine ⟨by simp [v], ?_, ?_⟩ <;>
    · simp only [eulerFluxJacobian_apply_one, eulerFluxJacobian_apply_two, PiLp.smul_apply,
        smul_eq_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Third right eigenvector `(1, u + c, H_tot + u * c)` of `eulerFluxJacobian γ U` with
eigenvalue `u + c`. -/
theorem eulerFluxJacobian_eigenvec_add {γ : ℝ} {U : EuclideanSpace ℝ (Fin 3)}
    (hρ : U 0 ≠ 0) (hc : 0 ≤ γ * eulerPressure γ U / U 0) :
    let u := eulerVelocity U
    let c := eulerSoundSpeed γ U
    let Htot := eulerTotalEnthalpy γ U
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, u + c, Htot + u * c]
    eulerFluxJacobian γ U v = (u + c) • v := by
  simpa only [one_mul] using eulerFluxJacobian_eigenvec_pm hρ hc (s := 1) (by norm_num)

/-- For `γ > 1`, the compressible Euler flux `eulerFlux γ` is non-resonant strictly hyperbolic on
`eulerOpenDomain γ` with eigenvalues `u - c < u < u + c`. -/
theorem eulerFlux_isNonResonantHyperbolicOn {γ : ℝ} (hγ : 1 < γ) :
    IsNonResonantHyperbolicOn (eulerFlux γ) (eulerOpenDomain γ) := by
  intro U hU
  rcases hU with ⟨hρ, hp, hq, hsonic⟩
  set u := eulerVelocity U; set c := eulerSoundSpeed γ U; set Htot := eulerTotalEnthalpy γ U
  have hc2_pos : 0 < γ * eulerPressure γ U / U 0 := div_pos (mul_pos (zero_lt_one.trans hγ) hp) hρ
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hc2_pos
  have hc2 : c ^ 2 = γ * eulerPressure γ U / U 0 := eulerSoundSpeed_sq hc2_pos.le
  let μ : Fin 3 → ℝ := fun i ↦ if i = 0 then u - c else if i = 1 then u else u + c
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![
    WithLp.toLp 2 ![1, u - c, Htot - u * c],
    WithLp.toLp 2 ![1, u, u ^ 2 / 2],
    WithLp.toLp 2 ![1, u + c, Htot + u * c]]
  refine ⟨μ, v, ?_, ?_, ?_⟩
  · exact (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i <;> simp only [μ, Fin.isValue] <;> norm_num <;> linarith).injective
  · intro i
    have hu_ne : u ≠ 0 := div_ne_zero hq hρ.ne'
    have hprod_ne : (u - c) * (u + c) ≠ 0 := by
      rw [show (u - c) * (u + c) = u ^ 2 - γ * eulerPressure γ U / U 0 by rw [← hc2]; ring]
      exact sub_ne_zero.mpr hsonic
    fin_cases i
    · simpa [μ] using left_ne_zero_of_mul hprod_ne
    · simpa [μ] using hu_ne
    · simpa [μ] using right_ne_zero_of_mul hprod_ne
  · intro i
    have hvne : v i ≠ 0 := by
      intro h0; have hcoord : v i 0 = 0 := by simp [h0]
      fin_cases i <;> simp [v] at hcoord
    refine ⟨hvne, ?_⟩; rw [fderiv_eulerFlux γ hρ.ne']
    fin_cases i
    · dsimp only [μ, v]; exact eulerFluxJacobian_eigenvec_sub hρ.ne' hc2_pos.le
    · dsimp only [μ, v]; exact eulerFluxJacobian_eigenvec_mid γ U
    · dsimp only [μ, v]; exact eulerFluxJacobian_eigenvec_add hρ.ne' hc2_pos.le

/-- For `γ > 1`, `eulerFlux γ` is strictly hyperbolic on `eulerOpenDomain γ`. -/
theorem eulerFlux_isStrictlyHyperbolicOn {γ : ℝ} (hγ : 1 < γ) :
    IsStrictlyHyperbolicOn (eulerFlux γ) (eulerOpenDomain γ) :=
  (eulerFlux_isNonResonantHyperbolicOn hγ).isStrictlyHyperbolicOn

end EulerSystem

/-! ### 2. Stationary Balance ODE Field and 2 × 2 Reduced System -/

section StationaryAndReduced

/-- Explicit 3-component stationary balance ODE vector field with `G(x, U)_1 = 0` (`q_x = 0`). -/
noncomputable def eulerODEField (γ : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let ρ := U 0
  let u := eulerVelocity U
  let c2 := γ * eulerPressure γ U / ρ
  WithLp.toLp 2 ![-ρ / (c2 - u ^ 2) * H' x, 0,
    -(ρ / (γ - 1)) * (1 + (3 - γ) / 2 * (u ^ 2 / (c2 - u ^ 2))) * H' x]

theorem eulerODEField_def (γ : ℝ) (H' : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerODEField γ H' x U =
      WithLp.toLp 2 ![-U 0 / (γ * eulerPressure γ U / U 0 - eulerVelocity U ^ 2) * H' x, 0,
        -(U 0 / (γ - 1)) * (1 + (3 - γ) / 2 *
          (eulerVelocity U ^ 2 / (γ * eulerPressure γ U / U 0 - eulerVelocity U ^ 2))) *
          H' x] := rfl

@[simp, grind =]
theorem eulerODEField_apply_zero (γ : ℝ) (H' : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerODEField γ H' x U 0 =
      -U 0 / (γ * eulerPressure γ U / U 0 - (eulerVelocity U) ^ 2) * H' x := rfl

@[simp, grind =]
theorem eulerODEField_apply_one (γ : ℝ) (H' : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerODEField γ H' x U 1 = 0 := rfl

@[simp, grind =]
theorem eulerODEField_apply_two (γ : ℝ) (H' : ℝ → ℝ) (x : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    eulerODEField γ H' x U 2 = -(U 0 / (γ - 1)) * (1 + (3 - γ) / 2 *
      ((eulerVelocity U) ^ 2 / (γ * eulerPressure γ U / U 0 - (eulerVelocity U) ^ 2))) * H' x := rfl

/-- Smooth (`C¹`) spatial regularity of `eulerODEField γ H' x` on `eulerOpenDomain γ` when `1 < γ`.
-/
theorem contDiffOn_eulerODEField {γ : ℝ} (hγ : 1 < γ) (H' : ℝ → ℝ) (x : ℝ) :
    ContDiffOn ℝ 1 (eulerODEField γ H' x) (eulerOpenDomain γ) := by
  have hp0 : ContDiffOn ℝ 1 (fun U : EuclideanSpace ℝ (Fin 3) ↦ U 0) (eulerOpenDomain γ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ 1 (fun U : EuclideanSpace ℝ (Fin 3) ↦ U 1) (eulerOpenDomain γ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn
  have hp2 : ContDiffOn ℝ 1 (fun U : EuclideanSpace ℝ (Fin 3) ↦ U 2) (eulerOpenDomain γ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
  have hρ : ∀ U ∈ eulerOpenDomain γ, U 0 ≠ 0 := fun _ hU ↦ hU.1.ne'
  have h2ρ : ∀ U ∈ eulerOpenDomain γ, 2 * U 0 ≠ 0 := fun _ hU ↦ mul_ne_zero two_ne_zero hU.1.ne'
  have hp_cd : ContDiffOn ℝ 1 (eulerPressure γ) (eulerOpenDomain γ) :=
    contDiffOn_const.mul (hp2.sub ((hp1.pow 2).fun_div (contDiffOn_const.mul hp0) h2ρ))
  have hd_cd : ContDiffOn ℝ 1 (fun U : EuclideanSpace ℝ (Fin 3) ↦
      γ * eulerPressure γ U / U 0 - (U 1 / U 0) ^ 2) (eulerOpenDomain γ) :=
    ((contDiffOn_const.mul hp_cd).fun_div hp0 hρ).sub ((hp1.fun_div hp0 hρ).pow 2)
  have hd_ne : ∀ U ∈ eulerOpenDomain γ,
      γ * eulerPressure γ U / U 0 - (U 1 / U 0) ^ 2 ≠ 0 := fun _ hU ↦
    sub_ne_zero.mpr hU.2.2.2.symm
  have hf0 : ContDiffOn ℝ 1 (fun U ↦ eulerODEField γ H' x U 0) (eulerOpenDomain γ) :=
    (hp0.neg.fun_div hd_cd hd_ne).mul contDiffOn_const
  have hf2 : ContDiffOn ℝ 1 (fun U ↦ eulerODEField γ H' x U 2) (eulerOpenDomain γ) :=
    (((hp0.fun_div contDiffOn_const fun _ _ ↦ sub_ne_zero.mpr hγ.ne').neg).mul
      (contDiffOn_const.add
        (contDiffOn_const.mul (((hp1.fun_div hp0 hρ).pow 2).fun_div hd_cd hd_ne)))).mul
      contDiffOn_const
  have hfun : eulerODEField γ H' x = fun U ↦
      eulerODEField γ H' x U 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      eulerODEField γ H' x U 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext U i; fin_cases i <;> simp
  rw [hfun]
  exact (hf0.smul contDiffOn_const).add (hf2.smul contDiffOn_const)

/-- On `eulerOpenDomain γ` with `1 < γ`, the abstract stationary ODE field
`balanceODEField (eulerFlux γ) eulerSource H' x U` coincides with `eulerODEField γ H' x U`. -/
theorem eulerBalanceODEField_eq {γ : ℝ} (hγ : 1 < γ) (H' : ℝ → ℝ) (x : ℝ)
    {U : EuclideanSpace ℝ (Fin 3)} (hU : U ∈ eulerOpenDomain γ) :
    balanceODEField (eulerFlux γ) eulerSource H' x U = eulerODEField γ H' x U := by
  have hnr := eulerFlux_isNonResonantHyperbolicOn hγ
  have hinv := isInvertible_fderiv_of_nonResonant hnr hU
  rcases hU with ⟨hρ, hp, _, hsonic⟩
  have hc2_nn : 0 ≤ γ * eulerPressure γ U / U 0 :=
    (div_pos (mul_pos (zero_lt_one.trans hγ) hp) hρ).le
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  set ρ := U 0
  set u := eulerVelocity U
  set c2 := γ * eulerPressure γ U / ρ
  set Htot := eulerTotalEnthalpy γ U
  have hd2 : γ * eulerPressure γ U - u ^ 2 * ρ ≠ 0 := by
    intro h0; apply sub_ne_zero.mpr hsonic.symm
    dsimp only [c2]; rw [sub_eq_zero, div_eq_iff hρ.ne']; linarith
  have hH_eq : Htot = (γ * eulerPressure γ U / ρ + (γ - 1) / 2 * u ^ 2) / (γ - 1) := by
    have h1 := enthalpy_relation hρ.ne' hc2_nn
    rw [eulerSoundSpeed_sq hc2_nn] at h1
    exact (eq_div_iff hγ1).mpr (by linarith [h1])
  have hq_eq : U 1 = ρ * u := by rw [show u = U 1 / ρ from rfl, mul_div_cancel₀ _ hρ.ne']
  have happ : fderiv ℝ (eulerFlux γ) U (eulerODEField γ H' x U) = H' x • eulerSource U := by
    rw [fderiv_eulerFlux γ hρ.ne']
    refine PiLp.ext fun k ↦ ?_; revert k; rw [forall_fin_three]; refine ⟨by simp, ?_, ?_⟩
    · simp only [eulerFluxJacobian_apply_one, eulerODEField_apply_zero,
        eulerODEField_apply_one, eulerODEField_apply_two, PiLp.smul_apply, smul_eq_mul,
        eulerSource_apply_one]
      change ((γ - 3) / 2 * u ^ 2) * (-ρ / (c2 - u ^ 2) * H' x) + ((3 - γ) * u) * 0 +
          (γ - 1) * (-(ρ / (γ - 1)) * (1 + (3 - γ) / 2 * (u ^ 2 / (c2 - u ^ 2))) * H' x) =
        H' x * -ρ
      dsimp only [c2]; field_simp [hρ.ne', hγ1, hd2]; ring
    · simp only [eulerFluxJacobian_apply_two, eulerODEField_apply_zero,
        eulerODEField_apply_one, eulerODEField_apply_two, PiLp.smul_apply, smul_eq_mul,
        eulerSource_apply_two, hq_eq]
      change (u * ((γ - 1) / 2 * u ^ 2 - Htot)) * (-ρ / (c2 - u ^ 2) * H' x) +
          (Htot - (γ - 1) * u ^ 2) * 0 +
          (γ * u) * (-(ρ / (γ - 1)) * (1 + (3 - γ) / 2 * (u ^ 2 / (c2 - u ^ 2))) * H' x) =
        H' x * -(ρ * u)
      rw [hH_eq]; dsimp only [c2]; field_simp [hρ.ne', hγ1, hd2]; ring
  rw [balanceODEField_apply, ← happ, hinv.inverse_apply_self]

/-- Reduced 2-component ODE field `G(x, \hat{U})` in the variables `\hat{U} = (ρ, E)` with
fixed discharge `q`. -/
noncomputable def eulerReducedField (γ q : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (Uhat : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let ρ := Uhat 0; let E := Uhat 1; let u := q / ρ
  let c2 := γ * (γ - 1) * (E - q ^ 2 / (2 * ρ)) / ρ
  WithLp.toLp 2 ![-ρ / (c2 - u ^ 2) * H' x,
    -(ρ / (γ - 1)) * (1 + (3 - γ) / 2 * (u ^ 2 / (c2 - u ^ 2))) * H' x]

theorem eulerReducedField_def (γ q : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerReducedField γ q H' x Uhat =
      let c2 := γ * (γ - 1) * (Uhat 1 - q ^ 2 / (2 * Uhat 0)) / Uhat 0
      WithLp.toLp 2 ![-Uhat 0 / (c2 - (q / Uhat 0) ^ 2) * H' x,
        -(Uhat 0 / (γ - 1)) *
          (1 + (3 - γ) / 2 * ((q / Uhat 0) ^ 2 / (c2 - (q / Uhat 0) ^ 2))) * H' x] := rfl

@[simp, grind =]
theorem eulerReducedField_apply_zero (γ q : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerReducedField γ q H' x Uhat 0 = -Uhat 0 /
      (γ * (γ - 1) * (Uhat 1 - q ^ 2 / (2 * Uhat 0)) / Uhat 0 - (q / Uhat 0) ^ 2) * H' x := rfl

@[simp, grind =]
theorem eulerReducedField_apply_one (γ q : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerReducedField γ q H' x Uhat 1 = -(Uhat 0 / (γ - 1)) * (1 + (3 - γ) / 2 * ((q / Uhat 0) ^ 2 /
      (γ * (γ - 1) * (Uhat 1 - q ^ 2 / (2 * Uhat 0)) / Uhat 0 - (q / Uhat 0) ^ 2))) * H' x := rfl

/-- Exact `2 × 2` Jacobian $\nabla_{\hat{U}} G(x, \hat{U})$ of `eulerReducedField`
(incorporating the corrected $(\gamma - 1)$ in `(0, 1)`, no extraneous $(\gamma - 1)^{-1}$ in
`(1, 0)`, and $1/2$ in `(1, 1)` relative to the printed formula). -/
noncomputable def eulerReducedJacobian (γ q : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (Uhat : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ρ := Uhat 0; let E := Uhat 1; let u := q / ρ
  let d := γ * (γ - 1) * (E - q ^ 2 / (2 * ρ)) / ρ - u ^ 2
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -((d + (γ - 1) * (γ * E / ρ) - (γ * (γ - 1) + 2) * u ^ 2) / d ^ 2) * H' x
      else γ * (γ - 1) / d ^ 2 * H' x
    else
      if j = 0 then -((1 / (γ - 1)) * (1 + (γ - 3) * u ^ 2 / (2 * d) +
        u ^ 2 * (γ - 3) / d ^ 2 *
          ((γ * (γ - 1) + 2) * u ^ 2 / 2 - γ * (γ - 1) * E / (2 * ρ)))) * H' x
      else -(γ * (γ - 3) * u ^ 2 / (2 * d ^ 2)) * H' x

theorem eulerReducedJacobian_def (γ q : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerReducedJacobian γ q H' x Uhat =
      let u := q / Uhat 0
      let d := γ * (γ - 1) * (Uhat 1 - q ^ 2 / (2 * Uhat 0)) / Uhat 0 - u ^ 2
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then -((d + (γ - 1) * (γ * Uhat 1 / Uhat 0) -
            (γ * (γ - 1) + 2) * u ^ 2) / d ^ 2) * H' x
          else γ * (γ - 1) / d ^ 2 * H' x
        else
          if j = 0 then -((1 / (γ - 1)) * (1 + (γ - 3) * u ^ 2 / (2 * d) +
            u ^ 2 * (γ - 3) / d ^ 2 * ((γ * (γ - 1) + 2) * u ^ 2 / 2 -
              γ * (γ - 1) * Uhat 1 / (2 * Uhat 0)))) * H' x
          else -(γ * (γ - 3) * u ^ 2 / (2 * d ^ 2)) * H' x := rfl

private lemma eulerReducedJacobian_mulVec_coord (γ q : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (Uhat v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Matrix.toEuclideanLin (eulerReducedJacobian γ q H' x Uhat) v i =
      eulerReducedJacobian γ q H' x Uhat i 0 * v 0 +
      eulerReducedJacobian γ q H' x Uhat i 1 * v 1 := by
  change (eulerReducedJacobian γ q H' x Uhat *ᵥ v.ofLp) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact Fréchet differentiability of `eulerReducedField γ q H' x` with derivative
`eulerReducedJacobian γ q H' x Uhat` whenever `γ ≠ 1`, `Uhat 0 > 0`, and `u^2 ≠ c^2`. -/
theorem hasFDerivAt_eulerReducedField {γ q : ℝ} (hγ : γ ≠ 1) (H' : ℝ → ℝ) (x : ℝ)
    {Uhat : EuclideanSpace ℝ (Fin 2)} (hρ : 0 < Uhat 0)
    (hhyp : (q / Uhat 0) ^ 2 ≠ γ * (γ - 1) * (Uhat 1 - q ^ 2 / (2 * Uhat 0)) / Uhat 0) :
    HasFDerivAt (eulerReducedField γ q H' x)
      (Matrix.toEuclideanLin (eulerReducedJacobian γ q H' x Uhat)).toContinuousLinearMap Uhat := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let ρ := Uhat 0; let E := Uhat 1; let u := q / ρ
  let c2 := γ * (γ - 1) * (E - q ^ 2 / (2 * ρ)) / ρ
  let d := c2 - u ^ 2
  have hp0 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 0) p₀ Uhat := p₀.hasFDerivAt
  have hp1 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) p₁ Uhat := p₁.hasFDerivAt
  have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero two_ne_zero hρ.ne'
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hhyp.symm
  have hu : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ q / V 0)
      ((-q / ρ ^ 2) • p₀) Uhat := by
    refine (hasFDerivAt_fun_div (hasFDerivAt_const q Uhat) hp0 hρ.ne').congr_fderiv ?_
    ext v; simp [p₀, ρ]; ring
  have hu2 : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 2) ↦ (q / V 0) ^ 2)
      ((-2 * u ^ 2 / ρ) • p₀) Uhat := by
    have hfun : (fun V : EuclideanSpace ℝ (Fin 2) ↦ (q / V 0) ^ 2) =
        fun V ↦ (q / V 0) * (q / V 0) := funext fun V ↦ pow_two _
    rw [hfun]; refine (hu.fun_mul hu).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, p₀, EuclideanSpace.coe_proj]
    dsimp only [u, ρ]; field_simp [hρ.ne']; ring
  have hc2 : HasFDerivAt
      (fun V : EuclideanSpace ℝ (Fin 2) ↦ γ * (γ - 1) * (V 1 - q ^ 2 / (2 * V 0)) / V 0)
      (((γ * (γ - 1) * (u ^ 2 - E / ρ)) / ρ) • p₀ + (γ * (γ - 1) / ρ) • p₁) Uhat := by
    have hraw := hasFDerivAt_fun_div ((hasFDerivAt_const (γ * (γ - 1)) Uhat).fun_mul
      (hp1.fun_sub (hasFDerivAt_fun_div (hasFDerivAt_const (q ^ 2) Uhat)
        ((hasFDerivAt_const (2 : ℝ) Uhat).fun_mul hp0) h2ρ))) hp0 hρ.ne'
    refine hraw.congr_fderiv ?_
    ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, zero_apply,
      p₀, p₁, EuclideanSpace.coe_proj]
    dsimp only [u, ρ, E]; field_simp [hρ.ne']; ring
  have hd : HasFDerivAt
      (fun V : EuclideanSpace ℝ (Fin 2) ↦
        γ * (γ - 1) * (V 1 - q ^ 2 / (2 * V 0)) / V 0 - (q / V 0) ^ 2)
      ((((γ * (γ - 1) + 2) * u ^ 2 - γ * (γ - 1) * E / ρ) / ρ) • p₀ +
        (γ * (γ - 1) / ρ) • p₁) Uhat := by
    refine (hc2.fun_sub hu2).congr_fderiv ?_
    ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  rw [hasFDerivAt_piLp_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · have h0 := (hasFDerivAt_fun_div hp0.fun_neg hd hd_ne).mul_const (H' x)
    refine h0.congr_fderiv ?_
    ext v; rw [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]; dsimp only
    rw [LinearMap.coe_toContinuousLinearMap', eulerReducedJacobian_mulVec_coord]
    simp only [eulerReducedJacobian, Matrix.of_apply, ↓reduceIte, one_ne_zero,
      add_apply, neg_apply, smul_apply, smul_eq_mul, p₀, p₁, EuclideanSpace.coe_proj]
    change H' x * (-ρ * (-(d ^ 2)⁻¹ *
      (((γ * (γ - 1) + 2) * u ^ 2 - γ * (γ - 1) * E / ρ) / ρ * v 0 +
        γ * (γ - 1) / ρ * v 1)) + d⁻¹ * -(v 0)) = _
    dsimp only [d, c2, u, ρ, E]; field_simp [hρ.ne', hd_ne]; ring
  · have hinvγ := (hp0.mul_const (γ - 1)⁻¹).fun_neg
    have h1 := (hinvγ.fun_mul ((hasFDerivAt_const (1 : ℝ) Uhat).fun_add
      ((hasFDerivAt_const ((3 - γ) / 2) Uhat).fun_mul
        (hasFDerivAt_fun_div hu2 hd hd_ne)))).mul_const (H' x)
    have hfun1 : (fun V : EuclideanSpace ℝ (Fin 2) ↦ eulerReducedField γ q H' x V 1) =
        fun V ↦ -(V 0 * (γ - 1)⁻¹) * (1 + (3 - γ) / 2 * ((q / V 0) ^ 2 /
          (γ * (γ - 1) * (V 1 - q ^ 2 / (2 * V 0)) / V 0 - (q / V 0) ^ 2))) * H' x := by
      ext V; simp [div_eq_mul_inv]
    rw [hfun1]; refine h1.congr_fderiv ?_
    ext v; rw [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]; dsimp only
    rw [LinearMap.coe_toContinuousLinearMap', eulerReducedJacobian_mulVec_coord]
    simp only [eulerReducedJacobian, Matrix.of_apply, one_ne_zero, ↓reduceIte,
      add_apply, neg_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero, add_zero, zero_add,
      p₀, p₁, EuclideanSpace.coe_proj]
    dsimp only [d, c2, u, ρ, E] at hd_ne ⊢
    generalize (γ * (γ - 1) * (Uhat 1 - q ^ 2 / (2 * Uhat 0)) / Uhat 0 - (q / Uhat 0) ^ 2) = D
      at hd_ne ⊢
    field_simp [hρ.ne', hγ1, hd_ne]; ring

end StationaryAndReduced

/-! ### 3. Adjoint and Newton 3 × 3 → 2 × 2 Reduction (`lines 2786–2787`) -/

section AdjointAndNewtonReduction

/-- Linear projection `(ρ, q, E) ↦ (ρ, E)` dropping the conserved momentum component. -/
noncomputable def eulerDropMom :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

theorem eulerDropMom_def :
    eulerDropMom =
      (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
  rfl
@[simp, grind =]
theorem eulerDropMom_apply_zero (U : EuclideanSpace ℝ (Fin 3)) :
    eulerDropMom U 0 = U 0 := by simp [eulerDropMom_def]
@[simp, grind =]
theorem eulerDropMom_apply_one (U : EuclideanSpace ℝ (Fin 3)) :
    eulerDropMom U 1 = U 2 := by simp [eulerDropMom_def]

/-- Linear embedding `(ρ, E) ↦ (ρ, 0, E)` used as the tangent/adjoint dual to `eulerDropMom`. -/
noncomputable def eulerInsertMomLin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

theorem eulerInsertMomLin_def :
    eulerInsertMomLin =
      (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :=
  rfl
@[simp, grind =]
theorem eulerInsertMomLin_apply_zero (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerInsertMomLin Uhat 0 = Uhat 0 := by simp [eulerInsertMomLin_def]
@[simp, grind =]
theorem eulerInsertMomLin_apply_one (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerInsertMomLin Uhat 1 = 0 := by simp [eulerInsertMomLin_def]
@[simp, grind =]
theorem eulerInsertMomLin_apply_two (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerInsertMomLin Uhat 2 = Uhat 1 := by simp [eulerInsertMomLin_def]

/-- Affine embedding `(ρ, E) ↦ (ρ, q, E)` inserting a prescribed momentum `q`. -/
noncomputable def eulerInsertMom (q : ℝ) (Uhat : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Uhat 0, q, Uhat 1]

theorem eulerInsertMom_def (q : ℝ) (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerInsertMom q Uhat = WithLp.toLp 2 ![Uhat 0, q, Uhat 1] := rfl
@[simp, grind =]
theorem eulerInsertMom_apply_zero (q : ℝ) (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerInsertMom q Uhat 0 = Uhat 0 := rfl
@[simp, grind =]
theorem eulerInsertMom_apply_one (q : ℝ) (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerInsertMom q Uhat 1 = q := rfl
@[simp, grind =]
theorem eulerInsertMom_apply_two (q : ℝ) (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerInsertMom q Uhat 2 = Uhat 1 := rfl
@[simp, grind =]
theorem eulerDropMom_eulerInsertMom (q : ℝ) (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerDropMom (eulerInsertMom q Uhat) = Uhat := by ext i; fin_cases i <;> simp

/-- Reconstructing a 3-state from its `(ρ, E)` projection and known momentum `U 1 = q`. -/
theorem eulerInsertMom_eulerDropMom {U : EuclideanSpace ℝ (Fin 3)} {q : ℝ} (hq : U 1 = q) :
    eulerInsertMom q (eulerDropMom U) = U := by ext i; fin_cases i <;> simp [hq]

@[simp]
theorem eulerDropMom_comp_eulerInsertMomLin :
    eulerDropMom.comp eulerInsertMomLin = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext Uhat i; fin_cases i <;> simp

private lemma eulerDropMom_eulerInsertMomLin (V₂ : EuclideanSpace ℝ (Fin 2)) :
    eulerDropMom (eulerInsertMomLin V₂) = V₂ := by ext i; fin_cases i <;> simp

private lemma eulerDropMom_adjoint_eq : eulerDropMom.adjoint = eulerInsertMomLin := by
  ext w i
  have h1 : (eulerDropMom.adjoint w) i =
      ⟪EuclideanSpace.single i (1 : ℝ), eulerDropMom.adjoint w⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  have h2 : ⟪EuclideanSpace.single i (1 : ℝ), eulerDropMom.adjoint w⟫_ℝ =
      ⟪eulerDropMom (EuclideanSpace.single i (1 : ℝ)), w⟫_ℝ := by
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [h1, h2]
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma eulerInsertMomLin_adjoint_eq : eulerInsertMomLin.adjoint = eulerDropMom := by
  rw [← eulerDropMom_adjoint_eq, ContinuousLinearMap.adjoint_adjoint]

private lemma norm_eulerDropMom_le (U : EuclideanSpace ℝ (Fin 3)) :
    ‖eulerDropMom U‖ ≤ ‖U‖ := by
  have hsq : ‖eulerDropMom U‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [eulerDropMom_apply_zero, eulerDropMom_apply_one, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (U 1)]
  simpa only [abs_of_nonneg (norm_nonneg _)] using (abs_le_of_sq_le_sq' hsq (norm_nonneg U)).2

private lemma norm_eulerInsertMom_sub (q : ℝ) (Uhat Vhat : EuclideanSpace ℝ (Fin 2)) :
    ‖eulerInsertMom q Uhat - eulerInsertMom q Vhat‖ = ‖Uhat - Vhat‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, eulerInsertMom_apply_zero, eulerInsertMom_apply_one,
    eulerInsertMom_apply_two, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]

private lemma eulerInsertMom_eq_fun (q : ℝ) :
    eulerInsertMom q =
      fun V ↦ eulerInsertMomLin V + q • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  ext V i; fin_cases i <;> simp

private lemma hasFDerivAt_eulerInsertMom (q : ℝ) (Uhat : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (eulerInsertMom q) eulerInsertMomLin Uhat := by
  rw [eulerInsertMom_eq_fun]; exact eulerInsertMomLin.hasFDerivAt.add_const _

private lemma contDiff_eulerInsertMom (q : ℝ) : ContDiff ℝ 1 (eulerInsertMom q) := by
  rw [eulerInsertMom_eq_fun]; exact eulerInsertMomLin.contDiff.add contDiff_const

/-- Reduced 2-component ODE field `Ghat qbar τ Uhat = eulerDropMom (G τ (eulerInsertMom qbar Uhat))`
associated to any 3-component vector field `G` (`lines 2786–2787`). -/
noncomputable def eulerProjField
    (G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (qbar : ℝ) (τ : ℝ) (Uhat : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  eulerDropMom (G τ (eulerInsertMom qbar Uhat))

theorem eulerProjField_def
    (G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (qbar : ℝ) (τ : ℝ) (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerProjField G qbar τ Uhat = eulerDropMom (G τ (eulerInsertMom qbar Uhat)) := rfl
@[simp, grind =]
theorem eulerProjField_apply
    (G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (qbar : ℝ) (τ : ℝ) (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerProjField G qbar τ Uhat = eulerDropMom (G τ (eulerInsertMom qbar Uhat)) := rfl

/-- Specializing `eulerProjField` to `eulerODEField γ H'` recovers `eulerReducedField γ q H'`. -/
theorem eulerProjField_eulerODEField (γ q : ℝ) (H' : ℝ → ℝ) (x : ℝ)
    (Uhat : EuclideanSpace ℝ (Fin 2)) :
    eulerProjField (eulerODEField γ H') q x Uhat = eulerReducedField γ q H' x Uhat := by
  refine PiLp.ext fun i ↦ ?_; revert i; rw [Fin.forall_fin_two]
  constructor <;> simp [eulerProjField_apply, eulerODEField_apply_zero, eulerODEField_apply_two,
    eulerReducedField_apply_zero, eulerReducedField_apply_one, eulerVelocity_apply,
    eulerPressure_apply, eulerInternalEnergyDensity_apply, mul_assoc]

private lemma continuousOn_eulerProjField
    {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {dx : ℝ}
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ)) (qbar : ℝ) :
    ContinuousOn (uncurry (eulerProjField G qbar)) (Icc 0 dx ×ˢ univ) := by
  have hcomp : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (p.1, eulerInsertMom qbar p.2)) :=
    continuous_fst.prodMk ((contDiff_eulerInsertMom qbar).continuous.comp continuous_snd)
  exact eulerDropMom.continuous.comp_continuousOn
    (hG_cont.comp hcomp.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩)

private lemma lipschitz_eulerProjField
    {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {dx K : ℝ}
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖) (qbar : ℝ) :
    ∀ τ ∈ Icc 0 dx, ∀ Uhat Vhat,
      ‖eulerProjField G qbar τ Uhat - eulerProjField G qbar τ Vhat‖ ≤ K * ‖Uhat - Vhat‖ := by
  intro τ hτ Uhat Vhat
  rw [eulerProjField_apply, eulerProjField_apply, ← map_sub]
  refine (norm_eulerDropMom_le _).trans ?_
  refine (hG_lip τ hτ (eulerInsertMom qbar Uhat) (eulerInsertMom qbar Vhat)).trans ?_
  rw [norm_eulerInsertMom_sub]

private lemma fderiv_eulerProjField
    {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {dx : ℝ}
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ)) (qbar : ℝ)
    {τ : ℝ} (hτ : τ ∈ Icc 0 dx) (Uhat : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (eulerProjField G qbar τ) Uhat =
      eulerDropMom.comp ((fderiv ℝ (G τ) (eulerInsertMom qbar Uhat)).comp eulerInsertMomLin) := by
  have hG_diff : DifferentiableAt ℝ (G τ) (eulerInsertMom qbar Uhat) :=
    (hG_smooth τ hτ).differentiable (by simp) _
  exact (eulerDropMom.hasFDerivAt.comp Uhat
    (hG_diff.hasFDerivAt.comp Uhat (hasFDerivAt_eulerInsertMom qbar Uhat))).fderiv

private lemma continuousOn_fderiv_eulerProjField
    {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {dx : ℝ}
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ)) (qbar : ℝ) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (eulerProjField G qbar p.1) p.2)
      (Icc 0 dx ×ˢ univ) := by
  let wrap : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) eulerDropMom).comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).flip eulerInsertMomLin)
  have hpair : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (p.1, eulerInsertMom qbar p.2)) :=
    continuous_fst.prodMk ((contDiff_eulerInsertMom qbar).continuous.comp continuous_snd)
  have hbase : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ wrap (fderiv ℝ (G p.1) (eulerInsertMom qbar p.2)))
      (Icc 0 dx ×ˢ univ) :=
    wrap.continuous.comp_continuousOn
      (hG_fderiv.comp hpair.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩)
  refine hbase.congr fun p hp ↦ ?_
  rw [fderiv_eulerProjField hG_smooth qbar hp.1 p.2]; rfl

section FlowAndAdjointReduction

variable {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {dx K : ℝ}

/-- Along any flow of a 3D field `G` satisfying `G τ U 1 = 0`, the momentum coordinate
`controlFlow G dx U₀ x 1` remains identically equal to `U₀ 1` on `[0, dx]`. -/
theorem controlFlow_coord_one_of_eq_zero
    (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖)
    (hG1 : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 3)) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    controlFlow G dx U₀ x 1 = U₀ 1 := by
  have hflow_cont := continuousOn_controlFlow hdx hG_cont hG_lip U₀
  have hGflow_cont : ContinuousOn (fun s ↦ G s (controlFlow G dx U₀ s)) (Icc 0 dx) :=
    hG_cont.comp (continuousOn_id.prodMk hflow_cont) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hInt : IntervalIntegrable (fun s ↦ G s (controlFlow G dx U₀ s))
      MeasureTheory.volume 0 x :=
    (hGflow_cont.mono (uIcc_subset_Icc ⟨le_rfl, hdx⟩ hx)).intervalIntegrable
  have hpic := congrArg (fun V : EuclideanSpace ℝ (Fin 3) ↦ V 1)
    (controlFlow_eq_integral hdx hG_cont hG_lip U₀ hx)
  rw [PiLp.add_apply] at hpic
  have hproj : (∫ s in (0 : ℝ)..x, G s (controlFlow G dx U₀ s)) 1 =
      ∫ s in (0 : ℝ)..x, G s (controlFlow G dx U₀ s) 1 := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).intervalIntegral_comp_comm hInt).symm
  have hzero : ∫ s in (0 : ℝ)..x, G s (controlFlow G dx U₀ s) 1 = 0 := by simp [hG1]
  rw [hpic, hproj, hzero, add_zero]

/-- On `[0, dx]`, the `(ρ, E)` projection of `controlFlow G dx U₀` solves the 2-component Cauchy
problem for `eulerProjField G (U₀ 1)` starting at `eulerDropMom U₀`. -/
theorem eulerDropMom_controlFlow
    (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖)
    (hG1 : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 3)) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    eulerDropMom (controlFlow G dx U₀ x) =
      controlFlow (eulerProjField G (U₀ 1)) dx (eulerDropMom U₀) x := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ eulerDropMom (controlFlow G dx U₀ τ)
  have hγ_cont : ContinuousOn γ (Icc 0 dx) :=
    eulerDropMom.continuous.comp_continuousOn (continuousOn_controlFlow hdx hG_cont hG_lip U₀)
  have hγ_init : γ 0 = eulerDropMom U₀ := by simp [γ, controlFlow_zero G hdx U₀]
  have hγ_deriv : ∀ τ ∈ Ioo 0 dx, HasDerivAt γ (eulerProjField G (U₀ 1) τ (γ τ)) τ := by
    intro τ hτ
    have hd := eulerDropMom.hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_controlFlow hdx hG_cont hG_lip U₀ hτ)
    refine hd.congr_deriv ?_
    have hq := controlFlow_coord_one_of_eq_zero hdx hG_cont hG_lip hG1 U₀ (Ioo_subset_Icc_self hτ)
    rw [eulerProjField_apply]; dsimp only [γ]; rw [eulerInsertMom_eulerDropMom hq]
  exact eqOn_controlFlow_of_hasDerivAt hdx (continuousOn_eulerProjField hG_cont (U₀ 1))
    (lipschitz_eulerProjField hG_lip (U₀ 1)) hγ_cont hγ_init hγ_deriv hx

/-- When `0 < dx` and `G τ U 1 = 0`, the control functional preserves momentum:
`controlFunctional G dx U₀ 1 = U₀ 1`. -/
theorem controlFunctional_coord_one_of_eq_zero
    (hdx : 0 < dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖)
    (hG1 : ∀ τ U, G τ U 1 = 0) (U₀ : EuclideanSpace ℝ (Fin 3)) :
    controlFunctional G dx U₀ 1 = U₀ 1 := by
  have hflow_int : IntervalIntegrable (controlFlow G dx U₀) MeasureTheory.volume 0 dx :=
    (continuousOn_controlFlow hdx.le hG_cont hG_lip U₀).intervalIntegrable_of_Icc hdx.le
  rw [controlFunctional_apply, PiLp.smul_apply, smul_eq_mul]
  have hproj : (∫ x in (0 : ℝ)..dx, controlFlow G dx U₀ x) 1 =
      ∫ x in (0 : ℝ)..dx, controlFlow G dx U₀ x 1 := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).intervalIntegral_comp_comm hflow_int).symm
  have hcongr : ∫ x in (0 : ℝ)..dx, controlFlow G dx U₀ x 1 = ∫ _ in (0 : ℝ)..dx, U₀ 1 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hdx.le] at hx
    exact controlFlow_coord_one_of_eq_zero hdx.le hG_cont hG_lip hG1 U₀ hx
  rw [hproj, hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hdx.ne', one_mul]

/-- The `(ρ, E)` projection of `controlFunctional G dx U₀` equals the reduced 2D control
functional `controlFunctional (eulerProjField G (U₀ 1)) dx (eulerDropMom U₀)` for `0 ≤ dx`. -/
theorem eulerDropMom_controlFunctional
    (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖)
    (hG1 : ∀ τ U, G τ U 1 = 0) (U₀ : EuclideanSpace ℝ (Fin 3)) :
    eulerDropMom (controlFunctional G dx U₀) =
      controlFunctional (eulerProjField G (U₀ 1)) dx (eulerDropMom U₀) := by
  have hflow_int : IntervalIntegrable (controlFlow G dx U₀) MeasureTheory.volume 0 dx :=
    (continuousOn_controlFlow hdx hG_cont hG_lip U₀).intervalIntegrable_of_Icc hdx
  rw [controlFunctional_apply, controlFunctional_apply, map_smul,
    ← eulerDropMom.intervalIntegral_comp_comm hflow_int]
  refine congrArg (dx⁻¹ • ·) (intervalIntegral.integral_congr fun x hx ↦ ?_)
  rw [uIcc_of_le hdx] at hx; exact eulerDropMom_controlFlow hdx hG_cont hG_lip hG1 U₀ hx

end FlowAndAdjointReduction

private lemma fderiv_coord_one_eq_zero
    {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hG1 : ∀ τ U, G τ U 1 = 0) (τ : ℝ) (U V : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (G τ) U V 1 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (G τ) U
  · have hcomp : HasFDerivAt (fun W ↦ G τ W 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (fderiv ℝ (G τ) U)) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp U hdiff.hasFDerivAt
    have hfun : (fun W : EuclideanSpace ℝ (Fin 3) ↦ G τ W 1) = fun _ ↦ 0 := funext (hG1 τ)
    rw [hfun] at hcomp
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L V)
      (hcomp.unique (hasFDerivAt_const (0 : ℝ) U))
  · rw [fderiv_zero_of_not_differentiableAt hdiff]; simp

private lemma adjoint_single_one_eq_zero
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hL1 : ∀ V, L V 1 = 0) :
    L.adjoint (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 0 := by
  ext i
  have h1 : (L.adjoint (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) i =
      ⟪EuclideanSpace.single i (1 : ℝ),
        L.adjoint (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, real_inner_comm, ContinuousLinearMap.adjoint_inner_left,
    EuclideanSpace.inner_single_left]; simp [hL1]

private lemma eulerDropMom_adjoint_comp
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL1 : ∀ V, L V 1 = 0) (v : EuclideanSpace ℝ (Fin 3)) :
    eulerDropMom (L.adjoint v) =
      (eulerDropMom.comp (L.comp eulerInsertMomLin)).adjoint (eulerDropMom v) := by
  have hdiff : v - eulerInsertMomLin (eulerDropMom v) =
      v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by ext i; fin_cases i <;> simp
  have hadj_eq : L.adjoint (eulerInsertMomLin (eulerDropMom v)) = L.adjoint v := by
    have h0 : L.adjoint (v - eulerInsertMomLin (eulerDropMom v)) = 0 := by
      rw [hdiff, map_smul, adjoint_single_one_eq_zero hL1, smul_zero]
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    eulerInsertMomLin_adjoint_eq, eulerDropMom_adjoint_eq,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hadj_eq]

/-- Closed-form momentum adjoint variable (`\lambda_2(x) = (0, \Delta x - x, 0)`): whenever
`G τ U 1 = 0`, `adjointVar G dx U₀ hdx 1 x = WithLp.toLp 2 ![0, dx - x, 0]` for all `x : ℝ`. -/
theorem adjointVar_coord_one_of_eq_zero
    {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {dx : ℝ} (hdx : 0 ≤ dx) (U₀ : EuclideanSpace ℝ (Fin 3))
    (hM : Continuous (adjointLinearOp G dx U₀ hdx)) (hG1 : ∀ τ U, G τ U 1 = 0) (x : ℝ) :
    adjointVar G dx U₀ hdx 1 x = WithLp.toLp 2 ![0, dx - x, 0] := by
  let lam : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun τ ↦ (dx - τ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hlam_eq : lam x = WithLp.toLp 2 ![0, dx - x, 0] := by ext i; fin_cases i <;> simp [lam]
  rw [← hlam_eq]
  refine (eq_adjointVar_of_hasDerivAt hdx hM 1 (lam := lam) (by simp [lam]) ?_ x).symm
  intro τ
  have hd_scal : HasDerivAt (fun s : ℝ ↦ dx - s) (-1) τ := by
    simpa only [zero_sub] using (hasDerivAt_const τ dx).fun_sub (hasDerivAt_id' τ)
  refine (hd_scal.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).congr_deriv ?_
  have hM_lam : adjointLinearOp G dx U₀ hdx τ (lam τ) = 0 := by
    rw [adjointLinearOp_apply, TauCeti.extendIcc_apply]
    simp only [FunLike.coe_neg, Pi.neg_apply, lam, map_smul]
    rw [adjoint_single_one_eq_zero (fderiv_coord_one_eq_zero hG1 _ _), neg_zero, smul_zero]
  rw [hM_lam, zero_sub, neg_one_smul]

section AdjointNewtonReduction

variable {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {dx K : ℝ}

private lemma eulerDropMom_adjointVar_aux
    (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖)
    (hG1 : ∀ τ U, G τ U 1 = 0) (U₀ : EuclideanSpace ℝ (Fin 3)) (j3 : Fin 3) (j2 : Fin 2)
    (hej : eulerDropMom (EuclideanSpace.single j3 (1 : ℝ)) = EuclideanSpace.single j2 (1 : ℝ))
    {x : ℝ} (hx : x ∈ Icc 0 dx) :
    eulerDropMom (adjointVar G dx U₀ hdx j3 x) =
      adjointVar (eulerProjField G (U₀ 1)) dx (eulerDropMom U₀) hdx j2 x := by
  have hflow_cont := continuousOn_controlFlow hdx hG_cont hG_lip U₀
  have hM3 := continuous_adjointLinearOp hdx hG_fderiv hflow_cont
  have hflow2_cont := continuousOn_controlFlow hdx (continuousOn_eulerProjField hG_cont (U₀ 1))
    (lipschitz_eulerProjField hG_lip (U₀ 1)) (eulerDropMom U₀)
  have hM2 := continuous_adjointLinearOp hdx
    (continuousOn_fderiv_eulerProjField hG_smooth hG_fderiv (U₀ 1)) hflow2_cont
  let μ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ eulerDropMom (adjointVar G dx U₀ hdx j3 τ)
  refine eqOn_adjointVar_of_hasDerivWithinAt hdx hM2 j2 (lam := μ)
    (eulerDropMom.continuous.comp_continuousOn (continuous_adjointVar hdx hM3 j3).continuousOn)
    (by simp [μ, adjointVar_right_end]) (fun τ hτ ↦ ?_) hx
  have hτIcc := Ioo_subset_Icc_self hτ
  have hd := eulerDropMom.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_adjointVar hdx hM3 j3 hτIcc)
  refine hd.congr_deriv ?_
  have hflow_eq : controlFlow G dx U₀ τ = eulerInsertMom (U₀ 1)
      (controlFlow (eulerProjField G (U₀ 1)) dx (eulerDropMom U₀) τ) := by
    rw [← eulerDropMom_controlFlow hdx hG_cont hG_lip hG1 U₀ hτIcc]
    exact (eulerInsertMom_eulerDropMom
      (controlFlow_coord_one_of_eq_zero hdx hG_cont hG_lip hG1 U₀ hτIcc)).symm
  have hL_eq : fderiv ℝ (eulerProjField G (U₀ 1) τ)
        (controlFlow (eulerProjField G (U₀ 1)) dx (eulerDropMom U₀) τ) =
      eulerDropMom.comp ((fderiv ℝ (G τ) (controlFlow G dx U₀ τ)).comp eulerInsertMomLin) := by
    rw [fderiv_eulerProjField hG_smooth (U₀ 1) hτIcc, ← hflow_eq]
  rw [map_sub, map_neg, hej,
    eulerDropMom_adjoint_comp (fderiv_coord_one_eq_zero hG1 τ (controlFlow G dx U₀ τ)), ← hL_eq]

/-- For `x ∈ [0, dx]`, the `(ρ, E)` projection of `adjointVar G dx U₀ hdx 0 x` solves the first
reduced `2 × 2` adjoint problem. -/
theorem eulerDropMom_adjointVar_zero
    (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖) (hG1 : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 3)) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    eulerDropMom (adjointVar G dx U₀ hdx 0 x) =
      adjointVar (eulerProjField G (U₀ 1)) dx (eulerDropMom U₀) hdx 0 x :=
  eulerDropMom_adjointVar_aux hdx hG_cont hG_smooth hG_fderiv hG_lip hG1 U₀ 0 0
    (by ext i; fin_cases i <;> simp) hx

/-- For `x ∈ [0, dx]`, the `(ρ, E)` projection of `adjointVar G dx U₀ hdx 2 x` solves the second
reduced `2 × 2` adjoint problem. -/
theorem eulerDropMom_adjointVar_two
    (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖) (hG1 : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 3)) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    eulerDropMom (adjointVar G dx U₀ hdx 2 x) =
      adjointVar (eulerProjField G (U₀ 1)) dx (eulerDropMom U₀) hdx 1 x :=
  eulerDropMom_adjointVar_aux hdx hG_cont hG_smooth hG_fderiv hG_lip hG1 U₀ 2 1
    (by ext i; fin_cases i <;> simp) hx

/-- Determinant factorization for the `3 × 3` fundamental adjoint matrix at `x = 0`:
`\det \Lambda_3(0) = \Delta x \cdot \det \Lambda_2(0)`. -/
theorem det_adjointMatrix_eulerReduction
    (hdx : 0 ≤ dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖) (hG1 : ∀ τ U, G τ U 1 = 0)
    (U₀ : EuclideanSpace ℝ (Fin 3)) :
    (adjointMatrix G dx U₀ hdx 0).det =
      dx * (adjointMatrix (eulerProjField G (U₀ 1)) dx (eulerDropMom U₀) hdx 0).det := by
  have hflow_cont := continuousOn_controlFlow hdx hG_cont hG_lip U₀
  have hM3 := continuous_adjointLinearOp hdx hG_fderiv hflow_cont
  have hx0 : (0 : ℝ) ∈ Icc 0 dx := ⟨le_rfl, hdx⟩
  have hcol1 := adjointVar_coord_one_of_eq_zero hdx U₀ hM3 hG1 0
  have hcol0 := eulerDropMom_adjointVar_zero hdx hG_cont hG_smooth hG_fderiv hG_lip hG1 U₀ hx0
  have hcol2 := eulerDropMom_adjointVar_two hdx hG_cont hG_smooth hG_fderiv hG_lip hG1 U₀ hx0
  have hc00 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 0) hcol0
  have hc01 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) hcol0
  have hc20 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 0) hcol2
  have hc21 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) hcol2
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [adjointMatrix_apply, eulerDropMom_apply_zero, eulerDropMom_apply_one]
    at hc00 hc01 hc20 hc21 ⊢
  simp [hcol1, hc00, hc01, hc20, hc21]; ring

private lemma isInvertible_toEuclideanLin_of_det_ne_zero' {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hdet : M.det ≠ 0) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap.IsInvertible := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (f := (Matrix.toEuclideanLin M).toContinuousLinearMap)
    (g := (Matrix.toEuclideanLin M⁻¹).toContinuousLinearMap) ?_ ?_ <;>
  · ext v i; change (Matrix.toEuclideanLin _ (Matrix.toEuclideanLin _ v)) i = v i
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul]
    (first | rw [Matrix.mul_nonsing_inv M hunit] | rw [Matrix.nonsing_inv_mul M hunit]); simp

/-- One-step reduction of Newton's method from `3 × 3` to `2 × 2`: when `0 < dx`, `U₀ 1 = W 1`,
and the reduced `2 × 2` adjoint matrix is nonsingular, `newtonControlStep G dx hdx.le W U₀`
preserves coordinate `1` equal to `W 1` and its `(ρ, E)` projection equals
`newtonControlStep (eulerProjField G (W 1)) dx hdx.le (eulerDropMom W) (eulerDropMom U₀)`. -/
theorem newtonControlStep_eulerReduction
    (hdx : 0 < dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖)
    (hG1 : ∀ τ U, G τ U 1 = 0)
    (W U₀ : EuclideanSpace ℝ (Fin 3)) (hU1 : U₀ 1 = W 1)
    (hdet2 :
      (adjointMatrix (eulerProjField G (W 1)) dx (eulerDropMom U₀) hdx.le 0).det ≠ 0) :
    newtonControlStep G dx hdx.le W U₀ 1 = W 1 ∧
      eulerDropMom (newtonControlStep G dx hdx.le W U₀) =
        newtonControlStep (eulerProjField G (W 1)) dx hdx.le
          (eulerDropMom W) (eulerDropMom U₀) := by
  have hx0 : (0 : ℝ) ∈ Icc 0 dx := ⟨le_rfl, hdx.le⟩
  have hflow_cont := continuousOn_controlFlow hdx.le hG_cont hG_lip U₀
  have hM3 := continuous_adjointLinearOp hdx.le hG_fderiv hflow_cont
  have hdet2' :
      (adjointMatrix (eulerProjField G (U₀ 1)) dx (eulerDropMom U₀) hdx.le 0).det ≠ 0 := by
    rwa [hU1]
  have hdet3 : (adjointMatrix G dx U₀ hdx.le 0).det ≠ 0 := by
    rw [det_adjointMatrix_eulerReduction hdx.le hG_cont hG_smooth hG_fderiv hG_lip hG1 U₀]
    exact mul_ne_zero hdx.ne' hdet2'
  have hdet3T : (adjointMatrix G dx U₀ hdx.le 0)ᵀ.det ≠ 0 := by
    simpa [Matrix.det_transpose] using hdet3
  have hinv3 := isInvertible_toEuclideanLin_of_det_ne_zero' hdet3T
  let Λ₃ := adjointMatrix G dx U₀ hdx.le 0
  let Λ₂ := adjointMatrix (eulerProjField G (W 1)) dx (eulerDropMom U₀) hdx.le 0
  let rhs₃ : EuclideanSpace ℝ (Fin 3) := dx • (controlFunctional G dx U₀ - W)
  let rhs₂ : EuclideanSpace ℝ (Fin 2) :=
    dx • (controlFunctional (eulerProjField G (W 1)) dx (eulerDropMom U₀) - eulerDropMom W)
  let V₂ : EuclideanSpace ℝ (Fin 2) :=
    ((Matrix.toEuclideanLin Λ₂ᵀ).toContinuousLinearMap).inverse rhs₂
  have hV₂ : Matrix.toEuclideanLin Λ₂ᵀ V₂ = rhs₂ := by
    have hdet2T : Λ₂ᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet2
    exact (isInvertible_toEuclideanLin_of_det_ne_zero' hdet2T).self_apply_inverse rhs₂
  have hrhs₃_1 : rhs₃ 1 = 0 := by
    have h1 : (controlFunctional G dx U₀ - W) 1 = 0 := by
      rw [PiLp.sub_apply, controlFunctional_coord_one_of_eq_zero hdx hG_cont hG_lip hG1 U₀,
        hU1, sub_self]
    change (dx • (controlFunctional G dx U₀ - W)) 1 = 0
    rw [PiLp.smul_apply, h1, smul_zero]
  have hrhs₃_drop : eulerDropMom rhs₃ = rhs₂ := by
    rw [show rhs₃ = dx • (controlFunctional G dx U₀ - W) from rfl, map_smul, map_sub,
      eulerDropMom_controlFunctional hdx.le hG_cont hG_lip hG1 U₀, hU1]
  have hcol1 := adjointVar_coord_one_of_eq_zero hdx.le U₀ hM3 hG1 0
  have hcol0 := eulerDropMom_adjointVar_zero hdx.le hG_cont hG_smooth hG_fderiv hG_lip hG1 U₀ hx0
  have hcol2 := eulerDropMom_adjointVar_two hdx.le hG_cont hG_smooth hG_fderiv hG_lip hG1 U₀ hx0
  rw [hU1] at hcol0 hcol2
  have hc00 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 0) hcol0
  have hc01 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) hcol0
  have hc20 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 0) hcol2
  have hc21 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) hcol2
  simp only [eulerDropMom_apply_zero, eulerDropMom_apply_one] at hc00 hc01 hc20 hc21
  have hsol : (Matrix.toEuclideanLin Λ₃ᵀ).toContinuousLinearMap (eulerInsertMomLin V₂) = rhs₃ := by
    refine PiLp.ext fun i ↦ ?_; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩
    · have h0_eq : ((Matrix.toEuclideanLin Λ₃ᵀ).toContinuousLinearMap (eulerInsertMomLin V₂)) 0 =
          Matrix.toEuclideanLin Λ₂ᵀ V₂ 0 := by
        change (Λ₃ᵀ *ᵥ (eulerInsertMomLin V₂).ofLp) 0 = (Λ₂ᵀ *ᵥ V₂.ofLp) 0
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
          Fin.sum_univ_two, eulerInsertMomLin_apply_zero, eulerInsertMomLin_apply_one,
          eulerInsertMomLin_apply_two, mul_zero, add_zero]
        simp [Λ₃, Λ₂, adjointMatrix_apply, hc00, hc01]
      have hr0 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 0) hrhs₃_drop
      simp only [eulerDropMom_apply_zero] at hr0; rw [h0_eq, hV₂, hr0]
    · have h1_eq :
          ((Matrix.toEuclideanLin Λ₃ᵀ).toContinuousLinearMap (eulerInsertMomLin V₂)) 1 = 0 := by
        change (Λ₃ᵀ *ᵥ (eulerInsertMomLin V₂).ofLp) 1 = 0
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
          eulerInsertMomLin_apply_zero, eulerInsertMomLin_apply_one,
          eulerInsertMomLin_apply_two, mul_zero, add_zero]
        simp [Λ₃, adjointMatrix_apply, hcol1]
      rw [h1_eq, hrhs₃_1]
    · have h2_eq : ((Matrix.toEuclideanLin Λ₃ᵀ).toContinuousLinearMap (eulerInsertMomLin V₂)) 2 =
          Matrix.toEuclideanLin Λ₂ᵀ V₂ 1 := by
        change (Λ₃ᵀ *ᵥ (eulerInsertMomLin V₂).ofLp) 2 = (Λ₂ᵀ *ᵥ V₂.ofLp) 1
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
          Fin.sum_univ_two, eulerInsertMomLin_apply_zero, eulerInsertMomLin_apply_one,
          eulerInsertMomLin_apply_two, mul_zero, add_zero]
        simp [Λ₃, Λ₂, adjointMatrix_apply, hc20, hc21]
      have hr1 := congrArg (fun V : EuclideanSpace ℝ (Fin 2) ↦ V 1) hrhs₃_drop
      simp only [eulerDropMom_apply_one] at hr1; rw [h2_eq, hV₂, hr1]
  have hinv_sol :
      ((Matrix.toEuclideanLin Λ₃ᵀ).toContinuousLinearMap).inverse rhs₃ = eulerInsertMomLin V₂ := by
    rw [← hsol, hinv3.inverse_apply_self]
  have hstep : newtonControlStep G dx hdx.le W U₀ = U₀ - eulerInsertMomLin V₂ := by
    rw [newtonControlStep_def]; exact congrArg (U₀ - ·) hinv_sol
  refine ⟨?_, ?_⟩
  · rw [hstep, PiLp.sub_apply, eulerInsertMomLin_apply_one, sub_zero, hU1]
  · rw [hstep, map_sub, eulerDropMom_eulerInsertMomLin, newtonControlStep_def]

/-- Full inductive equivalence of Newton's method: starting from `W = (\bar{\rho}, \bar{q},
\bar{E})`, every iterate `newtonControlIterate G dx hdx.le W k` preserves momentum `W 1` and
projects via `eulerDropMom` to `newtonControlIterate (eulerProjField G (W 1)) dx hdx.le
(eulerDropMom W) k`, assuming nonsingularity of the reduced `2 × 2` adjoint matrices at steps
`< k`. -/
theorem newtonControlIterate_eulerReduction
    (hdx : 0 < dx) (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_smooth : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (G τ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ U V, ‖G τ U - G τ V‖ ≤ K * ‖U - V‖)
    (hG1 : ∀ τ U, G τ U 1 = 0) (W : EuclideanSpace ℝ (Fin 3)) (k : ℕ)
    (hdet : ∀ m < k, (adjointMatrix (eulerProjField G (W 1)) dx
      (newtonControlIterate (eulerProjField G (W 1)) dx hdx.le (eulerDropMom W) m)
      hdx.le 0).det ≠ 0) :
    newtonControlIterate G dx hdx.le W k 1 = W 1 ∧
      eulerDropMom (newtonControlIterate G dx hdx.le W k) =
        newtonControlIterate (eulerProjField G (W 1)) dx hdx.le (eulerDropMom W) k := by
  induction k with
  | zero => simp [newtonControlIterate_zero]
  | succ k ih =>
    obtain ⟨ih1, ihdrop⟩ := ih fun m hm ↦ hdet m (Nat.lt_succ_of_lt hm)
    have hdetk : (adjointMatrix (eulerProjField G (W 1)) dx
        (eulerDropMom (newtonControlIterate G dx hdx.le W k)) hdx.le 0).det ≠ 0 := by
      rw [ihdrop]; exact hdet k (Nat.lt_succ_self k)
    have hstep := newtonControlStep_eulerReduction hdx hG_cont hG_smooth hG_fderiv hG_lip hG1
      W (newtonControlIterate G dx hdx.le W k) ih1 hdetk
    rw [newtonControlIterate_succ, newtonControlIterate_succ, ← ihdrop]; exact hstep

end AdjointNewtonReduction

end AdjointAndNewtonReduction

/-! ### 4. Non-Vacuous Test 5.1 Witness (`\label{test51_cini}`, `lines 2914–2922`) -/

section Test51Witness

/-- Initial state `U(-1) = (1, 10, 52)` for Test 5.1. -/
noncomputable def test51Init : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 10, 52]
theorem test51Init_def : test51Init = WithLp.toLp 2 ![(1 : ℝ), 10, 52] := rfl
@[simp, grind =] theorem test51Init_zero : test51Init 0 = 1 := rfl
@[simp, grind =] theorem test51Init_one : test51Init 1 = 10 := rfl
@[simp, grind =] theorem test51Init_two : test51Init 2 = 52 := rfl

/-- Non-vacuity witness: `test51Init = (1, 10, 52)` lies in `eulerOpenDomain (3 / 2)`. -/
theorem test51Init_mem_eulerOpenDomain : test51Init ∈ eulerOpenDomain (3 / 2) := by
  rw [mem_eulerOpenDomain_iff]
  simp only [eulerPressure_apply, eulerInternalEnergyDensity_apply, eulerVelocity_apply,
    test51Init_zero, test51Init_one, test51Init_two]; norm_num

/-- Test 5.1 initial state is supersonic with `γ = 3 / 2`: `c^2 = 3 / 2 < 100 = u^2`. -/
theorem test51Init_supersonic :
    eulerSoundSpeed (3 / 2) test51Init ^ 2 < eulerVelocity test51Init ^ 2 := by
  have hc : 0 ≤ (3 / 2 : ℝ) * eulerPressure (3 / 2) test51Init / test51Init 0 := by
    simp only [eulerPressure_apply, eulerInternalEnergyDensity_apply,
      test51Init_zero, test51Init_one, test51Init_two]; norm_num
  rw [eulerSoundSpeed_sq hc]
  simp only [eulerPressure_apply, eulerInternalEnergyDensity_apply, eulerVelocity_apply,
    test51Init_zero, test51Init_one, test51Init_two]; norm_num

/-- Explicit evaluation of `eulerODEField (3 / 2) (fun _ ↦ 1) x test51Init` for `H(x) = x`:
`G(x, test51Init) = (2 / 197, 0, -94 / 197)`. -/
theorem test51Init_eulerODEField (x : ℝ) :
    eulerODEField (3 / 2) (fun _ ↦ 1) x test51Init = WithLp.toLp 2 ![2 / 197, 0, -94 / 197] := by
  refine PiLp.ext fun i ↦ ?_; revert i; rw [forall_fin_three]
  refine ⟨?_, by simp, ?_⟩ <;>
    · simp [eulerVelocity_apply, eulerPressure_apply, eulerInternalEnergyDensity_apply]; norm_num

/-- Exact verification of `eulerBalanceODEField_eq` at `test51Init` with `H(x) = x`:
`balanceODEField (eulerFlux (3 / 2)) eulerSource (fun _ ↦ 1) x test51Init` equals
`(2 / 197, 0, -94 / 197)`. -/
theorem test51Init_balanceODEField (x : ℝ) :
    balanceODEField (eulerFlux (3 / 2)) eulerSource (fun _ ↦ 1) x test51Init =
      WithLp.toLp 2 ![2 / 197, 0, -94 / 197] := by
  rw [eulerBalanceODEField_eq (by norm_num) (fun _ ↦ 1) x test51Init_mem_eulerOpenDomain,
    test51Init_eulerODEField]

/-- Non-vacuity check for `hasFDerivAt_eulerReducedField` at the projected Test 5.1 state
`eulerDropMom test51Init = (1, 52)` with `q = 10` and `γ = 3 / 2`. -/
theorem test51ReducedInit_hasFDerivAt (x : ℝ) :
    HasFDerivAt (eulerReducedField (3 / 2) 10 (fun _ ↦ 1) x)
      (Matrix.toEuclideanLin
        (eulerReducedJacobian (3 / 2) 10 (fun _ ↦ 1) x
          (eulerDropMom test51Init))).toContinuousLinearMap
      (eulerDropMom test51Init) := by
  refine hasFDerivAt_eulerReducedField (by norm_num) (fun _ ↦ 1) x ?_ ?_
  · simp [test51Init_zero]
  · simp [test51Init_zero, test51Init_two]; norm_num

/-- Non-vacuous open-domain `3 × 3 → 2 × 2` control-Newton witness for the actual Test 5.1
Euler vector field `eulerODEField (3 / 2) (fun _ ↦ 1)` around `test51Init`: exhibits a smooth
bump `b` inside `eulerOpenDomain (3 / 2)` and cell width `dx > 0` such that on the localized field
`G_loc = smoothCutoffField b (eulerODEField (3 / 2) (fun _ ↦ 1))`, every state
`W ∈ closedBall test51Init (b.rIn / 2)` (including `test51Init`) stays in `eulerOpenDomain (3 / 2)`
and instantiates `eulerDropMom_controlFlow`, `eulerDropMom_controlFunctional`,
`adjointVar_coord_one_of_eq_zero`, `eulerDropMom_adjointVar_zero`, `eulerDropMom_adjointVar_two`,
`det_adjointMatrix_eulerReduction`, `newtonControlStep_eulerReduction`, and
`newtonControlIterate_eulerReduction` (`k = 1`). -/
theorem euler_test51_controlNewton_witness :
    ∃ (b : ContDiffBump test51Init) (dx : ℝ) (hdx : 0 < dx),
      ball test51Init b.rIn ⊆ eulerOpenDomain (3 / 2) ∧
      test51Init ∈ closedBall test51Init (b.rIn / 2) ∧
      let G_loc := smoothCutoffField b (eulerODEField (3 / 2) (fun _ ↦ 1))
      ∀ W ∈ closedBall test51Init (b.rIn / 2),
        (∀ x ∈ Icc 0 dx,
          controlFlow G_loc dx W x ∈ eulerOpenDomain (3 / 2) ∧
          HasDerivWithinAt (controlFlow G_loc dx W)
            (eulerODEField (3 / 2) (fun _ ↦ 1) x (controlFlow G_loc dx W x)) (Icc 0 dx) x ∧
          eulerDropMom (controlFlow G_loc dx W x) =
            controlFlow (eulerProjField G_loc (W 1)) dx (eulerDropMom W) x) ∧
        eulerDropMom (controlFunctional G_loc dx W) =
          controlFunctional (eulerProjField G_loc (W 1)) dx (eulerDropMom W) ∧
        (∀ x : ℝ, adjointVar G_loc dx W hdx.le 1 x = WithLp.toLp 2 ![0, dx - x, 0]) ∧
        (∀ x ∈ Icc 0 dx,
          eulerDropMom (adjointVar G_loc dx W hdx.le 0 x) =
            adjointVar (eulerProjField G_loc (W 1)) dx (eulerDropMom W) hdx.le 0 x ∧
          eulerDropMom (adjointVar G_loc dx W hdx.le 2 x) =
            adjointVar (eulerProjField G_loc (W 1)) dx (eulerDropMom W) hdx.le 1 x) ∧
        (adjointMatrix G_loc dx W hdx.le 0).det =
          dx * (adjointMatrix (eulerProjField G_loc (W 1)) dx (eulerDropMom W) hdx.le 0).det ∧
        (adjointMatrix (eulerProjField G_loc (W 1)) dx (eulerDropMom W) hdx.le 0).det ≠ 0 ∧
        (newtonControlStep G_loc dx hdx.le W W 1 = W 1 ∧
          eulerDropMom (newtonControlStep G_loc dx hdx.le W W) =
            newtonControlStep (eulerProjField G_loc (W 1)) dx hdx.le
              (eulerDropMom W) (eulerDropMom W)) ∧
        (newtonControlIterate G_loc dx hdx.le W 1 1 = W 1 ∧
          eulerDropMom (newtonControlIterate G_loc dx hdx.le W 1) =
            newtonControlIterate (eulerProjField G_loc (W 1)) dx hdx.le (eulerDropMom W) 1) := by
  have hΩ : IsOpen (eulerOpenDomain (3 / 2)) := isOpen_eulerOpenDomain (3 / 2)
  have hCD : ContDiffOn ℝ 1 (eulerODEField (3 / 2) (fun _ ↦ 1) 0) (eulerOpenDomain (3 / 2)) :=
    contDiffOn_eulerODEField (by norm_num) (fun _ ↦ 1) 0
  have hG_cont : ContinuousOn (uncurry (eulerODEField (3 / 2) (fun _ ↦ 1)))
      (Icc 0 1 ×ˢ eulerOpenDomain (3 / 2)) :=
    hCD.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
  have hG_smooth : ∀ τ ∈ Icc (0 : ℝ) 1,
      ContDiffOn ℝ 1 (eulerODEField (3 / 2) (fun _ ↦ 1) τ) (eulerOpenDomain (3 / 2)) :=
    fun _ _ ↦ hCD
  have hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      fderiv ℝ (eulerODEField (3 / 2) (fun _ ↦ 1) p.1) p.2)
      (Icc 0 1 ×ˢ eulerOpenDomain (3 / 2)) :=
    (hCD.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp continuousOn_snd fun _ hp ↦ hp.2
  obtain ⟨b, dx, K, _, _, hdx, _, _, _, hball_sub, hcont, hcd, hfd, hlip, hflow, _, hgrad⟩ :=
    exists_localControlModel_of_open hΩ test51Init_mem_eulerOpenDomain zero_lt_one
      hG_cont hG_smooth hG_fderiv
  refine ⟨b, dx, hdx, hball_sub, mem_closedBall_self (half_pos b.rIn_pos).le, ?_⟩
  intro G_loc W hW
  have hG1 : ∀ τ U, G_loc τ U 1 = 0 := smoothCutoffField_coord_eq_zero b fun _ _ ↦ rfl
  have hM3 : Continuous (adjointLinearOp G_loc dx W hdx.le) :=
    continuous_adjointLinearOp hdx.le hfd (continuousOn_controlFlow hdx.le hcont hlip W)
  have hdet_eq := det_adjointMatrix_eulerReduction hdx.le hcont hcd hfd hlip hG1 W
  have hdet2 : (adjointMatrix (eulerProjField G_loc (W 1)) dx (eulerDropMom W) hdx.le 0).det ≠
      0 := by
    have hdet3 : (adjointMatrix G_loc dx W hdx.le 0).det ≠ 0 := (hgrad W hW hdx.le).2.1
    rw [hdet_eq] at hdet3; exact right_ne_zero_of_mul hdet3
  refine ⟨fun x hx ↦ ⟨hball_sub (hflow W hW x hx).1, (hflow W hW x hx).2,
      eulerDropMom_controlFlow hdx.le hcont hlip hG1 W hx⟩,
    eulerDropMom_controlFunctional hdx.le hcont hlip hG1 W,
    adjointVar_coord_one_of_eq_zero hdx.le W hM3 hG1,
    fun x hx ↦ ⟨eulerDropMom_adjointVar_zero hdx.le hcont hcd hfd hlip hG1 W hx,
      eulerDropMom_adjointVar_two hdx.le hcont hcd hfd hlip hG1 W hx⟩,
    hdet_eq, hdet2,
    newtonControlStep_eulerReduction hdx hcont hcd hfd hlip hG1 W W rfl hdet2,
    newtonControlIterate_eulerReduction hdx hcont hcd hfd hlip hG1 W 1 fun m hm ↦ ?_⟩
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  simpa [newtonControlIterate_zero] using hdet2

end Test51Witness

end Papers.arxiv_2505_02047
