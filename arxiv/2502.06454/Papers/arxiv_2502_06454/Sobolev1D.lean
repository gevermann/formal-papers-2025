module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyid Ali Benabdallah and Messaoud
   Souilah, "Existence and Uniqueness of Local Solutions for a Class of Partial
   Differential-Algebraic Equations", arXiv:2502.06454, https://arxiv.org/abs/2502.06454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.Poincare.Slab
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# One-dimensional Sobolev spaces and elliptic estimates

Defines the 1D Sobolev spaces `L²(Ω)`, `H₀¹(Ω)`, `H²(Ω)`, `H₀²(Ω)`, and `H⁻²(Ω)` on an open subset
`Ω ⊆ ℝ`, weak derivative operators, Poincaré inequalities, the embedding `H₀²(Ω) ↪ L^∞(Ω)`,
bilinear multiplication `H₀²(Ω) × L²(Ω) → L²(Ω)`, integration by parts on `H²(Ω) ∩ H₀¹(Ω)`, and
unique solvability of `-u_{xx} + u = g`.

* **Carriers**: `L2Space`, `H10Space`, `H2Space`, `H20Space`, `HMinus2Space`.
* **Operators**: `h10ValueL`, `h10DerivL`, `h2ValueL`, `h2FirstDerivL`, `h2SecondDerivL`,
  `h20ValueL`, `h20FirstDerivL`, `h20SecondDerivL`.
* **Poincaré & embeddings**: `exists_poincare_h10`, `exists_poincare_h20`, `h20_norm_sq_eq`,
  `embedH20ToLInfty`, `mulH20L2`, `norm_mul_embedH20ToLInfty_le`.
* **Elliptic regularity**: `inner_h2SecondDeriv_value_eq`,
  `existsUnique_elliptic1D_h2_inter_h10`, `dense_h2_inter_h10_values`.

Supports Section 4 (Problem `(P')`, Propositions 4.1–4.4) of
`arXiv:2502.06454v1` (`main.tex`). Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2502_06454

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Canonical 1D Sobolev spaces -/

/-- The Lebesgue space `L²(Ω)` on an open subset `Ω ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
abbrev L2Space (Omega : Opens ℝ) := Lp ℝ 2 (volume.restrict (Omega : Set ℝ))
/-- The first-order zero-boundary Sobolev space `H₀¹(Ω)` on an open subset `Ω ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
abbrev H10Space (Omega : Opens ℝ) := TauCeti.W1p0 volume Omega 2
/-- The second-order Sobolev space `H²(Ω)` on an open subset `Ω ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
abbrev H2Space (Omega : Opens ℝ) := TauCeti.Wkp volume Omega 2 2
/-- The second-order zero-boundary Sobolev space `H₀²(Ω)` on an open subset `Ω ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
abbrev H20Space (Omega : Opens ℝ) := TauCeti.Wkp0 volume Omega 2 2
/-- The dual Sobolev space `H⁻²(Ω) = (H₀²(Ω))'*` on an open subset `Ω ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
abbrev HMinus2Space (Omega : Opens ℝ) := StrongDual ℝ (H20Space Omega)

/-! ### Weak derivatives and projections as continuous linear maps -/

/-- Canonical continuous embedding `H₀¹(Ω) →L[ℝ] L²(Ω)`. -/
@[nolint defsWithUnderscore]
def h10ValueL (Omega : Opens ℝ) : H10Space Omega →L[ℝ] L2Space Omega := TauCeti.W1p0.valueL
@[simp]
theorem h10ValueL_apply (Omega : Opens ℝ) (u : H10Space Omega) :
    h10ValueL Omega u = TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) :=
  TauCeti.W1p0.valueL_apply u

/-- Weak first-derivative operator `u ↦ u_x` on `H₀¹(Ω)`. -/
@[nolint defsWithUnderscore]
def h10DerivL (Omega : Opens ℝ) : H10Space Omega →L[ℝ] L2Space Omega :=
  TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL
@[simp]
theorem h10DerivL_apply (Omega : Opens ℝ) (u : H10Space Omega) :
    h10DerivL Omega u = TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) := by
  simp only [h10DerivL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.gradientL_apply]

/-- Canonical continuous projection `H²(Ω) →L[ℝ] L²(Ω)`. -/
@[nolint defsWithUnderscore]
def h2ValueL (Omega : Opens ℝ) : H2Space Omega →L[ℝ] L2Space Omega := TauCeti.Wkp.valueL 2

theorem h2ValueL_apply (Omega : Opens ℝ) (u : H2Space Omega) :
    h2ValueL Omega u = TauCeti.Wkp.value 2 u := TauCeti.Wkp.valueL_apply 2 u

/-- Weak first-derivative operator `u ↦ u_x` on `H²(Ω)`. -/
@[nolint defsWithUnderscore]
def h2FirstDerivL (Omega : Opens ℝ) : H2Space Omega →L[ℝ] L2Space Omega :=
  TauCeti.W1p.gradientL.comp (TauCeti.Wkp.firstOrderL 1)

theorem h2FirstDerivL_apply (Omega : Opens ℝ) (u : H2Space Omega) :
    h2FirstDerivL Omega u = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) := by
  rw [h2FirstDerivL, ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply,
    TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]

/-- Weak second-derivative operator `u ↦ u_{xx}` on `H²(Ω)`. -/
@[nolint defsWithUnderscore]
def h2SecondDerivL (Omega : Opens ℝ) : H2Space Omega →L[ℝ] L2Space Omega :=
  ((ContinuousLinearMap.apply ℝ ℝ 1).compLpL 2 (volume.restrict (Omega : Set ℝ))).comp
    (TauCeti.Wkp.iteratedGradientL 1)

/-- Almost everywhere on `Ω`, `h2SecondDerivL Omega u` evaluates the weak Hessian at `1`. -/
theorem h2SecondDerivL_apply_ae (Omega : Opens ℝ) (u : H2Space Omega) :
    ∀ᵐ x ∂volume.restrict (Omega : Set ℝ),
      h2SecondDerivL Omega u x = TauCeti.Wkp.iteratedGradient 1 u x 1 := by
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have happ : h2SecondDerivL Omega u =
      (eval1.compLpL 2 (volume.restrict (Omega : Set ℝ)))
        (TauCeti.Wkp.iteratedGradient 1 u) :=
    congrArg (eval1.compLpL 2 (volume.restrict (Omega : Set ℝ)))
      (TauCeti.Wkp.iteratedGradientL_apply (mu := volume) (Omega := Omega) (p := 2) 1 u)
  rw [happ]
  exact eval1.coeFn_compLpL (TauCeti.Wkp.iteratedGradient 1 u)

private theorem norm_clm_real_apply_one (f : ℝ →L[ℝ] ℝ) : ‖f 1‖ = ‖f‖ := by
  refine le_antisymm (by simpa using f.le_opNorm 1) (f.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_)
  have hx : f x = x • f 1 := by simpa using map_smul f x 1
  rw [hx, norm_smul, Real.norm_eq_abs, mul_comm]

/-- The `L²` norm of `h2SecondDerivL Omega u` equals the norm of the weak Hessian. -/
theorem norm_h2SecondDerivL_eq (Omega : Opens ℝ) (u : H2Space Omega) :
    ‖h2SecondDerivL Omega u‖ = ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  simp only [Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [h2SecondDerivL_apply_ae Omega u] with x hx
  rw [hx, norm_clm_real_apply_one]

/-- Continuous inclusion `H₀²(Ω) →L[ℝ] H₀¹(Ω)` forgetting the second derivative. -/
@[nolint defsWithUnderscore]
def h20ToH10L (Omega : Opens ℝ) : H20Space Omega →L[ℝ] H10Space Omega :=
  ((TauCeti.Wkp.firstOrderL 1).comp
    (TauCeti.wkp0Submodule volume Omega 2 2).toSubmodule.subtypeL).codRestrict
    (TauCeti.w1p0Submodule volume Omega 2).toSubmodule fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, TauCeti.Wkp.firstOrderL_apply,
        TauCeti.Wkp.firstOrder_one, ← TauCeti.wkp0Submodule_one]
      exact TauCeti.Wkp.lowerOrder_mem_wkp0Submodule 1 w.2

theorem coe_h20ToH10L_apply (Omega : Opens ℝ) (w : H20Space Omega) :
    (h20ToH10L Omega w : TauCeti.W1p volume Omega 2) =
      TauCeti.Wkp.firstOrder 1 (w : H2Space Omega) := by
  change ((TauCeti.Wkp.firstOrderL 1).comp
    (TauCeti.wkp0Submodule volume Omega 2 2).toSubmodule.subtypeL) w =
    TauCeti.Wkp.firstOrder 1 (w : H2Space Omega)
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  exact TauCeti.Wkp.firstOrderL_apply (mu := volume) (Omega := Omega) (p := 2) 1 (w : H2Space Omega)

attribute [irreducible] h20ToH10L

private theorem hasWeakFDerivOn_h2FirstDerivL (Omega : Opens ℝ) (u : H2Space Omega) :
    TauCeti.HasWeakFDerivOn volume Omega (h2FirstDerivL Omega u)
      fun x ↦ innerSL ℝ (h2SecondDerivL Omega u x) := by
  have hline : TauCeti.HasWeakLineDerivOn volume Omega (h2FirstDerivL Omega u)
      (h2SecondDerivL Omega u) 1 := by
    rw [h2FirstDerivL_apply]
    exact (TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder u).congr_ae_deriv
      (Filter.EventuallyEq.symm (h2SecondDerivL_apply_ae Omega u))
  refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hsmul := hline.smul_direction v
  rw [smul_eq_mul, mul_one] at hsmul
  refine hsmul.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Pi.smul_apply, smul_eq_mul]

private def toW1pDeriv (Omega : Opens ℝ) (z : H2Space Omega) : TauCeti.W1p volume Omega 2 :=
  TauCeti.W1p.mk (h2FirstDerivL Omega z) (h2SecondDerivL Omega z)
    (hasWeakFDerivOn_h2FirstDerivL Omega z)

private theorem continuous_toW1pDeriv (Omega : Opens ℝ) : Continuous (toW1pDeriv Omega) := by
  refine continuous_iff_continuousAt.2 fun z ↦ TauCeti.W1p.tendsto_iff_value_gradient.2 ⟨?_, ?_⟩
  · have hv : (fun i : H2Space Omega ↦ TauCeti.W1p.value (toW1pDeriv Omega i)) =
        h2FirstDerivL Omega := funext fun i ↦ TauCeti.W1p.value_mk _ _ _
    rw [hv, toW1pDeriv, TauCeti.W1p.value_mk]; exact (h2FirstDerivL Omega).continuous.tendsto z
  · have hg : (fun i : H2Space Omega ↦ TauCeti.W1p.gradient (toW1pDeriv Omega i)) =
        h2SecondDerivL Omega := funext fun i ↦ TauCeti.W1p.gradient_mk _ _ _
    rw [hg, toW1pDeriv, TauCeti.W1p.gradient_mk]; exact (h2SecondDerivL Omega).continuous.tendsto z

private def h20DerivToW1pL (Omega : Opens ℝ) : H20Space Omega →L[ℝ] TauCeti.W1p volume Omega 2 where
  toFun w := toW1pDeriv Omega (w : H2Space Omega)
  map_add' w₁ w₂ := by
    apply TauCeti.W1p.ext_value
    have hadd : ∀ a b : TauCeti.W1p volume Omega 2,
        TauCeti.W1p.value (a + b) = TauCeti.W1p.value a + TauCeti.W1p.value b := fun a b ↦ by
      simp only [← TauCeti.W1p.valueL_apply, map_add]
    rw [toW1pDeriv, TauCeti.W1p.value_mk, hadd, toW1pDeriv, TauCeti.W1p.value_mk,
      toW1pDeriv, TauCeti.W1p.value_mk, Submodule.coe_add, map_add]
  map_smul' c w := by
    apply TauCeti.W1p.ext_value
    have hsmul : ∀ (r : ℝ) (a : TauCeti.W1p volume Omega 2),
        TauCeti.W1p.value (r • a) = r • TauCeti.W1p.value a := fun r a ↦ by
      simp only [← TauCeti.W1p.valueL_apply, map_smul]
    rw [RingHom.id_apply, toW1pDeriv, TauCeti.W1p.value_mk, hsmul, toW1pDeriv,
      TauCeti.W1p.value_mk, Submodule.coe_smul, map_smul]
  cont := (continuous_toW1pDeriv Omega).comp continuous_subtype_val

private theorem h20DerivToW1pL_mem_w1p0Submodule (Omega : Opens ℝ) (w : H20Space Omega) :
    h20DerivToW1pL Omega w ∈ TauCeti.w1p0Submodule volume Omega 2 := by
  have hclosed : IsClosed {z : H2Space Omega |
      toW1pDeriv Omega z ∈ TauCeti.w1p0Submodule volume Omega 2} :=
    (TauCeti.w1p0Submodule volume Omega 2).isClosed.preimage (continuous_toW1pDeriv Omega)
  refine TauCeti.wkp0Submodule_subset_of_isClosed 2 hclosed (fun phi ↦ ?_) w.2
  simp only [Set.mem_ofPred_eq]
  let dphi : 𝓓(Omega, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) phi
  have hlower : TauCeti.Wkp.lowerOrder 1
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) 2 phi) =
      (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 phi : TauCeti.W1p volume Omega 2) := by
    rw [TauCeti.Wkp.lowerOrder_ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) 1 phi]
    exact congrArg (fun f : 𝓓(Omega, ℝ) →ₗ[ℝ] TauCeti.Wkp volume Omega 2 1 ↦ f phi)
      (TauCeti.Wkp.ofTestFunctionₗ_one (mu := volume) (Omega := Omega) (p := 2))
  have heq : toW1pDeriv Omega (TauCeti.Wkp.ofTestFunctionₗ 2 phi) =
      TauCeti.W1p.ofTestFunctionₗ volume Omega 2 dphi := by
    apply TauCeti.W1p.ext_value
    rw [toW1pDeriv, TauCeti.W1p.value_mk, TauCeti.W1p.value_ofTestFunctionₗ]
    apply Lp.ext
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (2 : ℝ≥0∞) phi,
      TauCeti.testFunctionLp_apply_ae (mu := volume) 2 dphi] with x hx1 hx2
    rw [h2FirstDerivL_apply, hlower, TauCeti.W1p.gradient_ofTestFunctionₗ phi, hx1, hx2,
      TestFunction.lineDerivCLM_apply_of_le le_top, gradient_eq_deriv]
    simp
  rw [heq]; exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule dphi

/-- Weak first-derivative operator `w ↦ w_x` viewed as a continuous linear map
`H₀²(Ω) →L[ℝ] H₀¹(Ω)`. -/
@[nolint defsWithUnderscore]
def h20DerivToH10L (Omega : Opens ℝ) : H20Space Omega →L[ℝ] H10Space Omega :=
  (h20DerivToW1pL Omega).codRestrict (TauCeti.w1p0Submodule volume Omega 2).toSubmodule
    (h20DerivToW1pL_mem_w1p0Submodule Omega)

private def h20ValueLAux (Omega : Opens ℝ) : H20Space Omega →L[ℝ] L2Space Omega :=
  (h2ValueL Omega).comp (TauCeti.wkp0Submodule volume Omega 2 2).toSubmodule.subtypeL

/-- Canonical continuous embedding `H₀²(Ω) →L[ℝ] L²(Ω)`. -/
@[nolint defsWithUnderscore]
def h20ValueL (Omega : Opens ℝ) : H20Space Omega →L[ℝ] L2Space Omega :=
  h20ValueLAux Omega

theorem h20ValueL_apply (Omega : Opens ℝ) (w : H20Space Omega) :
    h20ValueL Omega w = h2ValueL Omega (w : H2Space Omega) := by
  rw [h20ValueL, h20ValueLAux, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

private def h20FirstDerivLAux (Omega : Opens ℝ) : H20Space Omega →L[ℝ] L2Space Omega :=
  (h2FirstDerivL Omega).comp (TauCeti.wkp0Submodule volume Omega 2 2).toSubmodule.subtypeL

/-- Weak first-derivative operator `w ↦ w_x` on `H₀²(Ω)`. -/
@[nolint defsWithUnderscore]
def h20FirstDerivL (Omega : Opens ℝ) : H20Space Omega →L[ℝ] L2Space Omega :=
  h20FirstDerivLAux Omega

theorem h20FirstDerivL_apply (Omega : Opens ℝ) (w : H20Space Omega) :
    h20FirstDerivL Omega w = h2FirstDerivL Omega (w : H2Space Omega) := by
  rw [h20FirstDerivL, h20FirstDerivLAux, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

private def h20SecondDerivLAux (Omega : Opens ℝ) : H20Space Omega →L[ℝ] L2Space Omega :=
  (h2SecondDerivL Omega).comp (TauCeti.wkp0Submodule volume Omega 2 2).toSubmodule.subtypeL

/-- Weak second-derivative operator `w ↦ w_{xx}` on `H₀²(Ω)`. -/
@[nolint defsWithUnderscore]
def h20SecondDerivL (Omega : Opens ℝ) : H20Space Omega →L[ℝ] L2Space Omega :=
  h20SecondDerivLAux Omega

theorem h20SecondDerivL_apply (Omega : Opens ℝ) (w : H20Space Omega) :
    h20SecondDerivL Omega w = h2SecondDerivL Omega (w : H2Space Omega) := by
  rw [h20SecondDerivL, h20SecondDerivLAux, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

theorem h10ValueL_h20ToH10L (Omega : Opens ℝ) (w : H20Space Omega) :
    h10ValueL Omega (h20ToH10L Omega w) = h20ValueL Omega w := by
  rw [h20ValueL_apply, h10ValueL_apply, coe_h20ToH10L_apply,
    TauCeti.Wkp.value_firstOrder, h2ValueL_apply]

theorem h10DerivL_h20ToH10L (Omega : Opens ℝ) (w : H20Space Omega) :
    h10DerivL Omega (h20ToH10L Omega w) = h20FirstDerivL Omega w := by
  rw [h20FirstDerivL_apply, h10DerivL_apply, coe_h20ToH10L_apply,
    TauCeti.Wkp.firstOrder_one, h2FirstDerivL_apply]

theorem h10ValueL_h20DerivToH10L (Omega : Opens ℝ) (w : H20Space Omega) :
    h10ValueL Omega (h20DerivToH10L Omega w) = h20FirstDerivL Omega w := by
  rw [h10ValueL_apply, h20FirstDerivL_apply]
  exact TauCeti.W1p.value_mk _ _ _

theorem h10DerivL_h20DerivToH10L (Omega : Opens ℝ) (w : H20Space Omega) :
    h10DerivL Omega (h20DerivToH10L Omega w) = h20SecondDerivL Omega w := by
  rw [h10DerivL_apply, h20SecondDerivL_apply]
  exact TauCeti.W1p.gradient_mk _ _ _

attribute [irreducible] h20DerivToH10L h20ValueL h20FirstDerivL h20SecondDerivL

/-! ### Graph norms and 1D Poincaré inequalities -/

/-- Squared `H₀¹(Ω)` norm decomposition into `L²` value and first derivative. -/
theorem h10_norm_sq_eq (Omega : Opens ℝ) (u : H10Space Omega) :
    ‖u‖ ^ 2 = ‖h10ValueL Omega u‖ ^ 2 + ‖h10DerivL Omega u‖ ^ 2 := by
  change ‖(u : TauCeti.W1p volume Omega 2)‖ ^ 2 = _
  simpa only [h10ValueL_apply, h10DerivL_apply] using
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : TauCeti.W1p volume Omega 2)

private theorem four_mul_real_inner_eq_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    4 * ⟪x, y⟫_ℝ = ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

/-- Inner product on `H₀¹(Ω)` expressed via `L²(Ω)` inner products of values and derivatives. -/
theorem h10_inner_eq (Omega : Opens ℝ) (u v : H10Space Omega) :
    ⟪u, v⟫_ℝ = ⟪h10ValueL Omega u, h10ValueL Omega v⟫_ℝ +
      ⟪h10DerivL Omega u, h10DerivL Omega v⟫_ℝ := by
  have h1 := four_mul_real_inner_eq_norm_sq u v
  have h2 := four_mul_real_inner_eq_norm_sq (h10ValueL Omega u) (h10ValueL Omega v)
  have h3 := four_mul_real_inner_eq_norm_sq (h10DerivL Omega u) (h10DerivL Omega v)
  have hadd := h10_norm_sq_eq Omega (u + v)
  have hsub := h10_norm_sq_eq Omega (u - v)
  simp only [map_add, map_sub] at hadd hsub
  linarith

/-- Squared `H²(Ω)` norm decomposition on `H₀²(Ω)` into `L²` norms of `w`, `w_x`, and `w_{xx}`. -/
theorem h20_norm_sq_eq (Omega : Opens ℝ) (w : H20Space Omega) :
    ‖(w : H2Space Omega)‖ ^ 2 =
      ‖h20ValueL Omega w‖ ^ 2 + ‖h20FirstDerivL Omega w‖ ^ 2 + ‖h20SecondDerivL Omega w‖ ^ 2 := by
  let u₁ : TauCeti.W1p volume Omega 2 := TauCeti.Wkp.lowerOrder 1 (w : H2Space Omega)
  have hv : TauCeti.W1p.value u₁ = h20ValueL Omega w := by
    rw [h20ValueL_apply, h2ValueL_apply, ← TauCeti.Wkp.value_lowerOrder_one]
  have hg : TauCeti.W1p.gradient u₁ = h20FirstDerivL Omega w := by
    rw [h20FirstDerivL_apply, h2FirstDerivL_apply]
  rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 (w : H2Space Omega)]
  change ‖u₁‖ ^ 2 + ‖TauCeti.Wkp.iteratedGradient 1 (w : H2Space Omega)‖ ^ 2 = _
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u₁, hv, hg,
    ← norm_h2SecondDerivL_eq, ← h20SecondDerivL_apply]

private theorem exists_Icc_of_isBounded {s : Set ℝ} (hs : Bornology.IsBounded s) :
    ∃ a b : ℝ, a < b ∧ s ⊆ Icc a b := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : ℝ)
  have hIcc : Metric.closedBall (0 : ℝ) (max R 1) = Icc (-max R 1) (max R 1) := by
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
  refine ⟨-(max R 1), max R 1, by linarith [le_max_right R 1], fun x hx ↦ ?_⟩
  rw [← hIcc]
  exact Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx)

private theorem norm_fderiv_real_eq_abs_deriv (f : ℝ → ℝ) (x : ℝ) :
    ‖fderiv ℝ f x‖ = |deriv f x| := by
  rw [← Real.norm_eq_abs]
  exact (norm_clm_real_apply_one (fderiv ℝ f x)).symm

/-- **1D Poincaré inequality on `H₀¹(Ω)`.** For a bounded open set `Ω ⊆ ℝ`, there exists `C > 0`
such that `‖u‖_{L²(Ω)} ≤ C ‖u_x‖_{L²(Ω)}` for all `u ∈ H₀¹(Ω)`. -/
theorem exists_poincare_h10 {Omega : Opens ℝ} (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    ∃ C > 0, ∀ u : H10Space Omega, ‖h10ValueL Omega u‖ ≤ C * ‖h10DerivL Omega u‖ := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Icc_of_isBounded hOmega
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨b - a, hba, fun u ↦ ?_⟩
  have htest : ∀ phi : 𝓓(Omega, ℝ),
      eLpNorm (phi : ℝ → ℝ) 2 volume ≤
        (Real.toNNReal (b - a) : ℝ≥0∞) * eLpNorm (fderiv ℝ (phi : ℝ → ℝ)) 2 volume := by
    intro phi
    have hslab := TauCeti.eLpNorm_le_eLpNorm_deriv_of_support_subset_Icc
      (g := (phi : ℝ → ℝ)) (g' := deriv (phi : ℝ → ℝ))
      (fun t ↦ (phi.contDiff.differentiable (by simp) t).hasDerivAt)
      (contDiff_infty_iff_deriv.mp phi.contDiff).2.continuous
      ((Function.support_subset_iff'.2 fun x hx ↦
        image_eq_zero_of_notMem_tsupport (fun h ↦ hx (phi.tsupport_subset h))).trans hsub)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hfderiv : eLpNorm (deriv (phi : ℝ → ℝ)) 2 volume =
        eLpNorm (fderiv ℝ (phi : ℝ → ℝ)) 2 volume := by
      refine eLpNorm_congr_norm_ae
        (contDiff_infty_iff_deriv.mp phi.contDiff).2.continuous.aestronglyMeasurable
        (phi.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_fderiv_real_eq_abs_deriv, Real.norm_eq_abs]
    change eLpNorm (phi : ℝ → ℝ) 2 volume ≤
      ENNReal.ofReal (b - a) * eLpNorm (fderiv ℝ (phi : ℝ → ℝ)) 2 volume
    rwa [hfderiv] at hslab
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)
    (TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction htest u.2)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ hba.le, toReal_eNorm] at hreal
  simpa only [Lp.norm_def, h10ValueL_apply, h10DerivL_apply] using hreal

/-- **1D Poincaré inequality on `H₀²(Ω)`.** For a bounded open set `Ω ⊆ ℝ`, there exists `C > 0`
controlling both `‖w‖_{L²(Ω)}` and `‖w_x‖_{L²(Ω)}` by `C ‖w_{xx}‖_{L²(Ω)}`. -/
theorem exists_poincare_h20 {Omega : Opens ℝ} (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    ∃ C > 0, ∀ w : H20Space Omega,
      ‖h20ValueL Omega w‖ ≤ C * ‖h20SecondDerivL Omega w‖ ∧
        ‖h20FirstDerivL Omega w‖ ≤ C * ‖h20SecondDerivL Omega w‖ := by
  obtain ⟨C₁, hC₁, hpoin⟩ := exists_poincare_h10 hOmega
  refine ⟨max C₁ (C₁ ^ 2), lt_max_of_lt_left hC₁, fun w ↦ ?_⟩
  have h1 : ‖h20FirstDerivL Omega w‖ ≤ C₁ * ‖h20SecondDerivL Omega w‖ := by
    have h1' := hpoin (h20DerivToH10L Omega w)
    rwa [h10ValueL_h20DerivToH10L, h10DerivL_h20DerivToH10L] at h1'
  have h0 : ‖h20ValueL Omega w‖ ≤ C₁ ^ 2 * ‖h20SecondDerivL Omega w‖ := by
    have h0' := hpoin (h20ToH10L Omega w)
    rw [h10ValueL_h20ToH10L, h10DerivL_h20ToH10L] at h0'; nlinarith
  exact ⟨h0.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

/-- On a bounded open set `Ω ⊆ ℝ`, the full `H₀²(Ω)` norm is controlled by `‖w_{xx}‖_{L²(Ω)}`. -/
theorem exists_norm_h20_le_secondDeriv {Omega : Opens ℝ}
    (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    ∃ C > 0, ∀ w : H20Space Omega, ‖w‖ ≤ C * ‖h20SecondDerivL Omega w‖ := by
  obtain ⟨C₀, hC₀, hpoin⟩ := exists_poincare_h20 hOmega
  refine ⟨Real.sqrt (2 * C₀ ^ 2 + 1), Real.sqrt_pos.2 (by positivity), fun w ↦ ?_⟩
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt (2 * C₀ ^ 2 + 1) * ‖h20SecondDerivL Omega w‖) ^ 2 := by
    change ‖(w : H2Space Omega)‖ ^ 2 ≤ _
    rw [h20_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    obtain ⟨h0, h1⟩ := hpoin w
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h0 2, pow_le_pow_left₀ (norm_nonneg _) h1 2,
      sq_nonneg ‖h20SecondDerivL Omega w‖]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

/-! ### 1D Sobolev embedding `H₀²(Ω) ↪ L^∞(Ω)` and bilinear multiplication -/

/-- `L¹`–`L²` bound on `[a, b]` for a continuous function with compact support. -/
private theorem intervalIntegral_abs_le_sqrt_mul_eLpNorm {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) :
    ∫ s in a..b, |g s| ≤ Real.sqrt (b - a) * (eLpNorm g 2 volume).toReal := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hfin2 : eLpNorm g 2 volume ≠ ∞ := (hg.memLp_of_hasCompactSupport hgs).ne
  have hcs : ((∫⁻ s in Ioc a b, ‖g s‖ₑ) ^ (2 : ℕ)) ≤
      ENNReal.ofReal (b - a) * eLpNorm g 2 volume ^ (2 : ℕ) := by
    have hholder := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
      (μ := volume.restrict (Ioc a b)) (u := fun s ↦ ‖g s‖ₑ) (r := 2) (by norm_num)
    have hmu : (volume.restrict (Ioc a b)) univ = ENNReal.ofReal (b - a) := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    have heq := lintegral_rpow_eNorm_eq_rpow_eLpNorm' (q := 2) (by norm_num : (0 : ℝ) < 2)
      (f := g) (μ := volume)
    simp only [ENNReal.rpow_two] at heq
    have hl2 : ∫⁻ s in Ioc a b, ‖g s‖ₑ ^ (2 : ℕ) ≤ eLpNorm g 2 volume ^ (2 : ℕ) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, ← heq]
      · exact setLIntegral_le_lintegral (Ioc a b) fun s ↦ ‖g s‖ₑ ^ (2 : ℕ)
      · exact hg.aestronglyMeasurable
    rw [hmu] at hholder
    norm_num at hholder
    exact hholder.trans (mul_le_mul' le_rfl hl2)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hfin2)) hcs
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hba.le,
    ENNReal.toReal_pow] at hreal
  have hint_eq : (∫⁻ s in Ioc a b, ‖g s‖ₑ).toReal = ∫ s in a..b, |g s| := by
    rw [intervalIntegral.integral_of_le hab.le,
      ← integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable.restrict]
    simp [Real.norm_eq_abs]
  rw [hint_eq] at hreal
  have hsq : (∫ s in a..b, |g s|) ^ 2 ≤
      (Real.sqrt (b - a) * (eLpNorm g 2 volume).toReal) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hba.le]; exact hreal
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

private theorem abs_testFunction_le_sqrt_mul_eLpNorm {Omega : Opens ℝ} {a b : ℝ} (hab : a < b)
    (hsub : (Omega : Set ℝ) ⊆ Icc a b) (phi : 𝓓(Omega, ℝ)) (x : ℝ) :
    |phi x| ≤ Real.sqrt (b - a) * (eLpNorm (fderiv ℝ (phi : ℝ → ℝ)) 2 volume).toReal := by
  have hsupp : Function.support (phi : ℝ → ℝ) ⊆ Icc a b :=
    (Function.support_subset_iff'.2 fun y hy ↦
      image_eq_zero_of_notMem_tsupport (fun h ↦ hy (phi.tsupport_subset h))).trans hsub
  have hphia : phi a = 0 := by
    by_contra hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen a
      (phi.tsupport_subset (subset_tsupport _ (Function.mem_support.2 hne)))
    have hlt : a - ε / 2 ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith
    linarith [(hsub (hball hlt)).1]
  have hfderiv : eLpNorm (deriv (phi : ℝ → ℝ)) 2 volume =
      eLpNorm (fderiv ℝ (phi : ℝ → ℝ)) 2 volume := by
    refine eLpNorm_congr_norm_ae
      (contDiff_infty_iff_deriv.mp phi.contDiff).2.continuous.aestronglyMeasurable
      (phi.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [norm_fderiv_real_eq_abs_deriv, Real.norm_eq_abs]
  by_cases hx : x ∈ Icc a b
  · have hftc : ∫ s in a..x, deriv (phi : ℝ → ℝ) s = phi x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (phi.contDiff.differentiable (by simp) s).hasDerivAt)
        ((contDiff_infty_iff_deriv.mp phi.contDiff).2.continuous.intervalIntegrable a x)
      simpa [hphia] using h
    have hcs := intervalIntegral_abs_le_sqrt_mul_eLpNorm hab
      (contDiff_infty_iff_deriv.mp phi.contDiff).2.continuous phi.hasCompactSupport.deriv
    rw [hfderiv] at hcs
    calc |phi x| = ‖∫ s in a..x, deriv (phi : ℝ → ℝ) s‖ := by rw [hftc, Real.norm_eq_abs]
      _ ≤ ∫ s in a..x, ‖deriv (phi : ℝ → ℝ) s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1
      _ ≤ ∫ s in a..b, ‖deriv (phi : ℝ → ℝ) s‖ :=
          intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((contDiff_infty_iff_deriv.mp phi.contDiff).2.continuous.norm.intervalIntegrable a b)
      _ = ∫ s in a..b, |deriv (phi : ℝ → ℝ) s| := by simp [Real.norm_eq_abs]
      _ ≤ Real.sqrt (b - a) * (eLpNorm (fderiv ℝ (phi : ℝ → ℝ)) 2 volume).toReal := hcs
  · rw [Function.notMem_support.1 (fun h ↦ hx (hsupp h)), abs_zero]; positivity

private theorem exists_eLpNorm_top_h10_le {Omega : Opens ℝ}
    (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    ∃ C > 0, ∀ u : H10Space Omega,
      eLpNorm (h10ValueL Omega u : ℝ → ℝ) ⊤ (volume.restrict (Omega : Set ℝ)) ≤
        ENNReal.ofReal C * ‖h10DerivL Omega u‖ₑ := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Icc_of_isBounded hOmega
  have hC : 0 < Real.sqrt (b - a) := Real.sqrt_pos.2 (sub_pos.2 hab)
  refine ⟨Real.sqrt (b - a), hC, fun u ↦ ?_⟩
  have htest : ∀ phi : 𝓓(Omega, ℝ),
      eLpNorm (phi : ℝ → ℝ) ⊤ volume ≤
        (Real.toNNReal (Real.sqrt (b - a)) : ℝ≥0∞) * eLpNorm (fderiv ℝ (phi : ℝ → ℝ)) 2 volume := by
    intro phi
    rw [eLpNorm_exponent_top phi.continuous.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
    have hfin : eLpNorm (fderiv ℝ (phi : ℝ → ℝ)) 2 volume ≠ ∞ :=
      ((phi.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
        (phi.hasCompactSupport.fderiv ℝ)).ne
    change ‖phi x‖ₑ ≤ ENNReal.ofReal (Real.sqrt (b - a)) * eLpNorm (fderiv ℝ (phi : ℝ → ℝ)) 2 volume
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (abs_testFunction_le_sqrt_mul_eLpNorm hab hsub phi x)
  have he : eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) : ℝ → ℝ) ⊤
      (volume.restrict (Omega : Set ℝ)) ≤
    ENNReal.ofReal (Real.sqrt (b - a)) *
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ₑ :=
    TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction htest u.2
  simpa only [h10ValueL_apply, h10DerivL_apply] using he

private theorem memLp_top_h10ValueL {Omega : Opens ℝ} (hOmega : Bornology.IsBounded (Omega : Set ℝ))
    (u : H10Space Omega) :
    MemLp (h10ValueL Omega u : ℝ → ℝ) ⊤ (volume.restrict (Omega : Set ℝ)) :=
  ((Classical.choose_spec (exists_eLpNorm_top_h10_le hOmega)).2 u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

private theorem norm_toLp_h10ValueL_le {Omega : Opens ℝ}
    (hOmega : Bornology.IsBounded (Omega : Set ℝ)) (u : H10Space Omega) :
    ‖(memLp_top_h10ValueL hOmega u).toLp (h10ValueL Omega u)‖ ≤
      Classical.choose (exists_eLpNorm_top_h10_le hOmega) * ‖h10DerivL Omega u‖ := by
  rw [Lp.norm_toLp]
  have hC := (Classical.choose_spec (exists_eLpNorm_top_h10_le hOmega)).1
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
    ((Classical.choose_spec (exists_eLpNorm_top_h10_le hOmega)).2 u)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, toReal_eNorm] at hreal

private def embedH10ToLInfty (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    H10Space Omega →L[ℝ] Lp ℝ ⊤ (volume.restrict (Omega : Set ℝ)) :=
  let C := Classical.choose (exists_eLpNorm_top_h10_le hOmega)
  let hC := (Classical.choose_spec (exists_eLpNorm_top_h10_le hOmega)).1
  LinearMap.mkContinuous
    { toFun u := (memLp_top_h10ValueL hOmega u).toLp (h10ValueL Omega u)
      map_add' u v := by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        simpa only [map_add] using Lp.coeFn_add (h10ValueL Omega u) (h10ValueL Omega v)
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        simpa only [map_smul] using Lp.coeFn_smul c (h10ValueL Omega u) }
    C fun u ↦ by
      have hgrad : ‖h10DerivL Omega u‖ ≤ ‖u‖ := by
        rw [h10DerivL_apply]; exact TauCeti.W1p.norm_gradient_le (u : TauCeti.W1p volume Omega 2)
      exact (norm_toLp_h10ValueL_le hOmega u).trans (mul_le_mul_of_nonneg_left hgrad hC.le)

/-- **1D Sobolev embedding `H₀²(Ω) ↪ L^∞(Ω)`.** On a bounded open set `Ω ⊆ ℝ`, every `w ∈ H₀²(Ω)`
embeds continuously into `L^∞(Ω)`. -/
@[nolint defsWithUnderscore]
def embedH20ToLInfty (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    H20Space Omega →L[ℝ] Lp ℝ ⊤ (volume.restrict (Omega : Set ℝ)) :=
  (embedH10ToLInfty Omega hOmega).comp (h20ToH10L Omega)

/-- `embedH20ToLInfty` agrees almost everywhere on `Ω` with `h20ValueL Omega w`. -/
theorem embedH20ToLInfty_ae_eq (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ))
    (w : H20Space Omega) :
    embedH20ToLInfty Omega hOmega w =ᵐ[volume.restrict (Omega : Set ℝ)] h20ValueL Omega w :=
  (memLp_top_h10ValueL hOmega (h20ToH10L Omega w)).coeFn_toLp.trans
    (Filter.EventuallyEq.of_eq
      (congrArg (fun f : L2Space Omega ↦ (f : ℝ → ℝ)) (h10ValueL_h20ToH10L Omega w)))

/-- Quantitative `H₀²(Ω) ↪ L^∞(Ω)` embedding bound. -/
theorem exists_norm_embedH20ToLInfty_le (Omega : Opens ℝ)
    (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    ∃ C_emb > 0, ∀ w : H20Space Omega, ‖embedH20ToLInfty Omega hOmega w‖ ≤ C_emb * ‖w‖ := by
  let C := Classical.choose (exists_eLpNorm_top_h10_le hOmega)
  have hC : 0 < C := (Classical.choose_spec (exists_eLpNorm_top_h10_le hOmega)).1
  refine ⟨C, hC, fun w ↦ ?_⟩
  have h1 : ‖embedH20ToLInfty Omega hOmega w‖ ≤ C * ‖h20FirstDerivL Omega w‖ := by
    have h1' := norm_toLp_h10ValueL_le hOmega (h20ToH10L Omega w)
    rwa [h10DerivL_h20ToH10L] at h1'
  have h2 : ‖h20FirstDerivL Omega w‖ ≤ ‖w‖ := by
    rw [h20FirstDerivL_apply, h2FirstDerivL_apply]
    exact (TauCeti.W1p.norm_gradient_le (TauCeti.Wkp.lowerOrder 1 (w : H2Space Omega))).trans
      (TauCeti.Wkp.norm_lowerOrder_le 1 (w : H2Space Omega))
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)

attribute [irreducible] embedH20ToLInfty

private theorem holderTriple_top_two_two : ENNReal.HolderTriple ⊤ 2 2 := ⟨by simp⟩

private def holderLTopTwoTwo (Omega : Opens ℝ) :
    Lp ℝ ⊤ (volume.restrict (Omega : Set ℝ)) →L[ℝ] L2Space Omega →L[ℝ] L2Space Omega :=
  have : ENNReal.HolderTriple ⊤ 2 2 := holderTriple_top_two_two
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict (Omega : Set ℝ)) ⊤ 2 2

private def mulH20L2Aux (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    H20Space Omega →L[ℝ] L2Space Omega →L[ℝ] L2Space Omega :=
  (holderLTopTwoTwo Omega).comp (embedH20ToLInfty Omega hOmega)

/-- Continuous bilinear multiplication `(w, u) ↦ w · u` from `H₀²(Ω) × L²(Ω)` into `L²(Ω)`. -/
@[nolint defsWithUnderscore]
def mulH20L2 (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ)) :
    H20Space Omega →L[ℝ] L2Space Omega →L[ℝ] L2Space Omega :=
  mulH20L2Aux Omega hOmega

/-- Almost everywhere on `Ω`, `mulH20L2 Omega hOmega w u` is the pointwise product of
`embedH20ToLInfty Omega hOmega w` and `u`. -/
theorem mulH20L2_apply_ae (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ))
    (w : H20Space Omega) (u : L2Space Omega) :
    mulH20L2 Omega hOmega w u =ᵐ[volume.restrict (Omega : Set ℝ)]
      fun x ↦ embedH20ToLInfty Omega hOmega w x * u x := by
  have : ENNReal.HolderTriple ⊤ 2 2 := holderTriple_top_two_two
  simpa only [mulH20L2, mulH20L2Aux, holderLTopTwoTwo, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.mul_apply'] using
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (embedH20ToLInfty Omega hOmega w) u

/-- Almost everywhere on `Ω`, `mulH20L2 Omega hOmega w u` is the pointwise product of
`h20ValueL Omega w` and `u`. -/
theorem mulH20L2_apply_ae_value (Omega : Opens ℝ) (hOmega : Bornology.IsBounded (Omega : Set ℝ))
    (w : H20Space Omega) (u : L2Space Omega) :
    mulH20L2 Omega hOmega w u =ᵐ[volume.restrict (Omega : Set ℝ)]
      fun x ↦ h20ValueL Omega w x * u x := by
  filter_upwards [mulH20L2_apply_ae Omega hOmega w u,
    embedH20ToLInfty_ae_eq Omega hOmega w] with x hx1 hx2
  rw [hx1, hx2]

/-- `L²` norm bound for multiplying an `L²(Ω)` function by `w ∈ H₀²(Ω)` via `L^∞(Ω)`. -/
theorem norm_mul_embedH20ToLInfty_le (Omega : Opens ℝ)
    (hOmega : Bornology.IsBounded (Omega : Set ℝ)) (w : H20Space Omega) (u : L2Space Omega) :
    ‖mulH20L2 Omega hOmega w u‖ ≤ ‖embedH20ToLInfty Omega hOmega w‖ * ‖u‖ := by
  have : ENNReal.HolderTriple ⊤ 2 2 := holderTriple_top_two_two
  have hmul : ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp
  calc ‖mulH20L2 Omega hOmega w u‖
      ≤ ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
          ‖embedH20ToLInfty Omega hOmega w‖ * ‖u‖ :=
        (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (embedH20ToLInfty Omega hOmega w) u
    _ ≤ 1 * ‖embedH20ToLInfty Omega hOmega w‖ * ‖u‖ := by gcongr
    _ = ‖embedH20ToLInfty Omega hOmega w‖ * ‖u‖ := by rw [one_mul]

attribute [irreducible] mulH20L2

/-! ### Integration by parts and 1D `H² ∩ H₀¹` elliptic regularity -/

private theorem inner_testFunctionLp_eq (Omega : Opens ℝ) (f : L2Space Omega) (phi : 𝓓(Omega, ℝ)) :
    ⟪f, TauCeti.testFunctionLp (mu := volume) 2 phi⟫_ℝ = ∫ x, (phi : ℝ → ℝ) x * f x := by
  rw [L2.inner_def]
  have hcongr : ∫ a in Omega, ⟪f a, TauCeti.testFunctionLp (mu := volume) 2 phi a⟫_ℝ =
      ∫ a in Omega, (phi : ℝ → ℝ) a • f a := by
    refine integral_congr_ae (μ := volume.restrict (Omega : Set ℝ)) ?_
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 phi] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [hcongr, TauCeti.setIntegral_smul_eq_integral_smul]; simp [smul_eq_mul]

private theorem inner_gradientTestFunctionLp_eq (Omega : Opens ℝ) (f : L2Space Omega)
    (phi : 𝓓(Omega, ℝ)) :
    ⟪f, TauCeti.gradientTestFunctionLp (mu := volume) 2 phi⟫_ℝ =
      ∫ x, lineDeriv ℝ (phi : ℝ → ℝ) x 1 * f x := by
  rw [L2.inner_def]
  have hcongr : ∫ a in Omega, ⟪f a, TauCeti.gradientTestFunctionLp (mu := volume) 2 phi a⟫_ℝ =
      ∫ a in Omega, lineDeriv ℝ (phi : ℝ → ℝ) a 1 • f a := by
    refine integral_congr_ae (μ := volume.restrict (Omega : Set ℝ)) ?_
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 phi] with x hx
    simp [hx, RCLike.inner_apply, gradient_eq_deriv, smul_eq_mul, mul_comm]
  rw [hcongr, TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]; simp [smul_eq_mul]

/-- **Integration by parts on `H²(Ω) ∩ H₀¹(Ω)`.** If `u ∈ H²(Ω)` has first-order trace in
`H₀¹(Ω)`, then `⟪u_{xx}, u⟫_{L²(Ω)} = -‖u_x‖_{L²(Ω)}²`. -/
theorem inner_h2SecondDeriv_value_eq (Omega : Opens ℝ) (u : H2Space Omega)
    (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume Omega 2) :
    ⟪h2SecondDerivL Omega u, h2ValueL Omega u⟫_ℝ =
      -‖h10DerivL Omega ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩‖ ^ 2 := by
  have hclosed : IsClosed {w : TauCeti.W1p volume Omega 2 |
      ⟪h2SecondDerivL Omega u, TauCeti.W1p.value w⟫_ℝ +
        ⟪h2FirstDerivL Omega u, TauCeti.W1p.gradient w⟫_ℝ = 0} :=
    isClosed_singleton.preimage
      ((continuous_const.inner ((TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2))
        |>.continuous.congr fun w ↦ TauCeti.W1p.valueL_apply w)).add
        (continuous_const.inner ((TauCeti.W1p.gradientL (mu := volume) (Omega := Omega) (p := 2))
          |>.continuous.congr fun w ↦ TauCeti.W1p.gradientL_apply w)))
  have hu0' : TauCeti.Wkp.firstOrder 1 u ∈ TauCeti.w1p0Submodule volume Omega 2 := by
    rwa [TauCeti.Wkp.firstOrder_one u]
  have hibp := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ ?_) hu0'
  · change ⟪h2SecondDerivL Omega u, TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u)⟫_ℝ +
      ⟪h2FirstDerivL Omega u, TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)⟫_ℝ = 0 at hibp
    rw [TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.firstOrder_one, ← h2ValueL_apply,
      h2FirstDerivL_apply, ← h10DerivL_apply Omega ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩,
      real_inner_self_eq_norm_sq] at hibp
    linarith
  · simp only [Set.mem_ofPred_eq]
    rw [TauCeti.W1p.value_ofTestFunctionₗ phi, TauCeti.W1p.gradient_ofTestFunctionₗ phi,
      inner_gradientTestFunctionLp_eq, h2FirstDerivL_apply]
    have hweak := (TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder u)
      |>.integral_lineDeriv_smul_eq_neg_integral_smul phi
    have hi1 : ⟪h2SecondDerivL Omega u, TauCeti.testFunctionLp (mu := volume) 2 phi⟫_ℝ =
        ∫ x, (phi : ℝ → ℝ) x * TauCeti.Wkp.iteratedGradient 1 u x 1 := by
      rw [L2.inner_def]
      have hcongr : ∫ a in Omega,
          ⟪h2SecondDerivL Omega u a, TauCeti.testFunctionLp (mu := volume) 2 phi a⟫_ℝ =
          ∫ a in Omega, (phi : ℝ → ℝ) a • TauCeti.Wkp.iteratedGradient 1 u a 1 := by
        refine integral_congr_ae (μ := volume.restrict (Omega : Set ℝ)) ?_
        filter_upwards [h2SecondDerivL_apply_ae Omega u,
          TauCeti.testFunctionLp_apply_ae (mu := volume) 2 phi] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [hcongr, TauCeti.setIntegral_smul_eq_integral_smul]; simp [smul_eq_mul]
    rw [hi1]; simp only [smul_eq_mul] at hweak; linarith

/-- **1D elliptic regularity in `H²(Ω) ∩ H₀¹(Ω)`.** For every `g ∈ L²(Ω)`, there exists a unique
`u ∈ H²(Ω) ∩ H₀¹(Ω)` satisfying `-u_{xx} + u = g`. -/
theorem existsUnique_elliptic1D_h2_inter_h10 (Omega : Opens ℝ) (g : L2Space Omega) :
    ∃! u : H2Space Omega,
      TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
        h2ValueL Omega u - h2SecondDerivL Omega u = g := by
  let B : H10Space Omega →L[ℝ] H10Space Omega →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (H10Space Omega)).toContinuousLinearEquiv.toContinuousLinearMap
  have hB : IsCoercive B :=
    ⟨1, zero_lt_one, fun v ↦ by simp [B, InnerProductSpace.toDual_apply_apply, sq]⟩
  let ell : StrongDual ℝ (H10Space Omega) :=
    ((InnerProductSpace.toDual ℝ (L2Space Omega)) g).comp (h10ValueL Omega)
  let u₀ : H10Space Omega := hB.solutionOfFunctional ell
  have hu₀_var : ∀ v : H10Space Omega,
      ⟪h10ValueL Omega u₀, h10ValueL Omega v⟫_ℝ + ⟪h10DerivL Omega u₀, h10DerivL Omega v⟫_ℝ =
        ⟪g, h10ValueL Omega v⟫_ℝ := fun v ↦ by
    rw [← h10_inner_eq]
    simpa [B, ell, u₀, InnerProductSpace.toDual_apply_apply] using
      hB.apply_solutionOfFunctional_eq ell v
  let D₂ : L2Space Omega := h10ValueL Omega u₀ - g
  have hweak_line : TauCeti.HasWeakLineDerivOn volume Omega (h10DerivL Omega u₀) D₂ 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, Lp.locallyIntegrableOn _ (by simp),
        Lp.locallyIntegrableOn _ (by simp), fun phi ↦ ?_⟩
    let vphi : H10Space Omega :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Omega 2 phi,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
    have hv := hu₀_var vphi
    have hsub_inner : ⟪D₂, h10ValueL Omega vphi⟫_ℝ =
        ⟪h10ValueL Omega u₀, h10ValueL Omega vphi⟫_ℝ - ⟪g, h10ValueL Omega vphi⟫_ℝ :=
      inner_sub_left _ _ _
    rw [h10ValueL_apply Omega vphi, TauCeti.W1p.value_ofTestFunctionₗ phi,
      inner_testFunctionLp_eq] at hsub_inner hv
    rw [inner_testFunctionLp_eq] at hsub_inner
    rw [h10DerivL_apply Omega vphi, TauCeti.W1p.gradient_ofTestFunctionₗ phi,
      inner_gradientTestFunctionLp_eq] at hv
    simp only [smul_eq_mul]; linarith
  let D₂Op : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (Omega : Set ℝ)) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).compLpL 2 (volume.restrict (Omega : Set ℝ))) D₂
  let u₀Wkp : TauCeti.Wkp volume Omega 2 1 := (u₀ : TauCeti.W1p volume Omega 2)
  have hweak_fderiv : TauCeti.HasWeakFDerivOn volume Omega
      (TauCeti.Wkp.iteratedGradient 0 u₀Wkp) D₂Op := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hweak_line.smul_direction v
    rw [smul_eq_mul, mul_one] at hsmul
    rw [TauCeti.Wkp.iteratedGradient_zero, ← h10DerivL_apply Omega u₀]
    refine hsmul.congr_ae_deriv ?_
    filter_upwards [(ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).coeFn_compLpL D₂] with x hx
    simp [D₂Op, hx, Pi.smul_apply, smul_eq_mul]
  let u : H2Space Omega := TauCeti.Wkp.mk 0 u₀Wkp D₂Op hweak_fderiv
  have hueq : h2ValueL Omega u - h2SecondDerivL Omega u = g := by
    have huval : h2ValueL Omega u = h10ValueL Omega u₀ := by
      dsimp only [u]
      rw [h2ValueL_apply, TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one, h10ValueL_apply]
    have husec : h2SecondDerivL Omega u = D₂ := by
      apply Lp.ext
      filter_upwards [h2SecondDerivL_apply_ae Omega u,
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).coeFn_compLpL D₂] with x hx1 hx2
      have hiter : TauCeti.Wkp.iteratedGradient 1 u x = D₂Op x := by
        simp only [u, TauCeti.Wkp.iteratedGradient_mk]
      rw [hx1, hiter]; simpa [D₂Op] using DFunLike.congr_fun hx2 1
    rw [huval, husec]; simp [D₂]
  refine ⟨u, ⟨by rw [TauCeti.Wkp.lowerOrder_mk]; exact u₀.2, hueq⟩, fun u' ⟨hu'0, hu'eq⟩ ↦ ?_⟩
  let d : H2Space Omega := u' - u
  have hd0 : TauCeti.Wkp.lowerOrder 1 d ∈ TauCeti.w1p0Submodule volume Omega 2 := by
    have hsub : TauCeti.Wkp.lowerOrder 1 d =
        TauCeti.Wkp.lowerOrder 1 u' - TauCeti.Wkp.lowerOrder 1 u := by
      simpa only [← TauCeti.Wkp.lowerOrderL_apply] using map_sub (TauCeti.Wkp.lowerOrderL 1) u' u
    rw [hsub]
    exact (TauCeti.w1p0Submodule volume Omega 2).sub_mem hu'0
      (by rw [TauCeti.Wkp.lowerOrder_mk]; exact u₀.2)
  have hdeq : h2ValueL Omega d - h2SecondDerivL Omega d = 0 := by
    simp only [d, map_sub]; rw [sub_sub_sub_comm, hu'eq, hueq, sub_self]
  have hibp := inner_h2SecondDeriv_value_eq Omega d hd0
  rw [(sub_eq_zero.1 hdeq).symm, real_inner_self_eq_norm_sq] at hibp
  have hnorm0 : ‖h2ValueL Omega d‖ = 0 := by
    nlinarith [sq_nonneg ‖h2ValueL Omega d‖,
      sq_nonneg ‖h10DerivL Omega ⟨TauCeti.Wkp.lowerOrder 1 d, hd0⟩‖]
  have hdval : TauCeti.Wkp.value 2 d = TauCeti.Wkp.value 2 0 := by
    rw [← h2ValueL_apply, norm_eq_zero.1 hnorm0, ← h2ValueL_apply, map_zero]
  exact sub_eq_zero.1 (TauCeti.Wkp.ext 2 hdval)

/-- **Density of `H²(Ω) ∩ H₀¹(Ω)` in `L²(Ω)`.** The `L²` values of functions in `H²(Ω)` whose
first-order part lies in `H₀¹(Ω)` form a dense subset of `L²(Ω)`. -/
theorem dense_h2_inter_h10_values (Omega : Opens ℝ) :
    Dense ((h2ValueL Omega) ''
      {u : H2Space Omega |
        TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume Omega 2}) := by
  have hdense : Dense (Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))) :=
    TauCeti.W1p0.denseRange_valueL_two
  have hsub : (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)) ''
      Set.range (TauCeti.W1p.ofTestFunctionₗ volume Omega 2) ⊆
      (h2ValueL Omega) '' {u : H2Space Omega |
        TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume Omega 2} := by
    rintro _ ⟨_, ⟨phi, rfl⟩, rfl⟩
    let uφ : H2Space Omega :=
      TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) 2 phi
    have hlower : TauCeti.Wkp.lowerOrder 1 uφ =
        (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 phi : TauCeti.W1p volume Omega 2) := by
      rw [TauCeti.Wkp.lowerOrder_ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) 1 phi]
      exact congrArg (fun f : 𝓓(Omega, ℝ) →ₗ[ℝ] TauCeti.Wkp volume Omega 2 1 ↦ f phi)
        (TauCeti.Wkp.ofTestFunctionₗ_one (mu := volume) (Omega := Omega) (p := 2))
    refine ⟨uφ, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, hlower]; exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi
    · rw [h2ValueL_apply,
        TauCeti.Wkp.value_ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2) 2 phi,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ phi]
  have hrange : Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)) ⊆
      closure ((h2ValueL Omega) '' {u : H2Space Omega |
        TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume Omega 2}) := by
    rintro _ ⟨v, rfl⟩
    have hvmem : (v : TauCeti.W1p volume Omega 2) ∈
        closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Omega 2)) := by
      rw [← TauCeti.coe_w1p0Submodule]; exact v.2
    have himg := image_closure_subset_closure_image
      (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).continuous ⟨_, hvmem, rfl⟩
    rw [TauCeti.W1p0.valueL_apply, ← TauCeti.W1p.valueL_apply]
    exact closure_mono hsub himg
  rw [dense_iff_closure_eq] at hdense ⊢
  exact Set.Subset.antisymm (Set.subset_univ _) (hdense ▸ closure_minimal hrange isClosed_closure)

end Papers.arxiv_2502_06454
