module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fraser Aidan Kelvin Sanders, "Contact
   geometry in infinite dimensions", arXiv:2512.15389, https://arxiv.org/abs/2512.15389.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2512_15389.Constructions
public import Papers.arxiv_2512_15389.HamiltonianDynamics
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Sobolev `W_2^2(ℝ)` Infrastructure and the Damped Wave Equation (Section 5.3)

This module formalizes the `W_2^2(ℝ)` Banach-space machinery and Section 5.3
(`060_Hamiltonian_dynamics.tex`, lines 207–258) of Fraser A.K. Sanders, *Contact geometry in
infinite dimensions* (`arXiv:2512.15389`), under standard Lean axioms:

- **Sobolev `W_2^2(ℝ)` infrastructure**: Continuous linear value, first-derivative, and
  second-derivative maps `W_2^2(ℝ) →L[ℝ] L²(ℝ)`, density of `W_2^2(ℝ)` in `L²(ℝ)`, global
  integration by parts `∫ q' r' = -∫ q'' r`, weak non-degeneracy of the `L²` pairing on
  `W_2^2(ℝ)`, non-vacuity via compactly supported smooth test functions, and the smooth wave
  energy functional `E(q, p) = ½ ∫ (q')² + ½ ∫ p²`.
- **Section 5.3 (The Damped Wave Equation)**: The weakly contact form `η = dz - ∫ p dq` on
  `ℝ × W_2^2(ℝ) × W_2^2(ℝ)`, its Reeb vector field `R = ∂/∂z`, smoothness and Fréchet derivative
  (with integration by parts) of `H(z, q, p) = κ z + ½ ∫ (q')² + ½ ∫ p²`, exact characterization
  of the contact Hamiltonian equation `♭(X_H) = dH - (R(H) + H) η`, non-vacuity at smooth test
  functions, and the resulting damped wave equation `∂²q/∂t² = ∂²q/∂x² - κ ∂q/∂t` along integral
  curves.
-/

public section

noncomputable section

open MeasureTheory Module Submodule TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2512_15389

/-! ### Part 1: Sobolev Space `W_2^2(ℝ)`, Density, and Integration by Parts -/

section SobolevInfrastructure

/-- The canonical Banach Sobolev space `W_2^2(ℝ)` of `L²` functions on `ℝ` with first and second
weak derivatives in `L²(ℝ)`. -/
abbrev SobolevW22 : Type :=
  Wkp (volume : Measure ℝ) (⊤ : Opens ℝ) 2 2

/-- The ambient `L²(ℝ)` Hilbert space on `(⊤ : Opens ℝ)` matching `Wkp.value`. -/
abbrev SobolevL2 : Type :=
  Lp ℝ 2 ((volume : Measure ℝ).restrict (⊤ : Opens ℝ))

private theorem restrict_top_volume :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem ae_of_ae_restrict_top {P : ℝ → Prop}
    (h : ∀ᵐ x ∂((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)), P x) :
    ∀ᵐ x ∂(volume : Measure ℝ), P x := by
  rwa [restrict_top_volume] at h

private theorem ae_restrict_top_of_ae {P : ℝ → Prop}
    (h : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)), P x := by
  rwa [restrict_top_volume]

private theorem integrable_of_integrable_restrict_top {f : ℝ → ℝ}
    (h : Integrable f ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    Integrable f (volume : Measure ℝ) := by
  rwa [restrict_top_volume] at h

private theorem setIntegral_top_eq_integral (f : ℝ → ℝ) :
    ∫ x in ((⊤ : Opens ℝ) : Set ℝ), f x = ∫ x : ℝ, f x := by
  rw [Opens.coe_top, setIntegral_univ]

/-- Continuous linear embedding `W_2^2(ℝ) →L[ℝ] L²(ℝ)` sending a Sobolev function to its `L²`
class. -/
def sobolevValL : SobolevW22 →L[ℝ] SobolevL2 :=
  Wkp.valueL 2

theorem sobolevValL_def :
    sobolevValL = Wkp.valueL (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := 2) 2 := by
  rfl

theorem sobolevValL_apply (q : SobolevW22) : sobolevValL q = Wkp.value 2 q := by
  rw [sobolevValL_def, Wkp.valueL_apply]

/-- Continuous linear first weak derivative `∂/∂x : W_2^2(ℝ) →L[ℝ] L²(ℝ)`. -/
def sobolevDeriv1L : SobolevW22 →L[ℝ] SobolevL2 :=
  W1p.gradientL.comp (Wkp.firstOrderL 1)

theorem sobolevDeriv1L_def :
    sobolevDeriv1L = W1p.gradientL.comp
      (Wkp.firstOrderL (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ)) (p := 2) 1) := by
  rfl

theorem sobolevDeriv1L_apply (q : SobolevW22) :
    sobolevDeriv1L q = W1p.gradient (Wkp.firstOrder 1 q) := by
  rw [sobolevDeriv1L_def, ContinuousLinearMap.comp_apply, Wkp.firstOrderL_apply,
    W1p.gradientL_apply]

/-- Continuous linear second weak derivative `∂²/∂x² : W_2^2(ℝ) →L[ℝ] L²(ℝ)`. -/
def sobolevDeriv2L : SobolevW22 →L[ℝ] SobolevL2 :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
      ((volume : Measure ℝ).restrict (⊤ : Opens ℝ))).comp (Wkp.iteratedGradientL 1)

theorem sobolevDeriv2L_apply_ae (q : SobolevW22) :
    ∀ᵐ x ∂(volume : Measure ℝ), sobolevDeriv2L q x = Wkp.iteratedGradient 1 q x 1 := by
  have h := ContinuousLinearMap.coeFn_compLpL (p := 2)
    (μ := (volume : Measure ℝ).restrict (⊤ : Opens ℝ))
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (Wkp.iteratedGradient 1 q)
  refine ae_of_ae_restrict_top ?_
  have hdef : sobolevDeriv2L q = ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
      ((volume : Measure ℝ).restrict (⊤ : Opens ℝ))) (Wkp.iteratedGradient 1 q) := by
    change ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
      ((volume : Measure ℝ).restrict (⊤ : Opens ℝ))) (Wkp.iteratedGradientL 1 q) = _
    rw [Wkp.iteratedGradientL_apply]
  rw [hdef]
  exact h

/-- On `SobolevL2`, the Hilbert inner product equals the global Lebesgue integral `∫ f(x) g(x) dx`.
-/
theorem sobolevL2_inner_eq_integral (f g : SobolevL2) :
    ⟪f, g⟫_ℝ = ∫ x : ℝ, f x * g x := by
  rw [L2.inner_def, setIntegral_top_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- For `f ∈ SobolevL2`, `‖f‖² = ∫ f(x)² dx`. -/
theorem sobolevL2_norm_sq_eq_integral (f : SobolevL2) :
    ‖f‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sobolevL2_inner_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- The embedding `sobolevValL : W_2^2(ℝ) →L[ℝ] L²(ℝ)` is injective. -/
theorem sobolevValL_injective : Function.Injective sobolevValL := by
  intro q₁ q₂ h
  rw [sobolevValL_apply, sobolevValL_apply] at h
  exact Wkp.ext 2 h

/-- The image of `W_2^2(ℝ)` under `sobolevValL` is dense in `L²(ℝ)`. -/
theorem sobolevValL_denseRange : DenseRange sobolevValL := by
  have h10 : DenseRange
      (W1p0.valueL (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ)) (p := 2)) :=
    W1p0.denseRange_valueL_two
  rw [denseRange_iff_closure_range]
  ext f
  simp only [Set.mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, hu⟩ := (Metric.mem_closure_iff.1
    (by rw [h10.closure_range]; exact Set.mem_univ f)) (ε / 2) (half_pos hε)
  rcases hu with ⟨⟨w, rfl⟩, hdist1⟩
  have hwmem : (w : W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) ∈
      closure (Set.range (W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2)) := by
    rw [← coe_w1p0Submodule]
    exact w.2
  have hcont : Continuous (W1p.valueL (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ))
      (p := 2)) := (W1p.valueL).continuous
  have hlim : W1p.valueL (w : W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2) ∈
      closure (Set.range (fun φ : 𝓓((⊤ : Opens ℝ), ℝ) ↦
        W1p.valueL (W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2 φ))) := by
    have hsub := image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hwmem)
    rwa [← Set.range_comp] at hsub
  obtain ⟨y, hy, hdist2⟩ := Metric.mem_closure_iff.1 hlim (ε / 2) (half_pos hε)
  rcases hy with ⟨φ, rfl⟩
  refine ⟨sobolevValL (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := 2) 2 φ), ⟨_, rfl⟩, ?_⟩
  have hval : sobolevValL (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := 2) 2 φ) =
      W1p.valueL (W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2 φ) := by
    rw [sobolevValL_apply, Wkp.value_ofTestFunctionₗ, W1p.valueL_apply,
      W1p.value_ofTestFunctionₗ]
  rw [hval]
  calc dist f (W1p.valueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ))
      ≤ dist f (W1p0.valueL w) +
          dist (W1p0.valueL w) (W1p.valueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) :=
        dist_triangle _ _ _
    _ = dist f (W1p0.valueL w) +
          dist (W1p.valueL (w : W1p volume ⊤ 2))
            (W1p.valueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
        congr 2
        rw [W1p0.valueL_apply, W1p.valueL_apply]
    _ < ε / 2 + ε / 2 := add_lt_add hdist1 hdist2
    _ = ε := add_halves ε

/-- If `f ∈ L²(ℝ)` is orthogonal to `sobolevValL q` for all `q ∈ W_2^2(ℝ)`, then `f = 0`. -/
theorem sobolevL2_eq_zero_of_forall_inner_sobolevValL_eq_zero {f : SobolevL2}
    (h : ∀ q : SobolevW22, ⟪f, sobolevValL q⟫_ℝ = 0) :
    f = 0 := by
  have hinner : ∀ g : SobolevL2, ⟪f, g⟫_ℝ = 0 := by
    have hcont : Continuous (fun g : SobolevL2 ↦ ⟪f, g⟫_ℝ) :=
      continuous_const.inner continuous_id
    exact fun g ↦ congrFun (sobolevValL_denseRange.equalizer hcont continuous_const (funext h)) g
  have hnorm : ‖f‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hinner f
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)

/-- Two elements `f, g ∈ L²(ℝ)` with equal `L²` inner product against every `q ∈ W_2^2(ℝ)` are
equal. -/
theorem sobolevL2_eq_of_forall_inner_sobolevValL_eq {f g : SobolevL2}
    (h : ∀ q : SobolevW22, ⟪f, sobolevValL q⟫_ℝ = ⟪g, sobolevValL q⟫_ℝ) :
    f = g := by
  apply sub_eq_zero.1
  apply sobolevL2_eq_zero_of_forall_inner_sobolevValL_eq_zero
  intro q
  rw [inner_sub_left, h q, sub_self]

/-- On `ℝ`, the gradient of a function equals `fderiv ℝ f x 1 = deriv f x`. -/
private theorem gradient_real_eq_fderiv_one {f : ℝ → ℝ} {x : ℝ} :
    gradient f x = fderiv ℝ f x 1 := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (y := fderiv ℝ f x) (x := (1 : ℝ))
  simpa [gradient, RCLike.inner_apply, conj_trivial] using h

private theorem fderiv_one_eq_deriv (f : ℝ → ℝ) (x : ℝ) :
    fderiv ℝ f x 1 = deriv f x :=
  rfl

private theorem gradient_real_eq_deriv {f : ℝ → ℝ} {x : ℝ} :
    gradient f x = deriv f x := by
  rw [gradient_real_eq_fderiv_one, fderiv_one_eq_deriv]

private theorem gradient_real_eq_lineDeriv {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    gradient f x = lineDeriv ℝ f x 1 := by
  rw [gradient_real_eq_fderiv_one, hf.lineDeriv_eq_fderiv]

/-- Global integration by parts on `W_2^2(ℝ)` in inner-product form:
`⟪q', r'⟫_{L²} = -⟪q'', r⟫_{L²}`. -/
theorem inner_sobolevDeriv1L_eq_neg_inner_sobolevDeriv2L (q r : SobolevW22) :
    ⟪sobolevDeriv1L q, sobolevDeriv1L r⟫_ℝ = -⟪sobolevDeriv2L q, sobolevValL r⟫_ℝ := by
  let L₁ : W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2 → ℝ :=
    fun w ↦ ⟪sobolevDeriv1L q, W1p.gradientL w⟫_ℝ
  let L₂ : W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2 → ℝ :=
    fun w ↦ -⟪sobolevDeriv2L q, W1p.valueL w⟫_ℝ
  have hcont₁ : Continuous L₁ := continuous_const.inner W1p.gradientL.continuous
  have hcont₂ : Continuous L₂ := (continuous_const.inner W1p.valueL.continuous).neg
  have hdense : DenseRange
      (W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2) :=
    W1p.denseRange_ofTestFunctionₗ_top (by simp)
  have hagree : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      L₁ (W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2 φ) =
        L₂ (W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2 φ) := by
    intro φ
    dsimp only [L₁, L₂]
    rw [sobolevL2_inner_eq_integral, sobolevL2_inner_eq_integral]
    have hweak :=
      (Wkp.hasWeakLineDerivOn_gradient_lowerOrder q).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hgrad : (W1p.gradientL (W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2 φ) :
        ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
      rw [W1p.gradientL_apply]
      filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ]
        with x hx
      rw [hx]
      exact gradient_real_eq_lineDeriv ((φ.contDiff.differentiable (by simp)) x)
    have hval : (W1p.valueL (W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2 φ) :
        ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) := by
      rw [W1p.valueL_apply]
      exact W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ
    have hlhs : ∫ x : ℝ, sobolevDeriv1L q x *
        W1p.gradientL (W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2 φ) x =
        ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • W1p.gradient (Wkp.lowerOrder 1 q) x := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad] with x hx
      rw [sobolevDeriv1L_apply, Wkp.firstOrder_one, hx, smul_eq_mul, mul_comm]
    have hrhs : ∫ x : ℝ, sobolevDeriv2L q x *
        W1p.valueL (W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2 φ) x =
        ∫ x : ℝ, (φ : ℝ → ℝ) x • Wkp.iteratedGradient 1 q x 1 := by
      refine integral_congr_ae ?_
      filter_upwards [sobolevDeriv2L_apply_ae q, hval] with x hx1 hx2
      rw [hx1, hx2, smul_eq_mul, mul_comm]
    rw [hlhs, hrhs, hweak]
  have heq := congrFun (hdense.equalizer hcont₁ hcont₂ (funext hagree)) (Wkp.firstOrder 1 r)
  dsimp only [L₁, L₂] at heq
  rw [W1p.gradientL_apply, W1p.valueL_apply, Wkp.value_firstOrder] at heq
  rw [← sobolevDeriv1L_apply, ← sobolevValL_apply] at heq
  exact heq

/-- Global integration by parts on `W_2^2(ℝ)` in integral form:
`∫ q'(x) r'(x) dx = -∫ q''(x) r(x) dx`. -/
theorem sobolevW22_ibp (q r : SobolevW22) :
    ∫ x : ℝ, sobolevDeriv1L q x * sobolevDeriv1L r x =
      -∫ x : ℝ, sobolevDeriv2L q x * sobolevValL r x := by
  rw [← sobolevL2_inner_eq_integral, ← sobolevL2_inner_eq_integral,
    inner_sobolevDeriv1L_eq_neg_inner_sobolevDeriv2L]

/-- The continuous bilinear `L²` pairing `B(q, p) = ∫_ℝ q(x) p(x) dx` on `W_2^2(ℝ)`. -/
def sobolevL2Pairing : SobolevW22 →L[ℝ] SobolevW22 →L[ℝ] ℝ :=
  ((innerSL ℝ (E := SobolevL2)).comp sobolevValL).flip.comp sobolevValL

theorem sobolevL2Pairing_apply (q p : SobolevW22) :
    sobolevL2Pairing q p = ⟪sobolevValL q, sobolevValL p⟫_ℝ := by
  change ⟪sobolevValL p, sobolevValL q⟫_ℝ = _
  exact real_inner_comm _ _

theorem sobolevL2Pairing_apply_eq_integral (q p : SobolevW22) :
    sobolevL2Pairing q p = ∫ x : ℝ, sobolevValL q x * sobolevValL p x := by
  rw [sobolevL2Pairing_apply, sobolevL2_inner_eq_integral]

/-- The `L²` pairing on `W_2^2(ℝ)` is weakly non-degenerate (and so is `-sobolevL2Pairing`). -/
theorem isNondegeneratePairing_sobolevL2Pairing :
    IsNondegeneratePairing sobolevL2Pairing where
  nondegenerate_left q hq := by
    apply sobolevValL_injective
    have h0 : ‖sobolevValL q‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have := hq q
      rwa [sobolevL2Pairing_apply] at this
    rw [map_zero]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 h0)
  nondegenerate_right p hp := by
    apply sobolevValL_injective
    have h0 : ‖sobolevValL p‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have := hp p
      rwa [sobolevL2Pairing_apply] at this
    rw [map_zero]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 h0)

theorem isNondegeneratePairing_neg_sobolevL2Pairing :
    IsNondegeneratePairing (-sobolevL2Pairing) where
  nondegenerate_left q hq :=
    isNondegeneratePairing_sobolevL2Pairing.nondegenerate_left q fun p ↦ by
      have h : -sobolevL2Pairing q p = 0 := hq p
      exact neg_eq_zero.1 h
  nondegenerate_right p hp :=
    isNondegeneratePairing_sobolevL2Pairing.nondegenerate_right p fun q ↦ by
      have h : -sobolevL2Pairing q p = 0 := hp q
      exact neg_eq_zero.1 h

/-- Non-vacuity of `W_2^2(ℝ)`: there exists a nonzero element `q ∈ W_2^2(ℝ)` coming from a
compactly supported smooth bump function. -/
theorem exists_nonzero_sobolevW22 : ∃ q : SobolevW22, q ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, by simp [Opens.coe_top]⟩
  refine ⟨Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ)) (p := 2) 2 φ,
    ?_⟩
  intro h0
  have hφ0 : φ = 0 := by
    apply Wkp.ofTestFunctionₗ_injective (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ))
      (p := 2) 2
    rw [h0, map_zero]
  have h1 : (φ : ℝ → ℝ) 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have h2 : (φ : ℝ → ℝ) 0 = 0 := by rw [hφ0]; rfl
  linarith

/-- For any compactly supported smooth test function `φ`, the second derivative of its image in
`W_2^2(ℝ)` lies in the range of `sobolevValL`. -/
theorem exists_sobolevValL_eq_sobolevDeriv2L_of_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∃ r : SobolevW22, sobolevValL r =
      sobolevDeriv2L (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ))
        (Omega := (⊤ : Opens ℝ)) (p := 2) 2 φ) := by
  have hcd1 : ContDiff ℝ ∞ (deriv (φ : ℝ → ℝ)) :=
    (φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hcd2 : ContDiff ℝ ∞ (deriv (deriv (φ : ℝ → ℝ))) :=
    (hcd1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨deriv (deriv (φ : ℝ → ℝ)), hcd2, φ.hasCompactSupport.deriv.deriv, by simp [Opens.coe_top]⟩
  refine ⟨Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ)) (p := 2) 2 ψ,
    ?_⟩
  apply MeasureTheory.Lp.ext
  have h1 : (sobolevValL (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := 2) 2 ψ) : ℝ → ℝ) =ᵐ[volume] (ψ : ℝ → ℝ) := by
    rw [sobolevValL_apply, Wkp.value_ofTestFunctionₗ,
      ← W1p.value_ofTestFunctionₗ (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ)) (p := 2) ψ]
    exact W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) ψ
  have h2 : (sobolevDeriv2L (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := 2) 2 φ) : ℝ → ℝ) =ᵐ[volume] (ψ : ℝ → ℝ) := by
    have hae1 := sobolevDeriv2L_apply_ae
      (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ)) (p := 2) 2 φ)
    have hae2 := ae_of_ae_restrict_top (iteratedGradientTestFunctionLp_apply_ae
      (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ)) (2 : ℝ≥0∞) 1 φ)
    filter_upwards [hae1, hae2] with x hx1 hx2
    rw [hx1, Wkp.iteratedGradient_ofTestFunctionₗ, hx2, iteratedGradientTestFunction_succ,
      iteratedGradientTestFunction_zero]
    have hgrad_eq : (fun y : ℝ ↦ gradient (φ : ℝ → ℝ) y) = deriv (φ : ℝ → ℝ) :=
      funext fun _ ↦ gradient_real_eq_deriv
    rw [hgrad_eq]
    rfl
  exact ae_restrict_top_of_ae (h1.trans h2.symm)

/-- Standard wave-equation elastic and kinetic energy functional
`E(q, p) = ½ ∫ (q'(x))² dx + ½ ∫ p(x)² dx` on `W_2^2(ℝ) × W_2^2(ℝ)`. -/
def waveEnergy (qp : SobolevW22 × SobolevW22) : ℝ :=
  (1 / 2 : ℝ) * ‖sobolevDeriv1L qp.1‖ ^ 2 + (1 / 2 : ℝ) * ‖sobolevValL qp.2‖ ^ 2

theorem waveEnergy_eq_integral (q p : SobolevW22) :
    waveEnergy (q, p) =
      ∫ x : ℝ, (1 / 2 : ℝ) * (sobolevDeriv1L q x) ^ 2 + (1 / 2 : ℝ) * (sobolevValL p x) ^ 2 := by
  rw [waveEnergy, sobolevL2_norm_sq_eq_integral, sobolevL2_norm_sq_eq_integral]
  have h1 : Integrable (fun x : ℝ ↦ (sobolevDeriv1L q x) ^ 2) volume := by
    refine integrable_of_integrable_restrict_top ?_
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (sobolevDeriv1L q)).integrable_sq
  have h2 : Integrable (fun x : ℝ ↦ (sobolevValL p x) ^ 2) volume := by
    refine integrable_of_integrable_restrict_top ?_
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (sobolevValL p)).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul _) (h2.const_mul _)]

theorem contDiff_waveEnergy : ContDiff ℝ ∞ waveEnergy := by
  have h1 : ContDiff ℝ ∞ (fun qp : SobolevW22 × SobolevW22 ↦
      (1 / 2 : ℝ) * ‖sobolevDeriv1L qp.1‖ ^ 2) := by
    have : (fun qp : SobolevW22 × SobolevW22 ↦ (1 / 2 : ℝ) * ‖sobolevDeriv1L qp.1‖ ^ 2) =
        fun qp ↦ (1 / 2 : ℝ) * ⟪sobolevDeriv1L qp.1, sobolevDeriv1L qp.1⟫_ℝ := by
      funext qp; rw [real_inner_self_eq_norm_sq]
    rw [this]
    exact contDiff_const.mul
      ((sobolevDeriv1L.contDiff.comp contDiff_fst).inner ℝ
        (sobolevDeriv1L.contDiff.comp contDiff_fst))
  have h2 : ContDiff ℝ ∞ (fun qp : SobolevW22 × SobolevW22 ↦
      (1 / 2 : ℝ) * ‖sobolevValL qp.2‖ ^ 2) := by
    have : (fun qp : SobolevW22 × SobolevW22 ↦ (1 / 2 : ℝ) * ‖sobolevValL qp.2‖ ^ 2) =
        fun qp ↦ (1 / 2 : ℝ) * ⟪sobolevValL qp.2, sobolevValL qp.2⟫_ℝ := by
      funext qp; rw [real_inner_self_eq_norm_sq]
    rw [this]
    exact contDiff_const.mul
      ((sobolevValL.contDiff.comp contDiff_snd).inner ℝ
        (sobolevValL.contDiff.comp contDiff_snd))
  exact h1.add h2

theorem hasFDerivAt_waveEnergy (q p : SobolevW22) :
    HasFDerivAt waveEnergy
      ((innerSL ℝ (sobolevDeriv1L q)).comp
          (sobolevDeriv1L.comp (ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22)) +
        (innerSL ℝ (sobolevValL p)).comp
          (sobolevValL.comp (ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22)))
      (q, p) := by
  have h1 : HasFDerivAt
      (fun qp : SobolevW22 × SobolevW22 ↦ (1 / 2 : ℝ) * ‖sobolevDeriv1L qp.1‖ ^ 2)
      ((innerSL ℝ (sobolevDeriv1L q)).comp
        (sobolevDeriv1L.comp (ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22)))
      (q, p) := by
    have hf : HasFDerivAt (fun qp : SobolevW22 × SobolevW22 ↦ sobolevDeriv1L qp.1)
        (sobolevDeriv1L.comp (ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22)) (q, p) :=
      (sobolevDeriv1L.comp (ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22)).hasFDerivAt
    have hfun : (fun qp : SobolevW22 × SobolevW22 ↦ (1 / 2 : ℝ) * ‖sobolevDeriv1L qp.1‖ ^ 2) =
        fun qp ↦ (1 / 2 : ℝ) * ⟪sobolevDeriv1L qp.1, sobolevDeriv1L qp.1⟫_ℝ := by
      funext qp; rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    have hraw := (hf.inner ℝ hf).const_mul (1 / 2 : ℝ)
    have hclm : ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (sobolevDeriv1L q, sobolevDeriv1L q)).comp
          ((sobolevDeriv1L.comp (ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22)).prod
            (sobolevDeriv1L.comp (ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22)))) =
        (innerSL ℝ (sobolevDeriv1L q)).comp
          (sobolevDeriv1L.comp (ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dq, dp⟩
      change (1 / 2 : ℝ) * (⟪sobolevDeriv1L q, sobolevDeriv1L dq⟫_ℝ +
          ⟪sobolevDeriv1L dq, sobolevDeriv1L q⟫_ℝ) = ⟪sobolevDeriv1L q, sobolevDeriv1L dq⟫_ℝ
      rw [real_inner_comm (sobolevDeriv1L dq)]
      ring
    exact hclm ▸ hraw
  have h2 : HasFDerivAt
      (fun qp : SobolevW22 × SobolevW22 ↦ (1 / 2 : ℝ) * ‖sobolevValL qp.2‖ ^ 2)
      ((innerSL ℝ (sobolevValL p)).comp
        (sobolevValL.comp (ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22)))
      (q, p) := by
    have hf : HasFDerivAt (fun qp : SobolevW22 × SobolevW22 ↦ sobolevValL qp.2)
        (sobolevValL.comp (ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22)) (q, p) :=
      (sobolevValL.comp (ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22)).hasFDerivAt
    have hfun : (fun qp : SobolevW22 × SobolevW22 ↦ (1 / 2 : ℝ) * ‖sobolevValL qp.2‖ ^ 2) =
        fun qp ↦ (1 / 2 : ℝ) * ⟪sobolevValL qp.2, sobolevValL qp.2⟫_ℝ := by
      funext qp; rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    have hraw := (hf.inner ℝ hf).const_mul (1 / 2 : ℝ)
    have hclm : ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (sobolevValL p, sobolevValL p)).comp
          ((sobolevValL.comp (ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22)).prod
            (sobolevValL.comp (ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22)))) =
        (innerSL ℝ (sobolevValL p)).comp
          (sobolevValL.comp (ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dq, dp⟩
      change (1 / 2 : ℝ) * (⟪sobolevValL p, sobolevValL dp⟫_ℝ +
          ⟪sobolevValL dp, sobolevValL p⟫_ℝ) = ⟪sobolevValL p, sobolevValL dp⟫_ℝ
      rw [real_inner_comm (sobolevValL dp)]
      ring
    exact hclm ▸ hraw
  exact h1.add h2

theorem fderiv_waveEnergy_apply (q p dq dp : SobolevW22) :
    fderiv ℝ waveEnergy (q, p) (dq, dp) =
      ⟪sobolevDeriv1L q, sobolevDeriv1L dq⟫_ℝ + ⟪sobolevValL p, sobolevValL dp⟫_ℝ := by
  rw [(hasFDerivAt_waveEnergy q p).fderiv]
  simp [innerSL_apply_apply]

theorem fderiv_waveEnergy_apply_ibp (q p dq dp : SobolevW22) :
    fderiv ℝ waveEnergy (q, p) (dq, dp) =
      -⟪sobolevDeriv2L q, sobolevValL dq⟫_ℝ + ⟪sobolevValL p, sobolevValL dp⟫_ℝ := by
  rw [fderiv_waveEnergy_apply, inner_sobolevDeriv1L_eq_neg_inner_sobolevDeriv2L]

end SobolevInfrastructure

/-! ### Part 2: Section 5.3 — The Damped Wave Equation -/

section DampedWaveEquation

/-- Extended phase space `ℝ × W_2^2(ℝ) × W_2^2(ℝ)` for the damped wave equation, with coordinates
`(z, q, p)`. -/
abbrev DampedWaveSpace : Type :=
  ℝ × SobolevW22 × SobolevW22

/-- Section 5.3: The canonical contact 1-form `η_{(z, q, p)}(ẑ, q̂, p̂) = ẑ - ∫_ℝ p q̂ dx` on
`ℝ × W_2^2(ℝ) × W_2^2(ℝ)`. -/
def dampedWaveContactForm : SmoothForm 𝓘(ℝ, DampedWaveSpace) DampedWaveSpace ℝ 1 :=
  modelPairingContactForm (-sobolevL2Pairing)

theorem dampedWaveContactForm_apply (x : DampedWaveSpace)
    (v : TangentSpace 𝓘(ℝ, DampedWaveSpace) x) :
    dampedWaveContactForm.1 x ![v] =
      (NormedSpace.fromTangentSpace x v).1 -
        ⟪sobolevValL x.2.2, sobolevValL (NormedSpace.fromTangentSpace x v).2.1⟫_ℝ := by
  rw [dampedWaveContactForm, modelPairingContactForm_apply]
  change (NormedSpace.fromTangentSpace x v).1 +
      -(sobolevL2Pairing (NormedSpace.fromTangentSpace x v).2.1 x.2.2) = _
  rw [sobolevL2Pairing_apply, real_inner_comm, sub_eq_add_neg]

theorem dampedWaveContactForm_apply_eq_integral (x : DampedWaveSpace)
    (v : TangentSpace 𝓘(ℝ, DampedWaveSpace) x) :
    dampedWaveContactForm.1 x ![v] =
      (NormedSpace.fromTangentSpace x v).1 -
        ∫ y : ℝ, sobolevValL x.2.2 y * sobolevValL (NormedSpace.fromTangentSpace x v).2.1 y := by
  rw [dampedWaveContactForm_apply, sobolevL2_inner_eq_integral]

/-- Exterior derivative `dη((ẑ, q̂, p̂), (z̃, q̃, p̃)) = ⟪q̂, p̃⟫_{L²} - ⟪p̂, q̃⟫_{L²}`. -/
theorem eval₂_mextDerivₗ_dampedWaveContactForm (x : DampedWaveSpace)
    (v w : TangentSpace 𝓘(ℝ, DampedWaveSpace) x) :
    (mextDerivₗ 𝓘(ℝ, DampedWaveSpace) 1 dampedWaveContactForm).eval₂ x v w =
      ⟪sobolevValL (NormedSpace.fromTangentSpace x v).2.1,
        sobolevValL (NormedSpace.fromTangentSpace x w).2.2⟫_ℝ -
      ⟪sobolevValL (NormedSpace.fromTangentSpace x v).2.2,
        sobolevValL (NormedSpace.fromTangentSpace x w).2.1⟫_ℝ := by
  rw [dampedWaveContactForm, eval₂_mextDerivₗ_modelPairingContactForm]
  change -(sobolevL2Pairing (NormedSpace.fromTangentSpace x w).2.1
      (NormedSpace.fromTangentSpace x v).2.2) -
      -(sobolevL2Pairing (NormedSpace.fromTangentSpace x v).2.1
        (NormedSpace.fromTangentSpace x w).2.2) = _
  rw [sobolevL2Pairing_apply, sobolevL2Pairing_apply,
    real_inner_comm (sobolevValL (NormedSpace.fromTangentSpace x w).2.1)]
  ring

/-- Section 5.3: `dampedWaveContactForm` is a weakly contact form on `ℝ × W_2^2(ℝ) × W_2^2(ℝ)`. -/
theorem isWeaklyContactForm_dampedWaveContactForm :
    IsWeaklyContactForm dampedWaveContactForm :=
  isWeaklyContactForm_modelPairingContactForm isNondegeneratePairing_neg_sobolevL2Pairing

/-- The Reeb vector field `R = ∂/∂z = (1, 0, 0)` of `dampedWaveContactForm`. -/
def dampedWaveReeb (x : DampedWaveSpace) : TangentSpace 𝓘(ℝ, DampedWaveSpace) x :=
  (NormedSpace.fromTangentSpace x).symm (1, 0, 0)

theorem dampedWaveReeb_eq_reebVectorField :
    dampedWaveReeb = reebVectorField dampedWaveContactForm := by
  funext x
  exact (isWeaklyContactForm_dampedWaveContactForm.eq_reebVectorField_iff).2 ⟨by
    rw [dampedWaveContactForm_apply]
    simp [dampedWaveReeb], fun w ↦ by
    rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply,
      eval₂_mextDerivₗ_dampedWaveContactForm]
    simp [dampedWaveReeb]⟩

/-- Section 5.3: The damped wave Hamiltonian
`H(z, q, p) = κ z + ½ ∫_ℝ (q')² dx + ½ ∫_ℝ p² dx`. -/
def dampedWaveHamiltonian (κ : ℝ) (x : DampedWaveSpace) : ℝ :=
  κ * x.1 + waveEnergy x.2

theorem dampedWaveHamiltonian_eq_integral (κ : ℝ) (z : ℝ) (q p : SobolevW22) :
    dampedWaveHamiltonian κ (z, q, p) =
      κ * z + ∫ x : ℝ, (1 / 2 : ℝ) * (sobolevDeriv1L q x) ^ 2 +
        (1 / 2 : ℝ) * (sobolevValL p x) ^ 2 := by
  rw [dampedWaveHamiltonian, waveEnergy_eq_integral]

theorem contDiff_dampedWaveHamiltonian (κ : ℝ) :
    ContDiff ℝ ∞ (dampedWaveHamiltonian κ) :=
  (contDiff_const.mul contDiff_fst).add (contDiff_waveEnergy.comp contDiff_snd)

theorem fderiv_dampedWaveHamiltonian (κ : ℝ) (x v : DampedWaveSpace) :
    fderiv ℝ (dampedWaveHamiltonian κ) x v =
      κ * v.1 + ⟪sobolevDeriv1L x.2.1, sobolevDeriv1L v.2.1⟫_ℝ +
        ⟪sobolevValL x.2.2, sobolevValL v.2.2⟫_ℝ := by
  have h1 : HasFDerivAt (fun w : DampedWaveSpace ↦ κ * w.1)
      (κ • ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22)) x := by
    simpa [smul_eq_mul] using
      (ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22)).hasFDerivAt.const_mul κ
  have h2 : HasFDerivAt (fun w : DampedWaveSpace ↦ waveEnergy w.2)
      ((fderiv ℝ waveEnergy x.2).comp (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22))) x :=
    (contDiff_waveEnergy.differentiable (by simp) x.2).hasFDerivAt.comp x
      (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)).hasFDerivAt
  have hsum : HasFDerivAt (dampedWaveHamiltonian κ)
      (κ • ContinuousLinearMap.fst ℝ ℝ (SobolevW22 × SobolevW22) +
        (fderiv ℝ waveEnergy x.2).comp (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))
      x := h1.add h2
  rw [hsum.fderiv]
  change κ * v.1 + fderiv ℝ waveEnergy x.2 v.2 = _
  rw [fderiv_waveEnergy_apply, add_assoc]

/-- Section 5.3 (IBP form of `dH`):
`dH_{(z, q, p)}(ẑ, q̂, p̂) = κ ẑ - ⟪q'', q̂⟫_{L²} + ⟪p, p̂⟫_{L²}`. -/
theorem fderiv_dampedWaveHamiltonian_ibp (κ : ℝ) (x v : DampedWaveSpace) :
    fderiv ℝ (dampedWaveHamiltonian κ) x v =
      κ * v.1 - ⟪sobolevDeriv2L x.2.1, sobolevValL v.2.1⟫_ℝ +
        ⟪sobolevValL x.2.2, sobolevValL v.2.2⟫_ℝ := by
  rw [fderiv_dampedWaveHamiltonian, inner_sobolevDeriv1L_eq_neg_inner_sobolevDeriv2L]
  ring

/-- `R(H) = ∂H/∂z = κ`. -/
theorem mvfderiv_dampedWaveHamiltonian_reeb (κ : ℝ) (x : DampedWaveSpace) :
    mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) x (dampedWaveReeb x) = κ := by
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ (dampedWaveHamiltonian κ) x (1, 0, 0) = κ
  rw [fderiv_dampedWaveHamiltonian]
  simp

/-- Section 5.3: Pointwise characterization of the contact Hamiltonian flat equation
`♭(X_H) = dH - (R(H) + H) η` for the damped wave equation. -/
theorem dampedWave_contactFlat_eq_iff (κ : ℝ) (x : DampedWaveSpace)
    (v : TangentSpace 𝓘(ℝ, DampedWaveSpace) x) :
    dampedWaveContactForm.contactFlat x v =
        mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) x -
          (mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) x
              (reebVectorField dampedWaveContactForm x) +
            dampedWaveHamiltonian κ x) •
            SmoothForm.degreeOneEquiv dampedWaveContactForm x ↔
      dampedWaveContactForm.1 x ![v] = -dampedWaveHamiltonian κ x ∧
      (NormedSpace.fromTangentSpace x v).2.1 = x.2.2 ∧
      sobolevValL (NormedSpace.fromTangentSpace x v).2.2 =
        sobolevDeriv2L x.2.1 - κ • sobolevValL x.2.2 := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := DampedWaveSpace) x
  let v' : DampedWaveSpace := e v
  rw [← dampedWaveReeb_eq_reebVectorField, mvfderiv_dampedWaveHamiltonian_reeb]
  have hLHS : ∀ w : DampedWaveSpace,
      dampedWaveContactForm.contactFlat x v (e.symm w) =
        dampedWaveContactForm.1 x ![v] * w.1 +
          ⟪-sobolevValL v'.2.2 - dampedWaveContactForm.1 x ![v] • sobolevValL x.2.2,
            sobolevValL w.2.1⟫_ℝ +
          ⟪sobolevValL v'.2.1, sobolevValL w.2.2⟫_ℝ := by
    intro w
    rw [SmoothForm.contactFlat_apply, ← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply,
      eval₂_mextDerivₗ_dampedWaveContactForm, dampedWaveContactForm_apply x (e.symm w)]
    simp only [e, v', ContinuousLinearEquiv.apply_symm_apply, inner_sub_left, inner_neg_left,
      real_inner_smul_left]
    ring
  have hRHS : ∀ w : DampedWaveSpace,
      (mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) x -
        (κ + dampedWaveHamiltonian κ x) •
          SmoothForm.degreeOneEquiv dampedWaveContactForm x) (e.symm w) =
        (-dampedWaveHamiltonian κ x) * w.1 +
          ⟪-sobolevDeriv2L x.2.1 + (κ + dampedWaveHamiltonian κ x) • sobolevValL x.2.2,
            sobolevValL w.2.1⟫_ℝ +
          ⟪sobolevValL x.2.2, sobolevValL w.2.2⟫_ℝ := by
    intro w
    change mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) x (e.symm w) -
        (κ + dampedWaveHamiltonian κ x) *
          SmoothForm.degreeOneEquiv dampedWaveContactForm x (e.symm w) = _
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec, dampedWaveContactForm_apply, mvfderiv_eq_fderiv]
    change fderiv ℝ (dampedWaveHamiltonian κ) x w -
        (κ + dampedWaveHamiltonian κ x) * (w.1 - ⟪sobolevValL x.2.2, sobolevValL w.2.1⟫_ℝ) = _
    rw [fderiv_dampedWaveHamiltonian_ibp, inner_add_left, inner_neg_left, real_inner_smul_left]
    ring
  constructor
  · intro heq
    have hpt : ∀ w : DampedWaveSpace,
        dampedWaveContactForm.1 x ![v] * w.1 +
          ⟪-sobolevValL v'.2.2 - dampedWaveContactForm.1 x ![v] • sobolevValL x.2.2,
            sobolevValL w.2.1⟫_ℝ +
          ⟪sobolevValL v'.2.1, sobolevValL w.2.2⟫_ℝ =
        (-dampedWaveHamiltonian κ x) * w.1 +
          ⟪-sobolevDeriv2L x.2.1 + (κ + dampedWaveHamiltonian κ x) • sobolevValL x.2.2,
            sobolevValL w.2.1⟫_ℝ +
          ⟪sobolevValL x.2.2, sobolevValL w.2.2⟫_ℝ := fun w ↦ by
      rw [← hLHS w, ← hRHS w, heq]
    have hη : dampedWaveContactForm.1 x ![v] = -dampedWaveHamiltonian κ x := by
      simpa using hpt (1, 0, 0)
    have hqhat : v'.2.1 = x.2.2 := by
      apply sobolevValL_injective
      apply sobolevL2_eq_of_forall_inner_sobolevValL_eq
      intro w₂
      simpa using hpt (0, 0, w₂)
    have hphat : sobolevValL v'.2.2 = sobolevDeriv2L x.2.1 - κ • sobolevValL x.2.2 := by
      have hneg : -sobolevValL v'.2.2 - (-dampedWaveHamiltonian κ x) • sobolevValL x.2.2 =
          -sobolevDeriv2L x.2.1 + (κ + dampedWaveHamiltonian κ x) • sobolevValL x.2.2 := by
        apply sobolevL2_eq_of_forall_inner_sobolevValL_eq
        intro w₁
        have h1 := hpt (0, w₁, 0)
        simpa [hη] using h1
      rw [add_smul, neg_smul, sub_neg_eq_add] at hneg
      have h2 : -sobolevValL v'.2.2 = -sobolevDeriv2L x.2.1 + κ • sobolevValL x.2.2 := by
        have h3 := congrArg (fun u ↦ u - dampedWaveHamiltonian κ x • sobolevValL x.2.2) hneg
        have hL : -sobolevValL v'.2.2 + dampedWaveHamiltonian κ x • sobolevValL x.2.2 -
            dampedWaveHamiltonian κ x • sobolevValL x.2.2 = -sobolevValL v'.2.2 := by abel
        have hR : -sobolevDeriv2L x.2.1 +
            (κ • sobolevValL x.2.2 + dampedWaveHamiltonian κ x • sobolevValL x.2.2) -
            dampedWaveHamiltonian κ x • sobolevValL x.2.2 =
            -sobolevDeriv2L x.2.1 + κ • sobolevValL x.2.2 := by abel
        rw [hL, hR] at h3
        exact h3
      calc sobolevValL v'.2.2 = -(-sobolevValL v'.2.2) := (neg_neg _).symm
        _ = -(-sobolevDeriv2L x.2.1 + κ • sobolevValL x.2.2) := by rw [h2]
        _ = sobolevDeriv2L x.2.1 - κ • sobolevValL x.2.2 := by abel
    exact ⟨hη, hqhat, hphat⟩
  · rintro ⟨hη, hqhat, hphat⟩
    have hvec : -(sobolevDeriv2L x.2.1 - κ • sobolevValL x.2.2) -
        (-dampedWaveHamiltonian κ x) • sobolevValL x.2.2 =
        -sobolevDeriv2L x.2.1 + (κ + dampedWaveHamiltonian κ x) • sobolevValL x.2.2 := by
      rw [add_smul, neg_smul]
      abel
    apply ContinuousLinearMap.ext
    intro u
    calc dampedWaveContactForm.contactFlat x v u
        = dampedWaveContactForm.contactFlat x v (e.symm (e u)) :=
            congrArg _ (e.symm_apply_apply u).symm
      _ = dampedWaveContactForm.1 x ![v] * (e u).1 +
            ⟪-sobolevValL v'.2.2 - dampedWaveContactForm.1 x ![v] • sobolevValL x.2.2,
              sobolevValL (e u).2.1⟫_ℝ +
            ⟪sobolevValL v'.2.1, sobolevValL (e u).2.2⟫_ℝ := hLHS (e u)
      _ = (-dampedWaveHamiltonian κ x) * (e u).1 +
            ⟪-sobolevDeriv2L x.2.1 + (κ + dampedWaveHamiltonian κ x) • sobolevValL x.2.2,
              sobolevValL (e u).2.1⟫_ℝ +
            ⟪sobolevValL x.2.2, sobolevValL (e u).2.2⟫_ℝ := by
            rw [hη, show v'.2.1 = x.2.2 from hqhat,
              show sobolevValL v'.2.2 = sobolevDeriv2L x.2.1 - κ • sobolevValL x.2.2 from hphat,
              hvec]
      _ = (mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) x -
            (κ + dampedWaveHamiltonian κ x) •
              SmoothForm.degreeOneEquiv dampedWaveContactForm x) (e.symm (e u)) :=
            (hRHS (e u)).symm
      _ = (mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) x -
            (κ + dampedWaveHamiltonian κ x) •
              SmoothForm.degreeOneEquiv dampedWaveContactForm x) u :=
            congrArg _ (e.symm_apply_apply u)

/-- Section 5.3 (Non-vacuity): At every state `(z, q, p)` where `q` is a compactly supported smooth
test function in `W_2^2(ℝ)`, there exists a tangent vector `X_H` satisfying the contact Hamiltonian
flat equation. -/
theorem dampedWave_exists_hamiltonianVector_of_testFunction (κ z : ℝ)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (p : SobolevW22) :
    let q : SobolevW22 :=
      Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ)) (p := 2) 2 φ
    let x : DampedWaveSpace := (z, q, p)
    ∃ v : TangentSpace 𝓘(ℝ, DampedWaveSpace) x,
      dampedWaveContactForm.contactFlat x v =
        mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) x -
          (mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) x
              (reebVectorField dampedWaveContactForm x) +
            dampedWaveHamiltonian κ x) •
            SmoothForm.degreeOneEquiv dampedWaveContactForm x := by
  intro q x
  obtain ⟨r, hr⟩ := exists_sobolevValL_eq_sobolevDeriv2L_of_testFunction φ
  let pHat : SobolevW22 := r - κ • p
  let zHat : ℝ := -dampedWaveHamiltonian κ x + ⟪sobolevValL p, sobolevValL p⟫_ℝ
  refine ⟨(NormedSpace.fromTangentSpace x).symm (zHat, p, pHat), ?_⟩
  rw [dampedWave_contactFlat_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [dampedWaveContactForm_apply, ContinuousLinearEquiv.apply_symm_apply]
    change zHat - ⟪sobolevValL p, sobolevValL p⟫_ℝ = -dampedWaveHamiltonian κ x
    dsimp only [zHat]
    ring
  · rw [ContinuousLinearEquiv.apply_symm_apply]
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    change sobolevValL (r - κ • p) = sobolevDeriv2L q - κ • sobolevValL p
    rw [map_sub, map_smul, hr]

/-- Section 5.3 (Damped Wave Equation along Integral Curves): If `γ(t) = (z(t), q(t), p(t))` is an
integral curve of the contact Hamiltonian equation for `dampedWaveHamiltonian κ`, then `q(t)`
satisfies the damped wave equation `∂²q/∂t² = ∂²q/∂x² - κ ∂q/∂t` in `L²(ℝ)`. -/
theorem dampedWave_integral_curve_pde (κ : ℝ) (γ : ℝ → DampedWaveSpace)
    (X : (x : DampedWaveSpace) → TangentSpace 𝓘(ℝ, DampedWaveSpace) x)
    (hX : ∀ t : ℝ,
      dampedWaveContactForm.contactFlat (γ t) (X (γ t)) =
        mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) (γ t) -
          (mvfderiv 𝓘(ℝ, DampedWaveSpace) (dampedWaveHamiltonian κ) (γ t)
              (reebVectorField dampedWaveContactForm (γ t)) +
            dampedWaveHamiltonian κ (γ t)) •
            SmoothForm.degreeOneEquiv dampedWaveContactForm (γ t))
    (hγ : ∀ t : ℝ, HasDerivAt γ (NormedSpace.fromTangentSpace (γ t) (X (γ t))) t)
    (t : ℝ) :
    HasDerivAt (fun s ↦ sobolevValL (γ s).2.1) (sobolevValL (γ t).2.2) t ∧
    HasDerivAt (fun s ↦ deriv (fun u ↦ sobolevValL (γ u).2.1) s)
      (sobolevDeriv2L (γ t).2.1 - κ • deriv (fun u ↦ sobolevValL (γ u).2.1) t) t := by
  have hcomp : ∀ s : ℝ,
      (NormedSpace.fromTangentSpace (γ s) (X (γ s))).2.1 = (γ s).2.2 ∧
      sobolevValL (NormedSpace.fromTangentSpace (γ s) (X (γ s))).2.2 =
        sobolevDeriv2L (γ s).2.1 - κ • sobolevValL (γ s).2.2 := fun s ↦ by
    have h := (dampedWave_contactFlat_eq_iff κ (γ s) (X (γ s))).1 (hX s)
    exact ⟨h.2.1, h.2.2⟩
  have hq : ∀ s : ℝ, HasDerivAt (fun u ↦ sobolevValL (γ u).2.1) (sobolevValL (γ s).2.2) s := by
    intro s
    have h1 := ((sobolevValL.comp
      ((ContinuousLinearMap.fst ℝ SobolevW22 SobolevW22).comp
        (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))).hasFDerivAt.comp_hasDerivAt s
          (hγ s))
    have h2 : HasDerivAt (fun u ↦ sobolevValL (γ u).2.1)
        (sobolevValL (NormedSpace.fromTangentSpace (γ s) (X (γ s))).2.1) s := h1
    rwa [(hcomp s).1] at h2
  have hp : HasDerivAt (fun s ↦ sobolevValL (γ s).2.2)
      (sobolevDeriv2L (γ t).2.1 - κ • sobolevValL (γ t).2.2) t := by
    have h1 := ((sobolevValL.comp
      ((ContinuousLinearMap.snd ℝ SobolevW22 SobolevW22).comp
        (ContinuousLinearMap.snd ℝ ℝ (SobolevW22 × SobolevW22)))).hasFDerivAt.comp_hasDerivAt t
          (hγ t))
    have h2 : HasDerivAt (fun s ↦ sobolevValL (γ s).2.2)
        (sobolevValL (NormedSpace.fromTangentSpace (γ t) (X (γ t))).2.2) t := h1
    rwa [(hcomp t).2] at h2
  have hderiv_eq : (fun s ↦ deriv (fun u ↦ sobolevValL (γ u).2.1) s) =
      fun s ↦ sobolevValL (γ s).2.2 := funext fun s ↦ (hq s).deriv
  refine ⟨hq t, ?_⟩
  rw [hderiv_eq, (hq t).deriv]
  exact hp

end DampedWaveEquation

end Papers.arxiv_2512_15389
