module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PoincareQuotient.Basic
public import Papers.arxiv_2503_23516.Potentials

/-!
# Sobolev Weak Pairings, `L^p` Operators, and Free-Energy Functional

This module formalizes the $H^1(\Omega)$ / $W^{1,2}(\Omega, \mu)$ weak-pairing framework, the
Sobolev free-energy functional `freeEnergyW1p`, continuous $L^p$ / $L^\infty$ bilinear
multiplication operators, integral differentiation along $L^1$-differentiable curves, and
nonlinear $L^\infty$ / `Integrable` closure for the Gompper--Schick--Zschocke model, built over
`PaperLib.Analysis.Sobolev.PoincareQuotient.Basic` and `Papers.«arxiv-2503.23516».Potentials`:

1. **Sobolev $L^2(\Omega)$ pairings and $H^1(\Omega)$ free energy**:
   `l2Inner`, `l2GradInner`, constant-function pairing rules (`l2Inner_const_left`,
   `l2Inner_const_right`, `l2GradInner_const_left`, `l2GradInner_const_right`), and
   `freeEnergyW1p`.
2. **Continuous $L^p$ / $L^\infty$ bilinear operators and nonlinear integrability**:
   `mulInfL`, `mulInfOneL`, `innerTwoOneL`, `valToL1L`, `l1IntegralL`, `valInfL`, derivative
   lifting `hasDerivAt_setIntegral_l1` / `hasDerivAt_setIntegral_of_ae_l1`, `MemLp` closure for
   `f0`, `f0Deriv`, `f0Secant`, `gCoeff`, `gCoeffDeriv`, and `Integrable` lemmas for all weak
   and discrete nonlinear terms.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Sobolev `L²` value pairings (`l2Inner`)**: `l2Inner`, `l2Inner_def`, `l2Inner_eq_inner`,
  `l2Inner_comm`, `l2Inner_self_eq_norm_sq`, `l2Inner_self_nonneg`, `l2Inner_zero_left`,
  `l2Inner_zero_right`, `l2Inner_add_left`, `l2Inner_add_right`, `l2Inner_sub_left`,
  `l2Inner_sub_right`, `l2Inner_neg_left`, `l2Inner_neg_right`, `l2Inner_smul_left`,
  `l2Inner_smul_right`, `abs_l2Inner_le`, `l2Inner_const_left`, `l2Inner_const_right`.
- **Sobolev `L²` gradient pairings (`l2GradInner`)**: `l2GradInner`, `l2GradInner_def`,
  `l2GradInner_eq_inner`, `l2GradInner_comm`, `l2GradInner_self_eq_norm_sq`,
  `l2GradInner_self_nonneg`, `l2GradInner_zero_left`, `l2GradInner_zero_right`,
  `l2GradInner_add_left`, `l2GradInner_add_right`, `l2GradInner_sub_left`,
  `l2GradInner_sub_right`, `l2GradInner_neg_left`, `l2GradInner_neg_right`,
  `l2GradInner_smul_left`, `l2GradInner_smul_right`, `abs_l2GradInner_le`,
  `l2GradInner_const_left`, `l2GradInner_const_right`.
- **`W^{1,2}` free-energy functional (`freeEnergyW1p`)**: `freeEnergyW1p`, `freeEnergyW1p_def`,
  `freeEnergyW1p_nonneg`.
- **Continuous `L^p` / `L^∞` operators & integral calculus**: `mulInfL`, `coeFn_mulInfL_ae`,
  `mulInfL_comm`, `mulInfL_assoc`, `mulInfOneL`, `coeFn_mulInfOneL_ae`, `valToL1L`,
  `coeFn_valToL1L_ae`, `l1IntegralL`, `l1IntegralL_def`, `l1IntegralL_apply`,
  `hasDerivAt_setIntegral_l1`, `hasDerivAt_setIntegral_of_ae_l1`, `innerTwoOneL`,
  `coeFn_innerTwoOneL_ae`, `innerTwoOneL_comm`, `valInfL`, `valInfL_apply`, `coeFn_valInfL_ae`.
- **Nonlinear `L^∞` and `Integrable` closure**: `memLp_top_pow`, `memLp_top_f0`,
  `memLp_top_f0Deriv`, `memLp_top_f0Secant`, `memLp_top_gCoeff`, `memLp_top_gCoeffDeriv`,
  `integrable_gCoeff_mul_norm_gradient_sq`, `integrable_gCoeff_mul_inner_gradient`,
  `integrable_gCoeffDeriv_mul_norm_gradient_sq_mul`, `integrable_f0_value`,
  `integrable_f0Deriv_value_mul`, `integrable_f0Secant_value_mul`, `integrable_energyDensity_w1p`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 3 (`\label{sec:num-scheme}`, lines 283--325)**: `l2Inner`, `l2GradInner`,
  `freeEnergyW1p`, and the `L^p` / `L^\infty` integrability calculus supporting Sections 3.1--3.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2503_23516

/-! ### Sobolev `L²` pairings and `H¹` free energy -/

section SobolevPairings

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}

/-- Standard `L²(Ω)` pairing `(u, v) = ∫_Ω u v dμ` of two `W^{1,2}(Ω, μ)` functions. -/
def l2Inner (u v : W1p mu Omega 2) : ℝ :=
  ∫ x in (Omega : Set F), W1p.value u x * W1p.value v x ∂mu

/-- Definitional unfolding of `l2Inner`. -/
theorem l2Inner_def (u v : W1p mu Omega 2) :
    l2Inner u v = ∫ x in (Omega : Set F), W1p.value u x * W1p.value v x ∂mu :=
  rfl

/-- `l2Inner u v` equals the Hilbert inner product `⟪W1p.value u, W1p.value v⟫_ℝ`. -/
theorem l2Inner_eq_inner (u v : W1p mu Omega 2) :
    l2Inner u v = ⟪W1p.value u, W1p.value v⟫_ℝ :=
  (W1p.inner_value_eq_setIntegral u v).symm

/-- Symmetry of `l2Inner`. -/
theorem l2Inner_comm (u v : W1p mu Omega 2) : l2Inner u v = l2Inner v u := by
  rw [l2Inner_eq_inner, real_inner_comm, ← l2Inner_eq_inner]

/-- Self-pairing `l2Inner u u = ‖W1p.value u‖ ^ 2`. -/
theorem l2Inner_self_eq_norm_sq (u : W1p mu Omega 2) :
    l2Inner u u = ‖W1p.value u‖ ^ 2 := by
  rw [l2Inner_eq_inner, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `l2Inner u u`. -/
theorem l2Inner_self_nonneg (u : W1p mu Omega 2) : 0 ≤ l2Inner u u := by
  rw [l2Inner_self_eq_norm_sq]
  exact sq_nonneg _

@[simp]
theorem l2Inner_zero_left (v : W1p mu Omega 2) : l2Inner (0 : W1p mu Omega 2) v = 0 := by
  rw [l2Inner_eq_inner, ← W1p.valueL_apply, map_zero, inner_zero_left]

@[simp]
theorem l2Inner_zero_right (u : W1p mu Omega 2) : l2Inner u (0 : W1p mu Omega 2) = 0 := by
  rw [l2Inner_comm, l2Inner_zero_left]

/-- Additivity of `l2Inner` in the left argument. -/
theorem l2Inner_add_left (u₁ u₂ v : W1p mu Omega 2) :
    l2Inner (u₁ + u₂) v = l2Inner u₁ v + l2Inner u₂ v := by
  simp only [l2Inner_eq_inner, ← W1p.valueL_apply, map_add, inner_add_left]

/-- Additivity of `l2Inner` in the right argument. -/
theorem l2Inner_add_right (u v₁ v₂ : W1p mu Omega 2) :
    l2Inner u (v₁ + v₂) = l2Inner u v₁ + l2Inner u v₂ := by
  simp only [l2Inner_eq_inner, ← W1p.valueL_apply, map_add, inner_add_right]

/-- Subtractivity of `l2Inner` in the left argument. -/
theorem l2Inner_sub_left (u₁ u₂ v : W1p mu Omega 2) :
    l2Inner (u₁ - u₂) v = l2Inner u₁ v - l2Inner u₂ v := by
  simp only [l2Inner_eq_inner, ← W1p.valueL_apply, map_sub, inner_sub_left]

/-- Subtractivity of `l2Inner` in the right argument. -/
theorem l2Inner_sub_right (u v₁ v₂ : W1p mu Omega 2) :
    l2Inner u (v₁ - v₂) = l2Inner u v₁ - l2Inner u v₂ := by
  simp only [l2Inner_eq_inner, ← W1p.valueL_apply, map_sub, inner_sub_right]

/-- Negation compatibility of `l2Inner` in the left argument. -/
theorem l2Inner_neg_left (u v : W1p mu Omega 2) : l2Inner (-u) v = -l2Inner u v := by
  simp only [l2Inner_eq_inner, ← W1p.valueL_apply, map_neg, inner_neg_left]

/-- Negation compatibility of `l2Inner` in the right argument. -/
theorem l2Inner_neg_right (u v : W1p mu Omega 2) : l2Inner u (-v) = -l2Inner u v := by
  simp only [l2Inner_eq_inner, ← W1p.valueL_apply, map_neg, inner_neg_right]

/-- Scalar homogeneity of `l2Inner` in the left argument. -/
theorem l2Inner_smul_left (c : ℝ) (u v : W1p mu Omega 2) :
    l2Inner (c • u) v = c * l2Inner u v := by
  simp only [l2Inner_eq_inner, ← W1p.valueL_apply, map_smul, real_inner_smul_left]

/-- Scalar homogeneity of `l2Inner` in the right argument. -/
theorem l2Inner_smul_right (c : ℝ) (u v : W1p mu Omega 2) :
    l2Inner u (c • v) = c * l2Inner u v := by
  simp only [l2Inner_eq_inner, ← W1p.valueL_apply, map_smul, real_inner_smul_right]

/-- Cauchy--Schwarz bound `|l2Inner u v| ≤ ‖W1p.value u‖ * ‖W1p.value v‖`. -/
theorem abs_l2Inner_le (u v : W1p mu Omega 2) :
    |l2Inner u v| ≤ ‖W1p.value u‖ * ‖W1p.value v‖ := by
  rw [l2Inner_eq_inner]
  exact abs_real_inner_le_norm _ _

/-- `L²` pairing of weak gradients `(∇u, ∇v) = ∫_Ω ⟪∇u, ∇v⟫_ℝ dμ` of two `W^{1,2}(Ω, μ)`
functions. -/
def l2GradInner (u v : W1p mu Omega 2) : ℝ :=
  ∫ x in (Omega : Set F), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu

/-- Definitional unfolding of `l2GradInner`. -/
theorem l2GradInner_def (u v : W1p mu Omega 2) :
    l2GradInner u v = ∫ x in (Omega : Set F), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu :=
  rfl

/-- `l2GradInner u v` equals the `L²` inner product
`⟪W1p.gradient u, W1p.gradient v⟫_ℝ`. -/
theorem l2GradInner_eq_inner (u v : W1p mu Omega 2) :
    l2GradInner u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  rw [L2.inner_def, l2GradInner_def]

/-- Symmetry of `l2GradInner`. -/
theorem l2GradInner_comm (u v : W1p mu Omega 2) : l2GradInner u v = l2GradInner v u := by
  rw [l2GradInner_eq_inner, real_inner_comm, ← l2GradInner_eq_inner]

/-- Self-pairing `l2GradInner u u = ‖W1p.gradient u‖ ^ 2`. -/
theorem l2GradInner_self_eq_norm_sq (u : W1p mu Omega 2) :
    l2GradInner u u = ‖W1p.gradient u‖ ^ 2 := by
  rw [l2GradInner_eq_inner, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `l2GradInner u u`. -/
theorem l2GradInner_self_nonneg (u : W1p mu Omega 2) : 0 ≤ l2GradInner u u := by
  rw [l2GradInner_self_eq_norm_sq]
  exact sq_nonneg _

@[simp]
theorem l2GradInner_zero_left (v : W1p mu Omega 2) :
    l2GradInner (0 : W1p mu Omega 2) v = 0 := by
  rw [l2GradInner_eq_inner, ← W1p.gradientL_apply, map_zero, inner_zero_left]

@[simp]
theorem l2GradInner_zero_right (u : W1p mu Omega 2) :
    l2GradInner u (0 : W1p mu Omega 2) = 0 := by
  rw [l2GradInner_comm, l2GradInner_zero_left]

/-- Additivity of `l2GradInner` in the left argument. -/
theorem l2GradInner_add_left (u₁ u₂ v : W1p mu Omega 2) :
    l2GradInner (u₁ + u₂) v = l2GradInner u₁ v + l2GradInner u₂ v := by
  simp only [l2GradInner_eq_inner, W1p.gradient_add, inner_add_left]

/-- Additivity of `l2GradInner` in the right argument. -/
theorem l2GradInner_add_right (u v₁ v₂ : W1p mu Omega 2) :
    l2GradInner u (v₁ + v₂) = l2GradInner u v₁ + l2GradInner u v₂ := by
  simp only [l2GradInner_eq_inner, W1p.gradient_add, inner_add_right]

/-- Subtractivity of `l2GradInner` in the left argument. -/
theorem l2GradInner_sub_left (u₁ u₂ v : W1p mu Omega 2) :
    l2GradInner (u₁ - u₂) v = l2GradInner u₁ v - l2GradInner u₂ v := by
  simp only [l2GradInner_eq_inner, W1p.gradient_sub, inner_sub_left]

/-- Subtractivity of `l2GradInner` in the right argument. -/
theorem l2GradInner_sub_right (u v₁ v₂ : W1p mu Omega 2) :
    l2GradInner u (v₁ - v₂) = l2GradInner u v₁ - l2GradInner u v₂ := by
  simp only [l2GradInner_eq_inner, W1p.gradient_sub, inner_sub_right]

/-- Negation compatibility of `l2GradInner` in the left argument. -/
theorem l2GradInner_neg_left (u v : W1p mu Omega 2) :
    l2GradInner (-u) v = -l2GradInner u v := by
  simp only [l2GradInner_eq_inner, W1p.gradient_neg, inner_neg_left]

/-- Negation compatibility of `l2GradInner` in the right argument. -/
theorem l2GradInner_neg_right (u v : W1p mu Omega 2) :
    l2GradInner u (-v) = -l2GradInner u v := by
  simp only [l2GradInner_eq_inner, W1p.gradient_neg, inner_neg_right]

/-- Scalar homogeneity of `l2GradInner` in the left argument. -/
theorem l2GradInner_smul_left (c : ℝ) (u v : W1p mu Omega 2) :
    l2GradInner (c • u) v = c * l2GradInner u v := by
  simp only [l2GradInner_eq_inner, ← W1p.gradientL_apply, map_smul, real_inner_smul_left]

/-- Scalar homogeneity of `l2GradInner` in the right argument. -/
theorem l2GradInner_smul_right (c : ℝ) (u v : W1p mu Omega 2) :
    l2GradInner u (c • v) = c * l2GradInner u v := by
  simp only [l2GradInner_eq_inner, ← W1p.gradientL_apply, map_smul, real_inner_smul_right]

/-- Cauchy--Schwarz bound `|l2GradInner u v| ≤ ‖W1p.gradient u‖ * ‖W1p.gradient v‖`. -/
theorem abs_l2GradInner_le (u v : W1p mu Omega 2) :
    |l2GradInner u v| ≤ ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
  rw [l2GradInner_eq_inner]
  exact abs_real_inner_le_norm _ _

end SobolevPairings

section ConstPairing

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]

/-- Pairing against a constant function `W1p.const c` evaluates to `c * ∫_Ω u dμ`. -/
theorem l2Inner_const_left (c : ℝ) (u : W1p mu Omega 2) :
    l2Inner (W1p.const c) u = c * ∫ x in (Omega : Set F), W1p.value u x ∂mu := by
  rw [l2Inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hc : (W1p.value (W1p.const (mu := mu) (Omega := Omega) (p := 2) c) : F → ℝ) =ᵐ[
      mu.restrict (Omega : Set F)] fun _ ↦ c := by
    rw [W1p.value_const]
    exact Lp.coeFn_const 2 (mu.restrict (Omega : Set F)) c
  filter_upwards [hc] with x hx
  rw [hx]

/-- Pairing `u` against a constant function `W1p.const c` evaluates to `c * ∫_Ω u dμ`. -/
theorem l2Inner_const_right (u : W1p mu Omega 2) (c : ℝ) :
    l2Inner u (W1p.const c) = c * ∫ x in (Omega : Set F), W1p.value u x ∂mu := by
  rw [l2Inner_comm, l2Inner_const_left]

@[simp]
theorem l2GradInner_const_left (c : ℝ) (u : W1p mu Omega 2) :
    l2GradInner (W1p.const c) u = 0 := by
  rw [l2GradInner_eq_inner, W1p.gradient_const, inner_zero_left]

@[simp]
theorem l2GradInner_const_right (u : W1p mu Omega 2) (c : ℝ) :
    l2GradInner u (W1p.const c) = 0 := by
  rw [l2GradInner_eq_inner, W1p.gradient_const, inner_zero_right]

end ConstPairing

section FreeEnergyW1p

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F]

/-- Sobolev `W^{1,2}` free-energy functional
`E_h(φ, σ) = ∫_Ω (β f₀(φ) + (1 / 2) g(φ) ‖∇φ‖² + (λ / 2) σ²) dμ`. -/
def freeEnergyW1p (h0 β g2 g0 lam : ℝ) (mu : Measure F) [mu.IsAddHaarMeasure]
    (Omega : Opens F) (φ σ : W1p mu Omega 2) : ℝ :=
  ∫ x in (Omega : Set F),
    energyDensity h0 β g2 g0 lam (W1p.value φ x) (W1p.gradient φ x) (W1p.value σ x) ∂mu

/-- Definitional unfolding of `freeEnergyW1p`. -/
theorem freeEnergyW1p_def (h0 β g2 g0 lam : ℝ) (mu : Measure F) [mu.IsAddHaarMeasure]
    (Omega : Opens F) (φ σ : W1p mu Omega 2) :
    freeEnergyW1p h0 β g2 g0 lam mu Omega φ σ =
      ∫ x in (Omega : Set F),
        energyDensity h0 β g2 g0 lam (W1p.value φ x)
          (W1p.gradient φ x) (W1p.value σ x) ∂mu :=
  rfl

/-- Nonnegativity of `freeEnergyW1p` when `h0, β, g2, g0, lam ≥ 0`. -/
theorem freeEnergyW1p_nonneg {h0 β g2 g0 lam : ℝ} (hh0 : 0 ≤ h0) (hβ : 0 ≤ β) (hg2 : 0 ≤ g2)
    (hg0 : 0 ≤ g0) (hlam : 0 ≤ lam) (mu : Measure F) [mu.IsAddHaarMeasure] (Omega : Opens F)
    (φ σ : W1p mu Omega 2) :
    0 ≤ freeEnergyW1p h0 β g2 g0 lam mu Omega φ σ := by
  rw [freeEnergyW1p_def]
  exact integral_nonneg fun x ↦
    energyDensity_nonneg hh0 hβ hg2 hg0 hlam (W1p.value φ x) (W1p.gradient φ x) (W1p.value σ x)

end FreeEnergyW1p

/-! ### Continuous bilinear `Lp` / `L^∞` operators and nonlinear integrability -/

section LpOperatorsAndIntegrability

section ScalarLpOperators

variable {F : Type*} [MeasurableSpace F] [TopologicalSpace F]

/-- Continuous bilinear multiplication map `L^∞(Ω) × L^∞(Ω) →L L^∞(Ω)`. -/
def mulInfL (mu : Measure F) (Omega : Opens F) :
    Lp ℝ ∞ (mu.restrict (Omega : Set F)) →L[ℝ]
      Lp ℝ ∞ (mu.restrict (Omega : Set F)) →L[ℝ]
      Lp ℝ ∞ (mu.restrict (Omega : Set F)) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (mu.restrict (Omega : Set F)) ∞ ∞ ∞

/-- Almost-everywhere evaluation of `mulInfL`. -/
theorem coeFn_mulInfL_ae (mu : Measure F) (Omega : Opens F)
    (f g : Lp ℝ ∞ (mu.restrict (Omega : Set F))) :
    (mulInfL mu Omega f g : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)] fun x ↦ f x * g x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder f g

/-- Commutativity of `mulInfL`. -/
theorem mulInfL_comm (mu : Measure F) (Omega : Opens F)
    (f g : Lp ℝ ∞ (mu.restrict (Omega : Set F))) :
    mulInfL mu Omega f g = mulInfL mu Omega g f := by
  apply Lp.ext
  filter_upwards [coeFn_mulInfL_ae mu Omega f g, coeFn_mulInfL_ae mu Omega g f] with x h1 h2
  rw [h1, h2, mul_comm]

/-- Associativity of `mulInfL`. -/
theorem mulInfL_assoc (mu : Measure F) (Omega : Opens F)
    (f g h : Lp ℝ ∞ (mu.restrict (Omega : Set F))) :
    mulInfL mu Omega (mulInfL mu Omega f g) h =
      mulInfL mu Omega f (mulInfL mu Omega g h) := by
  apply Lp.ext
  filter_upwards [coeFn_mulInfL_ae mu Omega (mulInfL mu Omega f g) h,
    coeFn_mulInfL_ae mu Omega f g, coeFn_mulInfL_ae mu Omega f (mulInfL mu Omega g h),
    coeFn_mulInfL_ae mu Omega g h] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_assoc]

/-- Continuous bilinear multiplication map `L^∞(Ω) × L¹(Ω) →L L¹(Ω)`. -/
def mulInfOneL (mu : Measure F) (Omega : Opens F) :
    Lp ℝ ∞ (mu.restrict (Omega : Set F)) →L[ℝ]
      Lp ℝ 1 (mu.restrict (Omega : Set F)) →L[ℝ]
      Lp ℝ 1 (mu.restrict (Omega : Set F)) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (mu.restrict (Omega : Set F)) ∞ 1 1

/-- Almost-everywhere evaluation of `mulInfOneL`. -/
theorem coeFn_mulInfOneL_ae (mu : Measure F) (Omega : Opens F)
    (f : Lp ℝ ∞ (mu.restrict (Omega : Set F))) (g : Lp ℝ 1 (mu.restrict (Omega : Set F))) :
    (mulInfOneL mu Omega f g : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)] fun x ↦ f x * g x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder f g

/-- Continuous linear embedding `L^∞(Ω) →L[ℝ] L¹(Ω)` on a finite-measure domain, realized by
multiplying by the constant function `1 ∈ L¹(Ω)`. -/
def valToL1L (mu : Measure F) (Omega : Opens F) [IsFiniteMeasure (mu.restrict (Omega : Set F))] :
    Lp ℝ ∞ (mu.restrict (Omega : Set F)) →L[ℝ] Lp ℝ 1 (mu.restrict (Omega : Set F)) :=
  (mulInfOneL mu Omega).flip (Lp.const 1 (mu.restrict (Omega : Set F)) 1)

/-- Almost-everywhere identity for `valToL1L`. -/
theorem coeFn_valToL1L_ae (mu : Measure F) (Omega : Opens F)
    [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    (f : Lp ℝ ∞ (mu.restrict (Omega : Set F))) :
    (valToL1L mu Omega f : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)] f := by
  filter_upwards [coeFn_mulInfOneL_ae mu Omega f (Lp.const 1 (mu.restrict (Omega : Set F)) 1),
    Lp.coeFn_const 1 (mu.restrict (Omega : Set F)) (1 : ℝ)] with x h1 h2
  change ((mulInfOneL mu Omega) f ((Lp.const 1 (mu.restrict (Omega : Set F))) 1)) x = f x
  rw [h1, h2, Function.const_apply, mul_one]

/-- Continuous integration functional `L¹(Ω, μ) →L[ℝ] ℝ` sending `f` to `∫ x in Ω, f x ∂μ`. -/
def l1IntegralL (mu : Measure F) (Omega : Opens F)
    [IsFiniteMeasure (mu.restrict (Omega : Set F))] :
    Lp ℝ 1 (mu.restrict (Omega : Set F)) →L[ℝ] ℝ :=
  Set.setIntegralLp (𝕜 := ℝ) Set.univ (measure_lt_top (mu.restrict (Omega : Set F)) Set.univ)

/-- Definitional unfolding of `l1IntegralL`. -/
theorem l1IntegralL_def (mu : Measure F) (Omega : Opens F)
    [IsFiniteMeasure (mu.restrict (Omega : Set F))] :
    l1IntegralL mu Omega =
      Set.setIntegralLp (𝕜 := ℝ) Set.univ
        (measure_lt_top (mu.restrict (Omega : Set F)) Set.univ) :=
  rfl

/-- Evaluation formula `l1IntegralL mu Omega f = ∫ x in Ω, f x ∂mu`. -/
@[simp, grind =]
theorem l1IntegralL_apply (mu : Measure F) (Omega : Opens F)
    [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    (f : Lp ℝ 1 (mu.restrict (Omega : Set F))) :
    l1IntegralL mu Omega f = ∫ x in (Omega : Set F), f x ∂mu := by
  rw [l1IntegralL_def, Set.setIntegralLp_apply, setIntegral_univ]

/-- Differentiability of a set integral `s ↦ ∫ x in Ω, fLp s x ∂mu` for a differentiable curve
`fLp : ℝ → L¹(Ω, μ)`. -/
theorem hasDerivAt_setIntegral_l1 {mu : Measure F} {Omega : Opens F}
    [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    {fLp : ℝ → Lp ℝ 1 (mu.restrict (Omega : Set F))}
    {fLp' : Lp ℝ 1 (mu.restrict (Omega : Set F))} {t : ℝ}
    (hfLp : HasDerivAt fLp fLp' t) :
    HasDerivAt (fun s ↦ ∫ x in (Omega : Set F), fLp s x ∂mu)
      (∫ x in (Omega : Set F), fLp' x ∂mu) t := by
  have h := (l1IntegralL mu Omega).hasFDerivAt.comp_hasDerivAt t hfLp
  simpa only [Function.comp_def, l1IntegralL_apply] using h

/-- Differentiability of `s ↦ ∫ x in Ω, f s x ∂mu` when `f s` and `f'` agree almost everywhere
with a differentiable curve `fLp : ℝ → L¹(Ω, μ)` and its derivative `fLp'`. -/
theorem hasDerivAt_setIntegral_of_ae_l1 {mu : Measure F} {Omega : Opens F}
    [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    {fLp : ℝ → Lp ℝ 1 (mu.restrict (Omega : Set F))}
    {fLp' : Lp ℝ 1 (mu.restrict (Omega : Set F))} {f : ℝ → F → ℝ} {f' : F → ℝ} {t : ℝ}
    (hfLp : HasDerivAt fLp fLp' t)
    (hfae : ∀ s, (fLp s : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)] f s)
    (hf'ae : (fLp' : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)] f') :
    HasDerivAt (fun s ↦ ∫ x in (Omega : Set F), f s x ∂mu)
      (∫ x in (Omega : Set F), f' x ∂mu) t := by
  have h1 := hasDerivAt_setIntegral_l1 hfLp
  have heq : (fun s ↦ ∫ x in (Omega : Set F), fLp s x ∂mu) =
      fun s ↦ ∫ x in (Omega : Set F), f s x ∂mu := by
    ext s
    exact integral_congr_ae (hfae s)
  rw [heq, integral_congr_ae hf'ae] at h1
  exact h1

end ScalarLpOperators

section VectorLpOperators

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Continuous bilinear inner-product pairing `L²(Ω; F) × L²(Ω; F) →L L¹(Ω; ℝ)`. -/
def innerTwoOneL (mu : Measure F) (Omega : Opens F) :
    Lp F 2 (mu.restrict (Omega : Set F)) →L[ℝ]
      Lp F 2 (mu.restrict (Omega : Set F)) →L[ℝ]
      Lp ℝ 1 (mu.restrict (Omega : Set F)) :=
  (innerSL ℝ (E := F)).holderL (mu.restrict (Omega : Set F)) 2 2 1

/-- Almost-everywhere evaluation of `innerTwoOneL`. -/
theorem coeFn_innerTwoOneL_ae (mu : Measure F) (Omega : Opens F)
    (a b : Lp F 2 (mu.restrict (Omega : Set F))) :
    (innerTwoOneL mu Omega a b : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)]
      fun x ↦ ⟪a x, b x⟫_ℝ := by
  filter_upwards [(innerSL ℝ (E := F)).coeFn_holder (r := (1 : ℝ≥0∞)) a b] with x hx
  rw [innerTwoOneL, ContinuousLinearMap.holderL_apply_apply, hx, innerSL_apply_apply]

/-- Symmetry of `innerTwoOneL`. -/
theorem innerTwoOneL_comm (mu : Measure F) (Omega : Opens F)
    (a b : Lp F 2 (mu.restrict (Omega : Set F))) :
    innerTwoOneL mu Omega a b = innerTwoOneL mu Omega b a := by
  apply Lp.ext
  filter_upwards [coeFn_innerTwoOneL_ae mu Omega a b,
    coeFn_innerTwoOneL_ae mu Omega b a] with x h1 h2
  rw [h1, h2, real_inner_comm]

end VectorLpOperators

section ValInf

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}

/-- Continuous linear embedding `S →L[ℝ] L^∞(Ω)` for a finite-dimensional subspace `S` of
`W^{1,2}(Ω, μ)` consisting of essentially bounded functions. -/
def valInfL {S : Submodule ℝ (W1p mu Omega 2)} [FiniteDimensional ℝ S]
    (hS : ∀ u ∈ S, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) :
    S →L[ℝ] Lp ℝ ∞ (mu.restrict (Omega : Set F)) :=
  let valInfLM : S →ₗ[ℝ] Lp ℝ ∞ (mu.restrict (Omega : Set F)) :=
    { toFun := fun u ↦ (hS u u.2).toLp (W1p.value (u : W1p mu Omega 2))
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(hS _ (u + v).2).coeFn_toLp, (hS _ u.2).coeFn_toLp,
          (hS _ v.2).coeFn_toLp, Lp.coeFn_add ((hS _ u.2).toLp _) ((hS _ v.2).toLp _),
          W1p.value_add_ae (u : W1p mu Omega 2) (v : W1p mu Omega 2)] with x huv hu hv hadd hwadd
        rw [huv, Submodule.coe_add, hwadd, Pi.add_apply, hadd, Pi.add_apply, hu, hv]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(hS _ (c • u).2).coeFn_toLp, (hS _ u.2).coeFn_toLp,
          Lp.coeFn_smul c ((hS _ u.2).toLp _),
          W1p.value_smul_ae c (u : W1p mu Omega 2)] with x hcu hu hsmul hwsmul
        simp only [RingHom.id_apply]
        rw [hcu, Submodule.coe_smul, hwsmul, Pi.smul_apply, hsmul, Pi.smul_apply, hu] }
  valInfLM.toContinuousLinearMap

/-- Pointwise `L^∞` class formula for `valInfL`. -/
@[simp, grind =]
theorem valInfL_apply {S : Submodule ℝ (W1p mu Omega 2)} [FiniteDimensional ℝ S]
    (hS : ∀ u ∈ S, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) (u : S) :
    valInfL hS u = (hS u u.2).toLp (W1p.value (u : W1p mu Omega 2)) :=
  rfl

/-- Almost-everywhere evaluation of `valInfL`. -/
theorem coeFn_valInfL_ae {S : Submodule ℝ (W1p mu Omega 2)} [FiniteDimensional ℝ S]
    (hS : ∀ u ∈ S, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) (u : S) :
    (valInfL hS u : F → ℝ) =ᵐ[mu.restrict (Omega : Set F)]
      W1p.value (u : W1p mu Omega 2) :=
  (hS u u.2).coeFn_toLp

end ValInf

section NonlinearIntegrability

section MemLpTop

variable {F : Type*} [MeasurableSpace F]

/-- Powers of an `L^∞` function remain in `L^∞`. -/
theorem memLp_top_pow {ν : Measure F} {f : F → ℝ} (hf : MemLp f ∞ ν) (k : ℕ) :
    MemLp (fun x ↦ f x ^ k) ∞ ν := by
  induction k with
  | zero => simp [memLp_top_const (1 : ℝ)]
  | succ k ih =>
    simpa only [pow_succ'] using hf.fun_mul ih

/-- Composition of an `L^∞` scalar function with `f0 h0` lies in `L^∞`. -/
theorem memLp_top_f0 {ν : Measure F} (h0 : ℝ) {f : F → ℝ} (hf : MemLp f ∞ ν) :
    MemLp (fun x ↦ f0 h0 (f x)) ∞ ν := by
  have hfun : (fun x ↦ f0 h0 (f x)) = fun x ↦
      f x ^ 6 + (h0 - 2) * f x ^ 4 + (1 - 2 * h0) * f x ^ 2 + h0 := by
    funext x; exact f0_expanded h0 (f x)
  rw [hfun]
  exact (((memLp_top_pow hf 6).add ((memLp_top_pow hf 4).const_mul _)).add
    ((memLp_top_pow hf 2).const_mul _)).add (memLp_top_const _)

/-- Composition of an `L^∞` scalar function with `f0Deriv h0` lies in `L^∞`. -/
theorem memLp_top_f0Deriv {ν : Measure F} (h0 : ℝ) {f : F → ℝ} (hf : MemLp f ∞ ν) :
    MemLp (fun x ↦ f0Deriv h0 (f x)) ∞ ν := by
  have hfun : (fun x ↦ f0Deriv h0 (f x)) = fun x ↦
      6 * f x ^ 5 + 4 * (h0 - 2) * f x ^ 3 + 2 * (1 - 2 * h0) * f x := by
    funext x; exact f0Deriv_expanded h0 (f x)
  rw [hfun]
  exact (((memLp_top_pow hf 5).const_mul _).add
    ((memLp_top_pow hf 3).const_mul _)).add (hf.const_mul _)

/-- Secant quotient `f0Secant h0` evaluated on two `L^∞` scalar functions lies in `L^∞`. -/
theorem memLp_top_f0Secant {ν : Measure F} (h0 : ℝ) {f g : F → ℝ}
    (hf : MemLp f ∞ ν) (hg : MemLp g ∞ ν) :
    MemLp (fun x ↦ f0Secant h0 (f x) (g x)) ∞ ν := by
  have hfun : (fun x ↦ f0Secant h0 (f x) (g x)) = fun x ↦
      f x ^ 5 + f x ^ 4 * g x + f x ^ 3 * g x ^ 2 + f x ^ 2 * g x ^ 3 +
        f x * g x ^ 4 + g x ^ 5 +
        (h0 - 2) * (f x ^ 3 + f x ^ 2 * g x + f x * g x ^ 2 + g x ^ 3) +
        (1 - 2 * h0) * (f x + g x) := by
    funext x; exact f0Secant_def h0 (f x) (g x)
  rw [hfun]
  have h5 : MemLp (fun x ↦ f x ^ 5 + f x ^ 4 * g x + f x ^ 3 * g x ^ 2 +
      f x ^ 2 * g x ^ 3 + f x * g x ^ 4 + g x ^ 5) ∞ ν :=
    (((((memLp_top_pow hf 5).add ((memLp_top_pow hf 4).fun_mul hg)).add
      ((memLp_top_pow hf 3).fun_mul (memLp_top_pow hg 2))).add
      ((memLp_top_pow hf 2).fun_mul (memLp_top_pow hg 3))).add
      (hf.fun_mul (memLp_top_pow hg 4))).add (memLp_top_pow hg 5)
  have h3 : MemLp (fun x ↦
      (h0 - 2) * (f x ^ 3 + f x ^ 2 * g x + f x * g x ^ 2 + g x ^ 3)) ∞ ν :=
    ((((memLp_top_pow hf 3).add ((memLp_top_pow hf 2).fun_mul hg)).add
      (hf.fun_mul (memLp_top_pow hg 2))).add (memLp_top_pow hg 3)).const_mul _
  exact (h5.add h3).add ((hf.add hg).const_mul _)

/-- Gradient-coupling coefficient `gCoeff g2 g0` composed with an `L^∞` function lies in `L^∞`.
-/
theorem memLp_top_gCoeff {ν : Measure F} (g2 g0 : ℝ) {f : F → ℝ} (hf : MemLp f ∞ ν) :
    MemLp (fun x ↦ gCoeff g2 g0 (f x)) ∞ ν := by
  simp_rw [gCoeff_def]
  exact ((memLp_top_pow hf 2).const_mul _).add (memLp_top_const _)

/-- Derivative `gCoeffDeriv g2` composed with an `L^∞` function lies in `L^∞`. -/
theorem memLp_top_gCoeffDeriv {ν : Measure F} (g2 : ℝ) {f : F → ℝ} (hf : MemLp f ∞ ν) :
    MemLp (fun x ↦ gCoeffDeriv g2 (f x)) ∞ ν := by
  simp_rw [gCoeffDeriv_def]
  exact hf.const_mul (2 * g2)

end MemLpTop

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}

/-- Integrability of `‖W1p.gradient v‖²` for `v ∈ W^{1,2}(Ω, μ)`. -/
theorem integrable_norm_gradient_sq (v : W1p mu Omega 2) :
    Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ 2) (mu.restrict (Omega : Set F)) :=
  (L2.integrable_inner (W1p.gradient v) (W1p.gradient v)).congr
    (Filter.Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)

/-- Integral of `(W1p.value u)²` equals `‖W1p.value u‖²`. -/
theorem integral_value_sq_eq_norm_value_sq (u : W1p mu Omega 2) :
    ∫ x in (Omega : Set F), W1p.value u x ^ 2 ∂mu = ‖W1p.value u‖ ^ 2 := by
  rw [← l2Inner_self_eq_norm_sq, l2Inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ sq _)

/-- Integral of `‖W1p.gradient u‖²` equals `‖W1p.gradient u‖²`. -/
theorem integral_norm_gradient_sq_eq_norm_gradient_sq (u : W1p mu Omega 2) :
    ∫ x in (Omega : Set F), ‖W1p.gradient u x‖ ^ 2 ∂mu = ‖W1p.gradient u‖ ^ 2 := by
  rw [← l2GradInner_self_eq_norm_sq, l2GradInner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)

/-- Integrability of `gCoeff g2 g0 (W1p.value u) * ‖W1p.gradient v‖²` when `W1p.value u ∈ L^∞`.
-/
theorem integrable_gCoeff_mul_norm_gradient_sq (g2 g0 : ℝ) {u : W1p mu Omega 2}
    (hu : MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) (v : W1p mu Omega 2) :
    Integrable (fun x ↦ gCoeff g2 g0 (W1p.value u x) * ‖W1p.gradient v x‖ ^ 2)
      (mu.restrict (Omega : Set F)) :=
  memLp_one_iff_integrable.1 <| (memLp_top_gCoeff g2 g0 hu).fun_mul
    (memLp_one_iff_integrable.2 (integrable_norm_gradient_sq v))

/-- Integrability of `gCoeff g2 g0 (W1p.value u) * ⟪W1p.gradient v, W1p.gradient w⟫_ℝ` when
`W1p.value u ∈ L^∞`. -/
theorem integrable_gCoeff_mul_inner_gradient (g2 g0 : ℝ) {u : W1p mu Omega 2}
    (hu : MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) (v w : W1p mu Omega 2) :
    Integrable (fun x ↦ gCoeff g2 g0 (W1p.value u x) * ⟪W1p.gradient v x, W1p.gradient w x⟫_ℝ)
      (mu.restrict (Omega : Set F)) :=
  memLp_one_iff_integrable.1 <| (memLp_top_gCoeff g2 g0 hu).fun_mul
    (memLp_one_iff_integrable.2 (L2.integrable_inner (W1p.gradient v) (W1p.gradient w)))

/-- Integrability of `gCoeffDeriv g2 (W1p.value u) * ‖W1p.gradient v‖² * W1p.value w` when
`W1p.value u, W1p.value w ∈ L^∞`. -/
theorem integrable_gCoeffDeriv_mul_norm_gradient_sq_mul (g2 : ℝ) {u w : W1p mu Omega 2}
    (hu : MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) (v : W1p mu Omega 2)
    (hw : MemLp (W1p.value w) ∞ (mu.restrict (Omega : Set F))) :
    Integrable
      (fun x ↦ gCoeffDeriv g2 (W1p.value u x) * ‖W1p.gradient v x‖ ^ 2 * W1p.value w x)
      (mu.restrict (Omega : Set F)) := by
  have hprod : MemLp (fun x ↦ gCoeffDeriv g2 (W1p.value u x) * W1p.value w x) ∞
      (mu.restrict (Omega : Set F)) :=
    (memLp_top_gCoeffDeriv g2 hu).fun_mul hw
  have hmem : MemLp
      (fun x ↦ (gCoeffDeriv g2 (W1p.value u x) * W1p.value w x) * ‖W1p.gradient v x‖ ^ 2) 1
      (mu.restrict (Omega : Set F)) :=
    hprod.fun_mul (memLp_one_iff_integrable.2 (integrable_norm_gradient_sq v))
  refine (memLp_one_iff_integrable.1 hmem).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

section FiniteMeasureIntegrability

variable [IsFiniteMeasure (mu.restrict (Omega : Set F))]

/-- Integrability of `f0 h0 (W1p.value u)` on a finite-measure domain when `W1p.value u ∈ L^∞`. -/
theorem integrable_f0_value (h0 : ℝ) {u : W1p mu Omega 2}
    (hu : MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) :
    Integrable (fun x ↦ f0 h0 (W1p.value u x)) (mu.restrict (Omega : Set F)) :=
  (memLp_top_f0 h0 hu).integrable le_top

/-- Integrability of `f0Deriv h0 (W1p.value u) * W1p.value v` when `W1p.value u ∈ L^∞`. -/
theorem integrable_f0Deriv_value_mul (h0 : ℝ) {u : W1p mu Omega 2}
    (hu : MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F))) (v : W1p mu Omega 2) :
    Integrable (fun x ↦ f0Deriv h0 (W1p.value u x) * W1p.value v x)
      (mu.restrict (Omega : Set F)) :=
  ((memLp_top_f0Deriv h0 hu).fun_mul (Lp.memLp (W1p.value v))).integrable one_le_two

/-- Integrability of `f0Secant h0 (W1p.value u) (W1p.value v) * W1p.value w` when `u, v ∈ L^∞`.
-/
theorem integrable_f0Secant_value_mul (h0 : ℝ) {u v : W1p mu Omega 2}
    (hu : MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (hv : MemLp (W1p.value v) ∞ (mu.restrict (Omega : Set F))) (w : W1p mu Omega 2) :
    Integrable (fun x ↦ f0Secant h0 (W1p.value u x) (W1p.value v x) * W1p.value w x)
      (mu.restrict (Omega : Set F)) :=
  ((memLp_top_f0Secant h0 hu hv).fun_mul (Lp.memLp (W1p.value w))).integrable one_le_two

/-- Integrability of the pointwise free-energy density for `φ ∈ W^{1,2}(Ω) ∩ L^∞(Ω)` and
`σ ∈ W^{1,2}(Ω)`. -/
theorem integrable_energyDensity_w1p (h0 β g2 g0 lam : ℝ) {φ : W1p mu Omega 2}
    (hφ : MemLp (W1p.value φ) ∞ (mu.restrict (Omega : Set F))) (σ : W1p mu Omega 2) :
    Integrable
      (fun x ↦ energyDensity h0 β g2 g0 lam (W1p.value φ x) (W1p.gradient φ x) (W1p.value σ x))
      (mu.restrict (Omega : Set F)) := by
  simp_rw [energyDensity_def]
  have hf : Integrable (fun x ↦ β * f0 h0 (W1p.value φ x)) (mu.restrict (Omega : Set F)) :=
    (integrable_f0_value h0 hφ).const_mul β
  have hg : Integrable (fun x ↦ (1 / 2 : ℝ) * gCoeff g2 g0 (W1p.value φ x) * ‖W1p.gradient φ x‖ ^ 2)
      (mu.restrict (Omega : Set F)) := by
    simpa only [mul_assoc] using (integrable_gCoeff_mul_norm_gradient_sq g2 g0 hφ φ).const_mul
      (1 / 2 : ℝ)
  have hσ : Integrable (fun x ↦ (lam / 2) * (W1p.value σ x) ^ 2)
      (mu.restrict (Omega : Set F)) := by
    have h2 : Integrable (fun x ↦ W1p.value σ x * W1p.value σ x) (mu.restrict (Omega : Set F)) :=
      (Lp.memLp (W1p.value σ)).integrable_mul (Lp.memLp (W1p.value σ))
    simpa [sq] using h2.const_mul (lam / 2)
  exact (hf.add hg).add hσ

end FiniteMeasureIntegrability

end NonlinearIntegrability

end LpOperatorsAndIntegrability

end Papers.arxiv_2503_23516

end
