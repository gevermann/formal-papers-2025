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

public import Papers.arxiv_2503_23516.FullyDiscreteScheme

/-!
# Iterative Difference System, Bilinear Pairings, and Energy Identity

This module formalizes the bilinear pairing infrastructure, homogeneous difference system, and
discrete quadratic energy identity for the Picard-type linear iterative solver approximating the
Crank--Nicolson / secant microemulsion scheme.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Discrete iterative pairings and bilinear forms**: `iterValPairing`, `iterValPairing_def`,
  `iterValPairing_symm`, `iterValPairing_zero_right`, `iterValPairing_zero_left`,
  `iterValPairing_add_left`, `iterValPairing_smul_left`, `iterGradPairing`,
  `iterGradPairing_def`, `iterGradPairing_symm`, `iterGradPairing_zero_right`,
  `iterGradPairing_zero_left`, `iterGradPairing_add_left`, `iterGradPairing_smul_left`,
  `iterSecantPairing`, `iterSecantPairing_def`, `iterSecantPairing_zero_right`,
  `l2InnerBilin`, `l2InnerBilin_apply`, `l2GradInnerBilin`, `l2GradInnerBilin_apply`,
  `iterValBilin`, `iterValBilin_apply`, `iterGradBilin`, `iterGradBilin_apply`,
  `iterSecantLinear`, `iterSecantLinear_apply`, `iterStep_eq2_pairing`.
- **Homogeneous difference equation & energy identity**: `SolvesIterativeDiff`,
  `solvesIterativeDiff_def`, `solvesIterativeDiff_iff_pairing`,
  `solvesIterativeDiff_sub_of_solvesIterativeStep`, `iterative_diff_energy_identity`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 3.3 (`\label{eq:iterativealgorithmproof}`, lines 940--971;
  `\label{eq:iterativealgorithmproof2}`, lines 972--1000)**: `SolvesIterativeDiff`,
  `solvesIterativeDiff_sub_of_solvesIterativeStep`, `iterative_diff_energy_identity`,
  together with the pairing and bilinear form operators used to linearize and subtract
  `\label{eq:iterativealgorithm}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2503_23516

/-! ### Integrability, pairings, and midpoint helpers for the iterative difference system -/

section IterativeDiffHelpers

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}

private lemma integrable_value_mul_norm_grad_sq_add_mul
    {u w : W1p mu Omega 2} (hu : MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (v₁ v₂ : W1p mu Omega 2) (hw : MemLp (W1p.value w) ∞ (mu.restrict (Omega : Set F))) :
    Integrable
      (fun x ↦ W1p.value u x *
        (‖W1p.gradient v₁ x‖ ^ 2 + ‖W1p.gradient v₂ x‖ ^ 2) * W1p.value w x)
      (mu.restrict (Omega : Set F)) := by
  have h1 : MemLp (fun x ↦ ‖W1p.gradient v₁ x‖ ^ 2 + ‖W1p.gradient v₂ x‖ ^ 2) 1
      (mu.restrict (Omega : Set F)) :=
    memLp_one_iff_integrable.2
      ((integrable_norm_gradient_sq v₁).add (integrable_norm_gradient_sq v₂))
  have hinf : MemLp (fun x ↦ W1p.value u x * W1p.value w x) ∞ (mu.restrict (Omega : Set F)) :=
    hu.fun_mul hw
  have hprod : MemLp
      (fun x ↦ (W1p.value u x * W1p.value w x) *
        (‖W1p.gradient v₁ x‖ ^ 2 + ‖W1p.gradient v₂ x‖ ^ 2)) 1
      (mu.restrict (Omega : Set F)) :=
    hinf.fun_mul h1
  refine (memLp_one_iff_integrable.1 hprod).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

private lemma integrable_gCoeff_add_mul_inner_gradient (g2 g0 : ℝ) {u₁ u₂ : W1p mu Omega 2}
    (hu₁ : MemLp (W1p.value u₁) ∞ (mu.restrict (Omega : Set F)))
    (hu₂ : MemLp (W1p.value u₂) ∞ (mu.restrict (Omega : Set F)))
    (v w : W1p mu Omega 2) :
    Integrable
      (fun x ↦ (gCoeff g2 g0 (W1p.value u₁ x) + gCoeff g2 g0 (W1p.value u₂ x)) *
        ⟪W1p.gradient v x, W1p.gradient w x⟫_ℝ)
      (mu.restrict (Omega : Set F)) := by
  have h1 := integrable_gCoeff_mul_inner_gradient g2 g0 hu₁ v w
  have h2 := integrable_gCoeff_mul_inner_gradient g2 g0 hu₂ v w
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

/-- Weighted `L²(Ω)` value pairing
`∫_Ω φ (|∇φ_l|² + |∇φ_n|²) φbar dμ` appearing in the iterative scheme and its difference
system. -/
def iterValPairing (φ_l φ_n φ φbar : W1p mu Omega 2) : ℝ :=
  ∫ x in (Omega : Set F),
    W1p.value φ x * (‖W1p.gradient φ_l x‖ ^ 2 + ‖W1p.gradient φ_n x‖ ^ 2) *
      W1p.value φbar x ∂mu

/-- Definitional unfolding of `iterValPairing`. -/
theorem iterValPairing_def (φ_l φ_n φ φbar : W1p mu Omega 2) :
    iterValPairing φ_l φ_n φ φbar =
      ∫ x in (Omega : Set F),
        W1p.value φ x * (‖W1p.gradient φ_l x‖ ^ 2 + ‖W1p.gradient φ_n x‖ ^ 2) *
          W1p.value φbar x ∂mu :=
  rfl

/-- Weighted `L²(Ω)` gradient pairing
`∫_Ω (g(φ_l) + g(φ_n)) ⟪∇φ, ∇φbar⟫_ℝ dμ` appearing in the iterative scheme and its difference
system. -/
def iterGradPairing (g2 g0 : ℝ) (φ_l φ_n φ φbar : W1p mu Omega 2) : ℝ :=
  ∫ x in (Omega : Set F),
    (gCoeff g2 g0 (W1p.value φ_l x) + gCoeff g2 g0 (W1p.value φ_n x)) *
      ⟪W1p.gradient φ x, W1p.gradient φbar x⟫_ℝ ∂mu

/-- Definitional unfolding of `iterGradPairing`. -/
theorem iterGradPairing_def (g2 g0 : ℝ) (φ_l φ_n φ φbar : W1p mu Omega 2) :
    iterGradPairing g2 g0 φ_l φ_n φ φbar =
      ∫ x in (Omega : Set F),
        (gCoeff g2 g0 (W1p.value φ_l x) + gCoeff g2 g0 (W1p.value φ_n x)) *
          ⟪W1p.gradient φ x, W1p.gradient φbar x⟫_ℝ ∂mu :=
  rfl

/-- `L²(Ω)` secant-potential pairing
`∫_Ω f0Secant h0 φ_l φ_n * φbar dμ` appearing in the right-hand side of the iterative
scheme. -/
def iterSecantPairing (h0 : ℝ) (φ_l φ_n φbar : W1p mu Omega 2) : ℝ :=
  ∫ x in (Omega : Set F),
    f0Secant h0 (W1p.value φ_l x) (W1p.value φ_n x) * W1p.value φbar x ∂mu

/-- Definitional unfolding of `iterSecantPairing`. -/
theorem iterSecantPairing_def (h0 : ℝ) (φ_l φ_n φbar : W1p mu Omega 2) :
    iterSecantPairing h0 φ_l φ_n φbar =
      ∫ x in (Omega : Set F),
        f0Secant h0 (W1p.value φ_l x) (W1p.value φ_n x) * W1p.value φbar x ∂mu :=
  rfl

/-- Symmetry of `iterValPairing` in its last two arguments. -/
theorem iterValPairing_symm (φ_l φ_n u v : W1p mu Omega 2) :
    iterValPairing φ_l φ_n u v = iterValPairing φ_l φ_n v u := by
  simp only [iterValPairing_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- Symmetry of `iterGradPairing` in its last two arguments. -/
theorem iterGradPairing_symm (g2 g0 : ℝ) (φ_l φ_n u v : W1p mu Omega 2) :
    iterGradPairing g2 g0 φ_l φ_n u v = iterGradPairing g2 g0 φ_l φ_n v u := by
  simp only [iterGradPairing_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm]

/-- Vanishing of `iterValPairing` when its right test argument is `0`. -/
@[simp]
theorem iterValPairing_zero_right (φ_l φ_n φ : W1p mu Omega 2) :
    iterValPairing φ_l φ_n φ 0 = 0 := by
  rw [iterValPairing_def]
  refine integral_eq_zero_of_ae ?_
  have h0 : W1p.value (0 : W1p mu Omega 2) =ᵐ[mu.restrict (Omega : Set F)] (0 : F → ℝ) := by
    rw [← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [h0] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

/-- Vanishing of `iterGradPairing` when its right test argument is `0`. -/
@[simp]
theorem iterGradPairing_zero_right (g2 g0 : ℝ) (φ_l φ_n φ : W1p mu Omega 2) :
    iterGradPairing g2 g0 φ_l φ_n φ 0 = 0 := by
  rw [iterGradPairing_def]
  refine integral_eq_zero_of_ae ?_
  have h0 : W1p.gradient (0 : W1p mu Omega 2) =ᵐ[mu.restrict (Omega : Set F)] (0 : F → F) := by
    rw [← W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero F 2 _
  filter_upwards [h0] with x hx
  rw [hx, Pi.zero_apply, inner_zero_right, mul_zero]; rfl

/-- Vanishing of `iterValPairing` when its left argument is `0`. -/
@[simp]
theorem iterValPairing_zero_left (φ_l φ_n φbar : W1p mu Omega 2) :
    iterValPairing φ_l φ_n 0 φbar = 0 := by
  rw [iterValPairing_symm, iterValPairing_zero_right]

/-- Vanishing of `iterGradPairing` when its left argument is `0`. -/
@[simp]
theorem iterGradPairing_zero_left (g2 g0 : ℝ) (φ_l φ_n φbar : W1p mu Omega 2) :
    iterGradPairing g2 g0 φ_l φ_n 0 φbar = 0 := by
  rw [iterGradPairing_symm, iterGradPairing_zero_right]

/-- Vanishing of `iterSecantPairing` when its test argument is `0`. -/
@[simp]
theorem iterSecantPairing_zero_right (h0 : ℝ) (φ_l φ_n : W1p mu Omega 2) :
    iterSecantPairing h0 φ_l φ_n 0 = 0 := by
  rw [iterSecantPairing_def]
  refine integral_eq_zero_of_ae ?_
  have hz : W1p.value (0 : W1p mu Omega 2) =ᵐ[mu.restrict (Omega : Set F)] (0 : F → ℝ) := by
    rw [← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [hz] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

private lemma iterStep_gCoeffDeriv_integral_eq (g2 : ℝ) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_next φ_n φ_l φbar : Phi_h) :
    (1 / 2 : ℝ) * ∫ x in (Omega : Set F),
        gCoeffDeriv g2 (W1p.value (halfAvg (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)) x) *
          ((‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
            ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) / 2) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu =
      (g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n φ_next φbar +
        (g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n φ_n φbar := by
  have hI1 := integrable_value_mul_norm_grad_sq_add_mul (hPhi _ φ_next.2)
    (φ_l : W1p mu Omega 2) (φ_n : W1p mu Omega 2) (hPhi _ φbar.2)
  have hI2 := integrable_value_mul_norm_grad_sq_add_mul (hPhi _ φ_n.2)
    (φ_l : W1p mu Omega 2) (φ_n : W1p mu Omega 2) (hPhi _ φbar.2)
  have hae : (fun x ↦ gCoeffDeriv g2 (W1p.value (halfAvg (φ_next : W1p mu Omega 2)
        (φ_n : W1p mu Omega 2)) x) * ((‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
        ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) / 2) *
      W1p.value (φbar : W1p mu Omega 2) x) =ᵐ[mu.restrict (Omega : Set F)] fun x ↦ (g2 / 2) *
      (W1p.value (φ_next : W1p mu Omega 2) x * (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
        ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) * W1p.value (φbar : W1p mu Omega 2) x +
      W1p.value (φ_n : W1p mu Omega 2) x * (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
        ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) * W1p.value (φbar : W1p mu Omega 2) x) := by
    filter_upwards [value_halfAvg_ae (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)] with x hx
    rw [hx, gCoeffDeriv_def]; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_add hI1 hI2,
    iterValPairing_def, iterValPairing_def]; ring

private lemma iterStep_gCoeff_integral_eq (g2 g0 : ℝ) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_next φ_n φ_l φbar : Phi_h) :
    ∫ x in (Omega : Set F), ((gCoeff g2 g0 (W1p.value (φ_l : W1p mu Omega 2) x) +
        gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) / 2) *
        ⟪W1p.gradient (halfAvg (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)) x,
          W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu =
      (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ_next φbar +
        (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ_n φbar := by
  have hI1 := integrable_gCoeff_add_mul_inner_gradient g2 g0 (hPhi _ φ_l.2) (hPhi _ φ_n.2)
    (φ_next : W1p mu Omega 2) (φbar : W1p mu Omega 2)
  have hI2 := integrable_gCoeff_add_mul_inner_gradient g2 g0 (hPhi _ φ_l.2) (hPhi _ φ_n.2)
    (φ_n : W1p mu Omega 2) (φbar : W1p mu Omega 2)
  have hae : (fun x ↦ ((gCoeff g2 g0 (W1p.value (φ_l : W1p mu Omega 2) x) +
        gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) / 2) *
      ⟪W1p.gradient (halfAvg (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)) x,
        W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ) =ᵐ[mu.restrict (Omega : Set F)]
      fun x ↦ (1 / 4 : ℝ) * ((gCoeff g2 g0 (W1p.value (φ_l : W1p mu Omega 2) x) +
          gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) *
          ⟪W1p.gradient (φ_next : W1p mu Omega 2) x, W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ +
        (gCoeff g2 g0 (W1p.value (φ_l : W1p mu Omega 2) x) +
          gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) *
          ⟪W1p.gradient (φ_n : W1p mu Omega 2) x, W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ) := by
    filter_upwards [gradient_halfAvg_ae (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)]
      with x hx
    rw [hx, real_inner_smul_left, inner_add_left]; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_add hI1 hI2,
    iterGradPairing_def, iterGradPairing_def]; ring

/-- Equivalent pairing rearrangement of the second equation of `SolvesIterativeStep`,
separating terms linear in `(φ_next, μ_next, σ_next)` on the left from `(φ_n, μ_n, σ_n)` terms on
the right. -/
theorem iterStep_eq2_pairing {h0 β g2 g0 lam : ℝ}
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n : Phi_h) (μ_n : M_h) (σ_n : Sigma_h) (φ_l φ_next : Phi_h)
    (μ_next : M_h) (σ_next : Sigma_h) (φbar : Phi_h) :
    (β * ∫ x in (Omega : Set F), f0Secant h0 (W1p.value (φ_l : W1p mu Omega 2) x)
          (W1p.value (φ_n : W1p mu Omega 2) x) * W1p.value (φbar : W1p mu Omega 2) x ∂mu +
        (1 / 2 : ℝ) * ∫ x in (Omega : Set F), gCoeffDeriv g2 (W1p.value (halfAvg
            (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)) x) *
          ((‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
            ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) / 2) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu +
        ∫ x in (Omega : Set F), ((gCoeff g2 g0 (W1p.value (φ_l : W1p mu Omega 2) x) +
          gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) / 2) *
          ⟪W1p.gradient (halfAvg (φ_next : W1p mu Omega 2) (φ_n : W1p mu Omega 2)) x,
            W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu +
        lam * l2GradInner (halfAvg (σ_next : W1p mu Omega 2) (σ_n : W1p mu Omega 2)) φbar =
      l2Inner (halfAvg (μ_next : W1p mu Omega 2) (μ_n : W1p mu Omega 2)) φbar) ↔
      (g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n φ_next φbar +
        (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ_next φbar +
        (lam / 2) * l2GradInner (σ_next : W1p mu Omega 2) φbar -
        (1 / 2 : ℝ) * l2Inner (μ_next : W1p mu Omega 2) φbar =
      -(β * iterSecantPairing h0 (φ_l : W1p mu Omega 2) φ_n φbar) -
        (g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n φ_n φbar -
        (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ_n φbar -
        (lam / 2) * l2GradInner (σ_n : W1p mu Omega 2) φbar +
        (1 / 2 : ℝ) * l2Inner (μ_n : W1p mu Omega 2) φbar := by
  rw [iterStep_gCoeffDeriv_integral_eq g2 hPhi φ_next φ_n φ_l φbar,
    iterStep_gCoeff_integral_eq g2 g0 hPhi φ_next φ_n φ_l φbar,
    l2GradInner_halfAvg_left, l2Inner_halfAvg_left, iterSecantPairing_def]
  constructor <;> intro h <;> linarith

/-- `L²(Ω)` bilinear form induced by `l2Inner` on subspaces `S₁, S₂ ≤ W^{1,2}(Ω, μ)`. -/
def l2InnerBilin (S₁ S₂ : Submodule ℝ (W1p mu Omega 2)) :
    S₁ →ₗ[ℝ] S₂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ l2Inner (u : W1p mu Omega 2) v)
    (fun _ _ _ ↦ l2Inner_add_left _ _ _)
    (fun _ _ _ ↦ l2Inner_smul_left _ _ _)
    (fun _ _ _ ↦ l2Inner_add_right _ _ _)
    (fun _ _ _ ↦ l2Inner_smul_right _ _ _)

/-- Evaluation formula for `l2InnerBilin`. -/
@[simp]
theorem l2InnerBilin_apply (S₁ S₂ : Submodule ℝ (W1p mu Omega 2)) (u : S₁) (v : S₂) :
    l2InnerBilin S₁ S₂ u v = l2Inner (u : W1p mu Omega 2) v :=
  rfl

/-- `L²(Ω)` gradient bilinear form induced by `l2GradInner` on subspaces
`S₁, S₂ ≤ W^{1,2}(Ω, μ)`. -/
def l2GradInnerBilin (S₁ S₂ : Submodule ℝ (W1p mu Omega 2)) :
    S₁ →ₗ[ℝ] S₂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ l2GradInner (u : W1p mu Omega 2) v)
    (fun _ _ _ ↦ l2GradInner_add_left _ _ _)
    (fun _ _ _ ↦ l2GradInner_smul_left _ _ _)
    (fun _ _ _ ↦ l2GradInner_add_right _ _ _)
    (fun _ _ _ ↦ l2GradInner_smul_right _ _ _)

/-- Evaluation formula for `l2GradInnerBilin`. -/
@[simp]
theorem l2GradInnerBilin_apply (S₁ S₂ : Submodule ℝ (W1p mu Omega 2)) (u : S₁) (v : S₂) :
    l2GradInnerBilin S₁ S₂ u v = l2GradInner (u : W1p mu Omega 2) v :=
  rfl

/-- Additivity of `iterValPairing` in its left argument over a subspace `Phi_h ⊆ L^∞(Ω)`. -/
theorem iterValPairing_add_left {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l φ₁ φ₂ φbar : Phi_h) :
    iterValPairing (φ_l : W1p mu Omega 2) φ_n ((φ₁ + φ₂ : Phi_h) : W1p mu Omega 2) φbar =
      iterValPairing (φ_l : W1p mu Omega 2) φ_n φ₁ φbar +
        iterValPairing (φ_l : W1p mu Omega 2) φ_n φ₂ φbar := by
  have hI1 := integrable_value_mul_norm_grad_sq_add_mul (hPhi _ φ₁.2)
    (φ_l : W1p mu Omega 2) (φ_n : W1p mu Omega 2) (hPhi _ φbar.2)
  have hI2 := integrable_value_mul_norm_grad_sq_add_mul (hPhi _ φ₂.2)
    (φ_l : W1p mu Omega 2) (φ_n : W1p mu Omega 2) (hPhi _ φbar.2)
  simp only [iterValPairing_def]
  rw [← integral_add hI1 hI2]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_add_ae (φ₁ : W1p mu Omega 2) (φ₂ : W1p mu Omega 2)] with x hx
  rw [Submodule.coe_add, hx, Pi.add_apply]; ring

/-- Scalar homogeneity of `iterValPairing` in its left argument. -/
theorem iterValPairing_smul_left {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (c : ℝ) (φ_n φ_l φ φbar : Phi_h) :
    iterValPairing (φ_l : W1p mu Omega 2) φ_n ((c • φ : Phi_h) : W1p mu Omega 2) φbar =
      c • iterValPairing (φ_l : W1p mu Omega 2) φ_n φ φbar := by
  simp only [iterValPairing_def, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_smul_ae c (φ : W1p mu Omega 2)] with x hx
  rw [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul]; ring

/-- Bilinear form on `Phi_h` induced by `iterValPairing` when `Phi_h ⊆ L^∞(Ω)`. -/
def iterValBilin {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l : Phi_h) : Phi_h →ₗ[ℝ] Phi_h →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun φ φbar ↦ iterValPairing (φ_l : W1p mu Omega 2) φ_n φ φbar)
    (iterValPairing_add_left hPhi φ_n φ_l)
    (fun c ↦ iterValPairing_smul_left c φ_n φ_l)
    (fun φ φbar₁ φbar₂ ↦ by
      rw [iterValPairing_symm, iterValPairing_add_left hPhi φ_n φ_l,
        iterValPairing_symm, iterValPairing_symm _ _ (φbar₂ : W1p mu Omega 2)])
    (fun c φ φbar ↦ by
      rw [iterValPairing_symm, iterValPairing_smul_left, iterValPairing_symm])

/-- Evaluation formula for `iterValBilin`. -/
@[simp]
theorem iterValBilin_apply {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l φ φbar : Phi_h) :
    iterValBilin hPhi φ_n φ_l φ φbar =
      iterValPairing (φ_l : W1p mu Omega 2) φ_n φ φbar :=
  rfl

/-- Additivity of `iterGradPairing` in its left argument over a subspace `Phi_h ⊆ L^∞(Ω)`. -/
theorem iterGradPairing_add_left (g2 g0 : ℝ) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l φ₁ φ₂ φbar : Phi_h) :
    iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n
        ((φ₁ + φ₂ : Phi_h) : W1p mu Omega 2) φbar =
      iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ₁ φbar +
        iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ₂ φbar := by
  have hI1 := integrable_gCoeff_add_mul_inner_gradient g2 g0 (hPhi _ φ_l.2) (hPhi _ φ_n.2)
    (φ₁ : W1p mu Omega 2) (φbar : W1p mu Omega 2)
  have hI2 := integrable_gCoeff_add_mul_inner_gradient g2 g0 (hPhi _ φ_l.2) (hPhi _ φ_n.2)
    (φ₂ : W1p mu Omega 2) (φbar : W1p mu Omega 2)
  simp only [iterGradPairing_def]
  rw [← integral_add hI1 hI2]
  refine integral_congr_ae ?_
  rw [Submodule.coe_add, W1p.gradient_add]
  filter_upwards [Lp.coeFn_add (W1p.gradient (φ₁ : W1p mu Omega 2))
    (W1p.gradient (φ₂ : W1p mu Omega 2))] with x hx
  rw [hx, Pi.add_apply, inner_add_left]; ring

/-- Scalar homogeneity of `iterGradPairing` in its left argument. -/
theorem iterGradPairing_smul_left (g2 g0 c : ℝ) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (φ_n φ_l φ φbar : Phi_h) :
    iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n
        ((c • φ : Phi_h) : W1p mu Omega 2) φbar =
      c • iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ φbar := by
  simp only [iterGradPairing_def, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hg : W1p.gradient ((c • φ : Phi_h) : W1p mu Omega 2) =
      c • W1p.gradient (φ : W1p mu Omega 2) := by
    change W1p.gradient (c • (φ : W1p mu Omega 2)) = _
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  rw [hg]
  filter_upwards [Lp.coeFn_smul c (W1p.gradient (φ : W1p mu Omega 2))] with x hx
  rw [hx, Pi.smul_apply, real_inner_smul_left]; ring

/-- Bilinear form on `Phi_h` induced by `iterGradPairing` when `Phi_h ⊆ L^∞(Ω)`. -/
def iterGradBilin (g2 g0 : ℝ) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l : Phi_h) : Phi_h →ₗ[ℝ] Phi_h →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun φ φbar ↦ iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ φbar)
    (iterGradPairing_add_left g2 g0 hPhi φ_n φ_l)
    (fun c ↦ iterGradPairing_smul_left g2 g0 c φ_n φ_l)
    (fun φ φbar₁ φbar₂ ↦ by
      rw [iterGradPairing_symm, iterGradPairing_add_left g2 g0 hPhi φ_n φ_l,
        iterGradPairing_symm, iterGradPairing_symm _ _ _ _ (φbar₂ : W1p mu Omega 2)])
    (fun c φ φbar ↦ by
      rw [iterGradPairing_symm, iterGradPairing_smul_left, iterGradPairing_symm])

/-- Evaluation formula for `iterGradBilin`. -/
@[simp]
theorem iterGradBilin_apply (g2 g0 : ℝ) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l φ φbar : Phi_h) :
    iterGradBilin g2 g0 hPhi φ_n φ_l φ φbar =
      iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ φbar :=
  rfl

/-- Linear functional on `Phi_h` induced by `iterSecantPairing` on a finite-measure open set
when `Phi_h ⊆ L^∞(Ω)`. -/
def iterSecantLinear (h0 : ℝ) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l : Phi_h) : Phi_h →ₗ[ℝ] ℝ where
  toFun φbar := iterSecantPairing h0 (φ_l : W1p mu Omega 2) φ_n φbar
  map_add' φbar₁ φbar₂ := by
    have hI1 := integrable_f0Secant_value_mul h0 (hPhi _ φ_l.2) (hPhi _ φ_n.2)
      (φbar₁ : W1p mu Omega 2)
    have hI2 := integrable_f0Secant_value_mul h0 (hPhi _ φ_l.2) (hPhi _ φ_n.2)
      (φbar₂ : W1p mu Omega 2)
    simp only [iterSecantPairing_def]
    rw [← integral_add hI1 hI2]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_add_ae (φbar₁ : W1p mu Omega 2) (φbar₂ : W1p mu Omega 2)] with x hx
    rw [Submodule.coe_add, hx, Pi.add_apply]; ring
  map_smul' c φbar := by
    simp only [iterSecantPairing_def, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_smul_ae c (φbar : W1p mu Omega 2)] with x hx
    rw [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul]; ring

/-- Evaluation formula for `iterSecantLinear`. -/
@[simp]
theorem iterSecantLinear_apply (h0 : ℝ) {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l φbar : Phi_h) :
    iterSecantLinear h0 hPhi φ_n φ_l φbar =
      iterSecantPairing h0 (φ_l : W1p mu Omega 2) φ_n φbar :=
  rfl

end IterativeDiffHelpers

/-! ### Homogeneous difference equation and energy identity -/

section HomogeneousDifference

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [OpensMeasurableSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}

/-- Homogeneous difference equation (`\label{eq:iterativealgorithmproof}`) satisfied by the
difference `(φ, μ, σ) = (φ₁ - φ₂, μ₁ - μ₂, σ₁ - σ₂)` of two solutions to
`SolvesIterativeStep`. -/
def SolvesIterativeDiff (g2 g0 lam M dt : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (φ_n φ_l : Phi_h) (φ : Phi_h) (μ : M_h) (σ : Sigma_h) : Prop :=
  (∀ μbar : M_h,
    (1 / dt) * l2Inner (φ : W1p mu Omega 2) μbar +
      (M / 2) * l2GradInner (μ : W1p mu Omega 2) μbar = 0) ∧
  (∀ φbar : Phi_h,
    (g2 / 4) * ∫ x in (Omega : Set F),
        W1p.value (φ : W1p mu Omega 2) x *
          (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
            ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu +
      (1 / 4 : ℝ) * ∫ x in (Omega : Set F),
        (gCoeff g2 g0 (W1p.value (φ_l : W1p mu Omega 2) x) +
          gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) *
          ⟪W1p.gradient (φ : W1p mu Omega 2) x, W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu +
      (lam / 2) * l2GradInner (σ : W1p mu Omega 2) φbar -
      (1 / 2 : ℝ) * l2Inner (μ : W1p mu Omega 2) φbar = 0) ∧
  (∀ σbar : Sigma_h,
    l2Inner (σ : W1p mu Omega 2) σbar - l2GradInner (φ : W1p mu Omega 2) σbar = 0)

/-- Definitional unfolding of `SolvesIterativeDiff`. -/
theorem solvesIterativeDiff_def (g2 g0 lam M dt : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (φ_n φ_l : Phi_h) (φ : Phi_h) (μ : M_h) (σ : Sigma_h) :
    SolvesIterativeDiff g2 g0 lam M dt Phi_h M_h Sigma_h φ_n φ_l φ μ σ ↔
      (∀ μbar : M_h,
        (1 / dt) * l2Inner (φ : W1p mu Omega 2) μbar +
          (M / 2) * l2GradInner (μ : W1p mu Omega 2) μbar = 0) ∧
      (∀ φbar : Phi_h,
        (g2 / 4) * ∫ x in (Omega : Set F),
            W1p.value (φ : W1p mu Omega 2) x *
              (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
                ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) *
              W1p.value (φbar : W1p mu Omega 2) x ∂mu +
          (1 / 4 : ℝ) * ∫ x in (Omega : Set F),
            (gCoeff g2 g0 (W1p.value (φ_l : W1p mu Omega 2) x) +
              gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) *
              ⟪W1p.gradient (φ : W1p mu Omega 2) x,
                W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu +
          (lam / 2) * l2GradInner (σ : W1p mu Omega 2) φbar -
          (1 / 2 : ℝ) * l2Inner (μ : W1p mu Omega 2) φbar = 0) ∧
      (∀ σbar : Sigma_h,
        l2Inner (σ : W1p mu Omega 2) σbar - l2GradInner (φ : W1p mu Omega 2) σbar = 0) :=
  Iff.rfl

/-- Pairing characterization of `SolvesIterativeDiff` in terms of `iterValPairing` and
`iterGradPairing`. -/
theorem solvesIterativeDiff_iff_pairing (g2 g0 lam M dt : ℝ)
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    (φ_n φ_l : Phi_h) (φ : Phi_h) (μ : M_h) (σ : Sigma_h) :
    SolvesIterativeDiff g2 g0 lam M dt Phi_h M_h Sigma_h φ_n φ_l φ μ σ ↔
      (∀ μbar : M_h,
        (1 / dt) * l2Inner (φ : W1p mu Omega 2) μbar +
          (M / 2) * l2GradInner (μ : W1p mu Omega 2) μbar = 0) ∧
      (∀ φbar : Phi_h,
        (g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n φ φbar +
          (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ φbar +
          (lam / 2) * l2GradInner (σ : W1p mu Omega 2) φbar -
          (1 / 2 : ℝ) * l2Inner (μ : W1p mu Omega 2) φbar = 0) ∧
      (∀ σbar : Sigma_h,
        l2Inner (σ : W1p mu Omega 2) σbar - l2GradInner (φ : W1p mu Omega 2) σbar = 0) :=
  Iff.rfl

/-- Difference `(φ₁ - φ₂, μ₁ - μ₂, σ₁ - σ₂)` of two solutions to `SolvesIterativeStep`
satisfies `SolvesIterativeDiff` when `Phi_h ⊆ L^∞(Ω)`. -/
theorem solvesIterativeDiff_sub_of_solvesIterativeStep
    {h0 β g2 g0 lam M dt : ℝ} {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ_n : Phi_h} {μ_n : M_h} {σ_n : Sigma_h} {φ_l : Phi_h}
    {φ₁ φ₂ : Phi_h} {μ₁ μ₂ : M_h} {σ₁ σ₂ : Sigma_h}
    (h1 : SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n μ_n σ_n φ_l φ₁ μ₁ σ₁)
    (h2 : SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n μ_n σ_n φ_l φ₂ μ₂ σ₂) :
    SolvesIterativeDiff g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n φ_l (φ₁ - φ₂) (μ₁ - μ₂) (σ₁ - σ₂) := by
  obtain ⟨h1a, h1b, h1c⟩ := (solvesIterativeStep_def h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
    φ_n μ_n σ_n φ_l φ₁ μ₁ σ₁).mp h1
  obtain ⟨h2a, h2b, h2c⟩ := (solvesIterativeStep_def h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
    φ_n μ_n σ_n φ_l φ₂ μ₂ σ₂).mp h2
  have hφcoe : ((φ₁ - φ₂ : Phi_h) : W1p mu Omega 2) =
      (φ₁ : W1p mu Omega 2) - (φ₂ : W1p mu Omega 2) := rfl
  have hμcoe : ((μ₁ - μ₂ : M_h) : W1p mu Omega 2) =
      (μ₁ : W1p mu Omega 2) - (μ₂ : W1p mu Omega 2) := rfl
  have hσcoe : ((σ₁ - σ₂ : Sigma_h) : W1p mu Omega 2) =
      (σ₁ : W1p mu Omega 2) - (σ₂ : W1p mu Omega 2) := rfl
  rw [solvesIterativeDiff_iff_pairing]
  refine ⟨fun μbar ↦ ?_, fun φbar ↦ ?_, fun σbar ↦ ?_⟩
  · have h1m := h1a μbar
    have h2m := h2a μbar
    rw [l2Inner_sub_left, l2GradInner_halfAvg_left] at h1m h2m
    rw [hφcoe, hμcoe, l2Inner_sub_left, l2GradInner_sub_left]
    linarith
  · have h1p := (iterStep_eq2_pairing hPhi φ_n μ_n σ_n φ_l φ₁ μ₁ σ₁ φbar).mp (h1b φbar)
    have h2p := (iterStep_eq2_pairing hPhi φ_n μ_n σ_n φ_l φ₂ μ₂ σ₂ φbar).mp (h2b φbar)
    have hV : iterValPairing (φ_l : W1p mu Omega 2) φ_n ((φ₁ - φ₂ : Phi_h) : W1p mu Omega 2)
        φbar = iterValPairing (φ_l : W1p mu Omega 2) φ_n φ₁ φbar -
          iterValPairing (φ_l : W1p mu Omega 2) φ_n φ₂ φbar := by
      simpa only [LinearMap.sub_apply, iterValBilin_apply] using
        congrArg (fun f : Phi_h →ₗ[ℝ] ℝ ↦ f φbar) (map_sub (iterValBilin hPhi φ_n φ_l) φ₁ φ₂)
    have hG : iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n
        ((φ₁ - φ₂ : Phi_h) : W1p mu Omega 2) φbar =
        iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ₁ φbar -
          iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ₂ φbar := by
      simpa only [LinearMap.sub_apply, iterGradBilin_apply] using
        congrArg (fun f : Phi_h →ₗ[ℝ] ℝ ↦ f φbar)
          (map_sub (iterGradBilin g2 g0 hPhi φ_n φ_l) φ₁ φ₂)
    rw [hV, hG, hσcoe, hμcoe, l2GradInner_sub_left, l2Inner_sub_left]
    linarith
  · have h1s := h1c σbar
    have h2s := h2c σbar
    rw [hσcoe, hφcoe, l2Inner_sub_left, l2GradInner_sub_left]
    linarith

private lemma iterative_diff_quad_integral (g2 g0 : ℝ)
    {Phi_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (φ_n φ_l φ : Phi_h) :
    (g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n φ ((4 : ℝ) • φ) +
        (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ ((4 : ℝ) • φ) =
      g2 * ∫ x in (Omega : Set F),
          W1p.value (φ : W1p mu Omega 2) x ^ 2 *
            (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
              ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) ∂mu +
        g2 * ∫ x in (Omega : Set F),
          (W1p.value (φ_l : W1p mu Omega 2) x ^ 2 +
            W1p.value (φ_n : W1p mu Omega 2) x ^ 2) *
            ‖W1p.gradient (φ : W1p mu Omega 2) x‖ ^ 2 ∂mu +
        2 * g0 * ‖W1p.gradient (φ : W1p mu Omega 2)‖ ^ 2 := by
  have hφcoe4 : (((4 : ℝ) • φ : Phi_h) : W1p mu Omega 2) =
      (4 : ℝ) • (φ : W1p mu Omega 2) := rfl
  have hI1 := integrable_value_mul_norm_grad_sq_add_mul (hPhi _ φ.2)
    (φ_l : W1p mu Omega 2) (φ_n : W1p mu Omega 2) (hPhi _ ((4 : ℝ) • φ).2)
  have hI2 := integrable_gCoeff_add_mul_inner_gradient g2 g0 (hPhi _ φ_l.2) (hPhi _ φ_n.2)
    (φ : W1p mu Omega 2) ((4 : ℝ) • (φ : W1p mu Omega 2))
  rw [hφcoe4] at hI1
  have hgrad4 : W1p.gradient ((4 : ℝ) • (φ : W1p mu Omega 2)) =
      (4 : ℝ) • W1p.gradient (φ : W1p mu Omega 2) := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  have hae : (fun x ↦ (g2 / 4) * (W1p.value (φ : W1p mu Omega 2) x *
        (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
          ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) *
        W1p.value ((4 : ℝ) • (φ : W1p mu Omega 2)) x) +
      (1 / 4 : ℝ) * ((gCoeff g2 g0 (W1p.value (φ_l : W1p mu Omega 2) x) +
          gCoeff g2 g0 (W1p.value (φ_n : W1p mu Omega 2) x)) *
        ⟪W1p.gradient (φ : W1p mu Omega 2) x,
          W1p.gradient ((4 : ℝ) • (φ : W1p mu Omega 2)) x⟫_ℝ)) =ᵐ[mu.restrict (Omega : Set F)]
      fun x ↦ g2 * (W1p.value (φ : W1p mu Omega 2) x ^ 2 *
          (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
            ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2)) +
        g2 * ((W1p.value (φ_l : W1p mu Omega 2) x ^ 2 +
          W1p.value (φ_n : W1p mu Omega 2) x ^ 2) *
          ‖W1p.gradient (φ : W1p mu Omega 2) x‖ ^ 2) +
        (2 * g0) * ‖W1p.gradient (φ : W1p mu Omega 2) x‖ ^ 2 := by
    filter_upwards [W1p.value_smul_ae (4 : ℝ) (φ : W1p mu Omega 2),
      Lp.coeFn_smul (4 : ℝ) (W1p.gradient (φ : W1p mu Omega 2))] with x hv hg
    rw [hv, Pi.smul_apply, smul_eq_mul, hgrad4, hg, Pi.smul_apply]
    have hquad := iterative_diff_quad_identity g2 g0
      (W1p.value (φ : W1p mu Omega 2) x) (W1p.value (φ_l : W1p mu Omega 2) x)
      (W1p.value (φ_n : W1p mu Omega 2) x) (W1p.gradient (φ : W1p mu Omega 2) x)
      (W1p.gradient (φ_l : W1p mu Omega 2) x) (W1p.gradient (φ_n : W1p mu Omega 2) x)
    rw [(ofNat_smul_eq_nsmul (R := ℝ) 4 _).symm, real_inner_smul_left] at hquad
    nlinarith [hquad]
  have hR1 : Integrable (fun x ↦ g2 * (W1p.value (φ : W1p mu Omega 2) x ^ 2 *
        (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
          ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2))) (mu.restrict (Omega : Set F)) :=
    (memLp_one_iff_integrable.1 ((memLp_top_pow (hPhi _ φ.2) 2).fun_mul
      (memLp_one_iff_integrable.2 ((integrable_norm_gradient_sq _).add
        (integrable_norm_gradient_sq _))))).const_mul g2
  have hR2 : Integrable (fun x ↦ g2 * ((W1p.value (φ_l : W1p mu Omega 2) x ^ 2 +
        W1p.value (φ_n : W1p mu Omega 2) x ^ 2) * ‖W1p.gradient (φ : W1p mu Omega 2) x‖ ^ 2))
      (mu.restrict (Omega : Set F)) :=
    (memLp_one_iff_integrable.1 (((memLp_top_pow (hPhi _ φ_l.2) 2).add
      (memLp_top_pow (hPhi _ φ_n.2) 2)).fun_mul
      (memLp_one_iff_integrable.2 (integrable_norm_gradient_sq _)))).const_mul g2
  have hR3 : Integrable (fun x ↦ (2 * g0) * ‖W1p.gradient (φ : W1p mu Omega 2) x‖ ^ 2)
      (mu.restrict (Omega : Set F)) :=
    (integrable_norm_gradient_sq _).const_mul (2 * g0)
  rw [iterValPairing_def, iterGradPairing_def, ← integral_const_mul (g2 / 4),
    ← integral_const_mul (1 / 4 : ℝ), ← integral_add (hI1.const_mul _) (hI2.const_mul _),
    integral_congr_ae hae, integral_add (hR1.fun_add hR2) hR3, integral_add hR1 hR2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]

/-- Energy identity for the homogeneous difference equation
(`\label{eq:iterativealgorithmproof2}`), obtained by testing `SolvesIterativeDiff` with
`(4 • φ, 2 • μ, (2 * lam) • σ)` when `Phi_h ⊆ L^∞(Ω)` and `dt ≠ 0`. -/
theorem iterative_diff_energy_identity {g2 g0 lam M dt : ℝ}
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    (hdt : dt ≠ 0) {φ_n φ_l φ : Phi_h} {μ : M_h} {σ : Sigma_h}
    (hdiff : SolvesIterativeDiff g2 g0 lam M dt Phi_h M_h Sigma_h φ_n φ_l φ μ σ) :
    dt * M * ‖W1p.gradient (μ : W1p mu Omega 2)‖ ^ 2 +
        g2 * ∫ x in (Omega : Set F),
          W1p.value (φ : W1p mu Omega 2) x ^ 2 *
            (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
              ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) ∂mu +
        g2 * ∫ x in (Omega : Set F),
          (W1p.value (φ_l : W1p mu Omega 2) x ^ 2 +
            W1p.value (φ_n : W1p mu Omega 2) x ^ 2) *
            ‖W1p.gradient (φ : W1p mu Omega 2) x‖ ^ 2 ∂mu +
        2 * lam * ‖W1p.value (σ : W1p mu Omega 2)‖ ^ 2 =
      -2 * g0 * ‖W1p.gradient (φ : W1p mu Omega 2)‖ ^ 2 := by
  obtain ⟨hEq1, hEq2, hEq3⟩ := (solvesIterativeDiff_iff_pairing g2 g0 lam M dt Phi_h M_h Sigma_h
    φ_n φ_l φ μ σ).mp hdiff
  have hTest1 : 2 * l2Inner (φ : W1p mu Omega 2) μ +
      dt * M * ‖W1p.gradient (μ : W1p mu Omega 2)‖ ^ 2 = 0 := by
    have h1 := congrArg (dt * ·) (hEq1 ((2 : ℝ) • μ))
    rw [mul_zero, Submodule.coe_smul, l2Inner_smul_right, l2GradInner_smul_right,
      l2GradInner_self_eq_norm_sq] at h1
    have hid : dt * ((1 / dt) * (2 * l2Inner (φ : W1p mu Omega 2) μ) +
          (M / 2) * (2 * ‖W1p.gradient (μ : W1p mu Omega 2)‖ ^ 2)) =
        2 * l2Inner (φ : W1p mu Omega 2) μ +
          dt * M * ‖W1p.gradient (μ : W1p mu Omega 2)‖ ^ 2 := by
      field_simp [hdt]
    linarith
  have hTest3 : 2 * lam * ‖W1p.value (σ : W1p mu Omega 2)‖ ^ 2 -
      2 * lam * l2GradInner (σ : W1p mu Omega 2) φ = 0 := by
    have h3 := hEq3 ((2 * lam) • σ)
    rw [Submodule.coe_smul, l2Inner_smul_right, l2GradInner_smul_right,
      l2Inner_self_eq_norm_sq, l2GradInner_comm (φ : W1p mu Omega 2) σ] at h3
    linarith
  have hTest2 := hEq2 ((4 : ℝ) • φ)
  rw [Submodule.coe_smul, l2GradInner_smul_right, l2Inner_smul_right,
    l2Inner_comm (μ : W1p mu Omega 2)] at hTest2
  have hcomb := iterative_diff_quad_integral g2 g0 hPhi φ_n φ_l φ
  linarith

end HomogeneousDifference

end Papers.arxiv_2503_23516

end
