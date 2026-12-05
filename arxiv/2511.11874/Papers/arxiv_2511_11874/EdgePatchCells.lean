module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Kobaisi, Dmitry Ammosov,
   Yalchin Efendiev, Wing Tat Leung, Buzheng Shan, "Dynamic nonlinear multicontinuum
   homogenization of systems with intrinsically evolving microstructure", arXiv:2511.11874,
   https://arxiv.org/abs/2511.11874. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11874.Benchmarks

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Two-Block Edge-Patch Velocity Cell Problems and Signed Compatibility

This module formalizes under standard Lean axioms the two-block edge-patch velocity cell problems
and Green–Gauss interface sign compatibility analysis of `arXiv:2511.11874` (`arXiv:2511.11874v1`):
comparison of the literal unsigned compatibility condition (`IsUnsignedEdgePatchCellSolutionOn`)
against the Green–Gauss signed compatibility condition (`IsSignedEdgePatchCellSolutionOn`), proving
impossibility under positive interface flux and exhibiting a piecewise-affine $H(\mathrm{div})$
solution witness on $\omega_1 = K_0 \cup K_1$.

## Main declarations

* `Papers.arxiv_2511_11874.IsUnsignedEdgePatchCellSolutionOn`,
  `Papers.arxiv_2511_11874.IsSignedEdgePatchCellSolutionOn`,
  `Papers.arxiv_2511_11874.edgePatchHighContrastSource`,
  `Papers.arxiv_2511_11874.greenGauss_edgePatch_flux_identities`,
  `Papers.arxiv_2511_11874.not_exists_unsignedEdgePatchCellSolution_of_pos_edgeFlux`,
  `Papers.arxiv_2511_11874.not_exists_unsignedEdgePatchCellSolution_coarsePatchOne`,
  `Papers.arxiv_2511_11874.isSignedEdgePatchCellSolutionOn_coarsePatchOne_witness`,
  `Papers.arxiv_2511_11874.exists_signedEdgePatchCellSolution_coarsePatchOne`.

## Source correspondence

* `paper6.tex`, lines 678–684 and 983–990:
  two-block edge-patch velocity cell problems on $\omega_l = K^- \cup K^+$.

## Formalization Notes

* `paper6.tex` (`arXiv:2511.11874v1`), Section 3.1 (lines
  678–684) and Section 3.2.1 (lines 983–990): for the two-block edge-patch velocity cell problem
  on $\omega_l = K^- \cup K^+$ sharing edge $E_l$, lines 684 and 990 prescribe the unsigned
  compatibility condition $\int_K \sigma_i^{v,l} = \int_{E_l} \psi_i(c)$ (respectively
  $\int_K \theta_i^v \psi_i(c) = \int_{E_l} \psi_i(c)$) for all $K \subset \omega_l$ alongside
  $\phi_i^v \cdot n = 0$ on $\partial \omega_l$ and $\phi_i^v \cdot n = \psi_i(c)$ on $E_l$.
  Since $n = +e_1$ on $E_l$ is outward from $K^-$ and inward to $K^+$, Green–Gauss requires
  opposing signs $\int_{K^-} \mathrm{div}\,\phi_i^v = +\int_{E_l} \psi_i(c)$ and
  $\int_{K^+} \mathrm{div}\,\phi_i^v = -\int_{E_l} \psi_i(c)$. Thus whenever
  $\int_{E_l} \psi_i(c) > 0$, `IsUnsignedEdgePatchCellSolutionOn` admits no solution
  (`not_exists_unsignedEdgePatchCellSolution_coarsePatchOne`), whereas the signed condition
  `IsSignedEdgePatchCellSolutionOn` admits an explicit piecewise-affine $H(\mathrm{div})$
  solution (`exists_signedEdgePatchCellSolution_coarsePatchOne`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

section EdgePatchCellProblems

private lemma hasGradientAt_fin2_proj (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y m) (EuclideanSpace.single m 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, PiLp.proj_apply]
  fin_cases m <;> simp

private lemma ae_coord_ne_ep (m : Fin 2) (r : ℝ) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x m ≠ r := by
  rw [MeasureTheory.ae_iff]
  have hker : LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single m (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap := by rw [htop]; trivial
    simp at hmem
  have haa := MeasureTheory.Measure.addHaar_submodule volume
    (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap) hker
  have hshift : {x : EuclideanSpace ℝ (Fin 2) | ¬ x m ≠ r} =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + r • EuclideanSpace.single m (1 : ℝ)) ''
        (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap :
          Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp only [not_not, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    refine ⟨fun hxr ↦ ⟨x - r • EuclideanSpace.single m (1 : ℝ), ?_, by simp⟩,
      fun ⟨y, hy, hx⟩ ↦ ?_⟩
    · change (x - r • EuclideanSpace.single m (1 : ℝ)) m = 0; simp [hxr]
    · subst hx; change y m = 0 at hy; simp [hy]
  rw [hshift, Set.image_add_right, MeasureTheory.measure_preimage_add_right]
  exact haa

private lemma rectBoundaryFlux_eq_zero_of_walls {a₀ b₀ a₁ b₁ : ℝ}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hxbc : ∀ x₁ ∈ Set.Icc a₁ b₁, F (planarPt a₀ x₁) 0 = 0 ∧ F (planarPt b₀ x₁) 0 = 0)
    (hybc : ∀ x₀ ∈ Set.Icc a₀ b₀, F (planarPt x₀ a₁) 1 = 0 ∧ F (planarPt x₀ b₁) 1 = 0) :
    rectBoundaryFlux a₀ b₀ a₁ b₁ F = 0 := by
  rw [rectBoundaryFlux_def]
  have i1 : (∫ x₁ in a₁..b₁, (F (planarPt b₀ x₁) 0 - F (planarPt a₀ x₁) 0)) = 0 := by
    refine (intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le h₁] at hx₁
    obtain ⟨ha, hb⟩ := hxbc x₁ hx₁
    rw [ha, hb, sub_zero]
  have i2 : (∫ x₀ in a₀..b₀, (F (planarPt x₀ b₁) 1 - F (planarPt x₀ a₁) 1)) = 0 := by
    refine (intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le h₀] at hx₀
    obtain ⟨ha, hb⟩ := hybc x₀ hx₀
    rw [ha, hb, sub_zero]
  rw [i1, i2, add_zero]

/-- **Paper's literal unsigned two-block edge-patch velocity cell problem** on
$\omega_l = K^- \cup K^+ = [a_0, b_0] \times [a_1, b_1]$ with shared vertical interface
$E_l = \{m_0\} \times [a_1, b_1]$ ($a_0 < m_0 < b_0$): requires $\lambda^{-1} \phi_i^v +
\nabla \phi_i^{pv} = 0$ and $\mathrm{div}(\phi_i^v) = \sigma$ on $K^-$ and $K^+$, zero normal
flux on $\partial \omega_l$, $\phi_i^v \cdot e_1 = \psi_i(c)$ on $E_l$, and the **same-sign**
compatibility condition $\int_{K^-} \sigma = \int_{E_l} \psi_i(c)$ **and**
$\int_{K^+} \sigma = \int_{E_l} \psi_i(c)$. -/
def IsUnsignedEdgePatchCellSolutionOn {N : ℕ} (I : Fin N → Set ℝ)
    (a₀ m₀ b₀ a₁ b₁ : ℝ) (lam c σ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pv : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin N) : Prop :=
  (∀ x ∈ planarRect a₀ m₀ a₁ b₁ ∪ planarRect m₀ b₀ a₁ b₁,
    DifferentiableAt ℝ φ_v x ∧ DifferentiableAt ℝ φ_pv x ∧ lam x ≠ 0 ∧
      (lam x)⁻¹ • φ_v x + gradient φ_pv x = 0 ∧ TauCeti.PDE.pointwiseDiv φ_v x = σ x) ∧
    (∀ x₁ ∈ Set.Icc a₁ b₁,
      φ_v (planarPt a₀ x₁) 0 = 0 ∧ φ_v (planarPt b₀ x₁) 0 = 0 ∧
      φ_v (planarPt m₀ x₁) 0 = continuumIndicator I i (c (planarPt m₀ x₁))) ∧
    (∀ x₀ ∈ Set.Icc a₀ b₀, φ_v (planarPt x₀ a₁) 1 = 0 ∧ φ_v (planarPt x₀ b₁) 1 = 0) ∧
    (∫ x in planarRect a₀ m₀ a₁ b₁, σ x) =
      (∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) ∧
    (∫ x in planarRect m₀ b₀ a₁ b₁, σ x) =
      ∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))

/-- Definitional formula for `IsUnsignedEdgePatchCellSolutionOn`. -/
theorem isUnsignedEdgePatchCellSolutionOn_def {N : ℕ} (I : Fin N → Set ℝ)
    (a₀ m₀ b₀ a₁ b₁ : ℝ) (lam c σ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pv : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin N) :
    IsUnsignedEdgePatchCellSolutionOn I a₀ m₀ b₀ a₁ b₁ lam c σ φ_v φ_pv i =
      ((∀ x ∈ planarRect a₀ m₀ a₁ b₁ ∪ planarRect m₀ b₀ a₁ b₁,
        DifferentiableAt ℝ φ_v x ∧ DifferentiableAt ℝ φ_pv x ∧ lam x ≠ 0 ∧
          (lam x)⁻¹ • φ_v x + gradient φ_pv x = 0 ∧ TauCeti.PDE.pointwiseDiv φ_v x = σ x) ∧
        (∀ x₁ ∈ Set.Icc a₁ b₁,
          φ_v (planarPt a₀ x₁) 0 = 0 ∧ φ_v (planarPt b₀ x₁) 0 = 0 ∧
          φ_v (planarPt m₀ x₁) 0 = continuumIndicator I i (c (planarPt m₀ x₁))) ∧
        (∀ x₀ ∈ Set.Icc a₀ b₀, φ_v (planarPt x₀ a₁) 1 = 0 ∧ φ_v (planarPt x₀ b₁) 1 = 0) ∧
        (∫ x in planarRect a₀ m₀ a₁ b₁, σ x) =
          (∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) ∧
        (∫ x in planarRect m₀ b₀ a₁ b₁, σ x) =
          ∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) := rfl

/-- Unfolding characterization of `IsUnsignedEdgePatchCellSolutionOn`. -/
@[simp, grind =]
theorem isUnsignedEdgePatchCellSolutionOn_iff {N : ℕ} {I : Fin N → Set ℝ}
    {a₀ m₀ b₀ a₁ b₁ : ℝ} {lam c σ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ_v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ_pv : EuclideanSpace ℝ (Fin 2) → ℝ} {i : Fin N} :
    IsUnsignedEdgePatchCellSolutionOn I a₀ m₀ b₀ a₁ b₁ lam c σ φ_v φ_pv i ↔
      (∀ x ∈ planarRect a₀ m₀ a₁ b₁ ∪ planarRect m₀ b₀ a₁ b₁,
        DifferentiableAt ℝ φ_v x ∧ DifferentiableAt ℝ φ_pv x ∧ lam x ≠ 0 ∧
          (lam x)⁻¹ • φ_v x + gradient φ_pv x = 0 ∧ TauCeti.PDE.pointwiseDiv φ_v x = σ x) ∧
        (∀ x₁ ∈ Set.Icc a₁ b₁,
          φ_v (planarPt a₀ x₁) 0 = 0 ∧ φ_v (planarPt b₀ x₁) 0 = 0 ∧
          φ_v (planarPt m₀ x₁) 0 = continuumIndicator I i (c (planarPt m₀ x₁))) ∧
        (∀ x₀ ∈ Set.Icc a₀ b₀, φ_v (planarPt x₀ a₁) 1 = 0 ∧ φ_v (planarPt x₀ b₁) 1 = 0) ∧
        (∫ x in planarRect a₀ m₀ a₁ b₁, σ x) =
          (∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) ∧
        (∫ x in planarRect m₀ b₀ a₁ b₁, σ x) =
          ∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁)) := Iff.rfl

/-- **Outward-normal signed two-block edge-patch velocity cell problem** (for piecewise-$C^1$
$H(\mathrm{div})$ fluxes $\phi_i^v = (\phi_i^{v,-}, \phi_i^{v,+})$): requires $\lambda^{-1} \phi_i^v
+ \nabla \phi_i^{pv} = 0$ and $\mathrm{div}(\phi_i^v) = \sigma$ on each open half-block interior
with normal trace continuity across $E_l$, zero normal flux on $\partial \omega_l$,
$\phi_i^v \cdot e_1 = \psi_i(c)$ on $E_l$, and opposing-sign Green–Gauss compatibility
$\int_{K^-} \sigma = +\int_{E_l} \psi_i(c)$ and $\int_{K^+} \sigma = -\int_{E_l} \psi_i(c)$. -/
def IsSignedEdgePatchCellSolutionOn {N : ℕ} (I : Fin N → Set ℝ)
    (a₀ m₀ b₀ a₁ b₁ : ℝ) (lam c σ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_vL φ_vR : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pv : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin N) : Prop :=
  (∀ x ∈ planarRect a₀ m₀ a₁ b₁, x 0 < m₀ →
    DifferentiableAt ℝ φ_vL x ∧ DifferentiableAt ℝ φ_pv x ∧ lam x ≠ 0 ∧
      (lam x)⁻¹ • φ_vL x + gradient φ_pv x = 0 ∧ TauCeti.PDE.pointwiseDiv φ_vL x = σ x) ∧
    (∀ x ∈ planarRect m₀ b₀ a₁ b₁, m₀ < x 0 →
      DifferentiableAt ℝ φ_vR x ∧ DifferentiableAt ℝ φ_pv x ∧ lam x ≠ 0 ∧
        (lam x)⁻¹ • φ_vR x + gradient φ_pv x = 0 ∧ TauCeti.PDE.pointwiseDiv φ_vR x = σ x) ∧
    (∀ x₁ ∈ Set.Icc a₁ b₁,
      φ_vL (planarPt a₀ x₁) 0 = 0 ∧ φ_vR (planarPt b₀ x₁) 0 = 0 ∧
      φ_vL (planarPt m₀ x₁) 0 = continuumIndicator I i (c (planarPt m₀ x₁)) ∧
      φ_vR (planarPt m₀ x₁) 0 = continuumIndicator I i (c (planarPt m₀ x₁))) ∧
    (∀ x₀ ∈ Set.Icc a₀ m₀, φ_vL (planarPt x₀ a₁) 1 = 0 ∧ φ_vL (planarPt x₀ b₁) 1 = 0) ∧
    (∀ x₀ ∈ Set.Icc m₀ b₀, φ_vR (planarPt x₀ a₁) 1 = 0 ∧ φ_vR (planarPt x₀ b₁) 1 = 0) ∧
    (∫ x in planarRect a₀ m₀ a₁ b₁, σ x) =
      (∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) ∧
    (∫ x in planarRect m₀ b₀ a₁ b₁, σ x) =
      -(∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁)))

/-- Definitional formula for `IsSignedEdgePatchCellSolutionOn`. -/
theorem isSignedEdgePatchCellSolutionOn_def {N : ℕ} (I : Fin N → Set ℝ)
    (a₀ m₀ b₀ a₁ b₁ : ℝ) (lam c σ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_vL φ_vR : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pv : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin N) :
    IsSignedEdgePatchCellSolutionOn I a₀ m₀ b₀ a₁ b₁ lam c σ φ_vL φ_vR φ_pv i =
      ((∀ x ∈ planarRect a₀ m₀ a₁ b₁, x 0 < m₀ →
        DifferentiableAt ℝ φ_vL x ∧ DifferentiableAt ℝ φ_pv x ∧ lam x ≠ 0 ∧
          (lam x)⁻¹ • φ_vL x + gradient φ_pv x = 0 ∧ TauCeti.PDE.pointwiseDiv φ_vL x = σ x) ∧
        (∀ x ∈ planarRect m₀ b₀ a₁ b₁, m₀ < x 0 →
          DifferentiableAt ℝ φ_vR x ∧ DifferentiableAt ℝ φ_pv x ∧ lam x ≠ 0 ∧
            (lam x)⁻¹ • φ_vR x + gradient φ_pv x = 0 ∧ TauCeti.PDE.pointwiseDiv φ_vR x = σ x) ∧
        (∀ x₁ ∈ Set.Icc a₁ b₁,
          φ_vL (planarPt a₀ x₁) 0 = 0 ∧ φ_vR (planarPt b₀ x₁) 0 = 0 ∧
          φ_vL (planarPt m₀ x₁) 0 = continuumIndicator I i (c (planarPt m₀ x₁)) ∧
          φ_vR (planarPt m₀ x₁) 0 = continuumIndicator I i (c (planarPt m₀ x₁))) ∧
        (∀ x₀ ∈ Set.Icc a₀ m₀, φ_vL (planarPt x₀ a₁) 1 = 0 ∧ φ_vL (planarPt x₀ b₁) 1 = 0) ∧
        (∀ x₀ ∈ Set.Icc m₀ b₀, φ_vR (planarPt x₀ a₁) 1 = 0 ∧ φ_vR (planarPt x₀ b₁) 1 = 0) ∧
        (∫ x in planarRect a₀ m₀ a₁ b₁, σ x) =
          (∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) ∧
        (∫ x in planarRect m₀ b₀ a₁ b₁, σ x) =
          -(∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁)))) := rfl

/-- Unfolding characterization of `IsSignedEdgePatchCellSolutionOn`. -/
@[simp, grind =]
theorem isSignedEdgePatchCellSolutionOn_iff {N : ℕ} {I : Fin N → Set ℝ}
    {a₀ m₀ b₀ a₁ b₁ : ℝ} {lam c σ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ_vL φ_vR : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ_pv : EuclideanSpace ℝ (Fin 2) → ℝ} {i : Fin N} :
    IsSignedEdgePatchCellSolutionOn I a₀ m₀ b₀ a₁ b₁ lam c σ φ_vL φ_vR φ_pv i ↔
      (∀ x ∈ planarRect a₀ m₀ a₁ b₁, x 0 < m₀ →
        DifferentiableAt ℝ φ_vL x ∧ DifferentiableAt ℝ φ_pv x ∧ lam x ≠ 0 ∧
          (lam x)⁻¹ • φ_vL x + gradient φ_pv x = 0 ∧ TauCeti.PDE.pointwiseDiv φ_vL x = σ x) ∧
        (∀ x ∈ planarRect m₀ b₀ a₁ b₁, m₀ < x 0 →
          DifferentiableAt ℝ φ_vR x ∧ DifferentiableAt ℝ φ_pv x ∧ lam x ≠ 0 ∧
            (lam x)⁻¹ • φ_vR x + gradient φ_pv x = 0 ∧ TauCeti.PDE.pointwiseDiv φ_vR x = σ x) ∧
        (∀ x₁ ∈ Set.Icc a₁ b₁,
          φ_vL (planarPt a₀ x₁) 0 = 0 ∧ φ_vR (planarPt b₀ x₁) 0 = 0 ∧
          φ_vL (planarPt m₀ x₁) 0 = continuumIndicator I i (c (planarPt m₀ x₁)) ∧
          φ_vR (planarPt m₀ x₁) 0 = continuumIndicator I i (c (planarPt m₀ x₁))) ∧
        (∀ x₀ ∈ Set.Icc a₀ m₀, φ_vL (planarPt x₀ a₁) 1 = 0 ∧ φ_vL (planarPt x₀ b₁) 1 = 0) ∧
        (∀ x₀ ∈ Set.Icc m₀ b₀, φ_vR (planarPt x₀ a₁) 1 = 0 ∧ φ_vR (planarPt x₀ b₁) 1 = 0) ∧
        (∫ x in planarRect a₀ m₀ a₁ b₁, σ x) =
          (∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) ∧
        (∫ x in planarRect m₀ b₀ a₁ b₁, σ x) =
          -(∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) := Iff.rfl

/-- **High-contrast two-block edge-patch specialization** with divergence source
$\sigma(x) = \theta_i^{v,-} \psi_i(c(x))$ on $K^-$ and $\theta_i^{v,+} \psi_i(c(x))$ on $K^+$. -/
def edgePatchHighContrastSource {N : ℕ} (I : Fin N → Set ℝ) (m₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin N) (θL θR : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (if x 0 < m₀ then θL else θR) * continuumIndicator I i (c x)

/-- Pointwise evaluation formula for `edgePatchHighContrastSource`. -/
@[simp, grind =]
theorem edgePatchHighContrastSource_apply {N : ℕ} (I : Fin N → Set ℝ) (m₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin N) (θL θR : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    edgePatchHighContrastSource I m₀ c i θL θR x =
      (if x 0 < m₀ then θL else θR) * continuumIndicator I i (c x) := rfl

/-- Definitional alias for `edgePatchHighContrastSource_apply`. -/
alias edgePatchHighContrastSource_def := edgePatchHighContrastSource_apply

/-- **Green–Gauss signed divergence identity on the two-block patch.** For any $C^1$ flux
$\phi_i^v$ on $\omega_l = K^- \cup K^+$ satisfying $\phi_i^v \cdot n = 0$ on $\partial \omega_l$
and $\phi_i^v(m_0, x_1)_0 = \psi_i(c(m_0, x_1))$ on $E_l$, we necessarily have
$\int_{K^-} \mathrm{div}\,\phi_i^v = +\int_{E_l} \psi_i(c)$,
$\int_{K^+} \mathrm{div}\,\phi_i^v = -\int_{E_l} \psi_i(c)$, and
$\int_{\omega_l} \mathrm{div}\,\phi_i^v = 0$. -/
theorem greenGauss_edgePatch_flux_identities {N : ℕ} {I : Fin N → Set ℝ}
    {a₀ m₀ b₀ a₁ b₁ : ℝ} (ham : a₀ ≤ m₀) (hmb : m₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ_v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {i : Fin N}
    (hφ : ContDiff ℝ 1 φ_v)
    (hbc_x : ∀ x₁ ∈ Set.Icc a₁ b₁,
      φ_v (planarPt a₀ x₁) 0 = 0 ∧ φ_v (planarPt b₀ x₁) 0 = 0 ∧
      φ_v (planarPt m₀ x₁) 0 = continuumIndicator I i (c (planarPt m₀ x₁)))
    (hbc_y : ∀ x₀ ∈ Set.Icc a₀ b₀, φ_v (planarPt x₀ a₁) 1 = 0 ∧ φ_v (planarPt x₀ b₁) 1 = 0) :
    (∫ x in planarRect a₀ m₀ a₁ b₁, TauCeti.PDE.pointwiseDiv φ_v x) =
        (∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) ∧
      (∫ x in planarRect m₀ b₀ a₁ b₁, TauCeti.PDE.pointwiseDiv φ_v x) =
        -(∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) ∧
      (∫ x in planarRect a₀ b₀ a₁ b₁, TauCeti.PDE.pointwiseDiv φ_v x) = 0 := by
  have hL : (∫ x in planarRect a₀ m₀ a₁ b₁, TauCeti.PDE.pointwiseDiv φ_v x) =
      ∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁)) := by
    rw [setIntegral_pointwiseDiv_planarRect_eq_rectBoundaryFlux ham h₁ hφ, rectBoundaryFlux_def]
    have i1 : (∫ x₁ in a₁..b₁, (φ_v (planarPt m₀ x₁) 0 - φ_v (planarPt a₀ x₁) 0)) =
        ∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁)) := by
      refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
      rw [Set.uIcc_of_le h₁] at hx₁
      obtain ⟨ha, _, hm⟩ := hbc_x x₁ hx₁
      rw [ha, hm, sub_zero]
    have i2 : (∫ x₀ in a₀..m₀, (φ_v (planarPt x₀ b₁) 1 - φ_v (planarPt x₀ a₁) 1)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := a₀) (b := m₀) (μ := volume)]
      refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
      rw [Set.uIcc_of_le ham] at hx₀
      obtain ⟨ha, hb⟩ := hbc_y x₀ ⟨hx₀.1, le_trans hx₀.2 hmb⟩
      rw [ha, hb, sub_zero]
    rw [i1, i2, add_zero]
  have hR : (∫ x in planarRect m₀ b₀ a₁ b₁, TauCeti.PDE.pointwiseDiv φ_v x) =
      -(∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) := by
    rw [setIntegral_pointwiseDiv_planarRect_eq_rectBoundaryFlux hmb h₁ hφ, rectBoundaryFlux_def]
    have i1 : (∫ x₁ in a₁..b₁, (φ_v (planarPt b₀ x₁) 0 - φ_v (planarPt m₀ x₁) 0)) =
        -(∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
      rw [Set.uIcc_of_le h₁] at hx₁
      obtain ⟨_, hb, hm⟩ := hbc_x x₁ hx₁
      rw [hb, hm, zero_sub]
    have i2 : (∫ x₀ in m₀..b₀, (φ_v (planarPt x₀ b₁) 1 - φ_v (planarPt x₀ a₁) 1)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := m₀) (b := b₀) (μ := volume)]
      refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
      rw [Set.uIcc_of_le hmb] at hx₀
      obtain ⟨ha, hb⟩ := hbc_y x₀ ⟨le_trans ham hx₀.1, hx₀.2⟩
      rw [ha, hb, sub_zero]
    rw [i1, i2, add_zero]
  have hW : (∫ x in planarRect a₀ b₀ a₁ b₁, TauCeti.PDE.pointwiseDiv φ_v x) = 0 := by
    rw [setIntegral_pointwiseDiv_planarRect_eq_rectBoundaryFlux (le_trans ham hmb) h₁ hφ]
    exact rectBoundaryFlux_eq_zero_of_walls (le_trans ham hmb) h₁
      (fun x₁ hx₁ ↦ ⟨(hbc_x x₁ hx₁).1, (hbc_x x₁ hx₁).2.1⟩) hbc_y
  exact ⟨hL, hR, hW⟩

/-- **General impossibility theorem for `IsUnsignedEdgePatchCellSolutionOn`.** Whenever the
interface integral $\int_{E_l} \psi_i(c) > 0$, no $C^1$ pair $(\phi_i^v, \phi_i^{pv})$ on
$\omega_l = K^- \cup K^+$ can satisfy `IsUnsignedEdgePatchCellSolutionOn`. -/
theorem not_exists_unsignedEdgePatchCellSolution_of_pos_edgeFlux {N : ℕ} {I : Fin N → Set ℝ}
    {a₀ m₀ b₀ a₁ b₁ : ℝ} (ham : a₀ ≤ m₀) (hmb : m₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    {lam c σ : EuclideanSpace ℝ (Fin 2) → ℝ} {i : Fin N}
    (hpos : 0 < ∫ x₁ in a₁..b₁, continuumIndicator I i (c (planarPt m₀ x₁)))
    (φ_v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pv : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ_v) :
    ¬ IsUnsignedEdgePatchCellSolutionOn I a₀ m₀ b₀ a₁ b₁ lam c σ φ_v φ_pv i := by
  intro hsol
  rw [isUnsignedEdgePatchCellSolutionOn_iff] at hsol
  obtain ⟨hpde, hbc_x, hbc_y, _, hR_eq⟩ := hsol
  have hgg := greenGauss_edgePatch_flux_identities ham hmb h₁ hφ hbc_x hbc_y
  have hcongr : (∫ x in planarRect m₀ b₀ a₁ b₁, TauCeti.PDE.pointwiseDiv φ_v x) =
      ∫ x in planarRect m₀ b₀ a₁ b₁, σ x :=
    MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun x hx ↦
      (hpde x (Or.inr hx)).2.2.2.2
  rw [hcongr, hR_eq] at hgg
  linarith [hgg.2.1]

/-- **Concrete standing-assumption impossibility counterexample on $\omega_1 = K_0 \cup K_1$.**
On $\omega_1 = \mathrm{coarseBlock}\;0 \cup \mathrm{coarseBlock}\;1 = [0, 9/5] \times [0, 3]$
sharing edge $E_1 = \{9/10\} \times [0, 3]$, with unit mobility $\lambda \equiv 1$ and smooth
concentration $c(x) = (1 + \sin(x_1)) / 2$ (so $c(9/10, y) \in [0, 1]$ and
$\int_0^3 \psi_0(c(9/10, y))\,dy > 0$), no $C^1$ pair $(\phi_0^v, \phi_0^{pv})$ satisfies
`IsUnsignedEdgePatchCellSolutionOn` for any $\sigma$. -/
theorem not_exists_unsignedEdgePatchCellSolution_coarsePatchOne
    (σ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pv : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ_v) :
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 + Real.sin (x 1)) / 2
    ¬ IsUnsignedEdgePatchCellSolutionOn dualContinuumIntervals 0 (9 / 10) (9 / 5) 0 3
        (fun _ ↦ 1) c σ φ_v φ_pv 0 := by
  intro c
  have hpos : 0 < ∫ x₁ in (0 : ℝ)..3, continuumIndicator dualContinuumIntervals 0
      (c (planarPt (9 / 10) x₁)) := by
    have hcongr : (∫ x₁ in (0 : ℝ)..3, continuumIndicator dualContinuumIntervals 0
          (c (planarPt (9 / 10) x₁))) =
        ∫ x₁ in (0 : ℝ)..3, continuumIndicator dualContinuumIntervals 0
          ((1 + Real.sin x₁) / 2) :=
      intervalIntegral.integral_congr fun x₁ _ ↦ by simp [c]
    rw [hcongr]
    have hs_eq : (fun x₁ : ℝ ↦ continuumIndicator dualContinuumIntervals 0 ((1 + Real.sin x₁) / 2))
        = by classical
          exact ((fun x₁ : ℝ ↦ (1 + Real.sin x₁) / 2) ⁻¹' Set.Icc (1 / 2 : ℝ) 1).indicator
            (fun _ ↦ (1 : ℝ)) := by
      classical
      ext x₁
      rw [continuumIndicator_def, dualContinuumIntervals_zero, Set.indicator_apply,
        Set.indicator_apply]
      simp only [Set.mem_preimage]
    have hs_int : IntervalIntegrable
        (fun x₁ : ℝ ↦ continuumIndicator dualContinuumIntervals 0 ((1 + Real.sin x₁) / 2))
        volume 0 3 := by
      classical
      rw [hs_eq]
      have hmeas : MeasurableSet
          (((fun x₁ : ℝ ↦ (1 + Real.sin x₁) / 2) ⁻¹' Set.Icc (1 / 2 : ℝ) 1)) :=
        measurableSet_Icc.preimage
          ((measurable_const.add Real.measurable_sin).div_const 2)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact (integrableOn_const (by simp)).indicator hmeas
    have hge_one : (∫ _x₁ in (0 : ℝ)..3, (1 : ℝ)) ≤
        ∫ x₁ in (0 : ℝ)..3, continuumIndicator dualContinuumIntervals 0
          ((1 + Real.sin x₁) / 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hs_int
        fun x₁ hx₁ ↦ ?_
      have h3pi : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
      have hsin_nn : 0 ≤ Real.sin x₁ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx₁.1 (hx₁.2.trans h3pi)
      have hmem : (1 + Real.sin x₁) / 2 ∈ dualContinuumIntervals 0 := by
        rw [dualContinuumIntervals_zero, Set.mem_Icc]
        exact ⟨by linarith, by linarith [Real.sin_le_one x₁]⟩
      rw [continuumIndicator_mem hmem]
    have hconst3 : (∫ _x₁ in (0 : ℝ)..3, (1 : ℝ)) = 3 := by simp
    linarith
  exact not_exists_unsignedEdgePatchCellSolution_of_pos_edgeFlux (by norm_num) (by norm_num)
    (by norm_num) hpos φ_v φ_pv hφ

/-- **Concrete $C^1$ witness for `IsSignedEdgePatchCellSolutionOn` on $\omega_1 = K_0 \cup K_1$.**
With $a_0 = 0, m_0 = 9/10, b_0 = 9/5, a_1 = 0, b_1 = 3$, $\lambda \equiv 1$, $c \equiv 1$,
$\theta_L = 10/9$, $\theta_R = -10/9$, piecewise-affine flux
$\phi_0^{v,L}(x) = (10x_0/9, 0)$ and $\phi_0^{v,R}(x) = (10(9/5 - x_0)/9, 0)$, and quadratic
potential $\phi_0^{pv}$, `IsSignedEdgePatchCellSolutionOn` holds with
$\sigma = \text{edgePatchHighContrastSource } I\; (9/10)\; c\; 0\; (10/9)\; (-10/9)$. -/
theorem isSignedEdgePatchCellSolutionOn_coarsePatchOne_witness :
    let I := dualContinuumIntervals
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let σ := edgePatchHighContrastSource I (9 / 10) c 0 (10 / 9) (-10 / 9)
    let φ_vL : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ planarPt (10 / 9 * x 0) 0
    let φ_vR : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ planarPt (10 / 9 * (9 / 5 - x 0)) 0
    let φ_pv : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ if x 0 ≤ 9 / 10 then -(5 / 9) * (x 0) ^ 2 else (5 / 9) * (9 / 5 - x 0) ^ 2 - 9 / 10
    IsSignedEdgePatchCellSolutionOn I 0 (9 / 10) (9 / 5) 0 3 (fun _ ↦ 1) c σ φ_vL φ_vR φ_pv 0 := by
  intro I c σ φ_vL φ_vR φ_pv
  have hc0 : (1 : ℝ) ∈ dualContinuumIntervals 0 := by
    rw [dualContinuumIntervals_zero]; norm_num
  have hind1 : continuumIndicator I 0 1 = 1 := continuumIndicator_mem hc0
  have hL_cd : ContDiff ℝ ∞ φ_vL := by
    have h : φ_vL = fun x ↦ (10 / 9 * x 0) • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext x i; fin_cases i <;> simp [φ_vL]
    rw [h]
    exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).smul
      contDiff_const
  have hR_cd : ContDiff ℝ ∞ φ_vR := by
    have h : φ_vR = fun x ↦ (10 / 9 * (9 / 5 - x 0)) • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext x i; fin_cases i <;> simp [φ_vR]
    rw [h]
    exact (contDiff_const.mul (contDiff_const.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).smul contDiff_const
  have hdiv_proj : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.PDE.pointwiseDiv
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x =
        1 := fun x ↦ by
    have hlin : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.smul_const _
    rw [TauCeti.PDE.pointwiseDiv_eq_sum_coordPartial hlin.differentiableAt, Fin.sum_univ_two]
    have hf0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ((y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
      ext y; simp
    have hf1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ((y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) = fun _ ↦ 0 := by
      ext y; simp
    have hc0' : TauCeti.PDE.coordPartial (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 x = 1 := by
      rw [TauCeti.PDE.coordPartial_def,
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv]
      simp
    have hc1' : TauCeti.PDE.coordPartial (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 1 x = 0 := by
      rw [TauCeti.PDE.coordPartial_def, fderiv_const_apply]
      simp
    rw [hf0, hf1, hc0', hc1', add_zero]
  refine ⟨fun x _ hx_lt ↦ ?_, fun x _ hx_gt ↦ ?_, fun x₁ _ ↦ ?_, fun x₀ _ ↦ ?_,
      fun x₀ _ ↦ ?_, ?_, ?_⟩
  · have hopen : {y : EuclideanSpace ℝ (Fin 2) | y 0 < 9 / 10} ∈ 𝓝 x :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds
        hx_lt
    have hev : φ_pv =ᶠ[𝓝 x] fun y ↦ -(5 / 9 : ℝ) * (y 0) ^ 2 := by
      filter_upwards [hopen] with y hy
      simp [φ_pv, hy.le]
    have hd : HasDerivAt (fun t : ℝ ↦ -(5 / 9 : ℝ) * t ^ 2) (-(10 / 9 : ℝ) * x 0) (x 0) := by
      have h := (hasDerivAt_pow 2 (x 0)).const_mul (-(5 / 9 : ℝ))
      exact h.congr_deriv (by ring)
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(5 / 9 : ℝ) * (y 0) ^ 2)
        ((-(10 / 9 : ℝ) * x 0) • EuclideanSpace.single (0 : Fin 2) 1) x :=
      HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (x := x)
        hd (hasGradientAt_fin2_proj 0 x)
    have hdiff_pv : DifferentiableAt ℝ φ_pv x :=
      (hev.differentiableAt_iff.mpr hg.differentiableAt)
    have hgrad_pv : gradient φ_pv x = (-(10 / 9 : ℝ) * x 0) • EuclideanSpace.single (0 : Fin 2) 1 :=
      (Filter.EventuallyEq.gradient_eq hev).trans hg.gradient
    have hdivL : TauCeti.PDE.pointwiseDiv φ_vL x = 10 / 9 := by
      have hφ_eq : φ_vL = (10 / 9 : ℝ) • fun y : EuclideanSpace ℝ (Fin 2) ↦
          (y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext y i; fin_cases i <;> simp [φ_vL]
      have hdiff_proj : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.smul_const _).differentiableAt
      rw [hφ_eq, TauCeti.PDE.pointwiseDiv_apply, fderiv_const_smul hdiff_proj,
        ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
      have hd1 := hdiv_proj x
      rw [TauCeti.PDE.pointwiseDiv_apply] at hd1
      rw [hd1, mul_one]
    refine ⟨hL_cd.differentiable (by simp) x, hdiff_pv, one_ne_zero, ?_, ?_⟩
    · rw [inv_one, one_smul, hgrad_pv]
      ext i; fin_cases i <;> simp [φ_vL]
    · rw [hdivL]
      simp [σ, hx_lt, c, hind1]
  · have hopen : {y : EuclideanSpace ℝ (Fin 2) | 9 / 10 < y 0} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
        hx_gt
    have hev : φ_pv =ᶠ[𝓝 x] fun y ↦ (5 / 9 : ℝ) * (9 / 5 - y 0) ^ 2 - 9 / 10 := by
      filter_upwards [hopen] with y hy
      simp [φ_pv, not_le.mpr hy]
    have hd : HasDerivAt (fun t : ℝ ↦ (5 / 9 : ℝ) * (9 / 5 - t) ^ 2 - 9 / 10)
        (-(10 / 9 : ℝ) * (9 / 5 - x 0)) (x 0) := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 9 / 5 - t) (-1) (x 0) :=
        ((hasDerivAt_const (x 0) (9 / 5 : ℝ)).sub (hasDerivAt_id (x 0))).congr_deriv (by ring)
      have hsq := (hsub.pow 2).const_mul (5 / 9 : ℝ) |>.sub_const (9 / 10 : ℝ)
      exact hsq.congr_deriv (by ring)
    have hg : HasGradientAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (5 / 9 : ℝ) * (9 / 5 - y 0) ^ 2 - 9 / 10)
        ((-(10 / 9 : ℝ) * (9 / 5 - x 0)) • EuclideanSpace.single (0 : Fin 2) 1) x :=
      HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (x := x)
        hd (hasGradientAt_fin2_proj 0 x)
    have hdiff_pv : DifferentiableAt ℝ φ_pv x :=
      (hev.differentiableAt_iff.mpr hg.differentiableAt)
    have hgrad_pv : gradient φ_pv x =
        (-(10 / 9 : ℝ) * (9 / 5 - x 0)) • EuclideanSpace.single (0 : Fin 2) 1 :=
      (Filter.EventuallyEq.gradient_eq hev).trans hg.gradient
    have hdivR : TauCeti.PDE.pointwiseDiv φ_vR x = -(10 / 9 : ℝ) := by
      have hφ_eq : φ_vR = fun y : EuclideanSpace ℝ (Fin 2) ↦
          (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
            ((10 / 9 : ℝ) • fun z : EuclideanSpace ℝ (Fin 2) ↦
              (z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y := by
        ext y i; fin_cases i <;> simp [φ_vR]; ring
      have hdiff_proj : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.smul_const _).differentiableAt
      have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
              ((10 / 9 : ℝ) • fun z : EuclideanSpace ℝ (Fin 2) ↦
                (z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y) x =
          -((10 / 9 : ℝ) • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x) := by
        rw [fderiv_const_sub, fderiv_const_smul hdiff_proj]
      rw [hφ_eq, TauCeti.PDE.pointwiseDiv_apply, hfd,
        ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.toLinearMap_smul,
        map_neg, map_smul, smul_eq_mul]
      have hd1 := hdiv_proj x
      rw [TauCeti.PDE.pointwiseDiv_apply] at hd1
      rw [hd1, mul_one]
    refine ⟨hR_cd.differentiable (by simp) x, hdiff_pv, one_ne_zero, ?_, ?_⟩
    · rw [inv_one, one_smul, hgrad_pv]
      ext i; fin_cases i <;> simp [φ_vR]
    · rw [hdivR]
      simp [σ, not_lt.mpr hx_gt.le, c, hind1]
      norm_num
  · refine ⟨by simp [φ_vL], by simp [φ_vR], ?_, ?_⟩
    · simp [φ_vL, c, hind1]
    · simp [φ_vR, c, hind1]; norm_num
  · simp [φ_vL]
  · simp [φ_vR]
  · have hcongr : (∫ x in planarRect 0 (9 / 10) 0 3, σ x) =
        ∫ _x in planarRect 0 (9 / 10) 0 3, (10 / 9 : ℝ) := by
      refine MeasureTheory.setIntegral_congr_ae (measurableSet_planarRect _ _ _ _) ?_
      filter_upwards [ae_coord_ne_ep 0 (9 / 10)] with x hx_ne hxR
      have hxlt : x 0 < 9 / 10 := lt_of_le_of_ne (mem_planarRect_iff.mp hxR).1.2 hx_ne
      simp [σ, hxlt, c, hind1]
    rw [hcongr, setIntegral_const_planarRect (by norm_num) (by norm_num)]
    have hline : (∫ _x₁ in (0 : ℝ)..3, continuumIndicator I 0 (c (planarPt (9 / 10) _x₁))) = 3 := by
      simp [c, hind1]
    rw [hline]; norm_num
  · have hcongr : (∫ x in planarRect (9 / 10) (9 / 5) 0 3, σ x) =
        ∫ _x in planarRect (9 / 10) (9 / 5) 0 3, (-(10 / 9 : ℝ)) :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun x hx ↦ by
        rw [mem_planarRect_iff] at hx
        have hnlt : ¬ x 0 < 9 / 10 := not_lt.mpr hx.1.1
        simp [σ, hnlt, c, hind1]; ring
    rw [hcongr, setIntegral_const_planarRect (by norm_num) (by norm_num)]
    have hline : (∫ _x₁ in (0 : ℝ)..3, continuumIndicator I 0 (c (planarPt (9 / 10) _x₁))) = 3 := by
      simp [c, hind1]
    rw [hline]; norm_num

/-- **Constructive existence witness for `IsSignedEdgePatchCellSolutionOn` on
$\omega_1 = K_0 \cup K_1$**, packaging `isSignedEdgePatchCellSolutionOn_coarsePatchOne_witness`. -/
theorem exists_signedEdgePatchCellSolution_coarsePatchOne :
    let I := dualContinuumIntervals
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let σ := edgePatchHighContrastSource I (9 / 10) c 0 (10 / 9) (-10 / 9)
    ∃ φ_vL φ_vR φ_pv,
      IsSignedEdgePatchCellSolutionOn I 0 (9 / 10) (9 / 5) 0 3 (fun _ ↦ 1) c σ φ_vL φ_vR φ_pv
        0 :=
  ⟨_, _, _, isSignedEdgePatchCellSolutionOn_coarsePatchOne_witness⟩

end EdgePatchCellProblems

end Papers.arxiv_2511_11874

end
