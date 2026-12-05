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
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Simplified Local Block Cell Problems

This module formalizes under standard Lean axioms the simplified single-block local cell problems
of `arXiv:2511.11874` (`arXiv:2511.11874v1`; two-block edge-patch velocity cell problems and signed
interface compatibility are formalized in `Papers.arxiv_2511_11874.EdgePatchCells`):

1. **Gravity buoyancy block cell problem**: weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$
   predicates `IsGravityBlockCellEqOn` and `IsGravityBlockCellSolutionOn`, hydrostatic equilibrium
   solutions, a smooth rotational stream-function field, and a genuine **two-continuum $1000:1$
   high-contrast witness** (`isGravityBlockCellSolutionOn_twoContinuum_witness`) on `coarseBlock 0`
   exhibiting interior non-differentiable kinks across the continuum interface.
2. **Vertical inter-continuum exchange cell problem**: weak $H(\mathrm{div}) \times
   H^1_{\mathrm{loc}}$ predicates `IsVerticalExchangeCellEqOn` and
   `IsVerticalExchangeCellSolutionOn`, unconditional weak Green–Gauss compatibility
   `verticalExchangeCell_theta_eq_div` ($\theta^{w,l} = |\Omega_0| / |\Omega_1|$ with zero $C^1$
   flux regularity hypothesis), and a two-continuum $1000:1$ high-contrast piecewise-$C^1$
   $H(\mathrm{div})$ tent-flux witness (`verticalExchangeCell_piecewiseSmooth_witness`) solving
   `IsVerticalExchangeCellSolutionOn` on `coarseBlock 0`.

## Main declarations

* `Papers.arxiv_2511_11874.IsGravityBlockCellEqOn`,
  `Papers.arxiv_2511_11874.IsGravityBlockCellSolutionOn`,
  `Papers.arxiv_2511_11874.isGravityBlockCellSolutionOn_twoContinuum_witness`,
  `Papers.arxiv_2511_11874.IsVerticalExchangeCellEqOn`,
  `Papers.arxiv_2511_11874.IsVerticalExchangeCellSolutionOn`,
  `Papers.arxiv_2511_11874.verticalExchangeCell_theta_eq_div`,
  `Papers.arxiv_2511_11874.verticalExchangeCell_piecewiseSmooth_witness`.

## Source correspondence

* `paper6.tex`, lines 685–693 and 991–999:
  gravity buoyancy block cell problem and vertical inter-continuum exchange cell problem.

## Formalization Notes

None. (See `Papers.arxiv_2511_11874.EdgePatchCells` and `README.md#formalization-notes`
Section 2 for the two-block edge-patch velocity cell sign discrepancy on lines 684 and 990.)
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### Simplified local cell problems and edge-patch compatibility -/

section SimplifiedCellProblems

private lemma hasGradientAt_fin2_proj (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y m) (EuclideanSpace.single m 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, PiLp.proj_apply]
  fin_cases m <;> simp

private lemma ae_coord_ne_sc (m : Fin 2) (r : ℝ) : ∀ᵐ x : Euc(2) ∂volume, x m ≠ r := by
  rw [MeasureTheory.ae_iff]
  have hker : LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single m (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap := by rw [htop]; trivial
    simp at hmem
  have haa := MeasureTheory.Measure.addHaar_submodule volume
    (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap) hker
  have hshift : {x : Euc(2) | ¬ x m ≠ r} =
      (fun x : Euc(2) ↦ x + r • EuclideanSpace.single m (1 : ℝ)) ''
        (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap : Set Euc(2)) := by
    ext x; simp only [not_not, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    refine ⟨fun hxr ↦ ⟨x - r • EuclideanSpace.single m (1 : ℝ), ?_, by simp⟩,
      fun ⟨y, hy, hx⟩ ↦ ?_⟩
    · change (x - r • EuclideanSpace.single m (1 : ℝ)) m = 0; simp [hxr]
    · subst hx; change y m = 0 at hy; simp [hy]
  rw [hshift, Set.image_add_right, MeasureTheory.measure_preimage_add_right]
  exact haa

private lemma mem_interior_planarRect_sc {a₀ b₀ a₁ b₁ : ℝ} {x : Euc(2)}
    (h0 : x 0 ∈ Set.Ioo a₀ b₀) (h1 : x 1 ∈ Set.Ioo a₁ b₁) :
    x ∈ interior (planarRect a₀ b₀ a₁ b₁) := by
  let U : Set Euc(2) := {y | y 0 ∈ Set.Ioo a₀ b₀ ∧ y 1 ∈ Set.Ioo a₁ b₁}
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  exact mem_interior.mpr ⟨U, fun y hy ↦ ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩, hU,
    ⟨h0, h1⟩⟩

/-- Weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ interior PDE equations for the gravity
buoyancy block cell problem on $K_l = [a_0, b_0] \times [a_1, b_1]$ (`paper6.tex`, lines 685–693):
across potentially discontinuous continuum indicators $\psi_i(c)$ and mobilities $\lambda(x)$,
requires continuous $H^1_{\mathrm{loc}}$ potential $\phi_i^{pc}$, integrable flux $\phi_i^{vc}$,
a.e. constitutive relation $\lambda(x)^{-1} \phi_i^{vc} + \nabla \phi_i^{pc} = \psi_i(c(x)) e_1$,
and distributional divergence-freeness $\mathrm{div}(\phi_i^{vc}) = 0$ on $\mathrm{int}(K_l)$. -/
def IsGravityBlockCellEqOn {N : ℕ} (I : Fin N → Set ℝ) (a₀ b₀ a₁ b₁ : ℝ)
    (lam c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_vc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pc : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin N) : Prop :=
  let R := planarRect a₀ b₀ a₁ b₁
  ContinuousOn φ_pc R ∧
    TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ φ_pc (fderiv ℝ φ_pc) ∧
    IntegrableOn φ_vc R volume ∧
    (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ φ_pc x ∧ lam x ≠ 0 ∧
      (lam x)⁻¹ • φ_vc x + gradient φ_pc x = continuumIndicator I i (c x) • gravityUnitVec 2) ∧
    ∀ q : 𝓓(⟨interior R, isOpen_interior⟩, ℝ),
      ∫ x in interior R, ⟪φ_vc x, gradient (q : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0

/-- Definitional formula for `IsGravityBlockCellEqOn`. -/
theorem isGravityBlockCellEqOn_def {N : ℕ} (I : Fin N → Set ℝ) (a₀ b₀ a₁ b₁ : ℝ)
    (lam c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_vc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pc : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin N) :
    IsGravityBlockCellEqOn I a₀ b₀ a₁ b₁ lam c φ_vc φ_pc i =
      (let R := planarRect a₀ b₀ a₁ b₁
      ContinuousOn φ_pc R ∧
        TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ φ_pc (fderiv ℝ φ_pc) ∧
        IntegrableOn φ_vc R volume ∧
        (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ φ_pc x ∧ lam x ≠ 0 ∧
          (lam x)⁻¹ • φ_vc x + gradient φ_pc x =
            continuumIndicator I i (c x) • gravityUnitVec 2) ∧
        ∀ q : 𝓓(⟨interior R, isOpen_interior⟩, ℝ),
          ∫ x in interior R, ⟪φ_vc x, gradient (q : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0) := rfl

/-- Unfolding characterization of `IsGravityBlockCellEqOn`. -/
@[simp, grind =]
theorem isGravityBlockCellEqOn_iff {N : ℕ} {I : Fin N → Set ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    {lam c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ_vc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ_pc : EuclideanSpace ℝ (Fin 2) → ℝ} {i : Fin N} :
    IsGravityBlockCellEqOn I a₀ b₀ a₁ b₁ lam c φ_vc φ_pc i ↔
      let R := planarRect a₀ b₀ a₁ b₁
      ContinuousOn φ_pc R ∧
        TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ φ_pc (fderiv ℝ φ_pc) ∧
        IntegrableOn φ_vc R volume ∧
        (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ φ_pc x ∧ lam x ≠ 0 ∧
          (lam x)⁻¹ • φ_vc x + gradient φ_pc x =
            continuumIndicator I i (c x) • gravityUnitVec 2) ∧
        ∀ q : 𝓓(⟨interior R, isOpen_interior⟩, ℝ),
          ∫ x in interior R, ⟪φ_vc x, gradient (q : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 :=
  Iff.rfl

/-- Weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ gravity buoyancy block cell problem on
$K_l = [a_0, b_0] \times [a_1, b_1]$ (`paper6.tex`, lines 685–693), combining
`IsGravityBlockCellEqOn` with the weak Green–Gauss impermeable boundary condition
$\int_{K_l} \langle \phi_i^{vc}, \nabla q \rangle = 0$ for all $q \in C^1(\mathbb{R}^2, \mathbb{R})$
and vanishing normal wall traces $\phi_i^{vc} \cdot n = 0$ on $\partial K_l$. -/
def IsGravityBlockCellSolutionOn {N : ℕ} (I : Fin N → Set ℝ) (a₀ b₀ a₁ b₁ : ℝ)
    (lam c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_vc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pc : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin N) : Prop :=
  IsGravityBlockCellEqOn I a₀ b₀ a₁ b₁ lam c φ_vc φ_pc i ∧
    (∀ q : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 q →
      ∫ x in planarRect a₀ b₀ a₁ b₁, ⟪φ_vc x, gradient q x⟫_ℝ = 0) ∧
    (∀ x₁ ∈ Set.Icc a₁ b₁, φ_vc (planarPt a₀ x₁) 0 = 0 ∧ φ_vc (planarPt b₀ x₁) 0 = 0) ∧
    (∀ x₀ ∈ Set.Icc a₀ b₀, φ_vc (planarPt x₀ a₁) 1 = 0 ∧ φ_vc (planarPt x₀ b₁) 1 = 0)

/-- Definitional formula for `IsGravityBlockCellSolutionOn`. -/
theorem isGravityBlockCellSolutionOn_def {N : ℕ} (I : Fin N → Set ℝ) (a₀ b₀ a₁ b₁ : ℝ)
    (lam c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_vc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pc : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin N) :
    IsGravityBlockCellSolutionOn I a₀ b₀ a₁ b₁ lam c φ_vc φ_pc i =
      (IsGravityBlockCellEqOn I a₀ b₀ a₁ b₁ lam c φ_vc φ_pc i ∧
        (∀ q : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 q →
          ∫ x in planarRect a₀ b₀ a₁ b₁, ⟪φ_vc x, gradient q x⟫_ℝ = 0) ∧
        (∀ x₁ ∈ Set.Icc a₁ b₁, φ_vc (planarPt a₀ x₁) 0 = 0 ∧ φ_vc (planarPt b₀ x₁) 0 = 0) ∧
        (∀ x₀ ∈ Set.Icc a₀ b₀, φ_vc (planarPt x₀ a₁) 1 = 0 ∧ φ_vc (planarPt x₀ b₁) 1 = 0)) := rfl

/-- Unfolding characterization of `IsGravityBlockCellSolutionOn`. -/
@[simp, grind =]
theorem isGravityBlockCellSolutionOn_iff {N : ℕ} {I : Fin N → Set ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    {lam c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ_vc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ_pc : EuclideanSpace ℝ (Fin 2) → ℝ} {i : Fin N} :
    IsGravityBlockCellSolutionOn I a₀ b₀ a₁ b₁ lam c φ_vc φ_pc i ↔
      IsGravityBlockCellEqOn I a₀ b₀ a₁ b₁ lam c φ_vc φ_pc i ∧
        (∀ q : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 q →
          ∫ x in planarRect a₀ b₀ a₁ b₁, ⟪φ_vc x, gradient q x⟫_ℝ = 0) ∧
        (∀ x₁ ∈ Set.Icc a₁ b₁, φ_vc (planarPt a₀ x₁) 0 = 0 ∧ φ_vc (planarPt b₀ x₁) 0 = 0) ∧
        (∀ x₀ ∈ Set.Icc a₀ b₀, φ_vc (planarPt x₀ a₁) 1 = 0 ∧ φ_vc (planarPt x₀ b₁) 1 = 0) :=
  Iff.rfl

/-- Divergence–boundary compatibility `rectBoundaryFlux a₀ b₀ a₁ b₁ φ_vc = 0` for any
`IsGravityBlockCellSolutionOn`. -/
theorem rectBoundaryFlux_eq_zero_of_isGravityBlockCellSolutionOn {N : ℕ} {I : Fin N → Set ℝ}
    {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    {lam c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ_vc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ_pc : EuclideanSpace ℝ (Fin 2) → ℝ} {i : Fin N}
    (hsol : IsGravityBlockCellSolutionOn I a₀ b₀ a₁ b₁ lam c φ_vc φ_pc i) :
    rectBoundaryFlux a₀ b₀ a₁ b₁ φ_vc = 0 := by
  rw [isGravityBlockCellSolutionOn_iff] at hsol
  obtain ⟨_, _, hxbc, hybc⟩ := hsol
  rw [rectBoundaryFlux_def]
  have i1 : (∫ x₁ in a₁..b₁, (φ_vc (planarPt b₀ x₁) 0 - φ_vc (planarPt a₀ x₁) 0)) = 0 := by
    refine (intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le h₁] at hx₁
    obtain ⟨ha, hb⟩ := hxbc x₁ hx₁
    rw [ha, hb, sub_zero]
  have i2 : (∫ x₀ in a₀..b₀, (φ_vc (planarPt x₀ b₁) 1 - φ_vc (planarPt x₀ a₁) 1)) = 0 := by
    refine (intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le h₀] at hx₀
    obtain ⟨ha, hb⟩ := hybc x₀ hx₀
    rw [ha, hb, sub_zero]
  rw [i1, i2, add_zero]

/-- Hydrostatic equilibrium for horizontal continuum distributions: when $\psi_i(c(x)) = f(x_0)$
depends only on $x_0$ and $\phi_i^{pc}(x) = F(x_0)$ satisfies $F'(x_0) = f(x_0)$, the pair
$(\phi_i^{vc} \equiv 0, \phi_i^{pc})$ solves `IsGravityBlockCellSolutionOn`. -/
theorem isGravityBlockCellSolutionOn_hydrostatic_of_hasDerivAt {N : ℕ} {I : Fin N → Set ℝ}
    {a₀ b₀ a₁ b₁ : ℝ} {lam c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hlam : ∀ x ∈ planarRect a₀ b₀ a₁ b₁, lam x ≠ 0)
    {F f : ℝ → ℝ} (hF : ∀ x₀ ∈ Set.Icc a₀ b₀, HasDerivAt F (f x₀) x₀) {i : Fin N}
    (hind : ∀ x ∈ planarRect a₀ b₀ a₁ b₁, continuumIndicator I i (c x) = f (x 0)) :
    IsGravityBlockCellSolutionOn I a₀ b₀ a₁ b₁ lam c 0 (fun x ↦ F (x 0)) i := by
  let R := planarRect a₀ b₀ a₁ b₁
  let φ_pc : Euc(2) → ℝ := fun x ↦ F (x 0)
  have hlipR : LipschitzOnWith 1 φ_pc R := by
    by_cases h1 : a₁ ≤ b₁
    · have hlipF : LipschitzOnWith 1 F (Set.Icc a₀ b₀) := by
        refine (convex_Icc a₀ b₀).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (fun x₀ hx₀ ↦ (hF x₀ hx₀).hasDerivWithinAt) fun x₀ hx₀ ↦ ?_
        have hmem : planarPt x₀ a₁ ∈ R := by
          rw [mem_planarRect_iff, planarPt_zero, planarPt_one]
          exact ⟨hx₀, ⟨le_rfl, h1⟩⟩
        have hval := hind (planarPt x₀ a₁) hmem
        rw [planarPt_zero] at hval
        rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs, ← hval]
        by_cases hm : c (planarPt x₀ a₁) ∈ I i
        · rw [continuumIndicator_mem hm]; norm_num
        · rw [continuumIndicator_notMem hm]; norm_num
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [mem_planarRect_iff] at hx hy
      exact (hlipF.dist_le_mul (x 0) hx.1 (y 0) hy.1).trans
        (by
          simp only [NNReal.coe_one, one_mul, dist_eq_norm]
          exact PiLp.norm_apply_le (x - y) (0 : Fin 2))
    · refine LipschitzOnWith.of_dist_le_mul fun x hx _ _ ↦ ?_
      rw [mem_planarRect_iff] at hx
      exact False.elim (h1 (hx.2.1.trans hx.2.2))
  have hloc_lip : LocallyLipschitzOn (interior R) φ_pc := fun x hx ↦
    ⟨1, R, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx), hlipR⟩
  refine ⟨⟨hlipR.continuousOn,
    LocallyLipschitzOn.hasWeakFDerivOn_fderiv (Ω := ⟨interior R, isOpen_interior⟩) hloc_lip,
    integrableOn_zero, Filter.Eventually.of_forall fun x hx ↦ ?_, fun q ↦ by simp⟩,
    fun q _ ↦ by simp, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hx0 : x 0 ∈ Set.Icc a₀ b₀ := (mem_planarRect_iff.mp hx).1
  have hg : HasGradientAt φ_pc (f (x 0) • EuclideanSpace.single (0 : Fin 2) 1) x :=
    HasDerivAt.comp_hasGradientAt (g := fun y : Euc(2) ↦ y 0) (x := x)
      (hF (x 0) hx0) (hasGradientAt_fin2_proj 0 x)
  refine ⟨hg.differentiableAt, hlam x hx, ?_⟩
  rw [Pi.zero_apply, smul_zero, zero_add, hg.gradient, hind x hx, gravityUnitVec_def]

/-- **Two-continuum $1000:1$ high-contrast witness for `IsGravityBlockCellSolutionOn`** on
`coarseBlock 0` ($K_0 = [0, 9/10] \times [0, 3]$): smooth concentration $c(x) = \frac{10}{9} x_0$
partitions $K_0$ across $x_0 = 9 / 20$ into two positive-volume continua ($|\Omega_0| = |\Omega_1| =
27 / 20 > 0$) with mobility $\lambda(x) = \mathrm{highContrastMobility}(c(x)) \in \{1, 1000\}$, and
the piecewise-affine Lipschitz potentials $\phi_0^{pc}(x) = \max(0, x_0 - 9 / 20)$ and
$\phi_1^{pc}(x) = \min(x_0, 9 / 20)$ exhibit genuine non-differentiable kinks at
$(9 / 20, 3 / 2) \in \mathrm{int}(K_0)$ while solving `IsGravityBlockCellSolutionOn` for both
$i = 0$ and $i = 1$. -/
theorem isGravityBlockCellSolutionOn_twoContinuum_witness :
    let c : Euc(2) → ℝ := fun x ↦ 10 / 9 * x 0
    let lam : Euc(2) → ℝ := fun x ↦ highContrastMobility (c x)
    let φ_pc0 : Euc(2) → ℝ := fun x ↦ max 0 (x 0 - 9 / 20)
    let φ_pc1 : Euc(2) → ℝ := fun x ↦ min (x 0) (9 / 20)
    let K₀ := coarseBlock 0
    let x_int := planarPt (9 / 20) (3 / 2)
    continuumVolume dualContinuumIntervals K₀ c 0 = 27 / 20 ∧
      continuumVolume dualContinuumIntervals K₀ c 1 = 27 / 20 ∧
      x_int ∈ interior K₀ ∧
      ¬ DifferentiableAt ℝ φ_pc0 x_int ∧
      ¬ DifferentiableAt ℝ φ_pc1 x_int ∧
      IsGravityBlockCellSolutionOn dualContinuumIntervals 0 (9 / 10) 0 3 lam c 0 φ_pc0 0 ∧
      IsGravityBlockCellSolutionOn dualContinuumIntervals 0 (9 / 10) 0 3 lam c 0 φ_pc1 1 := by
  intro c lam φ_pc0 φ_pc1 K₀ x_int
  have hK₀ : K₀ = planarRect 0 (9 / 10) 0 3 := by
    rw [show K₀ = coarseBlock 0 from rfl, coarseBlock_def]; norm_num
  have hvol0 : continuumVolume dualContinuumIntervals K₀ c 0 = 27 / 20 := by
    rw [continuumVolume_def, hK₀]
    have hsub : planarRect (9 / 20) (9 / 10) 0 3 ⊆ planarRect 0 (9 / 10) 0 3 := fun x hx ↦ by
      rw [mem_planarRect_iff] at hx ⊢; exact ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩
    rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub
      (Filter.Eventually.of_forall fun x ⟨hxR, hxnot⟩ ↦ by
        rw [mem_planarRect_iff] at hxR hxnot
        have hlt : x 0 < 9 / 20 := by by_contra hge; exact hxnot ⟨⟨not_lt.mp hge, hxR.1.2⟩, hxR.2⟩
        refine continuumIndicator_notMem fun hm ↦ ?_
        rw [dualContinuumIntervals_zero, Set.mem_Icc] at hm; dsimp [c] at hm; linarith [hm.1])]
    have hcongr : (∫ x in planarRect (9 / 20) (9 / 10) 0 3,
        continuumIndicator dualContinuumIntervals 0 (c x)) =
        ∫ _ in planarRect (9 / 20) (9 / 10) 0 3, (1 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun x hx ↦ by
        rw [mem_planarRect_iff] at hx; refine continuumIndicator_mem ?_
        rw [dualContinuumIntervals_zero, Set.mem_Icc]; dsimp [c]
        exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    rw [hcongr, setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have hvol1 : continuumVolume dualContinuumIntervals K₀ c 1 = 27 / 20 := by
    rw [continuumVolume_def, hK₀]
    have hsub : planarRect 0 (9 / 20) 0 3 ⊆ planarRect 0 (9 / 10) 0 3 := fun x hx ↦ by
      rw [mem_planarRect_iff] at hx ⊢; exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
    rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub
      (Filter.Eventually.of_forall fun x ⟨hxR, hxnot⟩ ↦ by
        rw [mem_planarRect_iff] at hxR hxnot
        have hgt : 9 / 20 < x 0 := by by_contra hle; exact hxnot ⟨⟨hxR.1.1, not_lt.mp hle⟩, hxR.2⟩
        refine continuumIndicator_notMem fun hm ↦ ?_
        rw [dualContinuumIntervals_one, Set.mem_Ico] at hm; dsimp [c] at hm; linarith [hm.2])]
    have hcongr : (∫ x in planarRect 0 (9 / 20) 0 3,
        continuumIndicator dualContinuumIntervals 1 (c x)) =
        ∫ _ in planarRect 0 (9 / 20) 0 3, (1 : ℝ) := by
      refine MeasureTheory.setIntegral_congr_ae (measurableSet_planarRect _ _ _ _) ?_
      filter_upwards [ae_coord_ne_sc 0 (9 / 20)] with x hx_ne hx
      rw [mem_planarRect_iff] at hx
      have hlt : x 0 < 9 / 20 := lt_of_le_of_ne hx.1.2 hx_ne
      refine continuumIndicator_mem ?_
      rw [dualContinuumIntervals_one, Set.mem_Ico]; dsimp [c]
      exact ⟨by linarith [hx.1.1], by linarith⟩
    rw [hcongr, setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have hx_int : x_int ∈ interior K₀ := by
    rw [hK₀]
    exact mem_interior_planarRect_sc
      (by simp only [x_int, Set.mem_Ioo, planarPt_zero]; norm_num)
      (by simp only [x_int, Set.mem_Ioo, planarPt_one]; norm_num)
  let γ : ℝ → Euc(2) := fun s ↦ x_int + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hγ : HasDerivAt γ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add x_int
  have hγs : ∀ s : ℝ, (γ s) 0 = 9 / 20 + s := fun s ↦ by simp [γ, x_int]
  have hnd0 : ¬ DifferentiableAt ℝ φ_pc0 x_int := by
    intro hd
    have hcomp : DifferentiableAt ℝ (φ_pc0 ∘ γ) 0 :=
      DifferentiableAt.comp 0 (by simpa [γ] using hd) hγ.differentiableAt
    obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hcomp.hasDerivAt
    have h0 : (φ_pc0 ∘ γ) 0 = 0 := by dsimp [Function.comp_apply, φ_pc0]; rw [hγs 0]; norm_num
    have hl_lim : Filter.Tendsto (slope (φ_pc0 ∘ γ) 0) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      have hv : (φ_pc0 ∘ γ) s = 0 := by
        dsimp [Function.comp_apply, φ_pc0]; rw [hγs s]; exact max_eq_left (by linarith)
      rw [slope_def_field, hv, h0]; simp
    have hr_lim : Filter.Tendsto (slope (φ_pc0 ∘ γ) 0) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hv : (φ_pc0 ∘ γ) s = s := by
        dsimp [Function.comp_apply, φ_pc0]; rw [hγs s]
        exact (max_eq_right (by linarith)).trans (by ring)
      rw [slope_def_field, hv, h0, sub_zero, div_self hs.ne']
    linarith [tendsto_nhds_unique hl hl_lim, tendsto_nhds_unique hr hr_lim]
  have hnd1 : ¬ DifferentiableAt ℝ φ_pc1 x_int := by
    intro hd
    have hsum : DifferentiableAt ℝ (fun y : Euc(2) ↦ φ_pc0 y + φ_pc1 y) x_int := by
      have heq : (fun y : Euc(2) ↦ φ_pc0 y + φ_pc1 y) = fun y ↦ y 0 := by
        ext y; dsimp [φ_pc0, φ_pc1]
        by_cases h : y 0 ≤ 9 / 20
        · rw [max_eq_left (by linarith), min_eq_left h, zero_add]
        · rw [max_eq_right (by linarith), min_eq_right (le_of_not_ge h)]; ring
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have hsub_eq : φ_pc0 = fun y ↦ (φ_pc0 y + φ_pc1 y) - φ_pc1 y := by ext y; ring
    exact hnd0 (hsub_eq ▸ hsum.sub hd)
  have hlip0 : LipschitzWith 1 φ_pc0 := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, φ_pc0]
    have hle : |max 0 (x 0 - 9 / 20) - max 0 (y 0 - 9 / 20)| ≤ |x 0 - y 0| := by
      by_cases hx : x 0 ≤ 9 / 20 <;> by_cases hy : y 0 ≤ 9 / 20
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_sub, abs_neg,
          abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), sub_zero,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        exact le_of_eq (congrArg abs (by ring))
    exact hle.trans ((Real.norm_eq_abs _).symm.le.trans
      (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) (0 : Fin 2)))
  have hlip1 : LipschitzWith 1 φ_pc1 := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, φ_pc1]
    have hle : |min (x 0) (9 / 20) - min (y 0) (9 / 20)| ≤ |x 0 - y 0| := by
      by_cases hx : x 0 ≤ 9 / 20 <;> by_cases hy : y 0 ≤ 9 / 20
      · rw [min_eq_left hx, min_eq_left hy]
      · rw [min_eq_left hx, min_eq_right (le_of_not_ge hy),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right (le_of_not_ge hx), min_eq_left hy,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right (le_of_not_ge hx), min_eq_right (le_of_not_ge hy), sub_self, abs_zero]
        exact abs_nonneg _
    exact hle.trans ((Real.norm_eq_abs _).symm.le.trans
      (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) (0 : Fin 2)))
  let R := planarRect 0 (9 / 10) 0 3
  refine ⟨hvol0, hvol1, hx_int, hnd0, hnd1,
    ⟨⟨hlip0.continuous.continuousOn,
      LocallyLipschitzOn.hasWeakFDerivOn_fderiv
        (Ω := ⟨interior R, isOpen_interior⟩) hlip0.locallyLipschitz.locallyLipschitzOn,
      integrableOn_zero, ?_, fun _ ↦ by simp⟩,
      fun _ _ ↦ by simp, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩,
    ⟨⟨hlip1.continuous.continuousOn,
      LocallyLipschitzOn.hasWeakFDerivOn_fderiv
        (Ω := ⟨interior R, isOpen_interior⟩) hlip1.locallyLipschitz.locallyLipschitzOn,
      integrableOn_zero, ?_, fun _ ↦ by simp⟩,
      fun _ _ ↦ by simp, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  · filter_upwards [ae_coord_ne_sc 0 (9 / 20)] with x hx_ne hxR
    rw [mem_planarRect_iff] at hxR
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hev : φ_pc0 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          continuous_const).mem_nhds hlt] with y (hy : y 0 < 9 / 20)
        exact max_eq_left (by linarith)
      have hm0 : c x ∉ dualContinuumIntervals 0 := by
        rw [dualContinuumIntervals_zero, Set.mem_Icc]; dsimp [c]; intro hm; linarith [hm.1]
      refine ⟨hev.differentiableAt_iff.mpr (differentiableAt_const 0),
        highContrastMobility_ne_zero _, ?_⟩
      rw [Pi.zero_apply, smul_zero, zero_add, hev.gradient_eq, continuumIndicator_notMem hm0]
      simp
    · have hev : φ_pc0 =ᶠ[𝓝 x] fun y ↦ y 0 - 9 / 20 := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hgt]
          with y (hy : 9 / 20 < y 0)
        exact max_eq_right (by linarith)
      have hg : HasGradientAt (fun y : Euc(2) ↦ y 0 - 9 / 20)
          (EuclideanSpace.single (0 : Fin 2) 1) x := by
        simpa [Function.comp_def] using
          HasDerivAt.comp_hasGradientAt (g := fun y : Euc(2) ↦ y 0) (x := x)
            ((hasDerivAt_id (x 0)).sub_const (9 / 20 : ℝ)) (hasGradientAt_fin2_proj 0 x)
      have hm0 : c x ∈ dualContinuumIntervals 0 := by
        rw [dualContinuumIntervals_zero, Set.mem_Icc]; dsimp [c]
        exact ⟨by linarith, by linarith [hxR.1.2]⟩
      refine ⟨(hg.congr_of_eventuallyEq hev).differentiableAt, highContrastMobility_ne_zero _, ?_⟩
      rw [Pi.zero_apply, smul_zero, zero_add, (hg.congr_of_eventuallyEq hev).gradient,
        continuumIndicator_mem hm0, one_smul, gravityUnitVec_def]
  · filter_upwards [ae_coord_ne_sc 0 (9 / 20)] with x hx_ne hxR
    rw [mem_planarRect_iff] at hxR
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hev : φ_pc1 =ᶠ[𝓝 x] fun y ↦ y 0 := by
        filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          continuous_const).mem_nhds hlt] with y (hy : y 0 < 9 / 20)
        exact min_eq_left hy.le
      have hg := (hasGradientAt_fin2_proj 0 x).congr_of_eventuallyEq hev
      have hm1 : c x ∈ dualContinuumIntervals 1 := by
        rw [dualContinuumIntervals_one, Set.mem_Ico]; dsimp [c]
        exact ⟨by linarith [hxR.1.1], by linarith⟩
      refine ⟨hg.differentiableAt, highContrastMobility_ne_zero _, ?_⟩
      rw [Pi.zero_apply, smul_zero, zero_add, hg.gradient, continuumIndicator_mem hm1,
        one_smul, gravityUnitVec_def]
    · have hev : φ_pc1 =ᶠ[𝓝 x] fun _ ↦ (9 / 20 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hgt]
          with y (hy : 9 / 20 < y 0)
        exact min_eq_right hy.le
      have hm1 : c x ∉ dualContinuumIntervals 1 := by
        rw [dualContinuumIntervals_one, Set.mem_Ico]; dsimp [c]; intro hm; linarith [hm.2]
      refine ⟨hev.differentiableAt_iff.mpr (differentiableAt_const _),
        highContrastMobility_ne_zero _, ?_⟩
      rw [Pi.zero_apply, smul_zero, zero_add, hev.gradient_eq, continuumIndicator_notMem hm1]
      simp

/-- **Non-trivial smooth rotational witness for `IsGravityBlockCellSolutionOn`** on
`coarseBlockZero` ($[0, 9/10] \times [0, 3]$) with $\lambda \equiv 1$, $c \equiv 1$, and
non-vanishing circulation $\phi_0^{vc}(x) = (\partial_1 \Psi, -\partial_0 \Psi)$ where
$\Psi(x) = x_0 (9/10 - x_0) x_1 (3 - x_1)$ and $\phi_0^{pc}(x) = x_0$, alongside the
hydrostatic cell solution on `coarseBlockZero`. -/
theorem isGravityBlockCellSolutionOn_rotational_witness :
    let φ_vc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      planarPt (x 0 * (9 / 10 - x 0) * (3 - 2 * x 1)) (-((9 / 10 - 2 * x 0) * x 1 * (3 - x 1)))
    (∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ φ_vc x ∧
      TauCeti.PDE.pointwiseDiv φ_vc x = 0) ∧
      (∀ x₁ ∈ Set.Icc (0 : ℝ) 3, φ_vc (planarPt 0 x₁) 0 = 0 ∧ φ_vc (planarPt (9 / 10) x₁) 0 = 0) ∧
      (∀ x₀ ∈ Set.Icc (0 : ℝ) (9 / 10), φ_vc (planarPt x₀ 0) 1 = 0 ∧ φ_vc (planarPt x₀ 3) 1 = 0) ∧
      φ_vc (planarPt (9 / 20) 1) ≠ 0 ∧
      IsGravityBlockCellSolutionOn dualContinuumIntervals 0 (9 / 10) 0 3
        (fun _ ↦ 1) (fun _ ↦ 1) 0 (fun x ↦ x 0) 0 := by
  intro φ_vc
  have hproj0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hproj1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  let g0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 * (9 / 10 - x 0) * (3 - 2 * x 1)
  let g1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -((9 / 10 - 2 * x 0) * x 1 * (3 - x 1))
  have hg0_cd : ContDiff ℝ ∞ g0 :=
    (hproj0.mul (contDiff_const.sub hproj0)).mul (contDiff_const.sub (contDiff_const.mul hproj1))
  have hg1_cd : ContDiff ℝ ∞ g1 :=
    (((contDiff_const.sub (contDiff_const.mul hproj0)).mul hproj1).mul
      (contDiff_const.sub hproj1)).neg
  have hφ_eq : φ_vc = fun x ↦
      g0 x • EuclideanSpace.single (0 : Fin 2) 1 + g1 x • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext x i; fin_cases i <;> simp [φ_vc, g0, g1, planarPt_zero, planarPt_one]
  have hφ_cd : ContDiff ℝ ∞ φ_vc := by
    rw [hφ_eq]
    exact (hg0_cd.smul contDiff_const).add (hg1_cd.smul contDiff_const)
  have hdiv : ∀ x, TauCeti.PDE.pointwiseDiv φ_vc x = 0 := by
    intro x
    have hdiff := hφ_cd.differentiable (by simp) x
    rw [TauCeti.PDE.pointwiseDiv_eq_sum_coordPartial hdiff, Fin.sum_univ_two]
    have hp0 : TauCeti.PDE.coordPartial (fun y ↦ φ_vc y 0) 0 x =
        (9 / 10 - 2 * x 0) * (3 - 2 * x 1) := by
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ_vc y 0) = g0 := by
        ext y; simp [φ_vc, g0]
      rw [hfun]
      have hd_poly : HasDerivAt (fun t : ℝ ↦ t * (9 / 10 - t)) (9 / 10 - 2 * x 0) (x 0) := by
        have h := (hasDerivAt_id (x 0)).mul ((hasDerivAt_const (x 0) (9 / 10 : ℝ)).sub
          (hasDerivAt_id (x 0)))
        exact h.congr_deriv (by simp; ring)
      have hgrad_poly : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * (9 / 10 - y 0))
          ((9 / 10 - 2 * x 0) • EuclideanSpace.single (0 : Fin 2) 1) x :=
        HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (x := x)
          hd_poly (hasGradientAt_fin2_proj 0 x)
      have hgrad_y1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 - 2 * y 1)
          ((-2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1) x := by
        have hd : HasDerivAt (fun t : ℝ ↦ 3 - 2 * t) (-2) (x 1) := by
          have h := (hasDerivAt_const (x 1) (3 : ℝ)).sub ((hasDerivAt_id (x 1)).const_mul 2)
          exact h.congr_deriv (by simp)
        exact HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (x := x)
          hd (hasGradientAt_fin2_proj 1 x)
      have hmul := hgrad_poly.hasFDerivAt.mul hgrad_y1.hasFDerivAt
      rw [TauCeti.PDE.coordPartial_def, show g0 =
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * (9 / 10 - y 0)) *
            fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 - 2 * y 1 from rfl, hmul.fderiv]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      ring
    have hp1 : TauCeti.PDE.coordPartial (fun y ↦ φ_vc y 1) 1 x =
        -((9 / 10 - 2 * x 0) * (3 - 2 * x 1)) := by
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ_vc y 1) = g1 := by
        ext y; simp [φ_vc, g1]
      rw [hfun]
      have hgrad_x0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 9 / 10 - 2 * y 0)
          ((-2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1) x := by
        have hd : HasDerivAt (fun t : ℝ ↦ 9 / 10 - 2 * t) (-2) (x 0) := by
          have h := (hasDerivAt_const (x 0) (9 / 10 : ℝ)).sub ((hasDerivAt_id (x 0)).const_mul 2)
          exact h.congr_deriv (by simp)
        exact HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (x := x)
          hd (hasGradientAt_fin2_proj 0 x)
      have hd_poly : HasDerivAt (fun t : ℝ ↦ t * (3 - t)) (3 - 2 * x 1) (x 1) := by
        have h := (hasDerivAt_id (x 1)).mul ((hasDerivAt_const (x 1) (3 : ℝ)).sub
          (hasDerivAt_id (x 1)))
        exact h.congr_deriv (by simp; ring)
      have hgrad_poly : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 * (3 - y 1))
          ((3 - 2 * x 1) • EuclideanSpace.single (1 : Fin 2) 1) x :=
        HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (x := x)
          hd_poly (hasGradientAt_fin2_proj 1 x)
      have hmul := (hgrad_x0.hasFDerivAt.mul hgrad_poly.hasFDerivAt).neg
      have hg1_eq : g1 = -((fun y : EuclideanSpace ℝ (Fin 2) ↦ 9 / 10 - 2 * y 0) *
          fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 * (3 - y 1)) := by
        ext y; simp [g1, mul_assoc]
      rw [TauCeti.PDE.coordPartial_def, hg1_eq, hmul.fderiv]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hp0, hp1]
    ring
  refine ⟨fun x ↦ ⟨hφ_cd.differentiable (by simp) x, hdiv x⟩, ?_, ?_, ?_, ?_⟩
  · intro x₁ _; simp [φ_vc]
  · intro x₀ _; simp [φ_vc]
  · intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp [φ_vc] at h0
    norm_num at h0
  · refine isGravityBlockCellSolutionOn_hydrostatic_of_hasDerivAt (fun _ _ ↦ one_ne_zero)
      (fun x₀ _ ↦ hasDerivAt_id x₀) fun x _ ↦ ?_
    exact (continuumIndicator_mem (by rw [dualContinuumIntervals_zero]; norm_num)).trans rfl

/-- Weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ interior PDE equations for the vertical
inter-continuum exchange cell problem on $K_l = [a_0, b_0] \times [a_1, b_1]$ (`paper6.tex`, lines
991–999): across potentially discontinuous continuum indicators $\psi_0(c), \psi_1(c)$ and
high-contrast mobility $\lambda(c)$, requires continuous $H^1_{\mathrm{loc}}$ potential $\phi^{pw}$,
integrable exchange flux $\phi^w$, a.e. constitutive relation
$\lambda(c(x))^{-1} \phi^w + \nabla \phi^{pw} = 0$, and distributional divergence equation
$\mathrm{div}(\phi^w) = \psi_0(c) - \theta^{w,l} \psi_1(c)$ on $\mathrm{int}(K_l)$. -/
def IsVerticalExchangeCellEqOn (I : Fin 2 → Set ℝ) (a₀ b₀ a₁ b₁ : ℝ)
    (mob : ℝ → ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pw : EuclideanSpace ℝ (Fin 2) → ℝ) (θ_wl : ℝ) : Prop :=
  let R := planarRect a₀ b₀ a₁ b₁
  ContinuousOn φ_pw R ∧
    TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ φ_pw (fderiv ℝ φ_pw) ∧
    IntegrableOn φ_w R volume ∧
    (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ φ_pw x ∧ mob (c x) ≠ 0 ∧
      (mob (c x))⁻¹ • φ_w x + gradient φ_pw x = 0) ∧
    ∀ q : 𝓓(⟨interior R, isOpen_interior⟩, ℝ),
      (∫ x in interior R, ⟪φ_w x, gradient (q : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) +
        ∫ x in interior R,
          (continuumIndicator I 0 (c x) - θ_wl * continuumIndicator I 1 (c x)) *
            (q : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0

/-- Definitional formula for `IsVerticalExchangeCellEqOn`. -/
theorem isVerticalExchangeCellEqOn_def (I : Fin 2 → Set ℝ) (a₀ b₀ a₁ b₁ : ℝ)
    (mob : ℝ → ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pw : EuclideanSpace ℝ (Fin 2) → ℝ) (θ_wl : ℝ) :
    IsVerticalExchangeCellEqOn I a₀ b₀ a₁ b₁ mob c φ_w φ_pw θ_wl =
      (let R := planarRect a₀ b₀ a₁ b₁
      ContinuousOn φ_pw R ∧
        TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ φ_pw (fderiv ℝ φ_pw) ∧
        IntegrableOn φ_w R volume ∧
        (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ φ_pw x ∧ mob (c x) ≠ 0 ∧
          (mob (c x))⁻¹ • φ_w x + gradient φ_pw x = 0) ∧
        ∀ q : 𝓓(⟨interior R, isOpen_interior⟩, ℝ),
          (∫ x in interior R, ⟪φ_w x, gradient (q : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) +
            ∫ x in interior R,
              (continuumIndicator I 0 (c x) - θ_wl * continuumIndicator I 1 (c x)) *
                (q : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0) := rfl

/-- Unfolding characterization of `IsVerticalExchangeCellEqOn`. -/
@[simp, grind =]
theorem isVerticalExchangeCellEqOn_iff {I : Fin 2 → Set ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    {mob : ℝ → ℝ} {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ_pw : EuclideanSpace ℝ (Fin 2) → ℝ} {θ_wl : ℝ} :
    IsVerticalExchangeCellEqOn I a₀ b₀ a₁ b₁ mob c φ_w φ_pw θ_wl ↔
      let R := planarRect a₀ b₀ a₁ b₁
      ContinuousOn φ_pw R ∧
        TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ φ_pw (fderiv ℝ φ_pw) ∧
        IntegrableOn φ_w R volume ∧
        (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ φ_pw x ∧ mob (c x) ≠ 0 ∧
          (mob (c x))⁻¹ • φ_w x + gradient φ_pw x = 0) ∧
        ∀ q : 𝓓(⟨interior R, isOpen_interior⟩, ℝ),
          (∫ x in interior R, ⟪φ_w x, gradient (q : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) +
            ∫ x in interior R,
              (continuumIndicator I 0 (c x) - θ_wl * continuumIndicator I 1 (c x)) *
                (q : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := Iff.rfl

/-- Weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ vertical inter-continuum exchange cell problem
on $K_l = [a_0, b_0] \times [a_1, b_1]$ (`paper6.tex`, lines 991–999), combining
`IsVerticalExchangeCellEqOn` with the global weak Green–Gauss impermeable boundary formulation
$\int_{K_l} \langle \phi^w, \nabla q \rangle + \int_{K_l} (\psi_0(c) - \theta^{w,l} \psi_1(c)) q
= 0$ for all $q \in C^1(\mathbb{R}^2, \mathbb{R})$ and zero normal traces $\phi^w \cdot n = 0$ on
$\partial K_l$. -/
def IsVerticalExchangeCellSolutionOn (I : Fin 2 → Set ℝ) (a₀ b₀ a₁ b₁ : ℝ)
    (mob : ℝ → ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pw : EuclideanSpace ℝ (Fin 2) → ℝ) (θ_wl : ℝ) : Prop :=
  IsVerticalExchangeCellEqOn I a₀ b₀ a₁ b₁ mob c φ_w φ_pw θ_wl ∧
    (∀ q : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 q →
      (∫ x in planarRect a₀ b₀ a₁ b₁, ⟪φ_w x, gradient q x⟫_ℝ) +
        ∫ x in planarRect a₀ b₀ a₁ b₁,
          (continuumIndicator I 0 (c x) - θ_wl * continuumIndicator I 1 (c x)) * q x = 0) ∧
    (∀ x₁ ∈ Set.Icc a₁ b₁, φ_w (planarPt a₀ x₁) 0 = 0 ∧ φ_w (planarPt b₀ x₁) 0 = 0) ∧
    (∀ x₀ ∈ Set.Icc a₀ b₀, φ_w (planarPt x₀ a₁) 1 = 0 ∧ φ_w (planarPt x₀ b₁) 1 = 0)

/-- Definitional formula for `IsVerticalExchangeCellSolutionOn`. -/
theorem isVerticalExchangeCellSolutionOn_def (I : Fin 2 → Set ℝ) (a₀ b₀ a₁ b₁ : ℝ)
    (mob : ℝ → ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (φ_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ_pw : EuclideanSpace ℝ (Fin 2) → ℝ) (θ_wl : ℝ) :
    IsVerticalExchangeCellSolutionOn I a₀ b₀ a₁ b₁ mob c φ_w φ_pw θ_wl =
      (IsVerticalExchangeCellEqOn I a₀ b₀ a₁ b₁ mob c φ_w φ_pw θ_wl ∧
        (∀ q : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 q →
          (∫ x in planarRect a₀ b₀ a₁ b₁, ⟪φ_w x, gradient q x⟫_ℝ) +
            ∫ x in planarRect a₀ b₀ a₁ b₁,
              (continuumIndicator I 0 (c x) - θ_wl * continuumIndicator I 1 (c x)) * q x = 0) ∧
        (∀ x₁ ∈ Set.Icc a₁ b₁, φ_w (planarPt a₀ x₁) 0 = 0 ∧ φ_w (planarPt b₀ x₁) 0 = 0) ∧
        (∀ x₀ ∈ Set.Icc a₀ b₀, φ_w (planarPt x₀ a₁) 1 = 0 ∧ φ_w (planarPt x₀ b₁) 1 = 0)) := rfl

/-- Unfolding characterization of `IsVerticalExchangeCellSolutionOn`. -/
@[simp, grind =]
theorem isVerticalExchangeCellSolutionOn_iff {I : Fin 2 → Set ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    {mob : ℝ → ℝ} {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ_pw : EuclideanSpace ℝ (Fin 2) → ℝ} {θ_wl : ℝ} :
    IsVerticalExchangeCellSolutionOn I a₀ b₀ a₁ b₁ mob c φ_w φ_pw θ_wl ↔
      IsVerticalExchangeCellEqOn I a₀ b₀ a₁ b₁ mob c φ_w φ_pw θ_wl ∧
        (∀ q : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 q →
          (∫ x in planarRect a₀ b₀ a₁ b₁, ⟪φ_w x, gradient q x⟫_ℝ) +
            ∫ x in planarRect a₀ b₀ a₁ b₁,
              (continuumIndicator I 0 (c x) - θ_wl * continuumIndicator I 1 (c x)) * q x = 0) ∧
        (∀ x₁ ∈ Set.Icc a₁ b₁, φ_w (planarPt a₀ x₁) 0 = 0 ∧ φ_w (planarPt b₀ x₁) 0 = 0) ∧
        (∀ x₀ ∈ Set.Icc a₀ b₀, φ_w (planarPt x₀ a₁) 1 = 0 ∧ φ_w (planarPt x₀ b₁) 1 = 0) := Iff.rfl

/-- **Necessity and uniqueness of $\theta^{w,l}$ via weak Green–Gauss (`paper6.tex`, line 999).**
For **any** weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ solution
`IsVerticalExchangeCellSolutionOn` on $K_l = [a_0, b_0] \times [a_1, b_1]$ (requiring zero $C^1$
regularity on $\phi^w$, so discontinuous two-continuum indicators are fully covered), testing
against $q \equiv 1$ yields $\int_{K_l} \theta^{w,l} \psi_1(c) = \int_{K_l} \psi_0(c)$, and hence
$\theta^{w,l} = |\Omega_0| / |\Omega_1|$ whenever $|\Omega_1| > 0$. -/
theorem verticalExchangeCell_theta_eq_div {I : Fin 2 → Set ℝ}
    {a₀ b₀ a₁ b₁ : ℝ} {mob : ℝ → ℝ} {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ_w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ_pw : EuclideanSpace ℝ (Fin 2) → ℝ} {θ_wl : ℝ}
    (hsol : IsVerticalExchangeCellSolutionOn I a₀ b₀ a₁ b₁ mob c φ_w φ_pw θ_wl)
    (hi0 : IntegrableOn (fun x ↦ continuumIndicator I 0 (c x)) (planarRect a₀ b₀ a₁ b₁))
    (hi1 : IntegrableOn (fun x ↦ continuumIndicator I 1 (c x)) (planarRect a₀ b₀ a₁ b₁)) :
    (∫ x in planarRect a₀ b₀ a₁ b₁, θ_wl * continuumIndicator I 1 (c x)) =
      (∫ x in planarRect a₀ b₀ a₁ b₁, continuumIndicator I 0 (c x)) ∧
      (0 < continuumVolume I (planarRect a₀ b₀ a₁ b₁) c 1 →
        θ_wl = continuumVolume I (planarRect a₀ b₀ a₁ b₁) c 0 /
          continuumVolume I (planarRect a₀ b₀ a₁ b₁) c 1) := by
  have htest := hsol.2.1 (fun _ ↦ (1 : ℝ)) contDiff_const
  have hg0 : ∀ x : Euc(2), gradient (fun _ : Euc(2) ↦ (1 : ℝ)) x = 0 := fun x ↦
    (hasGradientAt_const (x := x) (c := (1 : ℝ))).gradient
  simp_rw [hg0, inner_zero_right, MeasureTheory.integral_zero, zero_add, mul_one] at htest
  rw [MeasureTheory.integral_sub hi0 (hi1.const_mul θ_wl)] at htest
  have hbal : (∫ x in planarRect a₀ b₀ a₁ b₁, θ_wl * continuumIndicator I 1 (c x)) =
      ∫ x in planarRect a₀ b₀ a₁ b₁, continuumIndicator I 0 (c x) := by linarith
  refine ⟨hbal, fun hpos ↦ ?_⟩
  rw [MeasureTheory.integral_const_mul, ← continuumVolume_def, ← continuumVolume_def] at hbal
  exact eq_div_of_mul_eq hpos.ne' hbal

/-- **Two-continuum $1000:1$ high-contrast piecewise-$C^1$ $H(\mathrm{div})$ witness solving
`IsVerticalExchangeCellSolutionOn` on `coarseBlock 0` ($K_0 = [0, 9/10] \times [0, 3]$).**
Splitting $K_0$ across $x_1 = 3/2$ via $c(x) = 1 - x_1 / 3 \in [0, 1]$ gives two continua of equal
positive volume $|\Omega_0| = |\Omega_1| = 27 / 20 > 0$; with $\theta^{w,0} = 1$, continuous
vertical tent flux $\phi^w(x) = (0, \min(x_1, 3 - x_1))$ (not classically differentiable at
$(9/20, 3/2) \in \mathrm{int}(K_0)$), and continuous piecewise-quadratic potential $\phi^{pw}(x)$,
the tuple solves `IsVerticalExchangeCellSolutionOn` with `highContrastMobility`! -/
theorem verticalExchangeCell_piecewiseSmooth_witness :
    let c : Euc(2) → ℝ := fun x ↦ 1 - x 1 / 3
    let φ_w : Euc(2) → Euc(2) := fun x ↦
      planarPt 0 (if x 1 ≤ 3 / 2 then x 1 else 3 - x 1)
    let φ_pw : Euc(2) → ℝ := fun x ↦
      if x 1 ≤ 3 / 2 then -(x 1) ^ 2 / 2000 else (3 - x 1) ^ 2 / 2 - 9 / 8 - 9 / 8000
    let K₀ := coarseBlock 0
    let x_int := planarPt (9 / 20) (3 / 2)
    continuumVolume dualContinuumIntervals K₀ c 0 = 27 / 20 ∧
      continuumVolume dualContinuumIntervals K₀ c 1 = 27 / 20 ∧
      x_int ∈ interior K₀ ∧
      ¬ DifferentiableAt ℝ φ_w x_int ∧
      IsVerticalExchangeCellSolutionOn dualContinuumIntervals 0 (9 / 10) 0 3
        highContrastMobility c φ_w φ_pw 1 := by
  intro c φ_w φ_pw K₀ x_int
  have hK₀ : K₀ = planarRect 0 (9 / 10) 0 3 := by
    rw [show K₀ = coarseBlock 0 from rfl, coarseBlock_def]; norm_num
  have hc0 : ∀ x : Euc(2), x 1 ∈ Set.Icc 0 (3 / 2) → c x ∈ dualContinuumIntervals 0 :=
    fun x hx ↦ by
      rw [dualContinuumIntervals_zero, Set.mem_Icc]
      dsimp [c]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hc1 : ∀ x : Euc(2), x 1 ∈ Set.Ioc (3 / 2) 3 → c x ∈ dualContinuumIntervals 1 :=
    fun x hx ↦ by
      rw [dualContinuumIntervals_one, Set.mem_Ico]
      dsimp [c]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hvol0 : continuumVolume dualContinuumIntervals K₀ c 0 = 27 / 20 := by
    rw [continuumVolume_def, hK₀]
    have hsub : planarRect 0 (9 / 10) 0 (3 / 2) ⊆ planarRect 0 (9 / 10) 0 3 := fun x hx ↦ by
      rw [mem_planarRect_iff] at hx ⊢; exact ⟨hx.1, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
    rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub
      (Filter.Eventually.of_forall fun x ⟨hxR, hxnot⟩ ↦ by
        rw [mem_planarRect_iff] at hxR hxnot
        have hgt : 3 / 2 < x 1 := by by_contra hle; exact hxnot ⟨hxR.1, ⟨hxR.2.1, not_lt.mp hle⟩⟩
        exact continuumIndicator_notMem fun hm0 ↦ Set.disjoint_left.mp
          (pairwise_disjoint_dualContinuumIntervals (by decide : (0 : Fin 2) ≠ 1)) hm0
          (hc1 x ⟨hgt, hxR.2.2⟩))]
    have hcongr : (∫ x in planarRect 0 (9 / 10) 0 (3 / 2),
        continuumIndicator dualContinuumIntervals 0 (c x)) =
        ∫ _ in planarRect 0 (9 / 10) 0 (3 / 2), (1 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun x hx ↦
        continuumIndicator_mem (hc0 x (mem_planarRect_iff.mp hx).2)
    rw [hcongr, setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have hvol1 : continuumVolume dualContinuumIntervals K₀ c 1 = 27 / 20 := by
    rw [continuumVolume_def, hK₀]
    have hsub : planarRect 0 (9 / 10) (3 / 2) 3 ⊆ planarRect 0 (9 / 10) 0 3 := fun x hx ↦ by
      rw [mem_planarRect_iff] at hx ⊢; exact ⟨hx.1, ⟨by linarith [hx.2.1], hx.2.2⟩⟩
    rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub
      (Filter.Eventually.of_forall fun x ⟨hxR, hxnot⟩ ↦ by
        rw [mem_planarRect_iff] at hxR hxnot
        have hlt : x 1 < 3 / 2 := by by_contra hge; exact hxnot ⟨hxR.1, ⟨not_lt.mp hge, hxR.2.2⟩⟩
        exact continuumIndicator_notMem fun hm1 ↦ Set.disjoint_left.mp
          (pairwise_disjoint_dualContinuumIntervals (by decide : (0 : Fin 2) ≠ 1))
          (hc0 x ⟨hxR.2.1, hlt.le⟩) hm1)]
    have hcongr : (∫ x in planarRect 0 (9 / 10) (3 / 2) 3,
        continuumIndicator dualContinuumIntervals 1 (c x)) =
        ∫ _ in planarRect 0 (9 / 10) (3 / 2) 3, (1 : ℝ) := by
      refine MeasureTheory.setIntegral_congr_ae (measurableSet_planarRect _ _ _ _) ?_
      filter_upwards [ae_coord_ne_sc 1 (3 / 2)] with x hx_ne hx
      rw [mem_planarRect_iff] at hx
      exact continuumIndicator_mem (hc1 x ⟨lt_of_le_of_ne hx.2.1 hx_ne.symm, hx.2.2⟩)
    rw [hcongr, setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have hx_int : x_int ∈ interior K₀ := by
    rw [hK₀]
    exact mem_interior_planarRect_sc
      (by simp only [x_int, Set.mem_Ioo, planarPt_zero]; norm_num)
      (by simp only [x_int, Set.mem_Ioo, planarPt_one]; norm_num)
  have hnd_w : ¬ DifferentiableAt ℝ φ_w x_int := by
    intro hd
    let γ : ℝ → Euc(2) := fun s ↦ x_int + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hγ : HasDerivAt γ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add x_int
    let f1 : ℝ → ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ φ_w ∘ γ
    have hf1_diff : DifferentiableAt ℝ f1 0 :=
      DifferentiableAt.comp (g := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
        (DifferentiableAt.comp (g := φ_w) 0 (by simpa [γ] using hd) hγ.differentiableAt)
    obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hf1_diff.hasDerivAt
    have hγ1 : ∀ s : ℝ, (γ s) 1 = 3 / 2 + s := fun s ↦ by simp [γ, x_int]
    have hf1_0 : f1 0 = 3 / 2 := by
      change (φ_w (γ 0)) 1 = 3 / 2; dsimp [φ_w]; rw [hγ1 0]; norm_num
    have hl_lim : Filter.Tendsto (slope f1 0) (𝓝[<] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      have hv : f1 s = 3 / 2 + s := by
        change (φ_w (γ s)) 1 = 3 / 2 + s; dsimp [φ_w]; rw [hγ1 s]
        have hle : 3 / 2 + s ≤ 3 / 2 := by linarith
        simp only [hle, ↓reduceIte]
      rw [slope_def_field, hv, hf1_0]; field_simp [hs.ne]; ring
    have hr_lim : Filter.Tendsto (slope f1 0) (𝓝[>] 0) (𝓝 (-1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hv : f1 s = 3 / 2 - s := by
        change (φ_w (γ s)) 1 = 3 / 2 - s; dsimp [φ_w]; rw [hγ1 s]
        have hnle : ¬ (3 / 2 + s ≤ 3 / 2) := by linarith
        simp only [hnle, ↓reduceIte]; ring
      rw [slope_def_field, hv, hf1_0]; field_simp [hs.ne']; ring
    linarith [tendsto_nhds_unique hl hl_lim, tendsto_nhds_unique hr hr_lim]
  let g : ℝ → ℝ := fun t ↦
    if t ≤ 3 / 2 then -t ^ 2 / 2000 else (3 - t) ^ 2 / 2 - 9 / 8 - 9 / 8000
  have hg_lip : LipschitzOnWith 3 g (Set.Icc (-1) 4) := by
    have hL : ∀ a ∈ Set.Icc (-1 : ℝ) (3 / 2), ∀ b ∈ Set.Icc (-1 : ℝ) (3 / 2),
        |(-a ^ 2 / 2000) - (-b ^ 2 / 2000)| ≤ 3 * |a - b| := fun a ha b hb ↦ by
      rw [show (-a ^ 2 / 2000) - (-b ^ 2 / 2000) = (-(a + b) / 2000) * (a - b) by ring, abs_mul]
      have hbd : |-(a + b) / 2000| ≤ 3 := by
        rw [abs_div, abs_neg, show |(2000 : ℝ)| = 2000 by norm_num,
          div_le_iff₀ (by norm_num), abs_le]
        exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    have hR : ∀ a ∈ Set.Icc (3 / 2 : ℝ) 4, ∀ b ∈ Set.Icc (3 / 2 : ℝ) 4,
        |((3 - a) ^ 2 / 2 - 9 / 8 - 9 / 8000) - ((3 - b) ^ 2 / 2 - 9 / 8 - 9 / 8000)| ≤
          3 * |a - b| := fun a ha b hb ↦ by
      rw [show ((3 - a) ^ 2 / 2 - 9 / 8 - 9 / 8000) - ((3 - b) ^ 2 / 2 - 9 / 8 - 9 / 8000) =
          (((a + b) - 6) / 2) * (a - b) by ring, abs_mul]
      have hbd : |((a + b) - 6) / 2| ≤ 3 := by
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ (by norm_num), abs_le]
        exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    simp only [NNReal.coe_ofNat, Real.dist_eq, g]
    by_cases ha_le : a ≤ 3 / 2 <;> by_cases hb_le : b ≤ 3 / 2 <;>
      simp only [ha_le, hb_le, ↓reduceIte]
    · exact hL a ⟨ha.1, ha_le⟩ b ⟨hb.1, hb_le⟩
    · have hb_gt : 3 / 2 < b := not_le.mp hb_le
      have h1 := hL a ⟨ha.1, ha_le⟩ (3 / 2) ⟨by norm_num, le_rfl⟩
      have h2 := hR (3 / 2) ⟨le_rfl, by norm_num⟩ b ⟨hb_gt.le, hb.2⟩
      have hm1 : -(3 / 2 : ℝ) ^ 2 / 2000 = -9 / 8000 := by norm_num
      have hm2 : (3 - (3 / 2 : ℝ)) ^ 2 / 2 - 9 / 8 - 9 / 8000 = -9 / 8000 := by norm_num
      rw [hm1, show |a - 3 / 2| = 3 / 2 - a from (abs_of_nonpos (by linarith)).trans (by ring)]
        at h1
      rw [hm2, show |3 / 2 - b| = b - 3 / 2 from (abs_of_nonpos (by linarith)).trans (by ring)]
        at h2
      have htri := abs_sub_le (-a ^ 2 / 2000) (-9 / 8000) ((3 - b) ^ 2 / 2 - 9 / 8 - 9 / 8000)
      rw [show |a - b| = b - a from (abs_of_nonpos (by linarith)).trans (by ring)]
      linarith
    · have ha_gt : 3 / 2 < a := not_le.mp ha_le
      have h1 := hR a ⟨ha_gt.le, ha.2⟩ (3 / 2) ⟨le_rfl, by norm_num⟩
      have h2 := hL (3 / 2) ⟨by norm_num, le_rfl⟩ b ⟨hb.1, hb_le⟩
      have hm1 : (3 - (3 / 2 : ℝ)) ^ 2 / 2 - 9 / 8 - 9 / 8000 = -9 / 8000 := by norm_num
      have hm2 : -(3 / 2 : ℝ) ^ 2 / 2000 = -9 / 8000 := by norm_num
      rw [hm1, show |a - 3 / 2| = a - 3 / 2 from abs_of_nonneg (by linarith)] at h1
      rw [hm2, show |3 / 2 - b| = 3 / 2 - b from abs_of_nonneg (by linarith)] at h2
      have htri := abs_sub_le ((3 - a) ^ 2 / 2 - 9 / 8 - 9 / 8000) (-9 / 8000) (-b ^ 2 / 2000)
      rw [show |a - b| = a - b from abs_of_nonneg (by linarith)]
      linarith
    · exact hR a ⟨(not_le.mp ha_le).le, ha.2⟩ b ⟨(not_le.mp hb_le).le, hb.2⟩
  let R := planarRect 0 (9 / 10) 0 3
  let S : Set Euc(2) := {y | y 1 ∈ Set.Icc (-1) 4}
  have hlip_S : LipschitzOnWith 3 φ_pw S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    exact (hg_lip.dist_le_mul (x 1) hx (y 1) hy).trans
      (by
        simp only [NNReal.coe_ofNat, dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) (1 : Fin 2)) (by norm_num))
  have hR_sub_S : R ⊆ S := fun x hx ↦ by
    rw [mem_planarRect_iff] at hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hloc_lip : LocallyLipschitzOn (interior R) φ_pw := fun x hx ↦ by
    have hxR := mem_planarRect_iff.mp (interior_subset hx)
    have hopen : {y : Euc(2) | y 1 ∈ Set.Ioo (-1) 4} ∈ 𝓝 x :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds
        (by change -1 < x 1 ∧ x 1 < 4; exact ⟨by linarith [hxR.2.1], by linarith [hxR.2.2]⟩)
    exact ⟨3, S, nhdsWithin_le_nhds (Filter.mem_of_superset hopen fun y hy ↦ ⟨hy.1.le, hy.2.le⟩),
      hlip_S⟩
  have hφw_cont : Continuous φ_w := by
    have htent : (fun x : Euc(2) ↦ if x 1 ≤ 3 / 2 then x 1 else 3 - x 1) =
        fun x ↦ min (x 1) (3 - x 1) := by
      ext x; by_cases h : x 1 ≤ 3 / 2
      · simp only [h, ↓reduceIte]; exact (min_eq_left (by linarith)).symm
      · simp only [h, ↓reduceIte]; exact (min_eq_right (by linarith)).symm
    have heq : φ_w = fun x ↦ planarPt 0 (min (x 1) (3 - x 1)) := by
      ext x i; dsimp only [φ_w]; rw [congrFun htent x]
    rw [heq]
    exact contDiff_planarPt.continuous.comp (continuous_const.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.min
        (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)))
  have hglobal : ∀ q : Euc(2) → ℝ, ContDiff ℝ 1 q →
      (∫ x in R, ⟪φ_w x, gradient q x⟫_ℝ) +
        ∫ x in R, (continuumIndicator dualContinuumIntervals 0 (c x) -
          1 * continuumIndicator dualContinuumIntervals 1 (c x)) * q x = 0 := by
    intro q hq
    have hq_diff : Differentiable ℝ q := hq.differentiable one_ne_zero
    have hq1_cont : Continuous (fun x ↦ TauCeti.PDE.coordPartial q 1 x) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).continuous.comp
        (hq.continuous_fderiv one_ne_zero)
    let τ : ℝ → ℝ := fun x₁ ↦ if x₁ ≤ 3 / 2 then x₁ else 3 - x₁
    let σ : ℝ → ℝ := fun x₁ ↦ if x₁ ≤ 3 / 2 then 1 else -1
    have hτ_cont : Continuous τ := by
      have heq : τ = fun x₁ ↦ min x₁ (3 - x₁) := by
        ext x₁; dsimp [τ]; by_cases h : x₁ ≤ 3 / 2
        · simp only [h, ↓reduceIte]; exact (min_eq_left (by linarith)).symm
        · simp only [h, ↓reduceIte]; exact (min_eq_right (by linarith)).symm
      rw [heq]; exact continuous_id.min (continuous_const.sub continuous_id)
    have hσ_meas : Measurable σ :=
      measurable_const.piecewise measurableSet_Iic measurable_const
    have hq_grad_cont : Continuous (gradient q) :=
      (InnerProductSpace.toDual ℝ Euc(2)).symm.continuous.comp (hq.continuous_fderiv one_ne_zero)
    have hint1 : IntegrableOn (fun x ↦ ⟪φ_w x, gradient q x⟫_ℝ) R volume :=
      (hφw_cont.inner hq_grad_cont).continuousOn.integrableOn_compact
        (isCompact_planarRect 0 (9 / 10) 0 3)
    have hae_src : ∀ᵐ x ∂volume.restrict R,
        (continuumIndicator dualContinuumIntervals 0 (c x) -
          1 * continuumIndicator dualContinuumIntervals 1 (c x)) * q x = σ (x 1) * q x := by
      filter_upwards [MeasureTheory.ae_restrict_of_ae (ae_coord_ne_sc 1 (3 / 2)),
        MeasureTheory.ae_restrict_mem (measurableSet_planarRect 0 (9 / 10) 0 3)] with x hx_ne hxR
      rw [mem_planarRect_iff] at hxR
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · have hm0 := hc0 x ⟨hxR.2.1, hlt.le⟩
        have hm1 : c x ∉ dualContinuumIntervals 1 := Set.disjoint_left.mp
          (pairwise_disjoint_dualContinuumIntervals (by decide : (0 : Fin 2) ≠ 1)) hm0
        dsimp [σ]; simp only [hlt.le, ↓reduceIte, continuumIndicator_mem hm0,
          continuumIndicator_notMem hm1]; ring
      · have hm1 := hc1 x ⟨hgt, hxR.2.2⟩
        have hm0 : c x ∉ dualContinuumIntervals 0 := Set.disjoint_right.mp
          (pairwise_disjoint_dualContinuumIntervals (by decide : (0 : Fin 2) ≠ 1)) hm1
        have hnle : ¬ x 1 ≤ 3 / 2 := not_le.mpr hgt
        dsimp [σ]; simp only [hnle, ↓reduceIte, continuumIndicator_notMem hm0,
          continuumIndicator_mem hm1]; ring
    have hσq_int : IntegrableOn (fun x : Euc(2) ↦ σ (x 1) * q x) R volume := by
      obtain ⟨Bq, hBq⟩ := (isCompact_planarRect 0 (9 / 10) 0 3).exists_bound_of_continuousOn
        hq.continuous.continuousOn
      refine Measure.integrableOn_of_bounded
        (isCompact_planarRect 0 (9 / 10) 0 3).measure_lt_top.ne
        (((hσ_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable).mul
          hq.continuous.measurable).aestronglyMeasurable) (M := |Bq| + 1) ?_
      refine (MeasureTheory.ae_restrict_mem (measurableSet_planarRect 0 (9 / 10) 0 3)).mono
        fun x hx ↦ ?_
      have hσ1 : |σ (x 1)| = 1 := by dsimp [σ]; split_ifs <;> norm_num
      have hb := hBq x hx; rw [Real.norm_eq_abs] at hb ⊢
      rw [abs_mul, hσ1, one_mul]; linarith [le_abs_self Bq]
    rw [MeasureTheory.integral_congr_ae hae_src, ← MeasureTheory.integral_add hint1 hσq_int]
    have hin : ∀ x : Euc(2), ⟪φ_w x, gradient q x⟫_ℝ + σ (x 1) * q x =
        τ (x 1) * TauCeti.PDE.coordPartial q 1 x + σ (x 1) * q x := fun x ↦ by
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [φ_w, τ, star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, planarPt_zero,
        planarPt_one, TauCeti.PDE.gradient_apply_eq_coordPartial]
      ring
    simp_rw [hin]
    rw [setIntegral_planarRect_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict]
    let H : ℝ × ℝ → ℝ := fun p ↦
      τ p.2 * TauCeti.PDE.coordPartial q 1 (planarPt p.1 p.2) + σ p.2 * q (planarPt p.1 p.2)
    have hpt : (fun p : ℝ × ℝ ↦
        τ (planarPt p.1 p.2 1) * TauCeti.PDE.coordPartial q 1 (planarPt p.1 p.2) +
          σ (planarPt p.1 p.2 1) * q (planarPt p.1 p.2)) = H := by
      ext p; simp [H, planarPt_one]
    have hK : IsCompact (Set.Icc (0 : ℝ) (9 / 10) ×ˢ Set.Icc (0 : ℝ) 3) :=
      isCompact_Icc.prod isCompact_Icc
    let G1 : ℝ × ℝ → ℝ := fun p ↦ τ p.2 * TauCeti.PDE.coordPartial q 1 (planarPt p.1 p.2)
    let G2 : ℝ × ℝ → ℝ := fun p ↦ q (planarPt p.1 p.2)
    have hG1_cont : Continuous G1 :=
      (hτ_cont.comp continuous_snd).mul (hq1_cont.comp contDiff_planarPt.continuous)
    have hG2_cont : Continuous G2 := hq.continuous.comp contDiff_planarPt.continuous
    obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn hG1_cont.continuousOn
    obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn hG2_cont.continuousOn
    have hH_int : Integrable H
        ((volume.restrict (Set.Icc (0 : ℝ) (9 / 10))).prod
          (volume.restrict (Set.Icc (0 : ℝ) 3))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine Measure.integrableOn_of_bounded hK.measure_lt_top.ne
        ((hG1_cont.measurable.add ((hσ_meas.comp measurable_snd).mul
          hG2_cont.measurable)).aestronglyMeasurable) (M := |B1| + |B2| + 1) ?_
      refine (MeasureTheory.ae_restrict_mem hK.measurableSet).mono fun p hp ↦ ?_
      have hb1 := hB1 p hp; have hb2 := hB2 p hp
      rw [Real.norm_eq_abs] at hb1 hb2 ⊢
      have hσ1 : |σ p.2| = 1 := by dsimp [σ]; split_ifs <;> norm_num
      have hσG2 : |σ p.2 * G2 p| = |G2 p| := by rw [abs_mul, hσ1, one_mul]
      have htri : |H p| ≤ |G1 p| + |σ p.2 * G2 p| := abs_add_le (G1 p) (σ p.2 * G2 p)
      rw [hσG2] at htri
      linarith [le_abs_self B1, le_abs_self B2]
    rw [hpt, MeasureTheory.integral_prod H hH_int,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    refine (intervalIntegral.integral_congr fun x₀ _ ↦ ?_).trans intervalIntegral.integral_zero
    dsimp only [H]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hsplit : Set.Ioc (0 : ℝ) 3 = Set.Ioc 0 (3 / 2) ∪ Set.Ioc (3 / 2) 3 :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (3 / 2)) (Set.Ioc (3 / 2) 3) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hpt_x0 : Continuous (fun x₁ : ℝ ↦ planarPt x₀ x₁) :=
      contDiff_planarPt.continuous.comp (continuous_const.prodMk continuous_id)
    have hint_slice : IntegrableOn
        (fun x₁ : ℝ ↦ τ x₁ * TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁) +
          σ x₁ * q (planarPt x₀ x₁)) (Set.Ioc 0 3) volume := by
      have hsub1 : IntegrableOn
          (fun x₁ : ℝ ↦ τ x₁ * TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁))
          (Set.Icc 0 3) volume :=
        (hτ_cont.mul (hq1_cont.comp hpt_x0)).continuousOn.integrableOn_compact isCompact_Icc
      let qx0 : ℝ → ℝ := fun x₁ ↦ q (planarPt x₀ x₁)
      have hqx0_cont : Continuous qx0 := hq.continuous.comp hpt_x0
      obtain ⟨Bq0, hBq0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ) 3) hqx0_cont.continuousOn
      have hsub2 : IntegrableOn (fun x₁ : ℝ ↦ σ x₁ * q (planarPt x₀ x₁)) (Set.Icc 0 3) volume := by
        refine Measure.integrableOn_of_bounded isCompact_Icc.measure_lt_top.ne
          ((hσ_meas.mul hqx0_cont.measurable).aestronglyMeasurable) (M := |Bq0| + 1) ?_
        refine (MeasureTheory.ae_restrict_mem measurableSet_Icc).mono fun x₁ hx₁ ↦ ?_
        have hσ1 : |σ x₁| = 1 := by dsimp [σ]; split_ifs <;> norm_num
        have hb : ‖qx0 x₁‖ ≤ Bq0 := hBq0 x₁ hx₁
        rw [Real.norm_eq_abs] at hb ⊢
        change |σ x₁ * qx0 x₁| ≤ |Bq0| + 1
        rw [abs_mul, hσ1, one_mul]; linarith [le_abs_self Bq0]
      exact (hsub1.add hsub2).mono_set Set.Ioc_subset_Icc_self
    rw [hsplit] at hint_slice ⊢
    rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
      (hint_slice.mono_set Set.subset_union_left) (hint_slice.mono_set Set.subset_union_right)]
    have hL_eq : (∫ x₁ in Set.Ioc (0 : ℝ) (3 / 2),
        (τ x₁ * TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁) + σ x₁ * q (planarPt x₀ x₁))) =
        (3 / 2 : ℝ) * q (planarPt x₀ (3 / 2)) := by
      have hcongr : (∫ x₁ in Set.Ioc (0 : ℝ) (3 / 2),
          (τ x₁ * TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁) + σ x₁ * q (planarPt x₀ x₁))) =
          ∫ x₁ in Set.Ioc (0 : ℝ) (3 / 2),
            (x₁ * TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁) + 1 * q (planarPt x₀ x₁)) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x₁ hx₁ ↦ by
          dsimp [τ, σ]; simp only [hx₁.2, ↓reduceIte]
      rw [hcongr, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := 3 / 2)
        (f := fun x₁ : ℝ ↦ x₁ * q (planarPt x₀ x₁))
        (f' := fun x₁ : ℝ ↦ x₁ * TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁) +
          1 * q (planarPt x₀ x₁))
        (fun x₁ _ ↦ by
          have hdq : HasDerivAt (fun s ↦ q (planarPt x₀ s))
              (TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁)) x₁ := by
            simpa [TauCeti.PDE.coordPartial_def, Function.comp_def] using
              HasFDerivAt.comp_hasDerivAt x₁ (hq_diff (planarPt x₀ x₁)).hasFDerivAt
                (hasDerivAt_planarPt_snd x₀ x₁)
          exact ((hasDerivAt_id x₁).mul hdq).congr_deriv (by dsimp; ring))
        (((continuous_id.mul (hq1_cont.comp hpt_x0)).add
          (continuous_const.mul (hq.continuous.comp hpt_x0))).intervalIntegrable 0 (3 / 2))
      rw [hftc]; ring
    have hR_eq : (∫ x₁ in Set.Ioc (3 / 2 : ℝ) 3,
        (τ x₁ * TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁) + σ x₁ * q (planarPt x₀ x₁))) =
        -(3 / 2 : ℝ) * q (planarPt x₀ (3 / 2)) := by
      have hcongr : (∫ x₁ in Set.Ioc (3 / 2 : ℝ) 3,
          (τ x₁ * TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁) + σ x₁ * q (planarPt x₀ x₁))) =
          ∫ x₁ in Set.Ioc (3 / 2 : ℝ) 3,
            ((3 - x₁) * TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁) +
              (-1) * q (planarPt x₀ x₁)) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x₁ hx₁ ↦ by
          have hnle : ¬ x₁ ≤ 3 / 2 := not_le.mpr hx₁.1
          dsimp [τ, σ]; simp only [hnle, ↓reduceIte]
      rw [hcongr, ← intervalIntegral.integral_of_le (by norm_num : (3 / 2 : ℝ) ≤ 3)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (3 / 2 : ℝ)) (b := 3)
        (f := fun x₁ : ℝ ↦ (3 - x₁) * q (planarPt x₀ x₁))
        (f' := fun x₁ : ℝ ↦ (3 - x₁) * TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁) +
          (-1) * q (planarPt x₀ x₁))
        (fun x₁ _ ↦ by
          have hdq : HasDerivAt (fun s ↦ q (planarPt x₀ s))
              (TauCeti.PDE.coordPartial q 1 (planarPt x₀ x₁)) x₁ := by
            simpa [TauCeti.PDE.coordPartial_def, Function.comp_def] using
              HasFDerivAt.comp_hasDerivAt x₁ (hq_diff (planarPt x₀ x₁)).hasFDerivAt
                (hasDerivAt_planarPt_snd x₀ x₁)
          have hsub : HasDerivAt (fun s : ℝ ↦ 3 - s) (-1) x₁ :=
            ((hasDerivAt_const x₁ (3 : ℝ)).sub (hasDerivAt_id x₁)).congr_deriv (by ring)
          exact (hsub.mul hdq).congr_deriv (by ring))
        ((((continuous_const.sub continuous_id).mul (hq1_cont.comp hpt_x0)).add
          (continuous_const.mul (hq.continuous.comp hpt_x0))).intervalIntegrable (3 / 2) 3)
      rw [hftc]; ring
    rw [hL_eq, hR_eq]; ring
  refine ⟨hvol0, hvol1, hx_int, hnd_w, ⟨⟨(hlip_S.mono hR_sub_S).continuousOn,
    LocallyLipschitzOn.hasWeakFDerivOn_fderiv (Ω := ⟨interior R, isOpen_interior⟩) hloc_lip,
    hφw_cont.continuousOn.integrableOn_compact (isCompact_planarRect 0 (9 / 10) 0 3),
    ?_, fun q ↦ ?_⟩, hglobal, fun _ _ ↦ by simp [φ_w], fun _ _ ↦ ?_⟩⟩
  · filter_upwards [ae_coord_ne_sc 1 (3 / 2)] with x hx_ne hxR
    rw [mem_planarRect_iff] at hxR
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hev : φ_pw =ᶠ[𝓝 x] fun y ↦ -(y 1) ^ 2 / 2000 := by
        filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          continuous_const).mem_nhds hlt] with y (hy : y 1 < 3 / 2)
        dsimp [φ_pw]; simp only [hy.le, ↓reduceIte]
      have hd : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2000) (-(x 1 / 1000)) (x 1) :=
        (((hasDerivAt_pow 2 (x 1)).neg).div_const (2000 : ℝ)).congr_deriv (by ring)
      have hg := (HasDerivAt.comp_hasGradientAt (g := fun y : Euc(2) ↦ y 1)
        (x := x) hd (hasGradientAt_fin2_proj 1 x)).congr_of_eventuallyEq hev
      have hmob : highContrastMobility (c x) = 1000 :=
        highContrastMobility_of_mem_zero (hc0 x ⟨hxR.2.1, hlt.le⟩)
      refine ⟨hg.differentiableAt, highContrastMobility_ne_zero _, ?_⟩
      rw [hmob, hg.gradient]
      ext i; fin_cases i
      · simp [φ_w]
      · dsimp [φ_w]; simp [hlt.le]; ring
    · have hev : φ_pw =ᶠ[𝓝 x] fun y ↦ (3 - y 1) ^ 2 / 2 - 9 / 8 - 9 / 8000 := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hgt]
          with y (hy : 3 / 2 < y 1)
        have hnle : ¬ y 1 ≤ 3 / 2 := not_le.mpr hy
        dsimp [φ_pw]; simp only [hnle, ↓reduceIte]
      have hd : HasDerivAt (fun t : ℝ ↦ (3 - t) ^ 2 / 2 - 9 / 8 - 9 / 8000) (-(3 - x 1)) (x 1) := by
        have hs : HasDerivAt (fun t : ℝ ↦ 3 - t) (-1) (x 1) :=
          ((hasDerivAt_const (x 1) (3 : ℝ)).sub (hasDerivAt_id (x 1))).congr_deriv (by ring)
        exact (((hs.pow 2).div_const (2 : ℝ)).sub_const (9 / 8 : ℝ) |>.sub_const
          (9 / 8000 : ℝ)).congr_deriv (by ring)
      have hg := (HasDerivAt.comp_hasGradientAt (g := fun y : Euc(2) ↦ y 1)
        (x := x) hd (hasGradientAt_fin2_proj 1 x)).congr_of_eventuallyEq hev
      have hmob : highContrastMobility (c x) = 1 :=
        highContrastMobility_of_mem_one (hc1 x ⟨hgt, hxR.2.2⟩)
      have hnle : ¬ x 1 ≤ 3 / 2 := not_le.mpr hgt
      refine ⟨hg.differentiableAt, highContrastMobility_ne_zero _, ?_⟩
      rw [hmob, hg.gradient]
      ext i; fin_cases i
      · simp [φ_w]
      · dsimp [φ_w]; simp [hnle]
  · have heq1 : (∫ x in interior R, ⟪φ_w x, gradient (q : Euc(2) → ℝ) x⟫_ℝ) =
        ∫ x in R, ⟪φ_w x, gradient (q : Euc(2) → ℝ) x⟫_ℝ := by
      symm
      exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_planarRect 0 (9 / 10) 0 3).nullMeasurableSet interior_subset
        (Filter.Eventually.of_forall fun x ⟨_, hx⟩ ↦ by
          rw [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (q.tsupport_subset hm),
            inner_zero_right])
    have heq2 : (∫ x in interior R,
        (continuumIndicator dualContinuumIntervals 0 (c x) -
          1 * continuumIndicator dualContinuumIntervals 1 (c x)) * (q : Euc(2) → ℝ) x) =
        ∫ x in R,
          (continuumIndicator dualContinuumIntervals 0 (c x) -
            1 * continuumIndicator dualContinuumIntervals 1 (c x)) * (q : Euc(2) → ℝ) x := by
      symm
      exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_planarRect 0 (9 / 10) 0 3).nullMeasurableSet interior_subset
        (Filter.Eventually.of_forall fun x ⟨_, hx⟩ ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (q.tsupport_subset hm), mul_zero])
    rw [heq1, heq2]
    exact hglobal (q : Euc(2) → ℝ) (q.contDiff.of_le (by simp))
  · constructor
    · simp [φ_w]; norm_num
    · simp [φ_w]

end SimplifiedCellProblems

end Papers.arxiv_2511_11874

end
