module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linwan Feng, David Shirokoff, Wooyoung
   Choi, "Preconditioning and Linearly Implicit Time Integration for the Serre-Green-Naghdi
   Equations", arXiv:2506.16045v1, https://arxiv.org/abs/2506.16045v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16045.PreconditionerBounds
public import Papers.arxiv_2506_16045.QuasiOptimality
public import Papers.arxiv_2506_16045.SGNModel
public import Papers.arxiv_2506_16045.ZeroStability

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# End-to-End Galerkin Preconditioning, PCG, Quasi-Optimality, and Zero-Stability

This module synthesizes the variational preconditioner bounds, quasi-optimality estimates, and
index-1 differential-algebraic zero-stability theory of `arXiv:2506.16045v1` into end-to-end
Galerkin stability theorems (abstract, periodic $H(\mathrm{div})$, zero-normal-trace
$H_0(\mathrm{div})$, and decoupled replacement coefficients), concrete RK4 and linearly implicit
SBDF2 Galerkin step solvability, strong-to-weak SGN PDE operator bridges, and a concrete
non-degenerate 2D variable-bathymetry periodic witness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_16045.IsZeroStable`, `Papers.arxiv_2506_16045.PcgChebyshevConvergent`,
  `Papers.arxiv_2506_16045.GenEigenvaluesInIcc`: canonical predicates for uniform boundedness of
  coupled zero-stability trajectories, Chebyshev energy-norm PCG convergence, and generalized
  eigenvalue localization in `[κ⁻¹, 1]`.
* `Papers.arxiv_2506_16045.galerkin_sgn_preconditioned_zeroStable_abstract`,
  `Papers.arxiv_2506_16045.galerkin_sgn_preconditioned_zeroStable_full`: end-to-end Galerkin
  positive definiteness, continuum Rayleigh and operator-conditioning bounds, split-preconditioned
  $L^2$ condition-number bounds, quasi-optimality of `kappaUb`, discrete real and complex
  eigenvalue localization inside `zeroStabilityRegion`, mesh-independent PCG convergence, and
  uniform boundedness of coupled SBDF1 and SBDF2 trajectories.
* `Papers.arxiv_2506_16045.galerkin_sgn_preconditioned_zeroStable_periodicHDiv`,
  `Papers.arxiv_2506_16045.galerkin_sgn_preconditioned_zeroStable_zeroNormalDiv`: direct
  specializations to `PeriodicHDiv.Space 2 L` and `SobolevH0Div.Space volume Ω`.
* `Papers.arxiv_2506_16045.galerkin_sgn_replacement_zeroStable_abstract`: end-to-end Galerkin
  preconditioning, PCG convergence, eigenvalue localization, and SBDF1/SBDF2 zero-stability for
  the decoupled replacement coefficients `(sigmaStarStar, alphaStarStar, kappaUbStarStar)`.
* `Papers.arxiv_2506_16045.sampleBathymetry`, `Papers.arxiv_2506_16045.sampleDepth`,
  `Papers.arxiv_2506_16045.sampleGalerkinBasis`,
  `Papers.arxiv_2506_16045.intendedDomain_variableBathymetry_joint_witness`: concrete 2D
  variable-bathymetry, non-constant-depth periodic test domain with exact essential extrema
  (`etaMin = 1`, `etaMax = 3`, `gradHMax = 2 * π`) and joint verification of all theorem
  conclusions.
* `Papers.arxiv_2506_16045.sgnPlanarStrongOp_eq_sgnStrongOp`,
  `Papers.arxiv_2506_16045.posDefToEuclideanEquiv`,
  `Papers.arxiv_2506_16045.galerkin_rk4_stage_pcg_solvable`,
  `Papers.arxiv_2506_16045.existsUnique_galerkin_sbdf2_constraint_step`,
  `Papers.arxiv_2506_16045.intendedDomain_sample_sbdf2_solvable_and_zeroStable`,
  `Papers.arxiv_2506_16045.isSGNImExStep_sbdf2_of_stationary_isSGNConstraintSolution`:
  strong-operator identification between `SGNModel` and `PreconditionerBounds`, unique Galerkin
  RK4 stage and SBDF2 ImEx constraint solvability, and continuous smooth-field instantiation of
  `IsSGNERK4Step`, `IsSGNExplicitMultistepStep`, and `IsSGNImExStep`.

## Source correspondence

* Section 3.2 (`Sub:PCG`, `eq:CGRate`, `Def:PCG_cond_num`, `Exp:RayleighQuotients`, `rmk:meshInd`),
  Section 4 (`Thm:CondNumBnd`, `Eq:CondNumBound`, `Eq:EigValueBound`), Section 5.4
  (`subsec:zerostability`, `Eq:ZeroStability`, `Eq:GenEV`, `Fig:StabilityRegion`), and
  Appendix B (`Thm:Quasiopt`): `IsZeroStable`, `PcgChebyshevConvergent`, `GenEigenvaluesInIcc`,
  `galerkin_sgn_preconditioned_zeroStable_abstract`,
  `galerkin_sgn_preconditioned_zeroStable_full`,
  `galerkin_sgn_preconditioned_zeroStable_periodicHDiv`,
  `galerkin_sgn_preconditioned_zeroStable_zeroNormalDiv`.
* Section 4, Remark 4 (`rmk:replacementcoeff`, `(4.11)`–`(4.12)`):
  `galerkin_sgn_replacement_zeroStable_abstract`.
* Section 4 (`(4.6)`–`(4.8)`) and Section 6.3 (`subsec:2dpreconditioner`): `sampleBathymetry`,
  `sampleDepth`, `sampleGalerkinBasis`, `gradHMax_sampleBathymetry_eq`,
  `etaMin_sampleDepth_eq_one`, `etaMax_sampleDepth_eq_three`,
  `linearIndependent_sampleGalerkinBasis`, `intendedDomain_variableBathymetry_joint_witness`.
* Section 2.2 `(Def:G)` & Section 3.1: `planarDiv_eq_spatialDiv`,
  `sgnPlanarStrongOp_eq_sgnStrongOp`, `integral_inner_sgnStrongOp_testFunction_eq_bilinBVal`,
  `sgnPeriodicStrongOp_toRectTorus`.
* Sections 5.1–5.3 `(Eq:ERK)`, `(Eq:AB)`, `(Eq:MM)`: `posDefToEuclideanEquiv`,
  `galerkin_rk4_stage_pcg_solvable`, `existsUnique_galerkin_sbdf2_constraint_step`,
  `intendedDomain_sample_sbdf2_solvable_and_zeroStable`, `smoothVec2Submodule`,
  `precondStrongOpLinear`, `sgnStrongOpLinear`,
  `isSGNERK4Step_of_stationary_isSGNConstraintSolution`,
  `isSGNExplicitMultistepStep_ab_of_stationary_isSGNConstraintSolution`,
  `isSGNImExStep_sbdf2_of_stationary_isSGNConstraintSolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16045

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix ComplexOrder Matrix.Norms.L2Operator Distributions
  Gradient

section Predicates

/-- Zero-stability of an `s`-step linearly implicit multistep scheme `M` for the matrix pair
`(A, G)`: every coupled `Δt = 0` trajectory `(w, p)` is uniformly bounded. -/
def IsZeroStable {s m : ℕ} (M : ImExMultistepCoeffs s)
    (A G : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ (w p : ℕ → EuclideanSpace ℝ (Fin m)), IsZeroStabilityTrajectory M A G w p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖w n‖ ≤ C ∧ ‖p n‖ ≤ C

/-- Definitional formula for `IsZeroStable`. -/
theorem isZeroStable_def {s m : ℕ} (M : ImExMultistepCoeffs s)
    (A G : Matrix (Fin m) (Fin m) ℝ) :
    IsZeroStable M A G =
      (∀ (w p : ℕ → EuclideanSpace ℝ (Fin m)), IsZeroStabilityTrajectory M A G w p →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖w n‖ ≤ C ∧ ‖p n‖ ≤ C) := by rfl

/-- Characterization of `IsZeroStable`. -/
@[simp] theorem isZeroStable_iff {s m : ℕ} {M : ImExMultistepCoeffs s}
    {A G : Matrix (Fin m) (Fin m) ℝ} :
    IsZeroStable M A G ↔
      ∀ (w p : ℕ → EuclideanSpace ℝ (Fin m)), IsZeroStabilityTrajectory M A G w p →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖w n‖ ≤ C ∧ ‖p n‖ ≤ C := by rfl

/-- Mesh-independent Chebyshev energy-norm convergence for preconditioned conjugate gradients
applied to `G x = b` with preconditioner `P` and condition-number bound `κ`. -/
def PcgChebyshevConvergent {m : ℕ} (G P : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) : Prop :=
  let q := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  ∀ (b u₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ),
    G.energyNorm (G.pcgIterate P b u₀ j - G⁻¹.toEuclideanLin b) ≤
      2 * q ^ j * G.energyNorm (u₀ - G⁻¹.toEuclideanLin b)

/-- Definitional formula for `PcgChebyshevConvergent`. -/
theorem pcgChebyshevConvergent_def {m : ℕ} (G P : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) :
    PcgChebyshevConvergent G P κ =
      (∀ (b u₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ),
        G.energyNorm (G.pcgIterate P b u₀ j - G⁻¹.toEuclideanLin b) ≤
          2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ j *
            G.energyNorm (u₀ - G⁻¹.toEuclideanLin b)) := by rfl

/-- Characterization of `PcgChebyshevConvergent`. -/
@[simp] theorem pcgChebyshevConvergent_iff {m : ℕ}
    {G P : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ} :
    PcgChebyshevConvergent G P κ ↔
      ∀ (b u₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ),
        G.energyNorm (G.pcgIterate P b u₀ j - G⁻¹.toEuclideanLin b) ≤
          2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ j *
            G.energyNorm (u₀ - G⁻¹.toEuclideanLin b) := by rfl

/-- Real and complex generalized eigenvalue localization for `(A, G)` inside `[κ⁻¹, 1]`. -/
def GenEigenvaluesInIcc {m : ℕ} (A G : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) : Prop :=
  (∀ (c : Fin m → ℝ) (eigVal : ℝ), c ≠ 0 → G *ᵥ c = eigVal • (A *ᵥ c) →
    κ⁻¹ ≤ eigVal ∧ eigVal ≤ 1) ∧
  (∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A G pBar lam →
    lam.im = 0 ∧ κ⁻¹ ≤ lam.re ∧ lam.re ≤ 1)

/-- Definitional formula for `GenEigenvaluesInIcc`. -/
theorem genEigenvaluesInIcc_def {m : ℕ} (A G : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) :
    GenEigenvaluesInIcc A G κ =
      ((∀ (c : Fin m → ℝ) (eigVal : ℝ), c ≠ 0 → G *ᵥ c = eigVal • (A *ᵥ c) →
        κ⁻¹ ≤ eigVal ∧ eigVal ≤ 1) ∧
      (∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A G pBar lam →
        lam.im = 0 ∧ κ⁻¹ ≤ lam.re ∧ lam.re ≤ 1)) := by rfl

/-- Characterization of `GenEigenvaluesInIcc`. -/
@[simp] theorem genEigenvaluesInIcc_iff {m : ℕ}
    {A G : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ} :
    GenEigenvaluesInIcc A G κ ↔
      (∀ (c : Fin m → ℝ) (eigVal : ℝ), c ≠ 0 → G *ᵥ c = eigVal • (A *ᵥ c) →
        κ⁻¹ ≤ eigVal ∧ eigVal ≤ 1) ∧
      (∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A G pBar lam →
        lam.im = 0 ∧ κ⁻¹ ≤ lam.re ∧ lam.re ≤ 1) := by rfl

end Predicates

section Helpers

/-- Positivity witness `0 < (1 : ℝ)` for unit-period torus coordinates. -/
local instance instFactPosOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private local instance instIsFiniteMeasureAddCircleOne :
    IsFiniteMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  refine ⟨?_⟩
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.ofReal_lt_top

private local instance instNeZeroVolumeAddCircleOne :
    NeZero (volume : Measure (AddCircle (1 : ℝ))) := by
  refine ⟨fun h0 ↦ ?_⟩
  have huniv : (volume : Measure (AddCircle (1 : ℝ))) Set.univ = 0 := by simp [h0]
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, measure_univ, smul_eq_mul, mul_one]
    at huniv
  exact ENNReal.ofReal_pos.mpr zero_lt_one |>.ne' huniv

private theorem bilinAPeriodic_eq (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)] (σ α : ℝ) :
    bilinAPeriodic L σ α =
      bilinA (PeriodicHDiv.valueL (d := 2) (L := L))
        (PeriodicHDiv.divL (d := 2) (L := L)) σ α := by ext u v; simp

private theorem bilinBPeriodic_eq (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)]
    {η : PeriodicHDiv.RectTorus 2 L → ℝ}
    {gradH : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ volume) (hgrad : MemLp gradH ∞ volume) :
    bilinBPeriodic L hη hgrad =
      bilinB (PeriodicHDiv.valueL (d := 2) (L := L))
        (PeriodicHDiv.divL (d := 2) (L := L)) hη hgrad := by ext u v; simp

private theorem bilinAZeroNormalDiv_eq (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (σ α : ℝ) :
    bilinAZeroNormalDiv Ω σ α =
      bilinA (SobolevH0Div.valueL (μ := volume) (Ω := Ω))
        (SobolevH0Div.divL (μ := volume) (Ω := Ω)) σ α := by ext u v; simp

private theorem bilinBZeroNormalDiv_eq (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ (volume.restrict Ω)) (hgrad : MemLp gradH ∞ (volume.restrict Ω)) :
    bilinBZeroNormalDiv Ω hη hgrad =
      bilinB (SobolevH0Div.valueL (μ := volume) (Ω := Ω))
        (SobolevH0Div.divL (μ := volume) (Ω := Ω)) hη hgrad := by ext u v; simp

private theorem neZero_volume_rectTorus_two (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)] :
    NeZero (volume : Measure (PeriodicHDiv.RectTorus 2 L)) := by
  refine ⟨fun h0 ↦ ?_⟩
  have h := PeriodicHDiv.volume_rectTorus_univ 2 L
  rw [h0] at h
  simp only [FunLike.coe_zero, Pi.zero_apply, Fin.prod_univ_two, zero_eq_mul] at h
  exact h.elim (ENNReal.ofReal_pos.mpr (Fact.out : 0 < L 0)).ne'
    (ENNReal.ofReal_pos.mpr (Fact.out : 0 < L 1)).ne'

private theorem inner_toEuclideanLin_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ⟪w, M.toEuclideanLin w⟫_ℝ = w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (M.toEuclideanLin w).ofLp ⬝ᵥ star w.ofLp = _
  rw [show M.toEuclideanLin w = Matrix.toLpLin 2 2 M w from rfl, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, star_trivial, dotProduct_comm]

private theorem galerkin_sandwich_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {B_A B_G : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H}
    (hA_pd : (galerkinMat B_A v).PosDef) {μ L : ℝ}
    (hsand : ∀ w : H, μ * B_A w w ≤ B_G w w ∧ B_G w w ≤ L * B_A w w)
    (w : EuclideanSpace ℝ (Fin n)) :
    μ * RCLike.re ⟪w, ((galerkinMat B_A v)⁻¹)⁻¹.toEuclideanLin w⟫_ℝ ≤
        RCLike.re ⟪w, (galerkinMat B_G v).toEuclideanLin w⟫_ℝ ∧
      RCLike.re ⟪w, (galerkinMat B_G v).toEuclideanLin w⟫_ℝ ≤
        L * RCLike.re ⟪w, ((galerkinMat B_A v)⁻¹)⁻¹.toEuclideanLin w⟫_ℝ := by
  rw [Matrix.nonsing_inv_nonsing_inv _
      ((galerkinMat B_A v).isUnit_iff_isUnit_det.mp hA_pd.isUnit), RCLike.re_to_real,
    RCLike.re_to_real, inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
    dotProduct_galerkinMat_mulVec_two, dotProduct_galerkinMat_mulVec_two]
  exact hsand (∑ i, w.ofLp i • v i)

private theorem complex_hermitian_quad_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hMs : ∀ i j, M i j = M j i) (c : Fin n → ℂ) :
    star c ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ c) =
      (((fun i ↦ (c i).re) ⬝ᵥ (M *ᵥ fun i ↦ (c i).re) +
        (fun i ↦ (c i).im) ⬝ᵥ (M *ᵥ fun i ↦ (c i).im) : ℝ) : ℂ) := by
  let S := ∑ i : Fin n, ∑ j : Fin n,
    Complex.I * (M i j : ℂ) * ((c i).re * (c j).im - (c i).im * (c j).re)
  have hsplit : star c ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ c) =
      (((fun i ↦ (c i).re) ⬝ᵥ (M *ᵥ fun i ↦ (c i).re) +
        (fun i ↦ (c i).im) ⬝ᵥ (M *ᵥ fun i ↦ (c i).im) : ℝ) : ℂ) + S := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
      Complex.coe_algebraMap, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_add, S, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      apply Complex.ext <;> simp; ring
  have hswap : -S = S := by
    dsimp only [S]; rw [← Finset.sum_neg_distrib]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hMs j i]; ring
  rw [hsplit, (mul_eq_zero.mp (by linear_combination -hswap : (2 : ℂ) * S = 0)).resolve_left
    (by norm_num), add_zero]

private theorem im_eq_zero_of_complex_mul_real_eq_real {z : ℂ} {a b : ℝ} (ha : a ≠ 0)
    (h : z * (a : ℂ) = (b : ℂ)) : z.im = 0 :=
  (mul_eq_zero.mp (by simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_add] using congr_arg Complex.im h)).resolve_right ha

private theorem galerkin_genEigenvalue_mem_Icc_of_mem {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace X] {ν : Measure X} [NeZero ν]
    (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν)
    {σ α γ : ℝ} (hmem : (σ, α, γ) ∈ feasibleSetS η gradH ν)
    {m : ℕ} {v : Fin m → H} (hv : LinearIndependent ℝ v)
    {c : Fin m → ℝ} (hc : c ≠ 0) {eigVal : ℝ}
    (heig : galerkinMat (bilinB valL divL hη hgrad) v *ᵥ c =
      eigVal • (galerkinMat (bilinA valL divL σ α) v *ᵥ c)) :
    γ⁻¹ ≤ eigVal ∧ eigVal ≤ 1 := by
  obtain ⟨hσ, hα, h1γ⟩ := one_le_of_mem_feasibleSetS hη hmin hmem
  let u := ∑ i, c i • v i
  have hAp := bilinA_pos_of_ne_zero valL divL hnorm hσ hα
    (fun h0 ↦ hc (funext ((Fintype.linearIndependent_iff.mp hv) c h0)) : u ≠ 0)
  have hdot : bilinB valL divL hη hgrad u u = eigVal * bilinA valL divL σ α u u := by
    rw [← dotProduct_galerkinMat_mulVec_two, ← dotProduct_galerkinMat_mulVec_two, heig,
      dotProduct_smul, smul_eq_mul]
  have hs := variational_sandwich_of_mem_feasibleSetS valL divL hη hgrad
    (zero_lt_one.trans_le h1γ) hmem u
  rw [← bilinA_apply valL divL σ α, ← bilinB_apply valL divL hη hgrad] at hs
  exact ⟨le_of_mul_le_mul_right (hdot ▸ hs.1) hAp,
    le_of_mul_le_mul_right (hdot ▸ (by simpa only [one_mul] using hs.2)) hAp⟩

private theorem galerkin_complexGenEigenvalue_mem_Icc_of_mem {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace X] {ν : Measure X} [NeZero ν]
    (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν)
    {σ α γ : ℝ} (hmem : (σ, α, γ) ∈ feasibleSetS η gradH ν)
    {m : ℕ} {v : Fin m → H} (hv : LinearIndependent ℝ v)
    {pBar : Fin m → ℂ} {lam : ℂ}
    (heig : IsMatrixGenEigenpair (galerkinMat (bilinA valL divL σ α) v)
      (galerkinMat (bilinB valL divL hη hgrad) v) pBar lam) :
    lam.im = 0 ∧ γ⁻¹ ≤ lam.re ∧ lam.re ≤ 1 := by
  obtain ⟨hσ, hα, _⟩ := one_le_of_mem_feasibleSetS hη hmin hmem
  obtain ⟨heq, hcA⟩ := isMatrixGenEigenpair_iff.mp heig
  let A_mat := galerkinMat (bilinA valL divL σ α) v
  let G_mat := galerkinMat (bilinB valL divL hη hgrad) v
  change lam • (A_mat.map (algebraMap ℝ ℂ) *ᵥ pBar) = G_mat.map (algebraMap ℝ ℂ) *ᵥ pBar at heq
  change A_mat.map (algebraMap ℝ ℂ) *ᵥ pBar ≠ 0 at hcA
  let c_re : Fin m → ℝ := fun i ↦ (pBar i).re
  let c_im : Fin m → ℝ := fun i ↦ (pBar i).im
  have hc_ne : c_re ≠ 0 ∨ c_im ≠ 0 := by
    by_contra h0; push Not at h0
    exact hcA (by simp [show pBar = 0 from funext fun i ↦ Complex.ext (congr_fun h0.1 i)
      (congr_fun h0.2 i)])
  have hA_pos := posDef_galerkinMat_bilinA valL divL hnorm hσ hα hv
  have hq (x : Fin m → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (A_mat *ᵥ x) := by
    simpa only [star_trivial] using hA_pos.dotProduct_mulVec_pos hx
  have hden : 0 < c_re ⬝ᵥ (A_mat *ᵥ c_re) + c_im ⬝ᵥ (A_mat *ᵥ c_im) :=
    have hnn (x : Fin m → ℝ) : 0 ≤ x ⬝ᵥ (A_mat *ᵥ x) :=
      if hx : x = 0 then by simp [hx] else (hq x hx).le
    hc_ne.elim (fun h ↦ add_pos_of_pos_of_nonneg (hq c_re h) (hnn c_im))
      (fun h ↦ add_pos_of_nonneg_of_pos (hnn c_re) (hq c_im h))
  have him := im_eq_zero_of_complex_mul_real_eq_real hden.ne' (by
    have hdot := congr_arg (fun y : Fin m → ℂ ↦ star pBar ⬝ᵥ y) heq
    rwa [dotProduct_smul, smul_eq_mul,
      complex_hermitian_quad_eq A_mat
        (fun i j ↦ by dsimp [A_mat]; rw [galerkinMat_apply, galerkinMat_apply, bilinA_symm])
        pBar,
      complex_hermitian_quad_eq G_mat
        (fun i j ↦ by dsimp [G_mat]; rw [galerkinMat_apply, galerkinMat_apply, bilinB_symm])
        pBar]
      at hdot)
  have hreal_ev : lam = (lam.re : ℂ) := Complex.ext rfl him
  have hmv (M : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
      (M.map (algebraMap ℝ ℂ) *ᵥ pBar) i =
        ((M *ᵥ c_re) i : ℂ) + Complex.I * ((M *ᵥ c_im) i : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, c_re, c_im,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by apply Complex.ext <;> simp
  refine ⟨him, hc_ne.elim
    (fun h1 ↦ galerkin_genEigenvalue_mem_Icc_of_mem valL divL hnorm hη hgrad hmin hmem hv h1 (by
      ext i; have hi := congr_arg Complex.re (congr_fun heq i)
      rw [Pi.smul_apply, smul_eq_mul, hreal_ev, hmv A_mat i, hmv G_mat i] at hi
      simpa [Complex.mul_re, Complex.add_re] using hi.symm))
    (fun h2 ↦ galerkin_genEigenvalue_mem_Icc_of_mem valL divL hnorm hη hgrad hmin hmem hv h2 (by
      ext i; have hi := congr_arg Complex.im (congr_fun heq i)
      rw [Pi.smul_apply, smul_eq_mul, hreal_ev, hmv A_mat i, hmv G_mat i] at hi
      simpa [Complex.mul_im, Complex.add_im] using hi.symm))⟩

private theorem sbdf_zeroStability_of_complex_eigenbounds {m : ℕ}
    {A_mat G_mat : Matrix (Fin m) (Fin m) ℝ} (hA_pd : A_mat.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (heig : ∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A_mat G_mat pBar lam →
      lam.im = 0 ∧ γ⁻¹ ≤ lam.re ∧ lam.re ≤ 1) :
    (∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A_mat G_mat pBar lam →
      lam ∈ zeroStabilityRegion sbdf1Coeffs ∧ lam ∈ zeroStabilityRegion sbdf2Coeffs) ∧
    IsZeroStable sbdf1Coeffs A_mat G_mat ∧ IsZeroStable sbdf2Coeffs A_mat G_mat := by
  have hreg : ∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A_mat G_mat pBar lam →
      lam ∈ zeroStabilityRegion sbdf1Coeffs ∧ lam ∈ zeroStabilityRegion sbdf2Coeffs := by
    intro pBar lam hgen
    obtain ⟨him, hlo, hhi⟩ := heig pBar lam hgen
    have hIoc : lam.re ∈ Set.Ioc (0 : ℝ) 1 := ⟨(inv_pos.mpr hγ).trans_le hlo, hhi⟩
    rw [show lam = (lam.re : ℂ) from Complex.ext rfl him]
    exact ⟨Ioc_zero_one_subset_zeroStabilityRegion_sbdf1 lam.re hIoc,
      Ioc_zero_one_subset_zeroStabilityRegion_sbdf2 lam.re hIoc⟩
  have hc1 : sbdf1Coeffs.c (Fin.last 1) ≠ 0 := by
    rw [show Fin.last 1 = (1 : Fin 2) from rfl, sbdf1Coeffs_c_1]; norm_num
  have hc2 : sbdf2Coeffs.c (Fin.last 2) ≠ 0 := by
    rw [show Fin.last 2 = (2 : Fin 3) from rfl, sbdf2Coeffs_c_2]; norm_num
  exact ⟨hreg,
    fun _ _ ht ↦ zeroStability_of_rootCondition_and_mem_region sbdf1Coeffs A_mat G_mat hc1
      hA_pd.isUnit satisfiesDahlquistRootCondition_coeffPolyA_sbdf1
      (fun pBar lam hgen ↦ (hreg pBar lam hgen).1) ht,
    fun _ _ ht ↦ zeroStability_of_rootCondition_and_mem_region sbdf2Coeffs A_mat G_mat hc2
      hA_pd.isUnit satisfiesDahlquistRootCondition_coeffPolyA_sbdf2
      (fun pBar lam hgen ↦ (hreg pBar lam hgen).2) ht⟩

private theorem forall_le_of_ae_le_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ᵐ x ∂μ, f x ≤ c) (x : X) : f x ≤ c := by
  by_contra! hlt
  have hemp : {y : X | c < f y} = ∅ := (isOpen_lt continuous_const hf).eq_empty_of_measure_zero
    (by simpa [ae_iff, not_le] using h)
  exact Set.notMem_empty x (hemp ▸ hlt)

private theorem forall_ge_of_ae_ge_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ᵐ x ∂μ, c ≤ f x) (x : X) : c ≤ f x := by
  by_contra! hlt
  have hemp : {y : X | f y < c} = ∅ := (isOpen_lt hf continuous_const).eq_empty_of_measure_zero
    (by simpa [ae_iff, not_le] using h)
  exact Set.notMem_empty x (hemp ▸ hlt)

end Helpers

/-! ## Section 1: End-to-End Galerkin Preconditioning, PCG, Quasi-Optimality, and Zero-Stability -/

section EndToEndTheorems

/-- End-to-end Galerkin preconditioning, quasi-optimality, eigenvalue localization, PCG
convergence, and SBDF1/SBDF2 zero-stability for an arbitrary linearly independent basis in an
abstract graph-norm Hilbert space. -/
theorem galerkin_sgn_preconditioned_zeroStable_abstract {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace X] {ν : Measure X} [NeZero ν]
    (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν)
    {m : ℕ} {v : Fin m → H} (hv : LinearIndependent ℝ v) :
    let B_A := bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν)
    let B_G := bilinB valL divL hη hgrad
    let A_mat := galerkinMat B_A v
    let G_mat := galerkinMat B_G v
    let κ := kappaUb η gradH ν
    A_mat.PosDef ∧ G_mat.PosDef ∧
      PcgChebyshevConvergent G_mat A_mat⁻¹ κ ∧
      GenEigenvaluesInIcc A_mat G_mat κ ∧
      (gammaStarP η gradH ν ≤ κ ∧
        κ ≤ ((4 + Real.sqrt 13) / (4 - Real.sqrt 13)) * gammaStarP η gradH ν) ∧
      (∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A_mat G_mat pBar lam →
        lam ∈ zeroStabilityRegion sbdf1Coeffs ∧ lam ∈ zeroStabilityRegion sbdf2Coeffs) ∧
      IsZeroStable sbdf1Coeffs A_mat G_mat ∧ IsZeroStable sbdf2Coeffs A_mat G_mat := by
  intro B_A B_G A_mat G_mat κ
  have hA_pd : A_mat.PosDef := posDef_galerkinMat_bilinA valL divL hnorm
    (sigmaStar_pos hη hgrad hmin) (alphaStar_pos (gradH := gradH) hη hmin) hv
  have hG_pd : G_mat.PosDef := posDef_galerkinMat_bilinB valL divL hnorm hη hgrad hmin hv
  obtain ⟨hreg, hsbdf1, hsbdf2⟩ := sbdf_zeroStability_of_complex_eigenbounds hA_pd
    (kappaUb_pos hη hgrad hmin) fun pBar lam hgen ↦ by
    obtain ⟨heq, hcA⟩ := isMatrixGenEigenpair_iff.mp hgen
    exact galerkin_complexGenEigenvalue_mem_Icc valL divL hnorm hη hgrad hmin hv hcA heq
  exact ⟨hA_pd, hG_pd,
    energyNorm_pcgIterate_galerkin_le_kappaUb valL divL hnorm hη hgrad hmin hv,
    ⟨fun _ _ hc heig ↦ galerkin_genEigenvalue_mem_Icc valL divL hnorm hη hgrad hmin hv hc heig,
     fun _ _ hgen ↦ by
       obtain ⟨heq, hcA⟩ := isMatrixGenEigenpair_iff.mp hgen
       exact galerkin_complexGenEigenvalue_mem_Icc valL divL hnorm hη hgrad hmin hv hcA heq⟩,
    quasiOptimality_kappaUb hη hgrad hmin, hreg, hsbdf1, hsbdf2⟩

/-- Full end-to-end Galerkin preconditioning, continuum Rayleigh and $L^2$ condition-number
bounds, quasi-optimality, PCG convergence, and SBDF1/SBDF2 zero-stability for any nonempty
linearly independent Galerkin basis (`[NeZero m]`). -/
theorem galerkin_sgn_preconditioned_zeroStable_full {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace X] {ν : Measure X} [NeZero ν]
    (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν)
    {m : ℕ} [NeZero m] {v : Fin m → H} (hv : LinearIndependent ℝ v) :
    let B_A := bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν)
    let B_G := bilinB valL divL hη hgrad
    let A_mat := galerkinMat B_A v
    let G_mat := galerkinMat B_G v
    let κ := kappaUb η gradH ν
    A_mat.PosDef ∧ G_mat.PosDef ∧
      (κ⁻¹ ≤ rayleighMin B_A B_G ∧ rayleighMin B_A B_G ≤ rayleighMax B_A B_G ∧
        rayleighMax B_A B_G ≤ 1 ∧ 1 ≤ opCondNum B_A B_G ∧ opCondNum B_A B_G ≤ κ) ∧
      (∀ (u : H) (eigVal : ℝ), IsWeakGenEigenpair B_A B_G u eigVal →
        κ⁻¹ ≤ eigVal ∧ eigVal ≤ 1) ∧
      ((G_mat.pcgPrecondMatrix A_mat⁻¹).l2CondNumber ≤ opCondNum B_A B_G ∧
        (G_mat.pcgPrecondMatrix A_mat⁻¹).l2CondNumber ≤ κ) ∧
      PcgChebyshevConvergent G_mat A_mat⁻¹ κ ∧
      (gammaStarP η gradH ν ≤ κ ∧
        κ ≤ ((4 + Real.sqrt 13) / (4 - Real.sqrt 13)) * gammaStarP η gradH ν) ∧
      GenEigenvaluesInIcc A_mat G_mat κ ∧
      (∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A_mat G_mat pBar lam →
        lam ∈ zeroStabilityRegion sbdf1Coeffs ∧ lam ∈ zeroStabilityRegion sbdf2Coeffs) ∧
      IsZeroStable sbdf1Coeffs A_mat G_mat ∧ IsZeroStable sbdf2Coeffs A_mat G_mat := by
  intro B_A B_G A_mat G_mat κ; have _inst : Nontrivial H := ⟨⟨v 0, 0, hv.ne_zero 0⟩⟩
  obtain ⟨hA_pd, hG_pd, hpcg, heig, hquasi, hreg, hsbdf1, hsbdf2⟩ :=
    galerkin_sgn_preconditioned_zeroStable_abstract valL divL hnorm hη hgrad hmin hv
  exact ⟨hA_pd, hG_pd, condNum_bound_abstract valL divL hnorm hη hgrad hmin,
    fun _ _ hew ↦ genEigenvalue_mem_Icc_abstract valL divL hnorm hη hgrad hmin hew,
    l2CondNumber_pcgPrecondMatrix_galerkin_le valL divL hnorm hη hgrad hmin hv,
    hpcg, hquasi, heig, hreg, hsbdf1, hsbdf2⟩

/-- End-to-end Galerkin preconditioning, condition-number bounds, quasi-optimality, PCG
convergence, and SBDF1/SBDF2 zero-stability on the 2D periodic Sobolev space
`PeriodicHDiv.Space 2 L`. -/
theorem galerkin_sgn_preconditioned_zeroStable_periodicHDiv (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)]
    {η : PeriodicHDiv.RectTorus 2 L → ℝ}
    {gradH : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ volume) (hgrad : MemLp gradH ∞ volume) (hmin : 0 < etaMin η volume)
    {m : ℕ} [NeZero m] {v : Fin m → PeriodicHDiv.Space 2 L} (hv : LinearIndependent ℝ v) :
    let B_A := bilinAPeriodic L (sigmaStar η gradH volume) (alphaStar η gradH volume)
    let B_G := bilinBPeriodic L hη hgrad
    let A_mat := galerkinMat B_A v
    let G_mat := galerkinMat B_G v
    let κ := kappaUb η gradH volume
    A_mat.PosDef ∧ G_mat.PosDef ∧
      (κ⁻¹ ≤ rayleighMin B_A B_G ∧ rayleighMin B_A B_G ≤ rayleighMax B_A B_G ∧
        rayleighMax B_A B_G ≤ 1 ∧ 1 ≤ opCondNum B_A B_G ∧ opCondNum B_A B_G ≤ κ) ∧
      (∀ (u : PeriodicHDiv.Space 2 L) (eigVal : ℝ), IsWeakGenEigenpair B_A B_G u eigVal →
        κ⁻¹ ≤ eigVal ∧ eigVal ≤ 1) ∧
      ((G_mat.pcgPrecondMatrix A_mat⁻¹).l2CondNumber ≤ opCondNum B_A B_G ∧
        (G_mat.pcgPrecondMatrix A_mat⁻¹).l2CondNumber ≤ κ) ∧
      PcgChebyshevConvergent G_mat A_mat⁻¹ κ ∧
      (gammaStarP η gradH volume ≤ κ ∧
        κ ≤ ((4 + Real.sqrt 13) / (4 - Real.sqrt 13)) * gammaStarP η gradH volume) ∧
      GenEigenvaluesInIcc A_mat G_mat κ ∧
      (∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A_mat G_mat pBar lam →
        lam ∈ zeroStabilityRegion sbdf1Coeffs ∧ lam ∈ zeroStabilityRegion sbdf2Coeffs) ∧
      IsZeroStable sbdf1Coeffs A_mat G_mat ∧ IsZeroStable sbdf2Coeffs A_mat G_mat := by
  intro B_A B_G A_mat G_mat κ; have _i1 := neZero_volume_rectTorus_two L
  have h := galerkin_sgn_preconditioned_zeroStable_full
    (PeriodicHDiv.valueL (d := 2) (L := L)) (PeriodicHDiv.divL (d := 2) (L := L))
    (fun u ↦ by
      simpa [PeriodicHDiv.valueL_apply, PeriodicHDiv.divL_apply] using PeriodicHDiv.norm_sq_eq u)
    hη hgrad hmin hv
  dsimp only [A_mat, G_mat, B_A, B_G]
  simp only [bilinAPeriodic_eq, bilinBPeriodic_eq]
  exact h

/-- End-to-end Galerkin preconditioning, condition-number bounds, quasi-optimality, PCG
convergence, and SBDF1/SBDF2 zero-stability on the 2D zero-normal-trace Sobolev space
`SobolevH0Div.Space volume Ω` for any nonempty open domain `Ω ⊆ ℝ²`. -/
theorem galerkin_sgn_preconditioned_zeroStable_zeroNormalDiv
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ (volume.restrict Ω)) (hgrad : MemLp gradH ∞ (volume.restrict Ω))
    (hmin : 0 < etaMin η (volume.restrict Ω))
    {m : ℕ} [NeZero m] {v : Fin m → SobolevH0Div.Space volume Ω}
    (hv : LinearIndependent ℝ v) :
    let B_A := bilinAZeroNormalDiv Ω (sigmaStar η gradH (volume.restrict Ω))
      (alphaStar η gradH (volume.restrict Ω))
    let B_G := bilinBZeroNormalDiv Ω hη hgrad
    let A_mat := galerkinMat B_A v
    let G_mat := galerkinMat B_G v
    let κ := kappaUb η gradH (volume.restrict Ω)
    A_mat.PosDef ∧ G_mat.PosDef ∧
      (κ⁻¹ ≤ rayleighMin B_A B_G ∧ rayleighMin B_A B_G ≤ rayleighMax B_A B_G ∧
        rayleighMax B_A B_G ≤ 1 ∧ 1 ≤ opCondNum B_A B_G ∧ opCondNum B_A B_G ≤ κ) ∧
      (∀ (u : SobolevH0Div.Space volume Ω) (eigVal : ℝ), IsWeakGenEigenpair B_A B_G u eigVal →
        κ⁻¹ ≤ eigVal ∧ eigVal ≤ 1) ∧
      ((G_mat.pcgPrecondMatrix A_mat⁻¹).l2CondNumber ≤ opCondNum B_A B_G ∧
        (G_mat.pcgPrecondMatrix A_mat⁻¹).l2CondNumber ≤ κ) ∧
      PcgChebyshevConvergent G_mat A_mat⁻¹ κ ∧
      (gammaStarP η gradH (volume.restrict Ω) ≤ κ ∧
        κ ≤ ((4 + Real.sqrt 13) / (4 - Real.sqrt 13)) *
          gammaStarP η gradH (volume.restrict Ω)) ∧
      GenEigenvaluesInIcc A_mat G_mat κ ∧
      (∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A_mat G_mat pBar lam →
        lam ∈ zeroStabilityRegion sbdf1Coeffs ∧ lam ∈ zeroStabilityRegion sbdf2Coeffs) ∧
      IsZeroStable sbdf1Coeffs A_mat G_mat ∧ IsZeroStable sbdf2Coeffs A_mat G_mat := by
  intro B_A B_G A_mat G_mat κ
  have _i1 : NeZero (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨mt Measure.restrict_eq_zero.mp (Ω.isOpen.measure_ne_zero volume hΩ)⟩
  have h := galerkin_sgn_preconditioned_zeroStable_full
    (SobolevH0Div.valueL (μ := volume) (Ω := Ω)) (SobolevH0Div.divL (μ := volume) (Ω := Ω))
    (fun u ↦ by
      simpa [SobolevH0Div.valueL_apply, SobolevH0Div.divL_apply] using SobolevH0Div.norm_sq_eq u)
    hη hgrad hmin hv
  dsimp only [A_mat, G_mat, B_A, B_G]
  simp only [bilinAZeroNormalDiv_eq, bilinBZeroNormalDiv_eq]
  exact h

/-- End-to-end Galerkin preconditioning, eigenvalue localization in `[(kappaUbStarStar)⁻¹, 1]`,
PCG convergence, and SBDF1/SBDF2 zero-stability for the decoupled replacement coefficients
`(sigmaStarStar, alphaStarStar, kappaUbStarStar)`. -/
theorem galerkin_sgn_replacement_zeroStable_abstract {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace X] {ν : Measure X} [NeZero ν]
    (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν)
    {m : ℕ} {v : Fin m → H} (hv : LinearIndependent ℝ v) :
    let B_A := bilinA valL divL (sigmaStarStar η gradH ν) (alphaStarStar η ν)
    let B_G := bilinB valL divL hη hgrad
    let A_mat := galerkinMat B_A v
    let G_mat := galerkinMat B_G v
    let κ' := kappaUbStarStar η gradH ν
    A_mat.PosDef ∧ G_mat.PosDef ∧ kappaUb η gradH ν ≤ κ' ∧
      PcgChebyshevConvergent G_mat A_mat⁻¹ κ' ∧
      GenEigenvaluesInIcc A_mat G_mat κ' ∧
      (∀ (pBar : Fin m → ℂ) (lam : ℂ), IsMatrixGenEigenpair A_mat G_mat pBar lam →
        lam ∈ zeroStabilityRegion sbdf1Coeffs ∧ lam ∈ zeroStabilityRegion sbdf2Coeffs) ∧
      IsZeroStable sbdf1Coeffs A_mat G_mat ∧ IsZeroStable sbdf2Coeffs A_mat G_mat := by
  intro B_A B_G A_mat G_mat κ'
  have hmem := mem_feasibleSetS_sigmaStarStar hη hgrad hmin
  have hκ'_pos := kappaUbStarStar_pos hη hgrad hmin
  have hA_pd : A_mat.PosDef := posDef_galerkinMat_bilinA valL divL hnorm
    (sigmaStarStar_pos hη hgrad hmin) (alphaStarStar_pos hη hmin) hv
  have hG_pd : G_mat.PosDef := posDef_galerkinMat_bilinB valL divL hnorm hη hgrad hmin hv
  obtain ⟨hreg, hsbdf1, hsbdf2⟩ := sbdf_zeroStability_of_complex_eigenbounds hA_pd hκ'_pos
    fun _ _ hgen ↦
    galerkin_complexGenEigenvalue_mem_Icc_of_mem valL divL hnorm hη hgrad hmin hmem hv hgen
  refine ⟨hA_pd, hG_pd, kappaUb_le_kappaUbStarStar hη hgrad hmin, ?_, ?_, hreg, hsbdf1, hsbdf2⟩
  · intro b u₀ j
    simpa only [one_div, inv_inv] using Matrix.energyNorm_pcgIterate_sub_le_chebyshev
      hG_pd hA_pd.inv (inv_pos.mpr hκ'_pos)
      (inv_le_one_of_one_le₀ (one_le_kappaUbStarStar hη hgrad hmin))
      (galerkin_sandwich_re hA_pd fun w ↦ by
        have hs := variational_sandwich_of_mem_feasibleSetS valL divL hη hgrad hκ'_pos hmem w
        rw [← bilinA_apply valL divL (sigmaStarStar η gradH ν) (alphaStarStar η ν),
          ← bilinB_apply valL divL hη hgrad] at hs
        simpa only [one_mul] using hs) b u₀ j
  · exact ⟨fun _ _ hc heig ↦
      galerkin_genEigenvalue_mem_Icc_of_mem valL divL hnorm hη hgrad hmin hmem hv hc heig,
      fun _ _ hgen ↦
        galerkin_complexGenEigenvalue_mem_Icc_of_mem valL divL hnorm hη hgrad hmin hmem hv hgen⟩

end EndToEndTheorems

/-! ## Section 2: Concrete Non-Degenerate 2D Variable-Bathymetry Witness -/

section IntendedDomainWitness

/-- Non-flat smooth periodic bathymetry `cos(2π x₀)` on the 2D unit periodic torus. -/
noncomputable def sampleBathymetry
    (z : PeriodicHDiv.RectTorus 2 (fun _ : Fin 2 ↦ (1 : ℝ))) : ℝ :=
  (AddCircle.toCircle (z 0) : ℂ).re

/-- Unapplied formula for `sampleBathymetry`. -/
theorem sampleBathymetry_def :
    sampleBathymetry = fun z : PeriodicHDiv.RectTorus 2 (fun _ : Fin 2 ↦ (1 : ℝ)) ↦
      (AddCircle.toCircle (z 0) : ℂ).re := by rfl

/-- Pointwise evaluation of `sampleBathymetry` along the covering projection `toRectTorus`. -/
@[simp] theorem sampleBathymetry_toRectTorus (x : EuclideanSpace ℝ (Fin 2)) :
    sampleBathymetry (PeriodicHDiv.toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) x) =
      Real.cos (2 * Real.pi * x.ofLp 0) := by
  rw [sampleBathymetry_def]; dsimp only
  rw [PeriodicHDiv.toRectTorus_apply, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `sampleBathymetry` is smooth periodic on the 2D unit torus. -/
theorem isSmoothPeriodic_sampleBathymetry :
    PeriodicHDiv.IsSmoothPeriodic (fun _ : Fin 2 ↦ (1 : ℝ)) sampleBathymetry := by
  rw [PeriodicHDiv.isSmoothPeriodic_iff,
    show sampleBathymetry ∘ PeriodicHDiv.toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.cos (2 * Real.pi * (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ) x) from
      funext fun x ↦ by simp [sampleBathymetry_toRectTorus, PiLp.proj_apply]]
  exact Real.contDiff_cos.comp
    (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).contDiff)

/-- The periodic gradient of `sampleBathymetry` belongs to `L^∞`. -/
theorem memLp_periodicGrad_sampleBathymetry :
    MemLp (PeriodicHDiv.periodicGrad (fun _ : Fin 2 ↦ (1 : ℝ)) sampleBathymetry) ∞ volume :=
  isSmoothPeriodic_sampleBathymetry.periodicGrad.memLp ∞

/-- Exact formula for the periodic gradient of `sampleBathymetry` on `toRectTorus`. -/
theorem periodicGrad_sampleBathymetry_toRectTorus (x : EuclideanSpace ℝ (Fin 2)) :
    PeriodicHDiv.periodicGrad (fun _ : Fin 2 ↦ (1 : ℝ)) sampleBathymetry
        (PeriodicHDiv.toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) x) =
      (-2 * Real.pi * Real.sin (2 * Real.pi * x.ofLp 0)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rw [PeriodicHDiv.periodicGrad_toRectTorus,
    show sampleBathymetry ∘ PeriodicHDiv.toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * Real.pi * y.ofLp 0) from
      funext sampleBathymetry_toRectTorus]
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (2 * Real.pi) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hℓ (y : EuclideanSpace ℝ (Fin 2)) : ℓ y = 2 * Real.pi * y.ofLp 0 := by
    simp [ℓ, smul_apply, PiLp.proj_apply]
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (ℓ y))
      ((-Real.sin (ℓ x)) • ℓ) x :=
    (Real.hasDerivAt_cos (ℓ x)).comp_hasFDerivAt x ℓ.hasFDerivAt
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, show (fun y ↦ Real.cos (2 * Real.pi * y.ofLp 0)) =
      fun y ↦ Real.cos (ℓ y) from funext fun y ↦ by rw [hℓ], hfd.fderiv, smul_apply, smul_eq_mul,
    inner_smul_left, conj_trivial, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [ℓ, smul_apply, PiLp.proj_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two,
    star_trivial, PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, add_zero,
    mul_one]
  ring

/-- Exact maximum slope `gradHMax = 2 * π` of `sampleBathymetry`. -/
theorem gradHMax_sampleBathymetry_eq :
    gradHMax (PeriodicHDiv.periodicGrad (fun _ : Fin 2 ↦ (1 : ℝ)) sampleBathymetry) volume =
      2 * Real.pi := by
  let gradH := PeriodicHDiv.periodicGrad (fun _ : Fin 2 ↦ (1 : ℝ)) sampleBathymetry
  have hcont : Continuous (fun z ↦ ‖gradH z‖) :=
    isSmoothPeriodic_sampleBathymetry.periodicGrad.continuous.norm
  have hnorm_single : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  have hle : gradHMax gradH volume ≤ 2 * Real.pi := by
    rw [gradHMax_def]
    refine essSup_le_of_ae_le (2 * Real.pi) (Filter.Eventually.of_forall fun z ↦ ?_)
      ⟨0, fun b hb ↦ by
        rw [Filter.eventually_map] at hb
        have _i : NeZero
            (volume : Measure (PeriodicHDiv.RectTorus 2 (fun _ : Fin 2 ↦ (1 : ℝ)))) :=
          neZero_volume_rectTorus_two _
        obtain ⟨y, hy⟩ := hb.exists
        exact (norm_nonneg (gradH y)).trans hy⟩
    obtain ⟨x, rfl⟩ := PeriodicHDiv.surjective_toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) z
    dsimp only [gradH]
    rw [periodicGrad_sampleBathymetry_toRectTorus, norm_smul, hnorm_single, mul_one,
      Real.norm_eq_abs, show -2 * Real.pi * Real.sin (2 * Real.pi * x.ofLp 0) =
        -(2 * Real.pi * Real.sin (2 * Real.pi * x.ofLp 0)) by ring, abs_neg, abs_mul,
      abs_of_pos Real.two_pi_pos]
    exact mul_le_of_le_one_right Real.two_pi_pos.le (Real.abs_sin_le_one _)
  have hge : 2 * Real.pi ≤ gradHMax gradH volume := by
    let z₀ := PeriodicHDiv.toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) (WithLp.toLp 2 ![1 / 4, 0])
    have hz₀ : ‖gradH z₀‖ = 2 * Real.pi := by
      dsimp only [gradH, z₀]
      rw [periodicGrad_sampleBathymetry_toRectTorus, show (WithLp.toLp 2 ![1 / 4, 0] :
          EuclideanSpace ℝ (Fin 2)).ofLp 0 = 1 / 4 by rfl,
        show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
        norm_smul, hnorm_single, mul_one, Real.norm_eq_abs, abs_mul, abs_neg, abs_two,
        abs_of_pos Real.pi_pos]
    exact hz₀ ▸ forall_le_of_ae_le_continuous hcont
      (ae_norm_le_gradHMax memLp_periodicGrad_sampleBathymetry) z₀
  exact le_antisymm hle hge

/-- Strict positivity of `gradHMax` for `sampleBathymetry`. -/
theorem gradHMax_sampleBathymetry_pos :
    0 < gradHMax (PeriodicHDiv.periodicGrad (fun _ : Fin 2 ↦ (1 : ℝ)) sampleBathymetry) volume := by
  rw [gradHMax_sampleBathymetry_eq]; exact Real.two_pi_pos

/-- Non-constant smooth periodic wave depth `2 + cos(2π x₁)` taking values in `[1, 3]`. -/
noncomputable def sampleDepth
    (z : PeriodicHDiv.RectTorus 2 (fun _ : Fin 2 ↦ (1 : ℝ))) : ℝ :=
  2 + (AddCircle.toCircle (z 1) : ℂ).re

/-- Unapplied formula for `sampleDepth`. -/
theorem sampleDepth_def :
    sampleDepth = fun z : PeriodicHDiv.RectTorus 2 (fun _ : Fin 2 ↦ (1 : ℝ)) ↦
      2 + (AddCircle.toCircle (z 1) : ℂ).re := by rfl

/-- Pointwise evaluation of `sampleDepth` along the covering projection `toRectTorus`. -/
@[simp] theorem sampleDepth_toRectTorus (x : EuclideanSpace ℝ (Fin 2)) :
    sampleDepth (PeriodicHDiv.toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) x) =
      2 + Real.cos (2 * Real.pi * x.ofLp 1) := by
  rw [sampleDepth_def]; dsimp only
  rw [PeriodicHDiv.toRectTorus_apply, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `sampleDepth` is smooth periodic on the 2D unit torus. -/
theorem isSmoothPeriodic_sampleDepth :
    PeriodicHDiv.IsSmoothPeriodic (fun _ : Fin 2 ↦ (1 : ℝ)) sampleDepth := by
  rw [PeriodicHDiv.isSmoothPeriodic_iff,
    show sampleDepth ∘ PeriodicHDiv.toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        2 + Real.cos (2 * Real.pi * (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ) x) from
      funext fun x ↦ by simp [sampleDepth_toRectTorus, PiLp.proj_apply]]
  exact contDiff_const.add
    (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).contDiff))

/-- `sampleDepth` belongs to `L^∞`. -/
theorem memLp_sampleDepth : MemLp sampleDepth ∞ volume :=
  isSmoothPeriodic_sampleDepth.memLp ∞

/-- Exact essential minimum `etaMin sampleDepth volume = 1`. -/
theorem etaMin_sampleDepth_eq_one : etaMin sampleDepth volume = 1 := by
  have _i1 := neZero_volume_rectTorus_two (fun _ : Fin 2 ↦ (1 : ℝ))
  have h1 : 1 ≤ etaMin sampleDepth volume := by
    refine le_etaMin_of_ae_le memLp_sampleDepth (Filter.Eventually.of_forall fun z ↦ ?_)
    obtain ⟨x, rfl⟩ := PeriodicHDiv.surjective_toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) z
    rw [sampleDepth_toRectTorus]; linarith [Real.neg_one_le_cos (2 * Real.pi * x.ofLp 1)]
  have h2 : etaMin sampleDepth volume ≤ 1 := by
    let z_min := PeriodicHDiv.toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) (WithLp.toLp 2 ![0, 1 / 2])
    have hz_min : sampleDepth z_min = 1 := by
      dsimp only [z_min]
      rw [sampleDepth_toRectTorus, show (WithLp.toLp 2 ![0, 1 / 2] :
          EuclideanSpace ℝ (Fin 2)).ofLp 1 = 1 / 2 by rfl,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
      norm_num
    exact le_trans (forall_ge_of_ae_ge_continuous isSmoothPeriodic_sampleDepth.continuous
      (etaMin_le_ae memLp_sampleDepth) z_min) hz_min.le
  exact le_antisymm h2 h1

/-- Exact essential maximum `etaMax sampleDepth volume = 3`. -/
theorem etaMax_sampleDepth_eq_three : etaMax sampleDepth volume = 3 := by
  have _i1 := neZero_volume_rectTorus_two (fun _ : Fin 2 ↦ (1 : ℝ))
  have h1 : etaMax sampleDepth volume ≤ 3 := by
    refine etaMax_le_of_ae_le memLp_sampleDepth (Filter.Eventually.of_forall fun z ↦ ?_)
    obtain ⟨x, rfl⟩ := PeriodicHDiv.surjective_toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) z
    rw [sampleDepth_toRectTorus]; linarith [Real.cos_le_one (2 * Real.pi * x.ofLp 1)]
  have h2 : 3 ≤ etaMax sampleDepth volume := by
    let z_max := PeriodicHDiv.toRectTorus (fun _ : Fin 2 ↦ (1 : ℝ)) 0
    have hz_max : sampleDepth z_max = 3 := by
      dsimp only [z_max]; rw [sampleDepth_toRectTorus]; simp; norm_num
    exact hz_max ▸ forall_le_of_ae_le_continuous isSmoothPeriodic_sampleDepth.continuous
      (ae_le_etaMax memLp_sampleDepth) z_max
  exact le_antisymm h1 h2

/-- Strict positivity of `etaMin` for `sampleDepth`. -/
theorem etaMin_sampleDepth_pos : 0 < etaMin sampleDepth volume := by
  rw [etaMin_sampleDepth_eq_one]; norm_num

/-- Non-constant depth contrast `etaMin < etaMax` for `sampleDepth`. -/
theorem etaMin_sampleDepth_lt_etaMax_sampleDepth :
    etaMin sampleDepth volume < etaMax sampleDepth volume := by
  rw [etaMin_sampleDepth_eq_one, etaMax_sampleDepth_eq_three]; norm_num

/-- Nonempty 1-mode Galerkin basis on `PeriodicHDiv.Space 2 (fun _ ↦ (1 : ℝ))` spanned by the
fundamental non-solenoidal sinusoidal mode. -/
noncomputable def sampleGalerkinBasis :
    Fin 1 → PeriodicHDiv.Space 2 (fun _ : Fin 2 ↦ (1 : ℝ)) :=
  fun _ ↦ PeriodicHDiv.fundamentalModeHDiv (fun _ : Fin 2 ↦ (1 : ℝ))

/-- Definitional formula for `sampleGalerkinBasis`. -/
theorem sampleGalerkinBasis_def :
    sampleGalerkinBasis = fun _ : Fin 1 ↦
      PeriodicHDiv.fundamentalModeHDiv (fun _ : Fin 2 ↦ (1 : ℝ)) := by rfl

/-- Linear independence of `sampleGalerkinBasis`. -/
theorem linearIndependent_sampleGalerkinBasis : LinearIndependent ℝ sampleGalerkinBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_one, sampleGalerkinBasis_def] at hc
  have h0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right
    (PeriodicHDiv.fundamentalModeHDiv_ne_zero (fun _ : Fin 2 ↦ (1 : ℝ)))
  fin_cases i; exact h0

/-- Joint non-vacuity witness on a concrete 2D variable-bathymetry, non-constant-depth periodic SGN
domain: simultaneously verifies non-degeneracy of `(sampleDepth, sampleBathymetry)` together with
SPD Galerkin matrices, Rayleigh and $L^2$ condition-number bounds, quasi-optimality, PCG Chebyshev
convergence, generalized eigenvalue localization, and uniform SBDF1/SBDF2 zero-stability. -/
theorem intendedDomain_variableBathymetry_joint_witness :
    let L₁ : Fin 2 → ℝ := fun _ ↦ 1
    let gradH := PeriodicHDiv.periodicGrad L₁ sampleBathymetry
    let B_A := bilinAPeriodic L₁ (sigmaStar sampleDepth gradH volume)
      (alphaStar sampleDepth gradH volume)
    let B_G := bilinBPeriodic L₁ memLp_sampleDepth memLp_periodicGrad_sampleBathymetry
    let A_mat := galerkinMat B_A sampleGalerkinBasis
    let G_mat := galerkinMat B_G sampleGalerkinBasis
    let κ := kappaUb sampleDepth gradH volume
    let q := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    0 < etaMin sampleDepth volume ∧
      etaMin sampleDepth volume < etaMax sampleDepth volume ∧
      0 < gradHMax gradH volume ∧
      A_mat.PosDef ∧ G_mat.PosDef ∧
      opCondNum B_A B_G ≤ κ ∧
      (G_mat.pcgPrecondMatrix A_mat⁻¹).l2CondNumber ≤ κ ∧
      (gammaStarP sampleDepth gradH volume ≤ κ ∧
        κ ≤ ((4 + Real.sqrt 13) / (4 - Real.sqrt 13)) *
          gammaStarP sampleDepth gradH volume) ∧
      (∀ (b : EuclideanSpace ℝ (Fin 1)) (j : ℕ),
        G_mat.energyNorm (G_mat.pcgIterate A_mat⁻¹ b 0 j - G_mat⁻¹.toEuclideanLin b) ≤
          2 * q ^ j * G_mat.energyNorm (0 - G_mat⁻¹.toEuclideanLin b)) ∧
      (∀ (c : Fin 1 → ℝ) (eigVal : ℝ), c ≠ 0 → G_mat *ᵥ c = eigVal • (A_mat *ᵥ c) →
        κ⁻¹ ≤ eigVal ∧ eigVal ≤ 1 ∧ (eigVal : ℂ) ∈ zeroStabilityRegion sbdf2Coeffs) ∧
      (∀ (pBar : Fin 1 → ℂ) (lam : ℂ), IsMatrixGenEigenpair A_mat G_mat pBar lam →
        lam.im = 0 ∧ κ⁻¹ ≤ lam.re ∧ lam.re ≤ 1 ∧
          lam ∈ zeroStabilityRegion sbdf1Coeffs ∧ lam ∈ zeroStabilityRegion sbdf2Coeffs) ∧
      (∀ (w p : ℕ → EuclideanSpace ℝ (Fin 1)),
        IsZeroStabilityTrajectory sbdf2Coeffs A_mat G_mat w p →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖w n‖ ≤ C ∧ ‖p n‖ ≤ C) := by
  intro L₁ gradH B_A B_G A_mat G_mat κ q
  obtain ⟨hA_pd, hG_pd, hcond, _, hl2, hpcg, hquasi, heig, hceig, _, hsbdf2⟩ :=
    galerkin_sgn_preconditioned_zeroStable_periodicHDiv L₁ memLp_sampleDepth
      memLp_periodicGrad_sampleBathymetry etaMin_sampleDepth_pos
      linearIndependent_sampleGalerkinBasis
  have hκ_pos := @kappaUb_pos (PeriodicHDiv.RectTorus 2 L₁) _ sampleDepth gradH volume
    (neZero_volume_rectTorus_two L₁) memLp_sampleDepth memLp_periodicGrad_sampleBathymetry
    etaMin_sampleDepth_pos
  refine ⟨etaMin_sampleDepth_pos, etaMin_sampleDepth_lt_etaMax_sampleDepth,
    gradHMax_sampleBathymetry_pos, hA_pd, hG_pd, hcond.2.2.2.2, hl2.2, hquasi,
    fun b j ↦ pcgChebyshevConvergent_iff.mp hpcg b 0 j,
    fun c eigVal hc heig_eq ↦ ?_,
    fun pBar lam hgen ↦ ?_,
    fun w p ht ↦ isZeroStable_iff.mp hsbdf2 w p ht⟩
  · obtain ⟨hlo, hhi⟩ := (genEigenvaluesInIcc_iff.mp heig).1 c eigVal hc heig_eq
    exact ⟨hlo, hhi, Ioc_zero_one_subset_zeroStabilityRegion_sbdf2 eigVal
      ⟨(inv_pos.mpr hκ_pos).trans_le hlo, hhi⟩⟩
  · obtain ⟨him, hlo, hhi⟩ := (genEigenvaluesInIcc_iff.mp heig).2 pBar lam hgen
    exact ⟨him, hlo, hhi, hceig pBar lam hgen⟩

end IntendedDomainWitness

/-! ## Section 3: SGN Strong-Operator, RK4, Explicit Multistep, and ImEx Bridges -/

section StrongAndTimeSteppingBridges

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev projE2 (i : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Equivalence between `PreconditionerBounds.planarDiv` (`tr(Dv)`) and `SGNModel.spatialDiv` at
any point where `v` is differentiable. -/
theorem planarDiv_eq_spatialDiv {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : DifferentiableAt ℝ v x) :
    planarDiv v x = spatialDiv v x := by
  rw [planarDiv_def, spatialDiv_apply]
  let b := PiLp.basisFun 2 ℝ (Fin 2)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply]
  have hcomp := ((projE2 i).hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  change ((fderiv ℝ v x) (PiLp.single 2 i (1 : ℝ))).ofLp i = _
  rw [show ((fderiv ℝ v x) (PiLp.single 2 i (1 : ℝ))).ofLp i =
      ((projE2 i).comp (fderiv ℝ v x)) (PiLp.single 2 i (1 : ℝ)) from rfl, ← hcomp]
  rfl

/-- Pointwise equality between `PreconditionerBounds.sgnPlanarStrongOp` and
`SGNModel.sgnStrongOp` for differentiable planar velocity fields. -/
theorem sgnPlanarStrongOp_eq_sgnStrongOp (η h : EuclideanSpace ℝ (Fin 2) → ℝ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : Differentiable ℝ v)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sgnPlanarStrongOp η h v x = sgnStrongOp η h v x := by
  have hdiv : planarDiv v = spatialDiv v := funext fun y ↦ planarDiv_eq_spatialDiv (hv y)
  simp only [sgnPlanarStrongOp_def, sgnStrongOp_def, hdiv, spatialGrad_def]

/-- Strong-to-weak Green identity connecting `SGNModel.sgnStrongOp` directly to
`bilinBZeroNormalDiv` on `SobolevH0Div.Space volume Ω` for test vector fields. -/
theorem integral_inner_sgnStrongOp_testFunction_eq_bilinBVal
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {η h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (Φ Ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) :
    ∫ x in Ω, ⟪(Φ : EuclideanSpace ℝ (Fin 2) → _) x, sgnStrongOp η h Ψ x⟫_ℝ =
      bilinBVal (SobolevH0Div.valueL (μ := volume) (Ω := Ω))
        (SobolevH0Div.divL (μ := volume) (Ω := Ω)) η (gradient h)
        (SobolevH0Div.ofTestFunction Φ) (SobolevH0Div.ofTestFunction Ψ) := by
  rw [← integral_inner_sgnPlanarStrongOp_testFunction_eq_bilinBVal hη hh Φ Ψ]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  rw [sgnPlanarStrongOp_eq_sgnStrongOp η h (Ψ.contDiff.differentiable (by simp)) x]

/-- Pullback identity showing that `sgnPeriodicStrongOp` on `RectTorus 2 L` lifts to
`SGNModel.sgnStrongOp` along `PeriodicHDiv.toRectTorus L`. -/
theorem sgnPeriodicStrongOp_toRectTorus (L : Fin 2 → ℝ) (η h : PeriodicHDiv.RectTorus 2 L → ℝ)
    (v : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    sgnPeriodicStrongOp L η h v (PeriodicHDiv.toRectTorus L x) =
      sgnStrongOp (η ∘ PeriodicHDiv.toRectTorus L) (h ∘ PeriodicHDiv.toRectTorus L)
        (v ∘ PeriodicHDiv.toRectTorus L) x := by
  have hdiv : ∀ y : EuclideanSpace ℝ (Fin 2),
      PeriodicHDiv.periodicDiv L v (PeriodicHDiv.toRectTorus L y) =
        spatialDiv (v ∘ PeriodicHDiv.toRectTorus L) y := fun y ↦ by
    rw [PeriodicHDiv.periodicDiv_toRectTorus, spatialDiv_apply]; rfl
  have hgh : ∀ y : EuclideanSpace ℝ (Fin 2),
      PeriodicHDiv.periodicGrad L h (PeriodicHDiv.toRectTorus L y) =
        spatialGrad (h ∘ PeriodicHDiv.toRectTorus L) y := fun y ↦ by
    rw [PeriodicHDiv.periodicGrad_toRectTorus, spatialGrad_apply]
  have hp1 : (fun w ↦ (1 / 3) * η w ^ 3 * PeriodicHDiv.periodicDiv L v w) ∘
      PeriodicHDiv.toRectTorus L = fun y ↦
        (1 / 3) * (η ∘ PeriodicHDiv.toRectTorus L) y ^ 3 *
          spatialDiv (v ∘ PeriodicHDiv.toRectTorus L) y := funext fun y ↦ by
    dsimp only [Function.comp_apply]; rw [hdiv y]
  have hp2 : (fun w ↦ (1 / 2) * η w ^ 2 * ⟪PeriodicHDiv.periodicGrad L h w, v w⟫_ℝ) ∘
      PeriodicHDiv.toRectTorus L = fun y ↦
        (1 / 2) * (η ∘ PeriodicHDiv.toRectTorus L) y ^ 2 *
          ⟪spatialGrad (h ∘ PeriodicHDiv.toRectTorus L) y,
            (v ∘ PeriodicHDiv.toRectTorus L) y⟫_ℝ := funext fun y ↦ by
    dsimp only [Function.comp_apply]; rw [hgh y]
  rw [sgnPeriodicStrongOp_def, sgnStrongOp_apply, PeriodicHDiv.periodicGrad_toRectTorus,
    PeriodicHDiv.periodicGrad_toRectTorus, PeriodicHDiv.periodicGrad_toRectTorus,
    PeriodicHDiv.periodicDiv_toRectTorus, hp1, hp2, ← spatialGrad_apply, ← spatialGrad_apply,
    ← spatialGrad_apply, spatialDiv_apply]; rfl

/-- Linear equivalence on `EuclideanSpace ℝ (Fin m)` induced by a symmetric positive-definite
matrix `M`, with inverse given by `M⁻¹.toEuclideanLin`. -/
noncomputable def posDefToEuclideanEquiv {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearEquiv.ofLinearMap M.toEuclideanLin M⁻¹.toEuclideanLin
    (by
      have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
      change Matrix.toLpLin 2 2 M ∘ₗ Matrix.toLpLin 2 2 M⁻¹ = LinearMap.id
      rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv M hdet, Matrix.toLpLin_one])
    (by
      have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
      change Matrix.toLpLin 2 2 M⁻¹ ∘ₗ Matrix.toLpLin 2 2 M = LinearMap.id
      rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul M hdet, Matrix.toLpLin_one])

@[simp] theorem posDefToEuclideanEquiv_apply {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (x : EuclideanSpace ℝ (Fin m)) :
    posDefToEuclideanEquiv hM x = M.toEuclideanLin x := by rfl

@[simp] theorem posDefToEuclideanEquiv_symm_apply {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (x : EuclideanSpace ℝ (Fin m)) :
    (posDefToEuclideanEquiv hM).symm x = M⁻¹.toEuclideanLin x := by rfl

@[simp] theorem posDefToEuclideanEquiv_toLinearMap {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) : (posDefToEuclideanEquiv hM).toLinearMap = M.toEuclideanLin := by rfl

/-- Stage-wise unique linear solvability and mesh-independent PCG Chebyshev convergence for explicit
`RK4` applied to a Galerkin SGN discretization over positive-depth stages `ηStage`. -/
theorem galerkin_rk4_stage_pcg_solvable {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace X] {ν : Measure X} [NeZero ν]
    (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {gradH : X → EuclideanSpace ℝ (Fin 2)} (hgrad : MemLp gradH ∞ ν)
    {m : ℕ} {v : Fin m → H} (hv : LinearIndependent ℝ v)
    {ηStage : Fin 4 → (X → ℝ)} (hη : ∀ i, MemLp (ηStage i) ∞ ν)
    (hmin : ∀ i, 0 < etaMin (ηStage i) ν) :
    ∀ i : Fin 4,
      let A_i := galerkinMat
        (bilinA valL divL (sigmaStar (ηStage i) gradH ν) (alphaStar (ηStage i) gradH ν)) v
      let G_i := galerkinMat (bilinB valL divL (hη i) hgrad) v
      A_i.PosDef ∧ G_i.PosDef ∧
        (∀ U_i : EuclideanSpace ℝ (Fin m), ∃! u_i : EuclideanSpace ℝ (Fin m),
          G_i.toEuclideanLin u_i = U_i) ∧
        PcgChebyshevConvergent G_i A_i⁻¹ (kappaUb (ηStage i) gradH ν) := by
  intro i A_i G_i
  have hA_pd : A_i.PosDef := posDef_galerkinMat_bilinA valL divL hnorm
    (sigmaStar_pos (hη i) hgrad (hmin i)) (alphaStar_pos (gradH := gradH) (hη i) (hmin i)) hv
  have hG_pd : G_i.PosDef := posDef_galerkinMat_bilinB valL divL hnorm (hη i) hgrad (hmin i) hv
  refine ⟨hA_pd, hG_pd, fun U_i ↦ ?_,
    energyNorm_pcgIterate_galerkin_le_kappaUb valL divL hnorm (hη i) hgrad (hmin i) hv⟩
  let eG := posDefToEuclideanEquiv hG_pd
  refine ⟨eG.symm U_i, eG.apply_symm_apply U_i, fun u hu ↦ ?_⟩
  exact eG.eq_symm_apply.mpr hu

/-- Unique single-linear-solve step solvability and unconditional zero-stability of `sbdf2Coeffs`
for the Galerkin SGN constraint discretization using a constant-coefficient preconditioner matrix
`A_mat` evaluated at `(η₀, gradH)`. -/
theorem existsUnique_galerkin_sbdf2_constraint_step {H X W : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace X] {ν : Measure X} [NeZero ν]
    (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η₀ : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη₀ : MemLp η₀ ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin₀ : 0 < etaMin η₀ ν)
    {m : ℕ} {v : Fin m → H} (hv : LinearIndependent ℝ v)
    (g : W → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (w : ℕ → W) (p : ℕ → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    let A_mat := galerkinMat (bilinA valL divL (sigmaStar η₀ gradH ν) (alphaStar η₀ gradH ν)) v
    let G_mat := galerkinMat (bilinB valL divL hη₀ hgrad) v
    A_mat.PosDef ∧ G_mat.PosDef ∧
      (∃! pNext : EuclideanSpace ℝ (Fin m),
        IsImExDAEConstraintStep sbdf2Coeffs A_mat.toEuclideanLin g w
          (Function.update p (n + 2) pNext) n) ∧
      IsZeroStable sbdf2Coeffs A_mat G_mat := by
  intro A_mat G_mat
  have hA_pd : A_mat.PosDef := posDef_galerkinMat_bilinA valL divL hnorm
    (sigmaStar_pos hη₀ hgrad hmin₀) (alphaStar_pos (gradH := gradH) hη₀ hmin₀) hv
  have hG_pd : G_mat.PosDef := posDef_galerkinMat_bilinB valL divL hnorm hη₀ hgrad hmin₀ hv
  have hc2 : sbdf2Coeffs.c (Fin.last 2) ≠ 0 := by
    rw [show Fin.last 2 = (2 : Fin 3) from rfl, sbdf2Coeffs_c_2]; norm_num
  have hstab := (galerkin_sgn_preconditioned_zeroStable_abstract valL divL hnorm hη₀ hgrad
    hmin₀ hv).2.2.2.2.2.2.2
  exact ⟨hA_pd, hG_pd, existsUnique_imexDAE_constraint_step sbdf2Coeffs hc2
    (posDefToEuclideanEquiv hA_pd) g w p n, hstab⟩

/-- Concrete 2D variable-bathymetry periodic instance showing unique single-solve `SBDF2` ImEx
constraint solvability alongside `SBDF2` zero-stability for `galerkinMat` on
`(sampleDepth, sampleBathymetry, sampleGalerkinBasis)`. -/
theorem intendedDomain_sample_sbdf2_solvable_and_zeroStable
    (w : ℕ → EuclideanSpace ℝ (Fin 1)) (p : ℕ → EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    let L₁ : Fin 2 → ℝ := fun _ ↦ 1
    let gradH := PeriodicHDiv.periodicGrad L₁ sampleBathymetry
    let A_mat := galerkinMat
      (bilinAPeriodic L₁ (sigmaStar sampleDepth gradH volume)
        (alphaStar sampleDepth gradH volume))
      sampleGalerkinBasis
    let G_mat := galerkinMat
      (bilinBPeriodic L₁ memLp_sampleDepth memLp_periodicGrad_sampleBathymetry)
      sampleGalerkinBasis
    (∃! pNext : EuclideanSpace ℝ (Fin 1),
      IsImExDAEConstraintStep sbdf2Coeffs A_mat.toEuclideanLin
        (fun w₀ p₀ ↦ G_mat.toEuclideanLin p₀ - w₀) w
        (Function.update p (n + 2) pNext) n) ∧
      IsZeroStable sbdf2Coeffs A_mat G_mat := by
  intro L₁ gradH A_mat G_mat
  have _i1 := neZero_volume_rectTorus_two L₁
  let B_A := bilinA (PeriodicHDiv.valueL (d := 2) (L := L₁))
    (PeriodicHDiv.divL (d := 2) (L := L₁)) (sigmaStar sampleDepth gradH volume)
    (alphaStar sampleDepth gradH volume)
  let B_G := bilinB (PeriodicHDiv.valueL (d := 2) (L := L₁))
    (PeriodicHDiv.divL (d := 2) (L := L₁)) memLp_sampleDepth memLp_periodicGrad_sampleBathymetry
  have h := existsUnique_galerkin_sbdf2_constraint_step
    (PeriodicHDiv.valueL (d := 2) (L := L₁)) (PeriodicHDiv.divL (d := 2) (L := L₁))
    (fun u ↦ by
      simpa [PeriodicHDiv.valueL_apply, PeriodicHDiv.divL_apply] using PeriodicHDiv.norm_sq_eq u)
    memLp_sampleDepth memLp_periodicGrad_sampleBathymetry etaMin_sampleDepth_pos
    linearIndependent_sampleGalerkinBasis
    (fun w₀ p₀ ↦ (galerkinMat B_G sampleGalerkinBasis).toEuclideanLin p₀ - w₀) w p n
  have hA : A_mat = galerkinMat B_A sampleGalerkinBasis := by
    dsimp only [A_mat, B_A]; rw [bilinAPeriodic_eq]
  have hG : G_mat = galerkinMat B_G sampleGalerkinBasis := by
    dsimp only [G_mat, B_G]; rw [bilinBPeriodic_eq]
  rw [hA, hG]
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Real vector space of smooth scalar fields `C^∞(ℝ²; ℝ)`. -/
def smoothScalar2Submodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f}
  zero_mem' := show ContDiff ℝ (⊤ : ℕ∞) (fun _ : E2 ↦ (0 : ℝ)) from contDiff_const
  add_mem' := fun {f g} hf hg ↦
    show ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ f x + g x) from ContDiff.add hf hg
  smul_mem' := fun c f hf ↦ by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ c * f x)
    exact contDiff_const.mul hf

@[simp] theorem mem_smoothScalar2Submodule_iff {f : EuclideanSpace ℝ (Fin 2) → ℝ} :
    f ∈ smoothScalar2Submodule ↔ ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [← SetLike.mem_coe]; unfold smoothScalar2Submodule; rfl

/-- Real vector space of smooth vector fields `C^∞(ℝ²; ℝ²)`. -/
def smoothVec2Submodule :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  carrier := {u | ContDiff ℝ (⊤ : ℕ∞) u}
  zero_mem' := show ContDiff ℝ (⊤ : ℕ∞) (fun _ : E2 ↦ (0 : E2)) from contDiff_const
  add_mem' := fun {u v} hu hv ↦
    show ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ u x + v x) from ContDiff.add hu hv
  smul_mem' := fun c u hu ↦ by
    change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ c • u x)
    exact hu.const_smul c

@[simp] theorem mem_smoothVec2Submodule_iff
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    u ∈ smoothVec2Submodule ↔ ContDiff ℝ (⊤ : ℕ∞) u := by
  rw [← SetLike.mem_coe]; unfold smoothVec2Submodule; rfl

private lemma smoothScalar_cd (η : smoothScalar2Submodule) : ContDiff ℝ (⊤ : ℕ∞) η.1 :=
  mem_smoothScalar2Submodule_iff.mp η.2

private lemma smoothVec_cd (u : smoothVec2Submodule) : ContDiff ℝ (⊤ : ℕ∞) u.1 :=
  mem_smoothVec2Submodule_iff.mp u.2

private theorem contDiff_spatialGrad_top {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (spatialGrad f) := by
  rw [spatialGrad_def]
  exact (InnerProductSpace.toDual ℝ E2).symm.contDiff.comp (hf.fderiv_right (m := (⊤ : ℕ∞)) le_rfl)

private theorem contDiff_spatialDiv_top {u : E2 → E2} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (spatialDiv u) := by
  have hcoord : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ fderiv ℝ (fun y ↦ (u y).ofLp i) x (EuclideanSpace.single i 1)) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
      (((projE2 i).contDiff.comp hu).fderiv_right (m := (⊤ : ℕ∞)) le_rfl)
  simpa only [spatialDiv_def] using ContDiff.sum fun i _ ↦ hcoord i

private theorem contDiff_inner_e2_top {f g : E2 → E2} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ⟪f x, g x⟫_ℝ) := by
  have hc (F : E2 → E2) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (i : Fin 2) :=
    (projE2 i).contDiff.comp hF
  rw [show (fun x ↦ ⟪f x, g x⟫_ℝ) = (fun x ↦ (f x).ofLp 0 * (g x).ofLp 0) +
      fun x ↦ (f x).ofLp 1 * (g x).ofLp 1 by
    ext x; rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]]
  exact ((hc f hf 0).mul (hc g hg 0)).add ((hc f hf 1).mul (hc g hg 1))

private theorem spatialGrad_smul {c : ℝ} {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : E2) :
    spatialGrad (fun y ↦ c * f y) x = c • spatialGrad f x := by
  ext i
  have hfd := ((hf.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
  rw [spatialGrad_ofLp, (hfd.const_mul c).fderiv, PiLp.smul_apply, smul_eq_mul, spatialGrad_ofLp,
    smul_apply, smul_eq_mul]

private theorem spatialDiv_smul {c : ℝ} {u : E2 → E2} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : E2) :
    spatialDiv (fun y ↦ c • u y) x = c * spatialDiv u x := by
  rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdi : DifferentiableAt ℝ (fun y ↦ (u y).ofLp i) x :=
    (((projE2 i).contDiff.comp hu).differentiable (by simp)).differentiableAt
  rw [show (fun y ↦ (c • u y).ofLp i) = fun y ↦ c * (u y).ofLp i from rfl,
    (hdi.hasFDerivAt.const_mul c).fderiv]
  simp [smul_eq_mul]

private theorem spatialDiv_add_smooth {u v : E2 → E2} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x : E2) :
    spatialDiv (fun y ↦ u y + v y) x = spatialDiv u x + spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdu : DifferentiableAt ℝ (fun y ↦ (u y).ofLp i) x :=
    (((projE2 i).contDiff.comp hu).differentiable (by simp)).differentiableAt
  have hdv : DifferentiableAt ℝ (fun y ↦ (v y).ofLp i) x :=
    (((projE2 i).contDiff.comp hv).differentiable (by simp)).differentiableAt
  let f₁ : E2 → ℝ := fun y ↦ (u y).ofLp i
  let f₂ : E2 → ℝ := fun y ↦ (v y).ofLp i
  change fderiv ℝ (f₁ + f₂) x (EuclideanSpace.single i 1) =
    fderiv ℝ f₁ x (EuclideanSpace.single i 1) + fderiv ℝ f₂ x (EuclideanSpace.single i 1)
  rw [fderiv_add hdu hdv, add_apply]

private theorem spatialGrad_add_smooth {f g : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : E2) :
    spatialGrad (fun y ↦ f y + g y) x = spatialGrad f x + spatialGrad g x := by
  ext i
  have hdf := (hf.differentiable (by simp)).differentiableAt (x := x)
  have hdg := (hg.differentiable (by simp)).differentiableAt (x := x)
  change (spatialGrad (f + g) x).ofLp i = (spatialGrad f x + spatialGrad g x).ofLp i
  rw [spatialGrad_ofLp, fderiv_add hdf hdg, add_apply, PiLp.add_apply,
    spatialGrad_ofLp, spatialGrad_ofLp]

/-- Constant-coefficient preconditioner strong differential operator `u ↦ σ u - α ∇(∇ · u)` as a
genuine `ℝ`-linear map on `smoothVec2Submodule`. -/
noncomputable def precondStrongOpLinear (σ α : ℝ) :
    smoothVec2Submodule →ₗ[ℝ] smoothVec2Submodule where
  toFun u := ⟨precondStrongOp σ α u.1, mem_smoothVec2Submodule_iff.mpr <| by
    have hpd : planarDiv u.1 = spatialDiv u.1 := funext fun x ↦
      planarDiv_eq_spatialDiv (((smoothVec_cd u).differentiable (by simp)) x)
    have heq : precondStrongOp σ α u.1 = fun x ↦ σ • u.1 x - α • spatialGrad (planarDiv u.1) x :=
      funext fun x ↦ by rw [precondStrongOp_def, spatialGrad_apply]
    rw [heq]
    exact ((smoothVec_cd u).const_smul σ).sub
      ((contDiff_spatialGrad_top (hpd ▸ contDiff_spatialDiv_top (smoothVec_cd u))).const_smul α)⟩
  map_add' u v := by
    refine Subtype.ext (funext fun x ↦ ?_)
    have hpd (w : E2 → E2) (hw : ContDiff ℝ (⊤ : ℕ∞) w) : planarDiv w = spatialDiv w :=
      funext fun y ↦ planarDiv_eq_spatialDiv ((hw.differentiable (by simp)) y)
    change precondStrongOp σ α (u.1 + v.1) x =
      precondStrongOp σ α u.1 x + precondStrongOp σ α v.1 x
    rw [precondStrongOp_def, precondStrongOp_def, precondStrongOp_def,
      hpd (u.1 + v.1) ((smoothVec_cd u).add (smoothVec_cd v)),
      hpd u.1 (smoothVec_cd u), hpd v.1 (smoothVec_cd v),
      show spatialDiv (u.1 + v.1) = fun y ↦ spatialDiv u.1 y + spatialDiv v.1 y from
        funext fun y ↦ spatialDiv_add_smooth (smoothVec_cd u) (smoothVec_cd v) y,
      ← spatialGrad_apply, ← spatialGrad_apply, ← spatialGrad_apply,
      spatialGrad_add_smooth (contDiff_spatialDiv_top (smoothVec_cd u))
        (contDiff_spatialDiv_top (smoothVec_cd v)) x]
    change σ • (u.1 x + v.1 x) - α • (spatialGrad (spatialDiv u.1) x +
        spatialGrad (spatialDiv v.1) x) =
      (σ • u.1 x - α • spatialGrad (spatialDiv u.1) x) +
        (σ • v.1 x - α • spatialGrad (spatialDiv v.1) x)
    module
  map_smul' c u := by
    refine Subtype.ext (funext fun x ↦ ?_)
    have hpd (w : E2 → E2) (hw : ContDiff ℝ (⊤ : ℕ∞) w) : planarDiv w = spatialDiv w :=
      funext fun y ↦ planarDiv_eq_spatialDiv ((hw.differentiable (by simp)) y)
    change precondStrongOp σ α (c • u.1) x = c • precondStrongOp σ α u.1 x
    rw [precondStrongOp_def, precondStrongOp_def,
      hpd (c • u.1) ((smoothVec_cd u).const_smul c), hpd u.1 (smoothVec_cd u),
      show spatialDiv (c • u.1) = fun y ↦ c * spatialDiv u.1 y from
        funext fun y ↦ spatialDiv_smul (smoothVec_cd u) y,
      ← spatialGrad_apply, ← spatialGrad_apply,
      spatialGrad_smul (contDiff_spatialDiv_top (smoothVec_cd u)) x]
    change σ • (c • u.1 x) - α • (c • spatialGrad (spatialDiv u.1) x) =
      c • (σ • u.1 x - α • spatialGrad (spatialDiv u.1) x)
    module

@[simp] theorem precondStrongOpLinear_apply (σ α : ℝ) (u : smoothVec2Submodule)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (precondStrongOpLinear σ α u).1 x = precondStrongOp σ α u.1 x := by rfl

/-- Variable-coefficient strong Serre-Green-Naghdi elliptic operator `u ↦ G_{η, h} u` as a genuine
`ℝ`-linear map on `smoothVec2Submodule`. -/
noncomputable def sgnStrongOpLinear (η h : smoothScalar2Submodule) :
    smoothVec2Submodule →ₗ[ℝ] smoothVec2Submodule where
  toFun u := ⟨sgnStrongOp η.1 h.1 u.1, mem_smoothVec2Submodule_iff.mpr <| by
    have h1 := (smoothScalar_cd η).smul (smoothVec_cd u)
    have h2 := contDiff_spatialGrad_top
      (((contDiff_const (c := (1 / 3 : ℝ))).mul ((smoothScalar_cd η).pow 3)).mul
        (contDiff_spatialDiv_top (smoothVec_cd u)))
    have h3 := contDiff_spatialGrad_top
      (((contDiff_const (c := (1 / 2 : ℝ))).mul ((smoothScalar_cd η).pow 2)).mul
        (contDiff_inner_e2_top (contDiff_spatialGrad_top (smoothScalar_cd h)) (smoothVec_cd u)))
    have h4 := (((contDiff_const (c := (1 / 2 : ℝ))).mul ((smoothScalar_cd η).pow 2)).mul
        (contDiff_spatialDiv_top (smoothVec_cd u))).smul
      (contDiff_spatialGrad_top (smoothScalar_cd h))
    have h5 := (((smoothScalar_cd η).mul
        (contDiff_inner_e2_top (contDiff_spatialGrad_top (smoothScalar_cd h))
          (smoothVec_cd u))).smul
      (contDiff_spatialGrad_top (smoothScalar_cd h)))
    rw [sgnStrongOp_def]
    exact (((h1.sub h2).sub h3).add h4).add h5⟩
  map_add' u v := by
    refine Subtype.ext (funext fun x ↦ ?_)
    have hA : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (1 / 3 : ℝ) * η.1 y ^ 3 * spatialDiv u.1 y) :=
      ((contDiff_const (c := (1 / 3 : ℝ))).mul ((smoothScalar_cd η).pow 3)).mul
        (contDiff_spatialDiv_top (smoothVec_cd u))
    have hB : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (1 / 3 : ℝ) * η.1 y ^ 3 * spatialDiv v.1 y) :=
      ((contDiff_const (c := (1 / 3 : ℝ))).mul ((smoothScalar_cd η).pow 3)).mul
        (contDiff_spatialDiv_top (smoothVec_cd v))
    have hC : ContDiff ℝ (⊤ : ℕ∞)
        (fun y ↦ (1 / 2 : ℝ) * η.1 y ^ 2 * ⟪spatialGrad h.1 y, u.1 y⟫_ℝ) :=
      ((contDiff_const (c := (1 / 2 : ℝ))).mul ((smoothScalar_cd η).pow 2)).mul
        (contDiff_inner_e2_top (contDiff_spatialGrad_top (smoothScalar_cd h)) (smoothVec_cd u))
    have hD : ContDiff ℝ (⊤ : ℕ∞)
        (fun y ↦ (1 / 2 : ℝ) * η.1 y ^ 2 * ⟪spatialGrad h.1 y, v.1 y⟫_ℝ) :=
      ((contDiff_const (c := (1 / 2 : ℝ))).mul ((smoothScalar_cd η).pow 2)).mul
        (contDiff_inner_e2_top (contDiff_spatialGrad_top (smoothScalar_cd h)) (smoothVec_cd v))
    change sgnStrongOp η.1 h.1 (fun y ↦ u.1 y + v.1 y) x =
      sgnStrongOp η.1 h.1 u.1 x + sgnStrongOp η.1 h.1 v.1 x
    simp only [sgnStrongOp_apply]
    rw [show spatialDiv (fun y ↦ u.1 y + v.1 y) = fun y ↦ spatialDiv u.1 y + spatialDiv v.1 y from
        funext fun y ↦ spatialDiv_add_smooth (smoothVec_cd u) (smoothVec_cd v) y,
      show (fun y ↦ (1 / 3 : ℝ) * η.1 y ^ 3 * (spatialDiv u.1 y + spatialDiv v.1 y)) =
        fun y ↦ ((1 / 3 : ℝ) * η.1 y ^ 3 * spatialDiv u.1 y) +
          ((1 / 3 : ℝ) * η.1 y ^ 3 * spatialDiv v.1 y) from funext fun y ↦ by ring,
      show (fun y ↦ (1 / 2 : ℝ) * η.1 y ^ 2 * ⟪spatialGrad h.1 y, u.1 y + v.1 y⟫_ℝ) =
        fun y ↦ ((1 / 2 : ℝ) * η.1 y ^ 2 * ⟪spatialGrad h.1 y, u.1 y⟫_ℝ) +
          ((1 / 2 : ℝ) * η.1 y ^ 2 * ⟪spatialGrad h.1 y, v.1 y⟫_ℝ) from funext fun y ↦ by
            rw [inner_add_right]; ring,
      spatialGrad_add_smooth hA hB x, spatialGrad_add_smooth hC hD x, inner_add_right]
    module
  map_smul' c u := by
    refine Subtype.ext (funext fun x ↦ ?_)
    have hA : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (1 / 3 : ℝ) * η.1 y ^ 3 * spatialDiv u.1 y) :=
      ((contDiff_const (c := (1 / 3 : ℝ))).mul ((smoothScalar_cd η).pow 3)).mul
        (contDiff_spatialDiv_top (smoothVec_cd u))
    have hC : ContDiff ℝ (⊤ : ℕ∞)
        (fun y ↦ (1 / 2 : ℝ) * η.1 y ^ 2 * ⟪spatialGrad h.1 y, u.1 y⟫_ℝ) :=
      ((contDiff_const (c := (1 / 2 : ℝ))).mul ((smoothScalar_cd η).pow 2)).mul
        (contDiff_inner_e2_top (contDiff_spatialGrad_top (smoothScalar_cd h)) (smoothVec_cd u))
    change sgnStrongOp η.1 h.1 (fun y ↦ c • u.1 y) x = c • sgnStrongOp η.1 h.1 u.1 x
    simp only [sgnStrongOp_apply]
    rw [show spatialDiv (fun y ↦ c • u.1 y) = fun y ↦ c * spatialDiv u.1 y from
        funext fun y ↦ spatialDiv_smul (smoothVec_cd u) y,
      show (fun y ↦ (1 / 3 : ℝ) * η.1 y ^ 3 * (c * spatialDiv u.1 y)) =
        fun y ↦ c * ((1 / 3 : ℝ) * η.1 y ^ 3 * spatialDiv u.1 y) from funext fun y ↦ by ring,
      show (fun y ↦ (1 / 2 : ℝ) * η.1 y ^ 2 * ⟪spatialGrad h.1 y, c • u.1 y⟫_ℝ) =
        fun y ↦ c * ((1 / 2 : ℝ) * η.1 y ^ 2 * ⟪spatialGrad h.1 y, u.1 y⟫_ℝ) from funext fun y ↦ by
          rw [inner_smul_right]; ring,
      spatialGrad_smul hA x, spatialGrad_smul hC x, inner_smul_right]
    module

@[simp] theorem sgnStrongOpLinear_apply (η h : smoothScalar2Submodule) (u : smoothVec2Submodule)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (sgnStrongOpLinear η h u).1 x = sgnStrongOp η.1 h.1 u.1 x := by rfl

/-- Smooth mass evolution right-hand side `-∇ · (η u)` on `smoothScalar2Submodule`. -/
noncomputable def sgnMassRhsSmooth (η : smoothScalar2Submodule) (u : smoothVec2Submodule) :
    smoothScalar2Submodule :=
  ⟨fun x ↦ -spatialDiv (fun y ↦ η.1 y • u.1 y) x, mem_smoothScalar2Submodule_iff.mpr <|
    (contDiff_spatialDiv_top ((smoothScalar_cd η).smul (smoothVec_cd u))).neg⟩

@[simp] theorem sgnMassRhsSmooth_apply (η : smoothScalar2Submodule) (u : smoothVec2Submodule)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (sgnMassRhsSmooth η u).1 x = -spatialDiv (fun y ↦ η.1 y • u.1 y) x := by rfl

private theorem contDiff_secondDirDeriv_top {u : E2 → E2} {h : E2 → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ secondDirDeriv u h x) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ h y (u y)) :=
    (hh.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply hu
  simpa only [secondDirDeriv_apply] using (hg.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply hu

/-- Smooth momentum evolution right-hand side `-η ∇ζ - ∇(η u ⊗ u) + F(η, u, h)` on
`smoothVec2Submodule`. -/
noncomputable def sgnMomRhsSmooth (h η ζ : smoothScalar2Submodule) (u : smoothVec2Submodule) :
    smoothVec2Submodule :=
  ⟨fun x ↦ -η.1 x • spatialGrad ζ.1 x - momentumFluxDiv η.1 u.1 x +
      sgnConstraintForcing η.1 h.1 u.1 x, mem_smoothVec2Submodule_iff.mpr <| by
    have h1 := (smoothScalar_cd η).neg.smul (contDiff_spatialGrad_top (smoothScalar_cd ζ))
    have hflux : ContDiff ℝ (⊤ : ℕ∞) (momentumFluxDiv η.1 u.1) := by
      have hi : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞)
          (fun x ↦ spatialDiv (fun y ↦ (η.1 y * (u.1 y).ofLp i) • u.1 y) x) := fun i ↦
        contDiff_spatialDiv_top
          ((((smoothScalar_cd η).mul ((projE2 i).contDiff.comp (smoothVec_cd u)))).smul
            (smoothVec_cd u))
      have heq : momentumFluxDiv η.1 u.1 = fun x ↦ ∑ i : Fin 2,
          spatialDiv (fun y ↦ (η.1 y * (u.1 y).ofLp i) • u.1 y) x •
            EuclideanSpace.single i (1 : ℝ) := funext fun x ↦ by
        ext j; rw [momentumFluxDiv_ofLp, Fin.sum_univ_two]; fin_cases j <;> simp
      exact heq ▸ ContDiff.sum fun i _ ↦ (hi i).smul contDiff_const
    have hdu := contDiff_spatialDiv_top (smoothVec_cd u)
    have hgh := contDiff_spatialGrad_top (smoothScalar_cd h)
    have hdηu := contDiff_spatialDiv_top ((smoothScalar_cd η).smul (smoothVec_cd u))
    have h2d := contDiff_secondDirDeriv_top (smoothVec_cd u) (smoothScalar_cd h)
    have hbr := (contDiff_inner_e2_top (smoothVec_cd u) (contDiff_spatialGrad_top hdu)).sub
      (hdu.pow 2)
    have hsc := (((((contDiff_const (c := (1 / 3 : ℝ))).mul
        ((smoothScalar_cd η).pow 3)).mul hbr).add
      ((((smoothScalar_cd η).pow 2).mul hdηu).mul hdu)).add
      (((contDiff_const (c := (1 / 2 : ℝ))).mul ((smoothScalar_cd η).pow 2)).mul h2d)).add
      (((smoothScalar_cd η).mul hdηu).mul (contDiff_inner_e2_top hgh (smoothVec_cd u)))
    have hcoeff := (((((contDiff_const (c := (1 / 2 : ℝ))).mul
        ((smoothScalar_cd η).pow 2)).mul hbr).add
      (((smoothScalar_cd η).mul hdηu).mul hdu)).add ((smoothScalar_cd η).mul h2d)).add
      (hdηu.mul (contDiff_inner_e2_top hgh (smoothVec_cd u)))
    have hF : ContDiff ℝ (⊤ : ℕ∞) (sgnConstraintForcing η.1 h.1 u.1) := by
      rw [sgnConstraintForcing_def]
      exact (contDiff_spatialGrad_top hsc).sub (hcoeff.smul hgh)
    exact (h1.sub hflux).add hF⟩

@[simp] theorem sgnMomRhsSmooth_apply (h η ζ : smoothScalar2Submodule) (u : smoothVec2Submodule)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (sgnMomRhsSmooth h η ζ u).1 x =
      -η.1 x • spatialGrad ζ.1 x - momentumFluxDiv η.1 u.1 x +
        sgnConstraintForcing η.1 h.1 u.1 x := by rfl

private lemma stationary_rhs_zero {h η ζ : smoothScalar2Submodule} {u U : smoothVec2Submodule}
    (hsol : IsSGNConstraintSolution h.1 (fun x _ ↦ η.1 x) (fun x _ ↦ ζ.1 x)
      (fun x _ ↦ u.1 x) (fun x _ ↦ U.1 x)) :
    sgnMassRhsSmooth η u = 0 ∧ sgnMomRhsSmooth h η ζ u = 0 ∧ sgnStrongOpLinear η h u = U := by
  rw [isSGNConstraintSolution_iff] at hsol
  refine ⟨?_, ?_, ?_⟩
  · refine Subtype.ext (funext fun x ↦ ?_)
    have hm := hsol.2.1 x 0
    simp only [timeDerivScalar_apply, deriv_const', zero_add] at hm
    change -spatialDiv (fun y ↦ η.1 y • u.1 y) x = 0
    rw [hm, neg_zero]
  · refine Subtype.ext (funext fun x ↦ ?_)
    have hmom := hsol.2.2.1 x 0
    simp only [timeDerivVec_apply, deriv_const', zero_add] at hmom
    change -η.1 x • spatialGrad ζ.1 x - momentumFluxDiv η.1 u.1 x +
      sgnConstraintForcing η.1 h.1 u.1 x = 0
    ext i; have hi := congr_arg (fun v : E2 ↦ v.ofLp i) hmom
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hi ⊢; linarith
  · refine Subtype.ext (funext fun x ↦ ?_)
    change sgnStrongOp η.1 h.1 u.1 x = U.1 x
    exact (sub_eq_zero.mp (hsol.2.2.2 x 0)).symm

/-- Instantiation of `IsSGNERK4Step` on the continuous PDE operators of `SGNModel` for any
stationary `C^∞` constraint solution. -/
theorem isSGNERK4Step_of_stationary_isSGNConstraintSolution {h η ζ : smoothScalar2Submodule}
    {u U : smoothVec2Submodule} (hsol : IsSGNConstraintSolution h.1 (fun x _ ↦ η.1 x)
      (fun x _ ↦ ζ.1 x) (fun x _ ↦ u.1 x) (fun x _ ↦ U.1 x)) (Δt : ℝ) :
    IsSGNERK4Step h sgnMassRhsSmooth (sgnMomRhsSmooth h)
      (fun η₀ ↦ sgnStrongOpLinear η₀ h) Δt η η U U u
      (fun _ ↦ η) (fun _ ↦ U) (fun _ ↦ u) := by
  obtain ⟨hmass, hmom, hG⟩ := stationary_rhs_zero hsol
  have hζ_eq : η - h = ζ := by
    rw [isSGNConstraintSolution_iff] at hsol
    exact Subtype.ext (funext fun x ↦ by change η.1 x - h.1 x = ζ.1 x; linarith [hsol.1 x 0])
  rw [isSGNERK4Step_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ hG, ?_, ?_, hG⟩ <;>
    simp [hζ_eq, hmass, hmom]

/-- Instantiation of `IsSGNExplicitMultistepStep` (`ab2Method`, `ab3Method`, `ab4Method`) on the
continuous PDE operators of `SGNModel` for any stationary `C^∞` constraint solution. -/
theorem isSGNExplicitMultistepStep_ab_of_stationary_isSGNConstraintSolution
    {s : ℕ} (M : LinearMultistep s) (hcons : M.IsConsistentOfOrder 1)
    {h η ζ : smoothScalar2Submodule} {u U : smoothVec2Submodule}
    (hsol : IsSGNConstraintSolution h.1 (fun x _ ↦ η.1 x) (fun x _ ↦ ζ.1 x)
      (fun x _ ↦ u.1 x) (fun x _ ↦ U.1 x)) (Δt : ℝ) (n : ℕ) :
    IsSGNExplicitMultistepStep M h sgnMassRhsSmooth (sgnMomRhsSmooth h)
      (fun η₀ ↦ sgnStrongOpLinear η₀ h) Δt (fun _ ↦ η) (fun _ ↦ ζ) (fun _ ↦ u) (fun _ ↦ U) n := by
  obtain ⟨hmass, hmom, hG⟩ := stationary_rhs_zero hsol
  have ha0 : ∑ j : Fin (s + 1), M.alpha j = 0 := by simpa using hcons 0 (by decide)
  have hζ_eq : ζ = η - h := by
    rw [isSGNConstraintSolution_iff] at hsol
    exact Subtype.ext (funext fun x ↦ by change ζ.1 x = η.1 x - h.1 x; linarith [hsol.1 x 0])
  rw [isSGNExplicitMultistepStep_iff]
  refine ⟨fun _ ↦ hζ_eq, ?_, ?_, fun _ ↦ hG⟩
  · rw [← Finset.sum_smul, ha0, zero_smul, smul_zero]; simp [hmass]
  · rw [← Finset.sum_smul, ha0, zero_smul, smul_zero]; simp [hmom]

/-- Instantiation of `IsSGNImExStep` (`sbdf2Coeffs`) connecting `SGNModel`'s PDE operators with
`PreconditionerBounds.precondStrongOp` for any stationary `C^∞` constraint solution. -/
theorem isSGNImExStep_sbdf2_of_stationary_isSGNConstraintSolution (σ α : ℝ)
    {h η ζ : smoothScalar2Submodule} {u U : smoothVec2Submodule}
    (hsol : IsSGNConstraintSolution h.1 (fun x _ ↦ η.1 x) (fun x _ ↦ ζ.1 x)
      (fun x _ ↦ u.1 x) (fun x _ ↦ U.1 x)) (Δt : ℝ) (n : ℕ) :
    IsSGNImExStep sbdf2Coeffs h sgnMassRhsSmooth (sgnMomRhsSmooth h)
      (precondStrongOpLinear σ α) (fun η₀ ↦ sgnStrongOpLinear η₀ h)
      Δt (fun _ ↦ η) (fun _ ↦ ζ) (fun _ ↦ u) (fun _ ↦ U) n := by
  obtain ⟨hmass, hmom, hG⟩ := stationary_rhs_zero hsol
  have ha0 : ∑ j : Fin 3, sbdf2Coeffs.a j = 0 := by simp [Fin.sum_univ_three]; norm_num
  have hc1 : ∑ j : Fin 3, sbdf2Coeffs.c j = 1 := by simp [Fin.sum_univ_three]
  have hb1 : ∑ j : Fin 2, sbdf2Coeffs.b j = 1 := by simp [Fin.sum_univ_two]; norm_num
  have hζ_eq : ζ = η - h := by
    rw [isSGNConstraintSolution_iff] at hsol
    exact Subtype.ext (funext fun x ↦ by change ζ.1 x = η.1 x - h.1 x; linarith [hsol.1 x 0])
  rw [isSGNImExStep_iff]
  refine ⟨fun _ ↦ hζ_eq, ?_, ?_, ?_⟩
  · rw [← Finset.sum_smul, ha0, zero_smul, smul_zero]; simp [hmass]
  · rw [← Finset.sum_smul, ha0, zero_smul, smul_zero]; simp [hmom]
  · rw [← Finset.sum_smul, hc1, one_smul, hG, sub_add_cancel, ← Finset.sum_smul, hb1, one_smul]

end StrongAndTimeSteppingBridges

end Papers.arxiv_2506_16045
