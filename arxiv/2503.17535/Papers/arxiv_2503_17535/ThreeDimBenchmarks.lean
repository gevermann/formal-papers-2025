module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.DirichletProblem

import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Three-Dimensional Wavefront and Linearized Poisson–Boltzmann Benchmark PDEs

Formalization under standard Lean axioms of the three-dimensional analytical wavefront Poisson
benchmark and the linearized Poisson–Boltzmann boundary-value problems (with both smooth Gaussian
and van der Waals permittivity models) from Section 6 of Melia, Fortunato, Hoskins, and Willett,
*Hardware Acceleration for HPS Algorithms in Two and Three Dimensions* (`arXiv:2503.17535`).

## Main declarations

1. **3D wavefront Poisson problem**:
   `centerHalf3D`, `unitCube3D`, `wavefrontSol3D`, `wavefrontSource3D`,
   `contDiffOn_wavefrontSol3D`, `gradient_wavefrontSol3D`, `laplacian_wavefrontSol3D_eq`,
   `existsUnique_weakPoisson_unitCube3D`, `existsUnique_inhomogDirichlet_unitCube3D`.
2. **3D linearized Poisson–Boltzmann equation (`ε` and `ε_vdW`)**:
   `cubeDomain3D`, `pbChargeDensity`, `pbPermittivity`, `vdwVolumeFrac`, `vdwPermittivity`,
   `pbPermittivity_paper_bounds`, `vdwPermittivity_paper_bounds`,
   `uniformlyEllipticOn_pbPermittivity_paper`, `uniformlyEllipticOn_vdwPermittivity_paper`,
   `existsUnique_weakPoissonBoltzmann_paper`, `existsUnique_weakPoissonBoltzmann_paper_source`,
   `existsUnique_weakPoissonBoltzmann_vdw_paper`,
   `existsUnique_weakPoissonBoltzmann_vdw_paper_source`.

## Source correspondence

* Section 6.1 (`problem:3D_wave_front`): `wavefrontSol3D`, `wavefrontSource3D`,
  `gradient_wavefrontSol3D`, `laplacian_wavefrontSol3D_eq`,
  `existsUnique_weakPoisson_unitCube3D`, `existsUnique_inhomogDirichlet_unitCube3D`.
* Section 6.2 (`eq:poisson_boltzmann`): `pbChargeDensity`, `pbPermittivity`, `vdwVolumeFrac`,
  `vdwPermittivity`, `pbPermittivity_paper_bounds`, `vdwPermittivity_paper_bounds`,
  `uniformlyEllipticOn_pbPermittivity_paper`, `uniformlyEllipticOn_vdwPermittivity_paper`,
  `existsUnique_weakPoissonBoltzmann_paper`, `existsUnique_weakPoissonBoltzmann_paper_source`,
  `existsUnique_weakPoissonBoltzmann_vdw_paper`,
  `existsUnique_weakPoissonBoltzmann_vdw_paper_source`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_17535

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Matrix NNReal Topology

private lemma boxDomain3D_subset_ball {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Ioo a b} ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
  intro x hx
  rw [mem_ball_zero_iff]
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin 3, ‖x i‖ ^ 2 < 1 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx i).1, (hx i).2]
    calc ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hterm i).le
      _ = 3 := by simp
      _ < 2 ^ 2 := by norm_num
  nlinarith [norm_nonneg x]

private lemma memLp_two_of_continuous_of_isBounded3D {F : Type*}
    [NormedAddCommGroup F] {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    {f : EuclideanSpace ℝ (Fin 3) → F} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_iff' Omega.isOpen.measurableSet).2
    (ae_of_all _ fun x hx ↦ hC x (subset_closure hx)))

/-! ### 1. 3D Wavefront Poisson Problem -/

section Wavefront3D

/-- Wavefront center `(1/2, 1/2, 1/2) ∈ ℝ^3`. -/
def centerHalf3D : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 2 : ℝ))

/-- Definitional expansion of `centerHalf3D`. -/
theorem centerHalf3D_def : centerHalf3D = WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) := rfl

/-- Coordinate evaluation of `centerHalf3D`. -/
@[simp, grind =] theorem centerHalf3D_apply (i : Fin 3) : centerHalf3D i = 1 / 2 := rfl

/-- Open unit cube `Ω = (0, 1)^3 ⊆ ℝ^3`. -/
def unitCube3D : Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1}
  is_open' := by
    have hset : {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1} =
        ((EuclideanSpace.proj (0 : Fin 3)) ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
          (((EuclideanSpace.proj (1 : Fin 3)) ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
            ((EuclideanSpace.proj (2 : Fin 3)) ⁻¹' Set.Ioo (0 : ℝ) 1)) := by
      ext x; simp [Fin.forall_fin_succ, and_assoc]
    rw [hset]
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj 2).continuous))

/-- Definitional expansion of `unitCube3D`. -/
theorem unitCube3D_def : (unitCube3D : Set (EuclideanSpace ℝ (Fin 3))) =
    {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1} := rfl

/-- Membership characterization for `unitCube3D`. -/
@[simp, grind =] theorem mem_unitCube3D_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ unitCube3D ↔ ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

/-- `unitCube3D = (0, 1)^3` is contained in the Euclidean ball `B(0, 2) ⊆ ℝ^3`. -/
theorem unitCube3D_subset_ball :
    (unitCube3D : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 :=
  boxDomain3D_subset_ball (by norm_num) le_rfl

/-- Manufactured 3D wavefront solution `u(x) = arctan(10 ‖x - (1/2, 1/2, 1/2)‖ - 7/10)`. -/
def wavefrontSol3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arctan (10 * ‖x - centerHalf3D‖ - 7 / 10)

/-- Definitional expansion of `wavefrontSol3D`. -/
theorem wavefrontSol3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    wavefrontSol3D x = Real.arctan (10 * ‖x - centerHalf3D‖ - 7 / 10) := rfl

/-- Pointwise evaluation of `wavefrontSol3D`. -/
@[simp, grind =] theorem wavefrontSol3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    wavefrontSol3D x = Real.arctan (10 * ‖x - centerHalf3D‖ - 7 / 10) := rfl

/-- Closed-form 3D Laplacian `Δ u(x)` away from `centerHalf3D`. -/
def wavefrontSource3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (149 / 5 - 140 * ‖x - centerHalf3D‖) /
    (‖x - centerHalf3D‖ * (1 + (10 * ‖x - centerHalf3D‖ - 7 / 10) ^ 2) ^ 2)

/-- Definitional expansion of `wavefrontSource3D`. -/
theorem wavefrontSource3D_def (x : EuclideanSpace ℝ (Fin 3)) : wavefrontSource3D x =
    (149 / 5 - 140 * ‖x - centerHalf3D‖) /
      (‖x - centerHalf3D‖ * (1 + (10 * ‖x - centerHalf3D‖ - 7 / 10) ^ 2) ^ 2) := rfl

/-- Pointwise evaluation of `wavefrontSource3D`. -/
@[simp, grind =] theorem wavefrontSource3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    wavefrontSource3D x = (149 / 5 - 140 * ‖x - centerHalf3D‖) /
      (‖x - centerHalf3D‖ * (1 + (10 * ‖x - centerHalf3D‖ - 7 / 10) ^ 2) ^ 2) := rfl

private def wavefrontProfile (r : ℝ) : ℝ := Real.arctan (10 * r - 7 / 10)

private lemma contDiff_wavefrontProfile : ContDiff ℝ ∞ wavefrontProfile :=
  Real.contDiff_arctan.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma hasDerivAt_wavefrontLinear (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 10 * t - 7 / 10) 10 r := by
  simpa using ((hasDerivAt_id r).const_mul 10).sub_const (7 / 10)

private lemma hasDerivAt_wavefrontProfile (r : ℝ) :
    HasDerivAt wavefrontProfile (10 / (1 + (10 * r - 7 / 10) ^ 2)) r :=
  ((Real.hasDerivAt_arctan (10 * r - 7 / 10)).comp r (hasDerivAt_wavefrontLinear r)).congr_deriv
    (by ring)

private lemma deriv_wavefrontProfile (r : ℝ) :
    deriv wavefrontProfile r = 10 / (1 + (10 * r - 7 / 10) ^ 2) :=
  (hasDerivAt_wavefrontProfile r).deriv

private lemma deriv_deriv_wavefrontProfile (r : ℝ) :
    deriv (deriv wavefrontProfile) r =
      -200 * (10 * r - 7 / 10) / (1 + (10 * r - 7 / 10) ^ 2) ^ 2 := by
  have hden : 1 + (10 * r - 7 / 10) ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + (10 * t - 7 / 10) ^ 2) (20 * (10 * r - 7 / 10)) r :=
    (((hasDerivAt_wavefrontLinear r).pow 2).const_add 1).congr_deriv (by ring)
  have hfun : deriv wavefrontProfile = fun t : ℝ ↦ 10 * (1 + (10 * t - 7 / 10) ^ 2)⁻¹ := by
    funext t; rw [deriv_wavefrontProfile, div_eq_mul_inv]
  rw [hfun]
  exact ((h1.inv hden).const_mul 10).deriv.trans (by ring)

/-- `wavefrontSol3D` is smooth (`C^∞`) on `ℝ^3 \ {(1/2, 1/2, 1/2)}`. -/
theorem contDiffOn_wavefrontSol3D :
    ContDiffOn ℝ ∞ wavefrontSol3D ({centerHalf3D}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x hx
  have hsub : x - centerHalf3D ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hx)
  exact (contDiff_wavefrontProfile.contDiffAt.comp x
    ((contDiffAt_norm ℝ hsub).comp x (contDiffAt_id.sub contDiffAt_const))).contDiffWithinAt

/-- Exact gradient of `wavefrontSol3D` away from `centerHalf3D`. -/
theorem gradient_wavefrontSol3D {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ centerHalf3D) :
    ∇ wavefrontSol3D x =
      (10 / (‖x - centerHalf3D‖ * (1 + (10 * ‖x - centerHalf3D‖ - 7 / 10) ^ 2))) •
        (x - centerHalf3D) := by
  have hsub : x - centerHalf3D ≠ 0 := sub_ne_zero.mpr hx
  have hnorm : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - centerHalf3D‖)
      (‖x - centerHalf3D‖⁻¹ • (x - centerHalf3D)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((TauCeti.hasFDerivAt_norm_of_ne hsub).comp x
      ((hasFDerivAt_id x).sub_const centerHalf3D)).congr_fderiv ?_
    ext v; simp
  have hcomp := HasDerivAt.comp_hasGradientAt (f := wavefrontProfile)
    (g := fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - centerHalf3D‖)
    (hasDerivAt_wavefrontProfile ‖x - centerHalf3D‖) hnorm
  rw [show wavefrontSol3D = wavefrontProfile ∘ (fun y ↦ ‖y - centerHalf3D‖) from rfl,
    hcomp.gradient, smul_smul]
  congr 1; field_simp

/-- Exact 3D Laplacian of `wavefrontSol3D` away from `centerHalf3D`. -/
theorem laplacian_wavefrontSol3D_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ centerHalf3D) :
    Δ wavefrontSol3D x = wavefrontSource3D x := by
  have hsub : x - centerHalf3D ≠ 0 := sub_ne_zero.mpr hx
  have hr : ‖x - centerHalf3D‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
  have hs : 1 + (10 * ‖x - centerHalf3D‖ - 7 / 10) ^ 2 ≠ 0 := by positivity
  have hfun : wavefrontSol3D =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ wavefrontProfile ‖y + -centerHalf3D‖ := by
    ext y; simp [wavefrontSol3D, wavefrontProfile, sub_eq_add_neg]
  have htrans : Δ wavefrontSol3D x =
      Δ (fun z : EuclideanSpace ℝ (Fin 3) ↦ wavefrontProfile ‖z‖) (x - centerHalf3D) := by
    rw [hfun, TauCeti.laplacian_comp_add_right
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ wavefrontProfile ‖z‖) (-centerHalf3D), sub_eq_add_neg]
  rw [htrans,
    (contDiff_wavefrontProfile.of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.laplacian_comp_norm hsub,
    deriv_wavefrontProfile, deriv_deriv_wavefrontProfile, finrank_euclideanSpace_fin,
    wavefrontSource3D_apply]
  norm_num; field_simp; ring

/-- Unique weak solvability of `-Δ u = f` in `H¹₀((0, 1)^3)` for `f ∈ L²((0, 1)^3)`. -/
theorem existsUnique_weakPoisson_unitCube3D
    (f : Lp ℝ 2 (volume.restrict (unitCube3D : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃! u : TauCeti.W1p0 volume unitCube3D 2,
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u :=
  TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    unitCube3D_subset_ball f

/-- Unique weak solvability of the inhomogeneous Dirichlet Poisson problem on `(0, 1)^3`. -/
theorem existsUnique_inhomogDirichlet_unitCube3D
    (g : TauCeti.W1p volume unitCube3D 2)
    (ℓ : StrongDual ℝ (TauCeti.W1p0 volume unitCube3D 2)) :
    ∃! u : TauCeti.W1p volume unitCube3D 2,
      u - g ∈ TauCeti.w1p0Submodule volume unitCube3D 2 ∧
        ∀ v : TauCeti.W1p0 volume unitCube3D 2,
          TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u
            (v : TauCeti.W1p volume unitCube3D 2) = ℓ v := by
  open TauCeti.PDE in
  exact UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
    (uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) unitCube3D_subset_ball (by simp) ℓ g

end Wavefront3D

/-! ### 2. 3D Linearized Poisson–Boltzmann Equation (`ε` and `ε_vdW`) -/

section PoissonBoltzmann3D

/-- Open cube domain `Ω = (-1, 1)^3 ⊆ ℝ^3` for the 3D linearized Poisson–Boltzmann problem. -/
def cubeDomain3D : Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Ioo (-1 : ℝ) 1}
  is_open' := by
    have hset : {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Ioo (-1 : ℝ) 1} =
        ((EuclideanSpace.proj (0 : Fin 3)) ⁻¹' Set.Ioo (-1 : ℝ) 1) ∩
          (((EuclideanSpace.proj (1 : Fin 3)) ⁻¹' Set.Ioo (-1 : ℝ) 1) ∩
            ((EuclideanSpace.proj (2 : Fin 3)) ⁻¹' Set.Ioo (-1 : ℝ) 1)) := by
      ext x; simp [Fin.forall_fin_succ, and_assoc]
    rw [hset]
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj 2).continuous))

/-- Definitional expansion of `cubeDomain3D`. -/
theorem cubeDomain3D_def : (cubeDomain3D : Set (EuclideanSpace ℝ (Fin 3))) =
    {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Ioo (-1 : ℝ) 1} := rfl

/-- Membership characterization for `cubeDomain3D`. -/
@[simp, grind =] theorem mem_cubeDomain3D_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ cubeDomain3D ↔ ∀ i : Fin 3, x i ∈ Set.Ioo (-1 : ℝ) 1 := Iff.rfl

/-- `cubeDomain3D = (-1, 1)^3` is contained in the Euclidean ball `B(0, 2) ⊆ ℝ^3`. -/
theorem cubeDomain3D_subset_ball :
    (cubeDomain3D : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 :=
  boxDomain3D_subset_ball le_rfl le_rfl

/-- Smooth Gaussian charge density `ρ(x) = ∑ᵢ exp(-δ ‖x - zᵢ‖^2)`. -/
def pbChargeDensity {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := ∑ i : Fin Nz, Real.exp (-δ * ‖x - z i‖ ^ 2)

/-- Definitional expansion of `pbChargeDensity`. -/
theorem pbChargeDensity_def {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    pbChargeDensity z δ x = ∑ i : Fin Nz, Real.exp (-δ * ‖x - z i‖ ^ 2) := rfl

/-- Pointwise evaluation of `pbChargeDensity`. -/
@[simp, grind =] theorem pbChargeDensity_apply {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    pbChargeDensity z δ x = ∑ i : Fin Nz, Real.exp (-δ * ‖x - z i‖ ^ 2) := rfl

/-- Smooth Poisson–Boltzmann permittivity `ε(x) = ε₀ + (ε_∞ - ε₀) exp(-A ρ(x))`. -/
def pbPermittivity {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3)) (δ ε₀ εInf A : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ε₀ + (εInf - ε₀) * Real.exp (-A * pbChargeDensity z δ x)

/-- Definitional expansion of `pbPermittivity`. -/
theorem pbPermittivity_def {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    (δ ε₀ εInf A : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : pbPermittivity z δ ε₀ εInf A x =
    ε₀ + (εInf - ε₀) * Real.exp (-A * pbChargeDensity z δ x) := rfl

/-- Pointwise evaluation of `pbPermittivity`. -/
@[simp, grind =] theorem pbPermittivity_apply {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    (δ ε₀ εInf A : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : pbPermittivity z δ ε₀ εInf A x =
    ε₀ + (εInf - ε₀) * Real.exp (-A * pbChargeDensity z δ x) := rfl

/-- Van der Waals molecular volume fraction `q(x) = 1 - ∏ᵢ (1 - exp(-δ ‖x - zᵢ‖^2))`. -/
def vdwVolumeFrac {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 - ∏ i : Fin Nz, (1 - Real.exp (-δ * ‖x - z i‖ ^ 2))

/-- Definitional expansion of `vdwVolumeFrac`. -/
theorem vdwVolumeFrac_def {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    vdwVolumeFrac z δ x = 1 - ∏ i : Fin Nz, (1 - Real.exp (-δ * ‖x - z i‖ ^ 2)) := rfl

/-- Pointwise evaluation of `vdwVolumeFrac`. -/
@[simp, grind =] theorem vdwVolumeFrac_apply {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    vdwVolumeFrac z δ x = 1 - ∏ i : Fin Nz, (1 - Real.exp (-δ * ‖x - z i‖ ^ 2)) := rfl

/-- Van der Waals permittivity `ε_vdW(x) = q(x) ε₀ + (1 - q(x)) (ε_∞ - ε₀)`. -/
def vdwPermittivity {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    (δ ε₀ εInf : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  vdwVolumeFrac z δ x * ε₀ + (1 - vdwVolumeFrac z δ x) * (εInf - ε₀)

/-- Definitional expansion of `vdwPermittivity`. -/
theorem vdwPermittivity_def {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    (δ ε₀ εInf : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : vdwPermittivity z δ ε₀ εInf x =
    vdwVolumeFrac z δ x * ε₀ + (1 - vdwVolumeFrac z δ x) * (εInf - ε₀) := rfl

/-- Pointwise evaluation of `vdwPermittivity`. -/
@[simp, grind =] theorem vdwPermittivity_apply {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    (δ ε₀ εInf : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : vdwPermittivity z δ ε₀ εInf x =
    vdwVolumeFrac z δ x * ε₀ + (1 - vdwVolumeFrac z δ x) * (εInf - ε₀) := rfl

/-- Nonnegativity of `pbChargeDensity`. -/
theorem pbChargeDensity_nonneg {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ pbChargeDensity z δ x :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Global bounds `0 < ε(x)` and `ε₀ ≤ ε(x) ≤ ε_∞` for `pbPermittivity`. -/
theorem pbPermittivity_bounds {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    {δ ε₀ εInf A : ℝ} (hε₀ : 0 < ε₀) (hε : ε₀ ≤ εInf) (hA : 0 ≤ A)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < pbPermittivity z δ ε₀ εInf A x ∧
      ε₀ ≤ pbPermittivity z δ ε₀ εInf A x ∧ pbPermittivity z δ ε₀ εInf A x ≤ εInf := by
  have hexp_pos : 0 < Real.exp (-A * pbChargeDensity z δ x) := Real.exp_pos _
  have hexp_le : Real.exp (-A * pbChargeDensity z δ x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (pbChargeDensity_nonneg z δ x)
  have hdiff : 0 ≤ εInf - ε₀ := sub_nonneg.mpr hε
  have hlo : ε₀ ≤ pbPermittivity z δ ε₀ εInf A x := by
    rw [pbPermittivity_apply]; linarith [mul_nonneg hdiff hexp_pos.le]
  have hhi : pbPermittivity z δ ε₀ εInf A x ≤ εInf := by
    rw [pbPermittivity_apply]; nlinarith
  exact ⟨lt_of_lt_of_le hε₀ hlo, hlo, hhi⟩

/-- Strict lower bound `ε₀ < pbPermittivity z δ ε₀ εInf A x` when `ε₀ < ε_∞` and `0 ≤ A`. -/
theorem pbPermittivity_lt_of_lt {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    {δ ε₀ εInf A : ℝ} (hε : ε₀ < εInf) (hA : 0 ≤ A) (x : EuclideanSpace ℝ (Fin 3)) :
    ε₀ < pbPermittivity z δ ε₀ εInf A x := by
  have hexp_pos : 0 < Real.exp (-A * pbChargeDensity z δ x) := Real.exp_pos _
  have hdiff : 0 < εInf - ε₀ := sub_pos.mpr hε
  have hexp_le : Real.exp (-A * pbChargeDensity z δ x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (pbChargeDensity_nonneg z δ x)
  rw [pbPermittivity_apply]
  linarith [mul_pos hdiff hexp_pos, hexp_le]

/-- When `0 ≤ δ`, `vdwVolumeFrac z δ x ∈ [0, 1]` for all `x : ℝ^3`. -/
theorem vdwVolumeFrac_mem_Icc {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ vdwVolumeFrac z δ x ∧ vdwVolumeFrac z δ x ≤ 1 := by
  have hterm : ∀ i : Fin Nz,
      0 ≤ 1 - Real.exp (-δ * ‖x - z i‖ ^ 2) ∧ 1 - Real.exp (-δ * ‖x - z i‖ ^ 2) ≤ 1 := fun i ↦ by
    have hexp_pos : 0 < Real.exp (-δ * ‖x - z i‖ ^ 2) := Real.exp_pos _
    have hexp_le : Real.exp (-δ * ‖x - z i‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (sq_nonneg _)
    exact ⟨sub_nonneg.mpr hexp_le, by linarith⟩
  have hprod_le : ∀ s : Finset (Fin Nz),
      0 ≤ ∏ i ∈ s, (1 - Real.exp (-δ * ‖x - z i‖ ^ 2)) ∧
        ∏ i ∈ s, (1 - Real.exp (-δ * ‖x - z i‖ ^ 2)) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      refine ⟨mul_nonneg (hterm a).1 ih.1, ?_⟩
      calc (1 - Real.exp (-δ * ‖x - z a‖ ^ 2)) *
              ∏ i ∈ s, (1 - Real.exp (-δ * ‖x - z i‖ ^ 2))
          ≤ 1 * 1 := mul_le_mul (hterm a).2 ih.2 ih.1 zero_le_one
        _ = 1 := one_mul 1
  obtain ⟨h0, h1⟩ := hprod_le Finset.univ
  rw [vdwVolumeFrac_apply]
  exact ⟨sub_nonneg.mpr h1, by linarith⟩

/-- Global two-sided bounds for `vdwPermittivity`: `0 ≤ q(x) ≤ 1` and
`min ε₀ (ε_∞ - ε₀) ≤ ε_vdW(x) ≤ max ε₀ (ε_∞ - ε₀)`. -/
theorem vdwPermittivity_bounds {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    {δ : ℝ} (hδ : 0 ≤ δ) (ε₀ εInf : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ vdwVolumeFrac z δ x ∧ vdwVolumeFrac z δ x ≤ 1 ∧
      min ε₀ (εInf - ε₀) ≤ vdwPermittivity z δ ε₀ εInf x ∧
      vdwPermittivity z δ ε₀ εInf x ≤ max ε₀ (εInf - ε₀) := by
  obtain ⟨hq0, hq1⟩ := vdwVolumeFrac_mem_Icc z hδ x
  set q := vdwVolumeFrac z δ x
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hlo : min ε₀ (εInf - ε₀) ≤ q * ε₀ + (1 - q) * (εInf - ε₀) := by
    linarith [mul_le_mul_of_nonneg_left (min_le_left ε₀ (εInf - ε₀)) hq0,
      mul_le_mul_of_nonneg_left (min_le_right ε₀ (εInf - ε₀)) h1q]
  have hhi : q * ε₀ + (1 - q) * (εInf - ε₀) ≤ max ε₀ (εInf - ε₀) := by
    linarith [mul_le_mul_of_nonneg_left (le_max_left ε₀ (εInf - ε₀)) hq0,
      mul_le_mul_of_nonneg_left (le_max_right ε₀ (εInf - ε₀)) h1q]
  exact ⟨hq0, hq1, hlo, hhi⟩

/-- Exact paper bounds `16 ≤ ε(x) ≤ 100` (`Nz = 50, δ = 45, ε₀ = 16, ε_∞ = 100, A = 10`). -/
theorem pbPermittivity_paper_bounds (z : Fin 50 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    16 ≤ pbPermittivity z 45 16 100 10 x ∧ pbPermittivity z 45 16 100 10 x ≤ 100 := by
  have hb := pbPermittivity_bounds z (δ := 45) (ε₀ := 16) (εInf := 100) (A := 10)
    (by norm_num) (by norm_num) (by norm_num) x
  exact ⟨hb.2.1, hb.2.2⟩

/-- Exact paper-parameter bounds `16 ≤ ε_vdW(x) ≤ 84` (`Nz = 50, δ = 45, ε₀ = 16, ε_∞ = 100`). -/
theorem vdwPermittivity_paper_bounds (z : Fin 50 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    16 ≤ vdwPermittivity z 45 16 100 x ∧ vdwPermittivity z 45 16 100 x ≤ 84 := by
  have hb := vdwPermittivity_bounds z (by norm_num : (0 : ℝ) ≤ 45) 16 100 x
  have hmin : min (16 : ℝ) (100 - 16) = 16 := by norm_num
  have hmax : max (16 : ℝ) (100 - 16) = 84 := by norm_num
  rw [hmin, hmax] at hb; exact ⟨hb.2.2.1, hb.2.2.2⟩

/-- Uniform ellipticity of `x ↦ ε(x) I₃` on any domain `Ω ⊆ ℝ^3`. -/
theorem uniformlyEllipticOn_pbPermittivity (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    {δ ε₀ εInf A : ℝ} (hε₀ : 0 < ε₀) (hε : ε₀ ≤ εInf) (hA : 0 ≤ A) :
    TauCeti.PDE.UniformlyEllipticOn Ω
      (fun x ↦ pbPermittivity z δ ε₀ εInf A x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ε₀ εInf :=
  TauCeti.PDE.uniformlyEllipticOn_smul_one Ω (pbPermittivity z δ ε₀ εInf A) hε₀ hε
    fun {x} _ ↦ ⟨(pbPermittivity_bounds z hε₀ hε hA x).2.1,
      (pbPermittivity_bounds z hε₀ hε hA x).2.2⟩

/-- Uniform ellipticity of `x ↦ ε_vdW(x) I₃` on any domain `Ω ⊆ ℝ^3`. -/
theorem uniformlyEllipticOn_vdwPermittivity (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    {δ ε₀ εInf : ℝ} (hδ : 0 ≤ δ) (hmin : 0 < min ε₀ (εInf - ε₀)) :
    TauCeti.PDE.UniformlyEllipticOn Ω
      (fun x ↦ vdwPermittivity z δ ε₀ εInf x • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (min ε₀ (εInf - ε₀)) (max ε₀ (εInf - ε₀)) :=
  TauCeti.PDE.uniformlyEllipticOn_smul_one Ω (vdwPermittivity z δ ε₀ εInf) hmin min_le_max
    fun {x} _ ↦ ⟨(vdwPermittivity_bounds z hδ ε₀ εInf x).2.2.1,
      (vdwPermittivity_bounds z hδ ε₀ εInf x).2.2.2⟩

/-- Uniform ellipticity (`λ = 16, Λ = 100`) of `ε(x) I₃` on `(-1, 1)^3` at paper parameters. -/
theorem uniformlyEllipticOn_pbPermittivity_paper (z : Fin 50 → EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.UniformlyEllipticOn (cubeDomain3D : Set (EuclideanSpace ℝ (Fin 3)))
      (fun x ↦ pbPermittivity z 45 16 100 10 x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 16 100 :=
  uniformlyEllipticOn_pbPermittivity _ z (by norm_num) (by norm_num) (by norm_num)

/-- Uniform ellipticity (`λ = 16, Λ = 84`) of `ε_vdW(x) I₃` on `(-1, 1)^3` at paper parameters. -/
theorem uniformlyEllipticOn_vdwPermittivity_paper (z : Fin 50 → EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.UniformlyEllipticOn (cubeDomain3D : Set (EuclideanSpace ℝ (Fin 3)))
      (fun x ↦ vdwPermittivity z 45 16 100 x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 16 84 :=
  TauCeti.PDE.uniformlyEllipticOn_smul_one _ (vdwPermittivity z 45 16 100)
    (by norm_num) (by norm_num) fun {x} _ ↦ vdwPermittivity_paper_bounds z x

private lemma aestronglyMeasurable_smul_one_matrix3D
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ε : EuclideanSpace ℝ (Fin 3) → ℝ} (hε : Continuous ε) :
    AEStronglyMeasurable (fun x ↦ ε x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (volume.restrict Ω) :=
  (continuous_pi fun _ ↦ continuous_pi fun _ ↦ hε.mul continuous_const :
    Continuous (fun (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) ↦
      ε x * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).aestronglyMeasurable

/-- The Gaussian charge density `pbChargeDensity z δ` lies in `L²((-1, 1)^3)`. -/
theorem memLp_pbChargeDensity {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3)) (δ : ℝ) :
    MemLp (pbChargeDensity z δ) 2
      (volume.restrict (cubeDomain3D : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have hcont : Continuous (pbChargeDensity z δ) := by unfold pbChargeDensity; fun_prop
  exact memLp_two_of_continuous_of_isBounded3D (isBounded_ball.subset cubeDomain3D_subset_ball)
    hcont

/-- Unique weak solvability in `H¹₀((-1, 1)^3)` for the smooth Poisson–Boltzmann equation. -/
theorem existsUnique_weakPoissonBoltzmann {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    {δ ε₀ εInf A : ℝ} (hε₀ : 0 < ε₀) (hε : ε₀ ≤ εInf) (hA : 0 ≤ A)
    (f : Lp ℝ 2 (volume.restrict (cubeDomain3D : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃! u : TauCeti.W1p0 volume cubeDomain3D 2, TauCeti.PDE.IsWeakSolutionDirichlet
      (fun x ↦ pbPermittivity z δ ε₀ εInf A x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 f u := by
  have hcont : Continuous (pbPermittivity z δ ε₀ εInf A) := by
    unfold pbPermittivity pbChargeDensity; fun_prop
  exact TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (uniformlyEllipticOn_pbPermittivity _ z hε₀ hε hA)
    (aestronglyMeasurable_smul_one_matrix3D hcont)
    aestronglyMeasurable_const aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp)
    (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) cubeDomain3D_subset_ball
    (by simpa using hε₀) f

/-- Unique weak solvability in `H¹₀((-1, 1)^3)` for the van der Waals Poisson–Boltzmann PDE. -/
theorem existsUnique_weakPoissonBoltzmann_vdw {Nz : ℕ} (z : Fin Nz → EuclideanSpace ℝ (Fin 3))
    {δ ε₀ εInf : ℝ} (hδ : 0 ≤ δ) (hmin : 0 < min ε₀ (εInf - ε₀))
    (f : Lp ℝ 2 (volume.restrict (cubeDomain3D : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃! u : TauCeti.W1p0 volume cubeDomain3D 2, TauCeti.PDE.IsWeakSolutionDirichlet
      (fun x ↦ vdwPermittivity z δ ε₀ εInf x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 f u := by
  have hcont : Continuous (vdwPermittivity z δ ε₀ εInf) := by
    unfold vdwPermittivity vdwVolumeFrac; fun_prop
  exact TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (uniformlyEllipticOn_vdwPermittivity _ z hδ hmin)
    (aestronglyMeasurable_smul_one_matrix3D hcont)
    aestronglyMeasurable_const aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp)
    (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) cubeDomain3D_subset_ball
    (by simpa using hmin) f

/-- Unique weak solvability in `H¹₀((-1, 1)^3)` for the smooth Poisson–Boltzmann equation at
the paper parameters (`Nz = 50, δ = 45, ε₀ = 16, ε_∞ = 100, A = 10`). -/
theorem existsUnique_weakPoissonBoltzmann_paper (z : Fin 50 → EuclideanSpace ℝ (Fin 3))
    (f : Lp ℝ 2 (volume.restrict (cubeDomain3D : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃! u : TauCeti.W1p0 volume cubeDomain3D 2, TauCeti.PDE.IsWeakSolutionDirichlet
      (fun x ↦ pbPermittivity z 45 16 100 10 x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 f u :=
  existsUnique_weakPoissonBoltzmann z (by norm_num) (by norm_num) (by norm_num) f

/-- Unique weak solvability in `H¹₀((-1, 1)^3)` for the smooth Poisson–Boltzmann equation with
the physical Gaussian charge density `ρ(x)` at the paper parameters. -/
theorem existsUnique_weakPoissonBoltzmann_paper_source (z : Fin 50 → EuclideanSpace ℝ (Fin 3)) :
    ∃! u : TauCeti.W1p0 volume cubeDomain3D 2, TauCeti.PDE.IsWeakSolutionDirichlet
      (fun x ↦ pbPermittivity z 45 16 100 10 x • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      0 0 ((memLp_pbChargeDensity z 45).toLp (pbChargeDensity z 45)) u :=
  existsUnique_weakPoissonBoltzmann_paper z _

/-- Unique weak solvability in `H¹₀((-1, 1)^3)` for the van der Waals Poisson–Boltzmann
equation at the paper parameters (`Nz = 50, δ = 45, ε₀ = 16, ε_∞ = 100`). -/
theorem existsUnique_weakPoissonBoltzmann_vdw_paper (z : Fin 50 → EuclideanSpace ℝ (Fin 3))
    (f : Lp ℝ 2 (volume.restrict (cubeDomain3D : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃! u : TauCeti.W1p0 volume cubeDomain3D 2, TauCeti.PDE.IsWeakSolutionDirichlet
      (fun x ↦ vdwPermittivity z 45 16 100 x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 f u :=
  existsUnique_weakPoissonBoltzmann_vdw z (by norm_num) (by norm_num) f

/-- Unique weak solvability in `H¹₀((-1, 1)^3)` for the van der Waals Poisson–Boltzmann
equation with the physical Gaussian charge density `ρ(x)` at the paper parameters. -/
theorem existsUnique_weakPoissonBoltzmann_vdw_paper_source (z : Fin 50 → EuclideanSpace ℝ (Fin 3)) :
    ∃! u : TauCeti.W1p0 volume cubeDomain3D 2, TauCeti.PDE.IsWeakSolutionDirichlet
      (fun x ↦ vdwPermittivity z 45 16 100 x • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      0 0 ((memLp_pbChargeDensity z 45).toLp (pbChargeDensity z 45)) u :=
  existsUnique_weakPoissonBoltzmann_vdw_paper z _

end PoissonBoltzmann3D

end Papers.arxiv_2503_17535

end
